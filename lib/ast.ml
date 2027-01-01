type typ =
  | TInteger64
  | TInteger32
  | TInteger16
  | TBoolean
  | TChar
  | TSingle
  | TDouble
  | TVoid
  | TFunction of typ list * typ option
  | TPointer of typ
  | TRecord of (string * typ) list
  | TArray of typ * int * int
[@@deriving eq]

let rec pp_typ fmt = function
  | TInteger64 -> Format.fprintf fmt "int64"
  | TInteger32 -> Format.fprintf fmt "int32"
  | TInteger16 -> Format.fprintf fmt "int16"
  | TBoolean -> Format.fprintf fmt "boolean"
  | TSingle -> Format.fprintf fmt "single"
  | TDouble -> Format.fprintf fmt "double"
  | TChar -> Format.fprintf fmt "char"
  | TVoid -> Format.fprintf fmt "void"
  | TFunction (args, ret) ->
    let pp_ret fmt = function
      | Some typ -> pp_typ fmt typ
      | None -> Format.fprintf fmt "void"
    in
    Format.fprintf fmt "(%a) -> %a"
      (Format.pp_print_list ~pp_sep:Utils.pp_sep pp_typ)
      args pp_ret ret
  | TPointer ptr -> Format.fprintf fmt "^%a" pp_typ ptr
  | TRecord fields ->
    let pp_field fmt (name, typ) =
      Format.fprintf fmt "%s: %a" name pp_typ typ
    in
    Format.fprintf fmt "{%a}"
      (Format.pp_print_list ~pp_sep:Utils.pp_sep pp_field)
      fields
  | TArray (typ, min_bound, max_bound) ->
    Format.fprintf fmt "array[%d..%d] of %a" min_bound max_bound pp_typ typ

type uop =
  | Not
  | Neg
[@@deriving eq]
let pp_uop fmt = function
  | Not -> Format.fprintf fmt "!"
  | Neg -> Format.fprintf fmt "-"

type bop =
  | Add
  | Sub
  | Mul
  | Div
  | Mod
  | Shl  (** Left shift *)
  | UShr  (** Unsigned right shift *)
  | SShr  (** Signed right shift*)
  | And
  | Or
  | Eq
  | Neq
  | Lt
  | Le
  | Gt
  | Ge
[@@deriving eq]

let pp_bop fmt = function
  | Add -> Format.fprintf fmt "+"
  | Sub -> Format.fprintf fmt "-"
  | Mul -> Format.fprintf fmt "*"
  | Div -> Format.fprintf fmt "/"
  | Mod -> Format.fprintf fmt "%%"
  | Shl -> Format.fprintf fmt "<<"
  | UShr -> Format.fprintf fmt ">>"
  | SShr -> Format.fprintf fmt ">>>"
  | And -> Format.fprintf fmt "&&"
  | Or -> Format.fprintf fmt "||"
  | Eq -> Format.fprintf fmt "=="
  | Neq -> Format.fprintf fmt "!="
  | Lt -> Format.fprintf fmt "<"
  | Le -> Format.fprintf fmt "<="
  | Gt -> Format.fprintf fmt ">"
  | Ge -> Format.fprintf fmt ">="

module Make (T : sig
  type 'a t [@@deriving show, eq]
end) =
struct
  type expr' =
    | Int of int64
    | Bool of bool
    | Double of float
    | Char of char
    | Var of string
    | Global of string
    | String of string
    | Array of expr * int
    | Uop of uop * expr
    | Bop of bop * expr * expr
    | Addrof of expr
    | Deref of expr
    | ArrayIndex of expr * expr
    | RecordField of expr * string
    | Call of string * expr list
    | Cast of typ * expr
  and expr = expr' T.t [@@deriving show, eq]

  type stmt =
    | Declare of string * typ
    | Assign of expr * expr
    | If of expr * stmt * stmt
    | While of expr * stmt
    | Call of string * expr list
    | Alloca of string * typ * int
    | Group of stmt list
  [@@deriving show, eq]
end

include Make (struct
  type 'a t = 'a [@@deriving show, eq]
end)

module Typed = Make (struct
  type 'a t = typ * 'a [@@deriving eq]
  let pp pp_reg fmt (typ, reg) =
    Format.fprintf fmt "%a:%a" pp_reg reg pp_typ typ
  let show pp_reg = Format.asprintf "%a" (pp pp_reg)
end)

type constant =
  | ConstInt of int
  | ConstDouble of float
  | ConstString of string
  | ConstArray of constant list
[@@deriving show, eq]

type global =
  | Uninitialized
  | Initialized of constant
  | External
[@@deriving show, eq]

type global_def = {
  id : string;
  typ : typ;
  value : global;
}
[@@deriving show, eq]

type 'a decl =
  | Function of string * (string * typ) list * typ * 'a
  | Procedure of string * (string * typ) list * 'a
[@@deriving show, eq]

type 'a program = {
  globals : global_def list;
  decls : 'a decl list;
  main : 'a;
}
[@@deriving show, eq]

let rec alignof = function
  | TInteger64 -> 8
  | TInteger32 -> 4
  | TInteger16 -> 2
  | TBoolean -> 1
  | TChar -> 1
  | TSingle -> 4
  | TDouble -> 8
  | TVoid -> 0
  | TFunction (_, _) -> failwith "Cannot get alignof function yet"
  | TPointer _ -> 8
  | TRecord fields ->
    List.fold_left (fun acc (_, typ) -> max acc (alignof typ)) 0 fields
  | TArray (typ, _min, _max) -> alignof typ

let rec sizeof = function
  | TInteger64 -> 8
  | TInteger32 -> 4
  | TInteger16 -> 2
  | TBoolean -> 1
  | TChar -> 1
  | TSingle -> 4
  | TDouble -> 8
  | TVoid -> 0
  | TFunction (_, _) -> failwith "Cannot get sizeof function yet"
  | TPointer _ -> 8
  | TRecord fields ->
    let rec go max_align offset = function
      | (_, typ) :: rest ->
        (* each field has to be padded to its alignment *)
        let alignment = alignof typ in
        let max_align = max max_align alignment in
        let remainder = offset mod alignment in
        if remainder = 0 then go max_align (offset + sizeof typ) rest
        else
          let offset = offset + alignment - remainder in
          go max_align (offset + sizeof typ) rest
      | [] ->
        (* struct itself is aligned with the maximum alignment of the fields
           has to be padded to that at the end of the struct *)
        let remainder = offset mod max_align in
        if remainder = 0 then offset else offset + max_align - remainder
    in
    go 0 0 fields
  | TArray (typ, min_bound, max_bound) -> sizeof typ * (max_bound - min_bound)

let offsetof field fields =
  let rec go offset = function
    | (field', typ) :: rest ->
      (* each field has to be padded to its alignment *)
      let alignment = alignof typ in
      let remainder = offset mod alignment in
      let offset =
        if remainder = 0 then offset else offset + alignment - remainder
      in
      if String.equal field field' then Some offset
      else go (offset + sizeof typ) rest
    | [] -> None
  in
  go 0 fields

(* Used by parser.mly for resolving aliases *)
module SymbolTable = struct
  type 'a t = {
    tbl : (string, 'a) Hashtbl.t;
    mutable scopes : string list list;
  }

  let create size =
    { tbl = Hashtbl.create size; scopes = [ [] ] (* Start with global scope *) }

  let enter_scope st = st.scopes <- [] :: st.scopes

  let add st name value =
    match st.scopes with
    | current :: rest ->
      Hashtbl.add st.tbl name value;
      st.scopes <- (name :: current) :: rest
    | [] -> failwith "No active scope"

  let exit_scope st =
    match st.scopes with
    | current :: rest ->
      List.iter (Hashtbl.remove st.tbl) current;
      st.scopes <- rest
    | [] -> failwith "Cannot exit global scope"

  let find st name = Hashtbl.find st.tbl name
  let find_opt st name = Hashtbl.find_opt st.tbl name
end
let alias_table : typ SymbolTable.t = SymbolTable.create 100
