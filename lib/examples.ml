open Normalize

open struct
  let name = Target.name
  let reg = Target.reg TInteger64
end

let nested_loops_ast =
  let open Ast in
  Group
    [
      Assign (Var "i", Int 0L);
      While
        ( Bop (Lt, Var "i", Int 100L),
          Group
            [
              Assign (Var "j", Var "i");
              While
                ( Bop (Lt, Var "j", Int 100L),
                  Group
                    [
                      Assign (Var "j", Bop (Add, Var "j", Int 1L));
                      Assign (Var "i", Bop (Add, Var "i", Int 1L));
                    ] );
            ] );
    ]

(** Normalized form of nested_loops_ast *)
let nested_loops =
  let blocks =
    [
      ( Cfg.Entry,
        Cfg.Tail
          ( Cfg.Instruction
              (Target.Assign
                 ( Normalize.Target.Operand.Reg (TInteger64, name "i"),
                   Normalize.Target.Operand.Const 0L )),
            Cfg.Last
              (Cfg.Branch (Target.Goto ((6, "label6"), []), (6, "label6"))) ) );
      ( Cfg.Label ((1, "label1"), { Cfg.local = false; args = [] }),
        Cfg.Last Cfg.Exit );
      ( Cfg.Label ((2, "label2"), { Cfg.local = false; args = [] }),
        Cfg.Last
          (Cfg.CBranch
             ( Target.Cbranch
                 ( Normalize.Target.Operand.Reg (TInteger64, name "i"),
                   Normalize.Target.Operand.Const 100L,
                   LT,
                   (3, "label3"),
                   [],
                   (1, "label1"),
                   [] ),
               (3, "label3"),
               (1, "label1") )) );
      ( Cfg.Label ((3, "label3"), { Cfg.local = false; args = [] }),
        Cfg.Tail
          ( Cfg.Instruction
              (Target.Assign
                 ( Normalize.Target.Operand.Reg (TInteger64, name "j"),
                   Normalize.Target.Operand.Reg (TInteger64, name "i") )),
            Cfg.Last
              (Cfg.Branch (Target.Goto ((4, "label4"), []), (4, "label4"))) ) );
      ( Cfg.Label ((4, "label4"), { Cfg.local = false; args = [] }),
        Cfg.Last
          (Cfg.CBranch
             ( Target.Cbranch
                 ( Normalize.Target.Operand.Reg (TInteger64, name "j"),
                   Normalize.Target.Operand.Const 100L,
                   LT,
                   (5, "label5"),
                   [],
                   (2, "label2"),
                   [] ),
               (5, "label5"),
               (2, "label2") )) );
      ( Cfg.Label ((5, "label5"), { Cfg.local = false; args = [] }),
        Cfg.Tail
          ( Cfg.Instruction
              (Target.Bop
                 ( Normalize.Target.Operand.Reg (TInteger64, name "tmp1"),
                   Ast.Add,
                   Normalize.Target.Operand.Reg (TInteger64, name "j"),
                   Normalize.Target.Operand.Const 1L )),
            Cfg.Tail
              ( Cfg.Instruction
                  (Target.Assign
                     ( Normalize.Target.Operand.Reg (TInteger64, name "j"),
                       Normalize.Target.Operand.Reg (TInteger64, name "tmp1") )),
                Cfg.Tail
                  ( Cfg.Instruction
                      (Target.Bop
                         ( Normalize.Target.Operand.Reg (TInteger64, name "tmp0"),
                           Ast.Add,
                           Normalize.Target.Operand.Reg (TInteger64, name "i"),
                           Normalize.Target.Operand.Const 1L )),
                    Cfg.Tail
                      ( Cfg.Instruction
                          (Target.Assign
                             ( Normalize.Target.Operand.Reg
                                 (TInteger64, name "i"),
                               Normalize.Target.Operand.Reg
                                 (TInteger64, name "tmp0") )),
                        Cfg.Last
                          (Cfg.Branch
                             (Target.Goto ((4, "label4"), []), (4, "label4")))
                      ) ) ) ) );
      ( Cfg.Label ((6, "label6"), { Cfg.local = false; args = [] }),
        Cfg.Last (Cfg.Branch (Target.Goto ((2, "label2"), []), (2, "label2")))
      );
    ]
  in
  List.fold_left (fun acc block -> Cfg.Blocks.insert block acc) Cfg.empty blocks

let cbranch_same_label =
  let name s = (Ast.TInteger64, name s) in
  let blocks =
    [
      ( Cfg.Entry,
        Cfg.Tail
          ( Cfg.Instruction (Target.assign ~dest:(reg "a") ~src:(Const 0L)),
            Cfg.Tail
              ( Cfg.Instruction (Target.assign ~dest:(reg "b") ~src:(Const 1L)),
                Cfg.Tail
                  ( Cfg.Instruction
                      (Target.assign ~dest:(reg "c") ~src:(Const 2L)),
                    Cfg.Tail
                      ( Cfg.Instruction
                          (Target.assign ~dest:(reg "d") ~src:(Const 3L)),
                        Cfg.Last
                          (Cfg.Branch
                             (Target.Goto ((1, "label1"), []), (1, "label1")))
                      ) ) ) ) );
      ( Cfg.Label ((1, "label1"), { Cfg.local = false; args = [] }),
        Cfg.Last
          (Cfg.CBranch
             ( Target.cbranch
                 ~args:[ reg "a"; reg "b" ]
                 Graph.Cond.EQ (2, "label2")
                 [ Const 1L; reg "b"; reg "c" ]
                 (2, "label2")
                 [ reg "a"; Const 2L; reg "d" ],
               (2, "label2"),
               (2, "label2") )) );
      ( Cfg.Label
          ( (2, "label2"),
            { Cfg.local = false; args = [ name "e"; name "f"; name "g" ] } ),
        Cfg.Last Cfg.Exit );
    ]
  in
  List.fold_left (fun acc block -> Cfg.Blocks.insert block acc) Cfg.empty blocks

let fibonacci_ast =
  let fibonacci fn v =
    let open Ast in
    If
      ( Bop (Le, Var v, Int 1L),
        Assign (Var fn, Var v),
        Assign
          ( Var fn,
            Bop
              ( Add,
                Call (fn, [ Bop (Sub, Var v, Int 1L) ]),
                Call (fn, [ Bop (Sub, Var v, Int 2L) ]) ) ) )
  in
  fibonacci "fibonacci" "v"

(** Normalized form of fibonacci_ast
    {[
    let module F = Normalize.Fresh () in
    let cfg =
      Normalize.(set_return "fibonacci" (normalize F.fresh fibonacci_ast))
    in
    cfg
    ]} *)
let fibonacci =
  let blocks =
    [
      ( Cfg.Entry,
        Cfg.Last
          (Cfg.CBranch
             ( Target.Cbranch
                 ( Target.Operand.Reg (TInteger64, name "v"),
                   Target.Operand.Const 1L,
                   LE,
                   (2, "label2"),
                   [],
                   (3, "label3"),
                   [] ),
               (2, "label2"),
               (3, "label3") )) );
      ( Cfg.Label ((1, "label1"), { Cfg.local = false; args = [] }),
        Cfg.Last
          (Cfg.Return
             (Target.Return
                [ Target.Operand.Reg (TInteger64, name "fibonacci") ])) );
      ( Cfg.Label ((2, "label2"), { Cfg.local = false; args = [] }),
        Cfg.Tail
          ( Cfg.Instruction
              (Target.Assign
                 ( Target.Operand.Reg (TInteger64, name "fibonacci"),
                   Target.Operand.Reg (TInteger64, name "v") )),
            Cfg.Last
              (Cfg.Branch (Target.Goto ((1, "label1"), []), (1, "label1"))) ) );
      ( Cfg.Label ((3, "label3"), { Cfg.local = false; args = [] }),
        Cfg.Tail
          ( Cfg.Instruction
              (Target.Bop
                 ( Target.Operand.Reg (TInteger64, name "tmp0"),
                   Ast.Sub,
                   Target.Operand.Reg (TInteger64, name "v"),
                   Target.Operand.Const 1L )),
            Cfg.Tail
              ( Cfg.Instruction
                  (Target.Call
                     ( Target.Operand.Reg (TInteger64, name "tmp1"),
                       Target.Operand.Label
                         ( TPointer (TFunction ([], Some TInteger64)),
                           (-1, "fibonacci"),
                           [] ),
                       [ Target.Operand.Reg (TInteger64, name "tmp0") ] )),
                Cfg.Tail
                  ( Cfg.Instruction
                      (Target.Bop
                         ( Target.Operand.Reg (TInteger64, name "tmp2"),
                           Ast.Sub,
                           Target.Operand.Reg (TInteger64, name "v"),
                           Target.Operand.Const 2L )),
                    Cfg.Tail
                      ( Cfg.Instruction
                          (Target.Call
                             ( Target.Operand.Reg (TInteger64, name "tmp3"),
                               Target.Operand.Label
                                 ( TPointer (TFunction ([], Some TInteger64)),
                                   (-1, "fibonacci"),
                                   [] ),
                               [ Target.Operand.Reg (TInteger64, name "tmp2") ]
                             )),
                        Cfg.Tail
                          ( Cfg.Instruction
                              (Target.Bop
                                 ( Target.Operand.Reg (TInteger64, name "tmp4"),
                                   Ast.Add,
                                   Target.Operand.Reg (TInteger64, name "tmp1"),
                                   Target.Operand.Reg (TInteger64, name "tmp3")
                                 )),
                            Cfg.Tail
                              ( Cfg.Instruction
                                  (Target.Assign
                                     ( Target.Operand.Reg
                                         (TInteger64, name "fibonacci"),
                                       Target.Operand.Reg
                                         (TInteger64, name "tmp4") )),
                                Cfg.Last
                                  (Cfg.Branch
                                     ( Target.Goto ((1, "label1"), []),
                                       (1, "label1") )) ) ) ) ) ) ) );
    ]
  in
  List.fold_left (fun acc block -> Cfg.Blocks.insert block acc) Cfg.empty blocks
