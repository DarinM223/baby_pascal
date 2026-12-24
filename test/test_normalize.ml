open Alcotest
open Baby_pascal

let test_example_1 () =
  let expr =
    Ast.Group
      [
        Declare ("a", TInteger64);
        Assign (Var "a", Bop (Add, Int 1L, Bop (Mul, Int 2L, Int 3L)));
        If
          ( Bop (And, Bop (Eq, Var "a", Int 1L), Bop (Lt, Var "a", Int 5L)),
            While
              ( Bop (And, Bop (Eq, Var "a", Int 1L), Bop (Lt, Var "a", Int 5L)),
                Assign (Var "a", Bop (Add, Var "a", Int 1L)) ),
            Group
              [ Declare ("result", TInteger64); Assign (Var "result", Int 60L) ]
          );
      ]
  in
  let _, expr = Check.(check_stmt M.empty M.empty M.empty expr) in
  let module Fresh = Normalize.Fresh () in
  let emitted_globals, result = Normalize.normalize (module Fresh) [] expr in
  let expected =
    let open Normalize.Target in
    let open Normalize.Cfg in
    let reg = reg TInteger64 in
    unfocus
    @@ instruction
         (bop Ast.Mul ~src1:(Const 2L) ~src2:(Const 3L) ~dest:(reg "tmp0"))
    @@ instruction
         (bop Ast.Add ~src1:(Const 1L) ~src2:(reg "tmp0") ~dest:(reg "tmp1"))
    @@ instruction (assign ~src:(reg "tmp1") ~dest:(reg "a"))
    @@ cbranch
         ~args:[ reg "a"; Const 1L ]
         EQ ~ifso:(3, "label3") ~ifnot:(2, "label2")
    @@ label (1, "label1")
    @@ branch (4, "label4")
    @@ label (2, "label2")
    @@ instruction (assign ~src:(Const 60L) ~dest:(reg "result"))
    @@ branch (6, "label6")
    @@ label (3, "label3")
    @@ cbranch
         ~args:[ reg "a"; Const 5L ]
         LT ~ifso:(1, "label1") ~ifnot:(2, "label2")
    @@ label (4, "label4")
    @@ cbranch
         ~args:[ reg "a"; Const 1L ]
         EQ ~ifso:(7, "label7") ~ifnot:(6, "label6")
    @@ label (5, "label5")
    @@ instruction
         (bop Ast.Add ~src1:(reg "a") ~src2:(Const 1L) ~dest:(reg "tmp2"))
    @@ instruction (assign ~src:(reg "tmp2") ~dest:(reg "a"))
    @@ branch (4, "label4")
    @@ label (6, "label6")
    @@ exit
    @@ label (7, "label7")
    @@ cbranch
         ~args:[ reg "a"; Const 5L ]
         LT ~ifso:(5, "label5") ~ifnot:(6, "label6")
    @@ focus_entry empty
  in
  (check (list Ast.(testable pp_global_def equal_global_def)))
    "Doesn't emit any globals" [] emitted_globals;
  (check Normalize.Cfg.(testable pp_graph equal_graph))
    "Produces proper graph" expected result

let test_map_first_last () =
  let open Normalize.Target in
  let open Normalize.Cfg in
  let reg = reg TInteger64 in
  let name s = (Ast.TInteger64, name s) in
  let cfg =
    unfocus
    @@ label (1, "")
    @@ instruction (assign ~src:(Const 60L) ~dest:(reg "result"))
    @@ branch (2, "")
    @@ label (2, "")
    @@ exit @@ focus_entry empty
  in
  let zblock, rest = focus 1 cfg in
  (* move to the right *)
  let zblock =
    match zblock with
    | head, Tail (mid, tail) -> (Head (head, mid), tail)
    | head, Last last -> (head, Last last)
  in
  let handle_first = function
    | Entry -> Entry
    | Label (label, info) ->
      Label (label, { info with args = [ name "a"; name "b" ] })
  in
  let handle_last = function
    | Exit -> Exit
    | Branch (_, l) -> Branch (goto l [ reg "a"; reg "b" ], l)
    | CBranch (_, _, _) -> failwith ""
    | Return _ -> failwith ""
  in
  let zblock = map_last handle_last (map_first handle_first zblock) in
  let expected =
    ( Head
        ( First
            (Label ((1, ""), { local = false; args = [ name "a"; name "b" ] })),
          Instruction (assign ~src:(Const 60L) ~dest:(reg "result")) ),
      Last (Branch (goto (2, "") [ reg "a"; reg "b" ], (2, ""))) )
  in
  (check (testable pp_zblock equal_zblock))
    "Produces proper zipper" expected zblock;
  let cfg = unfocus (zblock, rest) in
  let expected =
    unfocus
    @@ label ~args:[ name "a"; name "b" ] (1, "")
    @@ instruction (assign ~src:(Const 60L) ~dest:(reg "result"))
    @@ branch ~args:[ reg "a"; reg "b" ] (2, "")
    @@ label (2, "")
    @@ exit @@ focus_entry empty
  in
  (check (testable pp_graph equal_graph)) "Produces proper graph" expected cfg

let _ =
  run "Normalize to zipper cfg"
    [
      ("Tests proper output", [ test_case "example 1" `Quick test_example_1 ]);
      ( "Tests zipper operations",
        [ test_case "map_first and map_last" `Quick test_map_first_last ] );
    ]
