open Alcotest
open Baby_pascal

let name' s i = (Ast.TInteger64, Normalize.(Name.update_index i (Target.name s)))
let reg' s i = Normalize.Target.Reg (TInteger64, snd (name' s i))

let test_figure_19_2 () =
  let cfg =
    let open Normalize.Target in
    let open Normalize.Cfg in
    let reg = reg TInteger64 in
    unfocus
    @@ branch (1, "label1")
    @@ label (1, "label1")
    @@ instruction (assign ~src:(reg "x") ~dest:(reg "b"))
    @@ instruction (assign ~src:(Const 0L) ~dest:(reg "a"))
    @@ branch (2, "label2")
    @@ label (2, "label2")
    @@ cbranch ~ifnot_args:[ tombstone ]
         ~args:[ reg "b"; Const 4L ]
         LT ~ifso:(3, "label3") ~ifnot:(4, "label4")
    @@ label (3, "label3")
    @@ instruction (assign ~src:(reg "b") ~dest:(reg "a"))
    @@ branch ~args:[ tombstone ] (4, "label4")
    @@ label ~args:[ (TVoid, Normalize.Name.tombstone) ] (4, "label4")
    @@ instruction (bop Add ~dest:(reg "c") ~src1:(reg "a") ~src2:(reg "b"))
    @@ branch (5, "label5")
    @@ label (5, "label5")
    @@ exit @@ focus_entry empty
  in
  let extra = Normalize.Cfg.precalculate_edges cfg in
  let module Extra = (val extra) in
  let module Dom = Dominator.Make (Normalize.Cfg) (Extra) in
  let a_orig = Construct.calc_a_orig cfg in
  let cfg = Construct.insert_phis_minimal (module Dom) a_orig cfg in
  let cfg = Construct.rename_variables (module Dom) cfg in
  let expected =
    let open Normalize.Target in
    let open Normalize.Cfg in
    unfocus
    @@ branch (1, "label1")
    @@ label (1, "label1")
    @@ instruction (assign ~src:(reg' "x" 0) ~dest:(reg' "b" 1))
    @@ instruction (assign ~src:(Const 0L) ~dest:(reg' "a" 1))
    @@ branch (2, "label2")
    @@ label (2, "label2")
    @@ cbranch
         ~ifnot_args:[ reg' "a" 1 ]
         ~args:[ reg' "b" 1; Const 4L ]
         LT ~ifso:(3, "label3") ~ifnot:(4, "label4")
    @@ label (3, "label3")
    @@ instruction (assign ~src:(reg' "b" 1) ~dest:(reg' "a" 2))
    @@ branch ~args:[ reg' "a" 2 ] (4, "label4")
    @@ label ~args:[ name' "a" 3 ] (4, "label4")
    @@ instruction
         (bop Add ~dest:(reg' "c" 1) ~src1:(reg' "a" 3) ~src2:(reg' "b" 1))
    @@ branch (5, "label5")
    @@ label (5, "label5")
    @@ exit @@ focus_entry empty
  in
  (check Normalize.Cfg.(testable pp_graph equal_graph))
    "Produces proper graph" expected cfg

let test_figure_19_3 () =
  let cfg =
    let open Normalize.Target in
    let open Normalize.Cfg in
    let reg = reg TInteger64 in
    unfocus
    @@ branch (1, "label1")
    @@ label (1, "label1")
    @@ instruction (assign ~src:(Const 0L) ~dest:(reg "a"))
    @@ branch (2, "label2")
    @@ label (2, "label2")
    @@ instruction (bop Add ~dest:(reg "b") ~src1:(reg "a") ~src2:(Const 1L))
    @@ instruction (bop Add ~dest:(reg "c") ~src1:(reg "c") ~src2:(reg "b"))
    @@ instruction (bop Mul ~dest:(reg "a") ~src1:(reg "b") ~src2:(Const 2L))
    @@ cbranch
         ~args:[ reg "a"; Const 10L ]
         LT ~ifso:(2, "label2") ~ifnot:(3, "label3")
    @@ label (3, "label3")
    @@ exit @@ focus_entry empty
  in
  let extra = Normalize.Cfg.precalculate_edges cfg in
  let module Extra = (val extra) in
  let module Dom = Dominator.Make (Normalize.Cfg) (Extra) in
  let a_orig = Construct.calc_a_orig cfg in
  let cfg = Construct.insert_phis_minimal (module Dom) a_orig cfg in
  let cfg = Construct.rename_variables (module Dom) cfg in
  let expected =
    let open Normalize.Target in
    let open Normalize.Cfg in
    unfocus
    @@ branch (1, "label1")
    @@ label (1, "label1")
    @@ instruction (assign ~src:(Const 0L) ~dest:(reg' "a" 1))
    @@ branch ~args:[ reg' "a" 1; reg' "b" 0; reg' "c" 0 ] (2, "label2")
    @@ label ~args:[ name' "a" 2; name' "b" 1; name' "c" 1 ] (2, "label2")
    @@ instruction
         (bop Add ~dest:(reg' "b" 2) ~src1:(reg' "a" 2) ~src2:(Const 1L))
    @@ instruction
         (bop Add ~dest:(reg' "c" 2) ~src1:(reg' "c" 1) ~src2:(reg' "b" 2))
    @@ instruction
         (bop Mul ~dest:(reg' "a" 3) ~src1:(reg' "b" 2) ~src2:(Const 2L))
    @@ cbranch
         ~ifso_args:[ reg' "a" 3; reg' "b" 2; reg' "c" 2 ]
         ~args:[ reg' "a" 3; Const 10L ]
         LT ~ifso:(2, "label2") ~ifnot:(3, "label3")
    @@ label (3, "label3")
    @@ exit @@ focus_entry empty
  in
  (check Normalize.Cfg.(testable pp_graph equal_graph))
    "Produces proper graph" expected cfg

let test_figure_19_4 () =
  let ast =
    Ast.Group
      [
        Declare ("i", TInteger64);
        Declare ("j", TInteger64);
        Declare ("k", TInteger64);
        Assign (Var "i", Int 1L);
        Assign (Var "j", Int 1L);
        Assign (Var "k", Int 0L);
        While
          ( Bop (Lt, Var "k", Int 100L),
            If
              ( Bop (Lt, Var "j", Int 20L),
                Group
                  [
                    Assign (Var "j", Var "i");
                    Assign (Var "k", Bop (Add, Var "k", Int 1L));
                  ],
                Group
                  [
                    Assign (Var "j", Var "k");
                    Assign (Var "k", Bop (Add, Var "k", Int 2L));
                  ] ) );
        Declare ("result", TInteger64);
        Assign (Var "result", Var "j");
      ]
  in
  let _, ast = Check.(check_stmt M.empty M.empty M.empty ast) in
  let module Fresh = Normalize.Fresh () in
  let _, cfg = Normalize.normalize (module Fresh) [] ast in
  let extra = Normalize.Cfg.precalculate_edges cfg in
  let module Extra = (val extra) in
  let module Dom = Dominator.Make (Normalize.Cfg) (Extra) in
  let a_orig = Construct.calc_a_orig cfg in
  let live = Construct.calc_live cfg in
  let cfg = Construct.insert_phis_pruned live (module Dom) a_orig cfg in
  let cfg = Construct.rename_variables (module Dom) cfg in
  let expected =
    let open Normalize.Target in
    let open Normalize.Cfg in
    unfocus
    @@ instruction (assign ~src:(Const 1L) ~dest:(reg' "i" 1))
    @@ instruction (assign ~src:(Const 1L) ~dest:(reg' "j" 1))
    @@ instruction (assign ~src:(Const 0L) ~dest:(reg' "k" 1))
    @@ branch ~args:[ reg' "j" 1; reg' "k" 1 ] (1, "label1")
    @@ label ~args:[ name' "j" 2; name' "k" 2 ] (1, "label1")
    @@ cbranch
         ~args:[ reg' "k" 2; Const 100L ]
         LT ~ifso:(2, "label2") ~ifnot:(3, "label3")
    @@ label (2, "label2")
    @@ cbranch
         ~args:[ reg' "j" 2; Const 20L ]
         LT ~ifso:(4, "label4") ~ifnot:(5, "label5")
    @@ label (3, "label3")
    @@ instruction (assign ~src:(reg' "j" 2) ~dest:(reg' "result" 1))
    @@ exit
    @@ label (4, "label4")
    @@ instruction (assign ~src:(reg' "i" 1) ~dest:(reg' "j" 3))
    @@ instruction
         (bop Add ~dest:(reg' "tmp0" 1) ~src1:(reg' "k" 2) ~src2:(Const 1L))
    @@ instruction (assign ~src:(reg' "tmp0" 1) ~dest:(reg' "k" 3))
    @@ branch ~args:[ reg' "j" 3; reg' "k" 3 ] (1, "label1")
    @@ label (5, "label5")
    @@ instruction (assign ~src:(reg' "k" 2) ~dest:(reg' "j" 4))
    @@ instruction
         (bop Add ~dest:(reg' "tmp1" 1) ~src1:(reg' "k" 2) ~src2:(Const 2L))
    @@ instruction (assign ~src:(reg' "tmp1" 1) ~dest:(reg' "k" 4))
    @@ branch ~args:[ reg' "j" 4; reg' "k" 4 ] (1, "label1")
    @@ focus_entry empty
  in
  (check Normalize.Cfg.(testable pp_graph equal_graph))
    "Produces proper graph" expected cfg

let test_pruned () =
  let ast =
    Ast.Group
      [
        Declare ("i", TInteger64);
        If
          ( Bop (Lt, Var "i", Int 2L),
            Assign (Var "y", Int 1L),
            Assign (Var "y", Var "x") );
        If
          ( Bop (Lt, Var "i", Int 2L),
            Assign (Var "z", Int 1L),
            Assign (Var "z", Var "x") );
        Declare ("result", TInteger64);
        Assign (Var "result", Var "z");
      ]
  in
  let _, ast =
    let venv =
      List.fold_left
        (fun m v -> Check.M.add v Ast.TInteger64 m)
        Check.M.empty [ "i"; "x"; "y"; "z" ]
    in
    Check.(check_stmt M.empty venv M.empty ast)
  in
  let module Fresh = Normalize.Fresh () in
  let _, cfg = Normalize.normalize (module Fresh) [] ast in
  let extra = Normalize.Cfg.precalculate_edges cfg in
  let module Extra = (val extra) in
  let module Dom = Dominator.Make (Normalize.Cfg) (Extra) in
  let a_orig = Construct.calc_a_orig cfg in
  let live = Construct.calc_live cfg in
  let cfg = Construct.insert_phis_pruned live (module Dom) a_orig cfg in
  let cfg = Construct.rename_variables (module Dom) cfg in
  let expected =
    let open Normalize.Target in
    let open Normalize.Cfg in
    unfocus
    @@ cbranch
         ~args:[ reg' "i" 0; Const 2L ]
         LT ~ifso:(1, "label1") ~ifnot:(2, "label2")
    @@ label (1, "label1")
    @@ instruction (assign ~src:(Const 1L) ~dest:(reg' "y" 1))
    @@ branch (3, "label3")
    @@ label (2, "label2")
    @@ instruction (assign ~src:(reg' "x" 0) ~dest:(reg' "y" 2))
    @@ branch (3, "label3")
    @@ label (3, "label3")
    @@ cbranch
         ~args:[ reg' "i" 0; Const 2L ]
         LT ~ifso:(4, "label4") ~ifnot:(5, "label5")
    @@ label (4, "label4")
    @@ instruction (assign ~src:(Const 1L) ~dest:(reg' "z" 1))
    @@ branch ~args:[ reg' "z" 1 ] (6, "label6")
    @@ label (5, "label5")
    @@ instruction (assign ~src:(reg' "x" 0) ~dest:(reg' "z" 2))
    @@ branch ~args:[ reg' "z" 2 ] (6, "label6")
    @@ label ~args:[ name' "z" 3 ] (6, "label6")
    @@ instruction (assign ~src:(reg' "z" 3) ~dest:(reg' "result" 1))
    @@ focus_entry empty
  in
  (check Normalize.Cfg.(testable pp_graph equal_graph))
    "Produces proper graph" expected cfg

let _ =
  run "Test SSA construction for zipper CFG"
    [
      ( "Tests proper output",
        [
          test_case "figure 19.2" `Quick test_figure_19_2;
          test_case "figure 19.3" `Quick test_figure_19_3;
          test_case "figure 19.4" `Quick test_figure_19_4;
          test_case "pruned" `Quick test_pruned;
        ] );
    ]
