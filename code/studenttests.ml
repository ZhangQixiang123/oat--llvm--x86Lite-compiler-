open Assert
open Driver
open Backend
open Registers

(* These tests are provided by you -- they will be graded manually *)

(* You should also add additional test cases here to help you   *)
(* debug your program.                                          *)

(* Custom assertion to compare greedy vs better register allocation *)
let assert_better_beats_greedy (path: string) : assertion =
  fun () ->
    let oat_ast = parse_oat_file path in
    let ll_ast = Frontend.cmp_prog oat_ast in

    (* Compile with greedy *)
    let _ = Backend.set_liveness "dataflow" in
    let _ = Backend.set_regalloc "greedy" in
    let x86_greedy = Backend.compile_prog ll_ast in
    let mem_greedy = Registers.memop_of_prog x86_greedy in
    let _, size_greedy = Registers.histogram_of_prog x86_greedy in

    (* Compile with better *)
    let _ = Backend.set_regalloc "better" in
    let x86_better = Backend.compile_prog ll_ast in
    let mem_better = Registers.memop_of_prog x86_better in
    let _, size_better = Registers.histogram_of_prog x86_better in

    (* Print comparison for visibility *)
    let _ = Printf.printf "Greedy: mem_ops=%d size=%d | Better: mem_ops=%d size=%d\n"
              mem_greedy size_greedy mem_better size_better in

    (* Assert that better is actually better (fewer mem ops OR smaller size) *)
    if mem_better < mem_greedy || size_better < size_greedy then
      ()
    else
      failwith (Printf.sprintf
        "Better allocator did not beat greedy! Greedy: mem=%d size=%d, Better: mem=%d size=%d"
        mem_greedy size_greedy mem_better size_better)

let provided_tests : suite = [
  Test ("Turing Machine Simulator - Register Allocation Quality", [
    ("5-tape TM simulator: better vs greedy comparison",
     assert_better_beats_greedy "turing_machine_test.oat")
  ]);
]
