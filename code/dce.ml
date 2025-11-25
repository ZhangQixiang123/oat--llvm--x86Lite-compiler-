(** Dead Code Elimination  *)
open Ll
open Datastructures


(* expose a top-level analysis operation ------------------------------------ *)
(* TASK: This function should optimize a block by removing dead instructions
   - lb: a function from uids to the live-OUT set at the 
     corresponding program point
   - ab: the alias map flowing IN to each program point in the block
   - b: the current ll block

   Note: 
     Call instructions are never considered to be dead (they might produce
     side effects)

     Store instructions are not dead if the pointer written to is live _or_
     the pointer written to may be aliased.

     Other instructions are dead if the value they compute is not live.

   Hint: Consider using List.filter
 *)
let dce_block (lb:uid -> Liveness.Fact.t)
              (ab:uid -> Alias.fact)
              (b:Ll.block) : Ll.block =
  let is_dead (u:uid) (i:insn) : bool =
    let live_set = lb u in
    match i with
    | Call _ -> false  (* Never remove calls (side effects) *)
    | Store (_, _, ptr_op) ->
        (* Store is dead only if pointer is unique AND not live *)
        (match ptr_op with
         | Id ptr_uid ->
             let alias_map = ab u in
             let ptr_status = UidM.find_or Alias.SymPtr.UndefAlias alias_map ptr_uid in
             (ptr_status = Alias.SymPtr.Unique) && not (UidS.mem ptr_uid live_set)
         | _ -> false)  (* Conservative: keep stores to non-ID pointers *)
    | _ ->
        (* Other instructions are dead if the UID they define is not live *)
        not (UidS.mem u live_set)
  in
  let live_insns = List.filter (fun (u, i) -> not (is_dead u i)) b.insns in
  { insns = live_insns; term = b.term }

let run (lg:Liveness.Graph.t) (ag:Alias.Graph.t) (cfg:Cfg.t) : Cfg.t =

  LblS.fold (fun l cfg ->
    let b = Cfg.block cfg l in

    (* compute liveness at each program point for the block *)
    let lb = Liveness.Graph.uid_out lg l in

    (* compute aliases at each program point for the block *)
    let ab = Alias.Graph.uid_in ag l in 

    (* compute optimized block *)
    let b' = dce_block lb ab b in
    Cfg.add_block l b' cfg
  ) (Cfg.nodes cfg) cfg

