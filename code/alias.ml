(** Alias Analysis *)

open Ll
open Datastructures

(* The lattice of abstract pointers ----------------------------------------- *)
module SymPtr =
  struct
    type t = MayAlias           (* uid names a pointer that may be aliased *)
           | Unique             (* uid is the unique name for a pointer *)
           | UndefAlias         (* uid is not in scope or not a pointer *)

    let compare : t -> t -> int = Stdlib.compare

    let to_string = function
      | MayAlias -> "MayAlias"
      | Unique -> "Unique"
      | UndefAlias -> "UndefAlias"

  end

(* The analysis computes, at each program point, which UIDs in scope are a *unique* name
   for a stack slot and which may have aliases. *)
type fact = SymPtr.t UidM.t

(* flow function across Ll instructions ------------------------------------- *)
(* TASK: complete the flow function for alias analysis. 

   - After an alloca, the defined UID is the unique name for a stack slot
   - A pointer returned by a load, call, bitcast, or GEP may be aliased
   - A pointer passed as an argument to a call, bitcast, GEP, or store
     (as the value being stored) may be aliased
   - Other instructions do not define pointers

 *)
let insn_flow ((u,i):uid * insn) (d:fact) : fact =
  (* Helper to mark an operand as MayAlias if it's already a tracked pointer *)
  let mark_alias op d = match op with
    | Id uid when UidM.mem uid d ->
        (* Only mark as MayAlias if it's already tracked (i.e., it's a pointer) *)
        UidM.add uid SymPtr.MayAlias d
    | _ -> d
  in
  (* Helper to check if a type is a pointer *)
  let is_ptr_ty = function
    | Ptr _ -> true
    | _ -> false
  in
  match i with
  | Alloca _ -> UidM.add u SymPtr.Unique d
  | Load (ptr_ty, _) ->
      (* Load (Ptr ty, op) loads a value of type ty from a pointer of type Ptr ty *)
      (match ptr_ty with
       | Ptr ty when is_ptr_ty ty -> UidM.add u SymPtr.MayAlias d
       | _ -> d)
  | Call (ty, _, _) ->
      (* Call returns type ty *)
      if is_ptr_ty ty then UidM.add u SymPtr.MayAlias d else d
  | Bitcast (_, op, dest_ty) ->
      (* Bitcast returns dest_ty *)
      let d' = mark_alias op d in
      if is_ptr_ty dest_ty then UidM.add u SymPtr.MayAlias d' else d'
  | Gep (_, op, _) ->
      (* GEP always returns a pointer *)
      let d' = mark_alias op d in
      UidM.add u SymPtr.MayAlias d'
  | Store (_, val_op, _) -> mark_alias val_op d
  | Binop _ | Icmp _ -> d  (* Non-pointer instructions don't modify alias facts *)


(* The flow function across terminators is trivial: they never change alias info *)
let terminator_flow t (d:fact) : fact = d

(* module for instantiating the generic framework --------------------------- *)
module Fact =
  struct
    type t = fact
    let forwards = true

    let insn_flow = insn_flow
    let terminator_flow = terminator_flow
    
    (* UndefAlias is logically the same as not having a mapping in the fact. To
       compare dataflow facts, we first remove all of these *)
    let normalize : fact -> fact = 
      UidM.filter (fun _ v -> v != SymPtr.UndefAlias)

    let compare (d:fact) (e:fact) : int = 
      UidM.compare SymPtr.compare (normalize d) (normalize e)

    let to_string : fact -> string =
      UidM.to_string (fun _ v -> SymPtr.to_string v)

    (* TASK: complete the "combine" operation for alias analysis.

       The alias analysis should take the meet over predecessors to compute the
       flow into a node. You may find the UidM.merge function useful.

       It may be useful to define a helper function that knows how to take the
       meet of two SymPtr.t facts.
    *)
    let combine (ds:fact list) : fact =
      (* Helper to take the meet of two SymPtr values *)
      let meet_ptr (p1:SymPtr.t) (p2:SymPtr.t) : SymPtr.t =
        match p1, p2 with
        | UndefAlias, x | x, UndefAlias -> x
        | Unique, Unique -> Unique
        | MayAlias, _ | _, MayAlias -> MayAlias
      in
      (* Merge function for combining two facts *)
      let merge_facts (f1:fact) (f2:fact) : fact =
        UidM.merge (fun _ v1_opt v2_opt ->
          match v1_opt, v2_opt with
          | None, None -> None
          | Some v, None | None, Some v -> Some v
          | Some v1, Some v2 -> Some (meet_ptr v1 v2)
        ) f1 f2
      in
      List.fold_left merge_facts UidM.empty ds
  end

(* instantiate the general framework ---------------------------------------- *)
module Graph = Cfg.AsGraph (Fact)
module Solver = Solver.Make (Fact) (Graph)

(* expose a top-level analysis operation ------------------------------------ *)
let analyze (g:Cfg.t) : Graph.t =
  (* the analysis starts with every node set to bottom (the map of every uid 
     in the function to UndefAlias *)
  let init l = UidM.empty in

  (* the flow into the entry node should indicate that any pointer parameter 
     to the function may be aliased *)
  let alias_in = 
    List.fold_right 
      (fun (u,t) -> match t with
                    | Ptr _ -> UidM.add u SymPtr.MayAlias
                    | _ -> fun m -> m) 
      g.Cfg.args UidM.empty 
  in
  let fg = Graph.of_cfg init alias_in g in
  Solver.solve fg

