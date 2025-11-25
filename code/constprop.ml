open Ll
open Datastructures

(* The lattice of symbolic constants ---------------------------------------- *)
module SymConst =
  struct
    type t = NonConst           (* Uid may take on multiple values at runtime *)
           | Const of int64     (* Uid will always evaluate to const i64 or i1 *)
           | UndefConst         (* Uid is not defined at the point *)

    let compare s t =
      match (s, t) with
      | (Const i, Const j) -> Int64.compare i j
      | (NonConst, NonConst) | (UndefConst, UndefConst) -> 0
      | (NonConst, _) | (_, UndefConst) -> 1
      | (UndefConst, _) | (_, NonConst) -> -1

    let to_string : t -> string = function
      | NonConst -> "NonConst"
      | Const i -> Printf.sprintf "Const (%LdL)" i
      | UndefConst -> "UndefConst"

    
  end

(* The analysis computes, at each program point, which UIDs in scope will evaluate 
   to integer constants *)
type fact = SymConst.t UidM.t



(* flow function across Ll instructions ------------------------------------- *)
(* - Uid of a binop or icmp with const arguments is constant-out
   - Uid of a binop or icmp with an UndefConst argument is UndefConst-out
   - Uid of a binop or icmp with an NonConst argument is NonConst-out
   - Uid of stores and void calls are UndefConst-out
   - Uid of all other instructions are NonConst-out
 *)
let insn_flow (u,i:uid * insn) (d:fact) : fact =
  let open SymConst in
  (* Helper to get the constant value of an operand *)
  let operand_const (op:operand) : SymConst.t =
    match op with
    | Const c -> Const c
    | Id uid -> UidM.find_or UndefConst d uid
    | _ -> NonConst  (* Null, Gid are non-constant *)
  in
  (* Helper to evaluate binary operations on constants *)
  let eval_binop (bop:bop) (c1:int64) (c2:int64) : int64 =
    let open Int64 in
    match bop with
    | Add -> add c1 c2
    | Sub -> sub c1 c2
    | Mul -> mul c1 c2
    | Shl -> shift_left c1 (to_int c2)
    | Lshr -> shift_right_logical c1 (to_int c2)
    | Ashr -> shift_right c1 (to_int c2)
    | And -> logand c1 c2
    | Or -> logor c1 c2
    | Xor -> logxor c1 c2
  in
  (* Helper to evaluate comparisons on constants *)
  let eval_icmp (cnd:cnd) (c1:int64) (c2:int64) : int64 =
    let result = match cnd with
    | Eq -> c1 = c2
    | Ne -> c1 <> c2
    | Slt -> c1 < c2
    | Sle -> c1 <= c2
    | Sgt -> c1 > c2
    | Sge -> c1 >= c2
    in if result then 1L else 0L
  in
  match i with
  | Binop (bop, _, op1, op2) ->
      let v1 = operand_const op1 in
      let v2 = operand_const op2 in
      (match v1, v2 with
       | Const c1, Const c2 -> UidM.add u (Const (eval_binop bop c1 c2)) d
       | UndefConst, _ | _, UndefConst -> UidM.add u UndefConst d
       | NonConst, _ | _, NonConst -> UidM.add u NonConst d)
  | Icmp (cnd, _, op1, op2) ->
      let v1 = operand_const op1 in
      let v2 = operand_const op2 in
      (match v1, v2 with
       | Const c1, Const c2 -> UidM.add u (Const (eval_icmp cnd c1 c2)) d
       | UndefConst, _ | _, UndefConst -> UidM.add u UndefConst d
       | NonConst, _ | _, NonConst -> UidM.add u NonConst d)
  | Store _ -> UidM.add u UndefConst d
  | Call (Void, _, _) -> UidM.add u UndefConst d
  | _ -> UidM.add u NonConst d

(* The flow function across terminators is trivial: they never change const info *)
let terminator_flow (t:terminator) (d:fact) : fact = d

(* module for instantiating the generic framework --------------------------- *)
module Fact =
  struct
    type t = fact
    let forwards = true

    let insn_flow = insn_flow
    let terminator_flow = terminator_flow
    
    let normalize : fact -> fact = 
      UidM.filter (fun _ v -> v != SymConst.UndefConst)

    let compare (d:fact) (e:fact) : int  = 
      UidM.compare SymConst.compare (normalize d) (normalize e)

    let to_string : fact -> string =
      UidM.to_string (fun _ v -> SymConst.to_string v)

    (* The constprop analysis should take the meet over predecessors to compute the
       flow into a node. You may find the UidM.merge function useful *)
    let combine (ds:fact list) : fact =
      (* Helper to take the meet of two SymConst values *)
      let meet_const (c1:SymConst.t) (c2:SymConst.t) : SymConst.t =
        match c1, c2 with
        | UndefConst, x | x, UndefConst -> x  (* UndefConst is bottom *)
        | Const i, Const j when i = j -> Const i  (* Same constant *)
        | Const _, Const _ -> NonConst  (* Different constants *)
        | NonConst, _ | _, NonConst -> NonConst  (* NonConst is top *)
      in
      (* Merge function for combining two facts *)
      let merge_facts (f1:fact) (f2:fact) : fact =
        UidM.merge (fun _ v1_opt v2_opt ->
          match v1_opt, v2_opt with
          | None, None -> None
          | Some v, None | None, Some v -> Some v
          | Some v1, Some v2 -> Some (meet_const v1 v2)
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
     in the function to UndefConst *)
  let init l = UidM.empty in

  (* the flow into the entry node should indicate that any parameter to the
     function is not a constant *)
  let cp_in = List.fold_right 
    (fun (u,_) -> UidM.add u SymConst.NonConst)
    g.Cfg.args UidM.empty 
  in
  let fg = Graph.of_cfg init cp_in g in
  Solver.solve fg


(* run constant propagation on a cfg given analysis results ----------------- *)
(* HINT: your cp_block implementation will probably rely on several helper 
   functions.                                                                 *)
let run (cg:Graph.t) (cfg:Cfg.t) : Cfg.t =
  let open SymConst in
  

  let cp_block (l:Ll.lbl) (cfg:Cfg.t) : Cfg.t =
    let b = Cfg.block cfg l in
    let cb = Graph.uid_out cg l in

    (* Helper to replace an operand with a constant if possible *)
    let cp_operand (op:operand) (uid:uid) : operand =
      match op with
      | Id id ->
          let fact_map = cb uid in
          let const_val = UidM.find_or UndefConst fact_map id in
          (match const_val with
           | Const c -> Const c
           | _ -> op)
      | _ -> op
    in

    (* Process each instruction, replacing operands with constants *)
    let cp_insn ((uid, insn):uid * insn) : uid * insn =
      let insn' = match insn with
        | Binop (bop, ty, op1, op2) ->
            Binop (bop, ty, cp_operand op1 uid, cp_operand op2 uid)
        | Icmp (cnd, ty, op1, op2) ->
            Icmp (cnd, ty, cp_operand op1 uid, cp_operand op2 uid)
        | Load (ty, op) ->
            Load (ty, cp_operand op uid)
        | Store (ty, op1, op2) ->
            Store (ty, cp_operand op1 uid, cp_operand op2 uid)
        | Call (ty, op, args) ->
            let args' = List.map (fun (t, o) -> (t, cp_operand o uid)) args in
            Call (ty, cp_operand op uid, args')
        | Bitcast (ty1, op, ty2) ->
            Bitcast (ty1, cp_operand op uid, ty2)
        | Gep (ty, op, ops) ->
            let ops' = List.map (fun o -> cp_operand o uid) ops in
            Gep (ty, cp_operand op uid, ops')
        | Alloca ty -> Alloca ty
      in
      (uid, insn')
    in

    (* Process terminator *)
    let cp_term ((uid, term):uid * terminator) : uid * terminator =
      let term' = match term with
        | Ret (ty, Some op) -> Ret (ty, Some (cp_operand op uid))
        | Cbr (op, lbl1, lbl2) -> Cbr (cp_operand op uid, lbl1, lbl2)
        | Ret (ty, None) -> Ret (ty, None)
        | Br lbl -> Br lbl
      in
      (uid, term')
    in

    let insns' = List.map cp_insn b.insns in
    let term' = cp_term b.term in
    let b' = { insns = insns'; term = term' } in
    Cfg.add_block l b' cfg
  in

  LblS.fold cp_block (Cfg.nodes cfg) cfg
