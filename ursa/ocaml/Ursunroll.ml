(* Ursa Major: full unrolling of the loops of a hardware function whose
   trip count is a compile-time constant (HWUnroll.unroll, -fhw-fast
   prototype, -fhw-unroll).

   HLS compilers unroll small constant loops (LegUp and Vivado on a
   pragma or under a size threshold, Bambu through GCC/Clang's
   unroller).  In a unit, the unrolled copies are straight-line code.
   Their induction variables, and so their array indices and addresses,
   become constants once constant propagation has run.  The chaining and
   the load ports of -fhw-fast can then issue the loads of several
   iterations in the same cycle.  The pass runs on the RTL that RTLgen
   produced (after HWInline), before CompCert's RTL optimizations, which
   do that constant folding.

   A loop is unrolled when:
   - it is a natural loop with one back edge (latch -> header) and no
     loop inside it (the innermost loops go first; the pass repeats);
   - it has a single exit edge, from a conditional branch X that runs in
     every iteration (X dominates the latch), and the loop contains no
     return or jump table;
   - simulating the instructions of the iteration's dominator chain,
     header to latch, from the constants defined just before the loop,
     decides X every time and leaves the loop within 256 iterations.
     CompCert's abstract evaluator (ValueAOp) does the evaluation, and
     its results are used only when exact (I or L).  A register that
     some other instruction of the loop defines counts as unknown;
   - the unrolled code (trip count + 1 copies of the loop) is at most N
     instructions (-fhw-unroll=N).

   The copies keep the loop's registers and instructions.  In copy t, X
   becomes a jump to the in-loop successor (t < T) or to the exit
   (t = T).  The latch of copy t goes to the header of copy t+1.  Copy T
   after X is unreachable and is dropped by renumbering.

   Untrusted: the result is a certificate (HWUnroll.v), i.e. for each
   node of the unrolled function the node of the original function that
   it copies, its successors, and the constants known before it
   (HWKnown.v).  HWUnroll builds the unrolled code from the certificate
   and checks it (proved in HWUnrollproof.v). *)

open Maps
open RTL

let budget = ref 0   (* -fhw-unroll=N; 0: off *)
let max_trip = 256

let pos = Camlcoq.P.of_int
let posi = Camlcoq.P.to_int

let map_succ f = function
  | Inop s -> Inop (f s)
  | Iop (op, a, r, s) -> Iop (op, a, r, f s)
  | Iload (c, ad, a, r, s) -> Iload (c, ad, a, r, f s)
  | Istore (c, ad, a, r, s) -> Istore (c, ad, a, r, f s)
  | Icall (sg, fn, a, r, s) -> Icall (sg, fn, a, r, f s)
  | Ibuiltin (ef, a, r, s) -> Ibuiltin (ef, a, r, f s)
  | Icond (c, a, s1, s2) -> Icond (c, a, f s1, f s2)
  | Ijumptable (r, l) -> Ijumptable (r, List.map f l)
  | i -> i

let rec res_regs = function
  | AST.BR r -> [r]
  | AST.BR_none -> []
  | AST.BR_splitlong (a, b) -> res_regs a @ res_regs b

let defs = function
  | Iop (_, _, r, _) | Iload (_, _, _, r, _) | Icall (_, _, _, r, _) -> [r]
  | Ibuiltin (_, _, r, _) -> res_regs r
  | _ -> []

(* The reachable nodes in reverse postorder, their predecessors and
   immediate dominators (Cooper, Harvey and Kennedy). *)
type cfg = {
  code : code;
  rpo : int list;
  order : (int, int) Hashtbl.t;           (* node -> rpo index *)
  preds : (int, int list) Hashtbl.t;
  idom : (int, int) Hashtbl.t;
}

let instr code n = PTree.get (pos n) code
let succs code n =
  match instr code n with Some i -> List.map posi (successors_instr i) | None -> []

let analyse code entry =
  let seen = Hashtbl.create 97 and post = ref [] in
  let rec dfs n =
    if not (Hashtbl.mem seen n) then begin
      Hashtbl.replace seen n ();
      List.iter dfs (succs code n);
      post := n :: !post
    end in
  dfs entry;
  let rpo = !post in
  let order = Hashtbl.create 97 in
  List.iteri (fun i n -> Hashtbl.replace order n i) rpo;
  let preds = Hashtbl.create 97 in
  List.iter (fun n ->
      List.iter (fun s ->
          Hashtbl.replace preds s (n :: (try Hashtbl.find preds s with Not_found -> [])))
        (succs code n)) rpo;
  let idom = Hashtbl.create 97 in
  Hashtbl.replace idom entry entry;
  let rec intersect a b =
    if a = b then a
    else if Hashtbl.find order a > Hashtbl.find order b then intersect (Hashtbl.find idom a) b
    else intersect a (Hashtbl.find idom b) in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter (fun n ->
        if n <> entry then begin
          let ps = List.filter (Hashtbl.mem idom)
              (try Hashtbl.find preds n with Not_found -> []) in
          match ps with
          | [] -> ()
          | p :: rest ->
              let d = List.fold_left intersect p rest in
              if Hashtbl.find_opt idom n <> Some d then begin
                Hashtbl.replace idom n d; changed := true
              end
        end) rpo
  done;
  { code; rpo; order; preds; idom }

let rec dominates g a b =
  a = b || (let d = Hashtbl.find g.idom b in d <> b && dominates g a d)

(* the natural loop of the back edge latch -> h *)
let loop_body g h latch =
  let body = Hashtbl.create 17 in
  Hashtbl.replace body h ();
  let rec back n =
    if not (Hashtbl.mem body n) then begin
      Hashtbl.replace body n ();
      List.iter back (try Hashtbl.find g.preds n with Not_found -> [])
    end in
  back latch;
  body

let known_value = function
  | ValueDomain.I _ | ValueDomain.L _ as v -> Some v
  | _ -> None

(* Evaluate [i] on the known registers [env] (registers in [unknown]
   never count as known). *)
let step env unknown i =
  let get r = if Hashtbl.mem unknown r then None else Hashtbl.find_opt env r in
  match i with
  | Iop (op, args, r, _) ->
      let vs = List.map get args in
      (if List.for_all (fun v -> v <> None) vs then
         match known_value (ValueAOp.eval_static_operation op
                              (List.map Option.get vs)) with
         | Some v -> Hashtbl.replace env r v
         | None -> Hashtbl.remove env r
       else Hashtbl.remove env r)
  | i -> List.iter (Hashtbl.remove env) (defs i)

let decide env unknown cond args =
  let get r = if Hashtbl.mem unknown r then None else Hashtbl.find_opt env r in
  let vs = List.map get args in
  if List.for_all (fun v -> v <> None) vs then
    match ValueAOp.eval_static_condition cond (List.map Option.get vs) with
    | ValueDomain.Just b -> Some b
    | _ -> None
  else None

(* Try to unroll the loop with header [h]; the new code, or None. *)
let try_loop g orig entry h latch =
  let body = loop_body g h latch in
  let nodes = Hashtbl.fold (fun n () l -> n :: l) body [] in
  let size = List.length nodes in
  let inside n = Hashtbl.mem body n in
  (* no inner loop: no other back edge inside *)
  let inner = List.exists (fun n ->
      List.exists (fun s -> inside s && dominates g s n && not (n = latch && s = h))
        (succs g.code n)) nodes in
  let bad = List.exists (fun n ->
      match instr g.code n with
      | Some (Ireturn _ | Itailcall _ | Ijumptable _) | None -> true
      | _ -> false) nodes in
  let exits = List.concat_map (fun n ->
      List.filter_map (fun s -> if inside s then None else Some (n, s)) (succs g.code n)) nodes in
  let outside_preds = List.filter (fun p -> not (inside p))
      (try Hashtbl.find g.preds h with Not_found -> []) in
  match exits, outside_preds with
  | [(x, e)], [pre] when not inner && not bad && dominates g x latch ->
      (match instr g.code x with
       | Some (Icond (cond, args, s1, s2)) ->
           (* the dominator chain of the latch, header first *)
           let rec chain n acc = if n = h then h :: acc else chain (Hashtbl.find g.idom n) (n :: acc) in
           let ch = chain latch [] in
           let on_chain = Hashtbl.create 17 in
           List.iter (fun n -> Hashtbl.replace on_chain n ()) ch;
           let unknown = Hashtbl.create 17 in
           List.iter (fun n ->
               if not (Hashtbl.mem on_chain n) then
                 match instr g.code n with
                 | Some i -> List.iter (fun r -> Hashtbl.replace unknown r ()) (defs i)
                 | None -> ()) nodes;
           (* the constants before the loop: the straight run of nodes
              with a single predecessor that ends at [pre] *)
           let rec run n acc k =
             let acc = n :: acc in
             if k = 0 then acc else
             match Hashtbl.find_opt g.preds n with
             | Some [p] when not (inside p) && not (List.mem p acc) -> run p acc (k - 1)
             | _ -> acc in
           let env = Hashtbl.create 17 in
           List.iter (fun n ->
               match instr g.code n with Some i -> step env (Hashtbl.create 1) i | None -> ())
             (run pre [] 64);
           let stay_if b = if b then s1 else s2 in
           let rec sim t =
             if t > max_trip then None else
             let rec walk = function
               | [] -> sim (t + 1)
               | n :: rest when n = x ->
                   (match decide env unknown cond args with
                    | None -> None
                    | Some b -> if inside (posi (stay_if b)) then walk rest else Some (t, b))
               | n :: rest ->
                   (match instr g.code n with Some i -> step env unknown i | None -> ());
                   walk rest in
             walk ch in
           (match sim 0 with
            (* many small loops (inlined callees) add up: the function
               stays under 4 times the budget as a whole *)
            | Some (trip, b_exit) when (trip + 1) * size <= !budget
                                       && List.length g.rpo + trip * size <= 4 * !budget ->
                let stay = posi (stay_if (not b_exit)) in
                let next = ref (1 + List.fold_left max 0
                                  (List.map (fun (n, _) -> posi n) (PTree.elements g.code))) in
                let ids = Hashtbl.create 97 in
                for t = 0 to trip do
                  List.iter (fun n ->
                      Hashtbl.replace ids (t, n) !next;
                      Hashtbl.replace orig !next (Hashtbl.find orig n);
                      incr next) nodes
                done;
                let id t n = pos (Hashtbl.find ids (t, n)) in
                let code = List.fold_left (fun c n -> PTree.remove (pos n) c) g.code nodes in
                let code = ref code in
                for t = 0 to trip do
                  List.iter (fun n ->
                      let i = Option.get (instr g.code n) in
                      let i' =
                        if n = x then
                          Inop (if t = trip then pos e
                                else if n = latch && stay = h then id (t + 1) h
                                else id t stay)
                        else map_succ (fun s ->
                            let s = posi s in
                            if n = latch && s = h then (if t < trip then id (t + 1) h else pos e)
                            else id t s) i in
                      code := PTree.set (id t n) i' !code) nodes
                done;
                let code = PTree.set (pos pre)
                    (map_succ (fun s -> if posi s = h then id 0 h else s)
                       (Option.get (instr g.code pre))) !code in
                let entry' = if entry = h then Hashtbl.find ids (0, h) else entry in
                Some (code, entry')
            | _ -> None)
       | _ -> None)
  | _ -> None

(* The constants known before each reachable node: a forward dataflow
   analysis with HWKnown.transfer, where a join keeps the constants on
   which its predecessors agree. *)
let constants (f: coq_function) orig g entry =
  let kin : (int, HWKnown.known) Hashtbl.t = Hashtbl.create 997 in
  Hashtbl.replace kin entry PTree.empty;
  let join k k' =
    PTree.fold (fun acc r v ->
        match PTree.get r k' with
        | Some v' when HWKnown.ceq v v' -> acc
        | _ -> PTree.remove r acc) k k in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter (fun n ->
        match Hashtbl.find_opt kin n, PTree.get (pos (Hashtbl.find orig n)) f.fn_code with
        | Some k, Some i ->
            let k1 = HWKnown.transfer k i in
            List.iter (fun s ->
                match Hashtbl.find_opt kin s with
                | None -> Hashtbl.replace kin s k1; changed := true
                | Some k0 ->
                    if not (HWKnown.weaker k0 k1) then begin
                      Hashtbl.replace kin s (join k0 k1); changed := true
                    end) (succs g.code n)
        | _ -> ()) g.rpo
  done;
  kin

let unroll (f: coq_function) : (HWUnrollCert.cert * node) option =
  if !budget <= 0 then None else begin
    let code = ref f.fn_code and entry = ref (posi f.fn_entrypoint) in
    let orig = Hashtbl.create 997 in   (* node -> the node of [f] that it copies *)
    List.iter (fun (n, _) -> Hashtbl.replace orig (posi n) (posi n)) (PTree.elements f.fn_code);
    let tried = Hashtbl.create 17 in   (* headers that failed, by node *)
    let progress = ref true and fuel = ref 64 and unrolled = ref false in
    while !progress && !fuel > 0 do
      progress := false; decr fuel;
      let g = analyse !code !entry in
      let backs = List.concat_map (fun n ->
          List.filter_map (fun s -> if dominates g s n then Some (s, n) else None)
            (succs g.code n)) g.rpo in
      let headers = List.sort_uniq compare (List.map fst backs) in
      (* innermost first: deepest headers in rpo order come last *)
      let headers = List.rev headers in
      (try
         List.iter (fun h ->
             match List.filter (fun (h', _) -> h' = h) backs with
             | [(_, latch)] when not (Hashtbl.mem tried h) ->
                 (match try_loop g orig !entry h latch with
                  | Some (c, e) ->
                      code := c; entry := e; progress := true; unrolled := true;
                      Hashtbl.reset tried; raise Exit
                  | None -> Hashtbl.replace tried h ())
             | _ -> ()) headers
       with Exit -> ())
    done;
    if not !unrolled then None else begin
      let g = analyse !code !entry in
      let kin = constants f orig g !entry in
      let cert = List.fold_left (fun c n ->
          let ss = List.map pos (succs g.code n) in
          PTree.set (pos n) ((pos (Hashtbl.find orig n), ss), Hashtbl.find kin n) c)
          PTree.empty g.rpo in
      if Sys.getenv_opt "URSA_UNROLL_DEBUG" <> None then
        Printf.eprintf "hw-unroll: %d -> %d instructions%s\n%!"
          (List.length (PTree.elements f.fn_code)) (List.length g.rpo)
          (if HWUnrollCert.check f cert (pos !entry) then "" else " (REFUSED by the check)");
      Some (cert, pos !entry)
    end
  end
