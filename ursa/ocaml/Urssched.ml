(* Ursa Major: list scheduling of a hardware function's straight-line
   code (HWSched.schedule, -fhw-fast prototype, -fhw-sched).

   HWFast chains a basic block into one cycle and issues its loads on the
   load ports, but it must stop where an instruction needs a value that
   is still in flight.  The code CompCert produces interleaves loads and
   their uses (load, shift, load, shift, ...), so a block would stop at
   the first use.  Like the schedulers of Bambu and LegUp, this pass
   reorders each straight-line run (Iop, Iload, Istore and Inop nodes,
   each with a single predecessor, the previous node) so that as many
   loads as there are ports issue in each state (schedule_run).

   Runs also contain stores (memory disambiguation, as in LegUp's and
   Bambu's alias analyses).  Register dependences are kept.  A store is
   kept in order with every load and store whose address may overlap
   its own.  CompCert's value analysis (as its CSE uses it:
   ValueDomain.pdisjoint on the abstract addresses) proves that two
   accesses are disjoint, for example two different global arrays.  Two
   loads can always swap.  Within a run, a store that a later store to
   the same address overwrites, with no load in between that may read
   it, is dead and becomes a nop (dead-store elimination).  Registers
   that the run defines more than once are renamed (rename_run), which
   removes the false dependences between unrolled or inlined copies.
   Nodes keep their numbers and successors.  Only the instructions
   move, so the rest of the function (branch targets, the entry) is
   unchanged.

   Untrusted, unverified.  It is used only on the -fhw-fast path. *)

open Maps
open RTL
module P = Camlcoq.P

let enabled = ref false   (* -fhw-sched *)

let uses = function
  | Iop (_, args, _, _) | Iload (_, _, args, _, _) -> args
  | Istore (_, _, args, src, _) -> src :: args
  | _ -> []

let defs = function
  | Iop (_, _, r, _) | Iload (_, _, _, r, _) -> [r]
  | _ -> []

let succ_of = function
  | Inop s | Iop (_, _, _, s) | Iload (_, _, _, _, s) | Istore (_, _, _, _, s) -> Some s
  | _ -> None

let with_succ i s =
  match i with
  | Inop _ -> Inop s
  | Iop (op, args, r, _) -> Iop (op, args, r, s)
  | Iload (c, a, args, r, _) -> Iload (c, a, args, r, s)
  | Istore (c, a, args, r, _) -> Istore (c, a, args, r, s)
  | i -> i

let straight = function Inop _ | Iop _ | Iload _ | Istore _ -> true | _ -> false
let is_load = function Iload _ -> true | _ -> false
let is_store = function Istore _ -> true | _ -> false

(* the abstract address of a memory access: (pointer, size), or None if
   unknown *)
type aaddr = (ValueDomain.aptr * Camlcoq.Z.t) option

let disjoint (a: aaddr) (b: aaddr) =
  match a, b with
  | Some (p, n), Some (q, m) -> ValueDomain.pdisjoint p n q m
  | _ -> false
let is_base = function
  | Iop (Op.Oleal (Op.Aglobal _ | Op.Ainstack _), [], _, _) -> true
  | _ -> false

let inter a b = List.exists (fun x -> List.mem x b) a

(* [j] (earlier) must stay before [i]: a register dependence, or two
   accesses to memory, one a store, that may overlap. *)
let depends (j, aj) (i, ai) =
  inter (defs j) (uses i) || inter (defs j) (defs i) || inter (uses j) (defs i)
  || ((is_store j && (is_load i || is_store i)) || (is_load j && is_store i))
     && not (disjoint aj ai)

(* Dead stores of a run: a store overwritten by a later store of the same
   chunk at the same address (same addressing, same argument registers,
   not redefined in between), with no load in between that may read it. *)
let dead_stores (instrs: instruction array) (addrs: aaddr array) =
  let n = Array.length instrs in
  Array.mapi (fun j i ->
      match i with
      | Istore (c, a, args, _, s) ->
          (* bounded, so that long runs stay linear: past the bound the
             store is kept *)
          let rec scan k =
            if k >= n || k > j + 256 then false else
            match instrs.(k) with
            | Istore (c', a', args', _, _) when c' = c && a' = a && args' = args -> true
            | Iload _ when not (disjoint addrs.(j) addrs.(k)) -> false
            | ik when inter (defs ik) args -> false
            | _ -> scan (k + 1) in
          if scan (j + 1) then Inop s else i
      | i -> i) instrs

(* Register renaming within a run: every definition of a register that
   the run defines again later gets a fresh register, and the uses that
   follow it, up to the next definition, read the fresh register.  The
   last definition keeps the register, so the code after the run is
   unchanged.  This removes the false (write-after-read and
   write-after-write) dependences between the copies of an unrolled loop,
   which reuse the same registers. *)
let rename_run (instrs: instruction array) (fresh: unit -> P.t) =
  let n = Array.length instrs in
  let last = Hashtbl.create 17 in
  Array.iteri (fun k i -> List.iter (fun r -> Hashtbl.replace last r k) (defs i)) instrs;
  let cur = Hashtbl.create 17 in
  let u r = try Hashtbl.find cur r with Not_found -> r in
  let d k r =
    if Hashtbl.find last r > k then begin
      let r' = fresh () in Hashtbl.replace cur r r'; r'
    end else (Hashtbl.remove cur r; r) in
  Array.init n (fun k ->
      match instrs.(k) with
      | Iop (op, args, r, s) -> let args = List.map u args in Iop (op, args, d k r, s)
      | Iload (c, a, args, r, s) -> let args = List.map u args in Iload (c, a, args, d k r, s)
      | Istore (c, a, args, src, s) -> Istore (c, a, List.map u args, u src, s)
      | i -> i)

(* The dependences of a run: for each instruction, the earlier ones that
   must stay before it (the relation [depends], up to transitivity: the
   last definition of each register it reads or writes, the reads of the
   registers it writes since their last definition, and the memory
   accesses it may conflict with).  Linear in the registers, so that
   the runs of unrolled or inlined code (thousands of instructions) stay
   cheap; quadratic only in the memory accesses (a load is checked
   against the earlier stores only). *)
let dependences (instrs: instruction array) (addrs: aaddr array) : int list array =
  let n = Array.length instrs in
  let last_def = Hashtbl.create 64 and readers = Hashtbl.create 64 in
  let loads = ref [] and stores = ref [] in
  let mark = Array.make n (-1) in
  Array.init n (fun i ->
      let ins = instrs.(i) in
      let ps = ref [] in
      let add j = if mark.(j) <> i then (mark.(j) <- i; ps := j :: !ps) in
      List.iter (fun r -> match Hashtbl.find_opt last_def r with Some j -> add j | None -> ()) (uses ins);
      List.iter (fun r ->
          (match Hashtbl.find_opt last_def r with Some j -> add j | None -> ());
          List.iter add (try Hashtbl.find readers r with Not_found -> []))
        (defs ins);
      let check j = if not (disjoint addrs.(j) addrs.(i)) then add j in
      if is_load ins then begin
        List.iter check !stores; loads := i :: !loads
      end else if is_store ins then begin
        List.iter check !stores; List.iter check !loads; stores := i :: !stores
      end;
      List.iter (fun r -> Hashtbl.replace readers r (i :: (try Hashtbl.find readers r with Not_found -> []))) (uses ins);
      List.iter (fun r -> Hashtbl.replace last_def r i; Hashtbl.replace readers r []) (defs ins);
      List.filter (fun j -> j <> i) !ps)

(* A load that HWFast reads from a register slot of the partitioned frame
   (-fhw-partition) costs nothing; every other load waits for memory. *)
let is_mem_load = function
  | Iload (_, Op.Ainstack _, _, _, _) -> !Ursaaux.option_hw_partition = 0
  | Iload _ -> true
  | _ -> false
let is_mem_store = function
  | Istore (_, Op.Ainstack _, _, _, _) -> !Ursaaux.option_hw_partition = 0
  | Istore _ -> true
  | _ -> false

(* Schedule one run: the instructions, in order.

   The order models how HWFast cuts the run into states.  A state chains
   instructions until one reads or writes the result of a load in
   flight; it may issue up to -fhw-load-ports loads, and stores only
   while no load is in flight (up to -fhw-store-ports of them).  So the
   run is emitted segment by segment: first every instruction other
   than a load that is ready (the stores within the port budget), then
   the ready loads, the most critical first, up to the port count.  The
   next segment starts once those loads have answered.  A load is
   critical by the number of loads on its longest dependence path. *)
(* An instruction may move up by at most this many positions: only the
   instructions within the window of the first one not yet emitted are
   candidates.  Without a bound, the independent instructions of an
   unrolled loop all move to the start of the run, and their results, in
   distinct registers after renaming, are all live at once: thousands of
   unit registers. *)
let window = ref 48

let schedule_run (instrs: instruction array) (addrs: aaddr array) : instruction array =
  let n = Array.length instrs in
  let preds = dependences instrs addrs in
  (* [i] needs the value of load [j] (or overwrites its result) *)
  let hard j i =
    is_mem_load instrs.(j)
    && (inter (defs instrs.(j)) (uses instrs.(i)) || inter (defs instrs.(j)) (defs instrs.(i))) in
  let succs = Array.make n [] in
  Array.iteri (fun i ps -> List.iter (fun j -> succs.(j) <- i :: succs.(j)) ps) preds;
  let height = Array.make n 0 in
  for i = n - 1 downto 0 do
    let w = if is_mem_load instrs.(i) then 1 else 0 in
    height.(i) <- List.fold_left (fun h s -> max h (height.(s) + w)) w succs.(i)
  done;
  let lports = max 1 !Ursaaux.option_hw_lports and sports = max 1 !Ursaaux.option_hw_sports in
  let module S = Set.Make (Int) in
  (* the predecessors that keep each instruction from being emitted now *)
  let unsat = Array.map List.length preds in
  (* the instructions with unsat = 0, not emitted, by kind: memory loads,
     memory stores, the others *)
  let rl = ref S.empty and rs = ref S.empty and ro = ref S.empty in
  let set i = if is_mem_load instrs.(i) then rl else if is_mem_store instrs.(i) then rs else ro in
  Array.iteri (fun i u -> if u = 0 then (set i) := S.add i !(set i)) unsat;
  let release i = unsat.(i) <- unsat.(i) - 1; if unsat.(i) = 0 then (set i) := S.add i !(set i) in
  let seg = ref [] in                 (* the loads emitted in this segment *)
  let out = ref [] in
  let emitted = Array.make n false in
  let frontier = ref 0 in             (* the first instruction not yet emitted *)
  let near i = i < !frontier + !window in
  let emit i =
    (set i) := S.remove i !(set i); out := instrs.(i) :: !out;
    emitted.(i) <- true;
    while !frontier < n && emitted.(!frontier) do incr frontier done;
    List.iter (fun s -> if not (hard i s) then release s) succs.(i);
    if is_mem_load instrs.(i) then seg := i :: !seg in
  (* the base addresses that HWAddr places at the entry stay first, so
     that they remain the stub's prologue (HWFast.prologue_of) *)
  S.iter (fun i -> if is_base instrs.(i) then emit i) !ro;
  let count = ref (List.length !out) in
  while !count < n do
    (* everything but the loads, as long as something is ready (the
       lowest index first) *)
    let stores = ref 0 in
    let rec loop () =
      let o = match S.min_elt_opt !ro with Some i when near i -> Some i | _ -> None in
      let st = if !stores < sports
               then (match S.min_elt_opt !rs with Some i when near i -> Some i | _ -> None)
               else None in
      let pick = match o, st with
        | Some a, Some b -> if a < b then Some a else Some b
        | Some a, None | None, Some a -> Some a
        | None, None -> None in
      match pick with
      | Some i -> if is_mem_store instrs.(i) then incr stores; emit i; incr count; loop ()
      | None -> () in
    loop ();
    (* the loads, most critical first *)
    let loads = List.filter near (S.elements !rl) in
    let loads = List.stable_sort (fun a b -> compare height.(b) height.(a)) loads in
    List.iteri (fun k i -> if k < lports then (emit i; incr count)) loads;
    (* the loads answer: what needs their values may go *)
    List.iter (fun j -> List.iter (fun s -> if hard j s then release s) succs.(j)) !seg;
    seg := []
  done;
  Array.of_list (List.rev !out)

let schedule (f: coq_function) : coq_function =
  if not !enabled then f else begin
    let code = f.fn_code in
    let npred = Hashtbl.create 64 in
    let bump n = Hashtbl.replace npred n (1 + try Hashtbl.find npred n with Not_found -> 0) in
    PTree.fold (fun () _ i -> List.iter bump (successors_instr i)) code ();
    bump f.fn_entrypoint;   (* the entry is never in the middle of a run *)
    (* [m] continues the run of [n]: [n] is straight-line with successor [m],
       and [m] is straight-line with [n] as its only predecessor. *)
    let next n =
      match PTree.get n code with
      | Some i when straight i ->
          (match succ_of i with
           | Some m when (try Hashtbl.find npred m with Not_found -> 0) = 1 ->
               (match PTree.get m code with Some j when straight j -> Some m | _ -> None)
           | _ -> None)
      | _ -> None in
    let internal = Hashtbl.create 64 in
    PTree.fold (fun () n _ -> match next n with Some m -> Hashtbl.replace internal m () | None -> ()) code ();
    let va = ValueAnalysis.analyze Maps.PTree.empty f in
    let aaddr n i : aaddr =
      match i, PMap.get n va with
      | (Iload (c, a, args, _, _) | Istore (c, a, args, _, _)), ValueDomain.VA.State (ae, _) ->
          Some (ValueDomain.aptr_of_aval
                  (ValueAOp.eval_static_addressing a (List.map (ValueAnalysis.areg ae) args)),
                Memdata.size_chunk c)
      | _ -> None in
    let next_reg = ref (P.succ (RTL.max_reg_function f)) in
    let fresh () = let r = !next_reg in next_reg := P.succ r; r in
    let code' = ref code in
    PTree.fold (fun () n i ->
        if straight i && not (Hashtbl.mem internal n) then begin
          (* the run from head n *)
          let rec collect n acc =
            match next n with Some m -> collect m (m :: acc) | None -> List.rev acc in
          let nodes = Array.of_list (collect n [n]) in
          if Array.length nodes > 1 then begin
            let instrs = Array.map (fun m -> match PTree.get m code with Some i -> i | None -> assert false) nodes in
            let addrs = Array.map2 aaddr nodes instrs in
            let instrs' = rename_run (dead_stores instrs addrs) fresh in
            let sched = schedule_run instrs' addrs in
            Array.iteri (fun k m ->
                let s = match succ_of instrs.(k) with Some s -> s | None -> assert false in
                code' := PTree.set m (with_succ sched.(k) s) !code')
              nodes
          end
        end) code ();
    { f with fn_code = !code' }
  end
