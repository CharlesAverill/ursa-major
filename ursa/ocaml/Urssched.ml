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
   its own.  Two accesses are known disjoint when HWSchedCheck.disjoint
   says so: different global arrays, or separate offsets from the same
   address, from facts about the registers that hold addresses (a
   dataflow analysis with HWSchedCheck.transfer).  Two loads can always
   swap.  Within a run, a store that a later store to
   the same address overwrites, with no load in between that may read
   it, is dead and becomes a nop (dead-store elimination).  Registers
   that the run defines more than once are renamed (rename_run), which
   removes the false dependences between unrolled or inlined copies.
   Nodes keep their numbers and successors.  Only the instructions
   move, so the rest of the function (branch targets, the entry) is
   unchanged.

   Untrusted: the results are certificates.  HWRename and HWSched build
   the code from them and check it (proved in HWRenameproof.v and
   HWSchedproof.v). *)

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
(* an operation that tests the validity of pointers *)
let reads_mem = function Iop (op, _, _, _) -> Op.op_depends_on_memory op | _ -> false

module C = HWSchedCheck

let is_base = function
  | Iop (Op.Oleal (Op.Aglobal _ | Op.Ainstack _), [], _, _) -> true
  | _ -> false

let inter a b = List.exists (fun x -> List.mem x b) a

(* what the address of an access is known to be *)
type access = { chunk : AST.memory_chunk; addr : Op.addressing; args : Registers.reg list;
                fact : C.fact option }

let disjoint a b =
  match a, b with
  | Some a, Some b ->
      (* the facts are those at each access: give them to the check as
         facts about two registers *)
      let one = P.one and two = P.succ P.one in
      let k = C.setk one a.fact (C.setk two b.fact PTree.empty) in
      let z = Camlcoq.Z.zero in
      C.disjoint k (Op.Aindexed z) [one] (Memdata.size_chunk a.chunk)
        (Op.Aindexed z) [two] (Memdata.size_chunk b.chunk)
      || C.disjoint PTree.empty a.addr a.args (Memdata.size_chunk a.chunk)
           b.addr b.args (Memdata.size_chunk b.chunk)
  | _ -> false

(* The instructions of a run to remove: no-ops, and the stores that a
   later store to the same address overwrites, with only independent
   instructions in between (HWSchedCheck.dead), looking at the next 64
   instructions. *)
let removed (instrs: instruction array) (k: C.facts) : bool array =
  let n = Array.length instrs in
  let k = ref k in
  Array.mapi (fun j i ->
      match i with
      | Inop _ -> true
      | Istore _ ->
          C.dead !k i (Array.to_list (Array.sub instrs (j + 1) (min 64 (n - j - 1))))
      | i -> k := C.transfer !k i; false) instrs

(* Register renaming within a run: every definition of a register that
   the run defines again later gets a fresh register, and the uses that
   follow it, up to the next definition, read the fresh register.  The
   last definition keeps the register, so the code after the run is
   unchanged.  This removes the false (write-after-read and
   write-after-write) dependences between the copies of an unrolled loop,
   which reuse the same registers. *)
let rename_run (nodes: P.t array) (instrs: instruction array) (fresh: unit -> P.t) cert =
  let last = Hashtbl.create 17 in
  Array.iteri (fun k i -> List.iter (fun r -> Hashtbl.replace last r k) (defs i)) instrs;
  let cur = ref PTree.empty in
  Array.iteri (fun k n ->
      let names = !cur in
      let nw = match defs instrs.(k) with
        | [r] when Hashtbl.find last r > k ->
            let r' = fresh () in cur := PTree.set r r' !cur; Some r'
        | [r] -> cur := PTree.remove r !cur; None
        | _ -> None in
      if names <> PTree.empty || nw <> None then cert := PTree.set n (names, nw) !cert) nodes

(* The dependences of a run: for each instruction, the earlier ones that
   must stay before it (up to transitivity: the
   last definition of each register it reads or writes, the reads of the
   registers it writes since their last definition, and the memory
   accesses it may conflict with).  Linear in the registers, so that
   the runs of unrolled or inlined code (thousands of instructions) stay
   cheap; quadratic only in the memory accesses (a load is checked
   against the earlier stores only). *)
let dependences (instrs: instruction array) (addrs: access option array) : int list array =
  let n = Array.length instrs in
  let last_def = Hashtbl.create 64 and readers = Hashtbl.create 64 in
  let loads = ref [] and stores = ref [] and tests = ref [] in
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
        List.iter check !stores; List.iter check !loads; List.iter add !tests; stores := i :: !stores
      end else if reads_mem ins then begin
        List.iter add !stores; tests := i :: !tests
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

let schedule_run (instrs: instruction array) (addrs: access option array) : int list =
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
    (set i) := S.remove i !(set i); out := i :: !out;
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
  List.rev !out

(* The runs of a function: for each reachable head, the nodes of its run
   (one node for an instruction that is not straight). *)
let runs (f: coq_function) =
  let code = f.fn_code in
  let seen = Hashtbl.create 997 and npred = Hashtbl.create 997 in
  let bump n = Hashtbl.replace npred n (1 + try Hashtbl.find npred n with Not_found -> 0) in
  let rec dfs = function
    | [] -> ()
    | n :: l when Hashtbl.mem seen n -> dfs l
    | n :: l ->
        Hashtbl.replace seen n ();
        let ss = match PTree.get n code with Some i -> successors_instr i | None -> [] in
        List.iter bump ss; dfs (List.rev_append ss l) in
  bump f.fn_entrypoint;   (* the entry is never in the middle of a run *)
  dfs [f.fn_entrypoint];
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
  let internal = Hashtbl.create 997 in
  Hashtbl.iter (fun n () -> match next n with Some m -> Hashtbl.replace internal m () | None -> ()) seen;
  let rec collect n acc = match next n with Some m -> collect m (m :: acc) | None -> List.rev acc in
  PTree.fold (fun l n _ ->
      if Hashtbl.mem seen n && not (Hashtbl.mem internal n) then (n, collect n [n]) :: l else l) code []

let instrs_of (f: coq_function) nodes =
  Array.map (fun m -> match PTree.get m f.fn_code with Some i -> i | None -> assert false) nodes

let rename (f: coq_function) : (P.t PTree.t * P.t option) PTree.t option =
  if not !enabled then None else begin
    let next_reg = ref (P.succ (RTL.max_reg_function f)) in
    let fresh () = let r = !next_reg in next_reg := P.succ r; r in
    let cert = ref PTree.empty in
    List.iter (fun (_, nodes) ->
        let nodes = Array.of_list nodes in
        if Array.length nodes > 1 then rename_run nodes (instrs_of f nodes) fresh cert) (runs f);
    Some !cert
  end

(* The address facts at the heads of the runs: a forward dataflow
   analysis with HWSchedCheck.transfer. *)
let facts (f: coq_function) rs =
  let kin : (P.t, C.facts) Hashtbl.t = Hashtbl.create 997 in
  Hashtbl.replace kin f.fn_entrypoint PTree.empty;
  let join k k' =
    PTree.fold (fun acc r ((b, _) as p) ->
        match PTree.get r k' with
        | Some q when C.fact_le p q -> acc
        | Some (b', _) when C.pbase_eq b b' -> PTree.set r (b, None) acc
        | _ -> PTree.remove r acc) k k in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter (fun (h, nodes) ->
        match Hashtbl.find_opt kin h with
        | None -> ()
        | Some k ->
            let is = instrs_of f (Array.of_list nodes) in
            let k1 = Array.fold_left C.transfer k is in
            List.iter (fun s ->
                match Hashtbl.find_opt kin s with
                | None -> Hashtbl.replace kin s k1; changed := true
                | Some k0 ->
                    if not (C.weaker k0 k1) then begin
                      Hashtbl.replace kin s (join k0 k1); changed := true
                    end) (successors_instr is.(Array.length is - 1))) rs
  done;
  kin

(* The new order, as the positions of the instructions among the
   remaining ones. *)
let positions n (order: int list) : Datatypes.nat list =
  let rec take i p = function
    | [] -> assert false
    | j :: l -> if i = j then (p, l) else let (q, l') = take i (p + 1) l in (q, j :: l') in
  let rec go rest = function
    | [] -> []
    | i :: l -> let (p, rest) = take i 0 rest in Camlcoq.Nat.of_int p :: go rest l in
  go (List.init n Fun.id) order

let schedule (f: coq_function) : C.cert option =
  if not !enabled then None else begin
    let rs = runs f in
    let kin = facts f rs in
    let cert = List.fold_left (fun cert (h, nodes) ->
        let k = Hashtbl.find kin h in
        let arr = Array.of_list nodes in
        let run =
          if Array.length arr <= 1 then ((([], []), []), k)
          else begin
            let instrs = instrs_of f arr in
            let gone = removed instrs k in
            let kept = List.filteri (fun j _ -> not gone.(j)) (Array.to_list instrs) in
            let kept = Array.of_list kept in
            let kc = ref k in
            let addrs = Array.map (fun i ->
                let a = match i with
                  | Iload (c, a, args, _, _) | Istore (c, a, args, _, _) ->
                      Some { chunk = c; addr = a; args; fact = C.resolve !kc a args }
                  | _ -> None in
                kc := C.transfer !kc i; a) kept in
            let order = if Array.length kept = 0 then [] else schedule_run kept addrs in
            (((List.tl nodes, Array.to_list gone), positions (Array.length kept) order), k)
          end in
        PTree.set h run cert) PTree.empty rs in
    if Sys.getenv_opt "URSA_SCHED_DEBUG" <> None then
      Printf.eprintf "hw-sched: %d runs%s\n%!" (List.length rs)
        (match C.scheduled f cert with Some _ -> "" | None -> " (REFUSED by the check)");
    Some cert
  end
