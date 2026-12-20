(* Ursa Major: list scheduling of a hardware function's straight-line
   code (HWSched.schedule, -fhw-fast prototype, -fhw-sched).

   HWFast chains a basic block into one cycle and issues its loads on the
   load ports, but it must stop where an instruction needs a value that
   is still in flight.  The code CompCert produces interleaves loads and
   their uses (load, shift, load, shift, ...), so a block would stop at
   the first use.  Like the schedulers of Bambu and LegUp, this pass
   reorders each straight-line run (Iop, Iload and Inop nodes, each
   with a single predecessor, the previous node) so that the loads and
   the instructions their addresses depend on come first, and their
   uses after.

   Only register dependences need to be kept: a run has no stores,
   calls or builtins, so two loads can always swap.  Nodes keep their
   numbers and successors.  Only the instructions move, so the rest of
   the function (branch targets, the entry) is unchanged.

   Untrusted, unverified.  It is used only on the -fhw-fast path. *)

open Maps
open RTL

let enabled = ref false   (* -fhw-sched *)

let uses = function
  | Iop (_, args, _, _) | Iload (_, _, args, _, _) -> args
  | _ -> []

let defs = function
  | Iop (_, _, r, _) | Iload (_, _, _, r, _) -> [r]
  | _ -> []

let succ_of = function
  | Inop s | Iop (_, _, _, s) | Iload (_, _, _, _, s) -> Some s
  | _ -> None

let with_succ i s =
  match i with
  | Inop _ -> Inop s
  | Iop (op, args, r, _) -> Iop (op, args, r, s)
  | Iload (c, a, args, r, _) -> Iload (c, a, args, r, s)
  | i -> i

let straight = function Inop _ | Iop _ | Iload _ -> true | _ -> false
let is_load = function Iload _ -> true | _ -> false
let is_base = function
  | Iop (Op.Oleal (Op.Aglobal _ | Op.Ainstack _), [], _, _) -> true
  | _ -> false

let inter a b = List.exists (fun x -> List.mem x b) a

(* [j] (earlier) must stay before [i]: a register dependence. *)
let depends j i =
  inter (defs j) (uses i) || inter (defs j) (defs i) || inter (uses j) (defs i)

(* Schedule one run: the instructions, in order. *)
let schedule_run (instrs: instruction array) : instruction array =
  let n = Array.length instrs in
  let preds = Array.init n (fun i ->
      List.filter (fun j -> depends instrs.(j) instrs.(i)) (List.init i (fun j -> j))) in
  (* the loads and what their addresses depend on (transitively) *)
  let feeds = Array.make n false in
  for i = n - 1 downto 0 do
    if is_load instrs.(i) || feeds.(i) then begin
      feeds.(i) <- true;
      (* address dependences only: the predecessors defining a use of i *)
      List.iter (fun j -> if inter (defs instrs.(j)) (uses instrs.(i)) then feeds.(j) <- true) preds.(i)
    end
  done;
  let done_ = Array.make n false in
  let out = ref [] in
  for _ = 1 to n do
    let ready i = not done_.(i) && List.for_all (fun j -> done_.(j)) preds.(i) in
    let pick = ref (-1) in
    (* the base addresses that HWAddr places at the entry stay first, so
       that they remain the stub's prologue (HWFast.prologue_of) *)
    for i = n - 1 downto 0 do if ready i && is_base instrs.(i) then pick := i done;
    if !pick < 0 then
    (* first ready instruction that feeds a load (or is one); else the first ready one *)
    for i = n - 1 downto 0 do if ready i && feeds.(i) then pick := i done;
    if !pick < 0 then for i = n - 1 downto 0 do if ready i then pick := i done;
    done_.(!pick) <- true;
    out := instrs.(!pick) :: !out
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
    let code' = ref code in
    PTree.fold (fun () n i ->
        if straight i && not (Hashtbl.mem internal n) then begin
          (* the run from head n *)
          let rec collect n acc =
            match next n with Some m -> collect m (m :: acc) | None -> List.rev acc in
          let nodes = Array.of_list (collect n [n]) in
          if Array.length nodes > 1 then begin
            let instrs = Array.map (fun m -> match PTree.get m code with Some i -> i | None -> assert false) nodes in
            let sched = schedule_run instrs in
            Array.iteri (fun k m ->
                let s = match succ_of instrs.(k) with Some s -> s | None -> assert false in
                code' := PTree.set m (with_succ sched.(k) s) !code')
              nodes
          end
        end) code ();
    { f with fn_code = !code' }
  end
