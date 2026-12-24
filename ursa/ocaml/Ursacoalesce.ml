(* Ursa Major: the untrusted oracle of the register-coalescing pass
   (HWCoalesce.coalesce in ursa/theories-oc/HWCoalesce.v).

   Graph coloring of the interference graph of an RTL function under the
   *strict* liveness that HWCoalesce computes (live_out = live after each
   node, as given): a register defined at a node interferes with every
   other register live after it; the parameters interfere with each other
   and with every register live at the entry.  Registers of different
   types are colored separately, so that a renamed function still
   type-checks.  Each color class is renamed to one of its members.

   HWCoalesce checks the result and keeps the function unchanged if the check
   fails, so nothing here needs to be trusted. *)

open Maps
open Registers
open RTL

(* Registers defined by an instruction (HWCoalesce.idefs). *)
let defs = function
  | Iop (_, _, r, _) | Iload (_, _, _, r, _) | Icall (_, _, _, r, _) -> [r]
  | Ibuiltin (_, _, AST.BR r, _) -> [r]
  | _ -> []

module RS = Set.Make (struct type t = BinNums.positive let compare = compare end)

(* sets of edges (a pair of register numbers packed in one int): the
   polymorphic hash folds the high half of an int onto its low half,
   which makes packed pairs collide; mix all the bits instead *)
module IH = Hashtbl.Make (struct
  type t = int
  let equal (a: int) b = a = b
  let hash k = ((k * 0x9E3779B97F4A7C1) lsr 20) land max_int
end)

(* -fhw-bind: names chosen for the circuit.  Without it, any register may
   share a name with any other, so a value that only lives within a cycle (a
   wire) is also written to a register that later holds something else, and
   costs an input of that register's multiplexer.

   The registers that live across a cycle's end are those live where a state
   of the unit starts, or read by the CPU or the adapter at the instructions
   that they execute.  HWFast itself says where that is: names don't change
   its states.  The others share names only with each other: nothing reads
   them after the cycle, and synthesis removes them.

   Copies get one name when they can (the copies between the iterations of a
   loop, mostly): then they are not multiplexer inputs either. *)
let bind = ref false
let apart = ref (Sys.getenv_opt "URSA_APART" <> None)
let fast_options : HWFast.options option ref = ref None

let across (f: coq_function) (live_in: BinNums.positive -> RS.t) : RS.t option =
  match !bind, !fast_options with
  | true, Some opts ->
      let s = PTree.fold (fun s n _ -> RS.union s (live_in n)) (HWFast.fast_states opts f)
          (RS.of_list f.fn_params) in
      Some (PTree.fold (fun s n i ->
          if HWFast.fast_upcall opts i then RS.union s (live_in n) else s) f.fn_code s)
  | _ -> None

let coalesce (f: coq_function) (live: Regset.t PMap.t) : BinNums.positive PTree.t =
  match RTLtyping.type_function f with
  | Errors.Error _ -> PTree.empty
  | Errors.OK env ->
      let code = PTree.elements f.fn_code in
      (* registers are numbered densely in order of appearance; the
         interference graph is a set of edges (pairs of numbers) and
         adjacency lists, so that large functions (unrolled, renamed and
         scheduled code: thousands of registers, long live ranges) stay
         cheap *)
      let idx : (BinNums.positive, int) Hashtbl.t = Hashtbl.create 97 in
      let names = ref [||] and nregs = ref 0 in
      let note r =
        match Hashtbl.find_opt idx r with
        | Some k -> k
        | None ->
            let k = !nregs in
            if k >= Array.length !names then begin
              let a = Array.make (max 64 (2 * k)) r in
              Array.blit !names 0 a 0 k; names := a
            end;
            !names.(k) <- r; Hashtbl.replace idx r k; incr nregs; k in
      let edges : unit IH.t = IH.create 4096 in
      let adj : (int, int list) Hashtbl.t = Hashtbl.create 97 in
      let nbk k = Option.value (Hashtbl.find_opt adj k) ~default:[] in
      let edge_k a b =
        if a <> b then begin
          let key = if a < b then a * 0x40000000 + b else b * 0x40000000 + a in
          if not (IH.mem edges key) then begin
            IH.replace edges key ();
            Hashtbl.replace adj a (b :: nbk a);
            Hashtbl.replace adj b (a :: nbk b)
          end
        end in
      let edge a b = edge_k (note a) (note b) in
      List.iter (fun (pc, i) ->
          List.iter (fun r -> ignore (note r)) (instr_uses i);
          let ds = List.map note (defs i) in
          let o = List.map note (Regset.elements (PMap.get pc live)) in
          List.iter (fun d -> List.iter (fun r -> edge_k r d) o;
                              List.iter (fun d' -> edge_k d d') ds) ds)
        code;
      let out pc = RS.of_list (Regset.elements (PMap.get pc live)) in
      List.iter (fun r -> ignore (note r)) f.fn_params;
      (* registers live at the entry: uses of the entry node, and what is
         live after it and not defined there (HWCoalesce.live_in) *)
      let entry_in =
        match PTree.get f.fn_entrypoint f.fn_code with
        | None -> RS.empty
        | Some i ->
            let ds = defs i in
            RS.union (RS.of_list (instr_uses i))
              (RS.filter (fun r -> not (List.mem r ds)) (out f.fn_entrypoint)) in
      let ps = RS.union (RS.of_list f.fn_params) entry_in in
      List.iter (fun p -> RS.iter (fun r -> edge p r) ps) f.fn_params;
      let live_in n =
        match PTree.get n f.fn_code with
        | None -> RS.empty
        | Some i ->
            let ds = defs i in
            RS.union (RS.of_list (instr_uses i)) (RS.filter (fun r -> not (List.mem r ds)) (out n)) in
      let cross = across f live_in in
      let wire r = match cross with Some s -> not (RS.mem r s) | None -> false in
      (* base-address registers of the HWAddr prologue (a global's or the
         frame's address, defined once): each keeps a number of its own, so
         that the stub need not save them around calls (HWStub.stub_code_pro;
         -fhw-fast only: the verified stub saves every live register) *)
      let ndefs = Hashtbl.create 97 in
      List.iter (fun (_, i) -> List.iter (fun d ->
          Hashtbl.replace ndefs d (1 + Option.value (Hashtbl.find_opt ndefs d) ~default:0)) (defs i)) code;
      let pinned = Hashtbl.create 7 in
      List.iter (fun (_, i) -> match i with
          | Iop (op, [], r, _)
            when Ursaarch.is_base op && !Ursaaux.option_hw_fast
                 && Hashtbl.find_opt ndefs r = Some 1 && not (List.mem r f.fn_params) ->
              Hashtbl.replace pinned r (- (1 + Hashtbl.length pinned))
          | _ -> ()) code;
      (* -fhw-partition: the copies of the frame's address (frame + c,
         defined once) keep numbers of their own as well, so that
         HWFast.partition_of can track them *)
      if !Ursaaux.option_hw_partition > 0 then begin
        let frame = Hashtbl.create 7 in
        List.iter (fun (_, i) -> match i with
            | Iop (op, [], r, _) when Ursaarch.stack_addr op <> None && Hashtbl.mem pinned r -> Hashtbl.replace frame r ()
            | _ -> ()) code;
        let changed = ref true in
        while !changed do
          changed := false;
          List.iter (fun (_, i) -> match i with
              | Iop (op, [b], r, _)
                when (op = Op.Omove || Ursaarch.is_addr_plus op) && Hashtbl.mem frame b && not (Hashtbl.mem frame r)
                     && Hashtbl.find_opt ndefs r = Some 1 && not (List.mem r f.fn_params) ->
                  Hashtbl.replace frame r ();
                  Hashtbl.replace pinned r (- (1 + Hashtbl.length pinned));
                  changed := true
              | _ -> ()) code
        done
      end;
      let n = !nregs in
      let ty = Array.init n (fun k -> (env !names.(k), wire !names.(k))) in
      (* -fhw-bind: merge the two sides of a copy, if nothing in one class
         interferes with the other: [cls] is a representative *)
      let cls = Array.init n Fun.id in
      let rec find k = if cls.(k) = k then k else begin cls.(k) <- find cls.(k); cls.(k) end in
      if cross <> None then
        List.iter (fun (_, i) -> match i with
            | Iop (Op.Omove, [a], b, _) ->
                let x = find (Hashtbl.find idx a) and y = find (Hashtbl.find idx b) in
                let pin k = Hashtbl.mem pinned !names.(k) in
                if x <> y && ty.(x) = ty.(y) && not (pin x) && not (pin y)
                   && not (List.exists (fun z -> z = y) (nbk x)) then begin
                  (* [y] joins [x], with its edges *)
                  cls.(y) <- x;
                  List.iter (fun z -> let z = find z in edge_k x z) (nbk y)
                end
            | _ -> ()) code;
      (* the neighbours that merged later are classes now *)
      if cross <> None then
        Array.iteri (fun k _ -> List.iter (fun z -> edge_k (find k) (find z)) (nbk k)) cls;
      (* greedy coloring, most constrained registers first (ties: in
         the order of the register names) *)
      let deg = Array.init n (fun k -> List.length (nbk k)) in
      let order =
        List.stable_sort (fun a b -> compare deg.(b) deg.(a))
          (List.sort (fun a b -> compare !names.(a) !names.(b)) (List.filter (fun k -> find k = k) (List.init n Fun.id))) in
      let color = Array.make n None in
      let stamp = Array.make (n + 1) (-1) in
      List.iter (fun k ->
          match Hashtbl.find_opt pinned !names.(k) with
          | Some c -> color.(k) <- Some c
          | None ->
          let t = ty.(k) in
          List.iter (fun x ->
              match color.(x) with
              | Some c when c >= 0 && c <= n && ty.(x) = t -> stamp.(c) <- k
              | _ -> ()) (nbk k);
          let rec pick c = if stamp.(c) = k then pick (c + 1) else c in
          (* a register of its own, unless it is a wire *)
          if !apart && cross <> None && not (snd t) then (color.(k) <- Some (n + 1 + k)) else
          color.(k) <- Some (pick 0))
        order;
      let colr r = match color.(find (Hashtbl.find idx r)) with Some c -> c | None -> assert false in
      let regs = List.sort compare (Array.to_list (Array.sub !names 0 n)) in
      (* each class (type, color) is renamed to its smallest member *)
      let rep : ((AST.typ * bool) * int, BinNums.positive) Hashtbl.t = Hashtbl.create 97 in
      List.iter (fun r ->
          let k = ((env r, wire r), colr r) in
          if not (Hashtbl.mem rep k) then Hashtbl.replace rep k r) regs;
      List.fold_left (fun m r -> PTree.set r (Hashtbl.find rep ((env r, wire r), colr r)) m)
        PTree.empty regs
