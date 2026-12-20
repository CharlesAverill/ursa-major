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

let coalesce (f: coq_function) (live: Regset.t PMap.t) : BinNums.positive PTree.t =
  match RTLtyping.type_function f with
  | Errors.Error _ -> PTree.empty
  | Errors.OK env ->
      let code = PTree.elements f.fn_code in
      let out pc = RS.of_list (Regset.elements (PMap.get pc live)) in
      let adj : (BinNums.positive, RS.t) Hashtbl.t = Hashtbl.create 97 in
      let regs = ref RS.empty in
      let note r = regs := RS.add r !regs in
      let nb r = Option.value (Hashtbl.find_opt adj r) ~default:RS.empty in
      let edge a b =
        if a <> b then begin
          Hashtbl.replace adj a (RS.add b (nb a));
          Hashtbl.replace adj b (RS.add a (nb b))
        end in
      List.iter (fun (pc, i) ->
          List.iter note (instr_uses i);
          let ds = defs i in
          List.iter note ds;
          let o = out pc in
          List.iter (fun d -> RS.iter (fun r -> edge r d) o;
                              List.iter (fun d' -> edge d d') ds) ds)
        code;
      List.iter note f.fn_params;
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
      (* base-address registers of the HWAddr prologue (a global's or the
         frame's address, defined once): each keeps a number of its own, so
         that the stub need not save them around calls (HWStub.stub_code_pro;
         -fhw-fast only: the verified stub saves every live register) *)
      let ndefs = Hashtbl.create 97 in
      List.iter (fun (_, i) -> List.iter (fun d ->
          Hashtbl.replace ndefs d (1 + Option.value (Hashtbl.find_opt ndefs d) ~default:0)) (defs i)) code;
      let pinned = Hashtbl.create 7 in
      List.iter (fun (_, i) -> match i with
          | Iop (Op.Oleal (Op.Aglobal _ | Op.Ainstack _), [], r, _)
            when !Ursaaux.option_hw_fast
                 && Hashtbl.find_opt ndefs r = Some 1 && not (List.mem r f.fn_params) ->
              Hashtbl.replace pinned r (- (1 + Hashtbl.length pinned))
          | _ -> ()) code;
      (* -fhw-partition: the copies of the frame's address (frame + c,
         defined once) keep numbers of their own as well, so that
         HWFast.partition_of can track them *)
      if !Ursaaux.option_hw_partition > 0 then begin
        let frame = Hashtbl.create 7 in
        List.iter (fun (_, i) -> match i with
            | Iop (Op.Oleal (Op.Ainstack _), [], r, _) when Hashtbl.mem pinned r -> Hashtbl.replace frame r ()
            | _ -> ()) code;
        let changed = ref true in
        while !changed do
          changed := false;
          List.iter (fun (_, i) -> match i with
              | Iop ((Op.Oleal (Op.Aindexed _) | Op.Omove), [b], r, _)
                when Hashtbl.mem frame b && not (Hashtbl.mem frame r)
                     && Hashtbl.find_opt ndefs r = Some 1 && not (List.mem r f.fn_params) ->
                  Hashtbl.replace frame r ();
                  Hashtbl.replace pinned r (- (1 + Hashtbl.length pinned));
                  changed := true
              | _ -> ()) code
        done
      end;
      (* greedy coloring, most constrained registers first *)
      let order =
        List.stable_sort (fun a b -> compare (RS.cardinal (nb b)) (RS.cardinal (nb a)))
          (RS.elements !regs) in
      let color : (BinNums.positive, int) Hashtbl.t = Hashtbl.create 97 in
      List.iter (fun r ->
          match Hashtbl.find_opt pinned r with
          | Some c -> Hashtbl.replace color r c
          | None ->
          let t = env r in
          let used = RS.fold (fun x acc ->
              match Hashtbl.find_opt color x with
              | Some c when env x = t -> c :: acc
              | _ -> acc) (nb r) [] in
          let rec pick c = if List.mem c used then pick (c + 1) else c in
          Hashtbl.replace color r (pick 0))
        order;
      (* each class (type, color) is renamed to its smallest member *)
      let rep : (AST.typ * int, BinNums.positive) Hashtbl.t = Hashtbl.create 97 in
      RS.iter (fun r ->
          let k = (env r, Hashtbl.find color r) in
          if not (Hashtbl.mem rep k) then Hashtbl.replace rep k r) !regs;
      RS.fold (fun r m -> PTree.set r (Hashtbl.find rep (env r, Hashtbl.find color r)) m)
        !regs PTree.empty
