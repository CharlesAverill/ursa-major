(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Serialization of KIR designs as S-expressions.  This file is the   *)
(*  interface between ccomp (which contains the extracted, eventually *)
(*  verified, RTL -> KIR translation) and ursa-hwgen (which links     *)
(*  Koika and produces Cuttlesim C++, Verilog and the MMIO bus).       *)
(*                                                                     *)
(* *********************************************************************)

[@@@ocaml.warning "-44-45"]
open Printf
open Camlcoq
open KIR

let reg oc = function
  | KRcmd -> output_string oc "cmd"
  | KRstatus -> output_string oc "status"
  | KRpc -> output_string oc "pc"
  | KRret -> output_string oc "ret"
  | KRpseudo r -> fprintf oc "(r %ld)" (P.to_int32 r)

let binop = function
  | KAnd -> "and" | KOr -> "or" | KXor -> "xor"
  | KLsl -> "lsl" | KLsr -> "lsr" | KAsr -> "asr"
  | KPlus -> "plus" | KMinus -> "minus" | KMul -> "mul" | KMulFull -> "mulfull"
  | KConcat -> "concat" | KEq -> "eq" | KNe -> "ne"
  | KLt s -> if s then "lts" else "ltu"
  | KLe s -> if s then "les" else "leu"
  | KGt s -> if s then "gts" else "gtu"
  | KGe s -> if s then "ges" else "geu"

let rec expr oc = function
  | KEconst (w, v) -> fprintf oc "(const %d %s)" (Nat.to_int w) (Z.to_string v)
  | KEread r -> fprintf oc "(read %a)" reg r
  | KEunop (KNot, e) -> fprintf oc "(not %a)" expr e
  | KEunop (KSExt w, e) -> fprintf oc "(sext %d %a)" (Nat.to_int w) expr e
  | KEunop (KZExt w, e) -> fprintf oc "(zext %d %a)" (Nat.to_int w) expr e
  | KEunop (KSlice (o, w), e) -> fprintf oc "(slice %d %d %a)" (Nat.to_int o) (Nat.to_int w) expr e
  | KEbinop (op, e1, e2) -> fprintf oc "(%s %a %a)" (binop op) expr e1 expr e2
  | KEmux (c, e1, e2) -> fprintf oc "(mux %a %a %a)" expr c expr e1 expr e2
  | KEext (f, e1, e2) -> fprintf oc "(ext %s %a %a)" (Z.to_string f) expr e1 expr e2

let rec action oc = function
  | KAskip -> output_string oc "(skip)"
  | KAwrite (r, e) -> fprintf oc "(write %a %a)" reg r expr e
  | KAseq (a1, a2) -> fprintf oc "(seq %a\n %a)" action a1 action a2
  | KAif (c, a1, a2) -> fprintf oc "(if %a\n %a\n %a)" expr c action a1 action a2

(* Human-readable text of an RTL instruction (for traces and reports). *)
let instr_text pc i =
  let tmp = Filename.temp_file "ursa" ".rtl" in
  let oc = open_out tmp in
  PrintRTL.print_instruction oc (P.to_int pc, i);
  close_out oc;
  let ic = open_in tmp in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic; Sys.remove tmp;
  String.trim s

(* What an upcall node asks the CPU to do (performance counters). *)
let upcall_kind (i: RTL.instruction) =
  match i with
  | RTL.Iload (_, Op.Ainstack _, _, _, _) -> "load-stack"
  | RTL.Istore (_, Op.Ainstack _, _, _, _) -> "store-stack"
  | RTL.Iload _ -> "load"
  | RTL.Istore _ -> "store"
  | RTL.Icall _ | RTL.Itailcall _ -> "call"
  | RTL.Ibuiltin _ -> "builtin"
  | RTL.Icond _ -> "cond"
  | RTL.Iop _ -> "op"
  | _ -> "other"

(* -fhw-local-mem: the read-only globals of the program (size in bytes),
   set by the driver before the designs are printed. *)
let readonly_globals : (P.t, int) Hashtbl.t = Hashtbl.create 16
let writable_globals : (P.t, int) Hashtbl.t = Hashtbl.create 16

let init_size = function
  | AST.Init_int8 _ -> 1 | AST.Init_int16 _ -> 2 | AST.Init_int32 _ | AST.Init_float32 _ -> 4
  | AST.Init_int64 _ | AST.Init_float64 _ -> 8 | AST.Init_addrof _ -> 8
  | AST.Init_space z -> Z.to_int z

let set_program (p: Asm.program) =
  Hashtbl.reset readonly_globals;
  Hashtbl.reset writable_globals;
  List.iter (fun (id, gd) ->
      match gd with
      | AST.Gvar v when v.AST.gvar_readonly && not v.AST.gvar_volatile ->
          let n = List.fold_left (fun n i -> n + init_size i) 0 v.AST.gvar_init in
          if n > 0 && List.exists (function AST.Init_space _ -> false | _ -> true) v.AST.gvar_init then
            Hashtbl.replace readonly_globals id n
      | AST.Gvar v when not v.AST.gvar_volatile ->
          let n = List.fold_left (fun n i -> n + init_size i) 0 v.AST.gvar_init in
          if n > 0 && n <= 65536 then Hashtbl.replace writable_globals id n
      | _ -> ())
    p.AST.prog_defs

(* Can the frame live in an on-chip memory of the unit?  Only if its
   address never reaches the CPU: no register derived from a frame address
   is stored to memory, passed to a call or builtin, returned, or used by
   an upcall node (which the CPU executes). *)
let frame_private (f: RTL.coq_function) (frame_regs: P.t list) (upcalls: P.t list) =
  let derived = Hashtbl.create 16 in
  List.iter (fun r -> Hashtbl.replace derived r ()) frame_regs;
  let is_d r = Hashtbl.mem derived r in
  let changed = ref true in
  while !changed do
    changed := false;
    Maps.PTree.fold (fun () _ i ->
        match i with
        | RTL.Iop (_, args, r, _) when List.exists is_d args && not (is_d r) ->
            Hashtbl.replace derived r (); changed := true
        | _ -> ()) f.RTL.fn_code ()
  done;
  let escapes = ref false in
  Maps.PTree.fold (fun () n i ->
      let uses = match i with
        | RTL.Istore (_, _, _, src, _) -> [src]
        | RTL.Icall (_, ros, args, _, _) | RTL.Itailcall (_, ros, args) ->
            args @ (match ros with Datatypes.Coq_inl r -> [r] | _ -> [])
        | RTL.Ibuiltin (_, args, _, _) -> AST.params_of_builtin_args args
        | RTL.Ireturn (Some r) -> [r]
        | _ -> [] in
      let uses = if List.mem n upcalls then uses @ RTL.instr_uses i else uses in
      if List.exists is_d uses then escapes := true) f.RTL.fn_code ();
  not !escapes

(* The on-chip memories of a unit: (kind, base register, offset, size). *)
let regions (d: kdesign) (f: RTL.coq_function) =
  if not !Ursaaux.option_hw_localmem then [] else begin
    let (pro, _) = HWFast.prologue_of f in
    let frame = List.filter_map (fun (r, op) ->
        Option.map (fun ofs -> (r, Z.to_int ofs)) (Ursaarch.stack_addr op)) pro in
    let ss = Z.to_int f.RTL.fn_stacksize in
    let fr =
      match frame with
      | (r, o) :: _ when ss > 0 && frame_private f (List.map fst frame) d.kd_upcalls -> [("frame", r, o, ss)]
      | _ -> [] in
    (* a unit that never hands control to the CPU during a call (no
       upcalls past its prologue) can also keep writable globals on chip:
       copied in at START, written back at the end (charged in cycles) *)
    let pro_regs = List.map fst pro in
    let no_upcalls = List.for_all (fun n ->
        match Maps.PTree.get n f.RTL.fn_code with
        | Some (RTL.Iop (op, [], r, _)) when Ursaarch.is_base op -> List.mem r pro_regs
        | _ -> false) d.kd_upcalls in
    let roms = List.filter_map (fun (r, op) ->
        match Ursaarch.global_addr op with
        | Some (id, ofs) ->
            (match Hashtbl.find_opt readonly_globals id with
             | Some n -> Some ("rom", r, Z.to_int ofs, n)
             | None ->
                 match Hashtbl.find_opt writable_globals id with
                 | Some n when no_upcalls && !Ursaaux.option_hw_localglobals -> Some ("global", r, Z.to_int ofs, n)
                 | _ -> None)
        | _ -> None) pro in
    (* one memory per object *)
    let seen = Hashtbl.create 8 in
    List.filter (fun (k, r, o, z) ->
        let key = (k, z, o) in ignore r;
        if k <> "frame" then true else if Hashtbl.mem seen key then false else (Hashtbl.add seen key (); true))
      (fr @ roms)
  end

(* The parameters of the C functions, names and types, set by the driver. *)
let param_names : (P.t, (P.t * Ctypes.coq_type) list) Hashtbl.t = Hashtbl.create 16

let set_params (p: Csyntax.program) =
  Hashtbl.reset param_names;
  List.iter (fun (id, gd) ->
      match gd with
      | AST.Gfun (Ctypes.Internal f) -> Hashtbl.replace param_names id f.Csyntax.fn_params
      | _ -> ()) p.Ctypes.prog_defs

(* What the stub does at an upcall, for UrsaCT.service: kind; operands (of a
   store, those of its address); the data of a store; what it keeps around a
   call; results; successors.  See HWStub.service_reads, service_defs. *)
let service live n (i: RTL.instruction) =
  let kind, ops, data = match i with
    | RTL.Iload (_, _, args, _, _) -> "load", args, []
    | RTL.Istore (_, _, args, src, _) -> "store", args, [src]
    | RTL.Icond (_, args, _, _) -> "cond", args, []
    | RTL.Icall _ | RTL.Itailcall _ -> "call", RTL.instr_uses i, []
    | RTL.Ibuiltin _ -> "builtin", RTL.instr_uses i, []
    | _ -> "op", RTL.instr_uses i, [] in
  let kept, res = match i with
    | RTL.Icall (_, _, _, res, _) -> List.filter ((<>) res) (HWStub.live_after live n), [res]
    | _ -> [], HWStub.service_defs [] i in
  kind, [ops; data; kept; res; RTL.successors_instr i]

let callee (i: RTL.instruction) =
  match i with
  | RTL.Icall (_, Datatypes.Coq_inr id, _, _, _) | RTL.Itailcall (_, Datatypes.Coq_inr id, _) -> Some (extern_atom id)
  | _ -> None

(* the codes of the table lookups in a rule *)
let table_codes rule =
  let l = Hashtbl.create 7 in
  let rec ex = function
    | KEconst _ | KEread _ -> ()
    | KEunop (_, a) -> ex a
    | KEbinop (_, a, b) -> ex a; ex b
    | KEmux (c, a, b) -> ex c; ex a; ex b
    | KEext (f, a, b) -> let f = Z.to_int f in if f >= 0x100000 then Hashtbl.replace l f (); ex a; ex b in
  let rec act = function
    | KAskip -> ()
    | KAwrite (_, e) -> ex e
    | KAseq (a, b) -> act a; act b
    | KAif (c, a, b) -> ex c; act a; act b in
  act rule;
  List.sort compare (Hashtbl.fold (fun c () l -> c :: l) l [])

let design oc ((d: kdesign), (f: RTL.coq_function)) =
  let name = extern_atom d.kd_name in
  fprintf oc "(design\n (name %s)\n (unit %ld)\n (pcwidth %d)\n (entry %ld)\n"
    name (Int32.of_int (Ursaaux.unit_id_of name)) (Nat.to_int d.kd_pc_width) (P.to_int32 d.kd_entry);
  fprintf oc " (regs";
  List.iter (fun r -> fprintf oc " %ld" (P.to_int32 r)) d.kd_regs;
  fprintf oc ")\n";
  (* the registers of the parameters, in order; those that the stub sets to
     addresses of the frame and of globals (for ursa-hwgen -constant-time) *)
  let regs name l = fprintf oc " (%s" name; List.iter (fun r -> fprintf oc " %ld" (P.to_int32 r)) l; fprintf oc ")\n" in
  regs "params" f.RTL.fn_params;
  (match Hashtbl.find_opt param_names d.kd_name with
   | Some l when List.length l = List.length f.RTL.fn_params ->
       fprintf oc " (param-names"; List.iter (fun (x, _) -> fprintf oc " %S" (extern_atom x)) l; fprintf oc ")\n";
       fprintf oc " (param-decls"; List.iter (fun (x, t) -> fprintf oc " %S" (PrintCsyntax.name_cdecl (extern_atom x) t)) l; fprintf oc ")\n"
   | _ -> ());
  if !Ursaaux.option_hw_fast then regs "bases" (List.map fst (fst (HWFast.prologue_of f)));
  if !Ursaaux.option_hw_fast && !Ursaaux.option_hw_memport then begin
    let mp = HWFast.mport_of f in
    let r x = P.to_int32 x in
    (* load port, then store port (HWFast.mport) *)
    fprintf oc " (memport %ld %ld %ld %ld %ld %ld %ld %ld %ld)\n"
      (r mp.HWFast.mp_lreq) (r mp.HWFast.mp_laddr) (r mp.HWFast.mp_lsize)
      (r mp.HWFast.mp_rdata) (r mp.HWFast.mp_resp)
      (r mp.HWFast.mp_sreq) (r mp.HWFast.mp_saddr) (r mp.HWFast.mp_sdata) (r mp.HWFast.mp_ssize);
    (* the extra load ports 1 .. n-1 (HWFast.lport_of) *)
    List.iter (fun (k, r, o, z) -> fprintf oc " (region %s %ld %d %d)\n" k (P.to_int32 r) o z) (regions d f);
    for j = 1 to !Ursaaux.option_hw_sports - 1 do
      let sp = HWFast.sport_of f (Camlcoq.Nat.of_int j) in
      fprintf oc " (storeport %ld %ld %ld %ld)\n"
        (r sp.HWFast.sp_req) (r sp.HWFast.sp_addr) (r sp.HWFast.sp_data) (r sp.HWFast.sp_size)
    done;
    for j = 0 to !Ursaaux.option_hw_fports - 1 do
      let fp = HWFast.fport_of f (Camlcoq.Nat.of_int j) in
      fprintf oc " (fpuport %ld %ld %ld %ld %ld %ld)\n"
        (r fp.HWFast.fp_req) (r fp.HWFast.fp_op) (r fp.HWFast.fp_a)
        (r fp.HWFast.fp_b) (r fp.HWFast.fp_res) (r fp.HWFast.fp_resp)
    done;
    for j = 1 to !Ursaaux.option_hw_lports - 1 do
      let lp = HWFast.lport_of f (Camlcoq.Nat.of_int j) in
      fprintf oc " (loadport %ld %ld %ld %ld %ld)\n"
        (r lp.HWFast.lp_req) (r lp.HWFast.lp_addr) (r lp.HWFast.lp_size)
        (r lp.HWFast.lp_data) (r lp.HWFast.lp_resp)
    done
  end;
  if !Ursaaux.option_hw_fast && !Ursaaux.option_hw_memport then begin
    (* For synthesis wrappers (comparison/ursa_bus.py): the registers the
       memory and FPU adapters read (memout) and write (memin), wired to
       them directly on a board, and the partition slots, which nothing
       outside the unit accesses (internal). *)
    let r x = P.to_int32 x in
    let mp = HWFast.mport_of f in
    let outs = ref [mp.HWFast.mp_lreq; mp.HWFast.mp_laddr; mp.HWFast.mp_lsize;
                    mp.HWFast.mp_sreq; mp.HWFast.mp_saddr; mp.HWFast.mp_sdata; mp.HWFast.mp_ssize]
    and ins = ref [mp.HWFast.mp_lreq; mp.HWFast.mp_rdata; mp.HWFast.mp_resp; mp.HWFast.mp_sreq] in
    for j = 1 to !Ursaaux.option_hw_lports - 1 do
      let lp = HWFast.lport_of f (Camlcoq.Nat.of_int j) in
      outs := !outs @ [lp.HWFast.lp_req; lp.HWFast.lp_addr; lp.HWFast.lp_size];
      ins := !ins @ [lp.HWFast.lp_req; lp.HWFast.lp_data; lp.HWFast.lp_resp]
    done;
    for j = 1 to !Ursaaux.option_hw_sports - 1 do
      let sp = HWFast.sport_of f (Camlcoq.Nat.of_int j) in
      outs := !outs @ [sp.HWFast.sp_req; sp.HWFast.sp_addr; sp.HWFast.sp_data; sp.HWFast.sp_size];
      ins := !ins @ [sp.HWFast.sp_req]
    done;
    for j = 0 to !Ursaaux.option_hw_fports - 1 do
      let fp = HWFast.fport_of f (Camlcoq.Nat.of_int j) in
      outs := !outs @ [fp.HWFast.fp_req; fp.HWFast.fp_op; fp.HWFast.fp_a; fp.HWFast.fp_b];
      ins := !ins @ [fp.HWFast.fp_req; fp.HWFast.fp_res; fp.HWFast.fp_resp]
    done;
    let present x = List.mem x d.kd_regs in
    fprintf oc " (memout";
    List.iter (fun x -> if present x then fprintf oc " %ld" (r x)) !outs;
    fprintf oc ")\n (memin";
    List.iter (fun x -> if present x then fprintf oc " %ld" (r x)) !ins;
    fprintf oc ")\n";
    let top = r (RTL.max_reg_function f) in
    let ports = !outs @ !ins in
    fprintf oc " (internal";
    List.iter (fun x -> if r x > top && not (List.mem x ports) then fprintf oc " %ld" (r x)) d.kd_regs;
    fprintf oc ")\n"
  end;
  if !Ursaaux.option_hw_fast && !Ursaaux.option_hw_narrow then begin
    (* the registers written masked to 32 bits (HWFast.narrow_regs) *)
    let opts = { HWFast.o_depth = Camlcoq.Nat.of_int 0; HWFast.o_branches = Camlcoq.Nat.of_int 0;
                 HWFast.o_memport = true; HWFast.o_lports = Camlcoq.Nat.of_int 1;
                 HWFast.o_fports = Camlcoq.Nat.of_int 0; HWFast.o_narrow = true;
                 HWFast.o_sports = Camlcoq.Nat.of_int 1; HWFast.o_partition = Camlcoq.Nat.of_int 0;
                 HWFast.o_hwinline = false; HWFast.o_ext = false;
                 HWFast.o_erase = false; HWFast.o_simp = false } in
    fprintf oc " (narrow";
    List.iter (fun (r, _) -> fprintf oc " %ld" (P.to_int32 r)) (Maps.PTree.elements (HWFast.narrow_regs opts f));
    fprintf oc ")\n"
  end;
  (* stores that the adapter performs: node, size, register, next node *)
  List.iter (fun (n, ((ch, src), s)) ->
      fprintf oc " (store %ld %d %ld %ld)\n" (P.to_int32 n) (Z.to_int (Memdata.size_chunk ch))
        (P.to_int32 src) (P.to_int32 s)) d.kd_stores;
  (* the registers that the CPU reads or writes (KIR.kd_port) *)
  fprintf oc " (port";
  List.iter (fun r -> fprintf oc " %ld" (P.to_int32 r)) d.kd_port;
  fprintf oc ")\n";
  fprintf oc " (upcalls";
  List.iter (fun r -> fprintf oc " %ld" (P.to_int32 r)) d.kd_upcalls;
  fprintf oc ")\n";
  let live = lazy (Liveness.analyze (HWStub.strict_function f)) in
  List.iter (fun n ->
      match Maps.PTree.get n f.RTL.fn_code with
      | Some i ->
          (match Lazy.force live with
           | Some live ->
               let kind, l = service live n i in
               fprintf oc " (service %ld %s" (P.to_int32 n) kind;
               List.iter (fun rs -> fprintf oc " ("; List.iter (fun r -> fprintf oc " %ld" (P.to_int32 r)) rs; fprintf oc ")") l;
               (match callee i with Some g -> fprintf oc " %S" g | None -> ());
               fprintf oc ")\n"
           | None -> ());
          fprintf oc " (upcall-desc %ld %S)\n" (P.to_int32 n) (instr_text n i);
          fprintf oc " (upcall-kind %ld %s)\n" (P.to_int32 n) (upcall_kind i)
      | None -> ())
    d.kd_upcalls;
  (* the tables of the lookups (HWLocal.table_code, Ursalocal) *)
  List.iter (fun c ->
      match Ursalocal.table_bytes_of (P.of_int (c - 0x100000)) with
      | Some s -> fprintf oc " (table %d \"%s\")\n" c (String.concat "" (List.map (fun ch -> sprintf "%02x" (Char.code ch)) (List.of_seq (String.to_seq s))))
      | None -> failwith "PrintKIR: a table without its data") (table_codes d.kd_rule);
  fprintf oc " (rule\n %a))\n" action d.kd_rule

(* The file is read back, with the reader that ursa-hwgen has (KirText.ml),
   and has to give the designs again. *)
module Reader = KirText.Read (struct
  type nat = Datatypes.nat
  let nat = Nat.of_int
  type positive = BinNums.positive
  let of_decimal s =
    let digit z c = if c < '0' || c > '9' then raise (KirText.Bad ("bad number " ^ s)) else Z.add (Z.mul z (Z.of_uint 10)) (Z.of_uint (Char.code c - 48)) in
    let digits s = if s = "" then raise (KirText.Bad "no number") else String.fold_left digit Z.zero s in
    if s <> "" && s.[0] = '-' then Z.neg (digits (String.sub s 1 (String.length s - 1))) else digits s
  let pos s = match of_decimal s with BinNums.Zpos p -> p | _ -> raise (KirText.Bad ("not positive: " ^ s))
  type z = BinNums.coq_Z
  let z = of_decimal
  type kreg = KIR.kreg = KRcmd | KRstatus | KRpc | KRret | KRpseudo of positive | KRext of z * z * z
  type kunop = KIR.kunop = KNot | KSExt of nat | KZExt of nat | KSlice of nat * nat
  type kbinop = KIR.kbinop =
    | KAnd | KOr | KXor | KLsl | KLsr | KAsr | KPlus | KMinus | KMul | KMulFull | KConcat | KEq | KNe
    | KLt of bool | KLe of bool | KGt of bool | KGe of bool
  type kexpr = KIR.kexpr =
    | KEconst of nat * z
    | KEread of kreg
    | KEunop of kunop * kexpr
    | KEbinop of kbinop * kexpr * kexpr
    | KEmux of kexpr * kexpr * kexpr
    | KEext of z * kexpr * kexpr
  type kaction = KIR.kaction =
    | KAskip
    | KAwrite of kreg * kexpr
    | KAseq of kaction * kaction
    | KAif of kexpr * kaction * kaction
end)

let check_file filename ds =
  let ic = open_in_bin filename in
  let text = really_input_string ic (in_channel_length ic) in
  close_in ic;
  let wrong what = failwith (sprintf "PrintKIR: %s does not say what the compiler has: %s" filename what) in
  let l = try Reader.designs text with KirText.Bad e -> wrong e in
  if List.length l <> List.length ds then wrong "number of designs";
  List.iter2 (fun (r: Reader.design) ((d: kdesign), _) ->
      let same what b = if not b then wrong (extern_atom d.kd_name ^ ", " ^ what) in
      same "pcwidth" (r.Reader.pcwidth = d.kd_pc_width); same "entry" (r.Reader.entry = d.kd_entry);
      same "regs" (r.Reader.regs = d.kd_regs); same "upcalls" (r.Reader.upcalls = d.kd_upcalls);
      same "stores" (r.Reader.stores = List.map (fun (n, ((ch, src), s)) -> (n, Z.to_int (Memdata.size_chunk ch), src, s)) d.kd_stores);
      same "port" (r.Reader.port = d.kd_port); same "rule" (r.Reader.rule = d.kd_rule)) l ds

let print_designs filename (ds: (kdesign * RTL.coq_function) list) =
  (* URSA_DUMP_RTL=1: the RTL of each hardware function as HWFast gets it
     (after inlining, scheduling, coalescing), next to the .kir *)
  (match Sys.getenv_opt "URSA_DUMP_RTL" with
   | Some v when v <> "" && v <> "0" ->
       let oc = open_out (Filename.remove_extension filename ^ ".rtl") in
       List.iter (fun ((d: kdesign), f) -> PrintRTL.print_function oc d.kd_name f) ds;
       close_out oc
   | _ -> ());
  let oc = open_out filename in
  List.iter (design oc) ds;
  close_out oc;
  check_file filename ds
