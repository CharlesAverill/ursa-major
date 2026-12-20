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

let design oc ((d: kdesign), (f: RTL.coq_function)) =
  let name = extern_atom d.kd_name in
  fprintf oc "(design\n (name %s)\n (unit %ld)\n (pcwidth %d)\n (entry %ld)\n"
    name (Int32.of_int (Ursaaux.unit_id_of name)) (Nat.to_int d.kd_pc_width) (P.to_int32 d.kd_entry);
  fprintf oc " (regs";
  List.iter (fun r -> fprintf oc " %ld" (P.to_int32 r)) d.kd_regs;
  fprintf oc ")\n";
  if !Ursaaux.option_hw_fast && !Ursaaux.option_hw_memport then begin
    let mp = HWFast.mport_of f in
    let r x = P.to_int32 x in
    (* load port, then store port (HWFast.mport) *)
    fprintf oc " (memport %ld %ld %ld %ld %ld %ld %ld %ld %ld)\n"
      (r mp.HWFast.mp_lreq) (r mp.HWFast.mp_laddr) (r mp.HWFast.mp_lsize)
      (r mp.HWFast.mp_rdata) (r mp.HWFast.mp_resp)
      (r mp.HWFast.mp_sreq) (r mp.HWFast.mp_saddr) (r mp.HWFast.mp_sdata) (r mp.HWFast.mp_ssize)
  end;
  fprintf oc " (upcalls";
  List.iter (fun r -> fprintf oc " %ld" (P.to_int32 r)) d.kd_upcalls;
  fprintf oc ")\n";
  List.iter (fun n ->
      match Maps.PTree.get n f.RTL.fn_code with
      | Some i ->
          fprintf oc " (upcall-desc %ld %S)\n" (P.to_int32 n) (instr_text n i);
          fprintf oc " (upcall-kind %ld %s)\n" (P.to_int32 n) (upcall_kind i)
      | None -> ())
    d.kd_upcalls;
  fprintf oc " (rule\n %a))\n" action d.kd_rule

let print_designs filename (ds: (kdesign * RTL.coq_function) list) =
  let oc = open_out filename in
  List.iter (design oc) ds;
  close_out oc
