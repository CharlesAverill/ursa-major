(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

From Coq Require DecidableClass.
Require Coqlib Wfsimpl Decidableplus Iteration.
Require AST Floats.
Require SelectLong Selection RTLgen Inlining ValueDomain.
Require Tailcall Allocation Bounds.
Require Ctypes Csyntax Ctyping Clight.
Require Compiler.
Require Parser.
Require Initializers.
Require UrsaCompiler HWLocal.

(* Standard lib *)
From Coq Require Import ExtrOcamlBasic ExtrOcamlNativeString.

Set Extraction Prefix "Coq".  (* prefix changed to "Rocq" in 9.4 *)

(* Coqlib *)
Extract Inlined Constant Coqlib.proj_sumbool => "(fun x -> x)".

(* Datatypes *)
Extract Inlined Constant Datatypes.fst => "fst".
Extract Inlined Constant Datatypes.snd => "snd".

(* Decidable *)

Extraction Inline DecidableClass.Decidable_witness DecidableClass.decide
   Decidableplus.Decidable_and Decidableplus.Decidable_or
   Decidableplus.Decidable_not Decidableplus.Decidable_implies.

(* Wfsimpl *)
Extraction Inline Wfsimpl.Fix Wfsimpl.Fixm.

(* Memory - work around an extraction bug. *)
Extraction NoInline Memory.Mem.valid_pointer.

(* Errors *)
Extraction Inline Errors.bind Errors.bind2.

(* Iteration *)

Extract Constant Iteration.GenIter.iterate =>
  "let rec iter f a =
     match f a with Coq_inl b -> Some b | Coq_inr a' -> iter f a'
   in iter".

(* Selection *)

Extract Constant Selection.compile_switch => "Switchaux.compile_switch".
Extract Constant Selection.if_conversion_heuristic => "Selectionaux.if_conversion_heuristic".

(* RTLgen *)
Extract Constant RTLgen.more_likely => "RTLgenaux.more_likely".
Extraction Inline RTLgen.ret RTLgen.error RTLgen.bind RTLgen.bind2.

(* Inlining *)
Extract Inlined Constant Inlining.should_inline => "Inliningaux.should_inline".
Extract Inlined Constant Inlining.inlining_info => "Inliningaux.inlining_info".
Extract Inlined Constant Inlining.inlining_analysis => "Inliningaux.inlining_analysis".
Extraction Inline Inlining.ret Inlining.bind.

(* Allocation *)
Extract Constant Allocation.regalloc => "Regalloc.regalloc".

(* Linearize *)
Extract Constant Linearize.enumerate_aux => "Linearizeaux.enumerate_aux".

(* SimplExpr *)
Extract Constant SimplExpr.first_unused_ident => "Camlcoq.first_unused_ident".
Extraction Inline SimplExpr.ret SimplExpr.error SimplExpr.bind SimplExpr.bind2.

(* Compopts *)
Extract Constant Compopts.optim_for_size =>
  "fun _ -> !Clflags.option_Osize".
Extract Constant Compopts.va_strict =>
  "fun _ -> false".
Extract Constant Compopts.propagate_float_constants =>
  "fun _ -> !Clflags.option_ffloatconstprop >= 1".
Extract Constant Compopts.generate_float_constants =>
  "fun _ -> !Clflags.option_ffloatconstprop >= 2".
Extract Constant Compopts.optim_tailcalls =>
  "fun _ -> !Clflags.option_ftailcalls".
Extract Constant Compopts.optim_constprop =>
  "fun _ -> !Clflags.option_fconstprop".
Extract Constant Compopts.optim_CSE =>
  "fun _ -> !Clflags.option_fcse".
Extract Constant Compopts.optim_redundancy =>
  "fun _ -> !Clflags.option_fredundancy".
Extract Constant Compopts.thumb =>
  "fun _ -> !Clflags.option_mthumb".
Extract Constant Compopts.debug =>
  "fun _ -> !Clflags.option_g".

(* Compiler *)
Extract Constant Compiler.print_Clight => "PrintClight.print_if".
Extract Constant Compiler.print_Cminor => "PrintCminor.print_if".
Extract Constant Compiler.print_RTL => "PrintRTL.print_if".
Extract Constant Compiler.print_LTL => "PrintLTL.print_if".
Extract Constant Compiler.print_Mach => "PrintMach.print_if".
Extract Constant Compiler.print => "fun (f: 'a -> unit) (x: 'a) -> f x; x".
Extract Constant Compiler.time  => "Timing.time_coq".

(* Initializers *)

Extract Constant Initializers.ident_to_block => "(fun x -> (S O, x))".
Extract Constant Initializers.block_to_ident => "(fun (n,x) -> x)".

(*Extraction Inline Compiler.apply_total Compiler.apply_partial.*)

(* Ursa Major *)
Extract Constant UrsaCompiler.is_hardware_function => "Ursaaux.is_hardware_function".
Extract Constant HWCoalesce.coalesce => "Ursacoalesce.coalesce".
Extract Constant HWRename.rename => "Urssched.rename".
Extract Constant HWSched.schedule => "Urssched.schedule".
Extract Constant HWInline.hw_inline_set => "Urshwinline.hw_inline_set".
Extract Constant HWUnroll.unroll => "Ursunroll.unroll".
Extract Constant HWFast.cut => "Urscut.cut".
(* HWLocal is not proved, and only used with its flags *)
Extract Constant HWLocal.frame => "Ursalocal.frame".
Extract Constant HWLocal.tables => "Ursalocal.tables".
Extract Constant HWLocal.table_read => "Ursalocal.table_read".
Extract Constant HWLocal.size_limit => "Ursalocal.size_limit".
(* [max_reg_function], memoized for the last function (functions are
   immutable): HWFast computes its port numbers from it at every step *)
Extract Constant HWFast.mrf =>
  "(let last = ref None in fun f -> match !last with Some (g, v) when g == f -> v | _ -> let v = RTL.max_reg_function f in last := Some (f, v); v)".
(* the identity, caching the last result (pure functions; the function
   argument compared by physical equality, which the cache keeps alive) *)
Extract Constant HWFast.mpf =>
  "(let last = ref None in fun f -> match !last with Some (g, v) when g == f -> v | _ -> let v = RTL.max_pc_function f in last := Some (f, v); v)".
Extract Constant HWFast.memo1 =>
  "(fun g -> let last = ref None in fun a -> match !last with Some (a', v) when a' == a -> v | _ -> let v = g a in last := Some (a, v); v)".
Extract Constant HWFast.memo2 =>
  "(fun g -> let last = ref None in fun a b -> match !last with Some (a', b', v) when a' = a && b' == b -> v | _ -> let v = g a b in last := Some (a, b, v); v)".
Extract Constant HWStub.mmio_read_ident => "fun k -> Camlcoq.intern_string (mmio_read_name k)".
Extract Constant HWStub.unit_id_of =>
  "fun id -> Camlcoq.Z.of_sint (Ursaaux.unit_id_of (Camlcoq.extern_atom id))".
Extract Constant HWStub.mmio_write_ident => "fun k -> Camlcoq.intern_string (mmio_write_name k)".

(* Cabs *)
Extract Constant Cabs.loc =>
"{ lineno : int;
   filename: string;
   byteno: int;
   ident : int;
 }".
Extract Inlined Constant Cabs.string => "String.t".
Extract Constant Cabs.char_code => "int64".

(* Processor-specific extraction directives *)

Load extractionMachdep.

(* Avoid name clashes *)
Extraction Blacklist List String Int.

Extraction Floats.Float.


(*
(* Cutting the dependency to R. *)
Extract Inlined Constant Defs.F2R => "fun _ -> assert false".
Extract Inlined Constant Binary.FF2R => "fun _ -> assert false".
Extract Inlined Constant Binary.B2R => "fun _ -> assert false".
Extract Inlined Constant Binary.round_mode => "fun _ -> assert false".
Extract Inlined Constant Bracket.inbetween_loc => "fun _ -> assert false".
*)

(* Needed in Coq 8.4 to avoid problems with Function definitions. *)
Set Extraction AccessOpaque.

(* Go! *)

Cd "extraction".

Separate Extraction
   Compiler.transf_c_program Compiler.transf_cminor_program
   UrsaCompiler.transf_c_program_hw UrsaCompiler.transf_c_program_hw_fast HWLocal.transf_c_program_hw_local HWFast.mport_of HWFast.lport_of HWFast.fport_of HWFast.narrow_regs HWFast.sport_of
   Ctypes.build_composite_env Ctypes.layout_struct Ctypes.link_program
   Initializers.transl_init Initializers.constval
   Csyntax.Eindex Csyntax.Epreincr Csyntax.Eselection
   Ctyping.typecheck_program
   Ctyping.epostincr Ctyping.epostdecr Ctyping.epreincr Ctyping.epredecr
   Ctyping.eselection
   Ctypes.make_program
   Clight.type_of_function
   Conventions1.callee_save_type Conventions1.is_float_reg
   Conventions1.int_caller_save_regs Conventions1.float_caller_save_regs
   Conventions1.int_callee_save_regs Conventions1.float_callee_save_regs
   Conventions1.dummy_int_reg Conventions1.dummy_float_reg
   Conventions1.allocatable_registers
   Op.globals_addressing Op.globals_operation
   RTL.instr_defs RTL.instr_uses
   Machregs.mregs_for_operation Machregs.mregs_for_builtin
   Machregs.two_address_op Machregs.is_stack_reg
   Machregs.destroyed_at_indirect_call
   AST.signature_main AST.globals_of_builtin_args
   Floats.Float32.from_parsed Floats.Float.from_parsed
   Floats.Float.of_bits Floats.Float.to_bits
   Floats.Float32.of_bits Floats.Float32.to_bits
   (* Globalenvs.Senv.invert_symbol *)
   Parser.translation_unit_file.
