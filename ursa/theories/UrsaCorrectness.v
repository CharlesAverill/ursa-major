(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  End-to-end correctness statement (draft).                          *)
(*                                                                     *)
(*    Every behavior of the system "CPU running the compiled software  *)
(*    + hardware units", with the MMIO traffic hidden, is a behavior   *)
(*    of the source C program (up to CompCert's usual refinement of    *)
(*    undefined behavior).                                             *)
(*                                                                     *)
(*  See docs/correctness.md.                                           *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Errors.
Require Import AST.
Require Import Smallstep.
Require Import Behaviors.
Require Csyntax Csem Cstrategy RTL Asm.
Require Import Compiler.
Require Import KIR.
Require Import Device.
Require Import HWStubproof.
Require Import UrsaCompiler.

Local Open Scope error_monad_scope.

(** * Pieces reused from CompCert *)

(** The front and middle end of [transf_c_program_hw] are exactly
    CompCert's passes from [SimplExpr] to [Deadcode]; their composition
    is proved like [Compiler.transf_c_program_correct], restricted to the
    corresponding prefix of [CompCert's_passes]. *)
Lemma front_correct:
  forall p p1,
  (do p1 <- SimplExpr.transl_program p;
   do p2 <- SimplLocals.transf_program p1;
   do p3 <- Cshmgen.transl_program p2;
   do p4 <- Cminorgen.transl_program p3;
   do p5 <- Selection.sel_program p4;
   do p6 <- RTLgen.transl_program p5;
   transf_rtl_opt p6) = OK p1 ->
  backward_simulation (Csem.semantics p) (RTL.semantics p1).
Proof.
  (* Compose SimplExprproof ... Deadcodeproof as in Compiler.v; the only
     work is to split [CompCert's_passes] at RTL and to establish the
     receptiveness/determinacy side conditions for RTL (known). *)
Admitted.

(** The back end ([Unusedglob] ... [Asmgen]) preserves traces, including
    the MMIO events of the stubs. *)
Lemma back_correct:
  forall p2 asm,
  transf_rtl_backend p2 = OK asm ->
  backward_simulation (RTL.semantics p2) (Asm.semantics asm).
Proof.
  (* Compose Unusedglobproof ... Asmgenproof as in Compiler.v. *)
Admitted.

(** * The new pieces *)

(** Trace-level product: a device-consistent behavior of the RTL program
    with stubs is, after erasure, a behavior of the product semantics. *)
Lemma lift_product:
  forall p2 U beh,
  sys_behaves (RTL.semantics p2) U beh ->
  program_behaves (product_semantics p2 U) beh.
Proof.
  (* By induction on the execution: every MMIO event of the RTL trace is
     replaced by the corresponding silent pstep_mmio_* step(s), using the
     device run witnessed by [device_consistent]; other steps are
     pstep_rtl.  For [Reacts], coinduction with [erase_inf], and the
     silently-reacting case yields [Diverges]. *)
Admitted.

(** Backward simulations preserve device-consistent behaviors, because
    they preserve traces exactly. *)
Lemma sys_behaves_backward:
  forall L1 L2 U beh,
  backward_simulation L1 L2 ->
  sys_behaves L2 U beh ->
  exists beh1, sys_behaves L1 U beh1 /\ behavior_improves beh1 beh.
Proof.
  (* From [backward_simulation_behavior_improves]; a [Goes_wrong] prefix
     of a device-consistent trace is device-consistent (prefix closure of
     [dev_accepts]). *)
Admitted.

(** * Main theorem *)

Theorem transf_c_program_hw_correct:
  forall p asm hw,
  transf_c_program_hw p = OK (asm, hw) ->
  forall beh,
  sys_behaves (Asm.semantics asm) (units_of (List.map fst hw)) beh ->
  exists beh0, program_behaves (Csem.semantics p) beh0 /\ behavior_improves beh0 beh.
Proof.
  (* C --front_correct--> RTL p1 --ursa_split_correct + product_determinate
     (forward to backward)--> RTL p2 ⊗ D --lift_product--
     RTL p2 + MMIO trace --back_correct + sys_behaves_backward--> Asm asm.
     Composition of [behavior_improves] is transitive. *)
Admitted.
