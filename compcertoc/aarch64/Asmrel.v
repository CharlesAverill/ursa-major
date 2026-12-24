(** The support of the memory only grows in a step of an assembly program
    (AArch64).  The rest of x86/Asmrel.v, the simulation of a program by
    itself under any memory relation, is not proved here: it would need to
    know that [symbol_low] and [symbol_high] respect the relation. *)

Require Import Coqlib Maps.
Require Import AST Integers Values Memory Events Globalenvs Smallstep.
Require Import Asm Asmgenproof.

Lemma step_support se p nb rs1 m1 live1 t rs2 m2 live2:
  step nb (Genv.globalenv se p) (State rs1 m1 live1) t (State rs2 m2 live2) ->
  Mem.sup_include (Mem.support m1) (Mem.support m2).
Proof.
  inversion 1; subst; intros.
  - eapply exec_instr_support; eauto.
  - eapply external_call_support; eauto.
  - eapply external_call_support; eauto.
Qed.
