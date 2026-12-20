(** * The CPU back end, from RTL to Asm, under CompCertO's conventions

    [transf_rtl_backend] (Unusedglob, which is disabled, then Allocation
    through Asmgen) is a forward simulation from [RTL.semantics tp] to
    [Asm.semantics asm] for [cc_compcert_dom] (outgoing) and
    [cc_compcert_cod] (incoming).  The [cc_c_level] slot of CompCertO's
    expanded conventions, which the front end and the RTL optimizations
    fill in the full compiler, is filled here with RTL self-simulations. *)

Require Import Coqlib.
Require Import Errors.
Require Import AST.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import LanguageInterface.
Require Import Invariant.
Require Import CKLR.
Require Import Inject.
Require Import InjectFootprint.
Require Import Smallstep.
Require Import CallconvAlgebra.
Require Import Compopts.
Require Import CallConv.
Require Import Compiler.
Require RTL RTLtyping Asm.
Require Import Asmrel.
Require Import UrsaCompiler.

(** The [cc_c_level] self-simulation of a well-typed RTL program. *)
Lemma rtl_c_level_selfsim tp:
  RTLtyping.wt_program tp ->
  forward_simulation cc_c_level cc_c_level (RTL.semantics tp) (RTL.semantics tp).
Proof.
  intros WT. unfold cc_c_level.
  eapply compose_forward_simulations.
  { eapply preserves_fsim. eapply ValueAnalysis.RTL_ro_preserves. }
  eapply compose_forward_simulations.
  { eapply preserves_fsim. eapply RTLtyping.rtl_wt; eauto. }
  apply RTLrel.semantics_rel.
Qed.

Lemma transf_rtl_backend_inv tp asm:
  transf_rtl_backend tp = OK asm ->
  exists p14 p15 p16 p17 p18 p19 p20,
    match_if unusedglob_enabled Unusedglobproof.match_prog tp p14 /\
    Allocproof.match_prog p14 p15 /\
    Tunnelingproof.match_prog p15 p16 /\
    Linearizeproof.match_prog p16 p17 /\
    CleanupLabelsproof.match_prog p17 p18 /\
    match_if Compopts.debug Debugvarproof.match_prog p18 p19 /\
    Stackingproof.match_prog p19 p20 /\
    Asmgenproof.match_prog p20 asm.
Proof.
  intros T. unfold transf_rtl_backend, time in T. rewrite ! compose_print_identity in T. simpl in T.
  pose (p14 := tp).
  assert (P14: partial_if unusedglob_enabled Unusedglob.transform_program tp = OK p14) by reflexivity.
  destruct (Allocation.transf_program tp) as [p15|e] eqn:P15; simpl in T; try discriminate.
  set (p16 := Tunneling.tunnel_program p15) in *.
  destruct (Linearize.transf_program p16) as [p17|e] eqn:P17; simpl in T; try discriminate.
  set (p18 := CleanupLabels.transf_program p17) in *.
  destruct (partial_if debug Debugvar.transf_program p18) as [p19|e] eqn:P19; simpl in T; try discriminate.
  destruct (Stacking.transf_program p19) as [p20|e] eqn:P20; simpl in T; try discriminate.
  exists p14, p15, p16, p17, p18, p19, p20.
  split; [eapply partial_if_match; eauto; apply Unusedglobproof.transf_program_match|].
  split; [apply Allocproof.transf_program_match; auto|].
  split; [apply Tunnelingproof.transf_program_match|].
  split; [apply Linearizeproof.transf_program_match; auto|].
  split; [apply CleanupLabelsproof.transf_program_match; auto|].
  split; [eapply partial_if_match; eauto; apply Debugvarproof.transf_program_match|].
  split; [apply Stackingproof.transf_program_match; auto|].
  apply Asmgenproof.transf_program_match; auto.
Qed.

(** Register allocation type-checks its input, so a program accepted by
    the back end is well typed. *)
Lemma transf_rtl_backend_wt tp asm:
  transf_rtl_backend tp = OK asm -> RTLtyping.wt_program tp.
Proof.
  intros T.
  destruct (transf_rtl_backend_inv _ _ T)
    as (p14 & p15 & p16 & p17 & p18 & p19 & p20 & M13 & M14 & _).
  assert (E14: p14 = tp) by (unfold match_if, unusedglob_enabled in M13; auto). subst p14.
  eapply Allocproof.wt_prog; eauto.
Qed.

Theorem backend_fsim tp asm:
  transf_rtl_backend tp = OK asm ->
  forward_simulation cc_compcert_dom cc_compcert_cod (RTL.semantics tp) (Asm.semantics asm).
Proof.
  intros T.
  destruct (transf_rtl_backend_inv _ _ T)
    as (p14 & p15 & p16 & p17 & p18 & p19 & p20 & M13 & M14 & M15 & M16 & M17 & M18 & M19 & M20).
  assert (E14: p14 = tp) by (unfold match_if, unusedglob_enabled in M13; auto). subst p14.
  eapply open_fsim_ccref; [apply cc_compcert_collapse | apply cc_compcert_expand |].
  eapply compose_forward_simulations.
    apply rtl_c_level_selfsim. eapply Allocproof.wt_prog; eauto.
  eapply compose_forward_simulations.
    apply (RTLrel.semantics_rel inj).
  eapply compose_forward_simulations.
    eapply Allocproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply Tunnelingproof.transf_program_correct; eassumption.
  eapply compose_identity_pass.
    eapply Linearizeproof.transf_program_correct; eassumption.
  eapply compose_identity_pass.
    eapply CleanupLabelsproof.transf_program_correct; eassumption.
  eapply compose_optional_pass; eauto using compose_identity_pass.
    exact Debugvarproof.transf_program_correct.
  eapply compose_forward_simulations.
    rewrite <- cc_stacking_lm, cc_lm_stacking.
    eapply Stackingproof.transf_program_correct with (rao := Asmgenproof0.return_address_offset).
    exact Asmgenproof.return_address_exists.
    eassumption.
  eapply compose_forward_simulations.
    eapply Asmgenproof.transf_program_correct; eassumption.
  apply semantics_asm_rel.
Qed.

(** ** With the memory-resident device *)

Require Import UrsaMProduct UrsaMDev UrsaMTransp UrsaMStruct.

Lemma rtl_at_external_determ p: at_external_determ (RTL.semantics p).
Proof.
  intros se s q q' A1 A2. inv A1; inv A2. congruence.
Qed.

Theorem backend_mfsim H lay tp asm:
  transf_rtl_backend tp = OK asm ->
  forward_simulation cc_compcert_dom cc_compcert_cod
    (mproduct (mdev_c H lay) (RTL.semantics tp))
    (mproduct (mdev_asm H lay) (Asm.semantics asm)).
Proof.
  intros T. apply mproduct_fsim.
  - apply cc_compcert_dom_transparent.
  - apply cc_compcert_cod_reset_transparent.
  - apply rtl_at_external_determ.
  - apply backend_fsim; auto.
Qed.
