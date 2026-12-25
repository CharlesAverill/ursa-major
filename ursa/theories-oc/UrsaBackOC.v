(** * Ursa Major: the CompCertOC back end as one big-step simulation

    [backend_gs]: the RTL -> Asm passes, under CompCertOC's convention
    [cc_compcert = ro @ wt_c @ cc_c_asm_injp_new @ asm_ext], whose
    worlds are accessible from one external call to the next. *)

Require Import Coqlib Errors AST Linking Smallstep.
Require Import LanguageInterface CallconvAlgebra Invariant.
Require Import CKLR Inject InjectFootprint Extends.
Require Import Mach Locations Conventions Asm.
Require Import ValueAnalysis.
Require Import Allocproof Lineartyping Asmgenproof0.
Require Import Maps Stacklayout.
Require Import CallconvBig CallConvAlgebra CallConvLibs.
Require Import Injp Ext CAnew StackingproofC StackingRefine Composition.
Unset Program Cases.
Infix "@" := GS.cc_compose (at level 30, right associativity).

(** CompCertOC's [cc_collapse], restricted to the back end. *)
Lemma cc_collapse_back :
  cctrans
    ( ro @ wt_c @ c_injp @
      (wt_c @ c_ext @ cc_c_locset) @
      locset_ext @
      (wt_loc @ cc_stacking_injp) @
      (mach_ext @ cc_mach_asm)
    )
    cc_compcert.
Proof.
  unfold cc_compcert.
  etransitivity.
  rewrite !cc_compose_assoc_2.
  rewrite cctrans_lessdef_c_ext.
  rewrite cc_compose_assoc_2.

  rewrite (cc_compose_assoc_1 wt_c).
  rewrite (cc_compose_assoc_1 wt_c).
  rewrite (cc_compose_assoc_1 (wt_c @ _ )).
  rewrite (cc_compose_assoc_2 wt_c).
  rewrite cctrans_wt_c_compose.

  rewrite cc_compose_assoc_2.
  rewrite (cc_compose_assoc_1 wt_loc).
  rewrite cctrans_wt_loc_stacking.

  rewrite (cc_compose_assoc_1 cc_c_locset).
  rewrite CL_trans_ext.

  rewrite cc_compose_assoc_2.
  rewrite (cc_compose_assoc_1 c_ext).
  rewrite cctrans_ext_comp.

  rewrite (cc_compose_assoc_1 c_ext).
  rewrite CL_trans_ext1.

  rewrite cc_compose_assoc_2.
  rewrite (cc_compose_assoc_1 c_injp).
  rewrite CL_trans_injp1.

  rewrite cc_compose_assoc_2.
  rewrite (cc_compose_assoc_1 locset_ext).
  rewrite (cc_compose_assoc_1 locset_injp).
  rewrite cctrans_injp_ext_ccstacking.

  rewrite MA_trans_ext2.

  rewrite (cc_compose_assoc_1 cc_stacking_injp).
  rewrite (cc_compose_assoc_1 cc_c_locset).
  rewrite cctrans_CAinjp.
  reflexivity. reflexivity.
Qed.

Require Import Compopts VCompBig CallConv Compiler Compilerproof RTLselfsim InvariantC.
Require RTL RTLtyping LTL Linear Mach.
Require Allocation Tunneling Linearize CleanupLabels Debugvar Stacking Asmgen.
Require Allocproof Linearizeproof CleanupLabelsproof Debugvarproof Asmgenproof.
Require AllocproofC TunnelingproofC StackingproofC AsmgenproofC.
Require Import UrsaCompiler.

Lemma transf_rtl_backend_inv tp asm:
  transf_rtl_backend tp = OK asm ->
  exists p15 p16 p17 p18 p19 p20,
    Allocproof.match_prog tp p15 /\
    TunnelingproofC.match_prog p15 p16 /\
    Linearizeproof.match_prog p16 p17 /\
    CleanupLabelsproof.match_prog p17 p18 /\
    match_if Compopts.debug Debugvarproof.match_prog p18 p19 /\
    StackingproofC.match_prog p19 p20 /\
    Asmgenproof.match_prog p20 asm.
Proof.
  intros T. unfold transf_rtl_backend, time in T. rewrite ! compose_print_identity in T. simpl in T.
  destruct (Allocation.transf_program tp) as [p15|e] eqn:P15; simpl in T; try discriminate.
  set (p16 := Tunneling.tunnel_program p15) in *.
  destruct (Linearize.transf_program p16) as [p17|e] eqn:P17; simpl in T; try discriminate.
  set (p18 := CleanupLabels.transf_program p17) in *.
  destruct (partial_if debug Debugvar.transf_program p18) as [p19|e] eqn:P19; simpl in T; try discriminate.
  destruct (Stacking.transf_program p19) as [p20|e] eqn:P20; simpl in T; try discriminate.
  exists p15, p16, p17, p18, p19, p20.
  split; [apply Allocproof.transf_program_match; auto|].
  split; [apply TunnelingproofC.transf_program_match|].
  split; [apply Linearizeproof.transf_program_match; auto|].
  split; [apply CleanupLabelsproof.transf_program_match; auto|].
  split; [eapply partial_if_match; eauto; apply Debugvarproof.transf_program_match|].
  split; [apply StackingproofC.transf_program_match; auto|].
  apply Asmgenproof.transf_program_match; auto.
Qed.

(** Register allocation type-checks its input. *)
Lemma transf_rtl_backend_wt tp asm:
  transf_rtl_backend tp = OK asm -> RTLtyping.wt_program tp.
Proof.
  intros T. destruct (transf_rtl_backend_inv _ _ T) as (p15 & p16 & p17 & p18 & p19 & p20 & M & _).
  eapply Allocproof.wt_prog; eauto.
Qed.

Theorem backend_gs tp asm:
  transf_rtl_backend tp = OK asm ->
  GS.forward_simulation cc_compcert (RTL.semantics tp) (Asm.semantics asm).
Proof.
  intros T.
  destruct (transf_rtl_backend_inv _ _ T)
    as (p15 & p16 & p17 & p18 & p19 & p20 & M14 & M15 & M16 & M17 & M18 & M19 & M20).
  rewrite <- cc_collapse_back.
  eapply st_fsim_vcomp.
    eapply RTL_ro_selfsim.
  eapply st_fsim_vcomp.
    eapply preserves_fsim. eapply RTLtyping.rtl_wt. eapply Allocproof.wt_prog; eauto.
  eapply st_fsim_vcomp.
    eapply RTL_injp_selfsim.
  eapply st_fsim_vcomp.
    eapply AllocproofC.transf_program_correct; eassumption.
  eapply st_fsim_vcomp.
    eapply TunnelingproofC.transf_program_correct; eassumption.
  eapply compose_identity_pass.
    eapply Linearizeproof.transf_program_correct; eassumption.
  eapply compose_identity_pass.
    eapply CleanupLabelsproof.transf_program_correct; eassumption.
  eapply compose_optional_pass; eauto using compose_identity_pass'.
  intros. eapply NEWSIM.
    eapply Debugvarproof.transf_program_correct; eassumption.
  eapply st_fsim_vcomp.
    eapply StackingproofC.transf_program_correct with (rao := Asmgenproof0.return_address_offset).
    exact Asmgenproof.return_address_exists. eassumption.
    eapply AsmgenproofC.transf_program_correct; eassumption.
Qed.
