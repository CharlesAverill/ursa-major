(** * The front end, as a big-step simulation

    1. [mmio_reflect]: a convention reflects MMIO calls when a target
       query that is an MMIO call can only be related to a source query
       that is an MMIO call too.  The memory-injection conventions and
       the invariants do; the property is closed under composition.
    2. [reserve_fsim]: [reserve_mmio] preserves big-step simulations whose
       convention reflects MMIO calls.
    3. [front_gs]: CompCertOC's front end and RTL optimizations (Clight to
       RTL after dead code elimination), with the composition of their
       conventions, [cc_front].
    4. [transf_c_program_hw_inv]: the passes of Ursa Major's pipeline. *)

Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext InvariantC VCompBig CallConvLibs.
Require Import ValueAnalysis Invariant.
Require Import Compopts CallConv Compiler Compilerproof RTLselfsim.
Require Clight RTL.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require Import HWStub UrsaDevice UrsaCompiler.
Require HWAddr HWAddrproof HWCoalesce HWCoalesceproof.

(** ** Conventions that reflect MMIO calls *)

Definition mmio_reflect (cc: GS.callconv li_c li_c) : Prop :=
  forall w se1 se2 q1 q2,
  GS.match_senv cc w se1 se2 ->
  GS.match_query cc w q1 q2 ->
  mmio_query se2 q2 -> mmio_query se1 q1.

Lemma inv_mmio_reflect (I: Invariant.invariant li_c): mmio_reflect (cc_unit_world (Invariant.cc_inv I)).
Proof.
  intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq. destruct Hse, Hq. auto.
Qed.

Lemma compose_mmio_reflect cc1 cc2:
  mmio_reflect cc1 -> mmio_reflect cc2 -> mmio_reflect (cc1 @ cc2).
Proof.
  intros H1 H2 [se [w1 w2]] se1 se3 q1 q3 [Hse1 Hse2] (q2 & Hq1 & Hq2) Hm.
  eapply H1; eauto.
Qed.

Lemma match_stbls_symbol_inv f se1 se2 id b2 v1:
  Genv.match_stbls f se1 se2 ->
  Genv.find_symbol se2 id = Some b2 ->
  Val.inject f v1 (Vptr b2 Ptrofs.zero) ->
  v1 <> Vundef ->
  exists b1, Genv.find_symbol se1 id = Some b1 /\ v1 = Vptr b1 Ptrofs.zero.
Proof.
  intros MS FS INJ DEF. inv INJ; [|congruence].
  unfold Genv.find_symbol in *.
  assert (S1: (Genv.genv_symb se1) ! id = Some b1).
  { eapply Genv.mge_symb; eauto. }
  exists b1. split; auto.
  assert (G: sup_In b1 (Genv.genv_sup se1)) by (eapply Genv.genv_symb_range; eauto).
  destruct (Genv.mge_dom MS G) as (b2' & F').
  rewrite F' in H2. inv H2.
  match goal with H: _ = Ptrofs.add _ _ |- _ => change (Ptrofs.repr 0) with Ptrofs.zero in H; rewrite Ptrofs.add_zero in H; subst; auto end.
Qed.

Lemma cc_c_query_mmio_reflect R w se1 se2 q1 q2:
  Genv.match_stbls (mi R w) se1 se2 ->
  cc_c_query R w q1 q2 -> mmio_query se2 q2 -> mmio_query se1 q1.
Proof.
  intros MS Hq Hm. inv Hq. inv Hm.
  - edestruct match_stbls_symbol_inv as (b1 & A & B); eauto. subst.
    eapply mmio_query_read; eauto.
  - edestruct match_stbls_symbol_inv as (b1 & A & B); eauto. subst.
    eapply mmio_query_write; eauto.
Qed.

Lemma c_injp_mmio_reflect: mmio_reflect c_injp.
Proof.
  intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq.
  eapply cc_c_query_mmio_reflect; eauto. eapply match_stbls_proj; eauto.
Qed.

Lemma c_ext_mmio_reflect: mmio_reflect c_ext.
Proof.
  intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq. subst se2.
  eapply cc_c_query_mmio_reflect; eauto. apply Genv.match_stbls_id.
Qed.

(** ** [reserve_mmio] preserves big-step simulations *)

Section RESERVE_FSIM.

Context (cc: GS.callconv li_c li_c) (L1 L2: Smallstep.semantics li_c li_c).

Theorem reserve_fsim:
  mmio_reflect cc ->
  GS.forward_simulation cc L1 L2 ->
  GS.forward_simulation cc (reserve_mmio L1) (reserve_mmio L2).
Proof.
  intros HR [[index order ms Hsk props wf]].
  constructor.
  apply (@GS.Forward_simulation _ _ cc (reserve_mmio L1) (reserve_mmio L2) index order ms); auto.
  intros se1 se2 w Hse Hse1.
  specialize (props se1 se2 w Hse Hse1).
  constructor.
  - intros q1 q2 Hq. cbn. eapply GS.fsim_match_valid_query; eauto.
  - intros. cbn in *. eapply GS.fsim_match_initial_states; eauto.
  - intros. cbn in *. eapply GS.fsim_match_final_states; eauto.
  - intros gw i s1 s2 q1 Hms [Hq1 Hn1]. cbn in *.
    edestruct (GS.fsim_match_external props) as (wA & q2 & A & B & C & D & E); eauto.
    exists wA, q2. split; [split; auto|]. intro M2. apply Hn1. eapply HR; eauto.
    split; auto.
  - intros s1 t s1' Hstep gw i s2 Hms. cbn in *.
    eapply GS.fsim_simulation; eauto.
Qed.

End RESERVE_FSIM.

(** ** The front end *)

Definition cc_front : GS.callconv li_c li_c :=
  ro @ c_injp @ c_injp @ (wt_c @ c_ext) @ c_ext @ c_injp @ c_ext @ c_injp @
  (ro @ c_injp) @ (ro @ c_injp) @ (ro @ c_injp).

Lemma cc_front_mmio_reflect: mmio_reflect cc_front.
Proof.
  unfold cc_front. repeat apply compose_mmio_reflect;
    auto using inv_mmio_reflect, c_injp_mmio_reflect, c_ext_mmio_reflect.
Qed.

Lemma front_gs p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13:
  SimplLocalsproofC.match_prog p1 p2 ->
  Cshmgenproof.match_prog p2 p3 ->
  CminorgenproofC.match_prog p3 p4 ->
  SelectionproofC.match_prog p4 p5 ->
  RTLgenproofC.match_prog p5 p6 ->
  match_if optim_tailcalls TailcallproofC.match_prog p6 p7 ->
  InliningproofC.match_prog p7 p8 ->
  Renumberproof.match_prog p8 p9 ->
  match_if optim_constprop ConstpropproofC.match_prog p9 p10 ->
  match_if optim_constprop Renumberproof.match_prog p10 p11 ->
  match_if optim_CSE CSEproofC.match_prog p11 p12 ->
  match_if optim_redundancy DeadcodeproofC.match_prog p12 p13 ->
  GS.forward_simulation cc_front (Clight.semantics1 p1) (RTL.semantics p13).
Proof.
  intros M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12. unfold cc_front.
  eapply st_fsim_vcomp. apply NEWSIM.
    eapply top_ro_selfsim; eassumption.
  eapply st_fsim_vcomp.
    eapply SimplLocalsproofC.transf_program_correct'; eassumption.
  eapply compose_identity_pass.
    eapply Cshmgenproof.transl_program_correct; eassumption.
  eapply st_fsim_vcomp.
    eapply CminorgenproofC.transl_program_correct; eassumption.
  eapply st_fsim_vcomp.
    eapply SelectionproofC.transf_program_correct; eassumption.
  eapply st_fsim_vcomp.
    eapply RTLgenproofC.transf_program_correct; eassumption.
  eapply st_fsim_vcomp.
    eapply RTL_injp_selfsim.
  eapply st_fsim_vcomp.
    unfold match_if in M6. destruct (optim_tailcalls tt).
    eapply TailcallproofC.transf_program_correct; eauto.
    subst. eapply RTL_ext_selfsim.
  eapply st_fsim_vcomp.
    eapply InliningproofC.transf_program_correct; eassumption.
  eapply compose_identity_pass.
    eapply Renumberproof.transf_program_correct; eassumption.
  eapply st_fsim_vcomp.
  { unfold match_if in M9. destruct (optim_constprop tt).
    eapply ConstpropproofC.transf_program_correct; eassumption.
    subst. apply va_interface_selfsim. }
  eapply compose_identity_pass.
    unfold match_if in M10. destruct (optim_constprop tt).
    eapply Renumberproof.transf_program_correct; eassumption.
    subst. eapply identity_forward_simulation.
  eapply st_fsim_vcomp.
  { unfold match_if in M11. destruct (optim_CSE tt).
    eapply CSEproofC.transf_program_correct; eassumption.
    subst. apply va_interface_selfsim. }
  { unfold match_if in M12. destruct (optim_redundancy tt).
    eapply DeadcodeproofC.transf_program_correct; eassumption.
    subst. apply va_interface_selfsim. }
Qed.

(** ** The pipeline, relationally *)

Lemma transf_c_program_hw_inv p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 tp,
    SimplExpr.transl_program p = OK p1 /\
    SimplLocalsproofC.match_prog p1 p2 /\
    Cshmgenproof.match_prog p2 p3 /\
    CminorgenproofC.match_prog p3 p4 /\
    SelectionproofC.match_prog p4 p5 /\
    RTLgenproofC.match_prog p5 p6 /\
    match_if optim_tailcalls TailcallproofC.match_prog p6 p7 /\
    InliningproofC.match_prog p7 p8 /\
    Renumberproof.match_prog p8 p9 /\
    match_if optim_constprop ConstpropproofC.match_prog p9 p10 /\
    match_if optim_constprop Renumberproof.match_prog p10 p11 /\
    match_if optim_CSE CSEproofC.match_prog p11 p12 /\
    match_if optim_redundancy DeadcodeproofC.match_prog p12 p13 /\
    (exists p13a, HWAddrproof.match_prog false p13 p13a /\ HWCoalesceproof.match_prog p13a p14) /\
    ursa_split p14 = OK (tp, designs) /\
    transf_rtl_backend tp = OK asm.
Proof.
  intros T. unfold transf_c_program_hw in T.
  destruct (SimplExpr.transl_program p) as [p1|e] eqn:P1; simpl in T; try discriminate.
  unfold print in T.
  destruct (SimplLocals.transf_program p1) as [p2|e] eqn:P2; simpl in T; try discriminate.
  destruct (Cshmgen.transl_program p2) as [p3|e] eqn:P3; simpl in T; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|e] eqn:P4; simpl in T; try discriminate.
  destruct (Selection.sel_program p4) as [p5|e] eqn:P5; simpl in T; try discriminate.
  destruct (RTLgen.transl_program p5) as [p6|e] eqn:P6; simpl in T; try discriminate.
  unfold transf_rtl_program_hw in T.
  destruct (transf_rtl_opt p6) as [p13|e] eqn:P13; simpl in T; try discriminate.
  destruct (time "Hardware address hoisting" (HWAddr.transf_program is_hardware_function) p13)
    as [p13a|e] eqn:P13a; simpl in T; try discriminate.
  unfold time in P13a.
  destruct (time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p13a)
    as [p14|e] eqn:P14; simpl in T; try discriminate.
  unfold time in P14.
  destruct (ursa_split p14) as [[tp ds]|e] eqn:PS; simpl in T; try discriminate.
  destruct (transf_rtl_backend tp) as [a|e] eqn:PB; simpl in T; try discriminate.
  inv T.
  unfold transf_rtl_opt, time in P13. rewrite ! compose_print_identity in P13. simpl in P13.
  set (p7 := total_if optim_tailcalls Tailcall.transf_program p6) in *.
  destruct (Inlining.transf_program p7) as [p8|e] eqn:P8; simpl in P13; try discriminate.
  set (p9 := Renumber.transf_program p8) in *.
  set (p10 := total_if optim_constprop Constprop.transf_program p9) in *.
  set (p11 := total_if optim_constprop Renumber.transf_program p10) in *.
  destruct (partial_if optim_CSE CSE.transf_program p11) as [p12|e] eqn:P12; simpl in P13; try discriminate.
  exists p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, tp.
  split; [auto|].
  split; [apply SimplLocalsproofC.match_transf_program; auto|].
  split; [apply Cshmgenproof.transf_program_match; auto|].
  split; [apply CminorgenproofC.transf_program_match; auto|].
  split; [apply SelectionproofC.transf_program_match; auto|].
  split; [apply RTLgenproofC.transf_program_match; auto|].
  split; [apply total_if_match; apply TailcallproofC.transf_program_match|].
  split; [apply InliningproofC.transf_program_match; auto|].
  split; [apply Renumberproof.transf_program_match; auto|].
  split; [apply total_if_match; apply ConstpropproofC.transf_program_match|].
  split; [apply total_if_match; apply Renumberproof.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply CSEproofC.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply DeadcodeproofC.transf_program_match|].
  split. { exists p13a. split; [eapply (HWAddrproof.transf_program_match false); eauto|].
           eapply HWCoalesceproof.transf_program_match; eauto. }
  split; auto.
Qed.
