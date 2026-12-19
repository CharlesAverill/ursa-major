(** * The front end and the RTL-level system

    1. [mmio_reflect]: a convention reflects MMIO calls when a target
       query that is an MMIO call can only be related to a source query
       that is an MMIO call too.  CKLR conventions ([cc_c R]) and
       invariants do; the property is closed under composition.
    2. [reserve_fsim]: [reserve_mmio] preserves open simulations whose
       outgoing convention reflects MMIO calls.
    3. [front_fsim]: CompCertO's front end and RTL optimizations
       (Clight to RTL after dead code elimination), with the C-level
       convention [cc_c_level = ro @ wt_c @ injp] on both sides.
    4. [ursa_rtl_system_correct]: the heterogeneous pipeline, from the
       Clight program to the software RTL program composed with the
       Koika devices. *)

Require Import Coqlib.
Require Import Maps.
Require Import Errors.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import LanguageInterface.
Require Import Invariant.
Require Import CKLR.
Require Import Smallstep.
Require Import CallconvAlgebra.
Require Import Compopts.
Require Import CallConv.
Require Import Compiler.
Require Clight RTL.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaCompiler.
Require UrsaLayer3.

(** ** Conventions that reflect MMIO calls *)

Definition mmio_reflect {liA: language_interface} (cc: callconv li_c li_c) : Prop :=
  forall w se1 se2 q1 q2,
  match_senv cc w se1 se2 ->
  match_query cc w q1 q2 ->
  mmio_query se2 q2 -> mmio_query se1 q1.

Arguments mmio_reflect : clear implicits.

Lemma cc_id_mmio_reflect: mmio_reflect li_c cc_id.
Proof.
  intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq. subst. auto.
Qed.

Lemma inv_mmio_reflect (I: invariant li_c): mmio_reflect li_c (cc_inv I).
Proof.
  intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq.
  destruct Hse, Hq. auto.
Qed.

Lemma compose_mmio_reflect cc1 cc2:
  mmio_reflect li_c cc1 -> mmio_reflect li_c cc2 -> mmio_reflect li_c (cc1 @ cc2).
Proof.
  intros H1 H2 [[se w1] w2] se1 se3 q1 q3 [Hse1 Hse2] (q2 & Hq1 & Hq2) Hm.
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
  destruct (Genv.mge_dom MS b1 G) as (b2' & F').
  rewrite F' in H2. inv H2.
  rewrite Ptrofs.add_zero in H3. subst. auto.
Qed.

Lemma cc_c_mmio_reflect R: mmio_reflect li_c (cc_c R).
Proof.
  intros w se1 se2 q1 q2 Hse Hq Hm. cbn in Hse, Hq.
  apply match_stbls_proj in Hse.
  inv Hq. inv Hm.
  - edestruct match_stbls_symbol_inv as (b1 & A & B); eauto. subst.
    eapply mmio_query_read; eauto.
  - edestruct match_stbls_symbol_inv as (b1 & A & B); eauto. subst.
    eapply mmio_query_write; eauto.
Qed.

Lemma cc_c_level_mmio_reflect: mmio_reflect li_c cc_c_level.
Proof.
  unfold cc_c_level. repeat apply compose_mmio_reflect;
    auto using inv_mmio_reflect, cc_c_mmio_reflect.
Qed.

(** ** [reserve_mmio] preserves simulations *)

Section RESERVE_FSIM.

Context {liB1 liB2: language_interface} (ccA: callconv li_c li_c) (ccB: callconv liB1 liB2).
Context (L1: semantics li_c liB1) (L2: semantics li_c liB2).

Theorem reserve_fsim:
  mmio_reflect li_c ccA ->
  forward_simulation ccA ccB L1 L2 ->
  forward_simulation ccA ccB (reserve_mmio L1) (reserve_mmio L2).
Proof.
  intros HR [[index order ms Hsk props wf]].
  constructor.
  apply (@Forward_simulation _ _ ccA _ _ ccB (reserve_mmio L1) (reserve_mmio L2) index order ms); auto.
  intros se1 se2 w Hse Hse1.
  specialize (props se1 se2 w Hse Hse1).
  constructor.
  - intros q1 q2 Hq. cbn. eapply fsim_match_valid_query; eauto.
  - intros. cbn in *. eapply fsim_match_initial_states; eauto.
  - intros. cbn in *. eapply fsim_match_final_states; eauto.
  - intros i s1 s2 q1 Hms [Hq1 Hn1]. cbn in *.
    edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (wA & q2 & A & B & C & D); eauto.
    exists wA, q2. split; [split; auto|]. intro M2. apply Hn1. eapply HR; eauto.
    split; auto.
  - intros s1 t s1' Hstep i s2 Hms. cbn in *.
    eapply fsim_simulation; eauto.
Qed.

End RESERVE_FSIM.

(** ** The front end *)

Lemma front_fsim p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13:
  SimplLocalsproof.match_prog p1 p2 ->
  Cshmgenproof.match_prog p2 p3 ->
  Cminorgenproof.match_prog p3 p4 ->
  Selectionproof.match_prog p4 p5 ->
  RTLgenproof.match_prog p5 p6 ->
  match_if optim_tailcalls Tailcallproof.match_prog p6 p7 ->
  Inliningproof.match_prog p7 p8 ->
  Renumberproof.match_prog p8 p9 ->
  match_if optim_constprop Constpropproof.match_prog p9 p10 ->
  match_if optim_constprop Renumberproof.match_prog p10 p11 ->
  match_if optim_CSE CSEproof.match_prog p11 p12 ->
  match_if optim_redundancy Deadcodeproof.match_prog p12 p13 ->
  forward_simulation cc_c_level cc_c_level (Clight.semantics1 p1) (RTL.semantics p13).
Proof.
  intros M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11 M12.
  eapply open_fsim_ccref; [apply cc_c_level_collapse | apply cc_c_level_expand |].
  eapply compose_forward_simulations.
    eapply top_ro_selfsim; eassumption.
  eapply compose_forward_simulations.
    eapply SimplLocalsproof.transf_program_correct'; eassumption.
  eapply compose_identity_pass.
    eapply Cshmgenproof.transl_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply Cminorgenproof.transl_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply Selectionproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply RTLgenproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply RTLrel.semantics_rel.
  eapply compose_forward_simulations.
    unfold match_if in M6. destruct (optim_tailcalls tt).
    eapply Tailcallproof.transf_program_correct; eauto.
    subst. eapply RTLrel.semantics_rel.
  eapply compose_forward_simulations.
    eapply Inliningproof.transf_program_correct; eassumption.
  eapply compose_identity_pass.
    eapply Renumberproof.transf_program_correct; eassumption.
  eapply compose_forward_simulations.
    eapply RTLrel.semantics_rel.
  eapply compose_forward_simulations.
  { unfold match_if in M9. destruct (optim_constprop tt).
    eapply Constpropproof.transf_program_correct; eassumption.
    subst. apply va_interface_selfsim. }
  eapply compose_identity_pass.
    unfold match_if in M10. destruct (optim_constprop tt).
    eapply Renumberproof.transf_program_correct; eassumption.
    subst. eapply identity_forward_simulation.
  eapply compose_forward_simulations.
  { unfold match_if in M11. destruct (optim_CSE tt).
    eapply CSEproof.transf_program_correct; eassumption.
    subst. apply va_interface_selfsim. }
  { unfold match_if in M12. destruct (optim_redundancy tt).
    eapply deadcode_va_correct.
    eapply Deadcodeproof.transf_program_correct'; eassumption.
    subst. apply va_interface_selfsim. }
Qed.

(** ** The pipeline, relationally *)

Lemma transf_c_program_hw_inv p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 tp,
    SimplExpr.transl_program p = OK p1 /\
    SimplLocalsproof.match_prog p1 p2 /\
    Cshmgenproof.match_prog p2 p3 /\
    Cminorgenproof.match_prog p3 p4 /\
    Selectionproof.match_prog p4 p5 /\
    RTLgenproof.match_prog p5 p6 /\
    match_if optim_tailcalls Tailcallproof.match_prog p6 p7 /\
    Inliningproof.match_prog p7 p8 /\
    Renumberproof.match_prog p8 p9 /\
    match_if optim_constprop Constpropproof.match_prog p9 p10 /\
    match_if optim_constprop Renumberproof.match_prog p10 p11 /\
    match_if optim_CSE CSEproof.match_prog p11 p12 /\
    match_if optim_redundancy Deadcodeproof.match_prog p12 p13 /\
    ursa_split p13 = OK (tp, designs) /\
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
  destruct (ursa_split p13) as [[tp ds]|e] eqn:PS; simpl in T; try discriminate.
  destruct (transf_rtl_backend tp) as [a|e] eqn:PB; simpl in T; try discriminate.
  inv T.
  unfold transf_rtl_opt, time in P13. rewrite ! compose_print_identity in P13. simpl in P13.
  set (p7 := total_if optim_tailcalls Tailcall.transf_program p6) in *.
  destruct (Inlining.transf_program p7) as [p8|e] eqn:P8; simpl in P13; try discriminate.
  set (p9 := Renumber.transf_program p8) in *.
  set (p10 := total_if optim_constprop Constprop.transf_program p9) in *.
  set (p11 := total_if optim_constprop Renumber.transf_program p10) in *.
  destruct (partial_if optim_CSE CSE.transf_program p11) as [p12|e] eqn:P12; simpl in P13; try discriminate.
  exists p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, tp.
  split; [auto|].
  split; [apply SimplLocalsproof.match_transf_program; auto|].
  split; [apply Cshmgenproof.transf_program_match; auto|].
  split; [apply Cminorgenproof.transf_program_match; auto|].
  split; [apply Selectionproof.transf_program_match; auto|].
  split; [apply RTLgenproof.transf_program_match; auto|].
  split; [apply total_if_match; apply Tailcallproof.transf_program_match|].
  split; [apply Inliningproof.transf_program_match; auto|].
  split; [apply Renumberproof.transf_program_match; auto|].
  split; [apply total_if_match; apply Constpropproof.transf_program_match|].
  split; [apply total_if_match; apply Renumberproof.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply CSEproof.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply Deadcodeproof.transf_program_match|].
  split; auto.
Qed.

(** ** The RTL-level system *)

(** From the Clight program (the output of [SimplExpr]) to the software
    RTL program composed with the Koika devices.  Direct calls to the
    MMIO functions are reserved (undefined behavior) in the source. *)

Theorem ursa_rtl_system_correct base p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1 tp,
    SimplExpr.transl_program p = OK p1 /\
    transf_rtl_backend tp = OK asm /\
    forward_simulation cc_c_level cc_c_level
      (reserve_mmio (Clight.semantics1 p1))
      (UrsaLayer3.kproduct base designs (RTL.semantics tp)).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & S & B).
  exists p1, tp. split; auto. split; auto.
  pose proof (UrsaLayer3.ursa_split_koika_correct base p13 tp designs S) as L3.
  assert (L3': forward_simulation cc_id cc_id
                 (reserve_mmio (RTL.semantics p13))
                 (UrsaLayer3.kproduct base designs (RTL.semantics tp))).
  { eapply open_fsim_ccref; [| | exact L3]; cbn;
      rewrite cc_compose_id_left; reflexivity. }
  assert (E1: ccref (cc_c_level @ cc_id)%cc cc_c_level) by (rewrite cc_compose_id_right; reflexivity).
  assert (E2: ccref cc_c_level (cc_c_level @ cc_id)%cc) by (rewrite cc_compose_id_right; reflexivity).
  eapply (open_fsim_ccref _ _ _ _ E1 _ _ _ _ E2).
  eapply compose_forward_simulations; [|exact L3'].
  apply reserve_fsim. apply cc_c_level_mmio_reflect.
  eapply front_fsim; eauto.
Qed.
