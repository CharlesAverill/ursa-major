(** * Ursa Major: the end-to-end theorem for fast units ([ccomp -fhw-fast])

    The analogue of [UrsaEnd.ursa_correct] for the pipeline of
    [-fhw-fast] ([UrsaCompiler.transf_c_program_hw_fast]), in the
    configuration of the reference model HWFast0 (HWFast0proof): no
    old memory ports and FPU ports.  Loads, stores and floating-point
    operations in the unit ([o_ext], UrsaAdapter, UrsaKAsmStore), chaining ([-fhw-depth]),
    if-conversion ([-fhw-branches]), hardware inlining ([-fhw-inline],
    HWInlineproof: in the slot of CompCertOC's front end where an RTL
    injp self-simulation stands), loop unrolling ([-fhw-unroll],
    HWUnrollproof), scheduling ([-fhw-sched], HWRenameproof and
    HWSchedproof) and narrowing ([-fhw-narrow], HWNarrowproof) are
    covered.

    The chain is that of [ursa_correct], with [ursa_split_fast_correct]
    (UrsaSplitFastproof) in place of the split and [kasm_fsim_fast]
    (UrsaFastLift) in place of [kasm_fsim]: the circuits of the fast
    designs refine the fast value-level units ([vfast], one clock cycle
    per block) cycle for cycle (HWFastproof). *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition.
Require Import Invariant.
Require Import Maps CKLR Inject InjectFootprint Extends Injp Ext InvariantC ValueAnalysis.
Require Import Compopts CallConv Compiler RTLselfsim.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require HWCoalesceproof HWInline HWInlineproof HWUnroll HWUnrollproof.
Require HWRename HWRenameproof HWSched HWSchedproof.
Require CallconvAlgebra.
Require Clight RTL Asm RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC.
Require Import HWFast UrsaFastLift UrsaSplitFastproof.
Require HWAddrproof.

Require Import UrsaCircuit UrsaAdapter UrsaUnits.

Section FAST.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

(** ** The front end, with the hardware inlining pass

    [UrsaFrontOC.front_gs], where the [c_injp] self-simulation of RTL
    after RTLgen is replaced by the inlining pass when it runs (the same
    convention). *)

Lemma front_gs_hw p1 p2 p3 p4 p5 p6 p6' p6u p7 p8 p9 p10 p11 p12 p13:
  SimplLocalsproofC.match_prog p1 p2 ->
  Cshmgenproof.match_prog p2 p3 ->
  CminorgenproofC.match_prog p3 p4 ->
  SelectionproofC.match_prog p4 p5 ->
  RTLgenproofC.match_prog p5 p6 ->
  p6' = p6 \/ HWInlineproof.match_prog p6 p6' ->
  HWUnrollproof.match_prog p6' p6u ->
  match_if optim_tailcalls TailcallproofC.match_prog p6u p7 ->
  InliningproofC.match_prog p7 p8 ->
  Renumberproof.match_prog p8 p9 ->
  match_if optim_constprop ConstpropproofC.match_prog p9 p10 ->
  match_if optim_constprop Renumberproof.match_prog p10 p11 ->
  match_if optim_CSE CSEproofC.match_prog p11 p12 ->
  match_if optim_redundancy DeadcodeproofC.match_prog p12 p13 ->
  GS.forward_simulation cc_front (Clight.semantics1 p1) (RTL.semantics p13).
Proof.
  intros M1 M2 M3 M4 M5 M5' M5u M6 M7 M8 M9 M10 M11 M12. unfold cc_front.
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
  { destruct M5' as [<- | M5'].
    - eapply RTL_injp_selfsim.
    - eapply HWInlineproof.transf_program_correct; eassumption. }
  eapply compose_identity_pass.
    eapply HWUnrollproof.transf_program_correct; eassumption.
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

Lemma transf_c_program_hw_fast_inv p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1 p2 p3 p4 p5 p6 p6' p6u p7 p8 p9 p10 p11 p12 p13 p14 tp,
    SimplExpr.transl_program p = OK p1 /\
    SimplLocalsproofC.match_prog p1 p2 /\
    Cshmgenproof.match_prog p2 p3 /\
    CminorgenproofC.match_prog p3 p4 /\
    SelectionproofC.match_prog p4 p5 /\
    RTLgenproofC.match_prog p5 p6 /\
    (p6' = p6 \/ HWInlineproof.match_prog p6 p6') /\
    HWUnrollproof.match_prog p6' p6u /\
    match_if Compopts.optim_tailcalls TailcallproofC.match_prog p6u p7 /\
    InliningproofC.match_prog p7 p8 /\
    Renumberproof.match_prog p8 p9 /\
    match_if Compopts.optim_constprop ConstpropproofC.match_prog p9 p10 /\
    match_if Compopts.optim_constprop Renumberproof.match_prog p10 p11 /\
    match_if Compopts.optim_CSE CSEproofC.match_prog p11 p12 /\
    match_if Compopts.optim_redundancy DeadcodeproofC.match_prog p12 p13 /\
    (exists p13a p13r p13s, HWAddrproof.match_prog (o_ext opts) p13 p13a /\ HWRenameproof.match_prog p13a p13r /\
       HWSchedproof.match_prog p13r p13s /\ HWCoalesceproof.match_prog p13s p14) /\
    ursa_split_fast opts p14 = OK (tp, designs) /\
    transf_rtl_backend tp = OK asm.
Proof.
  intros T. unfold transf_c_program_hw_fast in T.
  destruct (SimplExpr.transl_program p) as [p1|e] eqn:P1; simpl in T; try discriminate.
  unfold print in T.
  destruct (SimplLocals.transf_program p1) as [p2|e] eqn:P2; simpl in T; try discriminate.
  destruct (Cshmgen.transl_program p2) as [p3|e] eqn:P3; simpl in T; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|e] eqn:P4; simpl in T; try discriminate.
  destruct (Selection.sel_program p4) as [p5|e] eqn:P5; simpl in T; try discriminate.
  destruct (RTLgen.transl_program p5) as [p6|e] eqn:P6; simpl in T; try discriminate.
  unfold transf_rtl_program_hw_fast in T.
  destruct (if o_hwinline opts
            then time "Hardware inlining" (HWInline.transf_program is_hardware_function) p6
            else OK p6) as [p6'|e] eqn:P6'; simpl in T; try discriminate.
  assert (I6: p6' = p6 \/ HWInlineproof.match_prog p6 p6').
  { destruct (o_hwinline opts).
    - right. unfold time in P6'. eapply HWInlineproof.hw_transf_program_match; eauto.
    - left. congruence. }
  clear P6'.
  destruct (time "Hardware unrolling" (HWUnroll.transf_program is_hardware_function) p6')
    as [p6u|e] eqn:P6u; simpl in T; try discriminate.
  unfold time in P6u.
  destruct (transf_rtl_opt p6u) as [p13|e] eqn:P13; simpl in T; try discriminate.
  rewrite NOMEM in T. cbn [orb] in T.
  destruct (time "Hardware address hoisting" (HWAddr.transf_program_gen (o_ext opts) is_hardware_function) p13)
    as [p13a|e] eqn:P13a; simpl in T; try discriminate.
  unfold time in P13a.
  destruct (time "Hardware register renaming" (HWRename.transf_program is_hardware_function) p13a)
    as [p13r|e] eqn:P13r; simpl in T; try discriminate.
  unfold time in P13r.
  destruct (time "Hardware scheduling" (HWSched.transf_program is_hardware_function) p13r)
    as [p13s|e] eqn:P13s; simpl in T; try discriminate.
  unfold time in P13s.
  destruct (time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p13s)
    as [p14|e] eqn:P14; simpl in T; try discriminate.
  unfold time in P14.
  destruct (time "Hardware translation" (ursa_split_fast opts) p14) as [[tp ds]|e] eqn:PS; simpl in T; try discriminate.
  unfold time in PS.
  destruct (transf_rtl_backend tp) as [a|e] eqn:PB; simpl in T; try discriminate.
  inv T.
  unfold transf_rtl_opt, time in P13. rewrite ! compose_print_identity in P13. simpl in P13.
  set (p7 := total_if Compopts.optim_tailcalls Tailcall.transf_program p6u) in *.
  destruct (Inlining.transf_program p7) as [p8|e] eqn:P8; simpl in P13; try discriminate.
  set (p9 := Renumber.transf_program p8) in *.
  set (p10 := total_if Compopts.optim_constprop Constprop.transf_program p9) in *.
  set (p11 := total_if Compopts.optim_constprop Renumber.transf_program p10) in *.
  destruct (partial_if Compopts.optim_CSE CSE.transf_program p11) as [p12|e] eqn:P12; simpl in P13; try discriminate.
  exists p1, p2, p3, p4, p5, p6, p6', p6u, p7, p8, p9, p10, p11, p12, p13, p14, tp.
  split; [auto|].
  split; [apply SimplLocalsproofC.match_transf_program; auto|].
  split; [apply Cshmgenproof.transf_program_match; auto|].
  split; [apply CminorgenproofC.transf_program_match; auto|].
  split; [apply SelectionproofC.transf_program_match; auto|].
  split; [apply RTLgenproofC.transf_program_match; auto|].
  split; [exact I6|].
  split; [eapply HWUnrollproof.transf_program_match; eauto|].
  split; [apply total_if_match; apply TailcallproofC.transf_program_match|].
  split; [apply InliningproofC.transf_program_match; auto|].
  split; [apply Renumberproof.transf_program_match; auto|].
  split; [apply total_if_match; apply ConstpropproofC.transf_program_match|].
  split; [apply total_if_match; apply Renumberproof.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply CSEproofC.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply DeadcodeproofC.transf_program_match|].
  split. { exists p13a, p13r, p13s. split; [eapply (HWAddrproof.transf_program_match (o_ext opts)); eauto|].
           split; [eapply HWRenameproof.transf_program_match; eauto|].
           split; [eapply HWSchedproof.transf_program_match; eauto|].
           eapply HWCoalesceproof.transf_program_match; eauto. }
  split; auto.
Qed.

(** ** The theorem *)

Theorem ursa_fast_correct_in {AD: Adapter} p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall all, hosts (designs_ok_fast opts) designs all -> mmio_sigs_ok designs asm ->
    forall base, (forall m, realizes base m -> adapter_ok base m (adapter base m)) ->
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base all)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base all (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_fast_inv _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M5' & M5u & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & p13r & p13s & RA & RR & RS & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_fast_wt; eauto. eapply transf_rtl_backend_wt; eauto. }
  exists p1. split; auto. intros all [ALLOK ALLWF ALLU] SIGS base AOK.
  eapply st_fsim_vcomp.
  { apply reserve_fsim. apply cc_front_mmio_reflect. eapply front_gs_hw; eauto. }
  eapply st_fsim_vcomp.
  { apply NEWSIM.
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split with fast units *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved (o_ext opts)); eauto.
         - eapply compose_forward_simulations.
           eapply HWRenameproof.transf_program_correct_reserved; eauto.
           eapply compose_forward_simulations.
           eapply HWSchedproof.transf_program_correct_reserved; eauto.
           eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_fast_correct_in; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  apply kasm_fsim_fast; auto.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig_in with (designs := designs); [eapply ursa_split_fast_mmio; eauto|].
    intros NIL id M. apply (mmio_names_erase asm tp id (backend_skel _ _ B)). exact (SIGS NIL id M).
  - eapply backend_gs; eauto.
Qed.

Theorem ursa_fast_correct {AD: Adapter} p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base, (forall m, realizes base m -> adapter_ok base m (adapter base m)) ->
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_k base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (kproduct_asm base designs (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_fast_inv _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M5' & M5u & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & p13r & p13s & RA & RR & RS & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_fast_wt; eauto. eapply transf_rtl_backend_wt; eauto. }
  destruct (ursa_split_fast_designs opts p14 tp designs S) as [OKF WF].
  exists p1. split; auto. intros base AOK.
  eapply st_fsim_vcomp.
  { apply reserve_fsim. apply cc_front_mmio_reflect. eapply front_gs_hw; eauto. }
  eapply st_fsim_vcomp.
  { apply NEWSIM.
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split with fast units *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved (o_ext opts)); eauto.
         - eapply compose_forward_simulations.
           eapply HWRenameproof.transf_program_correct_reserved; eauto.
           eapply compose_forward_simulations.
           eapply HWSchedproof.transf_program_correct_reserved; eauto.
           eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_fast_correct; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  apply kasm_fsim_fast; auto.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_fast_mmio; eauto.
  - eapply backend_gs; eauto.
Qed.

End FAST.
