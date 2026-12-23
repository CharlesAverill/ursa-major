(** * Ursa Major: nothing but the source's behaviors

    [ursa_correct] and [ursa_fast_correct] are forward simulations: the
    compiled system can do what the source program does.  The theorems
    here are backward simulations: whatever the compiled assembly program
    does next to the units ([UrsaValues.vproduct_asm]), the source
    program does, unless it goes wrong.  They follow from the forward
    simulation to that system, which is deterministic, as in CompCert.

    The units are the value-level ones.  The circuits implement them:
    [vstep_circuits], [vstep_circuits_fast]. *)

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
Require Import Maps Op Registers RTL Locations Conventions Events CKLR Inject InjectFootprint Extends Injp Ext CAnew CA.
Require Import ValueAnalysis.
Require Import KIRwf RTLtoKIR UrsaCircuit UrsaUnit UrsaVRel UrsaKAsmStore HWFast HWFast0 HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift UrsaValues UrsaValuesDev UrsaFastEnd.
Require HWAddrproof.


Local Open Scope Z_scope.

(** ** The MMIO functions have distinct names *)

Lemma mmio_declared_sigs p k:
  mmio_decls_ok p = true ->
  exists n1 n2, (prog_defmap p)!(mmio_read_ident k) = Some (Gfun (External (EF_external n1 (mmio_read_sig k))))
             /\ (prog_defmap p)!(mmio_write_ident k) = Some (Gfun (External (EF_external n2 (mmio_write_sig k)))).
Proof.
  intros OK. unfold mmio_decls_ok in OK. rewrite forallb_forall in OK.
  assert (IN: In k all_mmio_kinds) by (destruct k; cbn; auto).
  specialize (OK k IN). unfold mmio_declared in OK. apply andb_prop in OK. destruct OK as [A B].
  destruct ((prog_defmap p)!(mmio_read_ident k)) as [[[f0|ef]|v]|]; try discriminate.
  destruct ((prog_defmap p)!(mmio_write_ident k)) as [[[f0|ef']|v]|]; try discriminate.
  destruct ef; try discriminate. destruct ef'; try discriminate.
  apply andb_prop in A. destruct A as [_ A]. apply andb_prop in B. destruct B as [_ B].
  destruct (signature_eq (mmio_read_sig k) _); [subst|discriminate].
  destruct (signature_eq (mmio_write_sig k) _); [subst|discriminate]. eauto.
Qed.

Lemma decls_read_inj p k1 k2: mmio_decls_ok p = true -> mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2.
Proof.
  intros OK E. destruct (mmio_declared_sigs p k1 OK) as (? & ? & A & _).
  destruct (mmio_declared_sigs p k2 OK) as (? & ? & B & _). rewrite E, B in A. inv A.
  destruct k1, k2; auto; discriminate.
Qed.

Lemma decls_write_inj p k1 k2: mmio_decls_ok p = true -> mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2.
Proof.
  intros OK E. destruct (mmio_declared_sigs p k1 OK) as (? & ? & _ & A).
  destruct (mmio_declared_sigs p k2 OK) as (? & ? & _ & B). rewrite E, B in A. inv A.
  destruct k1, k2; auto; discriminate.
Qed.

Lemma decls_read_write p k1 k2: mmio_decls_ok p = true -> mmio_read_ident k1 <> mmio_write_ident k2.
Proof.
  intros OK E. destruct (mmio_declared_sigs p k1 OK) as (? & ? & A & _).
  destruct (mmio_declared_sigs p k2 OK) as (? & ? & _ & B). rewrite E, B in A. discriminate.
Qed.

(** ** The source is receptive *)

Lemma reserve_receptive (L: Smallstep.semantics li_c li_c): receptive L -> receptive (reserve_mmio L).
Proof. intros R se. destruct (R se) as [R1 R2]. constructor; [exact R1 | exact R2]. Qed.

(** ** The theorems *)

(** The default compiler. *)
Lemma ursa_forward_values p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
      (reserve_mmio (Clight.semantics1 p1))
      (vproduct_asm (vtick_q (units_of designs)) (vanswer (units_of designs)) (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & RA & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_wt; eauto. eapply transf_rtl_backend_wt; eauto. }
  exists p1. split; auto.
  eapply st_fsim_vcomp.
  { apply reserve_fsim. apply cc_front_mmio_reflect. eapply front_gs; eauto. }
  eapply st_fsim_vcomp.
  { apply NEWSIM.
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split (Layer 1) *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved false); eauto.
         - eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_correct; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  eapply (vasm_fsim _ _ _ _ (designs <> nil)); auto.
  - apply tick_used_d.
  - apply ans_used_d.
  - apply dev_tick_dv.
  - apply dev_answer_dv.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_mmio; eauto.
  - eapply backend_gs; eauto.
Qed.

Lemma vasm_determinate p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  determinate (vproduct_asm (vtick_q (units_of designs)) (vanswer (units_of designs)) (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & X).
  assert (D: designs <> nil -> mmio_decls_ok tp = true).
  { intros NE. eapply ursa_split_mmio; [|exact NE]. decompose [and ex] X. eassumption. }
  apply vproduct_asm_determinate with (used := designs <> nil).
  + apply Asm.semantics_determinate.
  + apply tick_used_d.
  + apply ans_used_d2.
  + intros U k1 k2. exact (decls_read_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_write_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_read_write tp k1 k2 (D U)).
  + apply tick_det_d.
  + apply ans_det_d.
  + apply tick_ans_d.
Qed.

Theorem ursa_correct_backward p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.backward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
      (reserve_mmio (Clight.semantics1 p1))
      (vproduct_asm (vtick_q (units_of designs)) (vanswer (units_of designs)) (Asm.semantics asm)).
Proof.
  intros T. destruct (ursa_forward_values p asm designs T) as (p1 & P1 & F).
  exists p1. split; auto. apply GS.forward_to_backward_simulation; auto.
  - apply reserve_receptive. apply Clight.semantics_receptive.
  - eapply vasm_determinate; eauto.
Qed.

(** [-fhw-fast]. *)
Section FASTEND.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

Lemma ursa_fast_forward_values p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
      (reserve_mmio (Clight.semantics1 p1))
      (vproduct_asm (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (p1 & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp &
        P1 & M1 & M2 & M3 & M4 & M5 & M5' & M5u & M6 & M7 & M8 & M9 & M10 & M11 & M12 & (p13a & p13r & p13s & RA & RR & RS & R) & S & B).
  assert (WT: RTLtyping.wt_program p14).
  { eapply ursa_split_fast_wt; eauto. eapply transf_rtl_backend_wt; eauto. }
  destruct (ursa_split_fast_designs opts p14 tp designs S) as [OKF WF].
  exists p1. split; auto.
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
  eapply (vasm_fsim _ _ _ _ (designs <> nil)); auto.
  - apply tick_used_f.
  - apply ans_used_f.
  - apply dev_tick_fv.
  - apply dev_answer_fv.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_fast_mmio; eauto.
  - eapply backend_gs; eauto.
Qed.

Lemma vasm_determinate_fast p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  determinate (vproduct_asm (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (Asm.semantics asm)).
Proof.
  intros T.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & X).
  assert (D: designs <> nil -> mmio_decls_ok tp = true).
  { intros NE. eapply (ursa_split_fast_mmio opts); [|exact NE]. decompose [and ex] X. eassumption. }
  apply vproduct_asm_determinate with (used := designs <> nil).
  + apply Asm.semantics_determinate.
  + apply tick_used_f.
  + apply ans_used_f.
  + intros U k1 k2. exact (decls_read_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_write_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_read_write tp k1 k2 (D U)).
  + apply tick_det_f; auto.
  + apply ans_det_f.
  + apply tick_ans_f.
Qed.

Theorem ursa_fast_correct_backward p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.backward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
      (reserve_mmio (Clight.semantics1 p1))
      (vproduct_asm (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (Asm.semantics asm)).
Proof.
  intros T. destruct (ursa_fast_forward_values p asm designs T) as (p1 & P1 & F).
  exists p1. split; auto. apply GS.forward_to_backward_simulation; auto.
  - apply reserve_receptive. apply Clight.semantics_receptive.
  - eapply vasm_determinate_fast; eauto.
Qed.

End FASTEND.

(** ** The circuits implement the units

    A step of the program next to the units is a step of the program next
    to the circuits, whose registers encode the units' values.  In a
    clock cycle, the circuit's new state is that of its Koika rule
    ([UrsaLayer3.ktick]), if the memory is realized. *)

Theorem vstep_circuits {AD: Adapter} base designs L se s d t s' d' k:
  designs_ok designs -> designs_wf designs ->
  Step (vproduct_asm (vtick_q (units_of designs)) (vanswer (units_of designs)) L se) (s, d) t (s', d') ->
  kdev_rel base designs d k ->
  exists k', Step (kproduct_asm base designs L se) (s, k) t (s', k') /\ kdev_rel base designs d' k'.
Proof.
  intros OKD WF ST R. cbn in ST. inv ST.
  - exists k. split; auto. apply kstep_internal; auto.
  - match goal with T: vtick_asm _ _ _ _ _ |- _ => inv T end.
    match goal with T: vtick_q _ _ _ _ _ |- _ => destruct (tick_sim base designs OKD WF _ _ _ _ _ T R) as (k' & KT & R') end.
    exists k'. split; auto. eapply kstep_tick; eauto. econstructor; eauto.
  - match goal with T: vans_asm _ _ _ _ _ _ |- _ => inv T end;
    match goal with T: vanswer _ _ _ _ _ _ |- _ => destruct (answer_sim base designs OKD _ _ _ _ _ _ T R) as (k' & KT & R') end;
    exists k'; split; auto; eapply kstep_mmio; eauto.
    + eapply kanswer_asm_read; eauto.
    + eapply kanswer_asm_write; eauto.
Qed.

Theorem vstep_circuits_fast {AD: Adapter} base opts designs L se s d t s' d' k:
  o_memport opts = false -> o_fports opts = O ->
  designs_ok_fast opts designs -> designs_wf designs ->
  (forall m, realizes base m -> adapter_ok base m (adapter base m)) ->
  Step (vproduct_asm (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) L se) (s, d) t (s', d') ->
  kdev_rel base designs d k ->
  exists k', Step (kproduct_asm base designs L se) (s, k) t (s', k') /\ kdev_rel base designs d' k'.
Proof.
  intros NOMEM NOFPU OKD WF AOK ST R. cbn in ST. inv ST.
  - exists k. split; auto. apply kstep_internal; auto.
  - match goal with T: vtick_asm _ _ _ _ _ |- _ => inv T end.
    match goal with T: vtick_qf _ _ _ _ _ _ |- _ =>
      destruct (tick_sim_f base opts NOMEM NOFPU designs OKD WF _ _ _ _ _ (AOK _) T R) as (k' & KT & R') end.
    exists k'. split; auto. eapply kstep_tick; eauto. econstructor; eauto.
  - match goal with T: vans_asm _ _ _ _ _ _ |- _ => inv T end;
    match goal with T: vanswer_f _ _ _ _ _ _ _ _ |- _ =>
      destruct (answer_sim_f base opts NOMEM NOFPU designs OKD _ _ _ _ _ _ _ T R) as (k' & KT & R') end;
    exists k'; split; auto; eapply kstep_mmio; eauto.
    + eapply kanswer_asm_read; eauto.
    + eapply kanswer_asm_write; eauto.
Qed.
