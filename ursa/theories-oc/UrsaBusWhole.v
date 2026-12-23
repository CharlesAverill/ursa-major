(** * Ursa Major: whole programs on a bus that does not wait

    [UrsaClosed.ursa_correct_whole] and its [-fhw-fast] version, with the
    bus of [UrsaBus] in place of reads that wait: every behavior of the
    compiled program is a behavior of the source, or improves on one that
    goes wrong, whatever the timing of the units ([ursa_bus_whole],
    [ursa_fast_bus_whole]). *)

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


Require Import Linking.
Require Import UrsaBackward ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed.
Require Import UrsaPoll UrsaBus UrsaBusAsm.

Local Open Scope Z_scope.

(** ** The units on this bus *)

Lemma symbol_address_ptr se id b: Vptr b Ptrofs.zero = Genv.symbol_address se id Ptrofs.zero -> Genv.find_symbol se id = Some b.
Proof. unfold Genv.symbol_address. destruct (Genv.find_symbol se id); intros E; inv E. auto. Qed.

Lemma tick_busy_d H se d q d' r:
  vtick_q H se d q d' -> cq_vf q = Genv.symbol_address se (mmio_read_ident MK_i64) Ptrofs.zero ->
  cq_mem q = cr_mem r -> cr_retval r = busy_reply -> vbusy H se d q r.
Proof.
  intros T VF M V. inv T. cbn in VF, M. destruct r as [v m0]. cbn in M, V. subst.
  apply symbol_address_ptr in VF. econstructor; eauto.
Qed.

Lemma tick_busy_f opts H se d q d' r:
  vtick_qf opts H se d q d' -> cq_vf q = Genv.symbol_address se (mmio_read_ident MK_i64) Ptrofs.zero ->
  cq_mem q = cr_mem r -> cr_retval r = busy_reply -> vbusy H se d q r.
Proof.
  intros T VF M V. inv T. cbn in VF, M. destruct r as [v m0]. cbn in M, V. subst.
  apply symbol_address_ptr in VF. econstructor; eauto.
Qed.

Lemma busy_used_d designs se d q r: vbusy (units_of designs) se d q r -> designs <> nil.
Proof. intros T. inv T. eapply units_of_nonnil; eauto. Qed.

Lemma busy_ans_d H se d q r r' d': vbusy H se d q r -> vanswer H se d q r' d' -> False.
Proof. intros B A. inv B. inv A. auto. Qed.

Lemma busy_ans_f opts H ty se d q r r' d': vbusy H se d q r -> vanswer_f opts H ty se d q r' d' -> False.
Proof.
  intros B A. inv B. inv A; auto.
  match goal with R: _ = _ -> vready _ /\ _, I: Int.unsigned _ = _ |- _ => destruct (R I); auto end.
Qed.

(** ** From the source to the program on this bus *)

Lemma ursa_bus_forward p asm designs o:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
      (reserve_mmio (Clight.semantics1 p1))
      (nbproduct_asm (units_of designs) (vtick_q (units_of designs)) (vanswer (units_of designs)) (Asm.semantics asm) o).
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
  { apply NEWSIM. apply nb_fsim; [exact (tick_busy_d (units_of designs))|].
    (* address hoisting (HWAddrproof), register coalescing
       (HWCoalesceproof), then the split (Layer 1) *)
    eapply CallconvAlgebra.open_fsim_ccref.
    3: { eapply compose_forward_simulations.
         - eapply (HWAddrproof.transf_program_correct_reserved false); eauto.
         - eapply compose_forward_simulations.
           + eapply HWCoalesceproof.transf_program_correct_reserved; eauto.
           + eapply ursa_split_correct_polling; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  eapply (nbasm_fsim _ _ _ _ _ (designs <> nil)); auto.
  - apply tick_used_d.
  - apply ans_used_d.
  - apply dev_tick_dv.
  - apply dev_answer_dv.
  - intros. eapply busy_used_d; eauto.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_mmio; eauto.
  - eapply backend_gs; eauto.
Qed.

Lemma bus_determinate p asm designs o:
  transf_c_program_hw p = OK (asm, designs) ->
  determinate (nbproduct_asm (units_of designs) (vtick_q (units_of designs)) (vanswer (units_of designs)) (Asm.semantics asm) o).
Proof.
  intros T.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & X).
  assert (D: designs <> nil -> mmio_decls_ok tp = true).
  { intros NE. eapply ursa_split_mmio; [|exact NE]. decompose [and ex] X. eassumption. }
  apply nbproduct_asm_determinate with (used := designs <> nil).
  + apply Asm.semantics_determinate.
  + apply tick_used_d.
  + apply ans_used_d2.
  + intros U k1 k2. exact (decls_read_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_write_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_read_write tp k1 k2 (D U)).
  + apply tick_det_d.
  + apply ans_det_d.
  + apply tick_ans_d.
  + intros. eapply busy_used_d; eauto.
  + intros. eapply busy_ans_d; eauto.
Qed.

(** [-fhw-fast]. *)
Section FASTEND.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

Lemma ursa_fast_bus_forward p asm designs o:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
      (reserve_mmio (Clight.semantics1 p1))
      (nbproduct_asm (units_of designs) (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (Asm.semantics asm) o).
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
  { apply NEWSIM. apply nb_fsim; [exact (tick_busy_f opts (units_of designs))|].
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
           + eapply ursa_split_fast_correct_polling; eauto. }
    all: unfold flip; rewrite !CallconvAlgebra.cc_compose_id_left; reflexivity. }
  eapply (nbasm_fsim _ _ _ _ _ (designs <> nil)); auto.
  - apply tick_used_f.
  - apply ans_used_f.
  - apply dev_tick_fv.
  - apply dev_answer_fv.
  - intros. eapply busy_used_d; eauto.
  - apply rtl_ext_nostep.
  - apply rtl_ext_det.
  - apply rtl_ext_nofinal.
  - apply rtl_ext_mmio_sig. eapply ursa_split_fast_mmio; eauto.
  - eapply backend_gs; eauto.
Qed.

Lemma bus_determinate_fast p asm designs o:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  determinate (nbproduct_asm (units_of designs) (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (Asm.semantics asm) o).
Proof.
  intros T.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & X).
  assert (D: designs <> nil -> mmio_decls_ok tp = true).
  { intros NE. eapply (ursa_split_fast_mmio opts); [|exact NE]. decompose [and ex] X. eassumption. }
  apply nbproduct_asm_determinate with (used := designs <> nil).
  + apply Asm.semantics_determinate.
  + apply tick_used_f.
  + apply ans_used_f.
  + intros U k1 k2. exact (decls_read_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_write_inj tp k1 k2 (D U)).
  + intros U k1 k2. exact (decls_read_write tp k1 k2 (D U)).
  + apply tick_det_f; auto.
  + apply ans_det_f.
  + apply tick_ans_f.
  + intros. eapply busy_used_d; eauto.
  + intros. eapply busy_ans_f; eauto.
Qed.

End FASTEND.

(** ** Whole programs *)

(** What the theorems say of a compiled system [G]. *)
Definition only_source_behaviors (src G: Closed.semantics) : Prop :=
  (forall beh, program_behaves G beh -> exists beh1, program_behaves src beh1 /\ behavior_improves beh1 beh) /\
  ((forall b, program_behaves src b -> not_wrong b) -> forall beh, program_behaves G beh -> program_behaves src beh).

Theorem ursa_bus_whole p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall lib o, let H := units_of designs in
      only_source_behaviors (source_whole lib p1)
        (compiled_whole lib p1 (nbproduct_asm H (vtick_q H) (vanswer H) (Asm.semantics asm) o)).
Proof.
  intros T. destruct (ursa_bus_forward p asm designs (fun _ => O) T) as (p1 & P1 & _).
  exists p1. split; [exact P1|]. intros lib o H.
  destruct (ursa_bus_forward p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. inv P1'.
  pose proof (bus_determinate p asm designs o T) as D. split.
  - intros beh. apply whole_improves; assumption.
  - intros NW beh. apply whole_same; assumption.
Qed.

Theorem ursa_fast_bus_whole opts p asm designs:
  o_memport opts = false -> o_fports opts = O ->
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall lib o, let H := units_of designs in
      only_source_behaviors (source_whole lib p1)
        (compiled_whole lib p1 (nbproduct_asm H (vtick_qf opts H) (vanswer_f opts H false) (Asm.semantics asm) o)).
Proof.
  intros NOMEM NOFPU T. destruct (ursa_fast_bus_forward opts NOMEM NOFPU p asm designs (fun _ => O) T) as (p1 & P1 & _).
  exists p1. split; [exact P1|]. intros lib o H.
  destruct (ursa_fast_bus_forward opts NOMEM NOFPU p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. inv P1'.
  pose proof (bus_determinate_fast opts NOMEM p asm designs o T) as D. split.
  - intros beh. apply whole_improves; assumption.
  - intros NW beh. apply whole_same; assumption.
Qed.
