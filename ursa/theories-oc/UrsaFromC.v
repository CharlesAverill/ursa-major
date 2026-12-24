(** * Ursa Major: from CompCert C

    The open theorems start at Clight, which is deterministic enough for
    simulations.  For a whole program the first pass, [SimplExpr], can be
    added in front, as CompCert's [transf_c_program_correct] does:
    CompCert C leaves the order of evaluation open; [Cstrategy] picks one;
    [SimplExpr] preserves that.

    [c_improves], [c_same]: what holds of the compiled system and the
    Clight program holds of the compiled system and the C program. *)

Require Import Coqlib Errors Maps AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition Invariant.
Require Csyntax Csem Cstrategy SimplExpr SimplExprproof Clight Asm.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC.
Require Import KIRwf RTLtoKIR UrsaCircuit UrsaUnit UrsaVRel UrsaKAsmStore HWFast HWFast0 HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift UrsaValues UrsaValuesDev UrsaFastEnd.
Require Import UrsaBackward ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed.

Section CLOSE.

Variable lib: ident -> option (String.string * signature).

Definition erased_c (p: Csyntax.program) : AST.program unit unit := skel (Csem.semantics p).

(** The C program, run from [main]. *)
Definition source_c (p: Csyntax.program) : Closed.semantics :=
  closed (reserve_mmio (Csem.semantics p)) (env_c lib) (start_c (erased_c p)) finish_c (Genv.symboltbl (erased_c p)).

Definition strat_c (p: Csyntax.program) : Closed.semantics :=
  closed (reserve_mmio (Cstrategy.semantics p)) (env_c lib) (start_c (erased_c p)) finish_c (Genv.symboltbl (erased_c p)).

(** ** From C to the evaluation strategy *)

Lemma csem_final_nostep ge s r t s': Csem.final_state s r -> Csem.step ge s t s' -> False.
Proof. intros F ST. inv F. inv ST; inv H. Qed.

Lemma csem_ext_nostep se p s q t s':
  Csem.at_external (Csem.globalenv se p) s q -> Csem.step (Csem.globalenv se p) s t s' -> False.
Proof.
  intros A ST. inv A. inv ST; match goal with X: Csem.estep _ _ _ _ |- _ => inv X | X: Csem.sstep _ _ _ _ |- _ => inv X end.
  - unfold f in *. congruence.
  - unfold f in *. match goal with A: Genv.find_funct _ _ = Some _, B: Genv.find_funct _ _ = Some _ |- _ => cbn in A, B; rewrite A in B; inv B end.
    match goal with X: external_call _ _ _ _ _ _ _ |- _ => exact X end.
Qed.

Lemma strat_backward p: Closed.backward_simulation (source_c p) (strat_c p).
Proof.
  set (se := Genv.symboltbl (erased_c p)).
  apply (@Closed.Backward_simulation (source_c p) (strat_c p) unit (fun _ _ => False) (fun _ (s1 s2: Csem.state) => s1 = s2)).
  constructor.
  - constructor. intros y [].
  - intros s1 I. exists s1. exact I.
  - intros s1 s2 _ I. exists tt, s2. auto.
  - intros i s1 s2 r -> _ F. exists s2. split; [apply star_refl | exact F].
  - intros i s1 s2 -> SAFE.
    assert (OS: Cstrategy.safe (Csem.globalenv se p) s2).
    { intros s' ST. destruct (SAFE s') as [(r & r0 & _ & F) | (t & s'' & X)].
      - exact (closed_star (reserve_mmio (Csem.semantics p)) _ _ _ _ _ ST).
      - left. eauto.
      - inv X; [right; right; eauto|]. right; left. match goal with A: Smallstep.at_external _ _ _ |- _ => destruct A end. eauto. }
    destruct (SAFE s2) as [(r & F) | (t & s'' & X)]; [apply star_refl | left; exists r; exact F |].
    right. inv X.
    + destruct (Cstrategy.progress _ _ OS) as [(r & F) | [(q & A) | (t' & S' & ST)]].
      * destruct (csem_final_nostep _ _ _ _ _ F H).
      * destruct (csem_ext_nostep _ _ _ _ _ _ A H).
      * exists t', S'. apply cstep_prog. exact ST.
    + exists t, s''. eapply cstep_env; eauto.
  - intros s2 t s2' ST i s1 -> _. exists tt, s2'. split; [left|reflexivity]. inv ST.
    + exact (closed_plus (reserve_mmio (Csem.semantics p)) _ _ _ _ _ (Cstrategy.step_simulation _ _ _ _ H)).
    + apply plus_one. eapply cstep_env; eauto.
  - reflexivity.
Qed.

Lemma strat_receptive p: Closed.strongly_receptive (strat_c p).
Proof.
  destruct (Cstrategy.semantics_strongly_receptive p) as [R W]. constructor.
  - intros s ev1 t1 s1 ev2 ST M. inv ST.
    + destruct (R _ _ _ _ _ _ H M) as (s2 & t2 & X). exists s2, t2. apply cstep_prog. exact X.
    + pose proof (env_c_length _ _ _ _ _ H0) as LN. destruct t1; [|cbn in LN; lia].
      destruct (env_c_receptive _ _ _ _ _ _ H0 M) as ([v2 m2] & E2).
      destruct H as [A NM]. inv A. eexists _, nil. eapply cstep_env; [split; [econstructor; eauto|exact NM] | exact E2 |].
      econstructor; eassumption.
  - intros s t s' ST. inv ST; [exact (W _ _ _ _ H)|].
    pose proof (env_c_length _ _ _ _ _ H0) as LN. destruct t as [|e [|]]; cbn in *; auto; lia.
Qed.

(** ** From the strategy to Clight *)

Lemma clight_forward p p1:
  SimplExpr.transl_program p = OK p1 -> Closed.forward_simulation (strat_c p) (source_whole lib p1).
Proof.
  intros TR. destruct (SimplExprproof.transl_program_correct p p1 (SimplExprproof.transf_program_match _ _ TR)) as [[ind ord ms SK LTS WF]].
  unfold source_whole. change (erased p1) with (skel (Clight.semantics1 p1)). rewrite <- SK.
  change (skel (Cstrategy.semantics p)) with (erased_c p).
  set (se := Genv.symboltbl (erased_c p)).
  specialize (LTS se se tt eq_refl (valid_self _)).
  apply (@Closed.Forward_simulation (strat_c p)
           (closed (reserve_mmio (Clight.semantics1 p1)) (env_c lib) (start_c (erased_c p)) finish_c se) ind ord (ms se se tt)).
  constructor.
  - exact WF.
  - intros s1 (q & Q & I). destruct (fsim_match_initial_states LTS q q s1 eq_refl I) as (i & s2 & I2 & M).
    exists i, s2. split; [exists q; auto | exact M].
  - intros i s1 s2 r M (r1 & F & FS). destruct (fsim_match_final_states LTS _ _ _ _ M FS) as (r2 & F2 & E). inv E. exists r2; auto.
  - intros s1 t s1' ST i s2 M. inv ST.
    + destruct (fsim_simulation LTS _ _ _ H _ _ M) as (i' & s2' & X & M'). exists i', s2'. split; [|exact M'].
      destruct X as [P | [S O]]; [left; apply closed_plus; exact P | right; split; [apply closed_star; exact S | exact O]].
    + destruct H as [A NM]. destruct (fsim_match_external LTS _ _ _ _ M A) as (w & q2 & A2 & Q & _ & AF). inv Q.
      destruct (AF r r s1' eq_refl H1) as (i' & s2' & AF2 & M'). exists i', s2'. split; [|exact M'].
      left. apply plus_one. eapply cstep_env; [split; eauto | eauto | exact AF2].
  - reflexivity.
Qed.

(** ** Whole programs *)

Section WHOLE.

Variables (p: Csyntax.program) (p1: Clight.program).
Variable L: Smallstep.semantics (li_dev Asm.li_asm vdev) (li_dev Asm.li_asm vdev).
Hypothesis TR: SimplExpr.transl_program p = OK p1.
Hypothesis FS: GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v)
                 (reserve_mmio (Clight.semantics1 p1)) L.
Hypothesis DET: determinate L.

Lemma c_backward: Closed.backward_simulation (Closed.atomic (strat_c p)) (compiled_whole lib p1 L).
Proof.
  pose proof (compiled_whole_determinate lib p1 L DET) as D.
  apply Closed.forward_to_backward_simulation; [| apply Closed.atomic_receptive; apply strat_receptive | exact D].
  apply Closed.factor_forward_simulation; [| exact (Closed.sd_traces D)].
  eapply Closed.compose_forward_simulations; [apply clight_forward; exact TR|].
  unfold source_whole, compiled_whole. eapply close_forward;
    [exact FS | apply valid_self | apply ecompat_chain | apply icompat_chain].
Qed.

Lemma c_improves beh:
  program_behaves (compiled_whole lib p1 L) beh ->
  exists beh1, program_behaves (source_c p) beh1 /\ behavior_improves beh1 beh.
Proof.
  intros B. destruct (backward_simulation_behavior_improves c_backward B) as (b1 & B1 & I1).
  apply (atomic_behaviors_inv (Closed.ssr_well_behaved (strat_receptive p))) in B1.
  destruct (backward_simulation_behavior_improves (strat_backward p) B1) as (b0 & B0 & I0).
  exists b0. split; [exact B0 | eapply behavior_improves_trans; eauto].
Qed.

Lemma c_same beh:
  (forall b, program_behaves (source_c p) b -> not_wrong b) ->
  program_behaves (compiled_whole lib p1 L) beh -> program_behaves (source_c p) beh.
Proof.
  intros NW B. destruct (c_improves beh B) as (b1 & B1 & [E | (t & E & _)]).
  - subst. exact B1.
  - subst. destruct (NW _ B1).
Qed.

(** The other way around: what [L] does is what every other system that
    simulates the program does. *)
Lemma c_every (L2: Smallstep.semantics (li_dev Asm.li_asm vdev) (li_dev Asm.li_asm vdev)) beh:
  GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cc_compcert_v) (reserve_mmio (Clight.semantics1 p1)) L2 ->
  (forall b, program_behaves (source_c p) b -> not_wrong b) ->
  program_behaves (compiled_whole lib p1 L) beh -> program_behaves (compiled_whole lib p1 L2) beh.
Proof.
  intros FS2 NW B. destruct (backward_simulation_behavior_improves c_backward B) as (b1 & B1 & I1).
  apply (atomic_behaviors_inv (Closed.ssr_well_behaved (strat_receptive p))) in B1.
  destruct (backward_simulation_behavior_improves (strat_backward p) B1) as (b0 & B0 & I0).
  pose proof (NW _ B0) as N0.
  assert (E0: b0 = b1) by (destruct I0 as [E | (t & E & _)]; [exact E | subst b0; destruct N0]). subst b0.
  assert (E1: b1 = beh) by (destruct I1 as [E | (t & E & _)]; [exact E | subst b1; destruct N0]). subst b1.
  assert (F: Closed.forward_simulation (strat_c p) (compiled_whole lib p1 L2)).
  { eapply Closed.compose_forward_simulations; [apply clight_forward; exact TR|].
    unfold source_whole, compiled_whole. eapply close_forward;
      [exact FS2 | apply valid_self | apply ecompat_chain | apply icompat_chain]. }
  destruct (forward_simulation_behavior_improves F B1) as (b2 & B2 & [E | (t & E & _)]); [subst; exact B2 | subst beh; destruct N0].
Qed.

End WHOLE.

End CLOSE.

(** ** The theorems *)

Theorem ursa_correct_whole p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    let target := vproduct_asm (vtick_q (units_of designs)) (vanswer (units_of designs)) (Asm.semantics asm) in
    forall lib,
      (forall beh, program_behaves (compiled_whole lib p1 target) beh ->
         exists beh1, program_behaves (source_c lib p) beh1 /\ behavior_improves beh1 beh) /\
      ((forall b, program_behaves (source_c lib p) b -> not_wrong b) ->
         forall beh, program_behaves (compiled_whole lib p1 target) beh -> program_behaves (source_c lib p) beh).
Proof.
  intros T. destruct (ursa_forward_values p asm designs T) as (p1 & P1 & F).
  pose proof (vasm_determinate p asm designs T) as D.
  exists p1. split; [exact P1|]. intros target lib. split.
  - intros beh. apply c_improves; assumption.
  - intros NW beh. apply c_same; assumption.
Qed.

Section FAST.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

Theorem ursa_fast_correct_whole p asm designs:
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    let target := vproduct_asm (vtick_qf opts (units_of designs)) (vanswer_f opts (units_of designs) false) (Asm.semantics asm) in
    forall lib,
      (forall beh, program_behaves (compiled_whole lib p1 target) beh ->
         exists beh1, program_behaves (source_c lib p) beh1 /\ behavior_improves beh1 beh) /\
      ((forall b, program_behaves (source_c lib p) b -> not_wrong b) ->
         forall beh, program_behaves (compiled_whole lib p1 target) beh -> program_behaves (source_c lib p) beh).
Proof.
  intros T. destruct (ursa_fast_forward_values opts NOMEM NOFPU p asm designs T) as (p1 & P1 & F).
  pose proof (vasm_determinate_fast opts NOMEM p asm designs T) as D.
  exists p1. split; [exact P1|]. intros target lib. split.
  - intros beh. apply c_improves; assumption.
  - intros NW beh. apply c_same; assumption.
Qed.

End FAST.
