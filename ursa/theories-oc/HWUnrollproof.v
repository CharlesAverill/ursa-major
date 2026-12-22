(** * Correctness of loop unrolling ([HWUnroll]) *)

Require Import Coqlib Maps Errors AST Linking Integers.
Require Import Values Memory Globalenvs Events LanguageInterface Smallstep.
Require Import Op Registers RTL.
Require Import HWKnown HWUnrollCert HWUnroll.

Definition match_fundef (ctx: program) (f tf: fundef) : Prop :=
  tf = f \/ tf = transf_fundef f.

Definition match_prog (p tp: program) := match_program match_fundef eq p tp.

Lemma transf_program_match is_hw p tp:
  transf_program is_hw p = OK tp -> match_prog p tp.
Proof.
  intros T. eapply match_transform_partial_program2; eauto; cbn; intros.
  - inv H. destruct (is_hw i); [right|left]; auto.
  - inv H. auto.
Qed.

(** ** Known constants *)

Definition holds (k: known) (rs: regset) : Prop := forall r v, k!r = Some v -> rs#r = v.

Lemma kargs_ok k rs args vl: holds k rs -> kargs k args = Some vl -> rs##args = vl.
Proof.
  intros K. revert vl. induction args as [|r l IH]; cbn; intros vl E. inv E; auto.
  destruct (k!r) eqn:R; [|discriminate]. destruct (kargs k l); [|discriminate]. inv E.
  rewrite (K _ _ R), (IH _ eq_refl); auto.
Qed.

Lemma cop_ok op vl v ge sp m: cop op vl = Some v -> eval_operation ge sp op vl m = Some v.
Proof.
  assert (A32: forall a, caddr32 a vl = Some v -> eval_addressing32 ge sp a vl = Some v).
  { intros a. destruct a; cbn; try discriminate; auto. }
  assert (A64: forall a, caddr64 a vl = Some v -> eval_addressing64 ge sp a vl = Some v).
  { intros a. destruct a; cbn; try discriminate; auto. }
  destruct op; cbn; try discriminate; auto.
Qed.

Lemma ccond_ok c vl b m: ccond c vl = Some b -> eval_condition c vl m = Some b.
Proof.
  destruct c; cbn; try discriminate;
  destruct vl as [|[] [|[] [|]]]; try discriminate; auto.
Qed.

Lemma weaker_ok k' k rs: weaker k' k = true -> holds k rs -> holds k' rs.
Proof.
  unfold weaker. rewrite PTree_Properties.for_all_correct. intros W K r v E.
  specialize (W r v E). destruct (k!r) as [v'|] eqn:E'; [|discriminate]. rewrite (K _ _ E').
  destruct v, v'; cbn in W; try discriminate.
  - generalize (Int.eq_spec i i0). rewrite W. congruence.
  - generalize (Int64.eq_spec i i0). rewrite W. congruence.
Qed.

Lemma holds_remove k rs r v: holds k rs -> holds (PTree.remove r k) (rs#r <- v).
Proof.
  intros K q w. rewrite PTree.grspec. destruct (PTree.elt_eq q r); [discriminate|].
  intros E. rewrite Regmap.gso; auto.
Qed.

Lemma holds_op ge sp m k rs op args res s v:
  holds k rs -> eval_operation ge sp op rs##args m = Some v ->
  holds (transfer k (Iop op args res s)) (rs#res <- v).
Proof.
  intros K EV. cbn.
  destruct (kargs k args) as [vl|] eqn:A; [|apply holds_remove; auto].
  destruct (cop op vl) as [w|] eqn:C; [|apply holds_remove; auto].
  destruct (is_const w); [|apply holds_remove; auto].
  rewrite (kargs_ok _ _ _ _ K A), (cop_ok _ _ _ ge sp m C) in EV. inv EV.
  intros q u. rewrite PTree.gsspec, Regmap.gsspec. destruct (peq q res); auto. congruence.
Qed.

(** ** The check *)

(** [pc'] is a copy of [pc] in the unrolled function, with the constants
    known there in [rs]. *)
Definition at_copy (ct: cert) (pc pc': node) (rs: regset) : Prop :=
  exists ss k, ct!pc' = Some (pc, ss, k) /\ holds k rs.

Definition is_unrolled (f tf: function) (ct: cert) : Prop :=
  exists entry, check f ct entry = true /\ tf = unrolled f ct entry.

Lemma edge_ok ct k s s' rs: edge ct k s s' = true -> holds k rs -> at_copy ct s s' rs.
Proof.
  unfold edge. intros E K. destruct (ct!s') as [[[s0 ss] k']|] eqn:C; [|discriminate].
  apply andb_prop in E as [E1 E2]. apply Pos.eqb_eq in E1. subst s0.
  exists ss, k'. split; auto. eapply weaker_ok; eauto.
Qed.

Lemma edges_nth ct k tbl tbl' n s rs:
  edges ct k tbl tbl' = true -> holds k rs -> list_nth_z tbl n = Some s ->
  exists s', list_nth_z tbl' n = Some s' /\ at_copy ct s s' rs.
Proof.
  intros E K. revert tbl' n E. induction tbl as [|a l IH]; intros tbl' n E N; [discriminate|].
  destruct tbl' as [|a' l']; [discriminate|]. cbn in E. apply andb_prop in E as [E1 E2].
  cbn in *. destruct (zeq n 0).
  - inv N. eexists; split; eauto. eapply edge_ok; eauto.
  - apply IH; auto.
Qed.

Lemma copy_code f tf ct pc pc' rs i:
  is_unrolled f tf ct -> at_copy ct pc pc' rs -> f.(fn_code)!pc = Some i ->
  exists ss k, holds k rs /\ check_node f ct (pc, ss, k) = true /\
               tf.(fn_code)!pc' = build f (pc, ss, k).
Proof.
  intros (e & CK & ->) (ss & k & C & K) H. exists ss, k. split; auto.
  unfold check in CK. apply andb_prop in CK as [CK _].
  rewrite PTree_Properties.for_all_correct in CK. split; [exact (CK _ _ C)|].
  cbn. rewrite PTree.gmap_filter1, C. auto.
Qed.

(** ** The simulation: lock step, with the same registers and memory *)

Section PRESERVATION.

Variables prog tprog: program.
Hypothesis TRANSL: match_prog prog tprog.
Variable se: Genv.symtbl.
Let ge := Genv.globalenv se prog.
Let tge := Genv.globalenv se tprog.

Lemma functions_translated v fd:
  Genv.find_funct ge v = Some fd ->
  exists ctx tfd, Genv.find_funct tge v = Some tfd /\ match_fundef ctx fd tfd.
Proof.
  intros F. edestruct (Genv.find_funct_match_id TRANSL) as (c & tfd & ? & ? & ?); eauto.
Qed.

Lemma transf_function_ok f: transf_function f = f \/ exists ct, is_unrolled f (transf_function f) ct.
Proof.
  unfold transf_function. destruct (unroll f) as [[ct e]|]; auto.
  destruct (check f ct e) eqn:C; auto. right. exists ct, e. auto.
Qed.

Lemma match_fundef_sig ctx fd tfd: match_fundef ctx fd tfd -> funsig tfd = funsig fd.
Proof.
  intros [->| ->]; auto. destruct fd; cbn; auto.
  destruct (transf_function_ok f) as [-> | (ct & e & _ & ->)]; auto.
Qed.

Inductive match_pc: function -> function -> node -> node -> regset -> Prop :=
  | match_pc_id f pc rs: match_pc f f pc pc rs
  | match_pc_copy f tf ct pc pc' rs:
      is_unrolled f tf ct -> at_copy ct pc pc' rs -> match_pc f tf pc pc' rs.

Lemma match_pc_stack f tf pc pc' rs: match_pc f tf pc pc' rs -> fn_stacksize tf = fn_stacksize f.
Proof. destruct 1 as [|f tf ct pc pc' rs (e & _ & ->) _]; auto. Qed.

Inductive match_frames: stackframe -> stackframe -> Prop :=
  | match_frames_intro res f tf sp pc pc' rs
      (AT: forall v, match_pc f tf pc pc' (rs#res <- v)):
      match_frames (Stackframe res f sp pc rs) (Stackframe res tf sp pc' rs).

Inductive match_states: state -> state -> Prop :=
  | match_regular stk stk' f tf sp pc pc' rs m
      (STK: list_forall2 match_frames stk stk')
      (AT: match_pc f tf pc pc' rs):
      match_states (State stk f sp pc rs m) (State stk' tf sp pc' rs m)
  | match_call stk stk' vf args m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Callstate stk vf args m) (Callstate stk' vf args m)
  | match_return stk stk' v m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Returnstate stk v m) (Returnstate stk' v m).

Ltac ucode H :=
  match goal with U: is_unrolled ?f ?tf ?ct, A: at_copy ?ct _ _ _ |- _ =>
    destruct (copy_code _ _ _ _ _ _ _ U A H) as (ss & k & K & CK & TC);
    unfold check_node in CK; rewrite H in CK; cbn [successors_instr] in CK;
    unfold build in TC; rewrite H in TC
  end.

Ltac one := match goal with CK: edges _ _ (?s :: nil) ?ss = true |- _ =>
    destruct ss as [|s' [|]]; cbn [edges] in CK; try discriminate;
    rewrite ?andb_true_r, ?andb_false_r in CK; try discriminate end.

Lemma step_simulation S1 t S2:
  step ge S1 t S2 -> forall S1', match_states S1 S1' ->
  exists S2', step tge S1' t S2' /\ match_states S2 S2'.
Proof.
  destruct 1; intros S1' MS; inv MS;
    try (assert (SZ := match_pc_stack _ _ _ _ _ AT)).
  - (* nop *)
    inv AT; [eexists; split; [eapply exec_Inop; eauto | constructor; auto; constructor]|].
    ucode H. one. eexists; split. eapply exec_Inop; eauto.
    constructor; auto. eapply match_pc_copy; eauto. eapply edge_ok; eauto.
  - (* op *)
    inv AT; [eexists; split; [eapply exec_Iop; eauto | constructor; auto; constructor]|].
    ucode H. one. eexists; split. eapply exec_Iop; eauto.
    constructor; auto. eapply match_pc_copy; eauto. eapply edge_ok; eauto. eapply holds_op; eauto.
  - (* load *)
    inv AT; [eexists; split; [eapply exec_Iload; eauto | constructor; auto; constructor]|].
    ucode H. one. eexists; split. eapply exec_Iload; eauto.
    constructor; auto. eapply match_pc_copy; eauto. eapply edge_ok; eauto. apply holds_remove; auto.
  - (* store *)
    inv AT; [eexists; split; [eapply exec_Istore; eauto | constructor; auto; constructor]|].
    ucode H. one. eexists; split. eapply exec_Istore; eauto.
    constructor; auto. eapply match_pc_copy; eauto. eapply edge_ok; eauto.
  - (* call *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    inv AT.
    + eexists; split. eapply exec_Icall with (fd := tfd); eauto. erewrite match_fundef_sig; eauto.
      constructor. constructor; auto. constructor. intros; constructor.
    + ucode H. one. eexists; split.
      eapply exec_Icall with (fd := tfd); eauto. erewrite match_fundef_sig; eauto.
      constructor. constructor; auto. constructor. intros v. eapply match_pc_copy; eauto.
      eapply edge_ok; eauto. apply holds_remove; auto.
  - (* tailcall *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    inv AT.
    + eexists; split. eapply exec_Itailcall with (fd := tfd); eauto. erewrite match_fundef_sig; eauto.
      constructor; auto.
    + ucode H. destruct ss; [|discriminate]. eexists; split.
      eapply exec_Itailcall with (fd := tfd); eauto. erewrite match_fundef_sig; eauto.
      rewrite SZ; eauto. constructor; auto.
  - (* builtin *)
    inv AT; [eexists; split; [eapply exec_Ibuiltin; eauto | constructor; auto; constructor]|].
    ucode H. one. eexists; split. eapply exec_Ibuiltin; eauto.
    constructor; auto. eapply match_pc_copy; eauto. eapply edge_ok; eauto.
    destruct res; cbn; auto. apply holds_remove; auto.
  - (* cond *)
    inv AT; [eexists; split; [eapply exec_Icond; eauto | constructor; auto; constructor]|].
    ucode H. destruct ss as [|s1 [|s2 [|]]].
    + discriminate.
    + destruct (decide k cond args) as [b0|] eqn:D; [|discriminate].
      assert (b0 = b).
      { unfold decide in D. destruct (kargs k args) as [vl|] eqn:A; [|discriminate].
        rewrite (kargs_ok _ _ _ _ K A), (ccond_ok _ _ _ m D) in H0. congruence. }
      subst b0. eexists; split. eapply exec_Inop; eauto.
      constructor; auto. eapply match_pc_copy; eauto. eapply edge_ok; eauto.
    + cbn [edges] in CK. rewrite andb_true_r in CK. apply andb_prop in CK as [CK1 CK2].
      eexists; split. eapply exec_Icond; eauto.
      constructor; auto. eapply match_pc_copy; eauto. destruct b; eapply edge_ok; eauto.
    + cbn [edges] in CK. rewrite !andb_false_r in CK. discriminate.
  - (* jumptable *)
    inv AT; [eexists; split; [eapply exec_Ijumptable; eauto | constructor; auto; constructor]|].
    ucode H. edestruct edges_nth as (s' & N & A); eauto.
    eexists; split. eapply exec_Ijumptable; eauto.
    constructor; auto. eapply match_pc_copy; eauto.
  - (* return *)
    inv AT; [eexists; split; [eapply exec_Ireturn; eauto | constructor; auto]|].
    ucode H. destruct ss; [|discriminate]. eexists; split.
    eapply exec_Ireturn; eauto. rewrite SZ; eauto. constructor; auto.
  - (* internal function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    assert (M: exists tf, tfd = Internal tf /\ (tf = f \/ exists ct, is_unrolled f tf ct)).
    { destruct MF as [->| ->]; cbn; eauto. eexists; split; auto. apply transf_function_ok. }
    destruct M as (tf & -> & [-> | (ct & e & CK & ->)]).
    + eexists; split. eapply exec_function_internal; eauto. constructor; auto. constructor.
    + eexists; split. eapply exec_function_internal; eauto. constructor; auto.
      eapply match_pc_copy. exists e; eauto.
      unfold check in CK. apply andb_prop in CK as [_ CK]. cbn.
      destruct (ct!e) as [[[e0 ss] k]|] eqn:E; [|discriminate].
      apply andb_prop in CK as [C1 C2]. apply Pos.eqb_eq in C1. subst e0.
      exists ss, k. split; auto. eapply weaker_ok; eauto.
      intros r v. rewrite PTree.gempty. discriminate.
  - (* external function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    assert (tfd = External ef) by (destruct MF as [->| ->]; auto). subst.
    eexists; split. eapply exec_function_external; eauto. constructor; auto.
  - (* return *)
    inv STK. inv H1. eexists; split. eapply exec_return; eauto. constructor; auto.
Qed.

Lemma transf_initial_states q S1:
  initial_state ge q S1 -> exists S2, initial_state tge q S2 /\ match_states S1 S2.
Proof.
  intros H. inv H.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  assert (M: exists tf, tfd = Internal tf /\ fn_sig tf = fn_sig f).
  { generalize (match_fundef_sig _ _ _ MF). destruct MF as [->| ->]; cbn; eauto. }
  destruct M as (tf & -> & SG).
  eexists; split. rewrite <- SG. econstructor; eauto. constructor. constructor.
Qed.

Lemma transf_external S R q:
  match_states S R -> at_external ge S q ->
  at_external tge R q /\
  forall r S', after_external S r S' -> exists R', after_external R r R' /\ match_states S' R'.
Proof.
  intros HSR Hq. destruct Hq; inv HSR.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  assert (tfd = External (EF_external name sg)) by (destruct MF as [->| ->]; auto). subst.
  split. econstructor; eauto. intros r S' HS'. inv HS'.
  eexists. split; econstructor; eauto.
Qed.

Lemma transf_final_states S1 S2 r:
  match_states S1 S2 -> final_state S1 r -> final_state S2 r.
Proof. intros. inv H0. inv H. inv STK. constructor. Qed.

End PRESERVATION.

Lemma is_internal_preserved ctx fd tfd:
  match_fundef ctx fd tfd -> fundef_is_internal tfd = fundef_is_internal fd.
Proof. intros [->| ->]; destruct fd; auto. Qed.

Theorem transf_program_correct prog tprog:
  match_prog prog tprog ->
  forward_simulation cc_id cc_id (RTL.semantics prog) (RTL.semantics tprog).
Proof.
  fsim eapply forward_simulation_step; cbn in *; intros; subst.
  - eapply (Genv.is_internal_match_id MATCH); eauto. intros. eapply is_internal_preserved; eauto.
  - eauto using transf_initial_states.
  - eauto using transf_final_states.
  - intros. edestruct transf_external; eauto. exists tt, q1. intuition subst; eauto.
  - eauto using step_simulation.
Qed.
