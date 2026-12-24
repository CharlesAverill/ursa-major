(** * Correctness of scheduling ([HWSched])

    The target waits at the head of a run while the source executes it;
    when the source leaves the run, the target executes the scheduled
    run, and reaches the same registers and memory ([HWSchedproof1]). *)

Require Import Coqlib Maps Errors AST Linking Integers.
Require Import Values Memory Globalenvs Events LanguageInterface Smallstep.
Require Import Op Registers RTL.
Require Import HWSchedCheck HWSched HWSchedproof0 HWSchedproof1 UrsaDevice.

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

(** ** The scheduled code *)

Lemma norep_ok l seen:
  norep l seen = true ->
  list_norepet (map fst l) /\ forall n, In n (map fst l) -> seen!n = None.
Proof.
  revert seen. induction l as [|[n i] l IH]; intros seen N; cbn in *.
  - split; [constructor|contradiction].
  - destruct (seen!n) eqn:S; [discriminate|]. destruct (IH _ N) as [A B]. split.
    + constructor; auto. intros I. specialize (B n I). rewrite PTree.gss in B. discriminate.
    + intros x [<-|I]; auto. specialize (B x I). rewrite PTree.gsspec in B. destruct (peq x n); auto. discriminate.
Qed.

Lemma do_runs_in f ct h r l L:
  do_runs f ct l = Some L -> In (h, r) l -> exists a, do_run f ct h r = Some a /\ incl a L.
Proof.
  revert L. induction l as [|[h' r'] l IH]; intros L D I; [contradiction|]. cbn in D.
  destruct (do_run f ct h' r') as [a|] eqn:R; [|discriminate].
  destruct (do_runs f ct l) as [b|]; inv D. destruct I as [E|I].
  - inv E. exists a. split; auto. apply incl_appl, incl_refl.
  - destruct (IH _ eq_refl I) as (a' & A & B). exists a'. split; auto. apply incl_appr; auto.
Qed.

Lemma scheduled_run f ct tf h r:
  scheduled f ct = Some tf -> ct!h = Some r ->
  exists li, do_run f ct h r = Some li /\ forall n i, In (n, i) li -> tf.(fn_code)!n = Some i.
Proof.
  unfold scheduled. destruct (do_runs f ct (PTree.elements ct)) as [L|] eqn:D; [|discriminate].
  destruct (norep L (PTree.empty _)) eqn:N; [|discriminate].
  destruct (is_head _ _ _); intros E C; inv E.
  destruct (do_runs_in _ _ _ _ _ _ D (PTree.elements_correct _ _ C)) as (a & A & I).
  exists a. split; auto. intros n i H. cbn.
  apply PTree_Properties.of_list_norepet; auto. apply norep_ok in N. tauto.
Qed.

Lemma scheduled_same f ct tf: scheduled f ct = Some tf ->
  fn_sig tf = fn_sig f /\ fn_params tf = fn_params f /\ fn_stacksize tf = fn_stacksize f /\
  fn_entrypoint tf = fn_entrypoint f /\ is_head ct (PTree.empty _) (fn_entrypoint f) = true.
Proof.
  unfold scheduled. destruct (do_runs f ct (PTree.elements ct)); [|discriminate].
  destruct (norep l (PTree.empty _)); [|discriminate].
  destruct (is_head _ _ _) eqn:H; intros E; inv E. auto 10.
Qed.

(** ** Straight-line steps *)

Section STEPS.

Variable ge: genv.

Lemma straight_step stk f sp pc rs m t S' i s:
  step ge (State stk f sp pc rs m) t S' -> f.(fn_code)!pc = Some i -> straight i = Some s ->
  exists rs' m', t = E0 /\ S' = State stk f sp s rs' m' /\ estep ge sp i (rs, m) = Some (rs', m').
Proof.
  intros ST C S. inv ST; match goal with H: (fn_code f)!_ = Some _ |- _ => rewrite C in H; inv H end;
    cbn in S; inv S; do 2 eexists; (split; [reflexivity|]); (split; [reflexivity|]); cbn; auto.
  - match goal with H: eval_operation _ _ _ _ _ = Some _ |- _ => setoid_rewrite H end. auto.
  - match goal with H: eval_addressing _ _ _ _ = Some _ |- _ => setoid_rewrite H end.
    match goal with H: Mem.loadv _ _ _ = Some _ |- _ => rewrite H end. auto.
  - match goal with H: eval_addressing _ _ _ _ = Some _ |- _ => setoid_rewrite H end.
    match goal with H: Mem.storev _ _ _ _ = Some _ |- _ => rewrite H end. auto.
Qed.

Lemma estep_step stk f sp n rs m i s rs' m':
  f.(fn_code)!n = Some (with_succ i s) -> estep ge sp i (rs, m) = Some (rs', m') ->
  step ge (State stk f sp n rs m) E0 (State stk f sp s rs' m').
Proof.
  intros C E. destruct i; cbn in C, E; try discriminate.
  - inv E. eapply exec_Inop; eauto.
  - destruct (eval_operation _ _ _ _ _) eqn:EV; inv E. eapply exec_Iop; eauto.
  - destruct (eval_addressing _ _ _ _) eqn:EV; [|discriminate].
    destruct (Mem.loadv _ _ _) eqn:L; inv E. eapply exec_Iload; eauto.
  - destruct (eval_addressing _ _ _ _) eqn:EV; [|discriminate].
    destruct (Mem.storev _ _ _ _) eqn:L; inv E. eapply exec_Istore; eauto.
Qed.

Lemma place_exec stk tf sp e l: forall n li r rs m rs' m',
  place n l li e = Some r -> (forall n i, In (n, i) r -> tf.(fn_code)!n = Some i) ->
  exec ge sp li (rs, m) = Some (rs', m') ->
  plus step ge (State stk tf sp n rs m) E0 (State stk tf sp e rs' m').
Proof.
  induction l as [|n' l IH]; intros n li r rs m rs' m' P C E; cbn [place] in P.
  - destruct li as [|i [|]]; inv P; assert (C1 := C _ _ (or_introl eq_refl)).
    + cbn in E. inv E. apply plus_one. eapply estep_step with (i := Inop e); [exact C1 | reflexivity].
    + cbn [exec] in E. destruct (estep ge sp i (rs, m)) as [[rs1 m1]|] eqn:S1; inv E.
      apply plus_one. eapply estep_step; eauto.
  - destruct (place n' l (tl li) e) as [r'|] eqn:P1; inv P.
    assert (C1 := C _ _ (or_introl eq_refl)).
    assert (C2: forall n i, In (n, i) r' -> (fn_code tf)!n = Some i) by (intros; apply C; right; auto).
    destruct li as [|i li].
    + eapply plus_left. eapply estep_step with (i := Inop e); [exact C1 | reflexivity].
      apply plus_star. eapply IH; eauto. reflexivity.
    + cbn [exec] in E. destruct (estep ge sp i (rs, m)) as [[rs1 m1]|] eqn:S1; [|discriminate].
      eapply plus_left. eapply estep_step; eauto.
      apply plus_star. eapply IH; eauto. reflexivity.
Qed.

End STEPS.

Lemma holds_exec ge sp l: forall k rs m rs' m',
  holds ge sp k rs -> exec ge sp l (rs, m) = Some (rs', m') -> holds ge sp (fold_left transfer l k) rs'.
Proof.
  induction l as [|i l IH]; cbn [exec fold_left]; intros k rs m rs' m' K E. inv E; auto.
  destruct (estep ge sp i (rs, m)) as [[rs1 m1]|] eqn:S; [|discriminate].
  eapply IH; eauto. eapply holds_step; eauto.
Qed.

(** ** The simulation *)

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

Lemma transf_function_ok f: transf_function f = f \/ exists ct, scheduled f ct = Some (transf_function f).
Proof.
  unfold transf_function. destruct (schedule f) as [ct|]; auto.
  destruct (scheduled f ct) eqn:S; eauto.
Qed.

Lemma match_fundef_sig ctx fd tfd: match_fundef ctx fd tfd -> funsig tfd = funsig fd.
Proof.
  intros [->| ->]; auto. destruct fd; cbn; auto.
  destruct (transf_function_ok f) as [-> | (ct & S)]; auto. apply scheduled_same in S. tauto.
Qed.

(** The source is at [pc] with [rs, m]; the target at [pc'] with
    [rs', m']; the index is the number of source steps to the end of the
    run. *)
Inductive match_pc (f tf: function) (sp: val):
      node -> regset -> mem -> node -> regset -> mem -> nat -> Prop :=
  | mp_id pc rs m: tf = f -> match_pc f tf sp pc rs m pc rs m O
  | mp_one ct pc fl ord k rs m:
      scheduled f ct = Some tf -> ct!pc = Some (nil, fl, ord, k) -> holds se sp k rs ->
      match_pc f tf sp pc rs m pc rs m O
  | mp_run ct h n l fl ord k li e done rest pc l' rs0 m0 rs m:
      scheduled f ct = Some tf -> ct!h = Some (n :: l, fl, ord, k) -> holds se sp k rs0 ->
      walk f.(fn_code) h (n :: l) = Some (li, e) -> li = done ++ rest ->
      walk f.(fn_code) pc l' = Some (rest, e) -> exec se sp done (rs0, m0) = Some (rs, m) ->
      match_pc f tf sp pc rs m h rs0 m0 (length rest).

Lemma head_match f tf ct sp k s rs m:
  scheduled f ct = Some tf -> is_head ct k s = true -> holds se sp k rs ->
  exists i, match_pc f tf sp s rs m s rs m i.
Proof.
  intros S H K. unfold is_head in H. destruct (ct!s) as [[[[l fl] ord] k']|] eqn:C; [|discriminate].
  assert (K' := weaker_ok _ _ _ _ _ H K). destruct l as [|n l].
  - exists O. eapply mp_one; eauto.
  - destruct (scheduled_run _ _ _ _ _ S C) as (li & D & _). cbn [do_run] in D.
    destruct (walk (fn_code f) s (n :: l)) as [[li1 e]|] eqn:W; [|discriminate].
    exists (length li1). eapply mp_run with (done := nil) (l' := n :: l); eauto.
Qed.

Inductive match_frames: stackframe -> stackframe -> Prop :=
  | match_frames_intro res f tf sp pc rs
      (SZ: fn_stacksize tf = fn_stacksize f)
      (AT: forall v m, exists i, match_pc f tf sp pc (rs#res <- v) m pc (rs#res <- v) m i):
      match_frames (Stackframe res f sp pc rs) (Stackframe res tf sp pc rs).

Inductive match_states: nat -> state -> state -> Prop :=
  | match_regular i stk stk' f tf sp pc pc' rs rs' m m'
      (STK: list_forall2 match_frames stk stk')
      (SZ: fn_stacksize tf = fn_stacksize f)
      (AT: match_pc f tf sp pc rs m pc' rs' m' i):
      match_states i (State stk f sp pc rs m) (State stk' tf sp pc' rs' m')
  | match_call stk stk' vf args m
      (STK: list_forall2 match_frames stk stk'):
      match_states O (Callstate stk vf args m) (Callstate stk' vf args m)
  | match_return stk stk' v m
      (STK: list_forall2 match_frames stk stk'):
      match_states O (Returnstate stk v m) (Returnstate stk' v m).

(** Steps with the same instruction in both functions. *)
Lemma lock_step stk stk' f tf sp pc rs m t S2 i:
  step ge (State stk f sp pc rs m) t S2 ->
  list_forall2 match_frames stk stk' -> fn_stacksize tf = fn_stacksize f ->
  f.(fn_code)!pc = Some i -> tf.(fn_code)!pc = Some i ->
  (forall s rs' m', In s (successors_instr i) ->
     (forall k, holds se sp k rs -> holds se sp (transfer k i) rs') ->
     exists j, match_pc f tf sp s rs' m' s rs' m' j) ->
  exists j S2', step tge (State stk' tf sp pc rs m) t S2' /\ match_states j S2 S2'.
Proof.
  intros ST STK SZ C TC NEXT.
  inv ST; match goal with H: (fn_code f)!_ = Some _ |- _ => rewrite C in H; inv H end; cbn [successors_instr] in NEXT.
  - destruct (NEXT pc' rs m) as (j & M); cbn; auto.
    exists j. eexists; split. eapply exec_Inop; eauto. constructor; auto.
  - destruct (NEXT pc' (rs#res <- v) m) as (j & M); cbn [In]; auto.
    { intros k K. eapply holds_op; eauto. }
    exists j. eexists; split. eapply exec_Iop; eauto. constructor; auto.
  - destruct (NEXT pc' (rs#dst <- v) m) as (j & M); cbn [In]; auto.
    { intros k K. apply holds_remove; auto. }
    exists j. eexists; split. eapply exec_Iload; eauto. constructor; auto.
  - destruct (NEXT pc' rs m') as (j & M); cbn; auto.
    exists j. eexists; split. eapply exec_Istore; eauto. constructor; auto.
  - edestruct functions_translated as (c & tfd & TF & MF); eauto.
    exists O. eexists; split. eapply exec_Icall with (fd := tfd); eauto. erewrite match_fundef_sig; eauto.
    constructor. constructor; auto. constructor; auto. intros v m1. apply NEXT; cbn [In]; auto.
    intros k K. apply holds_remove; auto.
  - edestruct functions_translated as (c & tfd & TF & MF); eauto.
    exists O. eexists; split. eapply exec_Itailcall with (fd := tfd); eauto. erewrite match_fundef_sig; eauto.
    rewrite SZ; eauto. constructor; auto.
  - destruct (NEXT pc' (regmap_setres res vres rs) m') as (j & M); cbn [In]; auto.
    { intros k K. destruct res; cbn; auto. apply holds_remove; auto. }
    exists j. eexists; split. eapply exec_Ibuiltin; eauto. constructor; auto.
  - destruct (NEXT (if b then ifso else ifnot) rs m) as (j & M); auto.
    { destruct b; cbn; auto. }
    exists j. eexists; split. eapply exec_Icond; eauto. constructor; auto.
  - destruct (NEXT pc' rs m) as (j & M); auto.
    { eapply list_nth_z_in; eauto. }
    exists j. eexists; split. eapply exec_Ijumptable; eauto. constructor; auto.
  - exists O. eexists; split. eapply exec_Ireturn; eauto. rewrite SZ; eauto. constructor; auto.
Qed.

Lemma step_simulation S1 t S2:
  step ge S1 t S2 -> forall i S1', match_states i S1 S1' ->
  exists j S2', (plus step tge S1' t S2' \/ (star step tge S1' t S2' /\ (j < i)%nat)) /\ match_states j S2 S2'.
Proof.
  intros ST i S1' MS. destruct S1 as [stk f sp pc rs m | stk vf args m | stk v m].
  - inv MS.
    assert (LOCK: forall i0, (fn_code f)!pc = Some i0 -> (fn_code tf)!pc = Some i0 ->
      pc' = pc -> rs' = rs -> m' = m ->
      (forall s rs' m', In s (successors_instr i0) ->
         (forall k, holds se sp k rs -> holds se sp (transfer k i0) rs') ->
         exists j, match_pc f tf sp s rs' m' s rs' m' j) ->
      exists j S2', (plus step tge (State stk' tf sp pc' rs' m') t S2' \/
                     (star step tge (State stk' tf sp pc' rs' m') t S2' /\ (j < i)%nat)) /\ match_states j S2 S2').
    { intros i0 C TC -> -> -> NEXT. destruct (lock_step _ _ _ _ _ _ _ _ _ _ _ ST STK SZ C TC NEXT) as (j & S2' & T & M).
      exists j, S2'. split; auto. left. apply plus_one; auto. }
    assert (CODE: exists i0, (fn_code f)!pc = Some i0) by (inv ST; eauto).
    destruct CODE as (i0 & C). inv AT.
    + (* the same function *)
      eapply LOCK; eauto. intros. exists O. apply mp_id; auto.
    + (* a single node *)
      destruct (scheduled_run _ _ _ _ _ H H0) as (li & D & TC). cbn [do_run] in D. rewrite C in D.
      destruct (forallb _ _) eqn:FA; inv D. rewrite forallb_forall in FA.
      eapply LOCK; eauto. apply TC; cbn; auto.
      intros s rs1 m1 IN HK. eapply head_match; eauto.
    + (* inside a run *)
      destruct l' as [|n' l']; cbn [walk] in H4; rewrite C in H4;
        destruct (straight i0) as [s|] eqn:SI; try discriminate.
      * (* the last instruction: the target runs the scheduled run *)
        inv H4. destruct (straight_step _ _ _ _ _ _ _ _ _ _ _ ST C SI) as (rs1 & m1 & -> & -> & ES).
        assert (EX: exec se sp (done ++ i0 :: nil) (rs', m') = Some (rs1, m1)).
        { rewrite exec_app, H5. cbn [exec]. change (estep se) with (estep ge). rewrite ES. auto. }
        destruct (scheduled_run _ _ _ _ _ H H0) as (r & D & TC). cbn [do_run] in D. rewrite H2 in D.
        destruct (is_head _ _ e) eqn:HD; [|discriminate].
        destruct (prune k _ fl) as [li1|] eqn:PR; [|discriminate].
        destruct (reorder k li1 ord) as [li2|] eqn:RO; [|discriminate].
        assert (EX1 := prune_ok _ _ _ _ _ _ _ _ _ H1 PR EX).
        assert (EX2 := reorder_ok _ _ _ _ _ _ _ _ _ H1 RO EX1).
        destruct (head_match f tf ct sp _ e rs1 m1 H HD) as (j & M).
        { eapply holds_exec; eauto. }
        exists j. eexists. split.
        -- left. eapply (place_exec tge stk' tf sp e); eauto.
        -- constructor; auto.
      * (* the source goes on in the run *)
        destruct (Pos.eqb_spec s n') as [->|]; [|discriminate].
        destruct (walk (fn_code f) n' l') as [[li1 e1]|] eqn:W; inv H4.
        destruct (straight_step _ _ _ _ _ _ _ _ _ _ _ ST C SI) as (rs1 & m1 & -> & -> & ES).
        exists (length li1). eexists. split.
        -- right. split. apply star_refl. cbn. lia.
        -- constructor; auto. eapply mp_run with (li := done ++ i0 :: li1) (done := done ++ i0 :: nil); eauto.
           ++ rewrite app_ass. reflexivity.
           ++ rewrite exec_app, H5. cbn [exec]. change (estep se) with (estep ge). rewrite ES. auto.
  - inv MS. inv ST.
    + (* internal function *)
      edestruct functions_translated as (c & tfd & TF & MF); eauto.
      assert (M: exists tf, tfd = Internal tf /\ (tf = f \/ exists ct, scheduled f ct = Some tf)).
      { destruct MF as [->| ->]; cbn; eauto. eexists; split; auto. apply transf_function_ok. }
      destruct M as (tf & -> & [-> | (ct & S)]).
      * exists O. eexists; split. left; apply plus_one. eapply exec_function_internal; eauto.
        constructor; auto. apply mp_id; auto.
      * destruct (scheduled_same _ _ _ S) as (SGN & PA & SZ & EN & HD).
        edestruct (head_match f tf ct (Vptr stk0 Ptrofs.zero) _ _ (init_regs args (fn_params f)) m' S HD) as (j & M).
        { intros r p. rewrite PTree.gempty. discriminate. }
        exists j. eexists; split. left; apply plus_one. eapply exec_function_internal; eauto. rewrite SGN; eauto. rewrite SZ; eauto.
        rewrite PA, EN. constructor; auto.
    + (* external function *)
      edestruct functions_translated as (c & tfd & TF & MF); eauto.
      assert (tfd = External ef) by (destruct MF as [->| ->]; auto). subst.
      exists O. eexists; split. left; apply plus_one. eapply exec_function_external; eauto. constructor; auto.
  - inv MS. inv ST. inv STK. inv H1. destruct (AT v m) as (j & M).
    exists j. eexists; split. left; apply plus_one. eapply exec_return; eauto. constructor; auto.
Qed.

Lemma transf_initial_states q S1:
  initial_state ge q S1 -> exists S2, initial_state tge q S2 /\ match_states O S1 S2.
Proof.
  intros H. inv H.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  assert (M: exists tf, tfd = Internal tf /\ fn_sig tf = fn_sig f).
  { generalize (match_fundef_sig _ _ _ MF). destruct MF as [->| ->]; cbn; eauto. }
  destruct M as (tf & -> & SG).
  eexists; split. rewrite <- SG. econstructor; eauto. constructor. constructor.
Qed.

Lemma transf_external i S R q:
  match_states i S R -> at_external ge S q ->
  at_external tge R q /\
  forall r S', after_external S r S' -> exists R', after_external R r R' /\ match_states O S' R'.
Proof.
  intros HSR Hq. destruct Hq; inv HSR.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  assert (tfd = External (EF_external name sg)) by (destruct MF as [->| ->]; auto). subst.
  split. econstructor; eauto. intros r S' HS'. inv HS'.
  eexists. split; econstructor; eauto.
Qed.

Lemma transf_final_states i S1 S2 r:
  match_states i S1 S2 -> final_state S1 r -> final_state S2 r.
Proof. intros. inv H0. inv H. inv STK. constructor. Qed.

End PRESERVATION.

Lemma is_internal_preserved ctx fd tfd:
  match_fundef ctx fd tfd -> fundef_is_internal tfd = fundef_is_internal fd.
Proof. intros [->| ->]; destruct fd; auto. Qed.

(** With the MMIO functions reserved (UrsaDevice.reserve_mmio), where the
    pass runs. *)
Theorem transf_program_correct_reserved prog tprog:
  match_prog prog tprog ->
  forward_simulation cc_id cc_id
    (reserve_mmio (RTL.semantics prog)) (reserve_mmio (RTL.semantics tprog)).
Proof.
  intros MATCH. constructor.
  eapply Forward_simulation with (fsim_order := lt)
    (fsim_match_states := fun se1 _ _ (i: nat) s1 s2 => match_states se1 i s1 s2).
  - fsim_skel MATCH.
  - intros se1 se2 w Hse Hse1. cbn in Hse. subst se2. constructor.
    + intros q1 q2 Hq. cbn in Hq. subst q2. cbn.
      eapply (Genv.is_internal_match_id MATCH); eauto. intros. eapply is_internal_preserved; eauto.
    + intros q1 q2 s1 Hq I. cbn in Hq. subst q2.
      destruct (transf_initial_states _ _ MATCH se1 _ _ I) as (s2 & I2 & M). eauto.
    + intros i s1 s2 r1 M F. exists r1. split. eapply transf_final_states; eauto. reflexivity.
    + intros i s1 s2 q1 M [X NM].
      destruct (transf_external _ _ MATCH se1 _ _ _ _ M X) as (X2 & AFT).
      exists tt, q1. split. split; auto. split. reflexivity. split. reflexivity.
      intros r1 r2 s1' Hr A. cbn in Hr. subst r2. destruct (AFT _ _ A) as (s2' & A2 & M2). eauto.
    + intros s1 t s1' ST i s2 M. exact (step_simulation _ _ MATCH se1 _ _ _ ST _ _ M).
  - apply lt_wf.
Qed.
