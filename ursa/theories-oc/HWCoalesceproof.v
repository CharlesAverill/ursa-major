(** * Correctness of register coalescing ([HWCoalesce]) *)

Require Import Coqlib Maps Errors AST Linking.
Require Import Values Memory Globalenvs Events LanguageInterface Smallstep.
Require Import Op Registers RTL Kildall Liveness.
Require Import HWCoalesce UrsaDevice.

Definition match_fundef (ctx: program) (f tf: fundef) : Prop :=
  tf = f \/ tf = transf_fundef f.

Definition match_prog (p tp: program) :=
  match_program match_fundef eq p tp.

Lemma transf_program_match is_hw p tp:
  transf_program is_hw p = OK tp -> match_prog p tp.
Proof.
  intros T. eapply match_transform_partial_program2; eauto; cbn; intros.
  - inv H. destruct (is_hw i); [right|left]; auto.
  - inv H. auto.
Qed.

(** ** Membership in the liveness sets *)

Lemma rll_in rl lv r: In r rl \/ Regset.In r lv -> Regset.In r (reg_list_live rl lv).
Proof.
  revert lv. induction rl as [|a rl IH]; cbn; intros lv [A|A]; auto.
  - contradiction.
  - destruct A as [<-|A]; apply IH; auto using Regset.add_1.
  - apply IH. right. apply Regset.add_2. auto.
Qed.

Lemma rld_in rl lv r: Regset.In r lv -> ~ In r rl -> Regset.In r (reg_list_dead rl lv).
Proof.
  revert lv. induction rl as [|a rl IH]; cbn; intros lv A B; auto.
  apply IH; auto. apply Regset.remove_2; auto.
Qed.

Lemma for_all_in (g: reg -> bool) s r:
  Regset.for_all g s = true -> Regset.In r s -> g r = true.
Proof.
  intros F I. apply Regset.for_all_2 in F; auto.
  intros x y E. rewrite E. auto.
Qed.

Lemma apart_ok ren r d: apart ren r d = true -> r <> d -> ren r <> ren d.
Proof.
  unfold apart. rewrite orb_true_iff, negb_true_iff, Pos.eqb_eq, Pos.eqb_neq. tauto.
Qed.

(** ** Abstract conditions on a renaming *)

Section OK.

Variables (f tf: function) (ren: reg -> reg) (L: node -> reg -> Prop).

Record ren_ok : Prop := {
  ro_code: forall pc i, f.(fn_code)!pc = Some i -> tf.(fn_code)!pc = Some (rename_instr ren i);
  ro_sig: tf.(fn_sig) = f.(fn_sig);
  ro_stack: tf.(fn_stacksize) = f.(fn_stacksize);
  ro_entry: tf.(fn_entrypoint) = f.(fn_entrypoint);
  ro_params: tf.(fn_params) = map ren f.(fn_params);
  ro_uses: forall pc i r, f.(fn_code)!pc = Some i -> In r (instr_uses i) -> L pc r;
  ro_succ: forall pc i s r, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
           L s r -> ~ In r (idefs i) -> L pc r;
  ro_interf: forall pc i s r d, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
             L s r -> In d (idefs i) -> r <> d -> ren r <> ren d;
  ro_defs: forall pc i d1 d2, f.(fn_code)!pc = Some i -> In d1 (idefs i) -> In d2 (idefs i) ->
           d1 <> d2 -> ren d1 <> ren d2;
  ro_init: forall r p, (L f.(fn_entrypoint) r \/ In r f.(fn_params)) -> In p f.(fn_params) ->
           r <> p -> ren r <> ren p
}.

End OK.

Lemma map_builtin_arg_id (a: builtin_arg reg): map_builtin_arg (fun r => r) a = a.
Proof. induction a; cbn; congruence. Qed.

Lemma map_builtin_res_id (a: builtin_res reg): map_builtin_res (fun r => r) a = a.
Proof. induction a; cbn; congruence. Qed.

Lemma rename_instr_id i: rename_instr (fun r => r) i = i.
Proof.
  assert (M: forall (l: list reg), map (fun r => r) l = l) by (induction l; cbn; congruence).
  destruct i; cbn; rewrite ?M; auto.
  - destruct s0; auto.
  - destruct s0; auto.
  - f_equal. 2: apply map_builtin_res_id.
    induction l; cbn; auto. rewrite map_builtin_arg_id. congruence.
  - destruct o; auto.
Qed.

Lemma ren_ok_id f: ren_ok f f (fun r => r) (fun _ _ => True).
Proof.
  constructor; intros; auto.
  - rewrite rename_instr_id; auto.
  - induction (fn_params f); cbn; congruence.
Qed.

Lemma ren_ok_transf f: exists ren L, ren_ok f (transf_function f) ren L.
Proof.
  unfold transf_function.
  destruct (slive f) as [live|] eqn:SL; [|eauto using ren_ok_id].
  set (ren := ren_of (coalesce f live)).
  destruct (check ren f live && typechecks (rename_function ren f)) eqn:C;
    [|eauto using ren_ok_id].
  apply andb_true_iff in C as [C _].
  unfold check in C. apply andb_true_iff in C as [CI CE].
  rewrite PTree_Properties.for_all_correct in CI.
  exists ren, (fun pc r => Regset.In r (live_in f live pc)).
  assert (SOL: forall pc i s, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
            Regset.Subset (live_in f live s) live!!pc).
  { intros. unfold live_in. eapply SDS.fixpoint_solution; eauto.
    intros n a N. unfold stransfer. rewrite N. apply SLat.eq_refl. }
  assert (LI: forall pc i r, f.(fn_code)!pc = Some i ->
            Regset.In r (live_in f live pc) <->
            Regset.In r (reg_list_live (instr_uses i) (reg_list_dead (idefs i) live!!pc))).
  { intros. unfold live_in, stransfer. rewrite H. tauto. }
  constructor; cbn; auto.
  - intros pc i Hi. rewrite PTree.gmap1, Hi. auto.
  - intros pc i r Hi U. rewrite (LI _ _ _ Hi). apply rll_in. auto.
  - intros pc i s r Hi S Ls D. rewrite (LI _ _ _ Hi). apply rll_in. right.
    apply rld_in; auto. eapply SOL; eauto.
  - intros pc i s r d Hi S Ls D NE.
    specialize (CI _ _ Hi). unfold check_instr in CI. rewrite forallb_forall in CI.
    specialize (CI d D). apply andb_true_iff in CI as [CI _].
    eapply apart_ok; eauto. apply (for_all_in (fun r => apart ren r d) (live!!pc)); auto.
    eapply SOL; eauto.
  - intros pc i d1 d2 Hi D1 D2 NE.
    specialize (CI _ _ Hi). unfold check_instr in CI. rewrite forallb_forall in CI.
    specialize (CI d2 D2). apply andb_true_iff in CI as [_ CI].
    rewrite forallb_forall in CI. eapply apart_ok; eauto.
  - intros r p Hr Hp NE. unfold check_entry in CE. rewrite forallb_forall in CE.
    specialize (CE p Hp). apply andb_true_iff in CE as [CE1 CE2].
    eapply apart_ok; eauto. destruct Hr as [Hr|Hr].
    + apply (for_all_in (fun r => apart ren r p) (live_in f live (fn_entrypoint f))); auto.
    + rewrite forallb_forall in CE2. auto.
Qed.

Lemma match_fundef_ok ctx fd tfd:
  match_fundef ctx fd tfd ->
  match fd, tfd with
  | Internal f, Internal tf => exists ren L, ren_ok f tf ren L
  | External ef, External ef' => ef' = ef
  | _, _ => False
  end.
Proof.
  intros [->| ->]; destruct fd; cbn; eauto using ren_ok_id, ren_ok_transf.
Qed.

Lemma match_fundef_sig ctx fd tfd: match_fundef ctx fd tfd -> funsig tfd = funsig fd.
Proof.
  intros M. apply match_fundef_ok in M.
  destruct fd, tfd; try contradiction; cbn; auto.
  - destruct M as (? & ? & OK). apply (ro_sig _ _ _ _ OK).
  - congruence.
Qed.

(** ** Register agreement *)

Lemma agree_list (rs rs': regset) ren (P: reg -> Prop) args:
  (forall r, P r -> rs'#(ren r) = rs#r) -> (forall r, In r args -> P r) ->
  rs'##(map ren args) = rs##args.
Proof.
  intros A I. induction args; cbn; auto.
  rewrite A, IHargs; auto with coqlib.
Qed.

Lemma agree_builtin_arg ge (rs rs': regset) ren sp m a v:
  eval_builtin_arg ge (fun r => rs#r) sp m a v ->
  (forall r, In r (params_of_builtin_arg a) -> rs'#(ren r) = rs#r) ->
  eval_builtin_arg ge (fun r => rs'#r) sp m (map_builtin_arg ren a) v.
Proof.
  induction 1; cbn; intros A; try (constructor; auto).
  - rewrite <- A; auto. constructor.
  - apply IHeval_builtin_arg1. intros. apply A. apply in_app; auto.
  - apply IHeval_builtin_arg2. intros. apply A. apply in_app; auto.
  - apply IHeval_builtin_arg1. intros. apply A. apply in_app; auto.
  - apply IHeval_builtin_arg2. intros. apply A. apply in_app; auto.
Qed.

Lemma agree_builtin_args ge (rs rs': regset) ren sp m args vargs:
  eval_builtin_args ge (fun r => rs#r) sp m args vargs ->
  (forall r, In r (params_of_builtin_args args) -> rs'#(ren r) = rs#r) ->
  eval_builtin_args ge (fun r => rs'#r) sp m (map (map_builtin_arg ren) args) vargs.
Proof.
  induction 1; cbn; intros A; constructor.
  - eapply agree_builtin_arg; eauto. intros. apply A. apply in_app; auto.
  - apply IHlist_forall2. intros. apply A. apply in_app; auto.
Qed.

Lemma init_regs_agree ren args params r:
  (forall p, In p params -> r <> p -> ren r <> ren p) ->
  (forall p1 p2, In p1 params -> In p2 params -> p1 <> p2 -> ren p1 <> ren p2) ->
  (init_regs args (map ren params))#(ren r) = (init_regs args params)#r.
Proof.
  revert args. induction params as [|p pl IH]; intros args N INJ;
    destruct args as [|v args]; cbn; try (rewrite !Regmap.gi; reflexivity).
  destruct (peq r p) as [->|NE].
  - rewrite !Regmap.gss. auto.
  - rewrite !Regmap.gso; auto with coqlib.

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

Lemma ros_address_agree ros (rs rs': regset) ren (P: reg -> Prop):
  (forall r, P r -> rs'#(ren r) = rs#r) ->
  (forall r, ros = inl r -> P r) ->
  ros_address tge (ren_ros ren ros) rs' = ros_address ge ros rs.
Proof.
  intros A B. destruct ros; cbn; auto.

Qed.

Inductive match_frames: stackframe -> stackframe -> Prop :=
  | match_frames_intro res f tf sp pc rs rs' ren L
      (OK: ren_ok f tf ren L)
      (AG: forall r, L pc r -> r <> res -> rs'#(ren r) = rs#r)
      (IF: forall r, L pc r -> r <> res -> ren r <> ren res):
      match_frames (Stackframe res f sp pc rs) (Stackframe (ren res) tf sp pc rs').

Inductive match_states: state -> state -> Prop :=
  | match_regular stk stk' f tf sp pc rs rs' m ren L
      (STK: list_forall2 match_frames stk stk')
      (OK: ren_ok f tf ren L)
      (AG: forall r, L pc r -> rs'#(ren r) = rs#r):
      match_states (State stk f sp pc rs m) (State stk' tf sp pc rs' m)
  | match_call stk stk' vf args m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Callstate stk vf args m) (Callstate stk' vf args m)
  | match_return stk stk' v m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Returnstate stk v m) (Returnstate stk' v m).

Ltac uses OK H := eapply (ro_uses _ _ _ _ OK); [eexact H|cbn;
  repeat match goal with |- context [match ?x with inl _ => _ | inr _ => _ end] => destruct x end;
  cbn; auto with coqlib].

(** After an instruction at [pc] that defines no register. *)
Lemma agree_nodef f tf ren L pc i s (rs rs': regset):
  ren_ok f tf ren L -> f.(fn_code)!pc = Some i -> idefs i = nil -> In s (successors_instr i) ->
  (forall r, L pc r -> rs'#(ren r) = rs#r) ->
  (forall r, L s r -> rs'#(ren r) = rs#r).
Proof.
  intros OK H D S A r Lr. apply A. eapply (ro_succ _ _ _ _ OK); eauto. rewrite D. auto.
Qed.

(** After an instruction at [pc] that defines the register [d]. *)
Lemma agree_def f tf ren L pc i s d v (rs rs': regset):
  ren_ok f tf ren L -> f.(fn_code)!pc = Some i -> idefs i = d :: nil -> In s (successors_instr i) ->
  (forall r, L pc r -> rs'#(ren r) = rs#r) ->
  (forall r, L s r -> (rs'#(ren d) <- v)#(ren r) = (rs#d <- v)#r).
Proof.
  intros OK H D S A r Lr. destruct (peq r d) as [->|NE].
  - rewrite !Regmap.gss. auto.
  - rewrite Regmap.gso, Regmap.gso; auto.
    + apply A. eapply (ro_succ _ _ _ _ OK); eauto. rewrite D. cbn. intuition.
    + eapply (ro_interf _ _ _ _ OK); eauto. rewrite D. auto with coqlib.
Qed.

Lemma step_simulation S1 t S2:
  step ge S1 t S2 -> forall S1', match_states S1 S1' ->
  exists S2', step tge S1' t S2' /\ match_states S2 S2'.
Proof.
  induction 1; intros S1' MS; inv MS;
    try (assert (TC := ro_code _ _ _ _ OK _ _ H); cbn in TC).
  - (* nop *)
    eexists; split. eapply exec_Inop; eauto.
    econstructor; eauto. eapply agree_nodef; eauto; cbn; auto.
  - (* op *)
    eexists; split. eapply exec_Iop; eauto.
    erewrite agree_list; eauto. intros. uses OK H.
    econstructor; eauto. eapply agree_def; eauto; cbn; auto.
  - (* load *)
    eexists; split. eapply exec_Iload; eauto.
    erewrite agree_list; eauto. intros. uses OK H.
    econstructor; eauto. eapply agree_def; eauto; cbn; auto.
  - (* store *)
    eexists; split. eapply exec_Istore; eauto.
    erewrite agree_list; eauto. intros. uses OK H.
    rewrite AG; eauto. uses OK H.
    econstructor; eauto. eapply agree_nodef; eauto; cbn; auto.
  - (* call *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    assert (RA: ros_address tge (ren_ros ren ros) rs' = ros_address ge ros rs).
    { apply (ros_address_agree ros rs rs' ren (L pc)); auto. intros ? ->. uses OK H. }
    assert (AA: rs'##(map ren args) = rs##args).
    { apply (agree_list rs rs' ren (L pc)); auto. intros. uses OK H. }
    eexists; split.
    + eapply exec_Icall with (fd := tfd); eauto.
      * unfold vf in TF. rewrite RA. eauto.
      * erewrite match_fundef_sig; eauto.
    + unfold vf. rewrite RA, AA. econstructor. constructor; auto. econstructor; eauto.
      * intros r Lr NE. apply AG. eapply (ro_succ _ _ _ _ OK); eauto; cbn; intuition.
      * intros r Lr NE. eapply (ro_interf _ _ _ _ OK); eauto; cbn; auto.
  - (* tailcall *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    assert (RA: ros_address tge (ren_ros ren ros) rs' = ros_address ge ros rs).
    { apply (ros_address_agree ros rs rs' ren (L pc)); auto. intros ? ->. uses OK H. }
    assert (AA: rs'##(map ren args) = rs##args).
    { apply (agree_list rs rs' ren (L pc)); auto. intros. uses OK H. }
    eexists; split.
    + eapply exec_Itailcall with (fd := tfd); eauto.
      * unfold vf in TF. rewrite RA. eauto.
      * erewrite match_fundef_sig; eauto.
      * erewrite ro_stack; eauto.
    + unfold vf. rewrite RA, AA. econstructor; eauto.
  - (* builtin *)
    eexists; split. eapply exec_Ibuiltin; eauto.
    apply (agree_builtin_args ge rs rs' ren); auto. intros. apply AG. uses OK H.
    econstructor; eauto. destruct res; cbn in TC |- *.
    + eapply agree_def; eauto; cbn; auto.
    + eapply agree_nodef; eauto; cbn; auto.
    + eapply agree_nodef; eauto; cbn; auto.
  - (* cond *)
    eexists; split. eapply exec_Icond; eauto.
    erewrite agree_list; eauto. intros. uses OK H.
    econstructor; eauto. eapply agree_nodef; eauto; cbn. destruct b; auto.
  - (* jumptable *)
    eexists; split. eapply exec_Ijumptable; eauto.
    rewrite AG; eauto. uses OK H.
    econstructor; eauto. eapply agree_nodef; eauto; cbn. eapply list_nth_z_in; eauto.
  - (* return *)
    eexists; split. eapply exec_Ireturn; eauto. erewrite ro_stack; eauto.
    replace (regmap_optget (option_map ren or) Vundef rs') with (regmap_optget or Vundef rs).
    constructor; auto.
    destruct or; cbn; auto. symmetry. apply AG. uses OK H.
  - (* internal function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    apply match_fundef_ok in MF. destruct tfd; try contradiction.
    destruct MF as (ren & L & OK).
    eexists; split. eapply exec_function_internal; eauto. erewrite ro_sig; eauto. erewrite ro_stack; eauto.
    rewrite (ro_entry _ _ _ _ OK), (ro_params _ _ _ _ OK).
    econstructor; eauto. intros r Lr. apply init_regs_agree.
    + intros. eapply (ro_init _ _ _ _ OK); eauto.
    + intros. eapply (ro_init _ _ _ _ OK); eauto.
  - (* external function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    apply match_fundef_ok in MF. destruct tfd; try contradiction. subst.
    eexists; split. eapply exec_function_external; eauto.
    constructor; auto.
  - (* return *)
    inv STK. inv H1.
    eexists; split. eapply exec_return; eauto.
    econstructor; eauto. intros r Lr. destruct (peq r res) as [->|NE].
    + rewrite !Regmap.gss. auto.
    + rewrite !Regmap.gso; auto.
Qed.

Lemma transf_initial_states q S1:
  initial_state ge q S1 -> exists S2, initial_state tge q S2 /\ match_states S1 S2.
Proof.
  intros H. inv H.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  apply match_fundef_ok in MF. destruct tfd; try contradiction.
  destruct MF as (ren & L & OK).
  eexists; split. rewrite <- (ro_sig _ _ _ _ OK). econstructor; eauto.
  constructor. constructor.
Qed.

Lemma transf_external S R q:
  match_states S R -> at_external ge S q ->
  at_external tge R q /\
  forall r S', after_external S r S' -> exists R', after_external R r R' /\ match_states S' R'.
Proof.
  intros HSR Hq. destruct Hq; inv HSR.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  apply match_fundef_ok in MF. destruct tfd; try contradiction. subst.
  split. econstructor; eauto. intros r S' HS'. inv HS'.
  eexists. split; econstructor; eauto.
Qed.

Lemma transf_final_states S1 S2 r:
  match_states S1 S2 -> final_state S1 r -> final_state S2 r.
Proof.
  intros. inv H0. inv H. inv STK. constructor.
Qed.

End PRESERVATION.

Lemma is_internal_preserved ctx fd tfd:
  match_fundef ctx fd tfd -> fundef_is_internal tfd = fundef_is_internal fd.
Proof.
  intros M. apply match_fundef_ok in M. destruct fd, tfd; try contradiction; auto.
Qed.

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

(** The same, with the MMIO functions reserved (UrsaDevice.reserve_mmio). *)
Theorem transf_program_correct_reserved prog tprog:
  match_prog prog tprog ->
  forward_simulation cc_id cc_id
    (reserve_mmio (RTL.semantics prog)) (reserve_mmio (RTL.semantics tprog)).
Proof.
  fsim eapply forward_simulation_step; cbn in *; intros; subst.
  - eapply (Genv.is_internal_match_id MATCH); eauto. intros. eapply is_internal_preserved; eauto.
  - eauto using transf_initial_states.
  - eauto using transf_final_states.
  - match goal with H: _ /\ ~ _ |- _ => destruct H as [X NM] end.
    edestruct transf_external; eauto.
    exists tt, q1. intuition subst; eauto.
  - eauto using step_simulation.
Qed.
