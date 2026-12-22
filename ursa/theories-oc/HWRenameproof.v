(** * Correctness of node-by-node renaming ([HWRename])

    [HWCoalesceproof], where the renaming depends on the node. *)

Require Import Coqlib Maps Errors AST Linking.
Require Import Values Memory Globalenvs Events LanguageInterface Smallstep.
Require Import Op Registers RTL Kildall Liveness.
Require Import HWCoalesce HWRename UrsaDevice.
Require HWCoalesceproof.
Import HWCoalesceproof(rll_in, rld_in, for_all_in, agree_list, agree_builtin_args).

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

(** ** Abstract conditions on a renaming *)

Section OK.

Variables (f tf: function) (nm nw: node -> reg -> reg) (L: node -> reg -> Prop).

Record ren_ok : Prop := {
  ro_code: forall pc i, f.(fn_code)!pc = Some i -> tf.(fn_code)!pc = Some (ren2 (nm pc) (nw pc) i);
  ro_sig: tf.(fn_sig) = f.(fn_sig);
  ro_stack: tf.(fn_stacksize) = f.(fn_stacksize);
  ro_entry: tf.(fn_entrypoint) = f.(fn_entrypoint);
  ro_params: tf.(fn_params) = f.(fn_params);
  ro_uses: forall pc i r, f.(fn_code)!pc = Some i -> In r (instr_uses i) -> L pc r;
  ro_succ: forall pc i s r, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
           L s r -> ~ In r (idefs i) -> L pc r;
  ro_keep: forall pc i s r, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
           L s r -> ~ In r (idefs i) ->
           nm s r = nm pc r /\ forall d, In d (idefs i) -> nm pc r <> nw pc d;
  ro_def: forall pc i s r, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
          L s r -> In r (idefs i) -> nm s r = nw pc r;
  ro_init: forall r, L f.(fn_entrypoint) r -> nm f.(fn_entrypoint) r = r
}.

End OK.

Lemma ren2_id i: ren2 (fun r => r) (fun r => r) i = i.
Proof. rewrite <- (HWCoalesceproof.rename_instr_id i) at 2. destruct i; auto. Qed.

Lemma ren_ok_id f: ren_ok f f (fun _ r => r) (fun _ r => r) (fun _ _ => True).
Proof.
  constructor; intros; auto.
  - rewrite ren2_id; auto.
  - split; auto. intros d D E. subst. auto.
Qed.

Lemma ren_ok_transf f: exists nm nw L, ren_ok f (transf_function f) nm nw L.
Proof.
  unfold transf_function. destruct (rename f) as [ct|]; [|eauto using ren_ok_id].
  destruct (slive f) as [live|] eqn:SL; [|eauto using ren_ok_id].
  destruct (check_rename ct f live && typechecks (renamed ct f)) eqn:C; [|eauto using ren_ok_id].
  apply andb_true_iff in C as [C _].
  unfold check_rename in C. apply andb_true_iff in C as [CI CE].
  rewrite PTree_Properties.for_all_correct in CI.
  exists (names ct), (newname ct), (fun pc r => Regset.In r (live_in f live pc)).
  assert (SOL: forall pc i s, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
            Regset.Subset (live_in f live s) live!!pc).
  { intros. unfold live_in. eapply SDS.fixpoint_solution; eauto.
    intros n a N. unfold stransfer. rewrite N. apply SLat.eq_refl. }
  assert (LI: forall pc i r, f.(fn_code)!pc = Some i ->
            Regset.In r (live_in f live pc) <->
            Regset.In r (reg_list_live (instr_uses i) (reg_list_dead (idefs i) live!!pc))).
  { intros. unfold live_in, stransfer. rewrite H. tauto. }
  assert (EDGE: forall pc i s r, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
            Regset.In r (live_in f live s) ->
            (if in_dec peq r (idefs i) then Pos.eqb (names ct s r) (newname ct pc r)
             else Pos.eqb (names ct s r) (names ct pc r) &&
                  forallb (fun d => negb (Pos.eqb (names ct pc r) (newname ct pc d))) (idefs i)) = true).
  { intros pc i s r Hi S Ls. specialize (CI _ _ Hi). rewrite forallb_forall in CI.
    specialize (CI s S). unfold check_edge in CI.
    exact (for_all_in _ _ _ CI Ls). }
  constructor; cbn; auto.
  - intros pc i Hi. rewrite PTree.gmap, Hi. auto.
  - intros pc i r Hi U. rewrite (LI _ _ _ Hi). apply rll_in. auto.
  - intros pc i s r Hi S Ls D. rewrite (LI _ _ _ Hi). apply rll_in. right.
    apply rld_in; auto. eapply SOL; eauto.
  - intros pc i s r Hi S Ls D. generalize (EDGE _ _ _ _ Hi S Ls).
    destruct (in_dec peq r (idefs i)); [contradiction|].
    intros E. apply andb_true_iff in E as [E1 E2]. split. apply Pos.eqb_eq; auto.
    intros d Hd. rewrite forallb_forall in E2. specialize (E2 d Hd).
    apply negb_true_iff, Pos.eqb_neq in E2. auto.
  - intros pc i s r Hi S Ls D. generalize (EDGE _ _ _ _ Hi S Ls).
    destruct (in_dec peq r (idefs i)); [|contradiction]. apply Pos.eqb_eq.
  - intros r Lr. apply Pos.eqb_eq. exact (for_all_in _ _ _ CE Lr).
Qed.

Lemma match_fundef_ok ctx fd tfd:
  match_fundef ctx fd tfd ->
  match fd, tfd with
  | Internal f, Internal tf => exists nm nw L, ren_ok f tf nm nw L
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
  - destruct M as (? & ? & ? & OK). apply (ro_sig _ _ _ _ _ OK).
  - congruence.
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

Lemma ros_address_agree ros (rs rs': regset) (u: reg -> reg) (P: reg -> Prop):
  (forall r, P r -> rs'#(u r) = rs#r) ->
  (forall r, ros = inl r -> P r) ->
  ros_address tge (ren_ros u ros) rs' = ros_address ge ros rs.
Proof.
  intros A B. destruct ros; cbn; auto.
Qed.

Inductive match_frames: stackframe -> stackframe -> Prop :=
  | match_frames_intro res res' f tf sp pc rs rs' nm nw L
      (OK: ren_ok f tf nm nw L)
      (AG: forall v r, L pc r -> (rs'#res' <- v)#(nm pc r) = (rs#res <- v)#r):
      match_frames (Stackframe res f sp pc rs) (Stackframe res' tf sp pc rs').

Inductive match_states: state -> state -> Prop :=
  | match_regular stk stk' f tf sp pc rs rs' m nm nw L
      (STK: list_forall2 match_frames stk stk')
      (OK: ren_ok f tf nm nw L)
      (AG: forall r, L pc r -> rs'#(nm pc r) = rs#r):
      match_states (State stk f sp pc rs m) (State stk' tf sp pc rs' m)
  | match_call stk stk' vf args m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Callstate stk vf args m) (Callstate stk' vf args m)
  | match_return stk stk' v m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Returnstate stk v m) (Returnstate stk' v m).

Ltac uses OK H := eapply (ro_uses _ _ _ _ _ OK); [eexact H|cbn;
  repeat match goal with |- context [match ?x with inl _ => _ | inr _ => _ end] => destruct x end;
  cbn; auto with coqlib].

(** After an instruction at [pc] that defines no register. *)
Lemma agree_nodef f tf nm nw L pc i s (rs rs': regset):
  ren_ok f tf nm nw L -> f.(fn_code)!pc = Some i -> idefs i = nil -> In s (successors_instr i) ->
  (forall r, L pc r -> rs'#(nm pc r) = rs#r) ->
  (forall r, L s r -> rs'#(nm s r) = rs#r).
Proof.
  intros OK H D S A r Lr.
  assert (N: ~ In r (idefs i)) by (rewrite D; auto).
  rewrite (proj1 (ro_keep _ _ _ _ _ OK _ _ _ _ H S Lr N)).
  apply A. eapply (ro_succ _ _ _ _ _ OK); eauto.
Qed.

(** After an instruction at [pc] that defines the register [d]. *)
Lemma agree_def f tf nm nw L pc i s d v (rs rs': regset):
  ren_ok f tf nm nw L -> f.(fn_code)!pc = Some i -> idefs i = d :: nil -> In s (successors_instr i) ->
  (forall r, L pc r -> rs'#(nm pc r) = rs#r) ->
  (forall r, L s r -> (rs'#(nw pc d) <- v)#(nm s r) = (rs#d <- v)#r).
Proof.
  intros OK H D S A r Lr. destruct (peq r d) as [->|NE].
  - rewrite (ro_def _ _ _ _ _ OK _ _ _ _ H S Lr) by (rewrite D; cbn; auto). rewrite !Regmap.gss. auto.
  - assert (N: ~ In r (idefs i)) by (rewrite D; cbn; intuition).
    destruct (ro_keep _ _ _ _ _ OK _ _ _ _ H S Lr N) as [K1 K2].
    rewrite K1, Regmap.gso, Regmap.gso; auto.
    + apply A. eapply (ro_succ _ _ _ _ _ OK); eauto.
    + apply K2. rewrite D; cbn; auto.
Qed.

Lemma step_simulation S1 t S2:
  step ge S1 t S2 -> forall S1', match_states S1 S1' ->
  exists S2', step tge S1' t S2' /\ match_states S2 S2'.
Proof.
  induction 1; intros S1' MS; inv MS;
    try (assert (TC := ro_code _ _ _ _ _ OK _ _ H); cbn in TC).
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
    assert (RA: ros_address tge (ren_ros (nm pc) ros) rs' = ros_address ge ros rs).
    { apply (ros_address_agree ros rs rs' (nm pc) (L pc)); auto. intros ? ->. uses OK H. }
    assert (AA: rs'##(map (nm pc) args) = rs##args).
    { apply (agree_list rs rs' (nm pc) (L pc)); auto. intros. uses OK H. }
    eexists; split.
    + eapply exec_Icall with (fd := tfd); eauto.
      * unfold vf in TF. rewrite RA. eauto.
      * erewrite match_fundef_sig; eauto.
    + unfold vf. rewrite RA, AA. econstructor. constructor; auto. econstructor; eauto.
      intros v. eapply agree_def; eauto; cbn; auto.
  - (* tailcall *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    assert (RA: ros_address tge (ren_ros (nm pc) ros) rs' = ros_address ge ros rs).
    { apply (ros_address_agree ros rs rs' (nm pc) (L pc)); auto. intros ? ->. uses OK H. }
    assert (AA: rs'##(map (nm pc) args) = rs##args).
    { apply (agree_list rs rs' (nm pc) (L pc)); auto. intros. uses OK H. }
    eexists; split.
    + eapply exec_Itailcall with (fd := tfd); eauto.
      * unfold vf in TF. rewrite RA. eauto.
      * erewrite match_fundef_sig; eauto.
      * erewrite ro_stack; eauto.
    + unfold vf. rewrite RA, AA. econstructor; eauto.
  - (* builtin *)
    eexists; split. eapply exec_Ibuiltin; eauto.
    apply (agree_builtin_args ge rs rs' (nm pc)); auto. intros. apply AG. uses OK H.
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
    replace (regmap_optget (option_map (nm pc) or) Vundef rs') with (regmap_optget or Vundef rs).
    constructor; auto.
    destruct or; cbn; auto. symmetry. apply AG. uses OK H.
  - (* internal function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    apply match_fundef_ok in MF. destruct tfd; try contradiction.
    destruct MF as (nm & nw & L & OK).
    eexists; split. eapply exec_function_internal; eauto. erewrite ro_sig; eauto. erewrite ro_stack; eauto.
    rewrite (ro_entry _ _ _ _ _ OK), (ro_params _ _ _ _ _ OK).
    econstructor; eauto. intros r Lr. rewrite (ro_init _ _ _ _ _ OK r Lr). auto.
  - (* external function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    apply match_fundef_ok in MF. destruct tfd; try contradiction. subst.
    eexists; split. eapply exec_function_external; eauto.
    constructor; auto.
  - (* return *)
    inv STK. inv H1.
    eexists; split. eapply exec_return; eauto.
    econstructor; eauto.
Qed.

Lemma transf_initial_states q S1:
  initial_state ge q S1 -> exists S2, initial_state tge q S2 /\ match_states S1 S2.
Proof.
  intros H. inv H.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  apply match_fundef_ok in MF. destruct tfd; try contradiction.
  destruct MF as (nm & nw & L & OK).
  eexists; split. rewrite <- (ro_sig _ _ _ _ _ OK). econstructor; eauto.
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

(** With the MMIO functions reserved (UrsaDevice.reserve_mmio), where the
    pass runs. *)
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
