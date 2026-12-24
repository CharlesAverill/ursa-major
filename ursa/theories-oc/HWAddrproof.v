(** * Correctness of address hoisting ([HWAddr]) *)

Require Import Coqlib Maps Errors AST Linking Integers.
Require Import Values Memory Globalenvs Events LanguageInterface Smallstep.
Require Import Op Registers RTL.
Require Import HWAddr UrsaDevice.
Require Import HWArch HWArchaddr.

(** For both instances: with [mem], loads and stores addressed through
    the stack pointer or a symbol are rewritten too (HWFast's memory
    ports). *)
Section MEM.

Variable mem: bool.

Local Notation hoist := (HWAddr.hoist mem).
Local Notation hoist_addr := HWAddr.hoist_addr.
Local Notation uses_sp := (HWAddr.uses_sp mem).
Local Notation globals_used := (HWAddr.globals_used mem).
Local Notation make_plan := (HWAddr.make_plan mem).
Local Notation build := (HWAddr.build mem).
Local Notation transf_function := (HWAddr.transf_function mem).
Local Notation transf_fundef := (HWAddr.transf_fundef mem).

Definition match_fundef (ctx: program) (f tf: fundef) : Prop :=
  tf = f \/ tf = transf_fundef f.

Definition match_prog (p tp: program) :=
  match_program match_fundef eq p tp.

Lemma transf_program_match is_hw p tp:
  transf_program_gen mem is_hw p = OK tp -> match_prog p tp.
Proof.
  intros T. eapply match_transform_partial_program2; eauto; cbn; intros.
  - inv H. destruct (is_hw i); [right|left]; auto.
  - inv H. auto.
Qed.

(** ** The prologue *)

Lemma place_lt its: forall n exit c p, Plt p n -> (place its n exit c)!p = c!p.
Proof.
  induction its as [|[r op] rest IH]; cbn; intros n exit c p L; auto.
  rewrite PTree.gso by (intros ->; extlia). apply IH. extlia.
Qed.

Section VALUES.

Variable se: Genv.symtbl.

(** The value an item computes. *)
Definition ival (sp: val) (op: operation) : val :=
  match op with
  | Oaddr_stack o => Val.offset_ptr sp o
  | Oaddr_global s o => Genv.symbol_address se s o
  | _ => Vundef
  end.

Fixpoint set_its (sp: val) (its: list (reg * operation)) (rs: regset) : regset :=
  match its with
  | nil => rs
  | (r, op) :: rest => set_its sp rest (rs#r <- (ival sp op))
  end.

Lemma set_its_other sp its: forall rs r, ~ In r (map fst its) -> (set_its sp its rs)#r = rs#r.
Proof.
  induction its as [|[r' op] rest IH]; cbn; intros rs r N; auto.
  rewrite IH by tauto. apply Regmap.gso. intros ->. tauto.
Qed.

Lemma set_its_in sp its: forall rs r op,
  list_norepet (map fst its) -> In (r, op) its -> (set_its sp its rs)#r = ival sp op.
Proof.
  induction its as [|[r' op'] rest IH]; cbn; intros rs r op NR I; [contradiction|].
  inv NR. destruct I as [E|I].
  - inv E. rewrite set_its_other by auto. try apply Regmap.gss.
  - apply IH; auto.
Qed.

End VALUES.

Definition item_op (op: operation) : Prop :=
  match op with
  | Oaddr_stack _ | Oaddr_global _ _ => True
  | _ => False
  end.

Lemma items_ops pl: forall r op, In (r, op) (items pl) -> item_op op.
Proof.
  unfold items. intros r op I. apply in_app_or in I. destruct I as [I|I].
  - destruct (p_sp pl); cbn in I; [|contradiction]. destruct I as [E|[]]. inv E. cbn. auto.
  - apply in_map_iff in I. destruct I as ([s r'] & E & _). inv E. cbn. auto.
Qed.

(** ** The function relation *)

Record tr_ok (f tf: function) (pl: plan) : Prop := {
  to_sig: tf.(fn_sig) = f.(fn_sig);
  to_params: tf.(fn_params) = f.(fn_params);
  to_stack: tf.(fn_stacksize) = f.(fn_stacksize);
  to_code: forall pc i, f.(fn_code)!pc = Some i -> tf.(fn_code)!pc = Some (hoist pl i);
  to_fresh: forall r, In r (item_regs pl) -> Plt (max_reg_function f) r;
  to_norepet: list_norepet (item_regs pl);
  to_entry:
    (items pl = nil /\ tf.(fn_entrypoint) = f.(fn_entrypoint)) \/
    (exists n, items pl <> nil /\ tf.(fn_entrypoint) = n /\
       forall p, Ple n p -> tf.(fn_code)!p = (place (items pl) n f.(fn_entrypoint) (PTree.empty _))!p
                            \/ Plt p n)
}.

Lemma tr_ok_id f: tr_ok f f empty_plan.
Proof.
  constructor; auto.
  - intros pc i H. rewrite H. f_equal. destruct i; cbn; auto.
    + destruct o; auto; try match goal with a: addressing |- _ => destruct a; auto end; destruct l; auto.
    + destruct mem; auto. destruct a; auto; destruct l; auto.
    + destruct mem; auto. destruct a; auto; destruct l; auto.
  - unfold item_regs, items. cbn. tauto.
  - constructor.
Qed.

Lemma place_ge its: forall n exit c p, Ple n p ->
  (place its n exit c)!p = (place its n exit (PTree.empty _))!p \/ c!p = (place its n exit c)!p.
Proof.
  induction its as [|[r op] rest IH]; cbn; intros n exit c p L.
  - right. auto.
  - destruct (peq p n) as [->|NE].
    + rewrite !PTree.gss. auto.
    + rewrite !PTree.gso by auto. apply IH. extlia.
Qed.

Lemma place_agree its: forall n exit c1 c2,
  (forall p, Ple n p -> c1!p = c2!p) ->
  forall p, Ple n p -> (place its n exit c1)!p = (place its n exit c2)!p.
Proof.
  induction its as [|[r op] rest IH]; cbn; intros n exit c1 c2 A p L; auto.
  destruct (peq p n) as [->|NE]; [rewrite !PTree.gss; auto|].
  rewrite !PTree.gso by auto. apply IH; auto.
  - intros q Lq. apply A. extlia.
  - extlia.
Qed.

Lemma tr_ok_build f pl:
  plan_ok f pl = true -> tr_ok f (build f pl) pl.
Proof.
  intros OK. unfold plan_ok in OK. apply andb_true_iff in OK as [F N].
  constructor; auto.
  - intros pc i H. cbn. rewrite place_lt.
    + rewrite PTree.gmap1, H. auto.
    + apply max_pc_function_sound in H. extlia.
  - intros r I. rewrite forallb_forall in F. apply F in I. apply Pos.ltb_lt in I. auto.
  - destruct (list_norepet_dec peq (item_regs pl)); [auto|discriminate].
  - cbn. destruct (items pl) as [|it its] eqn:IT; [left; auto|right].
    exists (Pos.succ (max_pc_function f)). split; [congruence|]. split; auto.
    intros p L. left. rewrite <- IT. apply place_agree; auto.
    intros q Lq. rewrite PTree.gmap1, PTree.gempty.
    destruct (fn_code f)!q eqn:G; auto. apply max_pc_function_sound in G. extlia.
Qed.

Lemma tr_ok_transf f: exists pl, tr_ok f (transf_function f) pl.
Proof.
  unfold transf_function. destruct (items (make_plan f)) eqn:IT.
  - exists empty_plan. apply tr_ok_id.
  - destruct (plan_ok f (make_plan f)) eqn:OK.
    + exists (make_plan f). apply tr_ok_build; auto.
    + exists empty_plan. apply tr_ok_id.
Qed.

Lemma match_fundef_ok ctx fd tfd:
  match_fundef ctx fd tfd ->
  match fd, tfd with
  | Internal f, Internal tf => exists pl, tr_ok f tf pl
  | External ef, External ef' => ef = ef'
  | _, _ => False
  end.
Proof.
  intros [-> | ->].
  - destruct fd; auto. exists empty_plan. apply tr_ok_id.
  - destruct fd; cbn; auto. apply tr_ok_transf.
Qed.

Lemma match_fundef_sig ctx fd tfd: match_fundef ctx fd tfd -> funsig tfd = funsig fd.
Proof.
  intros M. apply match_fundef_ok in M. destruct fd, tfd; try contradiction; cbn; auto.
  - destruct M as [pl OK]. apply (to_sig _ _ _ OK).
  - subst; auto.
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

(** The base registers hold their addresses. *)
Definition bases_hold (pl: plan) (sp: val) (rs: regset) : Prop :=
  forall r op, In (r, op) (items pl) -> rs#r = ival se sp op.

(** The prologue runs from the new entry to the old one. *)
Lemma prologue_run s tf sp m exit its:
  forall n rs,
  (forall r op, In (r, op) its -> item_op op) ->
  its <> nil ->
  (forall p, Ple n p -> tf.(fn_code)!p = (place its n exit (PTree.empty _))!p \/ Plt p n) ->
  star step tge (State s tf sp n rs m) E0 (State s tf sp exit (set_its se sp its rs) m).
Proof.
  induction its as [|[r op] rest IH]; intros n rs OPS NE C; [congruence|].
  assert (OP: item_op op) by (eapply OPS; left; eauto).
  assert (G: tf.(fn_code)!n = Some (Iop op nil r (match rest with nil => exit | _ => Pos.succ n end))).
  { destruct (C n (Pos.le_refl _)) as [E|L]; [|extlia]. rewrite E. cbn. apply PTree.gss. }
  assert (EV: eval_operation tge sp op nil m = Some (ival se sp op)).
  { destruct op; try contradiction; try match goal with a: addressing |- _ => destruct a; try contradiction end; reflexivity. }
  eapply star_left. eapply exec_Iop; eauto. 2: traceEq.
  destruct rest as [|it rest'].
  - cbn. apply star_refl.
  - cbn. apply IH; auto.
    + intros. eapply OPS. right. eauto.
    + congruence.
    + intros p L. destruct (C p ltac:(extlia)) as [E|L']; [|extlia].
      left. rewrite E. cbn. rewrite PTree.gso by (intros ->; extlia). auto.
Qed.

Inductive match_frames: stackframe -> stackframe -> Prop :=
  | match_frames_intro res f tf sp pc rs rs' pl
      (OK: tr_ok f tf pl)
      (RES: Ple res (max_reg_function f))
      (AG: forall r, Ple r (max_reg_function f) -> rs'#r = rs#r)
      (BH: bases_hold pl sp rs')
      (SP: exists b, sp = Vptr b Ptrofs.zero):
      match_frames (Stackframe res f sp pc rs) (Stackframe res tf sp pc rs').

Inductive match_states: state -> state -> Prop :=
  | match_regular stk stk' f tf sp pc rs rs' m pl
      (STK: list_forall2 match_frames stk stk')
      (OK: tr_ok f tf pl)
      (AG: forall r, Ple r (max_reg_function f) -> rs'#r = rs#r)
      (BH: bases_hold pl sp rs')
      (SP: exists b, sp = Vptr b Ptrofs.zero):
      match_states (State stk f sp pc rs m) (State stk' tf sp pc rs' m)
  | match_call stk stk' vf args m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Callstate stk vf args m) (Callstate stk' vf args m)
  | match_return stk stk' v m
      (STK: list_forall2 match_frames stk stk'):
      match_states (Returnstate stk v m) (Returnstate stk' v m).

Lemma agree_args f pc i (rs rs': regset) args:
  f.(fn_code)!pc = Some i -> (forall r, In r args -> In r (instr_uses i)) ->
  (forall r, Ple r (max_reg_function f) -> rs'#r = rs#r) -> rs'##args = rs##args.
Proof.
  intros H U A. induction args as [|a args IH]; cbn; auto.
  rewrite A, IH; auto with coqlib. eapply max_reg_function_use; eauto. apply U. auto with coqlib.
Qed.

Lemma agree_set f tf pl pc i d v (rs rs': regset) sp:
  tr_ok f tf pl -> f.(fn_code)!pc = Some i -> instr_defs i = Some d ->
  (forall r, Ple r (max_reg_function f) -> rs'#r = rs#r) -> bases_hold pl sp rs' ->
  (forall r, Ple r (max_reg_function f) -> (rs'#d <- v)#r = (rs#d <- v)#r) /\
  bases_hold pl sp (rs'#d <- v).
Proof.
  intros OK H D A B. assert (Ld := max_reg_function_def _ _ _ _ H D). split.
  - intros r L. destruct (peq r d) as [->|NE]; [rewrite !Regmap.gss; auto|rewrite !Regmap.gso; auto].
  - intros r op I. rewrite Regmap.gso. apply B; auto.
    intros ->. assert (F := to_fresh _ _ _ OK d). unfold item_regs in F.
    exploit F. apply in_map_iff. exists (d, op); auto. extlia.
Qed.

Lemma hoist_eval f tf pl pc op args d s sp rs rs' m:
  tr_ok f tf pl -> f.(fn_code)!pc = Some (Iop op args d s) ->
  (forall r, Ple r (max_reg_function f) -> rs'#r = rs#r) -> bases_hold pl sp rs' ->
  (exists b, sp = Vptr b Ptrofs.zero) ->
  exists op' args', hoist pl (Iop op args d s) = Iop op' args' d s /\
    eval_operation tge sp op' rs'##args' m = eval_operation ge sp op rs##args m.
Proof.
  intros OK H A B [b ->].
  assert (AA: rs'##args = rs##args) by (eapply agree_args; eauto).
  assert (DEF: hoist pl (Iop op args d s) = Iop op args d s \/
               (exists ofs r, op = Oaddr_stack ofs /\ args = nil /\ p_sp pl = Some r /\
                hoist pl (Iop op args d s) = Iop (Oaddr_plus (to_off (Ptrofs.unsigned ofs))) (r :: nil) d s) \/
               (exists id ofs r, op = Oaddr_global id ofs /\ args = nil /\ gfind id (p_globs pl) = Some r /\
                hoist pl (Iop op args d s) = Iop (Oaddr_plus (to_off (Ptrofs.unsigned ofs))) (r :: nil) d s)).
  { cbn. destruct op; auto; try match goal with a: addressing |- _ => destruct a; auto end; destruct args; auto;
    match goal with
    | |- context [gfind ?i (p_globs pl)] => destruct (gfind i (p_globs pl)) eqn:G; auto; right; right; eauto 10
    | |- context [p_sp pl] => destruct (p_sp pl) eqn:G; auto; right; left; eauto 10
    end. }
  destruct DEF as [E | [(ofs & r & -> & -> & P & E) | (id & ofs & r & -> & -> & G & E)]].
  - exists op, args. split; auto. rewrite AA. reflexivity.
  - exists (Oaddr_plus (to_off (Ptrofs.unsigned ofs))), (r :: nil). split; auto.
    assert (V: rs'#r = Vptr b Ptrofs.zero).
    { rewrite (B r (Oaddr_stack Ptrofs.zero)). reflexivity.
      unfold items. rewrite P. cbn. auto. }
    cbn [map]. rewrite V, eval_oaddr_plus. cbn. rewrite ?Ptrofs.add_zero_l. auto.
  - exists (Oaddr_plus (to_off (Ptrofs.unsigned ofs))), (r :: nil). split; auto.
    assert (IN: In (r, Oaddr_global id Ptrofs.zero) (items pl)).
    { unfold items. apply in_or_app. right. apply in_map_iff. exists (id, r). split; auto.
      clear - G. induction (p_globs pl) as [|[s' r'] l IH]; cbn in G; [discriminate|].
      cbn. destruct (peq id s'); [inv G; subst; left; auto | right; auto]. }
    cbn [map]. rewrite (B _ _ IN). cbn [ival]. unfold Genv.symbol_address at 1.
    destruct (Genv.find_symbol se id) eqn:F.
    + rewrite eval_oaddr_plus. cbn. unfold Genv.symbol_address. unfold ge. cbn. rewrite F. auto.
    + rewrite eval_oaddr_plus_undef. cbn. unfold Genv.symbol_address. unfold ge. cbn. rewrite F. auto.
Qed.

(** Loads and stores (rewritten only with [mem]) *)

Lemma hoist_load pl ch a args d s:
  hoist pl (Iload ch a args d s) = Iload ch a args d s \/
  exists a' args', hoist_addr pl a args = Some (a', args') /\ hoist pl (Iload ch a args d s) = Iload ch a' args' d s.
Proof.
  cbn. destruct mem; auto. destruct (hoist_addr pl a args) as [[a' args']|] eqn:H; eauto.
Qed.

Lemma hoist_store pl ch a args src s:
  hoist pl (Istore ch a args src s) = Istore ch a args src s \/
  exists a' args', hoist_addr pl a args = Some (a', args') /\ hoist pl (Istore ch a args src s) = Istore ch a' args' src s.
Proof.
  cbn. destruct mem; auto. destruct (hoist_addr pl a args) as [[a' args']|] eqn:H; eauto.
Qed.

Lemma gfind_items pl id r:
  gfind id (p_globs pl) = Some r -> In (r, Oaddr_global id Ptrofs.zero) (items pl).
Proof.
  intros G. unfold items. apply in_or_app. right. apply in_map_iff. exists (id, r). split; auto.
  clear - G. induction (p_globs pl) as [|[s' r'] l IH]; cbn in G; [discriminate|].
  cbn. destruct (peq id s'); [inv G; subst; left; auto | right; auto].
Qed.

Lemma hoist_addr_eval pl a args a' args' b (rs rs': regset):
  hoist_addr pl a args = Some (a', args') -> bases_hold pl (Vptr b Ptrofs.zero) rs' ->
  eval_addressing tge (Vptr b Ptrofs.zero) a' rs'##args' = eval_addressing ge (Vptr b Ptrofs.zero) a rs##args.
Proof.
  intros H B. assert (P64: Archi.ptr64 = true) by reflexivity.
  unfold hoist_addr in H. destruct a; try discriminate; destruct args; try discriminate;
  match type of H with
  | match gfind ?i _ with _ => _ end = _ =>
      destruct (gfind i (p_globs pl)) as [r|] eqn:G; inv H; cbn [map];
      rewrite (B _ _ (gfind_items _ _ _ G)); cbn [ival]; unfold Genv.symbol_address at 1;
      destruct (Genv.find_symbol se i) eqn:F;
      [rewrite eval_aplus | rewrite eval_aplus_undef];
      unfold eval_addressing, ge; rewrite ?P64; cbn; rewrite ?P64; unfold Genv.symbol_address; rewrite F; auto
  | _ =>
      destruct (p_sp pl) as [r|] eqn:P; inv H;
      assert (V: rs'#r = Vptr b Ptrofs.zero)
        by (rewrite (B r (Oaddr_stack Ptrofs.zero)); [reflexivity | unfold items; rewrite P; cbn; auto]);
      cbn [map]; rewrite V, eval_aplus; unfold eval_addressing; rewrite ?P64; cbn; rewrite ?P64, ?Ptrofs.add_zero_l; auto
  end.
Qed.

Ltac uses H := intros; eapply max_reg_function_use; [eexact H|cbn;
  repeat match goal with |- context [match ?x with inl _ => _ | inr _ => _ end] => destruct x end;
  cbn; auto with coqlib].

Lemma ros_agree f pc i ros (rs rs': regset):
  f.(fn_code)!pc = Some i -> (forall r, ros = inl r -> In r (instr_uses i)) ->
  (forall r, Ple r (max_reg_function f) -> rs'#r = rs#r) ->
  ros_address tge ros rs' = ros_address ge ros rs.
Proof.
  intros H U A. destruct ros; cbn; auto. rewrite A; auto.
  eapply max_reg_function_use; eauto.
Qed.

Lemma step_simulation S1 t S2:
  step ge S1 t S2 -> forall S1', match_states S1 S1' ->
  exists S2', plus step tge S1' t S2' /\ match_states S2 S2'.
Proof.
  induction 1; intros S1' MS; inv MS;
    try (assert (TC := to_code _ _ _ OK _ _ H);
         lazymatch type of H with
         | _ = Some (Iop _ _ _ _) => idtac
         | _ = Some (Iload _ _ _ _ _) => idtac
         | _ = Some (Istore _ _ _ _ _) => idtac
         | _ => cbn in TC end).
  - (* nop *)
    eexists; split. apply plus_one. eapply exec_Inop; eauto.
    econstructor; eauto.
  - (* op *)
    destruct (hoist_eval _ _ _ _ _ _ _ _ _ rs rs' m OK H AG BH SP) as (op' & args' & E & EV).
    rewrite E in TC.
    edestruct agree_set as [A2 B2]; eauto. reflexivity.
    eexists; split. apply plus_one. eapply exec_Iop; eauto. rewrite EV. eauto.
    econstructor; eauto.
  - (* load *)
    edestruct agree_set as [A2 B2]; eauto. reflexivity.
    destruct (hoist_load pl chunk addr args dst pc') as [E | (a' & args' & HA & E)]; rewrite E in TC.
    + assert (AA: rs'##args = rs##args) by (eapply agree_args; [eexact H | intros ? ?; cbn; auto with coqlib | exact AG]).
      eexists; split. apply plus_one. eapply exec_Iload; eauto.
      rewrite AA. eauto.
      econstructor; eauto.
    + destruct SP as [b ->].
      eexists; split. apply plus_one. eapply exec_Iload; eauto.
      erewrite hoist_addr_eval; eauto.
      econstructor; eauto.
  - (* store *)
    destruct (hoist_store pl chunk addr args src pc') as [E | (a' & args' & HA & E)]; rewrite E in TC.
    + assert (AA: rs'##args = rs##args) by (eapply agree_args; [eexact H | intros ? ?; cbn; auto with coqlib | exact AG]).
      eexists; split. apply plus_one. eapply exec_Istore; eauto.
      rewrite AA. eauto.
      rewrite AG; eauto. eapply max_reg_function_use; eauto. cbn. auto.
      econstructor; eauto.
    + pose proof SP as [b ->].
      eexists; split. apply plus_one. eapply exec_Istore; eauto.
      erewrite hoist_addr_eval; eauto.
      rewrite AG; eauto. eapply max_reg_function_use; eauto. cbn. auto.
      econstructor; eauto.
  - (* call *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    assert (RA: ros_address tge ros rs' = ros_address ge ros rs).
    { eapply ros_agree; [eexact H | intros ? ->; cbn; auto | exact AG]. }
    assert (AA: rs'##args = rs##args) by (eapply agree_args; [eexact H | intros ? ?; cbn; destruct ros; auto with coqlib | exact AG]).
    eexists; split.
    + apply plus_one. eapply exec_Icall with (fd := tfd); eauto.
      * unfold vf in TF. rewrite RA. eauto.
      * erewrite match_fundef_sig; eauto.
    + unfold vf. rewrite RA, AA. econstructor. constructor; auto. econstructor; eauto.
      try (eapply max_reg_function_def; eauto; reflexivity).
  - (* tailcall *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    assert (RA: ros_address tge ros rs' = ros_address ge ros rs).
    { eapply ros_agree; [eexact H | intros ? ->; cbn; auto | exact AG]. }
    assert (AA: rs'##args = rs##args) by (eapply agree_args; [eexact H | intros ? ?; cbn; destruct ros; auto with coqlib | exact AG]).
    eexists; split.
    + apply plus_one. eapply exec_Itailcall with (fd := tfd); eauto.
      * unfold vf in TF. rewrite RA. eauto.
      * erewrite match_fundef_sig; eauto.
      * erewrite to_stack; eauto.
    + unfold vf. rewrite RA, AA. econstructor; eauto.
  - (* builtin *)
    assert (BA: forall a, In a args -> forall r, In r (params_of_builtin_arg a) -> Ple r (max_reg_function f)).
    { intros a Ia r Ir. eapply max_reg_function_use; eauto. cbn.
      unfold params_of_builtin_args. clear - Ia Ir. induction args; cbn in *; [contradiction|].
      apply in_or_app. destruct Ia as [->|Ia]; auto. }
    assert (EA: eval_builtin_args tge (fun r => rs'#r) sp m args vargs).
    { clear - H0 AG BA. induction H0; constructor.
      - assert (A: forall r, In r (params_of_builtin_arg a1) -> rs'#r = rs#r)
          by (intros; apply AG; eapply BA; eauto with coqlib).
        clear - H A. induction H; cbn in *; try (econstructor; eauto; fail).
        + rewrite <- A by auto. constructor.
        + econstructor; [apply IHeval_builtin_arg1 | apply IHeval_builtin_arg2];
            intros; apply A; apply in_or_app; auto.
        + econstructor; [apply IHeval_builtin_arg1 | apply IHeval_builtin_arg2];
            intros; apply A; apply in_or_app; auto.
      - apply IHlist_forall2. intros a' Ia' r' Ir'. eapply BA; [right; exact Ia' | exact Ir']. }
    eexists; split. apply plus_one. eapply exec_Ibuiltin; eauto.
    destruct res; cbn.
    + edestruct agree_set as [A2 B2]; eauto. reflexivity. econstructor; eauto.
    + econstructor; eauto.
    + econstructor; eauto.
  - (* cond *)
    assert (AA: rs'##args = rs##args) by (eapply agree_args; [eexact H | intros ? ?; cbn; auto with coqlib | exact AG]).
    eexists; split. apply plus_one. eapply exec_Icond; eauto. rewrite AA; eauto.
    econstructor; eauto.
  - (* jumptable *)
    eexists; split. apply plus_one. eapply exec_Ijumptable; eauto.
    rewrite AG; eauto. eapply max_reg_function_use; eauto. cbn. auto.
    econstructor; eauto.
  - (* return *)
    eexists; split. apply plus_one. eapply exec_Ireturn; eauto. erewrite to_stack; eauto.
    replace (regmap_optget or Vundef rs') with (regmap_optget or Vundef rs).
    constructor; auto.
    destruct or; cbn; auto. symmetry. apply AG. eapply max_reg_function_use; eauto. cbn. auto.
  - (* internal function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    apply match_fundef_ok in MF. destruct tfd; try contradiction.
    destruct MF as (pl & OK).
    set (rs0 := init_regs args (fn_params f)).
    assert (IR: forall r, Ple r (max_reg_function f) ->
                (set_its se (Vptr stk Ptrofs.zero) (items pl) (init_regs args (fn_params f0)))#r = rs0#r).
    { intros r L. rewrite set_its_other. rewrite (to_params _ _ _ OK). auto.
      intros I. assert (F := to_fresh _ _ _ OK r I). extlia. }
    assert (BH: bases_hold pl (Vptr stk Ptrofs.zero)
                  (set_its se (Vptr stk Ptrofs.zero) (items pl) (init_regs args (fn_params f0)))).
    { intros r op I. apply set_its_in; auto. apply (to_norepet _ _ _ OK). }
    destruct (to_entry _ _ _ OK) as [[NIL EN] | (n & NN & EN & C)].
    + eexists; split.
      * apply plus_one. eapply exec_function_internal; eauto. erewrite to_sig; eauto. erewrite to_stack; eauto.
      * rewrite EN. econstructor; eauto.
        -- intros r L. rewrite (to_params _ _ _ OK). auto.
        -- intros r op I. rewrite NIL in I. contradiction.
    + eexists; split.
      * eapply plus_left. eapply exec_function_internal; eauto. erewrite to_sig; eauto. erewrite to_stack; eauto.
        rewrite EN. eapply prologue_run; eauto.
        -- apply items_ops.
        -- traceEq.
      * econstructor; eauto.
  - (* external function *)
    edestruct functions_translated as (c & tfd & TF & MF); eauto.
    apply match_fundef_ok in MF. destruct tfd; try contradiction. subst.
    eexists; split. apply plus_one. eapply exec_function_external; eauto.
    constructor; auto.
  - (* return *)
    inv STK. inv H1.
    eexists; split. apply plus_one. eapply exec_return; eauto.
    econstructor; eauto.
    + intros r L. destruct (peq r res) as [->|NE]; [rewrite !Regmap.gss; auto|rewrite !Regmap.gso; auto].
    + intros r op I. rewrite Regmap.gso. apply BH; auto.
      intros ->. assert (F := to_fresh _ _ _ OK res). unfold item_regs in F.
      exploit F. apply in_map_iff. exists (res, op); auto. extlia.
Qed.

Lemma transf_initial_states q S1:
  initial_state ge q S1 -> exists S2, initial_state tge q S2 /\ match_states S1 S2.
Proof.
  intros H. inv H.
  edestruct functions_translated as (c & tfd & TF & MF); eauto.
  apply match_fundef_ok in MF. destruct tfd; try contradiction.
  destruct MF as (pl & OK).
  eexists; split. rewrite <- (to_sig _ _ _ OK). econstructor; eauto.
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
  fsim eapply forward_simulation_plus; cbn in *; intros; subst.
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
  fsim eapply forward_simulation_plus; cbn in *; intros; subst.
  - eapply (Genv.is_internal_match_id MATCH); eauto. intros. eapply is_internal_preserved; eauto.
  - eauto using transf_initial_states.
  - eauto using transf_final_states.
  - match goal with H: _ /\ ~ _ |- _ => destruct H as [X NM] end.
    edestruct transf_external; eauto.
    exists tt, q1. intuition subst; eauto.
  - eauto using step_simulation.
Qed.

End MEM.
