(** Arguments and results of a function (RISC-V, 64 bits): each is in one location, and
    the locations of the arguments are distinct. *)

Require Import Coqlib AST Locations Conventions LanguageInterface.

(** The locations that [loc_arguments_rec] can still use. *)

Inductive arg_loc_from (ir fr ofs: Z) : rpair loc -> Prop :=
  | arg_loc_int i r: ir <= i -> list_nth_z int_param_regs i = Some r -> arg_loc_from ir fr ofs (One (R r))
  | arg_loc_float i r: fr <= i -> list_nth_z float_param_regs i = Some r -> arg_loc_from ir fr ofs (One (R r))
  | arg_loc_extra i r: ir <= i -> list_nth_z float_extra_param_regs i = Some r -> arg_loc_from ir fr ofs (One (R r))
  | arg_loc_stack o ty: ofs <= o -> arg_loc_from ir fr ofs (One (S Outgoing o ty)).

Lemma arg_loc_from_weaken ir fr ofs ir' fr' ofs' p:
  arg_loc_from ir' fr' ofs' p -> ir <= ir' -> fr <= fr' -> ofs <= ofs' -> arg_loc_from ir fr ofs p.
Proof.
  intros A B C D. inv A.
  - eapply arg_loc_int; [|eauto]; lia.
  - eapply arg_loc_float; [|eauto]; lia.
  - eapply arg_loc_extra; [|eauto]; lia.
  - apply arg_loc_stack; lia.
Qed.

Lemma loc_arguments_rec_from tyl: forall fixed ir fr ofs p,
  In p (loc_arguments_rec tyl fixed ir fr ofs) -> arg_loc_from ir fr ofs p.
Proof.
  assert (AL: forall ofs ty, ofs <= align ofs (typesize ty)) by (intros; apply align_le; apply typesize_pos).
  induction tyl as [|ty tyl IH]; intros until p; [simpl; tauto|].
  assert (INT: In p (int_arg ir fr ofs ty (loc_arguments_rec tyl (fixed - 1))) -> arg_loc_from ir fr ofs p).
  { unfold int_arg. replace Archi.ptr64 with true by reflexivity.
    destruct (list_nth_z int_param_regs ir) as [r|] eqn:N; (intros [<- | I]).
    - apply arg_loc_int with ir; [lia | auto].
    - eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..].
    - apply arg_loc_stack; auto.
    - pose proof (AL ofs ty). eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..]. }
  assert (FLT: forall va, In p (float_arg va ir fr ofs ty (loc_arguments_rec tyl (fixed - 1))) -> arg_loc_from ir fr ofs p).
  { intros va. unfold float_arg. replace Archi.ptr64 with true by reflexivity.
    cbn [negb andb]. rewrite andb_false_r.
    destruct (list_nth_z (if va then nil else float_param_regs) fr) as [r|] eqn:N.
    - destruct va; [discriminate|]. intros [<- | I].
      + apply arg_loc_float with fr; [lia | auto].
      + eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..].
    - destruct (list_nth_z float_extra_param_regs ir) as [r|] eqn:X; (intros [<- | I]).
      + apply arg_loc_extra with ir; [lia | auto].
      + eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..].
      + apply arg_loc_stack; auto.
      + pose proof (AL ofs ty). eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..]. }
  simpl loc_arguments_rec. replace Archi.ptr64 with true by reflexivity.
  destruct ty; first [exact INT | apply FLT].
Qed.

Lemma loc_arguments_always_one sg p:
  In p (loc_arguments sg) ->
  exists l, p = One l.
Proof.
  unfold loc_arguments. intros I. apply loc_arguments_rec_from in I. inv I; eauto.
Qed.

Lemma loc_result_always_one sg:
  exists r, loc_result sg = One r.
Proof.
  unfold loc_result. replace Archi.ptr64 with true by reflexivity.
  destruct proj_sig_res as [ | | | | | ]; eauto.
Qed.

(** An argument register has one index. *)

Lemma list_nth_z_index {A} (l: list A):
  list_norepet l -> forall i j x, list_nth_z l i = Some x -> list_nth_z l j = Some x -> i = j.
Proof.
  induction 1 as [|a l NI ND IH]; simpl; intros i j x I J; [discriminate|].
  destruct (zeq i 0), (zeq j 0); subst; auto.
  - inv I. apply list_nth_z_in in J. contradiction.
  - inv J. apply list_nth_z_in in I. contradiction.
  - pose proof (IH _ _ _ I J). lia.
Qed.

Lemma int_param_regs_norepet: list_norepet int_param_regs.
Proof. unfold int_param_regs. repeat constructor; simpl; intuition discriminate. Qed.

Lemma float_param_regs_norepet: list_norepet float_param_regs.
Proof. unfold float_param_regs. repeat constructor; simpl; intuition discriminate. Qed.

Lemma float_extra_param_regs_norepet: list_norepet float_extra_param_regs.
Proof. unfold float_extra_param_regs. repeat constructor; simpl; intuition discriminate. Qed.

Lemma param_regs_disjoint i j r:
  list_nth_z int_param_regs i = Some r -> list_nth_z float_param_regs j = Some r -> False.
Proof.
  intros I J. apply list_nth_z_in in I. apply list_nth_z_in in J.
  simpl in I, J. intuition congruence.
Qed.

Lemma int_extra_disjoint i j r:
  list_nth_z int_param_regs i = Some r -> list_nth_z float_extra_param_regs j = Some r -> False.
Proof.
  intros I J. apply list_nth_z_in in I. apply list_nth_z_in in J.
  simpl in I, J. intuition congruence.
Qed.

Lemma float_extra_disjoint i j r:
  list_nth_z float_param_regs i = Some r -> list_nth_z float_extra_param_regs j = Some r -> False.
Proof.
  intros I J. apply list_nth_z_in in I. apply list_nth_z_in in J.
  simpl in I, J. intuition congruence.
Qed.

Lemma loc_arguments_norepet sg:
  list_norepet (loc_arguments sg).
Proof.
  unfold loc_arguments.
  cut (forall tyl fixed ir fr ofs, list_norepet (loc_arguments_rec tyl fixed ir fr ofs)); [auto|].
  induction tyl as [|ty tyl IH]; intros; [constructor|].
  pose proof (typesize_pos ty) as TP.
  assert (INT: list_norepet (int_arg ir fr ofs ty (loc_arguments_rec tyl (fixed - 1)))).
  { unfold int_arg. replace Archi.ptr64 with true by reflexivity.
    destruct (list_nth_z int_param_regs ir) as [r|] eqn:N;
      constructor; auto; intros I; apply loc_arguments_rec_from in I; inv I; try lia.
    - match goal with M: list_nth_z _ ?i = Some r, K: ir + 1 <= ?i |- _ =>
        pose proof (list_nth_z_index _ int_param_regs_norepet _ _ _ N M); lia end.
    - eapply param_regs_disjoint; eauto.
    - eapply int_extra_disjoint; eauto. }
  assert (FLT: forall va, list_norepet (float_arg va ir fr ofs ty (loc_arguments_rec tyl (fixed - 1)))).
  { intros va. unfold float_arg. replace Archi.ptr64 with true by reflexivity.
    cbn [negb andb]. rewrite andb_false_r.
    destruct (list_nth_z (if va then nil else float_param_regs) fr) as [r|] eqn:N.
    - destruct va; [discriminate|].
      constructor; auto. intros I. apply loc_arguments_rec_from in I. inv I.
      + eapply param_regs_disjoint; eauto.
      + match goal with M: list_nth_z _ ?i = Some r, K: fr + 1 <= ?i |- _ =>
          pose proof (list_nth_z_index _ float_param_regs_norepet _ _ _ N M); lia end.
      + eapply float_extra_disjoint; eauto.
    - destruct (list_nth_z float_extra_param_regs ir) as [r|] eqn:X;
        constructor; auto; intros I; apply loc_arguments_rec_from in I; inv I; try lia.
      + eapply int_extra_disjoint; eauto.
      + eapply float_extra_disjoint; eauto.
      + match goal with M: list_nth_z _ ?i = Some r, K: ir + 1 <= ?i |- _ =>
          pose proof (list_nth_z_index _ float_extra_param_regs_norepet _ _ _ X M); lia end. }
  simpl loc_arguments_rec. replace Archi.ptr64 with true by reflexivity.
  destruct ty; first [exact INT | apply FLT].
Qed.

(** After [unfold loc_arguments]: the locations of the arguments of a given
    signature compute (there is one variant of the ABI, for 64 bits). *)
Ltac loc_arguments_abi := unfold fixed_arguments; change Archi.ptr64 with true; cbv iota.
