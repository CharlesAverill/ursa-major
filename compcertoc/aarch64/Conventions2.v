(** Arguments and results of a function (AArch64): each is in one location, and
    the locations of the arguments are distinct. *)

Require Import Coqlib AST Locations Conventions LanguageInterface.

(** The locations that [loc_arguments_rec] can still use. *)

Inductive arg_loc_from (ir fr ofs: Z) : rpair loc -> Prop :=
  | arg_loc_int i r: ir <= i -> list_nth_z int_param_regs i = Some r -> arg_loc_from ir fr ofs (One (R r))
  | arg_loc_float i r: fr <= i -> list_nth_z float_param_regs i = Some r -> arg_loc_from ir fr ofs (One (R r))
  | arg_loc_stack o ty: ofs <= o -> arg_loc_from ir fr ofs (One (S Outgoing o ty)).

Lemma arg_loc_from_weaken ir fr ofs ir' fr' ofs' p:
  arg_loc_from ir' fr' ofs' p -> ir <= ir' -> fr <= fr' -> ofs <= ofs' -> arg_loc_from ir fr ofs p.
Proof.
  intros A B C D. inv A.
  - eapply arg_loc_int; [|eauto]; lia.
  - eapply arg_loc_float; [|eauto]; lia.
  - apply arg_loc_stack; lia.
Qed.

Lemma loc_arguments_stack_from ir fr tyl: forall ofs p,
  In p (loc_arguments_stack tyl ofs) -> arg_loc_from ir fr ofs p.
Proof.
  induction tyl as [|ty tyl IH]; simpl; intros ofs p; [tauto|]. intros [<- | I].
  - apply arg_loc_stack; lia.
  - eapply arg_loc_from_weaken; [apply IH; eauto | lia..].
Qed.

Lemma loc_arguments_rec_from tyl: forall fixed ir fr ofs p,
  In p (loc_arguments_rec tyl fixed ir fr ofs) -> arg_loc_from ir fr ofs p.
Proof.
  assert (AL: forall ofs ty, ofs <= align ofs (typesize ty)) by (intros; apply align_le; apply typesize_pos).
  assert (AL2: forall ofs, ofs <= align ofs 2) by (intros; apply align_le; lia).
  induction tyl as [|ty tyl IH]; intros until p; [simpl; tauto|].
  simpl loc_arguments_rec. destruct (zle fixed 0).
  { intros I. apply (loc_arguments_stack_from ir fr (ty :: tyl)) in I.
    eapply arg_loc_from_weaken; [exact I | lia | lia | auto]. }
  assert (STK: In p (stack_arg ty ir fr ofs (loc_arguments_rec tyl (fixed - 1))) -> arg_loc_from ir fr ofs p).
  { unfold stack_arg. pose proof (AL ofs ty). pose proof (AL2 ofs). pose proof (typesize_pos ty).
    destruct Archi.abi; simpl; (intros [<- | I]; [apply arg_loc_stack; auto|]);
      (eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..]). }
  assert (INT: In p (int_arg ty ir fr ofs (loc_arguments_rec tyl (fixed - 1))) -> arg_loc_from ir fr ofs p).
  { unfold int_arg. destruct (list_nth_z int_param_regs ir) as [r|] eqn:N; auto. intros [<- | I].
    - apply arg_loc_int with ir; [lia | auto].
    - eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..]. }
  assert (FLT: In p (float_arg ty ir fr ofs (loc_arguments_rec tyl (fixed - 1))) -> arg_loc_from ir fr ofs p).
  { unfold float_arg. destruct (list_nth_z float_param_regs fr) as [r|] eqn:N; auto. intros [<- | I].
    - apply arg_loc_float with fr; [lia | auto].
    - eapply arg_loc_from_weaken; [apply IH in I; exact I | lia..]. }
  destruct ty; auto.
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
  unfold loc_result. destruct proj_sig_res as [ | | | | | ]; eauto.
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

Lemma param_regs_disjoint i j r:
  list_nth_z int_param_regs i = Some r -> list_nth_z float_param_regs j = Some r -> False.
Proof.
  intros I J. apply list_nth_z_in in I. apply list_nth_z_in in J.
  simpl in I, J. intuition congruence.
Qed.

Lemma loc_arguments_stack_norepet tyl: forall ofs, list_norepet (loc_arguments_stack tyl ofs).
Proof.
  induction tyl as [|ty tyl IH]; simpl; constructor; auto.
  intros I. apply (loc_arguments_stack_from 0 0) in I. inv I. lia.
Qed.

Lemma loc_arguments_norepet sg:
  list_norepet (loc_arguments sg).
Proof.
  unfold loc_arguments.
  cut (forall tyl fixed ir fr ofs, list_norepet (loc_arguments_rec tyl fixed ir fr ofs)); [auto|].
  induction tyl as [|ty tyl IH]; intros; [constructor|].
  simpl loc_arguments_rec. destruct (zle fixed 0).
  { apply (loc_arguments_stack_norepet (ty :: tyl)). }
  assert (STK: list_norepet (stack_arg ty ir fr ofs (loc_arguments_rec tyl (fixed - 1)))).
  { unfold stack_arg. pose proof (typesize_pos ty).
    destruct Archi.abi; constructor; auto; intros I; apply loc_arguments_rec_from in I; inv I; lia. }
  assert (INT: list_norepet (int_arg ty ir fr ofs (loc_arguments_rec tyl (fixed - 1)))).
  { unfold int_arg. destruct (list_nth_z int_param_regs ir) as [r|] eqn:N; auto.
    constructor; auto. intros I. apply loc_arguments_rec_from in I. inv I.
    - match goal with M: list_nth_z _ ?i = Some r, K: ir + 1 <= ?i |- _ =>
        pose proof (list_nth_z_index _ int_param_regs_norepet _ _ _ N M); lia end.
    - eapply param_regs_disjoint; eauto. }
  assert (FLT: list_norepet (float_arg ty ir fr ofs (loc_arguments_rec tyl (fixed - 1)))).
  { unfold float_arg. destruct (list_nth_z float_param_regs fr) as [r|] eqn:N; auto.
    constructor; auto. intros I. apply loc_arguments_rec_from in I. inv I.
    - eapply param_regs_disjoint; eauto.
    - match goal with M: list_nth_z _ ?i = Some r, K: fr + 1 <= ?i |- _ =>
        pose proof (list_nth_z_index _ float_param_regs_norepet _ _ _ N M); lia end. }
  destruct ty; auto.
Qed.

(** After [unfold loc_arguments]: one goal for each variant of the ABI, in
    which the locations of the arguments of a given signature compute. *)
Ltac loc_arguments_abi := unfold fixed_arguments; destruct Archi.abi.
