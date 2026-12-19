(** * Transparency of CompCertO's conventions for the memory-resident device

    1. [cc_c R], for any CKLR [R] (C interface).
    2. Invariants ([ro], [wt_c]).
    3. Composition. *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Registers.
Require Import RTL.
Require Import LanguageInterface.
Require Import Invariant.
Require Import CKLR.
Require Import Smallstep.
Require Import KIR.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaMProduct.
Require Import UrsaMDev.
Require Import UrsaMDevRel.

Local Open Scope Z_scope.

(** ** Symbols across [Genv.match_stbls] *)

Lemma symbol_inject f se1 se2 id b1:
  Genv.match_stbls f se1 se2 ->
  Genv.find_symbol se1 id = Some b1 ->
  exists b2, f b1 = Some (b2, 0) /\ Genv.find_symbol se2 id = Some b2.
Proof.
  intros MS FS. unfold Genv.find_symbol in *.
  assert (G: sup_In b1 (Genv.genv_sup se1)) by (eapply Genv.genv_symb_range; eauto).
  destruct (Genv.mge_dom MS b1 G) as (b2 & F).
  exists b2. split; auto. pose proof (Genv.mge_symb MS) as SY. apply (proj1 (SY _ _ _ F id)). auto.
Qed.

Lemma symbol_inject_inv f se1 se2 id b2 v1:
  Genv.match_stbls f se1 se2 ->
  Genv.find_symbol se2 id = Some b2 ->
  Val.inject f v1 (Vptr b2 Ptrofs.zero) ->
  v1 <> Vundef ->
  exists b1, Genv.find_symbol se1 id = Some b1 /\ v1 = Vptr b1 Ptrofs.zero.
Proof.
  intros MS FS INJ DEF. inv INJ; [|congruence].
  unfold Genv.find_symbol in *.
  assert (S1: (Genv.genv_symb se1) ! id = Some b1) by (eapply Genv.mge_symb; eauto).
  exists b1. split; auto.
  assert (G: sup_In b1 (Genv.genv_sup se1)) by (eapply Genv.genv_symb_range; eauto).
  destruct (Genv.mge_dom MS b1 G) as (b3 & FD).
  rewrite FD in H2. inv H2.
  rewrite Ptrofs.add_zero in H3. subst. auto.
Qed.

Lemma symbol_ptr_inject f se1 se2 id b1 v2:
  Genv.match_stbls f se1 se2 ->
  Genv.find_symbol se1 id = Some b1 ->
  Val.inject f (Vptr b1 Ptrofs.zero) v2 ->
  exists b2, Genv.find_symbol se2 id = Some b2 /\ v2 = Vptr b2 Ptrofs.zero /\ f b1 = Some (b2, 0).
Proof.
  intros MS FS INJ. edestruct symbol_inject as (b2 & F & S2); eauto.
  inv INJ. match goal with Hf: f b1 = Some _ |- _ => rewrite F in Hf; inv Hf end.
  eexists. split; [eauto|]. split; [|eauto]. rewrite Ptrofs.add_zero_l. reflexivity.
Qed.

(** ** CKLR conventions *)

Ltac inv_args :=
  repeat match goal with
  | HA: Val.inject_list _ (_ :: _) _ |- _ => inv HA
  | HA: Val.inject_list _ nil _ |- _ => inv HA
  | HV: Val.inject _ (Vint _) _ |- _ => inv HV
  end.

Section CKLR.

Context (R: cklr) (H: int -> option function) (lay: int -> Z) (ulist: list int).

Let D := mdev_c H lay ulist.

Lemma dtick_rel w se1 se2 m1 m2 u i m1':
  match_stbls R w se1 se2 -> match_mem R w m1 m2 ->
  dtick H lay se1 u i m1 m1' ->
  exists m2' w', dtick H lay se2 u i m2 m2' /\ wacc R w w' /\ match_mem R w' m1' m2'.
Proof.
  intros MS M T. apply match_stbls_proj in MS. inv T.
  edestruct symbol_inject as (bd2 & F & S2); eauto.
  edestruct rel_unit_in as (x2 & U2 & X); eauto.
  edestruct vtick_inject as (x2' & T2 & X'); eauto.
  edestruct rel_store_cells as (m2' & w' & S & A & M'); eauto.
  apply unit_cells_inject; eauto.
  exists m2', w'. split; auto. econstructor; eauto.
  rewrite <- vready_inject; eauto.
Qed.

Lemma dread_rel w se1 se2 m1 m2 u i v1:
  match_stbls R w se1 se2 -> match_mem R w m1 m2 ->
  dread H lay se1 u i m1 v1 ->
  exists v2, dread H lay se2 u i m2 v2 /\ Val.inject (mi R w) v1 v2.
Proof.
  intros MS M T. apply match_stbls_proj in MS. inv T.
  edestruct symbol_inject as (bd2 & F & S2); eauto.
  edestruct rel_unit_in as (x2 & U2 & X); eauto.
  exists (vread x2 (Int.unsigned i)). split.
  - econstructor; eauto. intros I. rewrite <- vready_inject; eauto.
  - apply vread_inject; auto.
Qed.

Lemma dwrite_rel w se1 se2 m1 m2 u i v1 v2 m1':
  match_stbls R w se1 se2 -> match_mem R w m1 m2 -> Val.inject (mi R w) v1 v2 ->
  dwrite H lay se1 u i v1 m1 m1' ->
  exists m2' w', dwrite H lay se2 u i v2 m2 m2' /\ wacc R w w' /\ match_mem R w' m1' m2'.
Proof.
  intros MS M V T. apply match_stbls_proj in MS. inv T.
  edestruct symbol_inject as (bd2 & F & S2); eauto.
  edestruct rel_unit_in as (x2 & U2 & X); eauto.
  edestruct vwrite_inject as (x2' & W2 & X'); eauto.
  edestruct rel_store_cells as (m2' & w' & S & A & M'); eauto.
  apply unit_cells_inject; eauto.
  exists m2', w'. split; auto. econstructor; eauto.
Qed.

Lemma cc_c_reply_sub w w':
  wacc R w w' -> reply_sub (cc_c R) w' w.
Proof.
  intros A r1 r2 (w'' & A' & Hr). exists w''. split; auto. etransitivity; eauto.
Qed.

Lemma cc_c_transparent: transparent (cc_c R) D D.
Proof.
  constructor.
  - (* MMIO calls *)
    intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq |- *.
    pose proof (match_stbls_proj _ _ _ _ Hse) as MS.
    inv Hq. split; intros MM; inv MM.
    + edestruct symbol_ptr_inject as (b2 & S2 & E & _); eauto. subst.
      eapply mmio_query_read; eauto.
    + edestruct symbol_ptr_inject as (b2 & S2 & E & _); eauto. subst.
      eapply mmio_query_write; eauto.
    + edestruct symbol_inject_inv as (b1 & S1 & E); eauto. subst.
      eapply mmio_query_read; eauto.
    + edestruct symbol_inject_inv as (b1 & S1 & E); eauto. subst.
      eapply mmio_query_write; eauto.
  - (* clock cycles *)
    intros w se1 se2 q1 q2 m1' Hse Hq _ T. cbn in Hse, Hq, T |- *.
    pose proof (match_stbls_proj _ _ _ _ Hse) as MS.
    inv T. inv Hq.
    edestruct symbol_ptr_inject as (b2 & S2 & E & _); eauto. subst.
    inv_args.
    edestruct dtick_rel as (m2' & w' & T2 & A & M'); eauto.
    exists m2', w'. split; [econstructor; eauto|].
    assert (I: inject_incr (mi R w) (mi R w')) by (apply mi_acc; auto).
    split; [eapply match_stbls_acc; eauto|].
    split; [|apply cc_c_reply_sub; auto].
    unfold setmem_c; cbn. constructor; auto; try discriminate.
    + eapply val_inject_incr; eauto.
  - (* answers *)
    intros w se1 se2 q1 q2 r1 Hse Hq _ A. cbn in Hse, Hq, A |- *.
    pose proof (match_stbls_proj _ _ _ _ Hse) as MS.
    inv A; inv Hq.
    + edestruct symbol_ptr_inject as (b2 & S2 & E & _); eauto. subst.
      inv_args.
      edestruct dread_rel as (v2 & R2 & V); eauto.
      eexists. split. econstructor; eauto.
      exists w. split; [reflexivity|]. constructor; auto. apply ensure_type_inject; auto.
    + edestruct symbol_ptr_inject as (b2 & S2 & E & _); eauto. subst.
      inv_args.
      edestruct dwrite_rel as (m2' & w' & W2 & AC & M'); eauto.
      eexists. split. econstructor; eauto.
      exists w'. split; auto. constructor; auto.
Qed.

End CKLR.
