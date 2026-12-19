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
Require Import CallconvAlgebra.
Require Import ValueAnalysis.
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

Context (R: cklr) (H: int -> option function) (lay: int -> Z).

Let D := mdev_c H lay.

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

Lemma dev_ready_rel w se1 se2 m1 m2:
  match_stbls R w se1 se2 -> match_mem R w m1 m2 ->
  dev_ready H lay se1 m1 -> dev_ready H lay se2 m2.
Proof.
  intros MS M (bd & S1 & RD). apply match_stbls_proj in MS.
  edestruct symbol_inject as (bd2 & F & S2); eauto.
  exists bd2. split; auto. intros u fn Hu.
  destruct (RD u fn Hu) as ((x & U & XS & XC & XP) & RP).
  edestruct rel_unit_in as (x2 & U2 & X); eauto.
  split.
  - exists x2. destruct X as [A B C _ _]. split; auto. split; [congruence|split; congruence].
  - intros ofs Hofs. specialize (RP ofs Hofs).
    assert (P: ptr_inject (mi R w) (bd, ofs) (bd2, ofs + 0)) by (constructor; auto).
    rewrite Z.add_0_r in P.
    pose proof (cklr_perm R w m1 m2 M (bd, ofs) (bd2, ofs) P Cur Writable) as Q.
    apply Q. auto.
Qed.

Lemma cc_c_reset_transparent: reset_transparent (cc_c R) D D.
Proof.
  intros w se1 se2 q1 q2 q1' Hse Hq Rs. inv Rs.
  exists q2, w. split; [|split; [auto|split; [auto|intros r1 r2 Hr; exact Hr]]].
  constructor. inv Hq. eapply dev_ready_rel; eauto.
Qed.

End CKLR.

(** ** Device steps only store *)

Lemma ro_acc_store_cells m b l m':
  store_cells m b l = Some m' -> ro_acc m m'.
Proof.
  revert m. induction l as [|[o v] l IH]; intros m S; cbn in S.
  - inv S. apply ro_acc_refl.
  - destruct Mem.store as [m1|] eqn:S1; [|discriminate].
    eapply ro_acc_trans. eapply ro_acc_store; eauto. eauto.
Qed.

Section INV.

Context (H: int -> option function) (lay: int -> Z).
Let D := mdev_c H lay.

Lemma dtick_ro_acc se u i m m': dtick H lay se u i m m' -> ro_acc m m'.
Proof. intros T. inv T. eapply ro_acc_store_cells; eauto. Qed.

Lemma dwrite_ro_acc se u i v m m': dwrite H lay se u i v m m' -> ro_acc m m'.
Proof. intros T. inv T. eapply ro_acc_store_cells; eauto. Qed.

Lemma ro_transparent: transparent ro D D.
Proof.
  constructor.
  - intros w se1 se2 q1 q2 Hse Hq. destruct Hse, Hq. tauto.
  - intros [ge m] se1 se2 q1 q2 m1' Hse Hq _ T. destruct Hse as [HS], Hq as [HQ]. cbn in *.
    subst. inv T. inv HQ. match goal with HT: dtick _ _ _ _ _ _ _ |- _ => pose proof (dtick_ro_acc _ _ _ _ _ HT) as A end.
    exists m1', (row se1 m1'). split; [econstructor; eauto|].
    split; [constructor; auto|].
    split.
    + constructor. constructor. eapply ro_acc_sound; eauto.
    + intros r1 r2 Hr. destruct Hr as [HR]. inv HR. constructor. constructor.
      eapply ro_acc_trans; eauto.
  - intros [ge m] se1 se2 q1 q2 r1 Hse Hq _ A. destruct Hse as [HS], Hq as [HQ]. cbn in *.
    inv HQ. exists r1. split; auto. constructor. inv A.
    + constructor. apply ro_acc_refl.
    + constructor. eapply dwrite_ro_acc; eauto.
Qed.

Lemma wt_c_transparent: transparent wt_c D D.
Proof.
  constructor.
  - intros w se1 se2 q1 q2 Hse Hq. destruct Hse, Hq. tauto.
  - intros [se sg] se1 se2 q1 q2 m1' Hse Hq _ T. destruct Hse, Hq. cbn in *.
    exists m1', (se, sg). split; auto. split; [constructor; auto|].
    split; [|intros r1 r2 Hr; exact Hr].
    constructor. destruct q1; cbn in *. auto.
  - intros [se sg] se1 se2 q1 q2 r1 Hse Hq _ A. destruct Hse, Hq. cbn in *.
    destruct H1 as [Hsg _]. exists r1. split; auto. constructor.
    inv A; cbn in *; subst.
    + apply Val.ensure_has_type.
    + constructor.
Qed.

Lemma ro_reset_transparent: reset_transparent ro D D.
Proof.
  intros w se1 se2 q1 q2 q1' Hse Hq Rs. destruct Hse as [HS], Hq as [HQ].
  exists q1', w. inv Rs. split; [constructor; auto|].
  split; [constructor; auto|]. split; [constructor; auto|]. intros r1 r2 Hr; exact Hr.
Qed.

Lemma wt_c_reset_transparent: reset_transparent wt_c D D.
Proof.
  intros w se1 se2 q1 q2 q1' Hse Hq Rs. destruct Hse as [HS], Hq as [HQ].
  exists q1', w. inv Rs. split; [constructor; auto|].
  split; [constructor; auto|]. split; [constructor; auto|]. intros r1 r2 Hr; exact Hr.
Qed.

End INV.

(** ** Composition *)

Section COMPOSE.

Context {liA1 liA2 liA3 liB1 liB2 liB3: language_interface}.
Context (cc12: callconv liA1 liA2) (cc23: callconv liA2 liA3).
Context (D1: mdevice liA1 liB1) (D2: mdevice liA2 liB2) (D3: mdevice liA3 liB3).

Lemma compose_transparent:
  transparent cc12 D1 D2 -> transparent cc23 D2 D3 -> transparent (cc12 @ cc23) D1 D3.
Proof.
  intros T12 T23. constructor.
  - intros [[sem w1] w2] se1 se3 q1 q3 [Hse1 Hse2] (q2 & Hq1 & Hq2).
    rewrite (tr_mmio _ _ _ T12 w1 se1 sem q1 q2); auto.
    eapply tr_mmio; eauto.
  - intros [[sem w1] w2] se1 se3 q1 q3 m1' [Hse1 Hse2] (q2 & Hq1 & Hq2) M T.
    assert (M2: md_mmio D2 sem q2) by (eapply (tr_mmio _ _ _ T12); eauto).
    edestruct (tr_tick _ _ _ T12) as (m2' & w1' & T2 & Hse1' & Hq1' & S1); eauto.
    edestruct (tr_tick _ _ _ T23) as (m3' & w2' & T3 & Hse2' & Hq2' & S2); eauto.
    exists m3', (sem, w1', w2'). split; auto. split; [split; auto|].
    split; [eexists; split; eauto|].
    intros r1 r3 (r2 & Hr1 & Hr2). exists r2. split; [apply S1 | apply S2]; auto.
  - intros [[sem w1] w2] se1 se3 q1 q3 r1 [Hse1 Hse2] (q2 & Hq1 & Hq2) M A.
    assert (M2: md_mmio D2 sem q2) by (eapply (tr_mmio _ _ _ T12); eauto).
    edestruct (tr_answer _ _ _ T12) as (r2 & A2 & Hr1); eauto.
    edestruct (tr_answer _ _ _ T23) as (r3 & A3 & Hr2); eauto.
    exists r3. split; auto. exists r2. auto.
Qed.

Lemma compose_reset_transparent (cb12: callconv liB1 liB2) (cb23: callconv liB2 liB3):
  reset_transparent cb12 D1 D2 -> reset_transparent cb23 D2 D3 -> reset_transparent (cb12 @ cb23) D1 D3.
Proof.
  intros T12 T23 [[sem w1] w2] se1 se3 q1 q3 q1' [Hse1 Hse2] (q2 & Hq1 & Hq2) Rs.
  edestruct T12 as (q2' & w1' & R2 & Hse1' & Hq1' & S1); eauto.
  edestruct T23 as (q3' & w2' & R3 & Hse2' & Hq2' & S2); eauto.
  exists q3', (sem, w1', w2'). split; auto. split; [split; auto|].
  split; [eexists; split; eauto|].
  intros r1 r3 (r2 & Hr1 & Hr2). exists r2. split; [apply S1 | apply S2]; auto.
Qed.

End COMPOSE.
