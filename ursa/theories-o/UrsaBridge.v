(** * The bridge: the ghost device and the memory-resident device

    On the same RTL program [tp], the product with the ghost device
    ([vproduct]: the units' state is outside memory) is simulated by the
    product with the memory-resident device ([mproduct mdev_c]: the
    units' state is in the block [ursa_dev_ident]).

    Memory relation: [injp], with the device cells of the target out of
    reach of the source.  [injp] then protects them from the environment
    (outgoing calls) and from the program itself.  The device writes them,
    so the incoming convention [cc_dev] relates the final memories by
    [injp_acc_mod], which is [injp_acc] except on the device cells. *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Events.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import LanguageInterface.
Require Import CKLR.
Require Import Inject.
Require Import InjectFootprint.
Require Import RTLrel.
Require Import Smallstep.
Require Import KIR.
Require Import HWStub.
Require Import UrsaDevice.
Require Import UrsaMProduct.
Require Import UrsaMDev.
Require Import UrsaMDevRel.
Require Import UrsaMTransp.
Require Import UrsaMStruct.

Local Open Scope Z_scope.

(** ** Storing cells *)

Definition cell_sep (o: Z) (l: list (Z * val)) : Prop :=
  forall o' v', In (o', v') l -> o' + 8 <= o \/ o + 8 <= o'.

Inductive cells_disjoint : list (Z * val) -> Prop :=
  | cd_nil: cells_disjoint nil
  | cd_cons o v l: cell_sep o l -> cells_disjoint l -> cells_disjoint ((o, v) :: l).

Lemma store_cells_other m b l m' b' ofs:
  store_cells m b l = Some m' ->
  (b' <> b \/ cell_sep ofs l) ->
  Mem.load Many64 m' b' ofs = Mem.load Many64 m b' ofs.
Proof.
  revert m. induction l as [|[o v] l IH]; intros m S SEP; cbn in S.
  - inv S. auto.
  - destruct Mem.store as [m1|] eqn:S1; [|discriminate].
    rewrite (IH m1 S).
    + eapply Mem.load_store_other; eauto. destruct SEP as [N|SEP]; [left; auto|].
      right. cbn. destruct (SEP o v) as [A|A]; [left; auto|lia|lia].
    + destruct SEP as [N|SEP]; [left; auto|right]. intros o' v' IN. apply (SEP o' v'). right; auto.
Qed.

Lemma store_cells_same m b l m' o v:
  store_cells m b l = Some m' -> cells_disjoint l -> In (o, v) l ->
  Mem.load Many64 m' b o = Some v.
Proof.
  revert m. induction l as [|[o1 v1] l IH]; intros m S D IN; cbn in S; [contradiction|].
  destruct Mem.store as [m1|] eqn:S1; [|discriminate]. inv D.
  destruct IN as [E|IN].
  - inv E. rewrite (store_cells_other _ _ _ _ _ _ S) by (right; auto).
    erewrite Mem.load_store_same by eauto. destruct v; reflexivity.
  - eapply IH; eauto.
Qed.

Lemma store_cells_exists m b l:
  (forall o v, In (o, v) l -> Mem.valid_access m Many64 b o Writable) ->
  exists m', store_cells m b l = Some m'.
Proof.
  revert m. induction l as [|[o v] l IH]; intros m VA; cbn.
  - eauto.
  - destruct (Mem.valid_access_store m Many64 b o v) as (m1 & S1); [apply (VA o v); left; auto|].
    rewrite S1. apply IH. intros o' v' IN.
    eapply Mem.store_valid_access_1; eauto. apply (VA o' v'). right; auto.
Qed.

Lemma store_cells_perm m b l m' b' ofs k p:
  store_cells m b l = Some m' -> (Mem.perm m b' ofs k p <-> Mem.perm m' b' ofs k p).
Proof.
  revert m. induction l as [|[o v] l IH]; intros m S; cbn in S.
  - inv S. tauto.
  - destruct Mem.store as [m1|] eqn:S1; [|discriminate]. rewrite <- (IH m1 S).
    split; intros; [eapply Mem.perm_store_1 | eapply Mem.perm_store_2]; eauto.
Qed.

Lemma store_cells_valid_block m b l m' b':
  store_cells m b l = Some m' -> (Mem.valid_block m b' <-> Mem.valid_block m' b').
Proof.
  intros S. unfold Mem.valid_block. rewrite (store_cells_support _ _ _ _ S). tauto.
Qed.

Lemma store_cells_ro_unchanged m b l m':
  store_cells m b l = Some m' -> Mem.ro_unchanged m m'.
Proof.
  revert m. induction l as [|[o v] l IH]; intros m S; cbn in S.
  - inv S. red. auto.
  - destruct Mem.store as [m1|] eqn:S1; [|discriminate].
    eapply Mem.ro_unchanged_trans.
    + eapply Mem.ro_unchanged_store; eauto.
    + eauto.
    + rewrite (Mem.support_store _ _ _ _ _ _ S1). apply Mem.sup_include_refl.
    + intros b' ofs p VB P. eapply Mem.perm_store_2; eauto.
Qed.

Lemma store_cells_unchanged_on (P: block -> Z -> Prop) m b l m':
  store_cells m b l = Some m' ->
  (forall o v i, In (o, v) l -> o <= i < o + 8 -> ~ P b i) ->
  Mem.unchanged_on P m m'.
Proof.
  revert m. induction l as [|[o v] l IH]; intros m S NP; cbn in S.
  - inv S. apply Mem.unchanged_on_refl.
  - destruct Mem.store as [m1|] eqn:S1; [|discriminate].
    eapply Mem.unchanged_on_trans.
    + eapply Mem.store_unchanged_on; eauto. intros i R. eapply (NP o v i); [left; auto|exact R].
    + eapply IH; eauto. intros o' v' i IN R. eapply NP; [right; eauto|eauto].
Qed.

Lemma store_cells_outside_inject f m1 m2 b l m2':
  Mem.inject f m1 m2 ->
  (forall o v b' delta ofs', In (o, v) l -> f b' = Some (b, delta) ->
     Mem.perm m1 b' ofs' Cur Readable -> o <= ofs' + delta < o + 8 -> False) ->
  store_cells m2 b l = Some m2' ->
  Mem.inject f m1 m2'.
Proof.
  revert m2. induction l as [|[o v] l IH]; intros m2 INJ OUT S; cbn in S.
  - inv S. auto.
  - destruct Mem.store as [m3|] eqn:S1; [|discriminate].
    eapply IH; [| |exact S].
    + eapply Mem.store_outside_inject; eauto. intros. eapply (OUT o v); eauto. left; auto.
    + intros o0 v0 b' delta ofs' IN F P R. eapply (OUT o0 v0); eauto. right; exact IN.
Qed.

(** *** The cells of a unit *)

Lemma regs_upto_nat_nodup n: list_norepet (regs_upto_nat n).
Proof.
  induction n as [|n IH]; [constructor|].
  change (regs_upto_nat (Datatypes.S n)) with (regs_upto_nat n ++ Pos.of_nat (Datatypes.S n) :: nil).
  apply list_norepet_app. split; auto. split. repeat constructor. auto.
  intros x y X Y E. destruct Y as [Y|Y]; [|destruct Y]. subst.
  apply regs_upto_nat_spec in X.
  assert (Pos.to_nat (Pos.of_nat (Datatypes.S n)) = Datatypes.S n) by (apply Nat2Pos.id; lia).
  lia.
Qed.

Lemma regs_upto_nodup mr: list_norepet (regs_upto mr).
Proof. apply regs_upto_nat_nodup. Qed.

Lemma reg_cells_disjoint o (rs: regset) l:
  list_norepet l ->
  cells_disjoint (List.map (fun r => (reg_cell o r, rs # r)) l).
Proof.
  induction 1 as [|r l NI ND IH]; cbn; constructor; auto.
  intros o' v' IN. apply in_map_iff in IN. destruct IN as (r' & E & IN). inv E.
  unfold reg_cell, cell. assert (r <> r') by (intro; subst; contradiction).
  assert (Zpos r <> Zpos r') by congruence. lia.
Qed.

Ltac sep_tac R :=
  let o' := fresh "o'" in let v' := fresh "v'" in let IN := fresh "IN" in let E := fresh "E" in
  intros o' v' IN;
  repeat (destruct IN as [E|IN]; [inv E; unfold cell; lia|]);
  apply R in IN; unfold cell in *; lia.

Lemma unit_cells_disjoint o f x: cells_disjoint (unit_cells o f x).
Proof.
  unfold unit_cells.
  assert (R: forall o' v', In (o', v') (List.map (fun r => (reg_cell o r, x.(vu_regs) # r))
                                                 (regs_upto (max_reg_function f))) ->
             o' >= cell o 4).
  { intros o' v' IN. apply in_map_iff in IN. destruct IN as (r & E & _). inv E.
    unfold reg_cell, cell. lia. }
  constructor; [sep_tac R|].
  constructor; [sep_tac R|].
  constructor; [sep_tac R|].
  constructor; [sep_tac R|].
  apply reg_cells_disjoint. apply regs_upto_nodup.
Qed.

Lemma unit_cells_range o f x o' v':
  In (o', v') (unit_cells o f x) -> o <= o' /\ o' + 8 <= o + unit_size f.
Proof.
  unfold unit_cells, unit_size. intros [E|[E|[E|[E|IN]]]]; try (inv E; unfold cell; lia).
  apply in_map_iff in IN. destruct IN as (r & E & IN). inv E.
  apply regs_upto_spec in IN. unfold reg_cell, cell, Ple in *. lia.
Qed.

(** A unit stored back is decoded as itself, if its fields fit. *)
Definition unit_fits (f: function) (x: vunit) : Prop :=
  0 <= x.(vu_status) < Int64.modulus /\ 0 <= x.(vu_cmd) < Int64.modulus /\
  Zpos x.(vu_pc) < Int64.modulus /\
  (forall r, Plt (max_reg_function f) r -> x.(vu_regs) # r = Vundef).

Lemma unit_in_store m bd o f x m':
  store_cells m bd (unit_cells o f x) = Some m' -> unit_fits f x ->
  unit_in m' bd o f x.
Proof.
  intros S (F1 & F2 & F3 & F4).
  pose proof (unit_cells_disjoint o f x) as D.
  constructor; auto; try (eapply store_cells_same; eauto; unfold unit_cells; cbn; tauto).
  intros r L. eapply store_cells_same; eauto. unfold unit_cells. right; right; right; right.
  apply in_map_iff. exists r. split; auto. apply regs_upto_spec; auto.
Qed.

Lemma unit_in_fits m bd o f x: unit_in m bd o f x -> unit_fits f x.
Proof. intros [A B C D E F G I J]. unfold unit_fits. split; [lia|split; [lia|split; [lia|auto]]]. Qed.

Lemma unit_in_other m bd o f x m' l:
  unit_in m bd o f x ->
  store_cells m bd l = Some m' ->
  (forall o' v', In (o', v') l -> o' + 8 <= o \/ o + unit_size f <= o') ->
  unit_in m' bd o f x.
Proof.
  intros [A B C D E F G I J] S SEP.
  assert (L: forall k, 0 <= k -> cell o k + 8 <= o + unit_size f ->
             Mem.load Many64 m' bd (cell o k) = Mem.load Many64 m bd (cell o k)).
  { intros k K1 K2. eapply store_cells_other; eauto. right. intros o' v' IN.
    destruct (SEP o' v' IN); unfold cell in *; lia. }
  unfold unit_size in L.
  constructor; auto.
  - rewrite L by (unfold cell; lia). auto.
  - rewrite L by (unfold cell; lia). auto.
  - rewrite L by (unfold cell; lia). auto.
  - rewrite L by (unfold cell; lia). auto.
  - intros r R. unfold reg_cell. rewrite L. apply I; auto. lia.
    unfold cell, Ple in *. lia.
Qed.

Lemma unit_in_valid_access m bd o f x o' v':
  unit_in m bd o f x ->
  Mem.range_perm m bd o (o + unit_size f) Cur Writable ->
  In (o', v') (unit_cells o f x) ->
  Mem.valid_access m Many64 bd o' Writable.
Proof.
  intros U RP IN. pose proof (unit_cells_range _ _ _ _ _ IN) as [R1 R2].
  assert (A4: (4 | o)).
  { destruct U as [A _ _ _ _ _ _ _ _]. apply Mem.load_valid_access in A. destruct A as [_ A].
    change (align_chunk Many64) with 4 in A. unfold cell in A.
    replace (o + 8 * 0) with o in A by lia. auto. }
  assert (K: exists k, o' = o + 8 * k).
  { unfold unit_cells in IN.
    destruct IN as [E|[E|[E|[E|IN]]]]; try (inv E; unfold cell; eexists; reflexivity).
    apply in_map_iff in IN. destruct IN as (r & E & _). inv E. unfold reg_cell, cell.
    eexists; reflexivity. }
  destruct K as (k & ->).
  assert (AL: (align_chunk Many64 | o + 8 * k)).
  { change (align_chunk Many64) with 4. apply Z.divide_add_r; auto. exists (2 * k). lia. }
  split; auto. intros i Ri. apply RP. change (size_chunk Many64) with 8 in Ri. lia.
Qed.

(** ** [injp] accessibility, except on some target locations *)

Inductive injp_acc_mod (P: block -> Z -> Prop) : relation injp_world :=
  injp_acc_mod_intro f m1 m2 Hm f' m1' m2' Hm':
    Mem.ro_unchanged m1 m1' -> Mem.ro_unchanged m2 m2' ->
    injp_max_perm_decrease m1 m1' ->
    injp_max_perm_decrease m2 m2' ->
    Mem.unchanged_on (loc_unmapped f) m1 m1' ->
    Mem.unchanged_on (fun b ofs => loc_out_of_reach f m1 b ofs /\ ~ P b ofs) m2 m2' ->
    inject_incr f f' ->
    inject_separated f f' m1 m2 ->
    injp_acc_mod P (injpw f m1 m2 Hm) (injpw f' m1' m2' Hm').

Lemma injp_acc_mod_of_acc P w w': injp_acc w w' -> injp_acc_mod P w w'.
Proof.
  intros A. inv A. constructor; auto.
  eapply Mem.unchanged_on_implies; eauto. intros b ofs [X _] _. auto.
Qed.

Lemma injp_acc_mod_trans P w1 w2 w3:
  injp_acc_mod P w1 w2 -> injp_acc_mod P w2 w3 -> injp_acc_mod P w1 w3.
Proof.
  intros H12 H23.
  destruct H12 as [f m1 m2 Hm f' m1' m2' Hm' Hr1 Hr2 Hp1 Hp2 H1 H2 Hf Hs].
  inversion H23 as [? ? ? ? f'' m1'' m2'' Hm'' Hr1' Hr2' Hp1' Hp2' H1' H2' Hf' Hs']; subst.
  constructor.
  - red. intros. eapply Hr1; eauto. eapply Hr1'; eauto.
    inversion H1. apply unchanged_on_support; eauto.
    intros. intro. eapply H3; eauto.
  - red. intros. eapply Hr2; eauto. eapply Hr2'; eauto.
    inversion H2. apply unchanged_on_support; eauto.
    intros. intro. eapply H3; eauto.
  - intros b ofs p Hb ?.
    eapply Hp1, Hp1'; eauto using Mem.valid_block_unchanged_on.
  - intros b ofs p Hb ?.
    eapply Hp2, Hp2'; eauto using Mem.valid_block_unchanged_on.
  - eapply mem_unchanged_on_trans_implies_valid; eauto.
    unfold loc_unmapped.
    intros b1 _ Hb Hb1.
    destruct (f' b1) as [[b2 delta] | ] eqn:Hb'; eauto.
    edestruct Hs; eauto. contradiction.
  - eapply mem_unchanged_on_trans_implies_valid; eauto.
    intros b2 ofs2 [Hptr2 NP] Hb2. split; auto.
    intros b1 delta Hb' Hperm.
    destruct (f b1) as [[xb2 xdelta] | ] eqn:Hb.
    + assert (xb2 = b2 /\ xdelta = delta) as [? ?]
        by (eapply Hf in Hb; split; congruence); subst.
      eapply Hptr2; eauto.
      eapply Hp1; eauto. eapply Mem.valid_block_inject_1; eauto.
    + edestruct Hs; eauto.
  - eapply inject_incr_trans; eauto.
  - intros b1 b2 delta Hb Hb''.
    destruct (f' b1) as [[xb2 xdelta] | ] eqn:Hb'.
    + assert (xb2 = b2 /\ xdelta = delta) as [? ?]
        by (eapply Hf' in Hb'; split; congruence); subst.
      eapply Hs; eauto.
    + edestruct Hs'; eauto.
      intuition eauto using Mem.valid_block_unchanged_on.
Qed.

Lemma injp_acc_mod_stbls P w w' se1 se2:
  injp_acc_mod P w w' -> match_stbls injp w se1 se2 -> match_stbls injp w' se1 se2.
Proof.
  intros Hw' Hse.
  destruct Hse as [f m1 m2 se1 se2 Hse Hnb1 Hnb2]. inv Hw'.
  constructor.
  - eapply Genv.match_stbls_incr; eauto.
    intros b1 b2 delta Hb Hb'. specialize (H11 b1 b2 delta Hb Hb').
    unfold Mem.valid_block in H11. split; inv H11; eauto.
  - apply Mem.unchanged_on_support in H7. eauto.
  - apply Mem.unchanged_on_support in H8. eauto.
Qed.

(** A target-only store into [P]. *)
Lemma injp_acc_mod_store_cells P f m1 m2 Hm b l m2' Hm':
  store_cells m2 b l = Some m2' ->
  (forall o v i, In (o, v) l -> o <= i < o + 8 -> P b i) ->
  injp_acc_mod P (injpw f m1 m2 Hm) (injpw f m1 m2' Hm').
Proof.
  intros S IN. constructor.
  - red. auto.
  - eapply store_cells_ro_unchanged; eauto.
  - red. auto.
  - intros b' ofs p VB PM. apply (store_cells_perm _ _ _ _ b' ofs Max p S). auto.
  - apply Mem.unchanged_on_refl.
  - eapply store_cells_unchanged_on; eauto. intros o v i I R [_ NP]. apply NP. eauto.
  - apply inject_incr_refl.
  - red. congruence.
Qed.
