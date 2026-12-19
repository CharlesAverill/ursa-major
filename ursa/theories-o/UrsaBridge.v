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
Require Import UrsaCompiler.
Require UrsaSplitproof.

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

(** ** Decoding is preserved where memory is unchanged *)

Lemma unit_in_unchanged (P: block -> Z -> Prop) m m' b o f x:
  Mem.unchanged_on P m m' ->
  (forall ofs, o <= ofs < o + unit_size f -> P b ofs) ->
  unit_in m b o f x -> unit_in m' b o f x.
Proof.
  intros UC IN [A B C D E F G I J].
  assert (L: forall k v, 0 <= k -> cell o k + 8 <= o + unit_size f ->
             Mem.load Many64 m b (cell o k) = Some v -> Mem.load Many64 m' b (cell o k) = Some v).
  { intros k v K1 K2 LD. eapply Mem.load_unchanged_on; eauto.
    intros i R. apply IN. change (size_chunk Many64) with 8 in R. unfold cell in *. lia. }
  unfold unit_size in L.
  constructor; auto.
  - apply L; auto; unfold cell; lia.
  - apply L; auto; unfold cell; lia.
  - apply L; auto; unfold cell; lia.
  - apply L; auto; unfold cell; lia.
  - intros r R. unfold reg_cell. apply L. lia. unfold cell, Ple in *. lia. apply I; auto.
Qed.

Lemma unit_in_valid_block m b o f x: unit_in m b o f x -> Mem.valid_block m b.
Proof.
  intros [A _ _ _ _ _ _ _ _]. eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies. eapply Mem.load_valid_access; eauto. constructor.
Qed.

(** ** The ghost device with well-typed reads *)

Section BRIDGE.

Variable tp: RTL.program.
Variable H: int -> option function.
Variable lay: int -> Z.

(** The units' areas are disjoint. *)
Hypothesis LAY_DISJ: forall u u' f f', u <> u' -> H u = Some f -> H u' = Some f' ->
  lay u + unit_size f <= lay u' \/ lay u' + unit_size f' <= lay u.
(** The units' functions fit the hardware ([pc] and register numbers). *)
Hypothesis BOUNDS: forall u f, H u = Some f -> stub_bounds_ok f = true.
(** The MMIO functions are declared in [tp]. *)
Hypothesis MMIO: mmio_decls_ok tp = true.

Inductive vanswer_t (se: Genv.symtbl) : vdev -> c_query -> c_reply -> vdev -> Prop :=
  | vanswer_t_read d k b sg u i m f:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      (Int.unsigned i = kreg_index KRstatus -> vready (d u)) ->
      Val.has_type (vread (d u) (Int.unsigned i)) (xtype_of_kind k) ->
      vanswer_t se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                     (cr (vread (d u) (Int.unsigned i)) m) d
  | vanswer_t_write d k b sg u i v m f x':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      H u = Some f ->
      vwrite f (d u) (Int.unsigned i) v = Some x' ->
      vanswer_t se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                     (cr Vundef m) (vupd d u x').

Definition vproduct_t {liB} (L: semantics li_c liB) : semantics li_c liB :=
  product vdev vinit (vtick_q H) vanswer_t L.

(** ** The device relation *)

Definition in_area (ofs: Z) : Prop :=
  exists u f, H u = Some f /\ lay u <= ofs < lay u + unit_size f.

Definition devrel (se: Genv.symtbl) (f: meminj) (m1 m2: mem) (d: vdev) : Prop :=
  exists bd1 bd2, Genv.find_symbol se ursa_dev_ident = Some bd1 /\ f bd1 = Some (bd2, 0) /\
    forall u fn, H u = Some fn ->
      (exists x, unit_in m2 bd2 (lay u) fn x /\ vunit_inject f (d u) x) /\
      Mem.range_perm m2 bd2 (lay u) (lay u + unit_size fn) Cur Writable /\
      (forall ofs, lay u <= ofs < lay u + unit_size fn -> loc_out_of_reach f m1 bd2 ofs).

Lemma devrel_acc se f m1 m2 Hm f' m1' m2' Hm' d:
  injp_acc (injpw f m1 m2 Hm) (injpw f' m1' m2' Hm') ->
  devrel se f m1 m2 d -> devrel se f' m1' m2' d.
Proof.
  intros A (bd1 & bd2 & S & F & U). inv A.
  exists bd1, bd2. split; auto. split; auto. intros u fn Hu.
  destruct (U u fn Hu) as ((x & UI & X) & RP & OR).
  assert (VB: Mem.valid_block m2 bd2) by (eapply unit_in_valid_block; eauto).
  split; [|split].
  - exists x. split.
    + eapply unit_in_unchanged; eauto.
    + eapply vunit_inject_incr; eauto.
  - intros ofs R.
    match goal with UC: Mem.unchanged_on (loc_out_of_reach f m1) m2 m2' |- _ =>
      apply (proj1 (Mem.unchanged_on_perm _ _ _ UC bd2 ofs Cur Writable (OR ofs R) VB)) end.
    apply RP; auto.
  - intros ofs R b1 delta Fb P.
    destruct (f b1) as [[b2' delta']|] eqn:Fb1.
    + pose proof (H12 _ _ _ Fb1) as E. rewrite Fb in E. injection E as E1 E2. subst b2' delta'.
      eapply (OR ofs R b1 delta Fb1).
      eapply H8; eauto. eapply Mem.valid_block_inject_1; eauto.
    + destruct (H13 _ _ _ Fb1 Fb) as [_ NV]. contradiction.
Qed.

(** ** The incoming convention *)

Record dworld := dw { dw_se: Genv.symtbl; dw_w: injp_world }.

Definition dw_area (w: dworld) (b: block) (ofs: Z) : Prop :=
  match dw_w w with
  | injpw f _ _ _ =>
      exists bd1, Genv.find_symbol (dw_se w) ursa_dev_ident = Some bd1 /\
                  f bd1 = Some (b, 0) /\ in_area ofs
  end.

Definition dw_ready (w: dworld) : Prop :=
  match dw_w w with
  | injpw f m1 m2 _ => devrel (dw_se w) f m1 m2 (fun _ => vreset)
  end.

Program Definition cc_dev : callconv li_c li_c := {|
  ccworld := dworld;
  match_senv w se1 se2 := match_stbls injp (dw_w w) se1 se2 /\ se1 = dw_se w;
  match_query w q1 q2 := cc_c_query injp (dw_w w) q1 q2 /\ dw_ready w;
  match_reply w r1 r2 := exists w', injp_acc_mod (dw_area w) (dw_w w) w' /\ cc_c_reply injp w' r1 r2;
|}.
Next Obligation.
  pose proof (match_stbls_proj injp _ _ _ H0) as MS. eapply Genv.mge_public; eauto.
Qed.
Next Obligation.
  pose proof (match_stbls_proj injp _ _ _ H0) as MS. erewrite <- Genv.valid_for_match; eauto.
Qed.

(** ** Unit steps keep the fields in range *)

Lemma bounds_facts f:
  stub_bounds_ok f = true ->
  Zpos (max_pc_function f) < two_p 62 /\ Zpos (max_reg_function f) < two_p 30 /\
  (forall pc i s, f.(fn_code)!pc = Some i -> In s (successors_instr i) -> Ple s (max_pc_function f)) /\
  Ple f.(fn_entrypoint) (max_pc_function f).
Proof.
  unfold stub_bounds_ok. intros B.
  repeat rewrite andb_true_iff in B. destruct B as [[[B1 B2] B3] B4].
  apply Z.ltb_lt in B1. apply Z.ltb_lt in B2. apply Pos.leb_le in B4.
  split; auto. split; auto. split; auto.
  intros pc i s C IN. rewrite PTree_Properties.for_all_correct in B3.
  specialize (B3 pc i C). cbv beta in B3.
  assert (F: forallb (fun s => Pos.leb s (max_pc_function f)) (successors_instr i) = true).
  { destruct i; auto. destruct b; auto. discriminate. }
  rewrite forallb_forall in F. apply Pos.leb_le. auto.
Qed.

Lemma two_p_62_modulus: two_p 62 < Int64.modulus.
Proof. reflexivity. Qed.

Lemma vtick_fits f m x x':
  stub_bounds_ok f = true -> unit_fits f x -> vtick f m x x' -> unit_fits f x'.
Proof.
  intros B (F1 & F2 & F3 & F4) T.
  destruct (bounds_facts f B) as (P1 & P2 & P3 & P4).
  pose proof two_p_62_modulus as M.
  assert (S: forall pc i s, f.(fn_code)!pc = Some i -> In s (successors_instr i) -> Zpos s < Int64.modulus).
  { intros pc i s C IN. pose proof (P3 pc i s C IN) as Q. unfold Ple in Q. lia. }
  unfold unit_fits; inv T; cbn; unfold st_busy, st_done, st_upcall, cmd_none in *;
    repeat split; auto; try lia.
  all: try (unfold Ple in P4; lia).
  all: try (eapply S; eauto; cbn; auto; fail).
  all: try (destruct b; eapply S; eauto; cbn; auto; fail).
  all: try (eapply S; eauto; cbn; eapply list_nth_z_in; eauto; fail).
  intros r R. rewrite Regmap.gso. auto.
  intros ->. pose proof (max_reg_function_def f (vu_pc x) _ res H1 eq_refl) as Q.
  exact (proj1 (Pos.lt_nle _ _) R Q).
Qed.

Lemma vwrite_fits f x idx v x':
  stub_bounds_ok f = true -> unit_fits f x -> vwrite f x idx v = Some x' -> unit_fits f x'.
Proof.
  intros B (F1 & F2 & F3 & F4) W.
  destruct (bounds_facts f B) as (P1 & P2 & P3 & P4).
  pose proof two_p_62_modulus as M.
  unfold vwrite in W.
  destruct zeq.
  { destruct v; try discriminate. destruct zlt; inv W.
    unfold unit_fits; cbn. pose proof (Int64.unsigned_range i). repeat split; auto; lia. }
  destruct zeq.
  { destruct v; try discriminate. destruct zle; [|discriminate]. destruct zle; inv W.
    unfold unit_fits; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]. split; [lia|split; [lia|split; [|auto]]]. rewrite Z2Pos.id by lia. lia. }
  destruct zlt; [|discriminate]. destruct zle; inv W.
  unfold unit_fits; cbn [vu_status vu_cmd vu_pc vu_ret vu_regs]. split; [lia|split; [lia|split; [lia|]]].
  intros r R. rewrite Regmap.gso. auto. intros ->. unfold Plt in R. assert (A: Zpos (max_reg_function f) < Zpos (Z.to_pos (idx - 16))) by lia. rewrite Z2Pos.id in A by lia. lia.
Qed.

Lemma unit_in_valid_access' m bd o f x y o' v':
  unit_in m bd o f x ->
  Mem.range_perm m bd o (o + unit_size f) Cur Writable ->
  In (o', v') (unit_cells o f y) ->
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

(** ** Storing an updated unit *)

Lemma devrel_store se f m1 m2 (Hm: Mem.inject f m1 m2) d u fn x' x2' bd1 bd2:
  devrel se f m1 m2 d ->
  Genv.find_symbol se ursa_dev_ident = Some bd1 -> f bd1 = Some (bd2, 0) ->
  H u = Some fn -> unit_fits fn x2' -> vunit_inject f x' x2' ->
  exists m2' (Hm': Mem.inject f m1 m2'),
    store_cells m2 bd2 (unit_cells (lay u) fn x2') = Some m2' /\
    devrel se f m1 m2' (vupd d u x') /\
    forall (P: block -> Z -> Prop),
      (forall i, lay u <= i < lay u + unit_size fn -> P bd2 i) ->
      injp_acc_mod P (injpw f m1 m2 Hm) (injpw f m1 m2' Hm').
Proof.
  intros (bd1' & bd2' & S' & F' & U) S F Hu FIT X'.
  rewrite S in S'. injection S' as E1. subst bd1'. rewrite F in F'. injection F' as E2. subst bd2'.
  destruct (U u fn Hu) as ((x & UI & X) & RP & OR).
  destruct (store_cells_exists m2 bd2 (unit_cells (lay u) fn x2')) as (m2' & ST).
  { intros o v IN. eapply unit_in_valid_access'; eauto. }
  assert (INJ: Mem.inject f m1 m2').
  { eapply store_cells_outside_inject; eauto.
    intros o v b' delta ofs' IN Fb PM R.
    pose proof (unit_cells_range _ _ _ _ _ IN) as [R1 R2].
    eapply (OR (ofs' + delta)); [lia|exact Fb|].
    replace (ofs' + delta - delta) with ofs' by lia.
    eapply Mem.perm_cur_max. eapply Mem.perm_implies; eauto. constructor. }
  exists m2', INJ. split; auto. split.
  - exists bd1, bd2. split; auto. split; auto. intros u' fn' Hu'.
    destruct (U u' fn' Hu') as ((y & UY & Y) & RP' & OR').
    split; [|split].
    + destruct (Int.eq_dec u' u) as [->|NE].
      * rewrite Hu in Hu'. inv Hu'. exists x2'. split.
        -- eapply unit_in_store; eauto.
        -- unfold vupd. destruct Int.eq_dec; [auto|congruence].
      * exists y. split.
        -- eapply unit_in_other; eauto. intros o' v' IN.
           pose proof (unit_cells_range _ _ _ _ _ IN) as [R1 R2].
           destruct (LAY_DISJ u u' fn fn') as [D|D]; auto; lia.
        -- unfold vupd. destruct Int.eq_dec; [congruence|auto].
    + intros ofs R. apply (store_cells_perm _ _ _ _ bd2 ofs Cur Writable ST). auto.
    + auto.
  - intros P INP. eapply injp_acc_mod_store_cells; eauto.
    intros o v i IN R. pose proof (unit_cells_range _ _ _ _ _ IN) as [R1 R2]. apply INP. lia.
Qed.

(** ** RTL facts *)

Lemma tp_mmio_read_sig se b k name sg:
  Genv.find_symbol se (mmio_read_ident k) = Some b ->
  Genv.find_funct (Genv.globalenv se tp) (Vptr b Ptrofs.zero) = Some (External (EF_external name sg)) ->
  sg = mmio_read_sig k.
Proof.
  intros S F. rewrite Genv.find_funct_find_funct_ptr in F. apply Genv.find_funct_ptr_iff in F.
  rewrite Genv.find_def_spec in F. erewrite Genv.find_invert_symbol in F by eauto.
  destruct (UrsaSplitproof.mmio_declared_spec tp k MMIO) as [D _]. rewrite D in F. inv F. auto.
Qed.

Lemma tp_mmio_write_sig se b k name sg:
  Genv.find_symbol se (mmio_write_ident k) = Some b ->
  Genv.find_funct (Genv.globalenv se tp) (Vptr b Ptrofs.zero) = Some (External (EF_external name sg)) ->
  sg = mmio_write_sig k.
Proof.
  intros S F. rewrite Genv.find_funct_find_funct_ptr in F. apply Genv.find_funct_ptr_iff in F.
  rewrite Genv.find_def_spec in F. erewrite Genv.find_invert_symbol in F by eauto.
  destruct (UrsaSplitproof.mmio_declared_spec tp k MMIO) as [_ D]. rewrite D in F. inv F. auto.
Qed.

Lemma find_funct_rel w se1 se2 vf1 vf2 fd:
  match_stbls injp w se1 se2 -> Val.inject (mi injp w) vf1 vf2 ->
  Genv.find_funct (Genv.globalenv se1 tp) vf1 = Some fd ->
  Genv.find_funct (Genv.globalenv se2 tp) vf2 = Some fd.
Proof.
  intros MS V F.
  assert (G: RTLrel.genv_match tp injp w (Genv.globalenv se1 tp) (Genv.globalenv se2 tp)).
  { exact (@rel_push_rintro _ _ _ _ (fun se => Genv.globalenv se tp) (fun se => Genv.globalenv se tp)
             (match_stbls injp w) se1 se2 MS). }
  exact (RTLrel.find_funct_inject tp injp w _ _ _ _ fd (conj G V) F).
Qed.

Lemma stack_incr f f' stk1 stk2:
  inject_incr f f' -> list_rel (stackframe_inject f) stk1 stk2 -> list_rel (stackframe_inject f') stk1 stk2.
Proof.
  intros I L. induction L; constructor; auto. eapply stackframe_inject_incr; eauto.
Qed.

Lemma state_rel_world w s1 s2:
  state_rel injp w s1 s2 ->
  exists f m1 m2 Hm, w = injpw f m1 m2 Hm /\
    match s1, s2 with
    | State _ _ _ _ _ a, State _ _ _ _ _ b
    | Callstate _ _ _ a, Callstate _ _ _ b
    | Returnstate _ _ a, Returnstate _ _ b => a = m1 /\ b = m2
    | _, _ => False
    end.
Proof.
  intros R. inv R;
  match goal with M: match_mem injp w _ _ |- _ => inv M end; eauto 10.
Qed.

Lemma rtl_external_nostep se s q t s':
  RTL.at_external (Genv.globalenv se tp) s q -> ~ RTL.step (Genv.globalenv se tp) s t s'.
Proof.
  intros A ST. inv A. inv ST; try congruence.
  match goal with F1: Genv.find_funct _ _ = Some (External (EF_external _ _)),
                  F2: Genv.find_funct _ _ = Some (External ?ef) |- _ =>
    rewrite F1 in F2; inv F2 end.
  contradiction.
Qed.


(** ** The simulation invariant *)

Definition set_mem (s: RTL.state) (m: mem) : RTL.state :=
  match s with Callstate stk vf args _ => Callstate stk vf args m | _ => s end.

Definition cur_st (s: RTL.state) (mo: option mem) : RTL.state :=
  match mo with None => s | Some m => set_mem s m end.

Definition devrel_w (se: Genv.symtbl) (w: injp_world) (d: vdev) : Prop :=
  match w with injpw f m1 m2 _ => devrel se f m1 m2 d end.

Inductive bmatch (se: Genv.symtbl) (wB: dworld) : RTL.state * vdev -> RTL.state * option mem -> Prop :=
  | bmatch_intro s1 d s2 mo w:
      dw_ready wB ->
      injp_acc_mod (dw_area wB) (dw_w wB) w ->
      state_rel injp w s1 (cur_st s2 mo) ->
      devrel_w se w d ->
      (mo <> None ->
         (exists q1, RTL.at_external (Genv.globalenv se tp) s1 q1 /\ mmio_query se q1) /\
         (exists stk vf args m, s2 = Callstate stk vf args m)) ->
      bmatch se wB (s1, d) (s2, mo).

Lemma injp_acc_mod_refl P w: injp_acc_mod P w w.
Proof. apply injp_acc_mod_of_acc. reflexivity. Qed.

Lemma injp_acc_incr f m1 m2 Hm f' m1' m2' Hm':
  injp_acc (injpw f m1 m2 Hm) (injpw f' m1' m2' Hm') -> inject_incr f f'.
Proof. intros A. inv A. auto. Qed.

Lemma injp_acc_mod_incr P f m1 m2 Hm f' m1' m2' Hm':
  injp_acc_mod P (injpw f m1 m2 Hm) (injpw f' m1' m2' Hm') -> inject_incr f f'.
Proof. intros A. inv A. auto. Qed.

Lemma devrel_ext se f m1 m2 d d':
  (forall u, d u = d' u) -> devrel se f m1 m2 d -> devrel se f m1 m2 d'.
Proof.
  intros E (bd1 & bd2 & S & F & U). exists bd1, bd2. split; auto. split; auto.
  intros u fn Hu. rewrite <- E. auto.
Qed.

Lemma call_rel_inv w stk1 vf1 a1 m1 s2:
  state_rel injp w (Callstate stk1 vf1 a1 m1) s2 ->
  exists f m2 Hm stk2 vf2 a2, w = injpw f m1 m2 Hm /\ s2 = Callstate stk2 vf2 a2 m2 /\
    list_rel (stackframe_inject f) stk1 stk2 /\ Val.inject f vf1 vf2 /\ Val.inject_list f a1 a2.
Proof.
  intros R. inv R. match goal with M: match_mem injp w _ _ |- _ => inv M end.
  do 6 eexists. split; [reflexivity|]. split; [reflexivity|]. auto.
Qed.

Lemma ret_rel_inv w stk1 v1 m1 s2:
  state_rel injp w (Returnstate stk1 v1 m1) s2 ->
  exists f m2 Hm stk2 v2, w = injpw f m1 m2 Hm /\ s2 = Returnstate stk2 v2 m2 /\
    list_rel (stackframe_inject f) stk1 stk2 /\ Val.inject f v1 v2.
Proof.
  intros R. inv R. match goal with M: match_mem injp w _ _ |- _ => inv M end.
  do 5 eexists. split; [reflexivity|]. split; [reflexivity|]. auto.
Qed.

Lemma call_rel f m1 m2 Hm stk1 stk2 vf1 vf2 a1 a2:
  list_rel (stackframe_inject f) stk1 stk2 -> Val.inject f vf1 vf2 -> Val.inject_list f a1 a2 ->
  state_rel injp (injpw f m1 m2 Hm) (Callstate stk1 vf1 a1 m1) (Callstate stk2 vf2 a2 m2).
Proof. intros. apply Callstate_rel; auto. constructor. Qed.

Lemma ret_rel f m1 m2 Hm stk1 stk2 v1 v2:
  list_rel (stackframe_inject f) stk1 stk2 -> Val.inject f v1 v2 ->
  state_rel injp (injpw f m1 m2 Hm) (Returnstate stk1 v1 m1) (Returnstate stk2 v2 m2).
Proof. intros. apply Returnstate_rel; auto. constructor. Qed.

Lemma cur_st_call s2 mo stk vf a m:
  cur_st s2 mo = Callstate stk vf a m ->
  exists m0, s2 = Callstate stk vf a m0 /\
    forall sg, cur (mdev_c H lay) (cq vf sg a m0) mo = cq vf sg a m.
Proof.
  destruct mo as [m'|]; cbn; intros E.
  - destruct s2; cbn in E; try discriminate. inv E. eexists; split; [reflexivity|]. reflexivity.
  - subst. eexists; split; [reflexivity|]. reflexivity.
Qed.

Lemma dw_area_dev wB se1 f m1 m2 Hm bd1 bd2 u fn ofs:
  dw_ready wB -> se1 = dw_se wB ->
  injp_acc_mod (dw_area wB) (dw_w wB) (injpw f m1 m2 Hm) ->
  Genv.find_symbol se1 ursa_dev_ident = Some bd1 -> f bd1 = Some (bd2, 0) ->
  H u = Some fn -> lay u <= ofs < lay u + unit_size fn -> dw_area wB bd2 ofs.
Proof.
  intros RD -> ACC S F Hu R. unfold dw_ready, dw_area in *.
  destruct (dw_w wB) as [f0 m10 m20 Hm0].
  destruct RD as (bd1' & bd2' & S' & F' & _).
  rewrite S in S'. injection S' as <-.
  pose proof (injp_acc_mod_incr _ _ _ _ _ _ _ _ _ ACC _ _ _ F') as F2.
  rewrite F in F2. injection F2 as <-.
  exists bd1. split; auto. split; auto. exists u, fn. auto.
Qed.

Lemma mmio_query_inv se vf sg args m:
  mmio_query se (cq vf sg args m) ->
  exists id b, Genv.find_symbol se id = Some b /\ vf = Vptr b Ptrofs.zero /\
    (forall se' b' sg' args' m', Genv.find_symbol se' id = Some b' -> mmio_query se' (cq (Vptr b' Ptrofs.zero) sg' args' m')).
Proof.
  intros Q. inv Q.
  - do 2 eexists. split; eauto. split; eauto. intros. eapply mmio_query_read; eauto.
  - do 2 eexists. split; eauto. split; eauto. intros. eapply mmio_query_write; eauto.
Qed.

(** ** The simulation *)

Section SIM.

Variables se1 se2: Genv.symtbl.
Variable wB: dworld.
Hypothesis Hse: match_senv cc_dev wB se1 se2.

Let L1 := vproduct_t (RTL.semantics tp).
Let L2 := mproduct (mdev_c H lay) (RTL.semantics tp).

Lemma b_stbls w: injp_acc_mod (dw_area wB) (dw_w wB) w -> match_stbls injp w se1 se2.
Proof. intros A. eapply injp_acc_mod_stbls; eauto. apply (proj1 Hse). Qed.

Lemma b_valid q1 q2:
  match_query cc_dev wB q1 q2 -> valid_query (L2 se2) q2 = valid_query (L1 se1) q1.
Proof.
  intros [Hq _]. cbn. eapply (Genv.is_internal_match (ctx := tp)).
  - eapply (RTLrel.match_prog tp).
  - eapply match_stbls_proj. apply (proj1 Hse).
  - cbn. congruence.
  - destruct Hq; cbn; auto.
  - destruct Hq; cbn; auto.
Qed.

Lemma b_initial q1 q2 s1:
  match_query cc_dev wB q1 q2 -> initial_state (L1 se1) q1 s1 ->
  exists s2, initial_state (L2 se2) q2 s2 /\ bmatch se1 wB s1 s2.
Proof.
  intros [Hq RD] INIT. pose proof (proj1 Hse) as MS. pose proof (proj2 Hse) as ESE.
  pose proof (match_stbls_proj injp _ _ _ MS) as GMS.
  destruct INIT as [s ds IS VI]. inversion IS as [vf fn vargs m FF]; subst.
  inversion Hq as [vf' vf2 sg vargs' vargs2 m' m2 V AL MM NU]; subst.
  unfold dw_ready in RD. destruct (dw_w wB) as [f0 m10 m20 Hm0] eqn:EW.
  inversion MM; subst. cbn in V, AL, GMS.
  exists (Callstate nil vf2 vargs2 m2, None). split.
  - econstructor.
    + apply mreset_c_intro. cbn.
      destruct RD as (bd1 & bd2 & S & F & U).
      destruct (symbol_inject _ _ _ _ _ GMS S) as (bd2' & F' & S2).
      rewrite F in F'. injection F' as <-.
      exists bd2. split; auto. intros u fn' Hu.
      destruct (U u fn' Hu) as ((x & UI & X) & RP & _). split; auto.
      exists x. destruct X as [A B C _ _]. cbn in A, B, C. auto.
    + econstructor. eapply find_funct_rel; eauto.
  - econstructor.
    + unfold dw_ready. rewrite EW. exact RD.
    + rewrite EW. apply injp_acc_mod_refl.
    + cbn. apply call_rel; auto. constructor.
    + cbn. eapply devrel_ext; [|exact RD]. intros u. rewrite VI. reflexivity.
    + intros C. congruence.
Qed.

Lemma b_final s1 s2 r1:
  bmatch se1 wB s1 s2 -> final_state (L1 se1) s1 r1 ->
  exists r2, final_state (L2 se2) s2 r2 /\ match_reply cc_dev wB r1 r2.
Proof.
  intros M FIN. destruct FIN as [s d r FS]. inversion FS as [v m]; subst.
  inversion M as [? ? s2' mo w RD ACC REL DR INV]; subst.
  destruct mo as [m'|].
  { exfalso. destruct (INV ltac:(discriminate)) as [(q1 & A & _) _]. inversion A. }
  cbn in REL. apply ret_rel_inv in REL as (f & m2 & Hm & stk2 & v2 & -> & -> & LR & V).
  inversion LR; subst.
  exists (cr v2 m2). split.
  - constructor. constructor.
  - exists (injpw f m m2 Hm). split; auto. constructor; auto. constructor.
Qed.

Lemma b_external s1 s2 q1:
  bmatch se1 wB s1 s2 -> at_external (L1 se1) s1 q1 ->
  exists wA q2, at_external (L2 se2) s2 q2 /\ match_query (cc_c injp) wA q1 q2 /\
    match_senv (cc_c injp) wA se1 se2 /\
    forall r1 r2 s1', match_reply (cc_c injp) wA r1 r2 -> after_external (L1 se1) s1 r1 s1' ->
    exists s2', after_external (L2 se2) s2 r2 s2' /\ bmatch se1 wB s1' s2'.
Proof.
  intros M EXT. destruct EXT as [s d q A NQ].
  inversion M as [? ? s2' mo w RD ACC REL DR INV]; subst.
  destruct mo as [m'|].
  { exfalso. destruct (INV ltac:(discriminate)) as [(q1' & A' & Q') _].
    assert (q = q1') by (inversion A; inversion A'; subst; congruence). subst. contradiction. }
  inversion A as [stk1 vf1 name sg a1 m FF]; subst.
  cbn in REL. apply call_rel_inv in REL as (f & m2 & Hm & stk2 & vf2 & a2 & -> & -> & LR & V & AL).
  pose proof (b_stbls _ ACC) as MSw.
  pose proof (match_stbls_proj injp _ _ _ MSw) as GMS. cbn in GMS.
  assert (FF2: Genv.find_funct (Genv.globalenv se2 tp) vf2 = Some (External (EF_external name sg)))
    by (eapply find_funct_rel; eauto).
  assert (NU: vf1 <> Vundef) by (intros ->; discriminate FF).
  exists (injpw f m m2 Hm), (cq vf2 sg a2 m2). split; [|split; [|split]].
  - constructor.
    + econstructor; eauto.
    + intros MQ. apply NQ.
      apply mmio_query_inv in MQ as (id & b2 & S2 & -> & BACK).
      destruct (symbol_inject_inv _ _ _ _ _ _ GMS S2 V NU) as (b1 & S1 & ->). eapply BACK; eauto.
  - constructor; auto. constructor.
  - exact MSw.
  - intros r1 r2 s1' (w' & Hw' & Hr) AF.
    inversion AF as [? ? ? ? AF1]; subst. inversion AF1; subst.
    inversion Hr as [vres1 vres2 m1' m2' VR MM]; subst.
    exists (Returnstate stk2 vres2 m2', None). split.
    + constructor. constructor.
    + apply bmatch_intro with (w := w'); auto.
      * eapply injp_acc_mod_trans; eauto. apply injp_acc_mod_of_acc; auto.
      * inversion MM; subst. cbn. apply ret_rel; auto. eapply (stack_incr f); [eapply injp_acc_incr; exact Hw' | exact LR].
      * inversion MM; subst. cbn. eapply devrel_acc; eauto.
      * congruence.
Qed.

Lemma b_internal s1 d t s1' s2:
  bmatch se1 wB (s1, d) s2 -> Step (RTL.semantics tp se1) s1 t s1' ->
  exists s2', Plus (L2 se2) s2 t s2' /\ bmatch se1 wB (s1', d) s2'.
Proof.
  intros M STEP.
  inversion M as [? ? s2' mo w RD ACC REL DR INV]; subst.
  destruct mo as [m'|].
  { exfalso. destruct (INV ltac:(discriminate)) as [(q1 & A & _) _]. eapply rtl_external_nostep; eauto. }
  cbn in REL.
  pose proof (b_stbls _ ACC) as MSw.
  assert (Hge: RTLrel.genv_match tp injp w (Genv.globalenv se1 tp) (Genv.globalenv se2 tp))
    by exact (@rel_push_rintro _ _ _ _ (fun se => Genv.globalenv se tp) (fun se => Genv.globalenv se tp)
                (match_stbls injp w) se1 se2 MSw).
  edestruct (RTLrel.step_rel tp injp w _ _ Hge _ _ REL t s1' STEP) as (s2'' & STEP2 & w' & Hw' & REL').
  exists (s2'', None). split.
  - apply plus_one. constructor. exact STEP2.
  - apply bmatch_intro with (w := w'); auto.
    + eapply injp_acc_mod_trans; eauto. apply injp_acc_mod_of_acc; auto.
    + destruct w as [f m1 m2 Hm], w' as [f' m1' m2' Hm']. cbn in DR |- *. eapply devrel_acc; eauto.
    + congruence.
Qed.

Lemma b_tick s d q1 d' s2:
  bmatch se1 wB (s, d) s2 ->
  RTL.at_external (Genv.globalenv se1 tp) s q1 -> mmio_query se1 q1 -> vtick_q H se1 d q1 d' ->
  exists s2', Plus (L2 se2) s2 E0 s2' /\ bmatch se1 wB (s, d') s2'.
Proof.
  intros M A Q T.
  inversion T as [? k b sg0 u i m fn x' SB Hu Hi NR VT]; subst.
  inversion A as [stk1 vf name sg a1 m' FF]; subst.
  inversion M as [? ? s2' mo w RD ACC REL DR INV]; subst.
  apply call_rel_inv in REL as (f & m2 & Hm & stk2 & vf2 & a2 & -> & E & LR & V & AL).
  apply cur_st_call in E as (m0 & -> & CUR).
  pose proof (b_stbls _ ACC) as MSw.
  pose proof (match_stbls_proj injp _ _ _ MSw) as GMS. cbn in GMS.
  destruct (symbol_ptr_inject _ _ _ _ _ _ GMS SB V) as (b2 & SB2 & -> & Fb).
  inversion AL as [|? ? ? ? V1 AL1]; subst. inversion AL1 as [|? ? ? ? V2 AL2]; subst.
  inversion AL2; subst. inversion V1; subst. inversion V2; subst.
  pose proof (find_funct_rel _ _ _ _ _ _ MSw V FF) as FF2.
  pose proof (tp_mmio_read_sig _ _ _ _ _ SB2 FF2) as ESG. subst.
  cbn in DR. pose proof DR as (bd1 & bd2 & SD & FD & U).
  destruct (symbol_inject _ _ _ _ _ GMS SD) as (bd2' & FD' & SD2).
  rewrite FD in FD'. injection FD' as <-.
  destruct (U u fn Hu) as ((x2 & UI & X) & RP & OR).
  edestruct (vtick_inject injp (injpw f m m2 Hm) fn) as (x2' & VT2 & X'); [constructor | exact X | exact VT |].
  assert (FIT: unit_fits fn x2') by (eapply vtick_fits; eauto; eapply unit_in_fits; eauto).
  destruct (devrel_store se1 f m m2 Hm d u fn x' x2' bd1 bd2 DR SD FD Hu FIT X')
    as (m2'' & Hm'' & ST & DR'' & ACCS).
  exists (Callstate stk2 (Vptr b2 Ptrofs.zero) (Vint u :: Vint i :: nil) m0, Some m2''). split.
  - apply plus_one.
    eapply (mpstep_tick (mdev_c H lay) (RTL.semantics tp) se2 _
              (cq (Vptr b2 Ptrofs.zero) (mmio_read_sig k) (Vint u :: Vint i :: nil) m0)).
    + econstructor. exact FF2.
    + eapply mmio_query_read; eauto.
    + cbn [md_tick mdev_c]. rewrite CUR. econstructor; eauto.
      eapply dtick_intro with (x := x2); eauto.
      rewrite <- (vready_inject _ _ _ X). auto.
  - apply bmatch_intro with (w := injpw f m m2'' Hm''); auto.
    + eapply injp_acc_mod_trans; [exact ACC|]. apply ACCS.
      intros ofs R. eapply (dw_area_dev wB se1); eauto; apply (proj2 Hse).
    + cbn. apply call_rel; auto.
    + intros _. split.
      * eexists; split; [|exact Q]. econstructor; exact FF.
      * do 4 eexists; reflexivity.
Qed.

Lemma b_answer s d q1 r1 d' s' s2:
  bmatch se1 wB (s, d) s2 ->
  RTL.at_external (Genv.globalenv se1 tp) s q1 -> mmio_query se1 q1 ->
  vanswer_t se1 d q1 r1 d' -> RTL.after_external s r1 s' ->
  exists s2', Plus (L2 se2) s2 E0 s2' /\ bmatch se1 wB (s', d') s2'.
Proof.
  intros M A Q AN AF.
  inversion A as [stk1 vf name sg a1 m FF]; subst.
  inversion M as [? ? s2' mo w RD ACC REL DR INV]; subst.
  apply call_rel_inv in REL as (f & m2 & Hm & stk2 & vf2 & a2 & -> & E & LR & V & AL).
  apply cur_st_call in E as (m0 & -> & CUR).
  pose proof (b_stbls _ ACC) as MSw.
  pose proof (match_stbls_proj injp _ _ _ MSw) as GMS. cbn in GMS.
  cbn in DR. pose proof DR as (bd1 & bd2 & SD & FD & U).
  destruct (symbol_inject _ _ _ _ _ GMS SD) as (bd2' & FD' & SD2).
  rewrite FD in FD'. injection FD' as <-.
  inversion AN as [? k b sg0 u i m' fn SB Hu RDY TY | ? k b sg0 u i v m' fn x' SB Hu VW]; subst.
  - (* read *)
    inversion AF; subst.
    destruct (symbol_ptr_inject _ _ _ _ _ _ GMS SB V) as (b2 & SB2 & -> & Fb).
    inversion AL as [|? ? ? ? V1 AL1]; subst. inversion AL1 as [|? ? ? ? V2 AL2]; subst.
    inversion AL2; subst. inversion V1; subst. inversion V2; subst.
    pose proof (find_funct_rel _ _ _ _ _ _ MSw V FF) as FF2.
    pose proof (tp_mmio_read_sig _ _ _ _ _ SB2 FF2) as ESG. subst.
    destruct (U u fn Hu) as ((x2 & UI & X) & RP & OR).
    exists (Returnstate stk2 (Val.ensure_type (vread x2 (Int.unsigned i)) (xtype_of_kind k)) m2, None). split.
    + apply plus_one.
      eapply (mpstep_answer (mdev_c H lay) (RTL.semantics tp) se2 _
                (cq (Vptr b2 Ptrofs.zero) (mmio_read_sig k) (Vint u :: Vint i :: nil) m0)).
      * econstructor. exact FF2.
      * eapply mmio_query_read; eauto.
      * cbn [md_answer mdev_c]. rewrite CUR. econstructor; eauto.
        eapply dread_intro with (x := x2); eauto.
        intros EI. rewrite <- (vready_inject _ _ _ X). auto.
      * constructor.
    + apply bmatch_intro with (w := injpw f m m2 Hm); auto.
      * cbn. apply ret_rel; auto.
        pose proof (vread_inject injp (injpw f m m2 Hm) _ _ (Int.unsigned i) X) as VV.
        apply (ensure_type_inject _ _ _ (xtype_of_kind k)) in VV.
        rewrite Val.has_type_ensure in VV by exact TY. exact VV.
      * congruence.
  - (* write *)
    inversion AF; subst.
    destruct (symbol_ptr_inject _ _ _ _ _ _ GMS SB V) as (b2 & SB2 & -> & Fb).
    inversion AL as [|? ? ? ? V1 AL1]; subst. inversion AL1 as [|? ? ? ? V2 AL2]; subst.
    inversion AL2 as [|? v2 ? ? V3 AL3]; subst. inversion AL3; subst.
    inversion V1; subst. inversion V2; subst.
    pose proof (find_funct_rel _ _ _ _ _ _ MSw V FF) as FF2.
    pose proof (tp_mmio_write_sig _ _ _ _ _ SB2 FF2) as ESG. subst.
    destruct (U u fn Hu) as ((x2 & UI & X) & RP & OR).
    edestruct (vwrite_inject injp (injpw f m m2 Hm) fn) as (x2' & VW2 & X'); [exact X | exact V3 | exact VW |].
    assert (FIT: unit_fits fn x2') by (eapply vwrite_fits; eauto; eapply unit_in_fits; eauto).
    destruct (devrel_store se1 f m m2 Hm d u fn x' x2' bd1 bd2 DR SD FD Hu FIT X')
      as (m2'' & Hm'' & ST & DR'' & ACCS).
    exists (Returnstate stk2 Vundef m2'', None). split.
    + apply plus_one.
      eapply (mpstep_answer (mdev_c H lay) (RTL.semantics tp) se2 _
                (cq (Vptr b2 Ptrofs.zero) (mmio_write_sig k) (Vint u :: Vint i :: v2 :: nil) m0)).
      * econstructor. exact FF2.
      * eapply mmio_query_write; eauto.
      * cbn [md_answer mdev_c]. rewrite CUR. econstructor; eauto.
        eapply dwrite_intro with (x := x2); eauto.
      * constructor.
    + apply bmatch_intro with (w := injpw f m m2'' Hm''); auto.
      * eapply injp_acc_mod_trans; [exact ACC|]. apply ACCS.
        intros ofs R. eapply (dw_area_dev wB se1); eauto; apply (proj2 Hse).
      * cbn. apply ret_rel; auto.
      * congruence.
Qed.

End SIM.

Theorem bridge_fsim:
  forward_simulation (cc_c injp) cc_dev (vproduct_t (RTL.semantics tp)) (mproduct (mdev_c H lay) (RTL.semantics tp)).
Proof.
  constructor.
  eapply Forward_simulation with (fsim_order := fun (_ _: unit) => False)
                                 (fsim_match_states := fun se1 _ wB (_: unit) s1 s2 => bmatch se1 wB s1 s2).
  - reflexivity.
  - intros se1 se2 wB Hse VALID. constructor.
    + intros q1 q2 Hq. eapply b_valid; eauto.
    + intros q1 q2 s1 Hq INIT. edestruct b_initial as (s2 & A & B); eauto. exists tt, s2. auto.
    + intros i s1 s2 r1 M F. eapply b_final; eauto.
    + intros i s1 s2 q1 M A.
      edestruct b_external as (wA & q2 & A2 & MQ & MS & AFT); eauto.
      exists wA, q2. split; auto. split; auto. split; auto.
      intros r1 r2 s1' Hr AF. edestruct AFT as (s2' & AF2 & M'); eauto.
    + intros s1 t s1' STEP i s2 M. destruct s1 as [s d]. cbn in STEP.
      inversion STEP as [? ? ? ? ST | ? q ? ds' A Q T | ? q r s' ? ds' A Q AN AF]; subst.
      * edestruct b_internal as (s2' & P & M'); eauto.
      * edestruct b_tick as (s2' & P & M'); eauto.
      * edestruct b_answer as (s2' & P & M'); eauto.
  - intros i. destruct i. constructor. intros y Hy. contradiction.
Qed.

End BRIDGE.
