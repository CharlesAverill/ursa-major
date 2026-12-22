(** Ursa Major: stores to disjoint addresses commute, and a store
    overwrites an earlier one of the same chunk at the same address, as
    equalities of memories (for [HWSchedproof]). *)

Require Import Coqlib Maps AST Integers Values Memory.

Local Transparent Mem.store.

Lemma zset_comm {A} p q (v w: A) (c: ZMap.t A):
  p <> q -> ZMap.set p v (ZMap.set q w c) = ZMap.set q w (ZMap.set p v c).
Proof.
  intros N. destruct c as [d t]. unfold ZMap.set, PMap.set. cbn. f_equal.
  apply PTree.extensionality. intros i. rewrite !PTree.gsspec.
  destruct (peq i (ZIndexed.index p)), (peq i (ZIndexed.index q)); auto.
  subst. exfalso. apply N. apply ZIndexed.index_inj. auto.
Qed.

Lemma zset_same {A} p (v w: A) (c: ZMap.t A): ZMap.set p v (ZMap.set p w c) = ZMap.set p v c.
Proof.
  destruct c as [d t]. unfold ZMap.set, PMap.set. cbn. f_equal.
  apply PTree.extensionality. intros i. rewrite !PTree.gsspec. destruct (peq i (ZIndexed.index p)); auto.
Qed.

Lemma setN_set {A} (vl: list A) p q v c:
  (p < q \/ q + Z.of_nat (length vl) <= p) ->
  Mem.setN vl q (ZMap.set p v c) = ZMap.set p v (Mem.setN vl q c).
Proof.
  revert q c. induction vl as [|w vl IH]; intros q c D; auto.
  cbn [length] in D. rewrite Nat2Z.inj_succ in D. cbn [Mem.setN].
  rewrite zset_comm by lia. apply IH. lia.
Qed.

Lemma setN_comm {A} (l1 l2: list A) p q c:
  (p + Z.of_nat (length l1) <= q \/ q + Z.of_nat (length l2) <= p) ->
  Mem.setN l1 p (Mem.setN l2 q c) = Mem.setN l2 q (Mem.setN l1 p c).
Proof.
  revert p c. induction l1 as [|v l1 IH]; intros p c D; auto.
  cbn [length] in D. rewrite Nat2Z.inj_succ in D. cbn [Mem.setN].
  rewrite <- setN_set by lia. apply IH. lia.
Qed.

Lemma setN_over {A} (l1 l2: list A) p c:
  length l1 = length l2 -> Mem.setN l1 p (Mem.setN l2 p c) = Mem.setN l1 p c.
Proof.
  revert l2 p c. induction l1 as [|v l1 IH]; intros [|w l2] p c E; try discriminate; auto.
  cbn [Mem.setN]. rewrite <- setN_set by lia. rewrite zset_same. apply IH. auto.
Qed.

Lemma nset_comm {A} b1 b2 (x y: A) m:
  b1 <> b2 -> Memory.NMap.set A b1 x (Memory.NMap.set A b2 y m) = Memory.NMap.set A b2 y (Memory.NMap.set A b1 x m).
Proof.
  intros N. apply Axioms.functional_extensionality. intros b. unfold Memory.NMap.set.
  destruct (eq_block b b1), (eq_block b b2); auto; congruence.
Qed.

Lemma mem_eq m1 m2:
  Mem.mem_contents m1 = Mem.mem_contents m2 -> Mem.mem_access m1 = Mem.mem_access m2 ->
  Mem.support m1 = Mem.support m2 -> m1 = m2.
Proof. destruct m1, m2; cbn; intros; apply Mem.mkmem_ext; auto. Qed.

Lemma elen ch v: Z.of_nat (length (encode_val ch v)) = size_chunk ch.
Proof. rewrite encode_val_length, <- size_chunk_conv. auto. Qed.

(** [j] then [i], to disjoint ranges: [i] then [j] gives the same memory. *)
Theorem store_comm c1 m b1 o1 v1 m1 c2 b2 o2 v2 m2:
  Mem.store c1 m b1 o1 v1 = Some m1 -> Mem.store c2 m1 b2 o2 v2 = Some m2 ->
  b1 <> b2 \/ o1 + size_chunk c1 <= o2 \/ o2 + size_chunk c2 <= o1 ->
  exists m1', Mem.store c2 m b2 o2 v2 = Some m1' /\ Mem.store c1 m1' b1 o1 v1 = Some m2.
Proof.
  intros S1 S2 D.
  destruct (Mem.valid_access_store m c2 b2 o2 v2) as (m1' & S1').
  { eapply Mem.store_valid_access_2; eauto. eapply Mem.store_valid_access_3; eauto. }
  destruct (Mem.valid_access_store m1' c1 b1 o1 v1) as (m2' & S2').
  { eapply Mem.store_valid_access_1; eauto. eapply Mem.store_valid_access_3; eauto. }
  exists m1'. split; auto. rewrite S2'. f_equal. apply mem_eq.
  - rewrite (Mem.store_mem_contents _ _ _ _ _ _ S2'), (Mem.store_mem_contents _ _ _ _ _ _ S1').
    rewrite (Mem.store_mem_contents _ _ _ _ _ _ S2), (Mem.store_mem_contents _ _ _ _ _ _ S1).
    unfold Memory.NMap.get. destruct (eq_block b1 b2) as [->|N].
    + rewrite !Memory.NMap.gss, !Memory.NMap.set2. f_equal. apply setN_comm. rewrite !elen. tauto.
    + rewrite !Memory.NMap.gso by auto. apply nset_comm; auto.
  - rewrite (Mem.store_access _ _ _ _ _ _ S2'), (Mem.store_access _ _ _ _ _ _ S1').
    rewrite (Mem.store_access _ _ _ _ _ _ S2), (Mem.store_access _ _ _ _ _ _ S1). auto.
  - rewrite (Mem.support_store _ _ _ _ _ _ S2'), (Mem.support_store _ _ _ _ _ _ S1').
    rewrite (Mem.support_store _ _ _ _ _ _ S2), (Mem.support_store _ _ _ _ _ _ S1). auto.
Qed.

Theorem store_over c m b o v1 m1 v2 m2:
  Mem.store c m b o v1 = Some m1 -> Mem.store c m1 b o v2 = Some m2 -> Mem.store c m b o v2 = Some m2.
Proof.
  intros S1 S2. destruct (Mem.valid_access_store m c b o v2) as (m2' & S2').
  { eapply Mem.store_valid_access_3; eauto. }
  rewrite S2'. f_equal. apply mem_eq.
  - rewrite (Mem.store_mem_contents _ _ _ _ _ _ S2'), (Mem.store_mem_contents _ _ _ _ _ _ S2),
      (Mem.store_mem_contents _ _ _ _ _ _ S1).
    unfold Memory.NMap.get. rewrite Memory.NMap.gss, Memory.NMap.set2. f_equal. symmetry. apply setN_over.
    rewrite !encode_val_length. auto.
  - rewrite (Mem.store_access _ _ _ _ _ _ S2'), (Mem.store_access _ _ _ _ _ _ S2),
      (Mem.store_access _ _ _ _ _ _ S1). auto.
  - rewrite (Mem.support_store _ _ _ _ _ _ S2'), (Mem.support_store _ _ _ _ _ _ S2),
      (Mem.support_store _ _ _ _ _ _ S1). auto.
Qed.
