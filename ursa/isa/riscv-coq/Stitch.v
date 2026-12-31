(** One endless run from finite pieces, some of them empty *)
From Stdlib Require Import Arith Lia ClassicalEpsilon.

Section STITCH.
Variables (S0 L: Type) (step: L -> S0 -> S0 -> Prop).
(** the piece [i] goes from [H i] to [H (S i)], in [n i] steps *)
Variable H: nat -> S0.
Variable n: nat -> nat.
Variable f: nat -> nat -> S0.
Variable l: nat -> nat -> L.
Hypothesis F0: forall i, f i 0 = H i.
Hypothesis FN: forall i, f i (n i) = H (S i).
Hypothesis ST: forall i k, k < n i -> step (l i k) (f i k) (f i (S k)).
Hypothesis INF: forall i, exists j, i <= j /\ 0 < n j.

Fixpoint start (i: nat) : nat := match i with O => 0 | S i => start i + n i end.
Lemma start_mono i j : i <= j -> start i <= start j.
Proof. induction 1; cbn; lia. Qed.
Lemma start_same i j : i <= j -> start i = start j -> H i = H j.
Proof.
  induction 1 as [|j LE IH]; intros E; [reflexivity|]. cbn in E. pose proof (start_mono _ _ LE). rewrite IH by lia. rewrite <- FN, <- F0. f_equal. lia.
Qed.
Lemma start_far N : exists i, N <= start i.
Proof. induction N as [|N (i & IH)]; [exists 0; lia|]. destruct (INF i) as (j & LE & P). exists (S j). pose proof (start_mono _ _ LE). cbn. lia. Qed.
Lemma where_ t : exists i, start i <= t < start (S i).
Proof.
  destruct (start_far (S t)) as (m & LT). induction m as [|m IH]; [cbn in LT; lia|]. destruct (le_lt_dec (S t) (start m)); [auto|]. exists m. lia.
Qed.
Definition loc t : nat := proj1_sig (constructive_indefinite_description _ (where_ t)).
Lemma loc_ok t : start (loc t) <= t < start (S (loc t)).
Proof. exact (proj2_sig (constructive_indefinite_description _ (where_ t))). Qed.
Lemma loc_is t i : start i <= t < start (S i) -> loc t = i.
Proof.
  intros B. pose proof (loc_ok t) as A. destruct (lt_eq_lt_dec (loc t) i) as [[LT|E]|GT]; [|exact E|].
  - pose proof (start_mono (S (loc t)) i LT). lia.
  - pose proof (start_mono (S i) (loc t) GT). lia.
Qed.

Theorem stitched : exists (b: nat -> S0) (a: nat -> L), (forall t, step (a t) (b t) (b (S t))) /\ (forall i, b (start i) = H i) /\
  (forall i k, k < n i -> a (start i + k) = l i k) /\ forall N, exists i, N <= start i.
Proof.
  set (b := fun t => f (loc t) (t - start (loc t))). set (a := fun t => l (loc t) (t - start (loc t))).
  assert (BS: forall i, b (start i) = H i).
  { intros i. unfold b. pose proof (loc_ok (start i)) as A. assert (LE: i <= loc (start i)).
    { destruct (le_lt_dec i (loc (start i))); [assumption|]. pose proof (start_mono (S (loc (start i))) i ltac:(lia)). lia. }
    pose proof (start_mono _ _ LE). replace (start i - start (loc (start i))) with 0 by lia. rewrite F0. symmetry. apply start_same; [exact LE | lia]. }
  exists b, a. split; [|split; [exact BS|split; [|exact start_far]]].
  - intros t. pose proof (loc_ok t) as A. cbn [start] in A. pose proof (ST (loc t) (t - start (loc t)) ltac:(lia)) as X. fold (a t) in X. fold (b t) in X.
    replace (b (S t)) with (f (loc t) (S (t - start (loc t)))); [exact X|]. destruct (Nat.eq_dec (S t) (start (S (loc t)))) as [E|N].
    + rewrite E, BS, <- FN. f_equal. cbn in E. lia.
    + unfold b. assert (LO: loc (S t) = loc t) by (apply loc_is; cbn [start]; cbn [start] in N; lia). rewrite LO. f_equal. lia.
  - intros i k K. unfold a. rewrite (loc_is (start i + k) i) by (cbn; lia). f_equal. lia.
Qed.
End STITCH.
