(** What is in the memory of a real RISC-V machine.

    [image] (UrsaFlat.v) has a saved number of 32 bits with zeros above, and a saved return address as the function's address and a number of
    instructions.  A real machine has the sign, and the address of a byte.  Here is the memory that it has. *)
From Stdlib Require Import ZArith Lia List.
From compcert Require Import Coqlib Integers Values AST Memory Memdata Floats.
From compcert.ursa Require Import UrsaCircuit UrsaFlat UrsaAdapterData.
Require Import RVP.Words.
Import ListNotations.
Local Transparent Archi.ptr64.

(** Can there be pointers to code that were calculated, or came from a unit?  In software alone there are none. *)
Class forms : Type := mkforms { calc: Prop }.

Section REAL.
Context {FO: forms}.
Variable base: Values.block -> Z.
(** where a pointer points *)
Variable at_: Values.block -> ptrofs -> int64.

(** The word of a register that holds [v]; anything for a floating-point number, which this file does not follow.
    A pointer to code has two words: a return address is the address of a byte ([at_]), and what is calculated, or comes from a unit, is
    the function's address and a number.  For data they are the same. *)
Definition is_word (v: val) (z: int64) : Prop := match v with
  | Vint n => z = sx n | Vlong n => z = n | Vptr b o => z = at_ b o \/ calc /\ z = Int64.repr (base b + Ptrofs.unsigned o) | _ => True end.

(** The bytes [pm] of the machine are what is in [m]: bytes, and values that are saved as a whole. *)
Record real_image (m: mem) (pm: Z -> Z) : Prop := {
  ri_byte: forall b o x, Mem.loadbytes m b o 1 = Some [Byte x] -> pm (base b + o) = Byte.unsigned x;
  ri_saved: forall b o q v, Mem.loadbytes m b o (Z.of_nat (size_quantity_nat q)) = Some (inj_value q v) ->
    exists z, is_word v z /\ flat pm (base b + o) (size_quantity_nat q) = Int64.unsigned z mod 256 ^ Z.of_nat (size_quantity_nat q)
}.

Lemma real_bytes m pm b vl: real_image m pm -> forall o bl, Mem.loadbytes m b o (Z.of_nat (length vl)) = Some vl -> proj_bytes vl = Some bl -> flat pm (base b + o) (length vl) = int_of_bytes bl.
Proof.
  intros I. induction vl as [|mv vl IH]; intros o bl LB PB; cbn in PB; [injection PB as <-; reflexivity|].
  destruct mv as [|x|]; try discriminate PB. destruct (proj_bytes vl) as [bl'|] eqn:P; [|discriminate PB]. injection PB as <-. cbn [length] in LB. rewrite Nat2Z.inj_succ in LB.
  replace (Z.succ (Z.of_nat (length vl))) with (1 + Z.of_nat (length vl)) in LB by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ LB) as (l1 & l2 & L1 & L2 & E); [lia | lia |].
  pose proof (Mem.loadbytes_length _ _ _ _ _ L1) as N1. destruct l1 as [|x' [|]]; try discriminate N1. cbn in E. injection E as <- <-.
  cbn [length flat int_of_bytes]. rewrite (ri_byte _ _ I _ _ _ L1). rewrite <- (IH (o + 1) bl' L2 eq_refl). replace (base b + o + 1) with (base b + (o + 1)) by lia. lia.
Qed.

Lemma check_inj v q n : forall vl, check_value n v q vl = true -> vl = inj_value_rec n v q.
Proof.
  induction n as [|n IH]; intros vl C; cbn in C; [destruct vl; [reflexivity | discriminate C]|]. destruct vl as [|[| |v' q' m] vl]; try discriminate C.
  apply andb_prop in C. destruct C as [C C4]. apply andb_prop in C. destruct C as [C C3]. apply andb_prop in C. destruct C as [C1 C2].
  destruct (Val.eq v v'); [|discriminate]. destruct (quantity_eq q q'); [|discriminate]. apply Nat.eqb_eq in C3. subst. cbn. f_equal. exact (IH _ C4).
Qed.
Lemma proj_inj q vl v : proj_value q vl = v -> v <> Vundef -> vl = inj_value q v.
Proof.
  intros P N. unfold proj_value in P. destruct vl as [|[| |v' q' n] vl]; try congruence. destruct (check_value _ _ _ _) eqn:C; [|congruence]. subst v'. exact (check_inj _ _ _ _ C).
Qed.

(** *** Loads *)
Definition ext (ch: memory_chunk) (z: Z) : int64 := match ch with
  | Mint8signed => sx (Int.sign_ext 8 (Int.repr z)) | Mint8unsigned | Mbool => sx (Int.zero_ext 8 (Int.repr z))
  | Mint16signed => sx (Int.sign_ext 16 (Int.repr z)) | Mint16unsigned => sx (Int.zero_ext 16 (Int.repr z))
  | Mint32 | Many32 | Mfloat32 => sx (Int.repr z) | _ => Int64.repr z end.

Lemma sx_back i : sx (Int.repr (Int64.unsigned (sx i) mod Int.modulus)) = sx i.
Proof. f_equal. rewrite <- Int.unsigned_repr_eq, Int.repr_unsigned. exact (lo_sx i). Qed.

Theorem real_load m pm ch b o v: ch <> Mbool -> real_image m pm -> Mem.load ch m b o = Some v -> is_word v (ext ch (flat pm (base b + o) (Z.to_nat (size_chunk ch)))).
Proof.
  intros NB IM LD. destruct (Mem.load_loadbytes _ _ _ _ _ LD) as (vl & LB & E). pose proof (size_chunk_pos ch) as SP.
  assert (LN: length vl = Z.to_nat (size_chunk ch)) by exact (Mem.loadbytes_length _ _ _ _ _ LB). subst v. unfold decode_val. destruct (proj_bytes vl) as [bl|] eqn:PB.
  - rewrite <- LN. rewrite (real_bytes m pm b vl IM o bl) by (try assumption; rewrite LN, Z2Nat.id by lia; exact LB).
    change (decode_int bl) with (int_of_bytes (rev_if_be bl)). change (rev_if_be bl) with bl. destruct ch; try congruence; cbn; try exact Logic.I; reflexivity.
  - assert (SV: forall q w, proj_value q vl = w -> w <> Vundef -> Z.to_nat (size_chunk ch) = size_quantity_nat q ->
      exists z, is_word w z /\ flat pm (base b + o) (Z.to_nat (size_chunk ch)) = Int64.unsigned z mod 256 ^ Z.of_nat (size_quantity_nat q)).
    { intros q w P N SZ. rewrite SZ. apply (ri_saved _ _ IM). rewrite <- (proj_inj _ _ _ P N), <- SZ, Z2Nat.id by lia. exact LB. }
    assert (F64: forall z, Int64.repr (Int64.unsigned z mod 256 ^ 8) = z) by (intros z; change (256 ^ 8) with Int64.modulus; rewrite <- Int64.unsigned_repr_eq, !Int64.repr_unsigned; reflexivity).
    destruct ch; try congruence; try exact Logic.I; change Archi.ptr64 with true; cbv iota.
    + destruct (proj_value Q64 vl) as [|n|n|f|f|b1 o1] eqn:P; try exact Logic.I; destruct (SV Q64 _ P ltac:(discriminate) eq_refl) as (z & W & F); change (Z.of_nat (size_quantity_nat Q64)) with 8 in F; cbn [ext Val.load_result]; rewrite F, F64; exact W.
    + destruct (proj_value Q32 vl) as [|n|n|f|f|b1 o1] eqn:P; try exact Logic.I. destruct (SV Q32 _ P ltac:(discriminate) eq_refl) as (z & W & F). change (256 ^ Z.of_nat (size_quantity_nat Q32)) with Int.modulus in F. cbn [ext Val.load_result]. rewrite F. cbn in W. subst z. exact (sx_back n).
    + destruct (proj_value Q64 vl) as [|n|n|f|f|b1 o1] eqn:P; try exact Logic.I; destruct (SV Q64 _ P ltac:(discriminate) eq_refl) as (z & W & F); change (Z.of_nat (size_quantity_nat Q64)) with 8 in F; cbn [ext Val.load_result]; rewrite F, F64; exact W.
Qed.

(** *** Stores, but of the floating-point instructions *)
Lemma inj_nth v q n : forall k mv, nth_error (inj_value_rec n v q) k = Some mv -> mv = Fragment v q (n - 1 - k) /\ (k < n)%nat.
Proof. induction n as [|n IH]; intros k mv N; [destruct k; discriminate N|]. destruct k as [|k]; cbn in N; [injection N as <-; split; [f_equal; lia | lia]|]. destruct (IH _ _ N) as [-> L]. split; [f_equal; lia | lia]. Qed.
Lemma inj_nth_some v q n : forall k, (k < n)%nat -> nth_error (inj_value_rec n v q) k = Some (Fragment v q (n - 1 - k)).
Proof. induction n as [|n IH]; intros k L; [lia|]. destruct k as [|k]; cbn; [do 2 f_equal; lia|]. rewrite IH by lia. do 2 f_equal; lia. Qed.
Lemma inj_len v q n : length (inj_value_rec n v q) = n. Proof. induction n; cbn; congruence. Qed.

(** The bytes [vl] go to [b, o].  They have no fragments, or are one saved value. *)
Theorem real_storebytes m b o vl m' pm pm': (0 < length vl)%nat -> realizes base m -> real_image m pm -> Mem.storebytes m b o vl = Some m' ->
  (forall z, ~ (base b + o <= z < base b + o + Z.of_nat (length vl)) -> pm' z = pm z) ->
  (forall k x, nth_error vl k = Some (Byte x) -> pm' (base b + o + Z.of_nat k) = Byte.unsigned x) ->
  ((forall k v q n, nth_error vl k <> Some (Fragment v q n)) \/
   exists q v, vl = inj_value q v /\ exists z, is_word v z /\ flat pm' (base b + o) (size_quantity_nat q) = Int64.unsigned z mod 256 ^ Z.of_nat (size_quantity_nat q)) ->
  real_image m' pm'.
Proof.
  intros LP REAL IM ST OUT INB INS.
  (* the address of a byte that is in another place is not written *)
  assert (AP: forall b' o', (b' <> b \/ ~ (o <= o' < o + Z.of_nat (length vl))) -> Mem.perm m' b' o' Cur Readable -> pm' (base b' + o') = pm (base b' + o')).
  { intros b' o' H P. apply OUT. intros R. destruct (eq_block b' b) as [->|NE]; [destruct H as [H|H]; [congruence | apply H; lia]|].
    assert (V1: Mem.valid_pointer m b' o' = true) by (apply Mem.valid_pointer_nonempty_perm; apply Mem.perm_implies with Readable; [exact (Mem.perm_storebytes_2 _ _ _ _ _ ST _ _ _ _ P) | constructor]).
    assert (V2: Mem.valid_pointer m b (base b' + o' - base b) = true) by (apply Mem.valid_pointer_nonempty_perm; apply Mem.perm_implies with Writable; [apply (Mem.storebytes_range_perm _ _ _ _ _ ST); lia | constructor]).
    apply (real_disjoint _ _ REAL b' o' b _ NE V1 V2). lia. }
  assert (OT: forall b' o' n, (b' <> b \/ o' + n <= o \/ o + Z.of_nat (length vl) <= o') -> 0 <= n -> Mem.loadbytes m' b' o' n = Mem.loadbytes m b' o' n).
  { intros b' o' n H N. apply (Mem.loadbytes_storebytes_other _ _ _ _ _ ST); [lia | destruct H as [H|[H|H]]; auto]. }
  assert (IN: forall o' mv, o <= o' < o + Z.of_nat (length vl) -> Mem.loadbytes m' b o' 1 = Some [mv] -> nth_error vl (Z.to_nat (o' - o)) = Some mv).
  { intros o' mv R LD. pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ ST) as SM. destruct (loadbytes_nth _ _ _ _ _ (o' - o) SM) as (mv' & L' & N); [lia|].
    replace (o + (o' - o)) with o' in L' by lia. rewrite LD in L'. injection L' as <-. exact N. }
  constructor.
  - intros b' o' x LD. assert (P: Mem.perm m' b' o' Cur Readable) by (apply (Mem.loadbytes_range_perm _ _ _ _ _ LD); lia).
    destruct (eq_block b' b) as [->|NE]; [destruct (zle o o'); [destruct (zlt o' (o + Z.of_nat (length vl)))|]|].
    + pose proof (INB _ _ (IN o' _ ltac:(lia) LD)) as H. rewrite Z2Nat.id in H by lia. replace (base b + o + (o' - o)) with (base b + o') in H by lia. exact H.
    + rewrite AP by (try exact P; right; lia). apply (ri_byte _ _ IM). rewrite <- OT by lia. exact LD.
    + rewrite AP by (try exact P; right; lia). apply (ri_byte _ _ IM). rewrite <- OT by lia. exact LD.
    + rewrite AP by (try exact P; left; exact NE). apply (ri_byte _ _ IM). rewrite <- OT by (try lia; left; exact NE). exact LD.
  - intros b' o' q v LD. set (n := size_quantity_nat q) in *. assert (NP: (0 < n)%nat) by (unfold n; destruct q; cbn; lia).
    assert (RP: forall i, 0 <= i < Z.of_nat n -> Mem.perm m' b' (o' + i) Cur Readable) by (intros i I; apply (Mem.loadbytes_range_perm _ _ _ _ _ LD); lia).
    assert (DISJ: b' <> b \/ o' + Z.of_nat n <= o \/ o + Z.of_nat (length vl) <= o' -> exists z, is_word v z /\ flat pm' (base b' + o') n = Int64.unsigned z mod 256 ^ Z.of_nat n).
    { intros H. rewrite (flat_ext pm' pm n (base b' + o') (base b' + o')).
      - apply (ri_saved _ _ IM). fold n. rewrite <- OT by (try exact H; lia). exact LD.
      - intros i I. replace (base b' + o' + i) with (base b' + (o' + i)) by lia. apply AP; [destruct H as [H|H]; [left; exact H | right; lia] | exact (RP i I)]. }
    destruct (eq_block b' b) as [->|NE]; [|apply DISJ; left; exact NE].
    destruct (zle (o' + Z.of_nat n) o) as [|G1]; [apply DISJ; auto|]. destruct (zle (o + Z.of_nat (length vl)) o') as [|G2]; [apply DISJ; auto|].
    (* they meet: a byte in both *)
    set (x := Z.max o o'). assert (X1: o <= x < o + Z.of_nat (length vl) /\ o' <= x < o' + Z.of_nat n) by (unfold x; lia).
    destruct (loadbytes_nth _ _ _ _ _ (x - o') LD) as (mv & L1 & N1); [lia|]. replace (o' + (x - o')) with x in L1 by lia.
    pose proof (IN x mv ltac:(lia) L1) as N2. destruct (inj_nth _ _ _ _ _ N1) as [-> K1]. destruct INS as [NF|(q0 & v0 & -> & W)]; [exfalso; exact (NF _ _ _ _ N2)|].
    destruct (inj_nth _ _ _ _ _ N2) as [E K2]. injection E as <- <- E. unfold inj_value in *. rewrite inj_len in *. fold n in E, K2, W |- *. assert (o' = o) as -> by lia. exact W.
Qed.

Lemma sx_low n k: 0 <= k <= 4 -> Int64.unsigned (sx n) mod 256 ^ k = Int.unsigned n mod 256 ^ k.
Proof.
  intros B. assert (E: Int64.unsigned (sx n) mod Int.modulus = Int.unsigned n) by (rewrite <- Int.unsigned_repr_eq; f_equal; exact (lo_sx n)).
  rewrite <- E. symmetry. change Int.modulus with (256 ^ 4). replace 4 with (k + (4 - k)) by lia. rewrite Z.pow_add_r by lia. rewrite mod_mul by (apply pow256_pos; lia).
  rewrite Z.mul_comm, Z_mod_plus_full. apply Z.mod_mod. apply Z.pow_nonzero; lia.
Qed.
Lemma digit x y n i: 0 <= i < n -> x mod 256 ^ n = y mod 256 ^ n -> (x / 256 ^ i) mod 256 = (y / 256 ^ i) mod 256.
Proof.
  intros B E. assert (X: forall x, (x / 256 ^ i) mod 256 = ((x mod 256 ^ n) / 256 ^ i) mod 256).
  { intros u. replace n with (i + (1 + (n - i - 1))) by lia. rewrite !Z.pow_add_r by lia. change (256 ^ 1) with 256.
    rewrite mod_mul by (try apply Z.mul_pos_pos; try apply pow256_pos; lia). rewrite Z.add_comm, (Z.mul_comm (256 ^ i)), Z.div_add_l by (apply Z.pow_nonzero; lia).
    rewrite (Z.div_small (u mod 256 ^ i)), Z.add_0_r by (apply Z.mod_pos_bound, pow256_pos; lia). rewrite mod_mul by (try apply pow256_pos; lia). rewrite Z.mul_comm, Z_mod_plus_full, Z.mod_mod by lia. reflexivity. }
  rewrite (X x), (X y), E. reflexivity.
Qed.
(** the bytes that are written, as a number *)
Lemma flat_written pm a x n : flat (flat_write pm a (Z.of_nat n) x) a n = x mod 256 ^ Z.of_nat n.
Proof.
  assert (G: forall k j, (j + k = n)%nat -> flat (flat_write pm a (Z.of_nat n) x) (a + Z.of_nat j) k = (x / 256 ^ Z.of_nat j) mod 256 ^ Z.of_nat k).
  { induction k as [|k IH]; intros j J; [cbn; rewrite Z.mod_1_r; reflexivity|]. cbn [flat]. replace (a + Z.of_nat j + 1) with (a + Z.of_nat (S j)) by lia. rewrite IH by lia.
    unfold flat_write. destruct (zle a (a + Z.of_nat j)); [|lia]. destruct (zlt (a + Z.of_nat j) (a + Z.of_nat n)); [|lia]. cbn [andb proj_sumbool]. replace (a + Z.of_nat j - a) with (Z.of_nat j) by lia.
    rewrite !Nat2Z.inj_succ. replace (Z.succ (Z.of_nat j)) with (Z.of_nat j + 1) by lia. rewrite Z.pow_add_r by lia. change (256 ^ 1) with 256. rewrite <- Z.div_div by (try apply Z.pow_nonzero; lia).
    rewrite Z.pow_succ_r by lia. rewrite mod_mul by (try apply pow256_pos; lia). reflexivity. }
  pose proof (G n O eq_refl) as H. cbn [Z.of_nat] in H. rewrite Z.add_0_r in H. change (256 ^ 0) with 1 in H. rewrite Z.div_1_r in H. exact H.
Qed.
Lemma int_bytes_nth n : forall x k b, nth_error (bytes_of_int n x) k = Some b -> Byte.unsigned b = (x / 256 ^ Z.of_nat k) mod 256 /\ (k < n)%nat.
Proof.
  induction n as [|n IH]; intros x k b N; [destruct k; discriminate N|]. cbn [bytes_of_int] in N. destruct k as [|k]; cbn [nth_error] in N.
  - injection N as <-. change (256 ^ Z.of_nat 0) with 1. rewrite Z.div_1_r. split; [apply Byte.unsigned_repr_eq | lia].
  - destruct (IH _ _ _ N) as [E L]. split; [|lia]. rewrite E, Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite Z.div_div by (try apply pow256_pos; lia). reflexivity.
Qed.

Lemma bytes_nth l : forall j mv, nth_error (inj_bytes l) j = Some mv -> exists c, mv = Byte c /\ nth_error l j = Some c.
Proof. induction l as [|c l IH]; intros j mv N; [destruct j; discriminate N|]. destruct j as [|j]; cbn in N; [injection N as <-; exists c; auto | exact (IH _ _ N)]. Qed.
Lemma undef_nth n : forall j mv, nth_error (repeat Undef n) j = Some mv -> mv = Undef.
Proof. induction n as [|n IH]; intros j mv N; [destruct j; discriminate N|]. destruct j as [|j]; cbn in N; [congruence | exact (IH _ _ N)]. Qed.

(** What a store writes: [k] bytes of a number, nothing that is known, or a value as a whole *)
Lemma encoded ch v z : ch <> Mfloat32 -> ch <> Mfloat64 -> is_word v z ->
  (exists k x, encode_val ch v = inj_bytes (bytes_of_int k x) /\ size_chunk ch = Z.of_nat k /\ x mod 256 ^ Z.of_nat k = Int64.unsigned z mod 256 ^ Z.of_nat k) \/
  (exists k, encode_val ch v = repeat Undef k) \/ exists q, encode_val ch v = inj_value q v /\ size_chunk ch = Z.of_nat (size_quantity_nat q).
Proof.
  intros NS NF W. destruct v as [|n|n|f|f|b1 o1]; cbn [is_word] in W; destruct ch; cbn [encode_val]; change Archi.ptr64 with true; cbv iota; try congruence;
  first [ right; left; eexists; reflexivity | right; right; exists Q64; split; reflexivity | right; right; exists Q32; split; reflexivity
        | left; exists 1%nat, (Int.unsigned n); split; [reflexivity|]; split; [reflexivity|]; subst z; symmetry; apply (sx_low n 1); lia
        | left; exists 2%nat, (Int.unsigned n); split; [reflexivity|]; split; [reflexivity|]; subst z; symmetry; apply (sx_low n 2); lia
        | left; exists 4%nat, (Int.unsigned n); split; [reflexivity|]; split; [reflexivity|]; subst z; symmetry; apply (sx_low n 4); lia
        | left; exists 8%nat, (Int64.unsigned n); split; [reflexivity|]; split; [reflexivity|]; subst z; reflexivity ].
Qed.

Theorem real_store m pm ch b o v m' z: ch <> Mfloat32 -> ch <> Mfloat64 -> realizes base m -> real_image m pm -> Mem.store ch m b o v = Some m' -> is_word v z ->
  real_image m' (flat_write pm (base b + o) (size_chunk ch) (Int64.unsigned z)).
Proof.
  intros NS NF REAL IM ST W. apply Mem.store_storebytes in ST. assert (LN: length (encode_val ch v) = Z.to_nat (size_chunk ch)) by exact (encode_val_length ch v). pose proof (size_chunk_pos ch) as SP.
  eapply real_storebytes; [rewrite LN; lia | exact REAL | exact IM | exact ST | | |].
  - intros x OUT. rewrite LN, Z2Nat.id in OUT by lia. unfold flat_write. destruct (zle (base b + o) x); [|reflexivity]. destruct (zlt x (base b + o + size_chunk ch)); [lia | reflexivity].
  - intros j c N. destruct (encoded ch v z NS NF W) as [(k & x & E & K & M)|[(k & E)|(q & E & K)]]; rewrite E in N.
    + destruct (bytes_nth _ _ _ N) as (c' & EC & N'). injection EC as <-. destruct (int_bytes_nth _ _ _ _ N') as [U L]. unfold flat_write. rewrite K.
      destruct (zle _ _); [|lia]. destruct (zlt _ _); [|lia]. cbn [andb proj_sumbool]. replace (base b + o + Z.of_nat j - (base b + o)) with (Z.of_nat j) by lia. rewrite U. symmetry. apply digit with (Z.of_nat k); [lia | exact M].
    + apply undef_nth in N. discriminate N.
    + destruct (inj_nth _ _ _ _ _ N) as [H _]. discriminate H.
  - destruct (encoded ch v z NS NF W) as [(k & x & E & K & M)|[(k & E)|(q & E & K)]]; rewrite E.
    + left. intros j v0 q n N. destruct (bytes_nth _ _ _ N) as (c' & EC & _). discriminate EC.
    + left. intros j v0 q n N. apply undef_nth in N. discriminate N.
    + right. exists q, v. split; [reflexivity|]. exists z. split; [exact W|]. rewrite K. apply flat_written.
Qed.
End REAL.
