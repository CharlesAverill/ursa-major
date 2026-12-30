(** What is in the memory of a real RISC-V machine.

    [image] (UrsaFlat.v) has a saved number of 32 bits with zeros above, and a saved return address as the function's address and a number of
    instructions.  A real machine has the sign, and the address of a byte.  Here is the memory that it has. *)
From Stdlib Require Import ZArith Lia List.
From compcert Require Import Coqlib Integers Values AST Memory Memdata Floats.
From compcert.ursa Require Import UrsaCircuit UrsaFlat UrsaAdapterData.
Require Import RVP.Words.
Import ListNotations.
Local Transparent Archi.ptr64.

Section REAL.
Variable base: Values.block -> Z.
(** where a pointer points *)
Variable at_: Values.block -> ptrofs -> int64.

(** The word of a register that holds [v]; none for a floating-point number, which this file does not follow. *)
Definition word_of (v: val) : option int64 := match v with
  | Vint n => Some (sx n) | Vlong n => Some n | Vptr b o => Some (at_ b o) | _ => None end.
Definition is_word (v: val) (z: int64) : Prop := match word_of v with Some w => z = w | None => True end.

Definition rbyte (mv: memval) (c: Z) : Prop := match mv with
  | Undef => True | Byte b => c = Byte.unsigned b
  | Fragment v q n => match word_of v with None => True | Some z => c = (Int64.unsigned z / 256 ^ (Z.of_nat (size_quantity_nat q) - 1 - Z.of_nat n)) mod 256 end end.
Definition real_image (m: mem) (pm: Z -> Z) : Prop := forall b o mv, Mem.loadbytes m b o 1 = Some [mv] -> rbyte mv (pm (base b + o)).
Fixpoint rmatch (vl: list memval) (pm: Z -> Z) (a: Z) : Prop := match vl with [] => True | mv :: vl => rbyte mv (pm a) /\ rmatch vl pm (a + 1) end.

Lemma real_bytes m pm b vl: real_image m pm -> forall o, Mem.loadbytes m b o (Z.of_nat (length vl)) = Some vl -> rmatch vl pm (base b + o).
Proof.
  intros I. induction vl as [|mv vl IH]; intros o LB; [exact Logic.I|]. cbn [length] in LB. rewrite Nat2Z.inj_succ in LB.
  replace (Z.succ (Z.of_nat (length vl))) with (1 + Z.of_nat (length vl)) in LB by lia.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ LB) as (l1 & l2 & L1 & L2 & E); [lia | lia |].
  pose proof (Mem.loadbytes_length _ _ _ _ _ L1) as N1. destruct l1 as [|x [|]]; try discriminate N1. cbn in E. injection E as -> ->.
  split; [exact (I _ _ _ L1)|]. replace (base b + o + 1) with (base b + (o + 1)) by lia. exact (IH _ L2).
Qed.

Lemma real_flat_bytes pm vl: forall bl a, proj_bytes vl = Some bl -> rmatch vl pm a -> flat pm a (length vl) = int_of_bytes bl.
Proof.
  induction vl as [|mv vl IH]; intros bl a PB M; cbn in PB; [inv PB; reflexivity|].
  destruct mv as [|x|]; try discriminate. destruct (proj_bytes vl) as [bl'|] eqn:P; [|discriminate]. inv PB.
  destruct M as [M1 M2]. cbn in M1. cbn [length flat int_of_bytes]. rewrite M1, (IH bl' _ eq_refl M2). lia.
Qed.

Lemma real_flat_fragments pm v z q n: word_of v = Some z -> forall vl a, (n <= size_quantity_nat q)%nat -> check_value n v q vl = true -> rmatch vl pm a ->
  length vl = n /\ flat pm a n = (Int64.unsigned z / 256 ^ (Z.of_nat (size_quantity_nat q) - Z.of_nat n)) mod 256 ^ Z.of_nat n.
Proof.
  intros W. induction n as [|n IH]; intros vl a LE CK M.
  - destruct vl; [|discriminate]. split; [reflexivity|]. cbn. rewrite Z.mod_1_r. reflexivity.
  - cbn [check_value] in CK. destruct vl as [|mv vl]; [discriminate|]. destruct mv as [| |v' q' n']; try discriminate.
    apply andb_prop in CK. destruct CK as [CK C4]. apply andb_prop in CK. destruct CK as [CK C3]. apply andb_prop in CK. destruct CK as [C1 C2].
    destruct (Val.eq v v'); [|discriminate]. destruct (quantity_eq q q'); [|discriminate]. apply Nat.eqb_eq in C3. subst v' q' n'. destruct M as [M1 M2]. cbn [rbyte] in M1. rewrite W in M1.
    destruct (IH vl (a + 1) ltac:(lia) C4 M2) as [LN F]. split; [cbn; congruence|].
    cbn [flat]. rewrite M1, F. rewrite !Nat2Z.inj_succ. set (N := Z.of_nat n) in *. set (Q := Z.of_nat (size_quantity_nat q)) in *. assert (0 <= N) by (unfold N; lia). assert (Z.succ N <= Q) by (unfold N, Q; lia).
    replace (Q - 1 - N) with (Q - Z.succ N) by lia. replace (Q - N) with ((Q - Z.succ N) + 1) by lia.
    rewrite (Z.pow_add_r 256 (Q - Z.succ N) 1) by lia. rewrite <- Z.div_div by (try apply Z.pow_nonzero; lia). change (256 ^ 1) with 256.
    replace (256 ^ Z.succ N) with (256 * 256 ^ N) by (rewrite Z.pow_succ_r by lia; reflexivity). rewrite mod_mul by (try apply pow256_pos; lia). reflexivity.
Qed.

(** *** Loads *)
Definition ext (ch: memory_chunk) (z: Z) : int64 := match ch with
  | Mint8signed => sx (Int.sign_ext 8 (Int.repr z)) | Mint8unsigned | Mbool => sx (Int.zero_ext 8 (Int.repr z))
  | Mint16signed => sx (Int.sign_ext 16 (Int.repr z)) | Mint16unsigned => sx (Int.zero_ext 16 (Int.repr z))
  | Mint32 | Many32 | Mfloat32 => sx (Int.repr z) | _ => Int64.repr z end.

Lemma frag_word pm q vl a z: rmatch vl pm a -> word_of (proj_value q vl) = Some z -> length vl = size_quantity_nat q /\ flat pm a (length vl) = Int64.unsigned z mod 256 ^ Z.of_nat (size_quantity_nat q).
Proof.
  intros M W. unfold proj_value in W. destruct vl as [|[| |v q' n] vl]; try discriminate W. destruct (check_value _ _ _ _) eqn:CK; [|discriminate W].
  destruct (real_flat_fragments pm v z q _ W _ a (Nat.le_refl _) CK M) as [LN F]. split; [exact LN|]. rewrite LN, F, Z.sub_diag. change (256 ^ 0) with 1. rewrite Z.div_1_r. reflexivity.
Qed.

Theorem real_load m pm ch b o v: ch <> Mbool -> real_image m pm -> Mem.load ch m b o = Some v -> is_word v (ext ch (flat pm (base b + o) (Z.to_nat (size_chunk ch)))).
Proof.
  intros NB IM LD. destruct (Mem.load_loadbytes _ _ _ _ _ LD) as (vl & LB & E). pose proof (size_chunk_pos ch).
  assert (LN: length vl = Z.to_nat (size_chunk ch)) by exact (Mem.loadbytes_length _ _ _ _ _ LB).
  assert (M: rmatch vl pm (base b + o)) by (apply (real_bytes m); [exact IM|]; rewrite LN, Z2Nat.id by lia; exact LB).
  rewrite <- LN. subst v. unfold is_word, decode_val. destruct (proj_bytes vl) as [bl|] eqn:PB.
  - rewrite (real_flat_bytes _ _ _ _ PB M). change (decode_int bl) with (int_of_bytes (rev_if_be bl)). change (rev_if_be bl) with bl. destruct ch; try congruence; cbn; try exact Logic.I; try reflexivity.
    all: try congruence. all: try (exfalso; congruence).
  - destruct ch; try congruence; try exact Logic.I; change Archi.ptr64 with true; cbv iota.
    all: match goal with |- context [proj_value ?q ?l] => let z := fresh "z" in let W := fresh "W" in let F := fresh "F" in destruct (word_of (proj_value q l)) as [z|] eqn:W; [match goal with M: rmatch l _ _ |- _ => destruct (frag_word _ q l _ z M W) as [_ F] end; rewrite F|]; destruct (proj_value q l) as [| | | | |]; cbn in *; try discriminate W; try exact Logic.I; try (injection W as <-) end.
   all: cbn [ext].
    all: try (change (256 ^ 8) with Int64.modulus; rewrite <- Int64.unsigned_repr_eq, !Int64.repr_unsigned; reflexivity).
  change 4294967296 with Int.modulus. f_equal. rewrite <- Int.unsigned_repr_eq, Int.repr_unsigned. exact (lo_sx i).
Qed.

(** *** Stores, but of the floating-point instructions *)
Theorem real_storebytes m b o vl m' pm pm': realizes base m -> real_image m pm -> Mem.storebytes m b o vl = Some m' ->
  (forall z, ~ (base b + o <= z < base b + o + Z.of_nat (length vl)) -> pm' z = pm z) -> rmatch vl pm' (base b + o) -> real_image m' pm'.
Proof.
  intros REAL IM ST OUT IN b' o' mv LD.
  assert (RN: forall vl a k mv, rmatch vl pm' a -> nth_error vl k = Some mv -> rbyte mv (pm' (a + Z.of_nat k))).
  { clear. induction vl as [|x vl IH]; intros a k mv M N; [destruct k; discriminate|]. destruct M as [M1 M2]. destruct k as [|k]; cbn [nth_error] in N.
    - injection N as <-. rewrite Z.add_0_r. exact M1.
    - rewrite Nat2Z.inj_succ. replace (a + Z.succ (Z.of_nat k)) with (a + 1 + Z.of_nat k) by lia. exact (IH _ _ _ M2 N). }
  destruct (eq_block b' b) as [->|NE].
  - destruct (zle o o'); [destruct (zlt o' (o + Z.of_nat (length vl)))|].
    + pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ ST) as SM. destruct (loadbytes_nth _ _ _ _ _ (o' - o) SM) as (mv' & L' & N); [lia|].
      replace (o + (o' - o)) with o' in L' by lia. rewrite LD in L'. injection L' as <-. pose proof (RN _ _ _ _ IN N) as B. rewrite Z2Nat.id in B by lia.
      replace (base b + o + (o' - o)) with (base b + o') in B by lia. exact B.
    + rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ ST) in LD by lia. rewrite OUT by lia. exact (IM _ _ _ LD).
    + rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ ST) in LD by lia. rewrite OUT by lia. exact (IM _ _ _ LD).
  - rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ ST) in LD by (auto; lia). rewrite OUT; [exact (IM _ _ _ LD)|]. intros R.
    assert (V1: Mem.valid_pointer m b' o' = true) by (apply Mem.valid_pointer_nonempty_perm; apply Mem.perm_implies with Readable; [apply (Mem.loadbytes_range_perm _ _ _ _ _ LD); lia | constructor]).
    assert (V2: Mem.valid_pointer m b (base b' + o' - base b) = true) by (apply Mem.valid_pointer_nonempty_perm; apply Mem.perm_implies with Writable; [apply (Mem.storebytes_range_perm _ _ _ _ _ ST); lia | constructor]).
    apply (real_disjoint _ _ REAL b' o' b _ NE V1 V2). lia.
Qed.

(** Bytes that are no fragments, and the same bytes from another number *)
Lemma plain vl pm a: Forall (fun mv => match mv with Fragment _ _ _ => False | _ => True end) vl -> bytes_match base vl pm a -> rmatch vl pm a.
Proof. revert a. induction vl as [|mv vl IH]; intros a F M; [exact Logic.I|]. inv F. destruct M as [M1 M2]. split; [destruct mv; [exact Logic.I | exact M1 | contradiction] | auto]. Qed.
Lemma rmatch_ext vl p q a: rmatch vl p a -> (forall z, a <= z < a + Z.of_nat (length vl) -> p z = q z) -> rmatch vl q a.
Proof.
  revert a. induction vl as [|mv vl IH]; intros a M E; [exact Logic.I|]. destruct M as [M1 M2]. cbn [length] in E. rewrite Nat2Z.inj_succ in E.
  split; [rewrite <- E by lia; exact M1 | apply IH; [exact M2 | intros z B; apply E; lia]].
Qed.
Lemma digit x y n i: 0 <= i < n -> x mod 256 ^ n = y mod 256 ^ n -> (x / 256 ^ i) mod 256 = (y / 256 ^ i) mod 256.
Proof.
  intros B E. assert (X: forall x, (x / 256 ^ i) mod 256 = ((x mod 256 ^ n) / 256 ^ i) mod 256).
  { intros u. replace n with (i + (1 + (n - i - 1))) by lia. rewrite !Z.pow_add_r by lia. change (256 ^ 1) with 256.
    rewrite mod_mul by (try apply Z.mul_pos_pos; try apply pow256_pos; lia). rewrite Z.add_comm, (Z.mul_comm (256 ^ i)), Z.div_add_l by (apply Z.pow_nonzero; lia).
    rewrite (Z.div_small (u mod 256 ^ i)), Z.add_0_r by (apply Z.mod_pos_bound, pow256_pos; lia). rewrite mod_mul by (try apply pow256_pos; lia). rewrite Z.mul_comm, Z_mod_plus_full, Z.mod_mod by lia. reflexivity. }
  rewrite (X x), (X y), E. reflexivity.
Qed.
Lemma whole v z q pm a: word_of v = Some z -> forall n k, (n <= size_quantity_nat q)%nat -> k = Z.of_nat (size_quantity_nat q) - Z.of_nat n ->
  rmatch (inj_value_rec n v q) (flat_write pm a (Z.of_nat (size_quantity_nat q)) (Int64.unsigned z)) (a + k).
Proof.
  intros W. induction n as [|n IH]; intros k LE K; [exact Logic.I|]. rewrite Nat2Z.inj_succ in K. cbn [inj_value_rec rmatch]. split.
  - cbn [rbyte]. rewrite W. unfold flat_write. destruct (zle a (a + k)); [|lia]. destruct (zlt (a + k) _); [|lia]. cbn. do 2 f_equal. f_equal. lia.
  - replace (a + k + 1) with (a + (k + 1)) by lia. apply IH; lia.
Qed.
Lemma sx_low n k: 0 <= k <= 4 -> Int64.unsigned (sx n) mod 256 ^ k = Int.unsigned n mod 256 ^ k.
Proof.
  intros B. assert (E: Int64.unsigned (sx n) mod Int.modulus = Int.unsigned n) by (rewrite <- Int.unsigned_repr_eq; f_equal; exact (lo_sx n)).
  rewrite <- E. symmetry. change Int.modulus with (256 ^ 4). replace 4 with (k + (4 - k)) by lia. rewrite Z.pow_add_r by lia. rewrite mod_mul by (apply pow256_pos; lia).
  rewrite Z.mul_comm, Z_mod_plus_full. apply Z.mod_mod. apply Z.pow_nonzero; lia.
Qed.

Theorem real_store m pm ch b o v m' z: ch <> Mfloat32 -> ch <> Mfloat64 -> realizes base m -> real_image m pm -> Mem.store ch m b o v = Some m' -> is_word v z ->
  real_image m' (flat_write pm (base b + o) (size_chunk ch) (Int64.unsigned z)).
Proof.
  intros NS NF REAL IM ST W. apply Mem.store_storebytes in ST. eapply real_storebytes; [exact REAL | exact IM | exact ST | |].
  - intros x OUT. rewrite encode_val_length, <- size_chunk_conv in OUT. unfold flat_write. destruct (zle (base b + o) x); [|reflexivity]. destruct (zlt x (base b + o + size_chunk ch)); [lia | reflexivity].
  - set (a := base b + o). clearbody a. clear - W base NS NF. pose proof (match_encode base pm a ch v) as ME.
    assert (PL: forall l, Forall (fun mv => match mv with Fragment _ _ _ => False | _ => True end) (inj_bytes l)) by (induction l; constructor; [exact Logic.I | assumption]).
    assert (UN: forall n, Forall (fun mv => match mv with Fragment _ _ _ => False | _ => True end) (repeat Undef n)) by (induction n; constructor; [exact Logic.I | assumption]).
    assert (US: forall n q, rmatch (repeat Undef n) q a) by (intros n q; apply plain; [apply UN | apply match_undef]).
    assert (NW: forall q n k p, word_of v = None -> rmatch (inj_value_rec n v q) p k) by (intros q n k p NO; revert k; induction n; intros k; cbn; [exact Logic.I | split; [rewrite NO; exact Logic.I | apply IHn]]).
    assert (WH: forall q w, word_of v = Some w -> z = w -> rmatch (inj_value q v) (flat_write pm a (Z.of_nat (size_quantity_nat q)) (Int64.unsigned z)) a).
    { intros q w Wd ->. unfold inj_value. pose proof (whole v w q pm a Wd (size_quantity_nat q) 0 (Nat.le_refl _) ltac:(lia)) as X. rewrite Z.add_0_r in X. exact X. }
    unfold is_word in W.
    destruct v as [|n|n|f|f|bl ofs]; cbn [word_of] in *.
    + destruct ch; first [apply US | apply NW; reflexivity].
    + assert (SM: forall k l, 0 <= k <= 4 -> Z.of_nat (length (inj_bytes l)) = k -> bytes_match base (inj_bytes l) (flat_write pm a k (Int.unsigned n)) a -> rmatch (inj_bytes l) (flat_write pm a k (Int64.unsigned z)) a).
      { intros k l K LN X. eapply rmatch_ext; [apply plain; [apply PL | exact X]|]. intros y Y. rewrite LN in Y. unfold flat_write. destruct (zle a y); [|reflexivity]. destruct (zlt y (a + k)); [|reflexivity]. cbn.
        apply digit with k; [lia|]. rewrite W. symmetry. apply sx_low. exact K. }
      destruct ch; cbn [encode_val size_chunk] in *; try apply US; try (exact (WH Q32 _ eq_refl W)); try (exact (WH Q64 _ eq_refl W)); (apply SM; [lia | reflexivity | exact ME]).
    + subst z. destruct ch; cbn [encode_val size_chunk] in *; try apply US; try (exact (WH Q32 _ eq_refl eq_refl)); try (exact (WH Q64 _ eq_refl eq_refl)). apply plain; [apply PL | exact ME].
    + destruct ch; cbn [encode_val size_chunk] in *; first [apply US | apply NW; reflexivity | congruence].
    + destruct ch; cbn [encode_val size_chunk] in *; first [apply US | apply NW; reflexivity | congruence].
    + destruct ch; cbn [encode_val size_chunk] in *; change Archi.ptr64 with true in *; cbv iota in *; try apply US; try (exact (WH Q32 _ eq_refl W)); try (exact (WH Q64 _ eq_refl W)).
Qed.
End REAL.
