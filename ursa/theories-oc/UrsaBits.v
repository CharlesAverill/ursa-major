(** * Kôika bit vectors as integers

    [bz b] is the unsigned value of a Kôika bit vector (least significant
    bit first), [sv b] its two's-complement value. The lemmas give the
    value of each Kôika bit-vector primitive (slices, extensions,
    concatenation, arithmetic, bitwise operations, shifts, comparisons)
    in terms of [bz]/[sv], i.e. in the integer vocabulary of KIR.v. *)

From Stdlib Require Import ZArith Lia List Bool.
From Koika Require Import Vect Primitives PrimitiveProperties.
Import ListNotations.
Local Open Scope Z_scope.

(** * Bit vectors as integers *)

Fixpoint lz (l: list bool) : Z :=
  match l with
  | [] => 0
  | b :: l => Z.b2z b + 2 * lz l
  end.

Definition bz {sz} (b: bits sz) : Z := lz (vect_to_list b).

Lemma lz_range l: 0 <= lz l < 2 ^ Z.of_nat (List.length l).
Proof.
  induction l as [|b l IH]; cbn [lz List.length]. { cbn; lia. }
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. destruct b; cbn [Z.b2z]; lia.
Qed.

Lemma bz_to_N {sz} (b: bits sz): bz b = Z.of_N (Bits.to_N b).
Proof.
  unfold bz. induction sz as [|sz IH]; destruct b; [reflexivity|].
  change (lz (vhd :: vect_to_list vtl) = Z.of_N ((if vhd then 1 else 0) + 2 * Bits.to_N vtl)%N).
  cbn [lz]. rewrite IH. destruct vhd; cbn [Z.b2z]; lia.
Qed.

Lemma lz_app l1 l2: lz (l1 ++ l2) = lz l1 + 2 ^ Z.of_nat (List.length l1) * lz l2.
Proof.
  induction l1 as [|b l1 IH]; cbn [List.app lz List.length]. { cbn [Z.of_nat]. rewrite Z.pow_0_r. ring. }
  rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma lz_repeat_false n: lz (repeat false n) = 0.
Proof. induction n; cbn [repeat lz Z.b2z]; lia. Qed.

Lemma mod_double b x p: 0 <= b < 2 -> 0 < p -> (b + 2 * x) mod (2 * p) = b + 2 * (x mod p).
Proof.
  intros B P. pose proof (Z.mod_pos_bound x p P).
  symmetry. apply Z.mod_unique with (q := x / p). lia.
  pose proof (Z.div_mod x p ltac:(lia)) as D. set (q := x / p) in *. set (r := x mod p) in *.
  rewrite D at 1. ring.
Qed.

Lemma b2z_range b: 0 <= Z.b2z b < 2.
Proof. destruct b; cbn; lia. Qed.

Lemma pow2_pos n: 0 < 2 ^ Z.of_nat n.
Proof. apply Z.pow_pos_nonneg; lia. Qed.

Lemma lz_firstn n l: lz (firstn n l) = lz l mod 2 ^ Z.of_nat n.
Proof.
  revert l; induction n as [|n IH]; intros l.
  - cbn. rewrite Z.mod_1_r. reflexivity.
  - destruct l as [|b l]; cbn [firstn lz]. { rewrite Z.mod_0_l; auto. apply Z.pow_nonzero; lia. }
    rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r, mod_double; auto using b2z_range, pow2_pos; lia.
Qed.

Lemma div_double b x: 0 <= b < 2 -> (b + 2 * x) / 2 = x.
Proof. intros. symmetry. apply Z.div_unique with (r := b); lia. Qed.

Lemma lz_skipn n l: lz (skipn n l) = lz l / 2 ^ Z.of_nat n.
Proof.
  revert l; induction n as [|n IH]; intros l.
  - cbn. rewrite Z.div_1_r. reflexivity.
  - destruct l as [|b l]; cbn [skipn lz]. { rewrite Z.div_0_l; auto. apply Z.pow_nonzero; lia. }
    rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite Z.mul_comm, <- Z.div_div by (pose proof (pow2_pos n); lia).
    rewrite (Z.mul_comm (lz l) 2), div_double by apply b2z_range. reflexivity.
Qed.

Lemma lz_const_false n: lz (const n false) = 0.
Proof. induction n; cbn [const lz Z.b2z]; lia. Qed.

Lemma lz_const_true n: lz (const n true) = 2 ^ Z.of_nat n - 1.
Proof.
  induction n as [|n IH]; cbn [const lz Z.b2z]. reflexivity.
  rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma bz_range {sz} (b: bits sz): 0 <= bz b < 2 ^ Z.of_nat sz.
Proof. unfold bz. pose proof (lz_range (vect_to_list b)) as H. rewrite vect_to_list_length in H. exact H. Qed.

Lemma bz_cons {sz} h (t: bits sz): bz (Bits.cons h t) = Z.b2z h + 2 * bz t.
Proof. reflexivity. Qed.

Lemma bz_nil (b: bits 0): bz b = 0.
Proof. destruct b. reflexivity. Qed.

Lemma bz_of_N sz n: bz (Bits.of_N sz n) = Z.of_N n mod 2 ^ Z.of_nat sz.
Proof.
  rewrite bz_to_N, Bits.to_N_of_N_mod, N2Z.inj_mod, N2Z.inj_pow, nat_N_Z. reflexivity.
Qed.

Lemma bz_inj {sz} (a b: bits sz): bz a = bz b -> a = b.
Proof. rewrite !bz_to_N. intros E. apply Bits.to_N_inj. lia. Qed.

Lemma bz_slice {sz} ofs w (b: bits sz): bz (Bits.slice ofs w b) = (bz b / 2 ^ Z.of_nat ofs) mod 2 ^ Z.of_nat w.
Proof.
  unfold bz, Bits.slice, vect_extend_end_firstn, vect_extend_end.
  autorewrite with vect_to_list.
  rewrite lz_app, lz_const_false, Z.mul_0_r, Z.add_0_r, lz_firstn, lz_skipn. reflexivity.
Qed.

Lemma bz_extend_end {sz} (b: bits sz) w t:
  bz (Bits.extend_end b w t) = bz b + (if t then 2 ^ Z.of_nat sz * (2 ^ Z.of_nat (w - sz) - 1) else 0).
Proof.
  unfold bz, vect_extend_end. autorewrite with vect_to_list.
  rewrite lz_app, vect_to_list_length. destruct t; [rewrite lz_const_true | rewrite lz_const_false]; ring.
Qed.

Lemma bz_app {sz sz'} (a: bits sz) (b: bits sz'): bz (Bits.app a b) = bz a * 2 ^ Z.of_nat sz' + bz b.
Proof. rewrite !bz_to_N, Bits.to_N_app. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. reflexivity. Qed.

Lemma bz_neg {sz} (b: bits sz): bz (Bits.neg b) = 2 ^ Z.of_nat sz - 1 - bz b.
Proof.
  pose proof (bz_range b). rewrite !bz_to_N in *. rewrite Bits.to_N_neg.
  assert (P: (1 <= 2 ^ N.of_nat sz)%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_pow, nat_N_Z. cbn [Z.of_N]. pose proof (pow2_pos sz). lia. }
  assert (Q: (Bits.to_N b <= 2 ^ N.of_nat sz - 1)%N).
  { apply N2Z.inj_le. rewrite N2Z.inj_sub, N2Z.inj_pow, nat_N_Z by auto. cbn [Z.of_N]. lia. }
  rewrite !N2Z.inj_sub, N2Z.inj_pow, nat_N_Z by auto. reflexivity.
Qed.

Lemma bz_plus {sz} (a b: bits sz): bz (Bits.plus a b) = (bz a + bz b) mod 2 ^ Z.of_nat sz.
Proof. rewrite !bz_to_N, Bits.to_N_plus, N2Z.inj_mod, N2Z.inj_add, N2Z.inj_pow, nat_N_Z. reflexivity. Qed.

Lemma bz_minus {sz} (a b: bits sz): bz (Bits.minus a b) = (bz a - bz b) mod 2 ^ Z.of_nat sz.
Proof.
  pose proof (bz_range b). rewrite !bz_to_N in *. rewrite Bits.to_N_minus.
  rewrite N2Z.inj_mod, N2Z.inj_sub, N2Z.inj_add, N2Z.inj_pow.
  2: { apply N2Z.inj_le. rewrite N2Z.inj_add, N2Z.inj_pow. cbn [Z.of_N]. rewrite nat_N_Z. pose proof (N2Z.is_nonneg (Bits.to_N a)). lia. }
  cbn [Z.of_N]. rewrite nat_N_Z.
  replace (2 ^ Z.of_nat sz + Z.of_N (Bits.to_N a) - Z.of_N (Bits.to_N b))
    with (Z.of_N (Bits.to_N a) - Z.of_N (Bits.to_N b) + 1 * 2 ^ Z.of_nat sz) by ring.
  apply Z.mod_add. apply Z.pow_nonzero; lia.
Qed.

Lemma bz_mul {sz1 sz2} (a: bits sz1) (b: bits sz2): bz (Bits.mul a b) = bz a * bz b.
Proof.
  unfold Bits.mul. rewrite bz_of_N, N2Z.inj_mul, <- !bz_to_N.
  apply Z.mod_small. pose proof (bz_range a). pose proof (bz_range b).
  rewrite Nat2Z.inj_add, Z.pow_add_r by lia. nia.
Qed.

(** Bitwise operations *)

Lemma testbit_cons h x n: 0 <= n ->
  Z.testbit (Z.b2z h + 2 * x) n = if Z.eqb n 0 then h else Z.testbit x (Z.pred n).
Proof.
  intros N. destruct (Z.eqb_spec n 0).
  - subst. destruct h; cbn [Z.b2z].
    + rewrite Z.add_comm. apply Z.testbit_odd_0.
    + rewrite Z.add_0_l. apply Z.testbit_even_0.
  - replace n with (Z.succ (Z.pred n)) at 1 by lia.
    destruct h; cbn [Z.b2z].
    + rewrite Z.add_comm. apply Z.testbit_odd_succ. lia.
    + rewrite Z.add_0_l. apply Z.testbit_even_succ. lia.
Qed.

Lemma bitwise_cons (f: bool -> bool -> bool) (F: Z -> Z -> Z)
  (FS: forall a b n, 0 <= n -> Z.testbit (F a b) n = f (Z.testbit a n) (Z.testbit b n)) h1 h2 x y:
  F (Z.b2z h1 + 2 * x) (Z.b2z h2 + 2 * y) = Z.b2z (f h1 h2) + 2 * F x y.
Proof.
  apply Z.bits_inj'. intros n N. rewrite FS, !testbit_cons by auto.
  destruct (Z.eqb_spec n 0); auto. rewrite FS; auto. lia.
Qed.

Lemma bz_map2 (f: bool -> bool -> bool) (F: Z -> Z -> Z)
  (FS: forall a b n, 0 <= n -> Z.testbit (F a b) n = f (Z.testbit a n) (Z.testbit b n))
  (F0: F 0 0 = 0) {sz} (a b: bits sz):
  bz (Bits.map2 f a b) = F (bz a) (bz b).
Proof.
  induction sz as [|sz IH]; destruct a, b. { cbn. rewrite F0. reflexivity. }
  change (Z.b2z (f vhd vhd0) + 2 * bz (Bits.map2 f vtl vtl0) =
          F (Z.b2z vhd + 2 * bz vtl) (Z.b2z vhd0 + 2 * bz vtl0)).
  rewrite IH. symmetry. apply bitwise_cons; auto.
Qed.

Lemma bz_and {sz} (a b: bits sz): bz (Bits.and a b) = Z.land (bz a) (bz b).
Proof. apply bz_map2; [intros; apply Z.land_spec | reflexivity]. Qed.
Lemma bz_or {sz} (a b: bits sz): bz (Bits.or a b) = Z.lor (bz a) (bz b).
Proof. apply bz_map2; [intros; apply Z.lor_spec | reflexivity]. Qed.
Lemma bz_xor {sz} (a b: bits sz): bz (Bits.xor a b) = Z.lxor (bz a) (bz b).
Proof. apply bz_map2; [intros; apply Z.lxor_spec | reflexivity]. Qed.

(** Shifts *)

Lemma bz_snoc {sz} t (v: bits sz): bz (vect_snoc t v) = bz v + 2 ^ Z.of_nat sz * Z.b2z t.
Proof.
  induction sz as [|sz IH]; destruct v. { change (Z.b2z t + 2 * 0 = 0 + 1 * Z.b2z t). ring. }
  change (Z.b2z vhd + 2 * bz (vect_snoc t vtl) = Z.b2z vhd + 2 * bz vtl + 2 ^ Z.of_nat (S sz) * Z.b2z t).
  rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma bz_lsr1 {sz} (b: bits sz): bz (Bits.lsr1 b) = bz b / 2.
Proof.
  destruct sz as [|sz]. { rewrite !bz_nil. reflexivity. }
  destruct b. change (bz (vect_snoc false vtl) = (Z.b2z vhd + 2 * bz vtl) / 2).
  rewrite bz_snoc, div_double by apply b2z_range. cbn [Z.b2z]. ring.
Qed.

Lemma bz_lsr {sz} n (b: bits sz): bz (Bits.lsr n b) = bz b / 2 ^ Z.of_nat n.
Proof.
  unfold Bits.lsr. revert b; induction n as [|n IH]; intros b.
  - cbn. rewrite Z.div_1_r. reflexivity.
  - cbn [vect_dotimes]. rewrite IH, bz_lsr1, Z.div_div, Nat2Z.inj_succ, Z.pow_succ_r by (try apply pow2_pos; lia).
    rewrite Z.mul_comm. reflexivity.
Qed.

Lemma bz_lsl {sz} n (b: bits sz): bz (Bits.lsl n b) = (bz b * 2 ^ Z.of_nat n) mod 2 ^ Z.of_nat sz.
Proof.
  rewrite !bz_to_N. unfold Bits.lsl. rewrite to_N_dotimes_lsl.
  rewrite N2Z.inj_mod, N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z. reflexivity.
Qed.

(** The sign bit and the two's-complement reading *)

Lemma msb_snoc {sz} t (v: bits sz): Bits.msb (vect_snoc t v) = t.
Proof.
  induction sz as [|sz IH]; destruct v; [reflexivity|].
  change (Bits.msb (vect_snoc t vtl) = t). apply IH.
Qed.

Lemma bz_msb {sz} (b: bits (S sz)): Z.b2z (Bits.msb b) = bz b / 2 ^ Z.of_nat sz.
Proof.
  induction sz as [|sz IH]; destruct b as [h t].
  - destruct t. change (Z.b2z h = (Z.b2z h + 2 * 0) / 1). rewrite Z.div_1_r. ring.
  - change (Z.b2z (Bits.msb t) = (Z.b2z h + 2 * bz t) / 2 ^ Z.of_nat (S sz)).
    rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r, <- Z.div_div, div_double by (try apply b2z_range; try apply pow2_pos; lia).
    reflexivity.
Qed.

Definition sv {sz} (b: bits sz) : Z := bz b - 2 ^ Z.of_nat sz * Z.b2z (Bits.msb b).

Lemma sv_mod {sz} (b: bits sz): sv b mod 2 ^ Z.of_nat sz = bz b.
Proof.
  unfold sv. replace (bz b - 2 ^ Z.of_nat sz * Z.b2z (Bits.msb b))
    with (bz b + (- Z.b2z (Bits.msb b)) * 2 ^ Z.of_nat sz) by ring.
  rewrite Z.mod_add by (apply Z.pow_nonzero; lia). apply Z.mod_small. apply bz_range.
Qed.

Lemma sv_asr1 {sz} (b: bits sz): sv (Bits.asr1 b) = sv b / 2.
Proof.
  destruct sz as [|sz]. { unfold sv. rewrite !bz_nil. reflexivity. }
  destruct b as [h t].
  change (sv (vect_snoc (Bits.msb (Bits.cons h t)) t) = sv (Bits.cons h t) / 2).
  set (m := Bits.msb (Bits.cons h t)).
  unfold sv at 1. rewrite msb_snoc, bz_snoc. fold m.
  unfold sv. fold m. change (bz (Bits.cons h t)) with (Z.b2z h + 2 * bz t).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  replace (Z.b2z h + 2 * bz t - 2 * 2 ^ Z.of_nat sz * Z.b2z m)
    with (Z.b2z h + 2 * (bz t - 2 ^ Z.of_nat sz * Z.b2z m)) by ring.
  rewrite div_double by apply b2z_range. ring.
Qed.

Lemma sv_asr {sz} n (b: bits sz): sv (Bits.asr n b) = sv b / 2 ^ Z.of_nat n.
Proof.
  unfold Bits.asr. revert b; induction n as [|n IH]; intros b.
  - cbn. rewrite Z.div_1_r. reflexivity.
  - cbn [vect_dotimes]. rewrite IH, sv_asr1, Z.div_div, Nat2Z.inj_succ, Z.pow_succ_r by (try apply pow2_pos; lia).
    rewrite Z.mul_comm. reflexivity.
Qed.

Lemma bz_asr {sz} n (b: bits sz): bz (Bits.asr n b) = (sv b / 2 ^ Z.of_nat n) mod 2 ^ Z.of_nat sz.
Proof. rewrite <- sv_asr. symmetry. apply sv_mod. Qed.

Lemma to_2cZ_sv {sz} (b: bits sz): Bits.to_2cZ b = sv b.
Proof.
  unfold Bits.to_2cZ, sv. pose proof (bz_neg b) as NG. rewrite !bz_to_N in NG. rewrite !bz_to_N.
  destruct (Bits.msb b); cbn [Z.b2z].
  - destruct (Bits.to_N (Bits.neg b)) as [|x] eqn:E; cbn [Z.of_N] in NG; [lia|].
    replace (Z.neg (Pos.succ x)) with (- Z.pos x - 1) by (rewrite <- Pos2Z.opp_pos, Pos2Z.inj_succ; lia). lia.
  - destruct (Bits.to_N b); cbn [Z.of_N]; lia.
Qed.

Lemma sv_cases {sz} (b: bits (S sz)):
  sv b = if Z.ltb (bz b) (2 ^ Z.of_nat sz) then bz b else bz b - 2 ^ Z.of_nat (S sz).
Proof.
  unfold sv. pose proof (bz_msb b). pose proof (bz_range b). pose proof (pow2_pos sz).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in * by lia.
  destruct (Z.ltb_spec (bz b) (2 ^ Z.of_nat sz)).
  - rewrite Z.div_small in H by lia. rewrite H. ring.
  - assert (bz b / 2 ^ Z.of_nat sz = 1).
    { symmetry. apply Z.div_unique with (r := bz b - 2 ^ Z.of_nat sz); lia. }
    rewrite H3 in H. rewrite H. ring.
Qed.

Lemma bz_sext {sz} (b: bits sz) w:
  bz (Bits.extend_end b w (Bits.msb b)) = sv b mod 2 ^ Z.of_nat (Nat.max sz w).
Proof.
  rewrite bz_extend_end. pose proof (bz_range b) as R.
  destruct (Nat.le_ge_cases sz w) as [L|L].
  - rewrite Nat.max_r by auto. unfold sv.
    assert (E: 2 ^ Z.of_nat w = 2 ^ Z.of_nat sz * 2 ^ Z.of_nat (w - sz)).
    { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite E. pose proof (pow2_pos sz). pose proof (pow2_pos (w - sz)).
    destruct (Bits.msb b); cbn [Z.b2z].
    + apply Z.mod_unique with (q := -1); nia.
    + rewrite Z.mod_small; nia.
  - rewrite Nat.max_l by auto. replace (w - sz)%nat with 0%nat by lia. cbn [Z.of_nat].
    rewrite sv_mod. destruct (Bits.msb b); cbn; ring.
Qed.

(** One-bit results *)

Lemma bz_bit (x: bool): bz (Bits.cons x Bits.nil) = Z.b2z x.
Proof. change (Z.b2z x + 2 * 0 = Z.b2z x). ring. Qed.

Lemma beq_bits {sz} (a b: bits sz): EqDec.beq_dec a b = Z.eqb (bz a) (bz b).
Proof.
  destruct (EqDec.beq_dec a b) eqn:E; symmetry.
  - apply EqDec.beq_dec_iff in E. subst. apply Z.eqb_refl.
  - apply EqDec.beq_dec_false_iff in E. apply Z.eqb_neq. intros X. apply E. apply bz_inj; auto.
Qed.

Lemma unsigned_cmp {sz} (a b: bits sz):
  N.compare (Bits.to_N a) (Bits.to_N b) = Z.compare (bz a) (bz b).
Proof. rewrite !bz_to_N. symmetry. apply N2Z.inj_compare. Qed.

Lemma signed_cmp {sz} (a b: bits sz):
  Z.compare (Bits.to_2cZ a) (Bits.to_2cZ b) = Z.compare (sv a) (sv b).
Proof. rewrite !to_2cZ_sv. reflexivity. Qed.

Lemma lor_shiftl x y k: 0 <= k -> 0 <= y < 2 ^ k -> Z.lor (Z.shiftl x k) y = x * 2 ^ k + y.
Proof.
  intros K Y.
  assert (L: Z.land (Z.shiftl x k) y = 0).
  { apply Z.bits_inj'. intros i I. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.ltb_spec i k).
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - replace (Z.testbit y i) with false; [apply andb_false_r|].
      symmetry. destruct (Z.eq_dec y 0). { subst. apply Z.bits_0. }
      apply Z.bits_above_log2; [lia|]. assert (Z.log2 y < k) by (apply Z.log2_lt_pow2; lia). lia. }
  rewrite <- Z.lxor_lor by auto. rewrite <- Z.add_nocarry_lxor by auto.
  rewrite Z.shiftl_mul_pow2 by auto. reflexivity.
Qed.
