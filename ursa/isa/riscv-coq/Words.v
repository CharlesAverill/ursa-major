(** Words of riscv-coq, and CompCert's integers *)
From Stdlib Require Import ZArith Lia Zmod Bits.
From compcert Require Import Coqlib Integers Values AST.
Require Import coqutil.Z.BitOps.
Notation word := (bits 64).
Definition M := 18446744073709551616.
Lemma M_eq : 2^64 = M. Proof. reflexivity. Qed.
Definition L (w: word) : int64 := Int64.repr (Zmod.unsigned w).

Lemma ubound (w: word) : 0 <= Zmod.unsigned w < Int64.modulus.
Proof. pose proof (Zmod.unsigned_pos_bound w). change (2^64) with Int64.modulus in *. assert (0 < Int64.modulus) by reflexivity. lia. Qed.
Lemma L_unsigned w : Int64.unsigned (L w) = Zmod.unsigned w.
Proof. unfold L. rewrite Int64.unsigned_repr_eq. apply Z.mod_small, ubound. Qed.
Lemma L_mod z : Int64.repr (z mod 2^64) = Int64.repr z.
Proof. change (2^64) with Int64.modulus. apply Int64.eqm_samerepr. apply Int64.eqm_sym. apply Zbits.eqmod_mod. reflexivity. Qed.
Lemma L_of_Z z : L (Zmod.of_Z (2^64) z) = Int64.repr z.
Proof. unfold L. rewrite Zmod.unsigned_of_Z. apply L_mod. Qed.
Lemma sbound (w: word) : -9223372036854775808 <= Zmod.signed w <= 9223372036854775807.
Proof. pose proof (Zmod.signed_pos_bound w eq_refl) as B. set (z := Zmod.signed w) in *. clearbody z. change (2^64) with 18446744073709551616 in B. lia. Qed.
Lemma L_signed w : Int64.signed (L w) = Zmod.signed w.
Proof.
  assert (E: L w = Int64.repr (Zmod.signed w)) by (unfold L; rewrite <- Zmod.mod_signed; apply L_mod).
  rewrite E. apply Int64.signed_repr. exact (sbound w).
Qed.

Lemma L_add x y : L (Zmod.add x y) = Int64.add (L x) (L y).
Proof. unfold L at 1. rewrite Zmod.unsigned_add, L_mod. unfold Int64.add. rewrite !L_unsigned. reflexivity. Qed.
Lemma L_sub x y : L (Zmod.sub x y) = Int64.sub (L x) (L y).
Proof. unfold L at 1. rewrite Zmod.unsigned_sub, L_mod. unfold Int64.sub. rewrite !L_unsigned. reflexivity. Qed.
Lemma L_xor x y : L (Zmod.xor x y) = Int64.xor (L x) (L y).
Proof. unfold L at 1. rewrite bits.unsigned_xor. unfold Int64.xor. rewrite !L_unsigned. reflexivity. Qed.
Lemma L_or x y : L (Zmod.or x y) = Int64.or (L x) (L y).
Proof. unfold L at 1. rewrite bits.unsigned_or. unfold Int64.or. rewrite !L_unsigned. reflexivity. Qed.
Lemma L_and x y : L (Zmod.and x y) = Int64.and (L x) (L y).
Proof. unfold L at 1. rewrite bits.unsigned_and. unfold Int64.and. rewrite !L_unsigned. reflexivity. Qed.
Lemma small64 n : 0 <= n < 64 -> Int64.unsigned (Int64.repr n) = n.
Proof. intros. rewrite Int64.unsigned_repr_eq. apply Z.mod_small. change Int64.modulus with 18446744073709551616. lia. Qed.
Lemma L_sll x n : 0 <= n < 64 -> L (Zmod.slu x n) = Int64.shl (L x) (Int64.repr n).
Proof. intros. unfold L at 1. rewrite Zmod.unsigned_slu, L_mod. unfold Int64.shl. rewrite L_unsigned, small64; auto. Qed.
Lemma L_srl x n : 0 <= n < 64 -> L (Zmod.sru x n) = Int64.shru (L x) (Int64.repr n).
Proof. intros. unfold L at 1. rewrite Zmod.unsigned_sru by lia. unfold Int64.shru. rewrite L_unsigned, small64; auto. Qed.
Lemma L_sra x n : 0 <= n < 64 -> L (Zmod.srs x n) = Int64.shr (L x) (Int64.repr n).
Proof. intros. unfold L at 1. rewrite Zmod.unsigned_srs, L_mod by lia. unfold Int64.shr. rewrite L_signed, small64; auto. Qed.

(** 32 bits: a register holds the number with its sign *)
Definition sx (n: int) : int64 := Int64.repr (Int.signed n).
Definition lo (l: int64) : int := Int.repr (Int64.unsigned l).
Lemma sx_bits n i : 0 <= i < 64 -> Int64.testbit (sx n) i = Int.testbit n (if zlt i 32 then i else 31).
Proof. intros. unfold sx. rewrite Int64.testbit_repr by exact H. rewrite Int.bits_signed by lia. reflexivity. Qed.
Lemma lo_bits l i : 0 <= i < 32 -> Int.testbit (lo l) i = Int64.testbit l i.
Proof. intros. unfold lo. apply Int.testbit_repr. exact H. Qed.
Lemma lo_sx n : lo (sx n) = n.
Proof. apply Int.same_bits_eq. intros i B. change Int.zwordsize with 32 in B. rewrite lo_bits, sx_bits by lia. destruct (zlt i 32); [reflexivity | lia]. Qed.
Lemma signExtend_int z : signExtend 32 z = Int.signed (Int.repr z).
Proof.
  unfold signExtend. change (2^32) with Int.modulus. rewrite Int.signed_repr_eq. pose proof (Z.mod_pos_bound z Int.modulus eq_refl) as B.
  unfold Z.smodulo, Z.omodulo. change (- (Int.modulus ÷ 2)) with (- Int.half_modulus) || idtac.
  assert (HM: Int.modulus = 2 * Int.half_modulus) by reflexivity. pose proof (Z.div_mod z Int.modulus ltac:(discriminate)) as D.
  set (r := z mod Int.modulus) in *. set (q := z / Int.modulus) in *. replace (Int.modulus ÷ 2) with Int.half_modulus by reflexivity.
  destruct (zlt r Int.half_modulus).
  - replace (z - - Int.half_modulus) with (r + Int.half_modulus + q * Int.modulus) by lia. rewrite Z_mod_plus_full, Z.mod_small by lia. lia.
  - replace (z - - Int.half_modulus) with (r - Int.half_modulus + (q + 1) * Int.modulus) by lia. rewrite Z_mod_plus_full, Z.mod_small by lia. lia.
Qed.

(** What the 32-bit instructions do *)
Lemma sx_xor a b : sx (Int.xor a b) = Int64.xor (sx a) (sx b).
Proof. apply Int64.same_bits_eq. intros i B. change Int64.zwordsize with 64 in B. rewrite Int64.bits_xor, !sx_bits, Int.bits_xor by (change Int.zwordsize with 32; change Int64.zwordsize with 64; destruct (zlt i 32); lia). reflexivity. Qed.
Lemma sx_and a b : sx (Int.and a b) = Int64.and (sx a) (sx b).
Proof. apply Int64.same_bits_eq. intros i B. change Int64.zwordsize with 64 in B. rewrite Int64.bits_and, !sx_bits, Int.bits_and by (change Int.zwordsize with 32; change Int64.zwordsize with 64; destruct (zlt i 32); lia). reflexivity. Qed.
Lemma sx_or a b : sx (Int.or a b) = Int64.or (sx a) (sx b).
Proof. apply Int64.same_bits_eq. intros i B. change Int64.zwordsize with 64 in B. rewrite Int64.bits_or, !sx_bits, Int.bits_or by (change Int.zwordsize with 32; change Int64.zwordsize with 64; destruct (zlt i 32); lia). reflexivity. Qed.
Lemma lo_eqm a b : Int.eqm a b -> Int.repr a = Int.repr b. Proof. apply Int.eqm_samerepr. Qed.
Lemma eqm_64_32 a b : Int64.eqm a b -> Int.eqm a b.
Proof. intros H. apply Zbits.eqmod_divides with (n := Int64.modulus); [exact H | exists Int.modulus; reflexivity]. Qed.
Lemma lo_repr z : lo (Int64.repr z) = Int.repr z.
Proof. unfold lo. apply lo_eqm, eqm_64_32, Int64.eqm_sym, Int64.eqm_unsigned_repr. Qed.
Lemma lo_u l : Int.eqm (Int64.unsigned l) (Int.unsigned (lo l)).
Proof. unfold lo. apply Int.eqm_unsigned_repr. Qed.
Lemma lo_add a b : lo (Int64.add a b) = Int.add (lo a) (lo b).
Proof. unfold Int64.add. rewrite lo_repr. apply lo_eqm. apply Int.eqm_add; apply lo_u. Qed.
Lemma lo_sub a b : lo (Int64.sub a b) = Int.sub (lo a) (lo b).
Proof. unfold Int64.sub. rewrite lo_repr. apply lo_eqm. apply Int.eqm_sub; apply lo_u. Qed.
Lemma lo_shl a n : 0 <= n < 32 -> lo (Int64.shl a (Int64.repr n)) = Int.shl (lo a) (Int.repr n).
Proof.
  intros B. unfold Int64.shl, Int.shl. rewrite lo_repr, small64 by lia. rewrite (Int.unsigned_repr n) by (change Int.max_unsigned with 4294967295; lia).
  rewrite !Z.shiftl_mul_pow2 by lia. apply lo_eqm. apply Int.eqm_mult; [apply lo_u | apply Int.eqm_refl].
Qed.
Lemma small32 n : 0 <= n < 32 -> Int.unsigned (Int.repr n) = n.
Proof. intros. rewrite Int.unsigned_repr_eq. apply Z.mod_small. change Int.modulus with 4294967296. lia. Qed.
Lemma sx_shr n k : 0 <= k < 32 -> sx (Int.shr n (Int.repr k)) = Int64.shr (sx n) (Int64.repr k).
Proof.
  intros K. apply Int64.same_bits_eq. intros i B. change Int64.zwordsize with 64 in B.
  rewrite Int64.bits_shr, !sx_bits, Int.bits_shr by (change Int.zwordsize with 32; change Int64.zwordsize with 64; rewrite ?small64 by lia; destruct (zlt i 32); try destruct (zlt (i + k) 64); lia).
  change Int.zwordsize with 32. change Int64.zwordsize with 64. rewrite small32, small64 by lia. f_equal.
  destruct (zlt i 32), (zlt (i + k) 64); repeat match goal with |- context [zlt ?a ?b] => destruct (zlt a b) end; lia.
Qed.
(** a zero-extended number, shifted *)
Definition zx (n: int) : int64 := Int64.repr (Int.unsigned n).
Lemma zx_bits n i : 0 <= i < 64 -> Int64.testbit (zx n) i = if zlt i 32 then Int.testbit n i else false.
Proof. intros H. unfold zx. rewrite Int64.testbit_repr by exact H. change (Z.testbit (Int.unsigned n) i) with (Int.testbit n i). destruct (zlt i 32); [reflexivity|]. apply Int.bits_above. change Int.zwordsize with 32. lia. Qed.
Lemma lo_shru n k : 0 <= k < 32 -> lo (Int64.shru (zx n) (Int64.repr k)) = Int.shru n (Int.repr k).
Proof.
  intros K. apply Int.same_bits_eq. intros i B. change Int.zwordsize with 32 in B.
  rewrite lo_bits, Int64.bits_shru, Int.bits_shru by (change Int.zwordsize with 32; change Int64.zwordsize with 64; lia).
  change Int.zwordsize with 32. change Int64.zwordsize with 64. rewrite small32, small64 by lia.
  destruct (zlt (i + k) 64); [|lia]. rewrite zx_bits by lia. reflexivity.
Qed.
Lemma sx_lt a b : Int64.lt (sx a) (sx b) = Int.lt a b.
Proof.
  unfold Int64.lt, Int.lt, sx. pose proof (Int.signed_range a). pose proof (Int.signed_range b).
  change Int.min_signed with (-2147483648) in *. change Int.max_signed with 2147483647 in *.
  rewrite !Int64.signed_repr by (change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia). reflexivity.
Qed.
Lemma sx_u n : Int64.unsigned (sx n) = if zlt (Int.unsigned n) 2147483648 then Int.unsigned n else Int.unsigned n + 18446744069414584320.
Proof.
  unfold sx. pose proof (Int.unsigned_range n) as B. change Int.modulus with 4294967296 in B. unfold Int.signed. change Int.half_modulus with 2147483648. change Int.modulus with 4294967296.
  set (u := Int.unsigned n) in *. clearbody u. destruct (zlt u 2147483648); rewrite Int64.unsigned_repr_eq; change Int64.modulus with 18446744073709551616; [apply Z.mod_small; lia|].
  symmetry. apply Z.mod_unique with (q := -1); lia.
Qed.
Lemma sx_ltu a b : Int64.ltu (sx a) (sx b) = Int.ltu a b.
Proof.
  unfold Int64.ltu, Int.ltu. rewrite !sx_u. pose proof (Int.unsigned_range a). pose proof (Int.unsigned_range b). change Int.modulus with 4294967296 in *.
  set (u := Int.unsigned a) in *. set (v := Int.unsigned b) in *. clearbody u v.
  destruct (zlt u 2147483648), (zlt v 2147483648); repeat match goal with |- context [zlt ?x ?y] => destruct (zlt x y) end; auto; lia.
Qed.
Lemma sx_eqb a b : Int64.eq (sx a) (sx b) = Int.eq a b.
Proof.
  destruct (Int.eq a b) eqn:E; [apply Int.same_if_eq in E; subst; apply Int64.eq_true|]. apply Int64.eq_false. intros H.
  apply (f_equal lo) in H. rewrite !lo_sx in H. subst. rewrite Int.eq_true in E. discriminate.
Qed.
Lemma L_mul x y : L (Zmod.mul x y) = Int64.mul (L x) (L y).
Proof. unfold L at 1. rewrite Zmod.unsigned_mul, L_mod. unfold Int64.mul. rewrite !L_unsigned. reflexivity. Qed.
Lemma lo_mul a b : lo (Int64.mul a b) = Int.mul (lo a) (lo b).
Proof. unfold Int64.mul. rewrite lo_repr. apply lo_eqm. apply Int.eqm_mult; apply lo_u. Qed.
