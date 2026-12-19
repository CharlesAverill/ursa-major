(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Layer 2 of the correctness proof: the generated circuits (KIR      *)
(*  rules, one cycle per clock) refine the value-level units of        *)
(*  UrsaDevice.v, modulo the encoding of CompCert values as 64-bit     *)
(*  vectors.  See docs/correctness.md, section 3.                      *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Zbits.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import KIR.
Require Import RTLtoKIR.
Require Import RTLtoKIRproof.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

(** * Pointers as concrete addresses *)

(** The machine places every memory block [b] at an address [base b]; a
    pointer [Vptr b o] is the 64-bit vector [base b + o].  Arithmetic on
    pointers is then exactly arithmetic on vectors modulo 2^64.  Pointer
    comparisons, which CompCert defines only on valid pointers, need the
    layout to be sensible on the current memory: *)

Definition M64 : Z := two_power_nat 64.

Definition penc (base: block -> Z) (b: block) (o: ptrofs) (z: Z) : Prop :=
  z = (base b + Ptrofs.unsigned o) mod M64.

Record realizes (base: block -> Z) (m: mem) : Prop := {
  (** weakly valid pointers (one past the end included) are non-null
      addresses that do not wrap around *)
  real_range: forall b o,
    Mem.valid_pointer m b o || Mem.valid_pointer m b (o - 1) = true -> 0 < base b + o < M64;
  (** valid pointers into different blocks are different addresses *)
  real_disjoint: forall b1 o1 b2 o2,
    b1 <> b2 -> Mem.valid_pointer m b1 o1 = true -> Mem.valid_pointer m b2 o2 = true ->
    base b1 + o1 <> base b2 + o2
}.


(** * Arithmetic facts *)

Lemma mask_mask w z: mask w (mask w z) = mask w z.
Proof. apply mask_small. apply mask_range. Qed.

Lemma M64_eq: M64 = Int64.modulus.
Proof. reflexivity. Qed.

Lemma Ptrofs_modulus_eq: Ptrofs.modulus = Int64.modulus.
Proof. reflexivity. Qed.

Ltac zm :=
  unfold mask, M64 in *;
  change (two_power_nat 32) with Int.modulus in *;
  change (two_power_nat 64) with Int64.modulus in *;
  rewrite ?Ptrofs_modulus_eq in *;
  rewrite ?Int.unsigned_repr_eq, ?Int64.unsigned_repr_eq, ?Ptrofs.unsigned_repr_eq in *;
  rewrite ?Ptrofs_modulus_eq in *;
  do 4 (rewrite ?Zplus_mod_idemp_l, ?Zplus_mod_idemp_r, ?Zminus_mod_idemp_l,
                ?Zminus_mod_idemp_r, ?Zmult_mod_idemp_l, ?Zmult_mod_idemp_r, ?Zmod_mod).

Lemma mod_pow2_lor a b n:
  0 <= n -> Z.lor a b mod two_p n = Z.lor (a mod two_p n) (b mod two_p n).
Proof.
  intros N. rewrite two_p_equiv. apply Z.bits_inj'; intros i Hi.
  rewrite Z.lor_spec. destruct (zlt i n).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec. auto.
  - rewrite !Z.mod_pow2_bits_high by lia. auto.
Qed.

Lemma lor_mod32 a b: Z.lor a b mod Int.modulus = Z.lor (a mod Int.modulus) (b mod Int.modulus).
Proof. apply (mod_pow2_lor a b 32). lia. Qed.

Lemma lor_mod64 a b: Z.lor a b mod Int64.modulus = Z.lor (a mod Int64.modulus) (b mod Int64.modulus).
Proof. apply (mod_pow2_lor a b 64). lia. Qed.

(** High part of a product computed modulo 2^(2n). *)
Lemma div_mod_mod a n:
  0 < n -> (a mod (n * n)) / n mod n = a / n mod n.
Proof.
  intros N. assert (E: a mod (n * n) = a + (- (n * (a / (n * n)))) * n).
  { rewrite Z.mod_eq by nia. ring. }
  rewrite E, Z.div_add by lia.
  replace (a / n + - (n * (a / (n * n)))) with (a / n + (- (a / (n * n))) * n) by ring.
  apply Z.mod_add. lia.
Qed.

Lemma eqmod_window h x y:
  0 < h -> eqmod (2 * h) x y -> -h <= x < h -> -h <= y < h -> x = y.
Proof.
  intros H E X Y. assert (x + h = y + h); [|lia].
  apply eqmod_small_eq with (2 * h); try lia.
  apply eqmod_add; auto. apply eqmod_refl.
Qed.

Lemma signed_of_mask_eqmod w z:
  (0 < w)%nat -> eqmod (two_power_nat w) (signed_of w (mask w z)) z.
Proof.
  intros W. unfold signed_of. rewrite mask_mask.
  assert (E: eqmod (two_power_nat w) (mask w z) z).
  { unfold mask. apply eqmod_sym. apply eqmod_mod. apply two_power_nat_pos. }
  destruct (zlt (mask w z) (two_power_nat (Nat.pred w))); auto.
  apply eqmod_trans with (mask w z); auto.
  exists (-1). lia.
Qed.

Lemma two_power_nat_pred w:
  (0 < w)%nat -> two_power_nat w = 2 * two_power_nat (Nat.pred w).
Proof.
  intros. destruct w. lia. rewrite two_power_nat_S. auto.
Qed.

Lemma sign_ext_signed_of w z:
  (0 < w)%nat -> Zsign_ext (Z.of_nat w) z = signed_of w (mask w z).
Proof.
  intros W. pose proof (two_power_nat_pred w W) as P.
  set (h := two_power_nat (Nat.pred w)) in *.
  assert (HP: 0 < h) by (unfold h; generalize (two_power_nat_pos (Nat.pred w)); lia).
  assert (TP: two_p (Z.of_nat w - 1) = h).
  { unfold h. rewrite two_power_nat_two_p. f_equal. lia. }
  apply eqmod_window with h; auto.
  - rewrite <- P. apply eqmod_trans with z.
    + apply eqmod_same_bits. intros.
      rewrite Zsign_ext_spec by lia. destruct (zlt i (Z.of_nat w)); auto. lia.
    + apply eqmod_sym. apply signed_of_mask_eqmod; auto.
  - rewrite <- TP. apply Zsign_ext_range. lia.
  - unfold signed_of. rewrite mask_mask. pose proof (mask_range w z).
    fold h. rewrite P in *. destruct (zlt (mask w z) h); lia.
Qed.

(** The encoding is stable under masking to 64 bits. *)
Lemma enc_mask base v z: encodes (penc base) v z -> encodes (penc base) v (mask 64 z).
Proof.
  destruct v; cbn; intros E; subst; auto.
  - apply mask_small. apply int_unsigned_lt_64.
  - apply int64_unsigned_mask_64.
  - apply int64_unsigned_mask_64.
  - apply mask_small. apply int_unsigned_lt_64.
  - unfold penc, mask, M64 in *. subst z. apply Z.mod_mod. generalize (two_power_nat_pos 64). lia.
Qed.

(** * Conditions *)

Definition zcmpu (c: comparison) (x y: Z) : bool :=
  match c with
  | Ceq => Z.eqb x y | Cne => negb (Z.eqb x y)
  | Clt => Z.ltb x y | Cle => Z.leb x y
  | Cgt => Z.ltb y x | Cge => Z.leb y x
  end.

Lemma kcmp_unsigned_raw c w x y:
  snd (eval_binop (kcmp false c) (w, x) (w, y)) = bit (zcmpu c x y).
Proof.
  destruct c; cbn; unfold cmp_val, bool_val, bit; rewrite ?Z.gtb_ltb, ?Z.geb_leb; auto.
Qed.

Lemma ptrofs_cmpu_zcmpu c a b:
  Ptrofs.cmpu c a b = zcmpu c (Ptrofs.unsigned a) (Ptrofs.unsigned b).
Proof.
  destruct c; cbn; unfold Ptrofs.eq, Ptrofs.ltu; cmp_cases.
Qed.

Lemma zcmpu_shift c k x y: zcmpu c (k + x) (k + y) = zcmpu c x y.
Proof. destruct c; cbn; cmp_cases. Qed.

Lemma zcmpu_neq_eq x y: x <> y -> zcmpu Ceq x y = false.
Proof. intros. cbn. apply Z.eqb_neq; auto. Qed.

Lemma zcmpu_neq_ne x y: x <> y -> zcmpu Cne x y = true.
Proof. intros. cbn. rewrite (proj2 (Z.eqb_neq x y)); auto. Qed.

(** * Bit-level facts about the operations *)

Lemma mask64_int x: mask 64 (Int.unsigned x) = Int.unsigned x.
Proof. apply mask_small. apply int_unsigned_lt_64. Qed.

Lemma not32 i: mask 32 (Z.lnot (Int.unsigned i)) = Int.unsigned (Int.not i).
Proof.
  rewrite mask_32_unsigned. f_equal. apply Int.same_bits_eq. intros j J.
  rewrite Int.testbit_repr by auto. rewrite Int.bits_not by auto.
  rewrite Z.lnot_spec by lia. reflexivity.
Qed.

Lemma not64 i: mask 64 (Z.lnot (Int64.unsigned i)) = Int64.unsigned (Int64.not i).
Proof.
  rewrite mask_64_unsigned. f_equal. apply Int64.same_bits_eq. intros j J.
  rewrite Int64.testbit_repr by auto. rewrite Int64.bits_not by auto.
  rewrite Z.lnot_spec by lia. reflexivity.
Qed.

Lemma sext32 w i:
  (0 < w)%nat ->
  mask 32 (signed_of w (mask w (Int.unsigned i))) = Int.unsigned (Int.sign_ext (Z.of_nat w) i).
Proof.
  intros. unfold Int.sign_ext. rewrite sign_ext_signed_of by auto. apply mask_32_unsigned.
Qed.

Lemma zext32 w i:
  (w <= 32)%nat ->
  mask 64 (mask 64 (mask w (Int.unsigned i))) = Int.unsigned (Int.zero_ext (Z.of_nat w) i).
Proof.
  intros. unfold Int.zero_ext. rewrite Zzero_ext_mod by lia.
  rewrite <- two_power_nat_two_p. fold (mask w (Int.unsigned i)).
  pose proof (mask_range w (Int.unsigned i)).
  assert (two_power_nat w <= two_power_nat 32).
  { rewrite !two_power_nat_two_p. apply two_p_monotone. lia. }
  change (two_power_nat 32) with 4294967296 in *.
  assert (R: 0 <= mask w (Int.unsigned i) < two_power_nat 64)
    by (change (two_power_nat 64) with 18446744073709551616; lia).
  rewrite (mask_small 64 (mask w (Int.unsigned i))) by exact R.
  rewrite (mask_small 64 (mask w (Int.unsigned i))) by exact R.
  rewrite Int.unsigned_repr; auto.
  unfold Int.max_unsigned. change Int.modulus with 4294967296. lia.
Qed.

Lemma shiftr32 z: Z.shiftr z (Z.pos (Pos.of_succ_nat 31)) = z / Int.modulus.
Proof. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma shiftr64 z: Z.shiftr z (Z.pos (Pos.of_succ_nat 63)) = z / Int64.modulus.
Proof. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma mulhu32 a b:
  mask 32 (Z.shiftr (Int.unsigned a * Int.unsigned b) (Z.pos (Pos.of_succ_nat 31))) =
  Int.unsigned (Int.mulhu a b).
Proof. rewrite shiftr32. unfold Int.mulhu. apply mask_32_unsigned. Qed.

Lemma mulhs32 a b:
  mask 32 (Z.shiftr (mask 64 (mask 64 (signed_of 32 (Int.unsigned a)) * mask 64 (signed_of 32 (Int.unsigned b))))
                    (Z.pos (Pos.of_succ_nat 31))) =
  Int.unsigned (Int.mulhs a b).
Proof.
  rewrite shiftr32, !signed_of_32. unfold Int.mulhs. rewrite mask_32_unsigned. f_equal.
  apply Int.eqm_samerepr. unfold mask.
  rewrite <- Zmult_mod.
  change (two_power_nat 64) with (Int.modulus * Int.modulus).
  unfold Int.eqm. match goal with |- eqmod _ ?X _ =>
    apply eqmod_trans with (X mod Int.modulus); [apply eqmod_mod; reflexivity|] end.
  rewrite div_mod_mod by reflexivity. apply eqmod_sym. apply eqmod_mod. reflexivity.
Qed.

Lemma mulhu64 a b:
  mask 64 (mask 64 (Z.shiftr (Int64.unsigned a * Int64.unsigned b) (Z.pos (Pos.of_succ_nat 63)))) =
  Int64.unsigned (Int64.mulhu a b).
Proof. rewrite shiftr64, mask_mask. unfold Int64.mulhu. apply mask_64_unsigned. Qed.

Lemma int_le_max64 x: 0 <= Int.unsigned x <= Int64.max_unsigned.
Proof.
  pose proof (Int.unsigned_range x). change Int.modulus with 4294967296 in H.
  unfold Int64.max_unsigned. change Int64.modulus with 18446744073709551616. lia.
Qed.

Lemma ofwords64 hi lo:
  mask 64 (Z.lor (Z.shiftl (Int.unsigned hi) (Z.pos (Pos.of_succ_nat 31))) (Int.unsigned lo)) =
  Int64.unsigned (Int64.ofwords hi lo).
Proof.
  unfold Int64.ofwords, Int64.or, Int64.shl.
  rewrite (Int64.unsigned_repr (Int.unsigned hi)), (Int64.unsigned_repr (Int.unsigned lo))
    by apply int_le_max64.
  rewrite (Int64.unsigned_repr Int.zwordsize) by (cbn; lia).
  rewrite !Int64.unsigned_repr_eq. unfold mask. change (two_power_nat 64) with Int64.modulus.
  change Int.zwordsize with 32. change (Z.pos (Pos.of_succ_nat 31)) with 32.
  rewrite !lor_mod64. rewrite Z.mod_mod by (compute; congruence). reflexivity.
Qed.

Lemma hiword64 i:
  mask 32 (Z.shiftr (Int64.unsigned i) (Z.pos (Pos.of_succ_nat 31))) = Int.unsigned (Int64.hiword i).
Proof.
  unfold Int64.hiword, Int64.shru. rewrite mask_32_unsigned. f_equal.
  rewrite (Int64.unsigned_repr Int.zwordsize) by (cbn; lia).
  change Int.zwordsize with 32. change (Z.pos (Pos.of_succ_nat 31)) with 32.
  rewrite Int64.unsigned_repr_eq. rewrite Z.mod_small; auto.
  rewrite Z.shiftr_div_pow2 by lia. pose proof (Int64.unsigned_range i).
  split. apply Z.div_pos; lia.
  apply Z.div_lt_upper_bound. lia. change Int64.modulus with 18446744073709551616 in *.
  cbn. lia.
Qed.

Lemma ror32 x n:
  mask 32 (Z.lor (mask 32 (Z.shiftr (Int.unsigned x) (Int.unsigned (Int.repr (Int.unsigned n mod 32)))))
                 (mask 32 (Z.shiftl (Int.unsigned x) (Int.unsigned (Int.repr (32 - Int.unsigned n mod 32)))))) =
  Int.unsigned (Int.ror x n).
Proof.
  unfold Int.ror. change Int.zwordsize with 32.
  pose proof (Z.mod_pos_bound (Int.unsigned n) 32 ltac:(lia)).
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  rewrite mask_32_unsigned. f_equal. apply Int.eqm_samerepr. unfold mask.
  change (two_power_nat 32) with (two_p 32). rewrite <- mod_pow2_lor by lia.
  apply eqmod_sym. apply eqmod_mod. reflexivity.
Qed.

Lemma ror64 x n:
  mask 64 (mask 64 (Z.lor (mask 64 (Z.shiftr (Int64.unsigned x) (Int.unsigned (Int.repr (Int.unsigned n mod 64)))))
                          (mask 64 (Z.shiftl (Int64.unsigned x) (Int.unsigned (Int.repr (64 - Int.unsigned n mod 64))))))) =
  Int64.unsigned (Int64.ror x (Int64.repr (Int.unsigned n))).
Proof.
  unfold Int64.ror. change Int64.zwordsize with 64.
  rewrite (Int64.unsigned_repr (Int.unsigned n)) by apply int_le_max64.
  pose proof (Z.mod_pos_bound (Int.unsigned n) 64 ltac:(lia)).
  rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  rewrite mask_mask, mask_64_unsigned. f_equal. apply Int64.eqm_samerepr. unfold mask.
  change (two_power_nat 64) with (two_p 64). rewrite <- mod_pow2_lor by lia.
  apply eqmod_sym. apply eqmod_mod. reflexivity.
Qed.

Lemma signed64_decomp z:
  Int64.signed z = Int64.unsigned z - (if zlt (Int64.signed z) 0 then Int64.modulus else 0).
Proof.
  pose proof (Int64.unsigned_range z).
  unfold Int64.signed. destruct (zlt (Int64.unsigned z) Int64.half_modulus) as [A|A];
  [destruct (zlt (Int64.unsigned z) 0) | destruct (zlt (Int64.unsigned z - Int64.modulus) 0)];
  change Int64.half_modulus with 9223372036854775808 in *;
  change Int64.modulus with 18446744073709551616 in *; lia.
Qed.

Lemma mulhs64_spec x y:
  Int64.unsigned (Int64.mulhs x y) =
  (Int64.unsigned x * Int64.unsigned y / Int64.modulus
   - (if Int64.lt x Int64.zero then Int64.unsigned y else 0)
   - (if Int64.lt y Int64.zero then Int64.unsigned x else 0)) mod Int64.modulus.
Proof.
  unfold Int64.mulhs. rewrite Int64.unsigned_repr_eq.
  unfold Int64.lt. rewrite Int64.signed_zero.
  set (M := Int64.modulus). set (ux := Int64.unsigned x). set (uy := Int64.unsigned y).
  assert (SX: Int64.signed x = ux - (if zlt (Int64.signed x) 0 then M else 0)) by apply signed64_decomp.
  assert (SY: Int64.signed y = uy - (if zlt (Int64.signed y) 0 then M else 0)) by apply signed64_decomp.
  assert (MP: M > 0) by (unfold M; change Int64.modulus with 18446744073709551616; lia).
  destruct (zlt (Int64.signed x) 0) as [LX|LX]; destruct (zlt (Int64.signed y) 0) as [LY|LY];
  cbv beta iota; rewrite SX, SY.
  - replace ((ux - M) * (uy - M)) with (ux * uy + (- uy - ux + M) * M) by ring.
    rewrite Z.div_add by lia.
    replace (ux * uy / M + (- uy - ux + M)) with (ux * uy / M - uy - ux + 1 * M) by ring.
    rewrite Z.mod_add by lia. reflexivity.
  - replace ((ux - M) * (uy - 0)) with (ux * uy + (- uy) * M) by ring.
    rewrite Z.div_add by lia. f_equal. ring.
  - replace ((ux - 0) * (uy - M)) with (ux * uy + (- ux) * M) by ring.
    rewrite Z.div_add by lia. f_equal. ring.
  - rewrite !Z.sub_0_r. reflexivity.
Qed.


Section DATAPATH.

Variable base: block -> Z.
Variable W: kreg -> nat.
Hypothesis W64: pseudo_64 W.
Variable st: kstate.

Notation enc := (encodes (penc base)).

Lemma ev_rd r: eval_kexpr W st (rd r) = (64%nat, st (KRpseudo r)).
Proof. unfold rd. cbn. rewrite W64. auto. Qed.

Ltac encs ENC l :=
  match l with
  | ?a :: ?t =>
      let H := fresh "E" in
      pose proof (ENC a ltac:(simpl; auto)) as H; encs ENC t
  | _ => idtac
  end.

Ltac hw_eval :=
  unfold op32, op32i, op64i, z64, s64, lo32, hi32, bin, c32, c64, z32c, z64c, shrx32, shrx64 in *;
  cbn [eval_kexpr]; rewrite ?ev_rd;
  repeat match goal with H: st (KRpseudo _) = _ |- _ => rewrite H end;
  cbn [eval_unop eval_binop fst snd Z.of_nat Nat.add].

Ltac mask_norm :=
  rewrite ?Z.shiftr_0_r, ?int_unsigned_mask_32, ?int64_unsigned_mask_64, ?mask_64_of_32 in *.


Lemma ev_rd_enc r: eval_kexpr W st (rd r) = (64%nat, st (KRpseudo r)).
Proof. apply ev_rd. Qed.

Section COND.

Variable m: mem.
Hypothesis REAL: realizes base m.

Lemma ptr_addr b o:
  Mem.valid_pointer m b (Ptrofs.unsigned o) || Mem.valid_pointer m b (Ptrofs.unsigned o - 1) = true ->
  (base b + Ptrofs.unsigned o) mod M64 = base b + Ptrofs.unsigned o.
Proof.
  intros V. apply Z.mod_small. generalize (real_range _ _ REAL b _ V). lia.
Qed.

Lemma valid_weak b o:
  Mem.valid_pointer m b o = true ->
  Mem.valid_pointer m b o || Mem.valid_pointer m b (o - 1) = true.
Proof. intros V; rewrite V; auto. Qed.

(** Unsigned 64-bit comparison of two registers holding pointers or
    integers, when CompCert defines it. *)
Lemma cmplu_correct c v1 v2 z1 z2 b:
  enc v1 z1 -> enc v2 z2 ->
  Val.cmplu_bool (Mem.valid_pointer m) c v1 v2 = Some b ->
  zcmpu c z1 z2 = b.
Proof.
  intros E1 E2 C.
  destruct v1; try discriminate; destruct v2; try discriminate;
  cbn in E1, E2; unfold penc in E1, E2; subst z1 z2; cbn in C.
  - inv C. destruct c; cbn; unfold Int64.eq, Int64.ltu; cmp_cases.
  - destruct (Int64.eq i Int64.zero && _) eqn:A; try discriminate.
    apply andb_prop in A; destruct A as [A1 A2].
    apply Int64.same_if_eq in A1. subst i.
    rewrite ptr_addr by auto.
    pose proof (real_range _ _ REAL _ _ A2).
    rewrite Int64.unsigned_zero. destruct c; inv C; unfold zcmpu; cmp_cases.
  - destruct (Int64.eq i0 Int64.zero && _) eqn:A; try discriminate.
    apply andb_prop in A; destruct A as [A1 A2].
    apply Int64.same_if_eq in A1. subst i0.
    rewrite ptr_addr by auto.
    pose proof (real_range _ _ REAL _ _ A2).
    rewrite Int64.unsigned_zero. destruct c; inv C; unfold zcmpu; cmp_cases.
  - destruct (eq_block b0 b1).
    + subst b1. destruct (_ && _) eqn:A; try discriminate.
      apply andb_prop in A; destruct A as [A1 A2]. inv C.
      rewrite !ptr_addr by auto. rewrite zcmpu_shift. symmetry. apply ptrofs_cmpu_zcmpu.
    + destruct (_ && _) eqn:A; try discriminate.
      apply andb_prop in A; destruct A as [A1 A2].
      rewrite !ptr_addr by (apply valid_weak; auto).
      assert (NE: base b0 + Ptrofs.unsigned i <> base b1 + Ptrofs.unsigned i0)
        by (eapply real_disjoint; eauto).
      destruct c; inv C.
      apply zcmpu_neq_eq; auto. apply zcmpu_neq_ne; auto.
Qed.

Theorem tr_condition_correct cond args k (rs: regset) b:
  tr_condition cond args = Some k ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_condition cond rs##args m = Some b ->
  snd (eval_kexpr W st k) = bit b.
Proof.
  intros TR ENC EV.
  assert (INT: (forall r, In r args -> int_encodes rs#r (st (KRpseudo r))) \/
               (exists c a1 a2, cond = Ccomplu c /\ args = a1 :: a2 :: nil) \/
               (exists c n a1, cond = Ccompluimm c n /\ args = a1 :: nil)).
  { destruct (List.forallb (fun r => match rs#r with Vint _ | Vlong _ => true | _ => false end) args) eqn:F.
    - left. intros r IN. rewrite forallb_forall in F. specialize (F r IN).
      specialize (ENC r IN). destruct (rs#r); try discriminate; auto.
    - right. destruct cond; cbn in TR;
      (destruct args as [|a1 [|a2 [|a3 args]]]; try discriminate);
      try (left; do 3 eexists; split; reflexivity);
      try (right; do 3 eexists; split; reflexivity);
      exfalso; cbn in F, EV;
      destruct (rs#a1); try discriminate; try (destruct (rs#a2); discriminate). }
  destruct INT as [INT | [(c & a1 & a2 & -> & ->) | (c & n & a1 & -> & ->)]].
  - eapply tr_condition_correct_int; eauto.
  - cbn in TR. inv TR. rewrite tr_cmp_kcmp. cbn [eval_kexpr]. rewrite !ev_rd.
    rewrite kcmp_unsigned_raw. f_equal. cbn in EV.
    eapply cmplu_correct; eauto; apply ENC; cbn; auto.
  - cbn in TR. inv TR. rewrite tr_cmp_kcmp. cbn [eval_kexpr]. rewrite ev_rd.
    unfold c64. cbn [eval_kexpr]. rewrite int64_unsigned_mask_64.
    rewrite kcmp_unsigned_raw. f_equal. cbn in EV.
    eapply cmplu_correct; eauto. apply ENC; cbn; auto. cbn. auto.
Qed.

End COND.

(** The theorem: one evaluation of the expression generated for a native
    operation computes (an encoding of) CompCert's result. *)

Lemma enc_normalize v t z: enc v z -> enc (Val.normalize v t) z.
Proof. destruct v, t; cbn; auto. Qed.

Lemma bit_mask64 b: mask 64 (mask 64 (bit b)) = Int.unsigned (if b then Int.one else Int.zero).
Proof. destruct b; reflexivity. Qed.

Ltac int_ops :=
  unfold Int.add, Int.sub, Int.mul, Int.neg, Int.and, Int.or, Int.xor, Int.shl, Int.shru, Int.shr,
         Int64.add, Int64.sub, Int64.mul, Int64.neg, Int64.and, Int64.or, Int64.xor,
         Int64.shl', Int64.shru', Int64.shr', Int64.loword,
         Ptrofs.add, Ptrofs.sub, Ptrofs.of_int64, Ptrofs.to_int64 in *.

Ltac solve_lin :=
  change (Int.unsigned Int.iwordsize) with 32 in *;
  rewrite ?signed_of_32, ?signed_of_64, ?mask_mask, ?mask64_int;
  int_ops; zm; rewrite ?lor_mod32, ?lor_mod64 in *; zm;
  try reflexivity; try (f_equal; ring).

Ltac solve_ptr :=
  unfold penc in *;
  repeat match goal with H: st (KRpseudo _) = _ |- _ => rewrite H in *; clear H end;
  solve_lin.

Ltac solve_op :=
  first
  [ solve [apply (sext32 8%nat); lia] | solve [apply (sext32 16%nat); lia]
  | solve [apply (zext32 8%nat); lia] | solve [apply (zext32 16%nat); lia]
  | solve [apply not32] | solve [rewrite mask_mask; apply not64]
  | solve [apply mulhs32] | solve [apply mulhu32] | solve [apply mulhu64]
  | solve [apply ofwords64] | solve [apply hiword64] | solve [apply mask_32_unsigned]
  | solve [apply ror32] | solve [apply ror64]
  | solve [rewrite signed_of_32, mask_mask; apply mask_64_unsigned]
  | solve [rewrite mask_mask; apply mask_64_unsigned]
  | solve [solve_lin]
  | solve [repeat (destruct (Int.ltu _ _)); cbn [Val.or encodes]; solve [exact I | solve_lin]]
  | solve [destruct (eq_block _ _); [subst; cbn [encodes]; solve_ptr | exact I]]
  | solve [solve_ptr] ].

Lemma asr32 a k: mask 32 (Z.shiftr (signed_of 32 (Int.unsigned a)) (Int.unsigned k)) = Int.unsigned (Int.shr a k).
Proof. rewrite signed_of_32. unfold Int.shr. apply mask_32_unsigned. Qed.
Lemma lsr32 a k: mask 32 (Z.shiftr (Int.unsigned a) (Int.unsigned k)) = Int.unsigned (Int.shru a k).
Proof. unfold Int.shru. apply mask_32_unsigned. Qed.
Lemma add32 a b: mask 32 (Int.unsigned a + Int.unsigned b) = Int.unsigned (Int.add a b).
Proof. unfold Int.add. apply mask_32_unsigned. Qed.
Lemma asr64 a k: mask 64 (Z.shiftr (signed_of 64 (Int64.unsigned a)) (Int.unsigned k)) = Int64.unsigned (Int64.shr' a k).
Proof. rewrite signed_of_64. unfold Int64.shr'. apply mask_64_unsigned. Qed.
Lemma lsr64 a k: mask 64 (Z.shiftr (Int64.unsigned a) (Int.unsigned k)) = Int64.unsigned (Int64.shru' a k).
Proof. unfold Int64.shru'. apply mask_64_unsigned. Qed.
Lemma add64 a b: mask 64 (Int64.unsigned a + Int64.unsigned b) = Int64.unsigned (Int64.add a b).
Proof. unfold Int64.add. apply mask_64_unsigned. Qed.

Lemma shrx32_hw r i n:
  st (KRpseudo r) = Int.unsigned i -> Int.ltu n (Int.repr 31) = true ->
  mask 64 (snd (eval_kexpr W st (shrx32 (lo32 (rd r)) n))) = Int.unsigned (Int.shrx i n).
Proof.
  intros R LT. rewrite Int.shrx_shr_2 by auto.
  unfold shrx32, lo32. hw_eval. mask_norm.
  change (mask 32 31) with (Int.unsigned (Int.repr (Int.zwordsize - 1))).
  rewrite asr32. replace (32 - Int.unsigned n) with (Int.unsigned (Int.sub Int.iwordsize n)).
  2: { unfold Int.ltu in LT. destruct (zlt _ _) as [L|]; [|discriminate].
       change (Int.unsigned (Int.repr 31)) with 31 in L. pose proof (Int.unsigned_range n).
       unfold Int.sub. change (Int.unsigned Int.iwordsize) with 32.
       rewrite Int.unsigned_repr; [lia|]. change Int.max_unsigned with 4294967295. lia. }
  rewrite Int.repr_unsigned, lsr32, add32, asr32. reflexivity.
Qed.

Lemma shrx64_hw r i n:
  st (KRpseudo r) = Int64.unsigned i -> Int.ltu n (Int.repr 63) = true ->
  mask 64 (snd (eval_kexpr W st (shrx64 (rd r) n))) = Int64.unsigned (Int64.shrx' i n).
Proof.
  intros R LT. rewrite Int64.shrx'_shr_2 by auto.
  unfold shrx64. hw_eval. mask_norm.
  change (mask 64 63) with (Int.unsigned (Int.repr 63)).
  rewrite asr64. replace (64 - Int.unsigned n) with (Int.unsigned (Int.sub (Int.repr 64) n)).
  2: { unfold Int.ltu in LT. destruct (zlt _ _) as [L|]; [|discriminate].
       change (Int.unsigned (Int.repr 63)) with 63 in L. pose proof (Int.unsigned_range n).
       unfold Int.sub. change (Int.unsigned (Int.repr 64)) with 64.
       rewrite Int.unsigned_repr; [lia|]. change Int.max_unsigned with 4294967295. lia. }
  rewrite Int.repr_unsigned, lsr64, add64, asr64. apply int64_unsigned_mask_64.
Qed.

Lemma penc_add b i z w n:
  penc base b i z -> mask 64 w = Int64.unsigned n ->
  penc base b (Ptrofs.add i (Ptrofs.of_int64 n)) (mask 64 (z + w)).
Proof.
  unfold penc. intros -> W'. unfold Ptrofs.add, Ptrofs.of_int64.
  rewrite (Ptrofs.unsigned_repr_eq (Int64.unsigned n)), (Ptrofs.unsigned_repr_eq (_ + _)).
  rewrite Ptrofs_modulus_eq. unfold mask in *. change (two_power_nat 64) with M64 in *.
  rewrite <- W'. change Int64.modulus with M64. rewrite Zmod_mod, Zplus_mod_idemp_l, !Zplus_mod_idemp_r.
  rewrite Z.add_assoc, Zplus_mod_idemp_r. reflexivity.
Qed.

Lemma penc_sub b i z w n:
  penc base b i z -> mask 64 w = Int64.unsigned n ->
  penc base b (Ptrofs.sub i (Ptrofs.of_int64 n)) (mask 64 (z - w)).
Proof.
  unfold penc. intros -> W'. unfold Ptrofs.sub, Ptrofs.of_int64.
  rewrite (Ptrofs.unsigned_repr_eq (Int64.unsigned n)), (Ptrofs.unsigned_repr_eq (_ - _)).
  rewrite Ptrofs_modulus_eq. unfold mask in *. change (two_power_nat 64) with M64 in *.
  rewrite <- W'. change Int64.modulus with M64. rewrite Zmod_mod, Zminus_mod_idemp_l, Zminus_mod_idemp_r, Zplus_mod_idemp_r.
  f_equal. ring.
Qed.

Lemma mullhs_hw i0 i:
  mask 64 (snd (eval_binop KMinus
     (let (_, y) := if snd (cmp_val true 64 (Int64.unsigned i0) (mask 64 0) Z.ltb) =? 0
                    then (64%nat, mask 64 0) else (64%nat, Int64.unsigned i) in
      (64%nat, mask 64 (mask 64 (Z.shiftr (Int64.unsigned i0 * Int64.unsigned i)
                                          (Z.pos (Pos.of_succ_nat 63))) - y)))
     (if snd (cmp_val true 64 (Int64.unsigned i) (mask 64 0) Z.ltb) =? 0
      then (64%nat, mask 64 0) else (64%nat, Int64.unsigned i0)))) =
  Int64.unsigned (Int64.mulhs i0 i).
Proof.
  rewrite mulhs64_spec, shiftr64. unfold cmp_val, bool_val.
  change (mask 64 0) with (Int64.unsigned Int64.zero). rewrite !signed_of_64.
  unfold Int64.lt.
  destruct (zlt (Int64.signed i0) (Int64.signed Int64.zero));
  destruct (Z.ltb_spec (Int64.signed i0) (Int64.signed Int64.zero)); try lia;
  destruct (zlt (Int64.signed i) (Int64.signed Int64.zero));
  destruct (Z.ltb_spec (Int64.signed i) (Int64.signed Int64.zero)); try lia;
  cbn [snd fst Z.eqb eval_binop]; change (Int64.unsigned Int64.zero) with 0;
  unfold mask; change (two_power_nat 64) with Int64.modulus;
  rewrite ?Zminus_mod_idemp_l, ?Zmod_mod.
  all: rewrite <- !Z.sub_add_distr, Zminus_mod_idemp_l; reflexivity.
Qed.

Lemma ocmp_hw (m: mem) cond args k (rs: regset):
  realizes base m -> tr_condition cond args = Some k ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  enc (Val.of_optbool (eval_condition cond rs##args m))
      (mask 64 (snd (eval_unop (KZExt 64) (eval_kexpr W st k)))).
Proof.
  intros REAL TR ENC. destruct (eval_condition cond rs##args m) eqn:EC; [|exact I].
  generalize (tr_condition_correct m REAL cond args k rs b TR ENC EC).
  destruct (eval_kexpr W st k) as [w z]. cbn [snd]. intros ->.
  destruct b; cbn; reflexivity.
Qed.
Lemma penc_add_comm b i z w n:
  penc base b i z -> mask 64 w = Int64.unsigned n ->
  penc base b (Ptrofs.add i (Ptrofs.of_int64 n)) (mask 64 (w + z)).
Proof. intros. rewrite Z.add_comm. apply penc_add; auto. Qed.

Ltac penc_w :=
  solve [ apply int64_unsigned_mask_64
        | unfold Int64.add, Int64.mul; rewrite <- ?mask_64_unsigned, ?mask_mask; reflexivity ].

Ltac penc_go :=
  first [ assumption
        | apply penc_add; [penc_go | penc_w]
        | apply penc_add_comm; [penc_go | penc_w]
        | apply penc_sub; [penc_go | penc_w] ].

Ltac solve_special :=
  first
  [ solve [match goal with |- penc _ _ _ _ => rewrite ?mask_mask; penc_go end]
  | solve [match goal with |- _ = Int.unsigned (Int.mulhu _ _) => apply mulhu32 end]
  | solve [match goal with |- _ = Int.unsigned (Int64.hiword _) => apply hiword64 end]
  | solve [match goal with |- _ = Int64.unsigned (Int64.mulhs _ _) => apply mullhs_hw end]
  | solve [match goal with
           | EV: (if Int.ltu ?n ?k then Some (Vint (Int.shrx ?i ?n)) else None) = Some ?v,
             E: st (KRpseudo ?r) = Int.unsigned ?i |- _ =>
               destruct (Int.ltu n k) eqn:LT; [|discriminate];
               injection EV; intros <-; cbn [encodes]; apply (shrx32_hw r i n E LT)
           | EV: (if Int.ltu ?n ?k then Some (Vlong (Int64.shrx' ?i ?n)) else None) = Some ?v,
             E: st (KRpseudo ?r) = Int64.unsigned ?i |- _ =>
               destruct (Int.ltu n k) eqn:LT; [|discriminate];
               injection EV; intros <-; cbn [encodes]; apply (shrx64_hw r i n E LT)
           end]
  | solve [match goal with |- enc (Val.of_optbool _) _ => eapply ocmp_hw; eauto end] ].

(** The global environment in which hardware operations are evaluated:
  the translated operations never refer to globals. *)
Definition empty_ge : RTL.genv :=
  Genv.globalenv (Genv.empty_stbl nil)
    ({| prog_defs := nil; prog_public := nil; prog_main := 1%positive |} : RTL.program).

Theorem tr_operation_correct m op args e (rs: regset) v:
  realizes base m ->
  tr_operation op args = Some e ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_operation empty_ge Vundef op rs##args m = Some v ->
  enc v (mask 64 (snd (eval_kexpr W st e))).
Proof.
  Local Opaque Z.add Z.sub Z.opp Z.mul.
  intros REAL TR ENC EV.
  destruct op; cbn [tr_operation] in TR;
  repeat (match type of TR with
          | match ?a with nil => _ | _ => _ end = _ => destruct a as [|? ?]
          | context [match tr_condition ?c ?l with _ => _ end] =>
              destruct (tr_condition c l) eqn:?
          | tr_addressing32 ?a _ = _ => destruct a; cbn [tr_addressing32] in TR
          | tr_addressing64 ?a _ = _ => destruct a; cbn [tr_addressing64] in TR
          end; try discriminate).
  all: try (injection TR; clear TR; intro; subst e).
  (* Omove *)
  all: try (cbn [eval_operation map] in EV; injection EV; clear EV; intro; subst v;
            rewrite ev_rd; apply enc_mask; apply ENC; cbn; auto; fail).
  (* Ocmp *)
  all: try (match goal with H: tr_condition _ _ = Some _ |- _ =>
              cbn [eval_operation] in EV; injection EV; clear EV; intro; subst v;
              unfold z64; cbn [eval_kexpr];
              destruct (eval_condition _ _ m) eqn:EC; [|exact I];
              erewrite <- (tr_condition_correct m REAL _ _ _ _ _ H) by eauto;
              destruct (eval_kexpr W st _); cbn [eval_unop snd encodes];
              rewrite ?bit_mask64; auto end; fail).
  (* Osel *)
  all: try (match goal with H: tr_condition _ _ = Some _ |- _ =>
              cbn [eval_operation map] in EV; injection EV; clear EV; intro; subst v;
              cbn [eval_kexpr]; rewrite !ev_rd;
              destruct (eval_condition _ _ m) eqn:EC; [|exact I];
              erewrite (tr_condition_correct m REAL _ _ _ _ _ H)
                by (eauto; intros; apply ENC; cbn; auto);
              destruct b; cbn [Val.select bit Z.eqb snd]; apply enc_normalize;
              apply enc_mask; apply ENC; cbn; auto end; fail).
  all: match type of ENC with forall r, In r ?l -> _ => encs ENC l end.
  all: cbn [map] in EV.
  all: repeat match goal with
       | E: encodes _ (Regmap.get ?a ?rs) _ |- _ =>
           revert E; destruct (Regmap.get a rs) eqn:?; intro E; cbn [encodes penc] in E
       end.
  all: cbn in EV; try discriminate.
  all: try (match type of EV with Some _ = Some _ => injection EV; clear EV; intro; subst v; exact I end).
  all: try (match type of EV with Some _ = Some _ => injection EV; clear EV; intro; subst v end);
       cbn [encodes penc]; hw_eval; mask_norm.
  all: first [solve_special | solve_op].
Qed.

End DATAPATH.
