(** * Ursa Major: hardware expressions that compute CompCert values

    One lemma per building block of the datapath: if the operands of a
    hardware expression compute some CompCert values, the expression
    computes the value of CompCert's operation on them.  The theorems about
    a CPU's operations (ursa/arch/<cpu>/HWArchproof.v) follow by putting
    these together, with the tactic [hw]. *)

Require Import Coqlib Zbits Maps AST Integers Floats Values Memory Globalenvs Registers KIR HWBase.
Require Import RTLtoKIRproof UrsaCircuit.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Local Opaque Z.add Z.sub Z.opp Z.mul Z.shiftl Z.shiftr.

Section DATAPATH.

Context `{P64: PTR64}.
Variable base: block -> Z.
Variable W: kreg -> nat.
Variable st: kstate.

Notation enc := (encodes (penc base)).
Notation ev := (eval_kexpr W st).

(** [e] is 32 bits wide and computes [v], if [v] is an integer. *)
Definition i32 (e: kexpr) (v: val) : Prop :=
  forall n, v = Vint n -> ev e = (32%nat, Int.unsigned n).

(** [e] is 64 bits wide and computes (an encoding of) [v]. *)
Definition i64 (e: kexpr) (v: val) : Prop :=
  exists z, ev e = (64%nat, z) /\ enc v z.

(** The 64-bit register that receives [e] holds [v]. *)
Definition fin (e: kexpr) (v: val) : Prop := enc v (mask 64 (snd (ev e))).

(** The results of 32-bit operations. *)
Definition res32 (v: val) : Prop := match v with Vundef | Vint _ => True | _ => False end.

Lemma fin_z64 e v: i32 e v -> res32 v -> fin (z64 e) v.
Proof.
  intros I R. unfold fin. destruct v; try contradiction; cbn [encodes]; auto.
  unfold z64. cbn [eval_kexpr]. rewrite (I _ eq_refl). cbn [eval_unop snd].
  rewrite !mask64_int. auto.
Qed.

Lemma fin_i64 e v: i64 e v -> fin e v.
Proof. intros (z & E & X). unfold fin. rewrite E. apply enc_mask; auto. Qed.

(** ** Operands *)

Lemma i64_rd r v: pseudo_64 W -> enc v (st (KRpseudo r)) -> i64 (rd r) v.
Proof. intros W64 E. exists (st (KRpseudo r)); split; auto. apply ev_rd; auto. Qed.

Lemma i32_lo_rd r v: pseudo_64 W -> enc v (st (KRpseudo r)) -> i32 (lo32 (rd r)) v.
Proof. intros W64 E n ->. apply eval_lo32_int; auto. Qed.

Lemma i32_c32 n: i32 (c32 n) (Vint n).
Proof. intros m E. inv E. apply eval_c32. Qed.
Lemma i32_z32c z: i32 (z32c z) (Vint (Int.repr z)).
Proof. intros m E. inv E. unfold z32c. cbn [eval_kexpr]. rewrite int_unsigned_mask_32. auto. Qed.
Lemma i32_zero: i32 (KEconst 32 0) (Vint Int.zero).
Proof. intros m E. inv E. reflexivity. Qed.
Lemma i64_c64 n: i64 (c64 n) (Vlong n).
Proof. exists (Int64.unsigned n); split. apply eval_c64. reflexivity. Qed.
Lemma i64_z64c z: i64 (z64c z) (Vlong (Int64.repr z)).
Proof. exists (Int64.unsigned (Int64.repr z)); split; [|reflexivity]. unfold z64c. cbn [eval_kexpr]. rewrite int64_unsigned_mask_64. auto. Qed.
Lemma i64_ptrofs o: i64 (z64c (Ptrofs.unsigned o)) (Vlong (Ptrofs.to_int64 o)).
Proof. apply i64_z64c. Qed.
Lemma i64_zero: i64 (KEconst 64 0) (Vlong Int64.zero).
Proof. exists 0; split; reflexivity. Qed.

(** ** 32-bit operations *)

Ltac go32 :=
  intros; intros ? RES;
  repeat match goal with v: val |- _ => destruct v; try discriminate end;
  cbn in RES; rewrite ?ptr64_true in RES; cbn in RES; try discriminate;
  repeat match type of RES with (if ?b then _ else _) = _ => destruct b; try discriminate end;
  inversion RES; subst; clear RES;
  repeat match goal with I: i32 _ (Vint _) |- _ => specialize (I _ eq_refl) end;
  unfold bin; cbn [eval_kexpr];
  repeat match goal with I: ev _ = _ |- _ => rewrite I; clear I end;
  cbn [eval_binop eval_unop]; f_equal.

Lemma i32_add a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KPlus a b) (Val.add v1 v2).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_sub a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KMinus a b) (Val.sub v1 v2).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_mul a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KMul a b) (Val.mul v1 v2).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_and a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KAnd a b) (Val.and v1 v2).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_or a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KOr a b) (Val.or v1 v2).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_xor a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KXor a b) (Val.xor v1 v2).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_neg a v: i32 a v -> i32 (bin KMinus (KEconst 32 0) a) (Val.neg v).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_not a v: i32 a v -> i32 (KEunop KNot a) (Val.notint v).
Proof. go32. apply not32. Qed.
Lemma i32_shl a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KLsl a b) (Val.shl v1 v2).
Proof. go32. apply mask_32_unsigned. Qed.
Lemma i32_shru a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KLsr a b) (Val.shru v1 v2).
Proof. go32. apply lsr32. Qed.
Lemma i32_shr a b v1 v2: i32 a v1 -> i32 b v2 -> i32 (bin KAsr a b) (Val.shr v1 v2).
Proof. go32. apply asr32. Qed.

Lemma i32_lo a v: i64 a v -> i32 (lo32 a) (Val.loword v).
Proof.
  intros (z & E & X) n RES. destruct v; try discriminate. inv RES. cbn in X; subst z.
  unfold lo32. cbn [eval_kexpr]. rewrite E. cbn [eval_unop Z.of_nat]. rewrite Z.shiftr_0_r.
  f_equal. apply mask_32_unsigned.
Qed.
Lemma i32_hi a v: i64 a v -> i32 (hi32 a) (Val.hiword v).
Proof.
  intros (z & E & X) n RES. destruct v; try discriminate. inv RES. cbn in X; subst z.
  unfold hi32. cbn [eval_kexpr]. rewrite E. cbn [eval_unop]. f_equal. apply hiword64.
Qed.

(** The low [w] bits, extended. *)
Lemma mask_le w w' z: (w <= w')%nat -> mask w' (mask w z) = mask w z.
Proof.
  intros. apply mask_small. pose proof (mask_range w z).
  assert (two_power_nat w <= two_power_nat w').
  { rewrite !two_power_nat_two_p. apply two_p_monotone. lia. }
  lia.
Qed.

Lemma i32_zext s a v: 0 < s <= 32 -> i32 a v ->
  i32 (KEunop (KZExt 32) (KEunop (KSlice 0 (Z.to_nat s)) a)) (Val.zero_ext s v).
Proof.
  intros R. go32. rewrite Z.shiftr_0_r, mask_le by lia.
  rewrite <- (Z2Nat.id s) at 2 by lia. rewrite <- zext32 by lia. rewrite !mask_le by lia. auto.
Qed.
Lemma i32_sext s a v: 0 < s <= 32 -> i32 a v ->
  i32 (KEunop (KSExt 32) (KEunop (KSlice 0 (Z.to_nat s)) a)) (Val.sign_ext s v).
Proof.
  intros R. go32. rewrite Z.shiftr_0_r.
  rewrite sext32 by lia. rewrite Z2Nat.id by lia. auto.
Qed.

(** ** 64-bit operations *)

Ltac go64 :=
  intros;
  repeat match goal with I: i64 _ _ |- _ => destruct I as (? & ? & ?) end;
  unfold bin, i64; cbn [eval_kexpr];
  repeat match goal with I: ev ?a = _ |- context [ev ?a] => rewrite I end;
  repeat match goal with |- context [ev ?a] => destruct (ev a) eqn:? end;
  cbn [eval_binop eval_unop]; eexists; (split; [reflexivity|]);
  repeat match goal with v: val |- _ => destruct v end;
  cbn; try exact I; rewrite ?ptr64_true; cbn; try exact I;
  repeat match goal with |- context [if Int.ltu ?a ?b then _ else _] => destruct (Int.ltu a b); cbn; try exact I end;
  repeat match goal with
         | I: i32 _ (Vint _) |- _ => specialize (I _ eq_refl)
         | A: ev ?a = _, B: ev ?a = _ |- _ => rewrite A in B; inversion B; clear B
         | X: encodes _ _ _ |- _ => cbn in X
         end; subst.

Lemma i64_add a b v1 v2: i64 a v1 -> i64 b v2 -> i64 (bin KPlus a b) (Val.addl v1 v2).
Proof.
  go64; first [ apply mask_64_unsigned
              | apply penc_add; [assumption | apply int64_unsigned_mask_64]
              | apply penc_add_comm; [assumption | apply int64_unsigned_mask_64] ].
Qed.

Lemma penc_diff b i j z1 z2: penc base b i z1 -> penc base b j z2 ->
  mask 64 (z1 - z2) = Int64.unsigned (Ptrofs.to_int64 (Ptrofs.sub i j)).
Proof.
  unfold penc. intros -> ->. unfold Ptrofs.to_int64, Ptrofs.sub. zm. f_equal. ring.
Qed.

Lemma i64_sub a b v1 v2: i64 a v1 -> i64 b v2 -> i64 (bin KMinus a b) (Val.subl v1 v2).
Proof.
  go64; try apply mask_64_unsigned.
  - apply penc_sub; [assumption | apply int64_unsigned_mask_64].
  - destruct (eq_block _ _); cbn; [subst | exact I]. eapply penc_diff; eauto.
Qed.
Lemma i64_mul a b v1 v2: i64 a v1 -> i64 b v2 -> i64 (bin KMul a b) (Val.mull v1 v2).
Proof. go64. apply mask_64_unsigned. Qed.
Lemma i64_and a b v1 v2: i64 a v1 -> i64 b v2 -> i64 (bin KAnd a b) (Val.andl v1 v2).
Proof. go64. apply mask_64_unsigned. Qed.
Lemma i64_or a b v1 v2: i64 a v1 -> i64 b v2 -> i64 (bin KOr a b) (Val.orl v1 v2).
Proof. go64. apply mask_64_unsigned. Qed.
Lemma i64_xor a b v1 v2: i64 a v1 -> i64 b v2 -> i64 (bin KXor a b) (Val.xorl v1 v2).
Proof. go64. apply mask_64_unsigned. Qed.
Lemma i64_neg a v: i64 a v -> i64 (bin KMinus (KEconst 64 0) a) (Val.negl v).
Proof. go64. apply mask_64_unsigned. Qed.
Lemma i64_not a v: i64 a v -> i64 (KEunop KNot a) (Val.notl v).
Proof. go64. apply not64. Qed.
Lemma i64_shl a b v1 v2: i64 a v1 -> i32 b v2 -> i64 (bin KLsl a b) (Val.shll v1 v2).
Proof. go64. apply mask_64_unsigned. Qed.
Lemma i64_shru a b v1 v2: i64 a v1 -> i32 b v2 -> i64 (bin KLsr a b) (Val.shrlu v1 v2).
Proof. go64. apply lsr64. Qed.
Lemma i64_shr a b v1 v2: i64 a v1 -> i32 b v2 -> i64 (bin KAsr a b) (Val.shrl v1 v2).
Proof. go64. apply asr64. Qed.

Lemma i64_z64 a v: i32 a v -> i64 (z64 a) (Val.longofintu v).
Proof. unfold z64. go64. apply mask_64_unsigned. Qed.
Lemma i64_s64 a v: i32 a v -> i64 (s64 a) (Val.longofint v).
Proof. unfold s64. go64. rewrite signed_of_32. apply mask_64_unsigned. Qed.

Lemma i64_zext s a v: 0 < s <= 64 -> i64 a v ->
  i64 (KEunop (KZExt 64) (KEunop (KSlice 0 (Z.to_nat s)) a)) (Val.zero_ext_l s v).
Proof.
  intros R. go64. rewrite Z.shiftr_0_r. unfold Int64.zero_ext. rewrite Zzero_ext_mod by lia.
  rewrite <- (Z2Nat.id s) at 2 by lia. rewrite <- two_power_nat_two_p.
  apply mask_64_unsigned.
Qed.
Lemma i64_sext s a v: 0 < s <= 64 -> i64 a v ->
  i64 (KEunop (KSExt 64) (KEunop (KSlice 0 (Z.to_nat s)) a)) (Val.sign_ext_l s v).
Proof.
  intros R. go64. rewrite Z.shiftr_0_r. unfold Int64.sign_ext.
  rewrite <- (Z2Nat.id s) at 3 by lia. rewrite sign_ext_signed_of by lia. apply mask_64_unsigned.
Qed.

(** ** Rotations, by [n < w] *)

Lemma i32_ror a v (n: int): Int.ltu n Int.iwordsize = true -> i32 a v ->
  i32 (bin KOr (bin KLsr a (z32c (Int.unsigned n))) (bin KLsl a (z32c (32 - Int.unsigned n))))
      (Val.ror v (Vint n)).
Proof.
  intros LT. unfold z32c. go32. rewrite !int_unsigned_mask_32.
  rewrite <- ror32. unfold Int.ltu in LT. destruct (zlt _ _) as [L|]; [|discriminate].
  change (Int.unsigned Int.iwordsize) with 32 in L. pose proof (Int.unsigned_range n).
  rewrite (Z.mod_small (Int.unsigned n) 32) by lia. auto.
Qed.

Lemma i64_ror a v (n: int): Int.ltu n Int64.iwordsize' = true -> i64 a v ->
  i64 (bin KOr (bin KLsr a (z32c (Int.unsigned n))) (bin KLsl a (z32c (64 - Int.unsigned n))))
      (Val.rorl v (Vint n)).
Proof.
  intros LT. unfold z32c. go64. rewrite !int_unsigned_mask_32.
  rewrite <- ror64. unfold Int.ltu in LT. destruct (zlt _ _) as [L|]; [|discriminate].
  change (Int.unsigned Int64.iwordsize') with 64 in L. pose proof (Int.unsigned_range n).
  rewrite (Z.mod_small (Int.unsigned n) 64) by lia. rewrite mask_mask. auto.
Qed.

(** ** Operations that are the whole expression *)

Lemma fin_concat a b v1 v2: i32 a v1 -> i32 b v2 -> fin (bin KConcat a b) (Val.longofwords v1 v2).
Proof.
  intros A B. unfold fin. destruct v1; try exact I. destruct v2; try exact I.
  unfold bin. cbn [eval_kexpr]. rewrite (A _ eq_refl), (B _ eq_refl). cbn. apply ofwords64.
Qed.

Lemma fin_mulhs32 a b v1 v2: i32 a v1 -> i32 b v2 ->
  fin (z64 (hi32 (bin KMul (s64 a) (s64 b)))) (Val.mulhs v1 v2).
Proof.
  intros A B. apply fin_z64; [|destruct v1; try exact I; destruct v2; exact I].
  revert A B. unfold hi32, s64. go32. apply mulhs32.
Qed.
Lemma fin_mulhu32 a b v1 v2: i32 a v1 -> i32 b v2 ->
  fin (z64 (hi32 (bin KMulFull a b))) (Val.mulhu v1 v2).
Proof.
  intros A B. apply fin_z64; [|destruct v1; try exact I; destruct v2; exact I].
  revert A B. unfold hi32. go32. apply mulhu32.
Qed.

Lemma mulhu64_1 x y:
  mask 64 (Z.shiftr (Int64.unsigned x * Int64.unsigned y) (Z.of_nat 64)) = Int64.unsigned (Int64.mulhu x y).
Proof. rewrite <- mulhu64, mask_mask. reflexivity. Qed.

Lemma fin_mullhu a b v1 v2: i64 (rd a) v1 -> i64 (rd b) v2 ->
  fin (mullhu_expr a b) (Val.mullhu v1 v2).
Proof.
  intros A B. apply fin_i64. revert A B. go64. apply mulhu64_1.
Qed.
Lemma fin_mullhs a b v1 v2: i64 (rd a) v1 -> i64 (rd b) v2 ->
  fin (mullhs_expr a b) (Val.mullhs v1 v2).
Proof.
  intros (z1 & E1 & X1) (z2 & E2 & X2). unfold fin.
  destruct v1; try exact I. destruct v2; try exact I. cbn in X1, X2; subst.
  unfold bin. cbn [eval_kexpr]. rewrite E1, E2. apply mullhs_hw.
Qed.

Lemma fin_shrx32 r v n v': pseudo_64 W -> enc v (st (KRpseudo r)) -> Val.shrx v (Vint n) = Some v' ->
  fin (shrx32 (lo32 (rd r)) n) v'.
Proof.
  intros W64 E EV. destruct v; try discriminate. cbn in EV.
  destruct (Int.ltu n (Int.repr 31)) eqn:LT; [|discriminate]. inv EV.
  apply (shrx32_hw W W64 st r i n E LT).
Qed.
Lemma fin_shrx64 r v n v': pseudo_64 W -> enc v (st (KRpseudo r)) -> Val.shrxl v (Vint n) = Some v' ->
  fin (shrx64 (rd r) n) v'.
Proof.
  intros W64 E EV. destruct v; try discriminate. cbn in EV.
  destruct (Int.ltu n (Int.repr 63)) eqn:LT; [|discriminate]. inv EV.
  apply (shrx64_hw W W64 st r i n E LT).
Qed.

Lemma fin_float f: fin (c64 (Float.to_bits f)) (Vfloat f).
Proof. unfold fin. rewrite eval_c64. apply int64_unsigned_mask_64. Qed.
Lemma fin_single f: fin (z64 (c32 (Float32.to_bits f))) (Vsingle f).
Proof.
  unfold fin, z64. cbn [eval_kexpr]. rewrite eval_c32. cbn [eval_unop snd encodes].
  rewrite !mask64_int. auto.
Qed.

(** ** Conditions *)

Section COND.

Variable m: mem.
Hypothesis REAL: realizes base m.

(** [e] computes the condition [o], if it is defined. *)
Definition icond (e: kexpr) (o: option bool) : Prop :=
  forall b, o = Some b -> snd (ev e) = bit b.

Lemma cond_cmp32 c a b v1 v2: i32 a v1 -> i32 b v2 -> icond (tr_cmp true c a b) (Val.cmp_bool c v1 v2).
Proof.
  intros A B x E. destruct v1; try discriminate. destruct v2; try discriminate. inv E.
  rewrite tr_cmp_kcmp. cbn [eval_kexpr]. rewrite (A _ eq_refl), (B _ eq_refl). apply cmp_signed_32.
Qed.
Lemma cond_cmpu32 c a b v1 v2 vp: i32 a v1 -> i32 b v2 ->
  icond (tr_cmp false c a b) (Val.cmpu_bool vp c v1 v2).
Proof.
  intros A B x E. unfold Val.cmpu_bool in E. rewrite ptr64_true in E.
  destruct v1; try discriminate; destruct v2; try discriminate. inv E.
  rewrite tr_cmp_kcmp. cbn [eval_kexpr]. rewrite (A _ eq_refl), (B _ eq_refl). apply cmp_unsigned_32.
Qed.
Lemma cond_cmp64 c a b v1 v2: i64 a v1 -> i64 b v2 -> icond (tr_cmp true c a b) (Val.cmpl_bool c v1 v2).
Proof.
  intros (z1 & E1 & X1) (z2 & E2 & X2) x E.
  destruct v1; try discriminate. destruct v2; try discriminate. inv E. cbn in X1, X2; subst.
  rewrite tr_cmp_kcmp. cbn [eval_kexpr]. rewrite E1, E2. apply cmp_signed_64.
Qed.
Lemma cond_cmpu64 c a b v1 v2: i64 a v1 -> i64 b v2 ->
  icond (tr_cmp false c a b) (Val.cmplu_bool (Mem.valid_pointer m) c v1 v2).
Proof.
  intros (z1 & E1 & X1) (z2 & E2 & X2) x E.
  rewrite tr_cmp_kcmp. cbn [eval_kexpr]. rewrite E1, E2, kcmp_unsigned_raw. f_equal.
  eapply cmplu_correct; eauto.
Qed.

Lemma fin_cmp k o: icond k o -> fin (z64 k) (Val.of_optbool o).
Proof.
  intros C. unfold fin. destruct o as [b|]; [|exact I]. specialize (C _ eq_refl).
  unfold z64. cbn [eval_kexpr]. destruct (ev k). cbn in C. subst. destruct b; reflexivity.
Qed.
Lemma fin_sel k o a b v1 v2 t: icond k o -> i64 a v1 -> i64 b v2 ->
  fin (KEmux k a b) (Val.select o v1 v2 t).
Proof.
  intros C (z1 & E1 & X1) (z2 & E2 & X2). unfold fin. destruct o as [x|]; [|exact I].
  cbn [eval_kexpr]. rewrite (C _ eq_refl), E1, E2.
  destruct x; cbn [Val.select bit Z.eqb snd]; apply enc_normalize; auto; apply enc_mask; auto.
Qed.

End COND.
End DATAPATH.

(** ** Putting them together *)

Lemma i32_intro W st e v:
  (forall n, v = Vint n -> eval_kexpr W st e = (32%nat, Int.unsigned n)) -> i32 W st e v.
Proof. auto. Qed.
Lemma icond_intro W st e o: (forall b, o = Some b -> snd (eval_kexpr W st e) = bit b) -> icond W st e o.
Proof. auto. Qed.
Lemma icond_elim W st e o b: icond W st e o -> o = Some b -> snd (eval_kexpr W st e) = bit b.
Proof. auto. Qed.
Lemma fin_elim `{PTR64} base W st e v:
  fin base W st e v -> encodes (penc base) v (mask 64 (snd (eval_kexpr W st e))).
Proof. auto. Qed.

(** Keeps the search below from looking inside. *)
Global Opaque i32 i64 fin icond.

Ltac solve_res32 :=
  repeat match goal with |- context [Regmap.get ?r ?rs] => destruct (Regmap.get r rs) end;
  cbn; rewrite ?ptr64_true; cbn;
  repeat match goal with |- context [if ?b then _ else _] => destruct b; cbn end; exact I.

(** The lemmas about a CPU's own operands. *)
Ltac hw_arch := fail.

(** Follows the expression: there is one lemma per operator. *)
Ltac hw :=
  first
  [ assumption
  | eapply i64_rd; eassumption
  | eapply i32_lo_rd; eassumption
  | apply i32_c32 | apply i32_z32c | apply i32_zero
  | apply i64_c64 | apply i64_z64c | apply i64_zero
  | hw_arch
  | apply i32_neg; hw | apply i64_neg; hw
  | apply i32_add; hw
  | apply i32_sub; hw
  | apply i32_mul; hw
  | apply i32_and; hw
  | apply i32_or; hw
  | apply i32_xor; hw
  | apply i32_not; hw
  | apply i32_shl; hw
  | apply i32_shru; hw
  | apply i32_shr; hw
  | eapply i32_lo; hw
  | eapply i32_hi; hw
  | apply i64_add; hw
  | apply i64_sub; hw
  | apply i64_mul; hw
  | apply i64_and; hw
  | apply i64_or; hw
  | apply i64_xor; hw
  | apply i64_not; hw
  | apply i64_shl; hw
  | apply i64_shru; hw
  | apply i64_shr; hw
  | apply i64_z64; hw
  | apply i64_s64; hw
  | apply cond_cmp32; hw
  | apply cond_cmpu32; hw
  | eapply cond_cmp64; hw
  | eapply cond_cmpu64; [eassumption | hw | hw]
  | apply fin_float | apply fin_single
  | apply fin_concat; hw
  | apply fin_mulhs32; hw
  | apply fin_mulhu32; hw
  | apply fin_mullhu; hw
  | apply fin_mullhs; hw
  | apply fin_z64; [hw | solve_res32]
  | apply fin_i64; hw ].

(** What the arguments of an operation are, as separate facts. *)
Ltac operands ENC :=
  match type of ENC with
  | forall r, In r (?a :: ?l) -> @?P r =>
      let H := fresh "E" in
      pose proof (ENC a (or_introl eq_refl)) as H; cbv beta in H;
      let T := fresh "ENC" in
      assert (T: forall r, In r l -> P r) by (intros; apply ENC; right; assumption);
      cbv beta in T; clear ENC; operands T
  | _ => idtac
  end.
