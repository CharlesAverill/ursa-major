(** * Simplification of KIR expressions ([-fhw-simp])

    HWFast composes the operations of a cycle by substitution
    ([HWFast.subst]).  The operations come from CompCert's selection for
    the CPU, where some shapes are free and are not in a circuit: a
    rotation by 3 is [(x * 8 + 0) | (x >> 61)] (x86's [lea]), an index is
    [i * 120 + 0], a constant that was propagated into a cycle is still
    computed there.  A product by a constant then costs a multiplier (64
    bits: three, KIRopt), and counts 4 in the depth of the cycle, so the
    cycle ends too early.

    [ssubst] is [subst] with constructors that simplify:
    - operators on constants are computed;
    - [x + 0], [x | 0], [x ^ 0] and extensions that change nothing go;
    - [x * 2^k] is a shift (wires), and a product by a constant with few
      nonzero digits (signed: 120 = 128 - 8) is sums of shifts.

    [ssubst_eval]: the same value as [subst], and the same width, in any
    state.  [ddepth] is the measure of depth that goes with it: wires
    (rotations, masks, inversions) count 0. *)

Require Import Coqlib Maps.
Require Import KIR.

Local Open Scope Z_scope.

(** The width of [e], if it is known: pseudo-registers have 64 bits. *)
Fixpoint swidth (e: kexpr) : option nat :=
  match e with
  | KEconst w _ => Some w
  | KEread (KRpseudo _) => Some data_width
  | KEread _ => None
  | KEunop KNot e1 => swidth e1
  | KEunop (KSExt w) _ | KEunop (KZExt w) _ | KEunop (KSlice _ w) _ => Some w
  | KEbinop op e1 e2 =>
      match op with
      | KAnd | KOr | KXor | KLsl | KLsr | KAsr | KPlus | KMinus | KMul => swidth e1
      | KMulFull | KConcat => match swidth e1, swidth e2 with Some a, Some b => Some (a + b)%nat | _, _ => None end
      | _ => Some 1%nat
      end
  | KEmux _ e1 e2 =>
      match swidth e1, swidth e2 with
      | Some a, Some b => if Nat.eqb a b then Some a else None
      | _, _ => None
      end
  | KEext _ _ _ => Some data_width
  end.

(** The value of [e] is below [2^width], whatever the state. *)
Fixpoint ranged (e: kexpr) : bool :=
  match e with
  | KEread _ => false
  | KEbinop (KMulFull | KConcat) _ _ => false
  | KEmux _ e1 e2 => ranged e1 && ranged e2
  | _ => true
  end.

Definition has_width (e: kexpr) (w: nat) : bool :=
  match swidth e with Some w' => Nat.eqb w' w | None => false end.

(** [e] is its own extension to [w] bits. *)
Definition exactly (e: kexpr) (w: nat) : bool := ranged e && has_width e w.

Definition kconst (v: kval) : option kexpr :=
  if Z.eqb (mask (fst v) (snd v)) (snd v) then Some (KEconst (fst v) (snd v)) else None.

Definition is_zero (e: kexpr) : bool :=
  match e with KEconst w v => Z.eqb (mask w v) 0 | _ => false end.

Definition orelse (o: option kexpr) (e: kexpr) : kexpr := match o with Some e' => e' | None => e end.

Definition sunop (op: kunop) (e: kexpr) : kexpr :=
  match op, e with
  | _, KEconst w v => orelse (kconst (eval_unop op (w, mask w v))) (KEunop op e)
  | KZExt w, _ => if exactly e w then e else KEunop op e
  | KSlice O w, KEunop (KZExt w') e1 =>
      if Nat.leb w w' && exactly e1 w then e1 else KEunop op e
  | _, _ => KEunop op e
  end.

(** [e * 2^k].  A shift by the width or more is 0, and is written so: it is 0
    in Kôika's semantics and in Verilog, but not in the C++ of Kôika's
    simulator, where such a shift is undefined.  [x * -1] is [0 - x], not
    [(x << 64) - x]. *)
Definition shl (e: kexpr) (k: Z) : option kexpr :=
  match swidth e with
  | Some w =>
      if Z.leb (Z.of_nat w) k then Some (KEconst w 0) else
      if Z.leb 0 k && Z.ltb k 128 then Some (KEbinop KLsl e (KEconst 7 k)) else None
  | None => None
  end.

(** [e * c] for a constant [c > 0], with at most [fuel] sums. *)

Fixpoint mulc (fuel: nat) (e: kexpr) (c: Z) : option kexpr :=
  let l := Z.log2 c in
  if Z.eqb c (2 ^ l) then shl e l else
  match fuel with
  | O => None
  | S fuel' =>
      let k := Z.log2 (Z.land c (- c)) in           (* the lowest digit *)
      let up := Z.testbit c (k + 1) in               (* ... is -1 *)
      match mulc fuel' e (if up then c + 2 ^ k else c - 2 ^ k), shl e k with
      | Some a, Some b => Some (KEbinop (if up then KMinus else KPlus) a b)
      | _, _ => None
      end
  end.

(** Sums that a product by a constant may cost. *)
Definition mul_sums : nat := 2.

Definition unit_right (e1 e2: kexpr) : option kexpr :=
  if is_zero e2 && ranged e1 then Some e1 else None.

Definition unit_left (e1 e2: kexpr) : option kexpr :=
  match e1 with
  | KEconst w _ => if is_zero e1 && exactly e2 w then Some e2 else None
  | _ => None
  end.

Definition sbinop (op: kbinop) (e1 e2: kexpr) : kexpr :=
  let e := KEbinop op e1 e2 in
  match e1, e2 with
  | KEconst w1 v1, KEconst w2 v2 => orelse (kconst (eval_binop op (w1, mask w1 v1) (w2, mask w2 v2))) e
  | _, _ =>
      match op with
      | KPlus | KOr | KXor =>
          match unit_right e1 e2 with Some x => x | None => orelse (unit_left e1 e2) e end
      | KMinus => orelse (unit_right e1 e2) e
      | KMul =>
          match e2 with
          | KEconst w2 v2 => if Z.ltb 0 (mask w2 v2) then orelse (mulc mul_sums e1 (mask w2 v2)) e else e
          | _ => e
          end
      | _ => e
      end
  end.

Definition smux (c e1 e2: kexpr) : kexpr :=
  match c with
  | KEconst w v => if Z.eqb (mask w v) 0 then e2 else e1
  | _ => KEmux c e1 e2
  end.

Fixpoint ssubst (env: PTree.t kexpr) (e: kexpr) : kexpr :=
  match e with
  | KEread (KRpseudo r) =>
      match env!r with
      | Some (KEunop op e') => sunop op e'
      | Some e' => e'
      | None => e
      end
  | KEread _ | KEconst _ _ => e
  | KEunop op e1 => sunop op (ssubst env e1)
  | KEbinop op e1 e2 => sbinop op (ssubst env e1) (ssubst env e2)
  | KEmux c e1 e2 => smux (ssubst env c) (ssubst env e1) (ssubst env e2)
  | KEext f e1 e2 => KEext f (ssubst env e1) (ssubst env e2)
  end.

(** ** Depth *)

Fixpoint wires (e: kexpr) : kexpr :=
  match e with KEunop (KZExt _) e1 => wires e1 | _ => e end.

(** Two shifts by constants, whose bits do not meet: a rotation. *)
Definition disjoint_shifts (e1 e2: kexpr) : bool :=
  match wires e1, wires e2 with
  | KEbinop KLsl _ (KEconst wa a), KEbinop KLsr _ (KEconst wb b)
  | KEbinop KLsr _ (KEconst wa a), KEbinop KLsl _ (KEconst wb b) => Z.leb 64 (mask wa a + mask wb b)
  | _, _ => false
  end.

Definition is_kconst (e: kexpr) : bool := match wires e with KEconst _ _ => true | _ => false end.

(** The unit is a level of logic with its wires, about 1.2 ns on an ECP5: a
    carry chain takes two, a product of 32 bits (four DSP blocks and their
    sums) eight. *)
Fixpoint ddepth (e: kexpr) : nat :=
  match e with
  | KEread _ | KEconst _ _ => 0
  | KEunop _ e1 => ddepth e1
  | KEbinop op e1 e2 =>
      let d := Nat.max (ddepth e1) (ddepth e2) in
      match op with
      | KMul | KMulFull => 8 + d
      | KConcat => d
      | KLsl | KLsr | KAsr => if is_kconst e2 then d else 2 + d
      | KAnd => if is_kconst e2 then d else S d
      | KOr | KXor => if is_kconst e2 || disjoint_shifts e1 e2 then d else S d
      | _ => 2 + d
      end
  | KEmux c e1 e2 => S (Nat.max (ddepth c) (Nat.max (ddepth e1) (ddepth e2)))
  | KEext _ e1 e2 => S (Nat.max (ddepth e1) (ddepth e2))
  end%nat.

(** ** The same values *)

Section EVAL.

Variable W: kreg -> nat.
Hypothesis W64: forall r, W (KRpseudo r) = data_width.
Variable st: kstate.
Notation ev := (eval_kexpr W st).

Lemma tpn n: two_power_nat n = 2 ^ Z.of_nat n.
Proof. rewrite two_power_nat_equiv. reflexivity. Qed.

Lemma mask_mask w v: mask w (mask w v) = mask w v.
Proof. unfold mask. apply Z.mod_mod. rewrite tpn. apply Z.pow_nonzero; lia. Qed.

Lemma swidth_ok e w: swidth e = Some w -> fst (ev e) = w.
Proof.
  revert w. induction e as [w0 v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [swidth eval_kexpr]; intros w E.
  - inv E; auto.
  - destruct r; inv E. cbn. auto.
  - destruct (ev e1) as [w1 x1]. cbn [fst] in *. destruct op; cbn in *; auto; inv E; auto.
  - destruct (ev e1) as [w1 x1], (ev e2) as [w2 x2]. cbn [fst] in *.
    destruct op; cbn; auto;
      try (inv E; unfold cmp_val; destruct signed; reflexivity);
      try (inv E; reflexivity);
      (destruct (swidth e1); [|discriminate]; destruct (swidth e2); [|discriminate]; inv E;
       rewrite (IH1 _ eq_refl), (IH2 _ eq_refl); reflexivity).
  - destruct (swidth e1) as [a|]; [|discriminate]. destruct (swidth e2) as [b|]; [|discriminate].
    destruct (Nat.eqb_spec a b); inv E. destruct (snd (ev c) =? 0); auto.
  - inv E; auto.
Qed.

Lemma ranged_ok e: ranged e = true -> mask (fst (ev e)) (snd (ev e)) = snd (ev e).
Proof.
  assert (B: forall b, mask 1 (if b: bool then 1 else 0) = if b then 1 else 0) by (intros []; reflexivity).
  induction e as [w0 v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [ranged eval_kexpr]; intros E.
  - apply mask_mask.
  - discriminate.
  - destruct (ev e1) as [w1 x1]. destruct op; cbn; apply mask_mask.
  - destruct (ev e1) as [w1 x1], (ev e2) as [w2 x2].
    destruct op; try discriminate; cbn; try apply mask_mask; try apply B;
      unfold cmp_val; destruct signed; cbn; apply B.
  - apply andb_true_iff in E as [E1 E2]. destruct (snd (ev c) =? 0); auto.
  - apply mask_mask.
Qed.

Lemma exactly_ok e w: exactly e w = true -> ev e = (w, snd (ev e)) /\ mask w (snd (ev e)) = snd (ev e).
Proof.
  unfold exactly, has_width. intros E. apply andb_true_iff in E as [R E].
  destruct (swidth e) as [w'|] eqn:SW; [|discriminate]. apply Nat.eqb_eq in E. subst w'.
  apply swidth_ok in SW. apply ranged_ok in R. rewrite SW in R. split; auto.
  destruct (ev e); cbn in *; congruence.
Qed.

Lemma kconst_ok v e: kconst v = Some e -> ev e = v.
Proof.
  unfold kconst. destruct (Z.eqb_spec (mask (fst v) (snd v)) (snd v)); intros E; inv E.
  cbn. rewrite e0. destruct v; auto.
Qed.

Lemma orelse_ok o e v: (forall e', o = Some e' -> ev e' = v) -> ev e = v -> ev (orelse o e) = v.
Proof. destruct o; cbn; auto. Qed.

Lemma sunop_ok op e: ev (sunop op e) = eval_unop op (ev e).
Proof.
  assert (Z: forall w, (if exactly e w then ev e else ev (KEunop (KZExt w) e)) = eval_unop (KZExt w) (ev e)).
  { intros w. destruct (exactly e w) eqn:X; auto. apply exactly_ok in X as [E M].
    rewrite E. cbn. rewrite M. auto. }
  assert (C: forall w v, ev (orelse (kconst (eval_unop op (w, mask w v))) (KEunop op (KEconst w v))) = eval_unop op (w, mask w v)).
  { intros. apply orelse_ok; auto. intros e' K. apply kconst_ok; auto. }
  destruct e as [w v|r|op1 e1|op1 e1 e2|c e1 e2|f e1 e2]; unfold sunop.
  1: { destruct op as [ | | |[|]]; apply C. }
  all: destruct op as [ |w|w|ofs w]; auto.
  all: try (rewrite <- Z; match goal with |- context [exactly ?a ?b] => destruct (exactly a b) end; reflexivity).
  all: try (destruct ofs; reflexivity).
  destruct ofs; auto. destruct op1 as [ |w'|w'|o w']; auto.
  destruct (Nat.leb w w' && exactly e1 w) eqn:X; auto.
  apply andb_true_iff in X as [L X]. apply Nat.leb_le in L. apply exactly_ok in X as [E M].
  cbn [eval_kexpr]. rewrite E. cbn [eval_unop]. rewrite Z.shiftr_0_r. f_equal.
  unfold mask in *. rewrite tpn in *.
  assert (P: 0 < 2 ^ Z.of_nat w) by (apply Z.pow_pos_nonneg; lia).
  assert (Q: 2 ^ Z.of_nat w <= 2 ^ Z.of_nat w') by (apply Z.pow_le_mono_r; lia).
  pose proof (Z.mod_pos_bound (snd (ev e1)) _ P) as B. rewrite M in B.
  rewrite tpn, (Z.mod_small _ (2 ^ Z.of_nat w')) by lia. auto.
Qed.

Lemma shl_ok e k e': shl e k = Some e' ->
  0 <= k /\ ev e' = (fst (ev e), mask (fst (ev e)) (snd (ev e) * 2 ^ k)).
Proof.
  unfold shl. destruct (swidth e) as [w0|] eqn:SW; [|discriminate]. apply swidth_ok in SW.
  destruct (Z.leb_spec (Z.of_nat w0) k).
  - intros E; inv E. split; [lia|]. cbn [eval_kexpr]. f_equal. unfold mask. rewrite tpn.
    set (w := fst (ev e)) in *.
    replace (snd (ev e) * 2 ^ k) with (snd (ev e) * 2 ^ (k - Z.of_nat w) * 2 ^ Z.of_nat w).
    + rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.mod_0_l. apply Z.pow_nonzero; lia.
    + rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia. do 2 f_equal. lia.
  - destruct (Z.leb_spec 0 k), (Z.ltb_spec k 128); cbn [andb]; intros E; inv E.
    split; auto. cbn [eval_kexpr]. destruct (ev e) as [w x]. cbn.
    replace (mask 7 k) with k by (unfold mask; rewrite tpn; symmetry; apply Z.mod_small; cbn; lia).
    rewrite Z.shiftl_mul_pow2 by lia. auto.
Qed.

Lemma mulc_ok fuel e: forall c e', mulc fuel e c = Some e' ->
  ev e' = (fst (ev e), mask (fst (ev e)) (snd (ev e) * c)).
Proof.
  induction fuel as [|fuel IH]; intros c e'; cbn [mulc];
    (destruct (Z.eqb_spec c (2 ^ Z.log2 c)) as [E|_];
     [intros S; apply shl_ok in S as [_ S]; rewrite <- E in S; exact S|]); [discriminate|].
  set (k := Z.log2 (Z.land c (- c))).
  destruct (mulc fuel e _) as [a|] eqn:A; [|discriminate]. destruct (shl e k) as [b|] eqn:B; [|discriminate].
  apply IH in A. apply shl_ok in B as [K B]. intros E. inv E. cbn [eval_kexpr]. rewrite A, B.
  destruct (Z.testbit c (k + 1)); cbn [eval_binop]; f_equal; unfold mask;
    [rewrite <- Zminus_mod | rewrite <- Zplus_mod]; f_equal; ring.
Qed.

Lemma is_zero_ok e: is_zero e = true -> snd (ev e) = 0.
Proof. destruct e; cbn; try discriminate. intros E. apply Z.eqb_eq in E. auto. Qed.

Lemma unit_right_ok e1 e2 e': unit_right e1 e2 = Some e' ->
  snd (ev e2) = 0 /\ ev e' = (fst (ev e1), mask (fst (ev e1)) (snd (ev e1))).
Proof.
  unfold unit_right. destruct (is_zero e2) eqn:Z, (ranged e1) eqn:R; cbn; intros E; inv E.
  split. apply is_zero_ok; auto. rewrite ranged_ok by auto. destruct (ev e'); auto.
Qed.

Lemma unit_left_ok e1 e2 e': unit_left e1 e2 = Some e' ->
  snd (ev e1) = 0 /\ ev e' = (fst (ev e1), mask (fst (ev e1)) (snd (ev e2))).
Proof.
  unfold unit_left. destruct e1; try discriminate.
  destruct (is_zero _) eqn:Z, (exactly e2 width) eqn:X; cbn [andb]; intros E; inv E.
  split. apply is_zero_ok; auto. apply exactly_ok in X as [E M]. cbn [eval_kexpr fst]. rewrite M. auto.
Qed.

Lemma units_ok op e1 e2:
  op = KPlus \/ op = KOr \/ op = KXor ->
  ev (match unit_right e1 e2 with Some x => x | None => orelse (unit_left e1 e2) (KEbinop op e1 e2) end)
  = eval_binop op (ev e1) (ev e2).
Proof.
  intros OP. destruct (unit_right e1 e2) as [x|] eqn:R.
  - apply unit_right_ok in R as [Z ->]. destruct (ev e1) as [w1 x1], (ev e2) as [w2 x2]. cbn in *. subst x2.
    destruct OP as [->|[->| ->]]; cbn; f_equal; f_equal; try (symmetry; first [apply Z.lor_0_r | apply Z.lxor_0_r]). lia.
  - apply orelse_ok; auto. intros e' L. apply unit_left_ok in L as [Z ->].
    destruct (ev e1) as [w1 x1], (ev e2) as [w2 x2]. cbn in *. subst x1.
    destruct OP as [->|[->| ->]]; cbn; f_equal; f_equal; destruct x2; auto.
Qed.

Lemma sbinop_ok op e1 e2: ev (sbinop op e1 e2) = eval_binop op (ev e1) (ev e2).
Proof.
  assert (NC: ev (match op with
      | KPlus | KOr | KXor =>
          match unit_right e1 e2 with Some x => x | None => orelse (unit_left e1 e2) (KEbinop op e1 e2) end
      | KMinus => orelse (unit_right e1 e2) (KEbinop op e1 e2)
      | KMul =>
          match e2 with
          | KEconst w2 v2 => if Z.ltb 0 (mask w2 v2) then orelse (mulc mul_sums e1 (mask w2 v2)) (KEbinop op e1 e2) else KEbinop op e1 e2
          | _ => KEbinop op e1 e2
          end
      | _ => KEbinop op e1 e2
      end) = eval_binop op (ev e1) (ev e2)).
  { destruct op; auto; try (apply units_ok; auto; fail).
    - apply orelse_ok; auto. intros e' R. apply unit_right_ok in R as [Z ->].
      destruct (ev e1) as [w1 x1], (ev e2) as [w2 x2]. cbn in *. subst x2. rewrite Z.sub_0_r. auto.
    - destruct e2; auto. destruct (0 <? mask width v); auto. apply orelse_ok; auto.
      intros e' M. apply mulc_ok in M. rewrite M. cbn [eval_kexpr]. destruct (ev e1); auto. }
  unfold sbinop. destruct e1 as [w1 v1| | | | | ]; auto. destruct e2 as [w2 v2| | | | | ]; auto.
  apply orelse_ok; auto. intros e' K. apply kconst_ok in K. auto.
Qed.

Lemma smux_ok c e1 e2: ev (smux c e1 e2) = ev (KEmux c e1 e2).
Proof. destruct c; auto. cbn [smux eval_kexpr snd]. destruct (mask width v =? 0); auto. Qed.

End EVAL.
