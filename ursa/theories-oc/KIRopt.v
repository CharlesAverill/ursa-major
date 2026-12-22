(** * 64-bit multiplication from 32-bit multipliers

    KIR's [KMul] is the low half of a product, and Kôika computes it as
    the low half of a full [Mul]: for 64-bit operands, a 128-bit product.
    Simulators handle such wide values slowly (Cuttlesim uses Boost
    multiprecision), and the hardware does not need them.  [omul] rewrites
    every 64-bit [KMul] with three 32x32->64 products:

      a*b mod 2^64 = lo(a)lo(b) + ((lo(a)hi(b) + hi(a)lo(b)) mod 2^32) << 32

    [oact_exec]: the rewritten rule computes the same cycle as the
    original (KIR semantics), for any state; [oact_wf]: it is still
    well-sized.  KoikaUnit converts the rewritten rule. *)

Require Import Coqlib.
Require Import KIR KIRwf.

Section OPT.

Variable W: kreg -> nat.
Variable mapped: kreg -> bool.

Definition lo32 (e: kexpr) : kexpr := KEunop (KSlice 0 32) e.
Definition hi32 (e: kexpr) : kexpr := KEunop (KSlice 32 32) e.

Definition mul64 (a b: kexpr) : kexpr :=
  KEbinop KPlus (KEbinop KMulFull (lo32 a) (lo32 b))
    (KEbinop KConcat
       (KEbinop KPlus (lo32 (KEbinop KMulFull (lo32 a) (hi32 b)))
                      (lo32 (KEbinop KMulFull (hi32 a) (lo32 b))))
       (KEconst 32 0)).

Fixpoint omul (e: kexpr) : kexpr :=
  match e with
  | KEconst _ _ | KEread _ => e
  | KEunop op e1 => KEunop op (omul e1)
  | KEbinop KMul e1 e2 =>
      if Nat.eqb (kwidth W e1) 64 then mul64 (omul e1) (omul e2)
      else KEbinop KMul (omul e1) (omul e2)
  | KEbinop op e1 e2 => KEbinop op (omul e1) (omul e2)
  | KEmux c e1 e2 => KEmux (omul c) (omul e1) (omul e2)
  | KEext f e1 e2 => KEext f (omul e1) (omul e2)
  end.

Fixpoint oact (a: kaction) : kaction :=
  match a with
  | KAskip => KAskip
  | KAwrite r e => KAwrite r (omul e)
  | KAseq a1 a2 => KAseq (oact a1) (oact a2)
  | KAif c a1 a2 => KAif (omul c) (oact a1) (oact a2)
  end.

(** ** Widths *)

Lemma kwidth_eval st e:
  wf_kexpr W mapped e = true -> fst (eval_kexpr W st e) = kwidth W e.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn; intros WF; auto.
  - specialize (IH1 WF). destruct (eval_kexpr W st e1) as [w1 x1]; cbn in IH1 |- *.
    destruct op; cbn; auto.
  - apply andb_true_iff in WF as [WF E]. apply andb_true_iff in WF as [W1 W2].
    specialize (IH1 W1). specialize (IH2 W2).
    destruct (eval_kexpr W st e1) as [w1 x1], (eval_kexpr W st e2) as [w2 x2]; cbn in IH1, IH2 |- *.
    subst. destruct op; cbn; auto; unfold cmp_val; destruct signed; auto.
  - apply andb_true_iff in WF as [WF E]. apply andb_true_iff in WF as [WF W2].
    apply andb_true_iff in WF as [WC W1]. apply Nat.eqb_eq in E.
    destruct (snd (eval_kexpr W st c) =? 0); auto. rewrite IH2; auto.
Qed.

(** ** The product *)

Lemma tpn n: two_power_nat n = 2 ^ Z.of_nat n.
Proof. rewrite two_power_nat_equiv. reflexivity. Qed.

Lemma mul64_math x y:
  let B := 2 ^ 32 in
  let xl := x mod B in let xh := (x / B) mod B in
  let yl := y mod B in let yh := (y / B) mod B in
  (xl * yl + ((xl * yh) mod B + (xh * yl) mod B) mod B * B) mod (B * B) = (x * y) mod (B * B).
Proof.
  intros B xl xh yl yh.
  assert (BP: 0 < B) by (unfold B; lia).
  assert (DX: x mod (B * B) = xl + B * xh) by (apply Z.rem_mul_r; lia).
  assert (DY: y mod (B * B) = yl + B * yh) by (apply Z.rem_mul_r; lia).
  assert (SH: forall s t1 t2, t1 mod B = t2 mod B -> (s + t1 * B) mod (B * B) = (s + t2 * B) mod (B * B)).
  { intros s t1 t2 E. rewrite (Z.add_mod s (t1 * B)), (Z.add_mod s (t2 * B)) by nia.
    rewrite !Z.mul_mod_distr_r by lia. rewrite E. reflexivity. }
  rewrite (Z.mul_mod x y) by nia. rewrite DX, DY.
  replace ((xl + B * xh) * (yl + B * yh))
    with (xl * yl + (xl * yh + xh * yl) * B + (xh * yh) * (B * B)) by ring.
  rewrite Z.mod_add by nia.
  apply SH. rewrite Z.mod_mod by lia. rewrite <- Z.add_mod by lia. reflexivity.
Qed.

Lemma mul64_eval st a b:
  fst (eval_kexpr W st a) = 64%nat ->
  eval_kexpr W st (mul64 a b) = eval_binop KMul (eval_kexpr W st a) (eval_kexpr W st b).
Proof.
  intros WA. cbn [mul64 lo32 hi32 eval_kexpr].
  destruct (eval_kexpr W st a) as [wa x], (eval_kexpr W st b) as [wb y]. cbn in WA. subst wa.
  cbn [eval_unop eval_binop]. unfold mask. rewrite !tpn.
  change (Z.of_nat 64) with 64. change (Z.of_nat 32) with 32. change (Z.of_nat 0) with 0.
  change (32 + 32)%nat with 64%nat. change (Z.of_nat 64) with 64.
  rewrite !Z.shiftr_0_r, Z.mod_0_l by lia. rewrite Z.lor_0_r.
  rewrite Z.shiftl_mul_pow2, !Z.shiftr_div_pow2 by lia.
  f_equal. change (2 ^ 64) with (2 ^ 32 * 2 ^ 32). apply mul64_math.
Qed.

(** ** The rewriting preserves widths, well-sizedness and values *)

Lemma omul_props e:
  wf_kexpr W mapped e = true ->
  kwidth W (omul e) = kwidth W e /\ wf_kexpr W mapped (omul e) = true /\
  forall st, eval_kexpr W st (omul e) = eval_kexpr W st e.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; intros WF;
    cbn [omul]; auto.
  - cbn [wf_kexpr] in WF. destruct (IH1 WF) as (K1 & F1 & E1).
    split; [destruct op; cbn; auto|]. split; [cbn; auto|].
    intros st. cbn. rewrite E1. auto.
  - cbn [wf_kexpr] in WF. apply andb_true_iff in WF as [WF E]. apply andb_true_iff in WF as [W1 W2].
    destruct (IH1 W1) as (K1 & F1 & E1). destruct (IH2 W2) as (K2 & F2 & E2).
    assert (GEN: kwidth W (KEbinop op (omul e1) (omul e2)) = kwidth W (KEbinop op e1 e2) /\
                 wf_kexpr W mapped (KEbinop op (omul e1) (omul e2)) = true /\
                 forall st, eval_kexpr W st (KEbinop op (omul e1) (omul e2)) =
                            eval_kexpr W st (KEbinop op e1 e2)).
    { split; [destruct op; cbn; rewrite ?K1, ?K2; auto|].
      split; [cbn; rewrite F1, F2, K1, K2, E; auto|].
      intros st. cbn. rewrite E1, E2. auto. }
    destruct op; auto.
    destruct (Nat.eqb (kwidth W e1) 64) eqn:W64; auto.
    apply Nat.eqb_eq in W64. cbn in E. apply Nat.eqb_eq in E.
    split; [cbn; auto|]. split.
    + cbn. rewrite F1, F2. reflexivity.
    + intros st. rewrite mul64_eval, E1, E2; auto.
      rewrite (kwidth_eval st (omul e1)); auto. rewrite K1. auto.
  - cbn [wf_kexpr] in WF. apply andb_true_iff in WF as [WF E]. apply andb_true_iff in WF as [WF W2].
    apply andb_true_iff in WF as [WC W1].
    destruct (IHc WC) as (KC & FC & EC). destruct (IH1 W1) as (K1 & F1 & E1).
    destruct (IH2 W2) as (K2 & F2 & E2).
    split; [cbn; auto|]. split; [cbn; rewrite FC, F1, F2, K1, K2, E; auto|].
    intros st. cbn. rewrite EC, E1, E2. auto.
  - cbn [wf_kexpr] in WF. apply andb_true_iff in WF as [WF S2]. apply andb_true_iff in WF as [WF S1].
    apply andb_true_iff in WF as [W1 W2].
    destruct (IH1 W1) as (K1 & F1 & E1). destruct (IH2 W2) as (K2 & F2 & E2).
    split; [reflexivity|]. split; [cbn [wf_kexpr]; rewrite F1, F2, K1, K2, S1, S2; auto|].
    intros st. cbn. rewrite E1, E2. auto.
Qed.

Lemma oact_props a:
  wf_kaction W mapped a = true ->
  wf_kaction W mapped (oact a) = true /\
  forall st w st', exec_kaction W st w st' (oact a) = exec_kaction W st w st' a.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [wf_kaction oact]; intros WF; auto.
  - apply andb_true_iff in WF as [M E]. destruct (omul_props e E) as (_ & F & V).
    split; [cbn; rewrite M, F; auto|]. intros. cbn. rewrite V. auto.
  - apply andb_true_iff in WF as [W1 W2]. destruct (IH1 W1) as [F1 E1]. destruct (IH2 W2) as [F2 E2].
    split; [cbn; rewrite F1, F2; auto|]. intros. cbn. rewrite E1.
    destruct (exec_kaction W st w st' a1) as [[]|]; auto.
  - apply andb_true_iff in WF as [WF W2]. apply andb_true_iff in WF as [WC W1].
    destruct (omul_props c WC) as (_ & FC & VC).
    destruct (IH1 W1) as [F1 E1]. destruct (IH2 W2) as [F2 E2].
    split; [cbn; rewrite FC, F1, F2; auto|]. intros. cbn. rewrite VC, E1, E2. auto.
Qed.

Theorem oact_kcycle a st:
  wf_kaction W mapped a = true -> kcycle W (oact a) st = kcycle W a st.
Proof.
  intros WF. unfold kcycle. destruct (oact_props a WF) as [_ E]. rewrite E. auto.
Qed.

End OPT.
