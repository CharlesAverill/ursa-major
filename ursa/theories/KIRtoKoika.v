(** * KIR to Kôika: conversion and semantic preservation

    [conv]/[conva] turn KIR expressions and actions into Kôika's typed
    syntax, over registers [index n] ([rmap] maps the KIR registers that
    exist in hardware; [rw] gives their widths). Proved here:
    - [conv_ok]: Kôika's [interp_action] of a converted expression
      returns the value KIR's [eval_kexpr] computes (both reading the
      registers at the start of the cycle) and adds only port-0 reads to
      the log;
    - [conva_ok]: a converted action leaves in the log exactly one port-0
      write per register KIR writes, carrying KIR's new value (KIR's
      double-write failure is Kôika's write-after-write conflict);
    - [cycle_ok]: one Kôika [interp_cycle] of the converted rule commits
      the state KIR's [kcycle] computes;
    - [conv_wf]/[conva_wf]: a design that passes KIRwf's check converts. *)

From Stdlib Require Import ZArith Lia List Bool String.
From Koika Require Import Vect Primitives TypedSyntax TypedSemantics Logs Environments IndexUtils.
From compcert.ursa Require Import KIR KIRwf.
From compcert.ursa Require Import UrsaBits.
Ltac inv H := inversion H; clear H; subst.
Import PrimTyped.

Section CONV.

(** A design's registers, as an index type [index n]: [rmap] says which
    Kôika register implements a KIR register, [rw] gives its width. *)
Variable n: nat.
Variable rmap: kreg -> option (index n).
Variable rw: index n -> nat.

Definition R (i: index n) : type := bits_t (rw i).
(** Requests to the adapter are Kôika external functions, named by their
    codes: two 64-bit operands, a 64-bit answer. *)
Definition Sigma (f: Z) : ExternalSignature := {| argSigs := vect_cons (bits_t 128) vect_nil; retSig := bits_t 64 |}.

Notation tact := (action unit string unit R Sigma nil).

Definition kexp := { w : nat & tact (bits_t w) }.

Definition cast {w} w' (a: tact (bits_t w)) : option (tact (bits_t w')) :=
  match Nat.eq_dec w w' with
  | left E => Some (eq_rect w (fun w => tact (bits_t w)) a w' E)
  | right _ => None
  end.

Definition truthy {w} (a: tact (bits_t w)) : tact (bits_t 1) :=
  Binop (Bits2 (EqBits w true)) a (Const (tau := bits_t w) (Bits.zeroes w)).

Definition conv_unop (op: kunop) (x: kexp) : kexp :=
  let (w, a) := x in
  match op with
  | KNot => existT _ w (Unop (Bits1 (Not w)) a)
  | KZExt w' => (* not a slice of [a]: out of range, that is undefined in Verilog *)
      existT _ w' (Unop (Bits1 (Slice (Nat.max w w') 0 w')) (Unop (Bits1 (ZExtL w w')) a))
  | KSExt w' => existT _ w' (Unop (Bits1 (Slice (Nat.max w w') 0 w')) (Unop (Bits1 (SExt w w')) a))
  | KSlice ofs wd => existT _ wd (Unop (Bits1 (Slice w ofs wd)) a)
  end.

Definition same {w} (op: tact (bits_t w) -> tact (bits_t w) -> kexp) (a: tact (bits_t w)) (y: kexp)
  : option kexp :=
  let (w2, b) := y in
  match cast w b with
  | Some b' => Some (op a b')
  | None => None
  end.

Definition cmp (s: bool) (c: bits_comparison) {w} (a b: tact (bits_t w)) : kexp :=
  existT _ 1 (Binop (Bits2 (Compare s c w)) a b).

Definition conv_binop (op: kbinop) (x y: kexp) : option kexp :=
  let (w, a) := x in
  match op with
  | KAnd => same (fun a b => existT _ w (Binop (Bits2 (And w)) a b)) a y
  | KOr => same (fun a b => existT _ w (Binop (Bits2 (Or w)) a b)) a y
  | KXor => same (fun a b => existT _ w (Binop (Bits2 (Xor w)) a b)) a y
  | KPlus => same (fun a b => existT _ w (Binop (Bits2 (Plus w)) a b)) a y
  | KMinus => same (fun a b => existT _ w (Binop (Bits2 (Minus w)) a b)) a y
  | KMul => same (fun a b => existT _ w (Unop (Bits1 (Slice (w + w) 0 w)) (Binop (Bits2 (Mul w w)) a b))) a y
  | KEq => same (fun a b => existT _ 1 (Binop (Bits2 (EqBits w false)) a b)) a y
  | KNe => same (fun a b => existT _ 1 (Binop (Bits2 (EqBits w true)) a b)) a y
  | KLt s => same (cmp s cLt) a y
  | KLe s => same (cmp s cLe) a y
  | KGt s => same (cmp s cGt) a y
  | KGe s => same (cmp s cGe) a y
  | KLsl => let (w2, b) := y in Some (existT _ w (Binop (Bits2 (Lsl w w2)) a b))
  | KLsr => let (w2, b) := y in Some (existT _ w (Binop (Bits2 (Lsr w w2)) a b))
  | KAsr => let (w2, b) := y in Some (existT _ w (Binop (Bits2 (Asr w w2)) a b))
  | KMulFull => let (w2, b) := y in Some (existT _ (w + w2) (Binop (Bits2 (Mul w w2)) a b))
  | KConcat => let (w2, b) := y in
      Some (existT _ (w2 + w) (Binop (Bits2 (Concat w w2)) a b))
  end.

Fixpoint conv (e: kexpr) : option kexp :=
  match e with
  | KEconst w v => Some (existT _ w (Const (tau := bits_t w) (Bits.of_N w (Z.to_N (mask w v)))))
  | KEread r =>
      match rmap r with
      | Some i => Some (existT (fun w => tact (bits_t w)) (rw i) (Read P0 i))
      | None => None
      end
  | KEunop op e1 =>
      match conv e1 with Some x => Some (conv_unop op x) | None => None end
  | KEbinop op e1 e2 =>
      match conv e1, conv e2 with
      | Some x, Some y => conv_binop op x y
      | _, _ => None
      end
  | KEext f e1 e2 =>
      match conv e1, conv e2 with
      | Some (existT _ w1 a1), Some (existT _ w2 a2) =>
          match cast 64 a1, cast 64 a2 with
          | Some a1', Some a2' =>
              Some (existT (fun w => tact (bits_t w)) 64
                      (ExternalCall f (Binop (Bits2 (Concat 64 64)) a1' a2')))
          | _, _ => None
          end
      | _, _ => None
      end
  | KEmux c e1 e2 =>
      match conv c, conv e1, conv e2 with
      | Some (existT _ wc ac), Some (existT _ w a1), Some (existT _ w2 a2) =>
          match cast w a2 with
          | Some a2' => Some (existT _ w (If (truthy ac) a1 a2'))
          | None => None
          end
      | _, _, _ => None
      end
  end.

Fixpoint conva (a: kaction) : option (tact unit_t) :=
  match a with
  | KAskip => Some (Const (tau := unit_t) Ob)
  | KAwrite r e =>
      match rmap r, conv e with
      | Some i, Some (existT _ w x) => Some (Write P0 i (Unop (Bits1 (Slice w 0 (rw i))) x))
      | _, _ => None
      end
  | KAseq a1 a2 =>
      match conva a1, conva a2 with
      | Some b1, Some b2 => Some (Seq b1 b2)
      | _, _ => None
      end
  | KAif c a1 a2 =>
      match conv c, conva a1, conva a2 with
      | Some (existT _ wc ac), Some b1, Some b2 => Some (If (truthy ac) b1 b2)
      | _, _, _ => None
      end
  end.


(** * Semantics *)
Local Open Scope Z_scope.

Variable W: kreg -> nat.
Hypothesis RW: forall r i, rmap r = Some i -> rw i = W r.
Hypothesis RINJ: forall r1 r2 i, rmap r1 = Some i -> rmap r2 = Some i -> r1 = r2.

Definition REnv : Env (index n) := ContextEnv.
(** The external functions, from the answers [xt] of the adapter. *)
Definition sigma (xt: Z -> Z -> Z -> Z) : forall f, Sig_denote (Sigma f) :=
  fun f (v: bits 128) => Bits.of_N 64 (Z.to_N (mask 64 (xt f (bz v / 2 ^ 64) (bz v mod 2 ^ 64)))).
Variable xt: Z -> Z -> Z -> Z.
Notation Log := (Log R REnv).

Variable env: env_t REnv R.
Variable st: kstate.
Hypothesis REL: forall reg i, rmap reg = Some i -> bz (getenv REnv env i) = st reg.
Hypothesis XT: forall f a b, st (KRext f a b) = xt f a b.

(** The write entries of a log (port-0 reads do not matter). *)
Definition is_rd0 (e: @LogEntry (bits_t 0)) := true.
Definition wview (l: Log) (i: index n) : list (@LogEntry (R i)) :=
  List.filter (fun e => negb (is_read0 (kind e) (port e))) (getenv REnv l i).

Lemma may_read_empty i: may_read (log_empty (R := R) (REnv := REnv)) P0 i = true.
Proof. unfold may_read, log_existsb, log_empty. rewrite getenv_create. reflexivity. Qed.

Lemma wview_read (l: Log) i j:
  wview (log_cons i (LE LogRead P0 tt) l) j = wview l j.
Proof.
  unfold wview, log_cons. destruct (eq_dec i j) as [<-|NE].
  - rewrite get_put_eq. reflexivity.
  - rewrite get_put_neq by auto. reflexivity.
Qed.

Notation ev := (eval_kexpr W st).

Lemma two_power_nat_pow w: two_power_nat w = 2 ^ Z.of_nat w.
Proof. rewrite two_power_nat_equiv. reflexivity. Qed.

Lemma mask_bz w z: 0 <= z < 2 ^ Z.of_nat w -> mask w z = z.
Proof. intros. unfold mask. rewrite two_power_nat_pow. apply Z.mod_small; auto. Qed.

Definition expr_ok (e: kexpr) (x: kexp) : Prop :=
  let (w, a) := x in
  forall (l: Log) Gamma, exists l' (v: bits w),
    interp_action env (sigma xt) Gamma log_empty l a = Some (l', v, Gamma)
    /\ (forall j, wview l' j = wview l j)
    /\ w = fst (ev e) /\ bz v = snd (ev e).

Lemma conv_read r x: conv (KEread r) = Some x -> expr_ok (KEread r) x.
Proof.
  cbn. destruct (rmap r) as [i|] eqn:M; intros E; inv E.
  intros l Gamma. cbn [interp_action]. rewrite may_read_empty. eexists _, _. split; [reflexivity|].
  split; [intros; apply wview_read|]. split; [cbn; apply RW; auto|]. apply REL; auto.
Qed.

(** Bridges between KIR's integer semantics and the bit lemmas. *)

Lemma bz_mask {w} (v: bits w): mask w (bz v) = bz v.
Proof. apply mask_bz. apply bz_range. Qed.

Lemma signed_of_sv {w} (v: bits w): signed_of w (bz v) = sv v.
Proof.
  unfold signed_of. rewrite bz_mask. destruct w as [|k].
  - unfold sv. rewrite bz_nil. reflexivity.
  - rewrite sv_cases. cbn [Nat.pred]. rewrite two_power_nat_pow, two_power_nat_pow.
    match goal with |- (if ?c then _ else _) = _ => destruct c as [L|L] end;
      destruct (Z.ltb_spec (bz v) (2 ^ Z.of_nat k)); try lia; reflexivity.
Qed.

Lemma not_ok {w} (v: bits w): bz (Bits.neg v) = mask w (Z.lnot (bz v)).
Proof.
  rewrite bz_neg. unfold mask. rewrite two_power_nat_pow, Z.lnot_eq_pred_opp.
  pose proof (bz_range v). apply Z.mod_unique with (q := -1); lia.
Qed.

Lemma pow_le_mod a p q: (p <= q)%nat -> (a mod 2 ^ Z.of_nat q) mod 2 ^ Z.of_nat p = a mod 2 ^ Z.of_nat p.
Proof.
  intros L. replace (Z.of_nat q) with (Z.of_nat (q - p) + Z.of_nat p) by lia.
  rewrite Z.pow_add_r by lia.
  apply Z.mod_mod_divide. exists (2 ^ Z.of_nat (q - p)). reflexivity.
Qed.

Section UNFOLD.
Context (sl: Log) (G: @tcontext string nil).
Notation ia := (interp_action env (sigma xt) G sl).

Lemma ia_binop l fn (x: tact (arg1Sig (PrimSignatures.Sigma2 fn))) (y: tact (arg2Sig (PrimSignatures.Sigma2 fn))):
  ia l (Binop fn x y) =
  opt_bind (ia l x) (fun '(l1, v1, G1) =>
  opt_bind (interp_action env (sigma xt) G1 sl l1 y) (fun '(l2, v2, G2) =>
  Some (l2, PrimSpecs.sigma2 fn v1 v2, G2))).
Proof. reflexivity. Qed.

Lemma ia_unop l fn (x: tact (arg1Sig (PrimSignatures.Sigma1 fn))):
  ia l (Unop fn x) =
  opt_bind (ia l x) (fun '(l1, v1, G1) => Some (l1, PrimSpecs.sigma1 fn v1, G1)).
Proof. reflexivity. Qed.

Lemma ia_if l tau c (x y: tact tau):
  ia l (If c x y) =
  opt_bind (ia l c) (fun '(l1, v1, G1) =>
    if Bits.single v1 then interp_action env (sigma xt) G1 sl l1 x
    else interp_action env (sigma xt) G1 sl l1 y).
Proof. reflexivity. Qed.

Lemma ia_seq l tau (x: tact unit_t) (y: tact tau):
  ia l (Seq x y) =
  opt_bind (ia l x) (fun '(l1, _, G1) => interp_action env (sigma xt) G1 sl l1 y).
Proof. reflexivity. Qed.
Lemma ia_write l i (x: tact (R i)):
  ia l (Write P0 i x) =
  opt_bind (ia l x) (fun '(l1, v1, G1) =>
    if may_write sl l1 P0 i then Some (log_cons i (LE LogWrite P0 v1) l1, Bits.nil, G1) else None).
Proof. reflexivity. Qed.
End UNFOLD.

Ltac ia_step :=
  match goal with |- context [?t] =>
    lazymatch t with
    | interp_action _ _ ?G ?sl ?l (Binop ?f ?x ?y) => rewrite (ia_binop sl G l f x y : t = _)
    | interp_action _ _ ?G ?sl ?l (Unop ?f ?x) => rewrite (ia_unop sl G l f x : t = _)
    | interp_action _ _ ?G ?sl ?l (If ?c ?x ?y) => rewrite (ia_if sl G l _ c x y : t = _)
    | interp_action _ _ ?G ?sl ?l (Seq ?x ?y) => rewrite (ia_seq sl G l _ x y : t = _)
    | interp_action _ _ ?G ?sl ?l (Write P0 ?i ?x) => rewrite (ia_write sl G l i x : t = _)
    end
  end.

Ltac use_interp I :=
  lazymatch type of I with
  | interp_action _ _ ?G0 _ ?l1 ?a0 = Some ?res =>
      match goal with |- context [?t] =>
        lazymatch t with
        | interp_action _ _ G0 _ l1 a0 => (replace t with (Some res) by (symmetry; exact I)); cbv beta iota delta [opt_bind]
        end
      end
  end.

Ltac hd_norm :=
  repeat match goal with
  | |- context [@vect_hd ?T ?k ?v] =>
      let r := eval hnf in (@vect_hd T k v) in change (@vect_hd T k v) with r
  | H: context [@vect_hd ?T ?k ?v] |- _ =>
      let r := eval hnf in (@vect_hd T k v) in change (@vect_hd T k v) with r in H
  end.

Lemma ev_shape e: exists w z, ev e = (w, z).
Proof. destruct (ev e) as [w z]. eauto. Qed.

Lemma conv_const w v x: conv (KEconst w v) = Some x -> expr_ok (KEconst w v) x.
Proof.
  cbn [conv]. intros E; inv E. intros l G. cbn [interp_action eval_kexpr fst snd].
  eexists _, _. split; [reflexivity|]. split; [auto|].
  split; [reflexivity|]. rewrite bz_of_N, Z2N.id.
  - unfold mask. rewrite two_power_nat_pow. apply Z.mod_mod. apply Z.pow_nonzero; lia.
  - unfold mask. apply Z.mod_pos_bound. rewrite two_power_nat_pow. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma unop_ok op e w a:
  expr_ok e (existT _ w a) -> expr_ok (KEunop op e) (conv_unop op (existT _ w a)).
Proof.
  intros IH. cbn [expr_ok] in IH.
  destruct op; cbn [conv_unop expr_ok]; intros l G; destruct (IH l G) as (l' & v & I & WV & W1 & B1);
    cbn [eval_kexpr]; destruct (ev e) as [w0 z0]; cbn [fst snd] in W1, B1; subst w0 z0;
    cbn [interp_action eval_unop fst snd]; use_interp I;
    eexists _, _; (split; [reflexivity|]); (split; [auto|]); (split; [reflexivity|]);
    cbn [PrimSpecs.sigma1 CircuitPrimSpecs.sigma1 CircuitSignatures.CSigma1 PrimSignatures.Sigma1 vect_tl argSigs retSig] in *; hd_norm.
  - apply not_ok.
  - rewrite bz_slice, bz_sext, Z.pow_0_r, Z.div_1_r, pow_le_mod by lia.
    rewrite signed_of_sv. unfold mask. rewrite two_power_nat_pow. reflexivity.
  - rewrite bz_slice, bz_extend_end, Z.add_0_r, Z.pow_0_r, Z.div_1_r. unfold mask. rewrite two_power_nat_pow. reflexivity.
  - rewrite bz_slice, Z.shiftr_div_pow2 by lia. unfold mask. rewrite two_power_nat_pow. reflexivity.
Qed.

Lemma is_cmp_lt a b: Bits.is_lt (Z.compare a b) = Z.ltb a b.
Proof. unfold Z.ltb. destruct (Z.compare a b); reflexivity. Qed.
Lemma is_cmp_le a b: Bits.is_le (Z.compare a b) = Z.leb a b.
Proof. unfold Z.leb. destruct (Z.compare a b); reflexivity. Qed.
Lemma is_cmp_gt a b: Bits.is_gt (Z.compare a b) = Z.gtb a b.
Proof. unfold Z.gtb. destruct (Z.compare a b); reflexivity. Qed.
Lemma is_cmp_ge a b: Bits.is_ge (Z.compare a b) = Z.geb a b.
Proof. unfold Z.geb. destruct (Z.compare a b); reflexivity. Qed.

Lemma bz_to_nat {sz} (b: bits sz): Z.of_nat (Bits.to_nat b) = bz b.
Proof. unfold Bits.to_nat. rewrite bz_to_N. apply N_nat_Z. Qed.

Lemma interp_rew w w' (E: w = w') (a: tact (bits_t w)) G l:
  interp_action env (sigma xt) G log_empty l (eq_rect w (fun w => tact (bits_t w)) a w' E) =
  match interp_action env (sigma xt) G log_empty l a with
  | Some (l', v, G') => Some (l', eq_rect w (fun k => bits k) v w' E, G')
  | None => None
  end.
Proof. destruct E. cbn [eq_rect]. destruct (interp_action env (sigma xt) G log_empty l a) as [[[? ?] ?]|]; reflexivity. Qed.

Lemma bz_rew w w' (E: w = w') (v: bits w): bz (eq_rect w (fun k => bits k) v w' E) = bz v.
Proof. destruct E. reflexivity. Qed.

Ltac bin_pre :=
  repeat ia_step; 
  repeat match goal with I: interp_action _ _ _ _ _ _ = Some _ |- _ => use_interp I; clear I end;
  eexists _, _; (split; [reflexivity|]);
  (split; [intros; etransitivity; eauto|]); (split; [first [reflexivity | lia]|]);
  cbn [PrimSpecs.sigma2 CircuitPrimSpecs.sigma2 PrimSpecs.sigma1 CircuitPrimSpecs.sigma1
       CircuitSignatures.CSigma2 CircuitSignatures.CSigma1 PrimSignatures.Sigma2 PrimSignatures.Sigma1
       vect_tl argSigs retSig] in *; hd_norm.

Lemma binop_ok op e1 e2 w a w2 b x:
  expr_ok e1 (existT _ w a) -> expr_ok e2 (existT _ w2 b) ->
  conv_binop op (existT _ w a) (existT _ w2 b) = Some x -> expr_ok (KEbinop op e1 e2) x.
Proof.
  intros IH1 IH2 C. cbn [expr_ok] in IH1, IH2.
  destruct op; cbn [conv_binop same cmp CircuitSignatures.CSigma2 PrimSignatures.Sigma2 argSigs vect_tl] in C; hd_norm;
  unfold cast in C;
  try (destruct (Nat.eq_dec w2 w) as [E|]; [subst w2|discriminate]; cbn [eq_rect] in C);
  inv C; cbn [expr_ok cmp]; intros l G;
  destruct (IH1 l G) as (l1 & v1 & I1 & WV1 & W1 & B1);
  destruct (IH2 l1 G) as (l2 & v2 & I2 & WV2 & W2 & B2);
  cbn [eval_kexpr]; destruct (ev e1) as [w0 z0]; destruct (ev e2) as [w3 z3];
  cbn [fst snd] in W1, B1, W2, B2; subst w0 z0 w3 z3; cbn [eval_binop fst snd].
  all: try (unfold cmp_val; destruct signed).
  all: bin_pre.
  all: try (unfold BitFuns.bitfun_of_predicate; cbn [snd bool_val];
            rewrite bz_bit, ?beq_bits; unfold Bits.signed_lt, Bits.signed_le, Bits.signed_gt, Bits.signed_ge,
                 Bits.unsigned_lt, Bits.unsigned_le, Bits.unsigned_gt, Bits.unsigned_ge, Bits.lift_comparison;
            rewrite ?signed_cmp, ?unsigned_cmp, ?signed_of_sv,
                    ?is_cmp_lt, ?is_cmp_le, ?is_cmp_gt, ?is_cmp_ge;
            match goal with |- Z.b2z ?c = _ => destruct c; reflexivity end; fail).
  - rewrite <- bz_and, bz_mask. reflexivity.
  - rewrite <- bz_or, bz_mask. reflexivity.
  - rewrite <- bz_xor, bz_mask. reflexivity.
  - unfold BitFuns.lsl. rewrite bz_lsl, <- (bz_to_nat v2), Z.shiftl_mul_pow2 by lia.
    unfold mask. rewrite two_power_nat_pow. reflexivity.
  - unfold BitFuns.lsr. rewrite <- (bz_to_nat v2), Z.shiftr_div_pow2, <- bz_lsr, bz_mask by lia. reflexivity.
  - unfold BitFuns.asr. rewrite signed_of_sv, <- (bz_to_nat v2), Z.shiftr_div_pow2, bz_asr by lia.
    unfold mask. rewrite two_power_nat_pow. reflexivity.
  - rewrite bz_plus. unfold mask. rewrite two_power_nat_pow. reflexivity.
  - rewrite bz_minus. unfold mask. rewrite two_power_nat_pow. reflexivity.
  - rewrite bz_slice, bz_mul, Z.pow_0_r, Z.div_1_r. unfold mask. rewrite two_power_nat_pow. reflexivity.
  - apply bz_mul.
  - match goal with |- ?lhs = _ => rewrite (bz_app v1 v2 : lhs = _) end. rewrite lor_shiftl; [reflexivity|lia|apply bz_range].
  - unfold BitFuns._eq. rewrite bz_bit, beq_bits. destruct (bz v1 =? bz v2); reflexivity.
  - unfold BitFuns._neq. rewrite bz_bit, beq_bits. destruct (bz v1 =? bz v2); reflexivity.
Qed.

Lemma truthy_ok e wc ac:
  expr_ok e (existT _ wc ac) ->
  forall l G, exists l' (v: bits 1),
    interp_action env (sigma xt) G log_empty l (truthy ac) = Some (l', v, G)
    /\ (forall j, wview l' j = wview l j)
    /\ Bits.single v = negb (snd (ev e) =? 0).
Proof.
  intros IH l G. cbn [expr_ok] in IH. destruct (IH l G) as (l1 & v1 & I1 & WV1 & W1 & B1).
  unfold truthy. ia_step. use_interp I1. cbn [interp_action].
  eexists _, _. split; [reflexivity|]. split; [auto|].
  cbn [PrimSpecs.sigma2 CircuitPrimSpecs.sigma2]. unfold BitFuns._neq. cbn [Bits.single vect_hd].
  rewrite beq_bits, <- B1. unfold bz at 2. rewrite vect_to_list_const, lz_const_false. reflexivity.
Qed.

Lemma ext_ok f e1 e2 a b:
  expr_ok e1 (existT _ 64%nat a) -> expr_ok e2 (existT _ 64%nat b) ->
  expr_ok (KEext f e1 e2)
          (existT (fun w => tact (bits_t w)) 64%nat (ExternalCall f (Binop (Bits2 (Concat 64 64)) a b))).
Proof.
  intros IH1 IH2. pose proof (binop_ok KConcat e1 e2 64%nat a 64%nat b _ IH1 IH2 eq_refl) as CO.
  cbn [expr_ok] in CO |- *. intros l G. destruct (CO l G) as (l' & v & I & WV & _ & B).
  destruct (IH1 l G) as (_ & v1 & _ & _ & W1 & B1). destruct (IH2 l G) as (_ & v2 & _ & _ & W2 & B2).
  exists l', (sigma xt f v). split.
  { exact (f_equal (fun o => opt_bind o (fun '(l1, w1, G1) => Some (l1, sigma xt f w1, G1))) I). }
  split; [exact WV|]. split; [reflexivity|].
  cbn [eval_kexpr snd] in B |- *. rewrite XT.
  destruct (ev e1) as [k1 z1], (ev e2) as [k2 z2]. cbn [fst snd eval_binop] in *. subst k1 k2 z1 z2.
  unfold sigma.
  assert (V: bz v = bz v1 * 2 ^ 64 + bz v2).
  { rewrite B. change (Z.of_nat 64) with 64. apply lor_shiftl; [lia|]. exact (bz_range v2). }
  change (bz (Bits.of_N 64 (Z.to_N (mask 64 (xt f (@bz (64 + 64) v / 2 ^ 64) (@bz (64 + 64) v mod 2 ^ 64))))) =
          mask data_width (xt f (bz v1) (bz v2))).
  rewrite V.
  pose proof (bz_range v2) as R2. change (Z.of_nat 64) with 64 in R2.
  rewrite Z.div_add_l, Z.div_small, Z.add_0_r by lia.
  rewrite Z.add_comm, Z.mod_add, Z.mod_small by lia.
  change data_width with 64%nat. set (z := xt f (bz v1) (bz v2)).
  assert (RM: 0 <= mask 64 z < 2 ^ Z.of_nat 64).
  { unfold mask. rewrite two_power_nat_pow. apply Z.mod_pos_bound. reflexivity. }
  rewrite bz_of_N, Z2N.id by lia. apply Z.mod_small; auto.
Qed.

Lemma conv_ok e: forall x, conv e = Some x -> expr_ok e x.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; intros x C.
  - apply conv_const; auto.
  - apply conv_read; auto.
  - cbn [conv] in C. destruct (conv e1) as [[w a]|] eqn:C1; inv C.
    apply unop_ok. apply IH1; auto.
  - cbn [conv] in C. destruct (conv e1) as [[w a]|] eqn:C1; [|discriminate].
    destruct (conv e2) as [[w2 b]|] eqn:C2; [|discriminate].
    eapply binop_ok; eauto.
  - cbn [conv] in C. destruct (conv c) as [[wc ac]|] eqn:Cc; [|discriminate].
    destruct (conv e1) as [[w a1]|] eqn:C1; [|discriminate].
    destruct (conv e2) as [[w2 a2]|] eqn:C2; [|discriminate].
    unfold cast in C. destruct (Nat.eq_dec w2 w) as [E|]; [subst w2|discriminate]. cbn [eq_rect] in C. inv C.
    specialize (IHc _ eq_refl). specialize (IH1 _ eq_refl). specialize (IH2 _ eq_refl).
    cbn [expr_ok] in IH1, IH2 |- *. intros l G.
    destruct (truthy_ok _ _ _ IHc l G) as (l1 & v1 & I1 & WV1 & S1).
    ia_step. use_interp I1. cbn [eval_kexpr]. rewrite S1.
    destruct (snd (ev c) =? 0); cbn [negb].
    + destruct (IH2 l1 G) as (l2 & v2 & I2 & WV2 & W2 & B2).
      eexists _, _. split; [exact I2|]. split; [intros; etransitivity; eauto|].
      destruct (ev e1), (ev e2). cbn in *. split; auto.
    + destruct (IH1 l1 G) as (l2 & v2 & I2 & WV2 & W2 & B2).
      eexists _, _. split; [exact I2|]. split; [intros; etransitivity; eauto|].
      destruct (ev e1), (ev e2). cbn in *. split; auto.
  - cbn [conv] in C. destruct (conv e1) as [[w a1]|] eqn:C1; [|discriminate].
    destruct (conv e2) as [[w2 a2]|] eqn:C2; [|discriminate].
    unfold cast in C. destruct (Nat.eq_dec w 64) as [E|]; [subst w|discriminate].
    destruct (Nat.eq_dec w2 64) as [E|]; [subst w2|discriminate]. cbn [eq_rect] in C. inv C.
    apply ext_ok; auto.
Qed.

(** * Actions *)

Notation exa := (exec_kaction W st).

Definition arel (written: list kreg) (st': kstate) (l: Log) : Prop :=
  (forall r i, rmap r = Some i -> In r written ->
     exists v, wview l i = [LE LogWrite P0 v] /\ bz v = st' r)
  /\ (forall i, (forall r, rmap r = Some i -> ~ In r written) -> wview l i = [])
  /\ (forall r, ~ In r written -> st' r = st r)
  /\ (forall r, In r written -> rmap r <> None).

Lemma arel_init: arel nil st log_empty.
Proof.
  split; [|split; [|split]]; intros; try contradiction; auto.
  unfold wview, log_empty. rewrite getenv_create. reflexivity.
Qed.

Lemma existsb_wview (l: Log) i (f: LogEntryKind -> Port -> bool):
  f LogRead P0 = false ->
  log_existsb l i f = List.existsb (fun '(LE k p _) => f k p) (wview l i).
Proof.
  intros F. unfold log_existsb, wview. induction (getenv REnv l i) as [|[k p v] t IH]; [reflexivity|].
  cbn [List.existsb List.filter kind port]. destruct k, p; cbn [is_read0 negb]; rewrite ?IH; auto.
  rewrite F. reflexivity.
Qed.

Lemma log_app_empty (l: Log) i: getenv REnv (log_app l log_empty) i = getenv REnv l i.
Proof.
  unfold log_app, log_empty. rewrite getenv_map2, getenv_create, app_nil_r. reflexivity.
Qed.

Lemma wview_cons_eq (l: Log) i e:
  is_read0 (kind e) (port e) = false -> wview (log_cons i e l) i = e :: wview l i.
Proof. intros H. unfold wview, log_cons. rewrite get_put_eq. cbn [List.filter]. rewrite H. reflexivity. Qed.

Lemma wview_cons_neq (l: Log) i j e: i <> j -> wview (log_cons i e l) j = wview l j.
Proof. intros H. unfold wview, log_cons. rewrite get_put_neq by auto. reflexivity. Qed.

Lemma conva_ok a: forall b, conva a = Some b ->
  forall written st' l G, arel written st' l ->
  match exa written st' a with
  | Some (written', st'') => exists l' v,
      interp_action env (sigma xt) G log_empty l b = Some (l', v, G) /\ arel written' st'' l'
  | None => True
  end.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; intros b C written st' l G A.
  - cbn in C. inv C. cbn [exec_kaction interp_action]. eauto.
  - cbn [conva] in C. destruct (rmap r) as [i|] eqn:M; [|discriminate].
    destruct (conv e) as [[w x]|] eqn:CE; [|discriminate]. inv C.
    cbn [exec_kaction]. destruct (In_dec kreg_eq r written) as [IN|NIN]; [exact I|].
    pose proof (conv_ok _ _ CE) as OK. cbn [expr_ok] in OK.
    destruct (OK l G) as (l1 & v1 & I1 & WV1 & W1 & B1).
    destruct A as (A1 & A2 & A3 & A4).
    assert (E0: wview l i = []).
    { apply A2. intros r' M' IN'. assert (r' = r) by (eapply RINJ; eauto). subst. contradiction. }
    ia_step. ia_step. use_interp I1.
    assert (MW: may_write log_empty l1 P0 i = true).
    { unfold may_write. rewrite !existsb_wview by reflexivity.
      unfold wview. setoid_rewrite log_app_empty. fold (wview l1 i). rewrite WV1, E0. reflexivity. }
    cbv beta iota. rewrite MW.
    eexists _, _. split; [reflexivity|].
    split; [|split; [|split]].
    + intros r0 i0 M0 IN0. destruct (kreg_eq r0 r) as [->|NE].
      * rewrite M in M0. inv M0. rewrite wview_cons_eq by reflexivity. rewrite WV1, E0.
        eexists. split; [reflexivity|].
        cbn [PrimSpecs.sigma1 CircuitPrimSpecs.sigma1]. hd_norm.
        rewrite bz_slice, <- B1, <- (RW _ _ M). change (Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.div_1_r.
        unfold mask. rewrite two_power_nat_pow. reflexivity.
      * destruct IN0 as [?|IN0]; [congruence|].
        assert (i0 <> i) by (intros ->; apply NE; eapply RINJ; eauto).
        rewrite wview_cons_neq by auto. rewrite WV1. destruct (A1 _ _ M0 IN0) as (v & V & BV).
        exists v. split; auto.
    + intros i0 H0. assert (i0 <> i) by (intros ->; apply (H0 r M); left; auto).
      rewrite wview_cons_neq by auto. rewrite WV1. apply A2. intros r' M' IN'. apply (H0 r' M'). right; auto.
    + intros r0 N0. destruct (kreg_eq r0 r) as [->|NE]; [elim N0; left; auto|]. apply A3. intros IN'. apply N0. right; auto.
    + intros r0 [<-|IN0]; [congruence|]. auto.
  - cbn [conva] in C. destruct (conva a1) as [b1|] eqn:C1; [|discriminate].
    destruct (conva a2) as [b2|] eqn:C2; [|discriminate]. inv C.
    cbn [exec_kaction]. specialize (IH1 _ eq_refl written st' l G A).
    destruct (exa written st' a1) as [[w1 s1]|]; [|exact I].
    destruct IH1 as (l1 & v1 & I1 & A1).
    specialize (IH2 _ eq_refl w1 s1 l1 G A1).
    destruct (exa w1 s1 a2) as [[w2 s2]|]; [|exact I].
    destruct IH2 as (l2 & v2 & I2 & A2).
    ia_step. use_interp I1. eauto.
  - cbn [conva] in C. destruct (conv c) as [[wc ac]|] eqn:Cc; [|discriminate].
    destruct (conva a1) as [b1|] eqn:C1; [|discriminate].
    destruct (conva a2) as [b2|] eqn:C2; [|discriminate]. inv C.
    pose proof (conv_ok _ _ Cc) as OKc.
    destruct (truthy_ok _ _ _ OKc l G) as (l1 & v1 & I1 & WV1 & S1).
    assert (A': arel written st' l1).
    { destruct A as (A1 & A2 & A3 & A4). split; [|split; [|split]]; auto.
      - intros. rewrite WV1. auto.
      - intros. rewrite WV1. auto. }
    cbn [exec_kaction]. ia_step. use_interp I1. rewrite S1.
    destruct (snd (ev c) =? 0); cbn [negb].
    + apply IH2; auto.
    + apply IH1; auto.
Qed.

(** * One cycle *)

Lemma latest_write_wview (l: Log) i:
  latest_write l i = list_find_opt log_latest_write_fn (wview l i).
Proof.
  unfold latest_write, log_find, wview. induction (getenv REnv l i) as [|[k p v] t IH]; [reflexivity|].
  cbn [list_find_opt List.filter kind port]. destruct k, p; cbn [is_read0 negb list_find_opt log_latest_write_fn]; auto.
Qed.

Definition krules (b: tact unit_t) : unit -> rule unit string unit R Sigma := fun _ => b.
Definition ksched : scheduler unit unit := Try tt Done Done.

Theorem cycle_ok rule b st':
  conva rule = Some b ->
  kcycle W rule st = Some st' ->
  forall r i, rmap r = Some i ->
    bz (getenv REnv (interp_cycle (sigma xt) (krules b) ksched env) i) = st' r.
Proof.
  intros C K r i M. unfold kcycle in K.
  pose proof (conva_ok rule b C nil st log_empty CtxEmpty arel_init) as OK.
  destruct (exa nil st rule) as [[w' s']|]; inv K.
  destruct OK as (l' & v & I & A1 & A2 & A3 & A4).
  unfold interp_cycle, interp_scheduler, ksched. cbn [interp_scheduler'].
  unfold interp_rule, krules. rewrite I. cbn [interp_scheduler'].
  unfold commit_update. rewrite getenv_create.
  rewrite latest_write_wview. unfold wview. setoid_rewrite log_app_empty. fold (wview l' i).
  destruct (In_dec kreg_eq r w') as [IN|NIN].
  - destruct (A1 _ _ M IN) as (v' & V & B). rewrite V. exact B.
  - rewrite A2. 2: { intros r' M' IN'. assert (r' = r) by (eapply RINJ; eauto). subst. contradiction. }
    cbn [list_find_opt]. rewrite A3 by auto. apply REL; auto.
Qed.

(** * Well-sized designs convert *)

Variable mapped: kreg -> bool.
Hypothesis MAPPED: forall r, mapped r = true -> rmap r <> None.

Lemma conv_wf e: wf_kexpr W mapped e = true -> exists x, conv e = Some x /\ projT1 x = kwidth W e.
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [wf_kexpr]; intros WF.
  - eexists; split; reflexivity.
  - cbn [conv]. destruct (rmap r) as [i|] eqn:M; [|elim (MAPPED r); auto].
    eexists; split; [reflexivity|]. cbn. apply RW; auto.
  - destruct (IH1 WF) as ([w a] & C1 & W1). cbn [conv]. rewrite C1.
    eexists; split; [reflexivity|]. cbn in W1 |- *. destruct op; cbn; auto.
  - apply andb_prop in WF as [WF S]. apply andb_prop in WF as [WF1 WF2].
    destruct (IH1 WF1) as ([w a] & C1 & W1). destruct (IH2 WF2) as ([w2 b] & C2 & W2).
    cbn [conv]. rewrite C1, C2. cbn [projT1] in W1, W2. subst w w2.
    destruct op; cbn [same_width_op] in S;
      cbn [conv_binop same cmp CircuitSignatures.CSigma2 PrimSignatures.Sigma2 argSigs vect_tl]; hd_norm;
      unfold cast;
      try (apply Nat.eqb_eq in S; match goal with |- context [Nat.eq_dec ?a ?b] =>
             destruct (Nat.eq_dec a b); [|exfalso; lia] end);
      eexists; split; try reflexivity; cbn; lia.
  - apply andb_prop in WF as [WF S]. apply andb_prop in WF as [WF WF2]. apply andb_prop in WF as [WFc WF1].
    destruct (IHc WFc) as ([wc ac] & Cc & _). destruct (IH1 WF1) as ([w a] & C1 & W1).
    destruct (IH2 WF2) as ([w2 b] & C2 & W2). apply Nat.eqb_eq in S.
    cbn [conv]. rewrite Cc, C1, C2. cbn [projT1] in W1, W2. subst w w2. unfold cast.
    destruct (Nat.eq_dec (kwidth W e2) (kwidth W e1)) as [E|E]; [|contradiction].
    eexists; split; reflexivity.
  - apply andb_prop in WF as [WF S2]. apply andb_prop in WF as [WF S1]. apply andb_prop in WF as [WF1 WF2].
    destruct (IH1 WF1) as ([w a] & C1 & W1). destruct (IH2 WF2) as ([w2 b] & C2 & W2).
    apply Nat.eqb_eq in S1, S2. cbn [conv]. rewrite C1, C2. cbn [projT1] in W1, W2.
    assert (w = 64%nat) by (rewrite W1; exact S1). assert (w2 = 64%nat) by (rewrite W2; exact S2). subst w w2.
    unfold cast. destruct (Nat.eq_dec (kwidth W e1) 64) as [E|]; [|contradiction].
    destruct (Nat.eq_dec (kwidth W e2) 64) as [E'|]; [|contradiction]. eexists; split; reflexivity.
Qed.

Lemma conva_wf a: wf_kaction W mapped a = true -> exists b, conva a = Some b.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [wf_kaction conva]; intros WF.
  - eauto.
  - apply andb_prop in WF as [M WF]. destruct (rmap r) as [i|] eqn:R; [|elim (MAPPED r); auto].
    destruct (conv_wf e WF) as ([w x] & C & _). rewrite C. eauto.
  - apply andb_prop in WF as [W1 W2]. destruct (IH1 W1) as [b1 ->]. destruct (IH2 W2) as [b2 ->]. eauto.
  - apply andb_prop in WF as [WF W2]. apply andb_prop in WF as [Wc W1].
    destruct (conv_wf c Wc) as ([wc ac] & -> & _). destruct (IH1 W1) as [b1 ->]. destruct (IH2 W2) as [b2 ->]. eauto.
Qed.

End CONV.
