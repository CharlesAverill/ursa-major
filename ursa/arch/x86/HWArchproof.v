(** Ursa Major: the hardware meaning of the x86 operations (HWArch.v)
    agrees with CompCert's (Op.v). *)

Require Import Coqlib Zbits Maps AST Integers Floats Values Memory Globalenvs Op Registers RTL.
Require Import KIR RTLtoKIR RTLtoKIRproof UrsaCircuit.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

(** * Conditions *)

Theorem tr_condition_correct_int:
  forall width_of cond args e (rs: regset) st m b,
  pseudo_64 width_of ->
  tr_condition cond args = Some e ->
  (forall r, In r args -> int_encodes rs#r (st (KRpseudo r))) ->
  eval_condition cond rs##args m = Some b ->
  snd (eval_kexpr width_of st e) = bit b.
Proof.
  intros until b; intros W TR ENC EV.
  destruct cond; simpl in TR;
  (destruct args as [|a1 [|a2 [|a3 args]]]; try discriminate; inv TR);
  simpl in EV;
  pose proof (ENC a1 (or_introl eq_refl)) as H1; unfold int_encodes in H1;
  try (pose proof (ENC a2 (or_intror (or_introl eq_refl))) as H2; unfold int_encodes in H2);
  destruct (rs#a1); try contradiction;
  try (destruct (rs#a2); try contradiction);
  simpl in EV; try discriminate; inv EV;
  rewrite ?tr_cmp_kcmp; cbn [eval_kexpr].
  (* 32-bit register-register *)
  all: try (rewrite (eval_lo32_int _ _ a1 _ W H1)); try (rewrite (eval_lo32_int _ _ a2 _ W H2)).
  all: try (rewrite (eval_rd_long _ _ a1 _ W H1)); try (rewrite (eval_rd_long _ _ a2 _ W H2)).
  all: rewrite ?eval_c32, ?eval_c64.
  all: first [ apply cmp_signed_32 | apply cmp_signed_64 | apply cmp_unsigned_32
             | apply cmp_unsigned_64 | idtac ].
  all: simpl; unfold bool_val, bit, Int.eq, Int.zero; simpl.
  all: rewrite H1, Z.shiftr_0_r, !int_unsigned_mask_32; unfold Int.and;
       rewrite !Int.unsigned_repr_eq; unfold mask;
       change (two_power_nat 32) with Int.modulus; cmp_cases.
Qed.

Section DATAPATH.

Context `{P64: PTR64}.
Variable base: block -> Z.
Variable W: kreg -> nat.
Hypothesis W64: pseudo_64 W.
Variable st: kstate.

Notation enc := (encodes (penc base)).

Let ev_rd := UrsaCircuit.ev_rd W W64 st.
Let shrx32_hw := UrsaCircuit.shrx32_hw W W64 st.
Let shrx64_hw := UrsaCircuit.shrx64_hw W W64 st.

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


Theorem tr_condition_correct m (REAL: realizes base m) cond args k (rs: regset) b:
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
      destruct (rs#a1); try discriminate; try (destruct (rs#a2); try discriminate);
      cbn in EV; try rewrite ptr64_true in EV; discriminate. }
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

(** * Operations *)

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
          | _ => arch_cases TR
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
  all: cbn in EV; try rewrite !ptr64_true in EV; cbn in EV; try discriminate.
  all: try (match type of EV with Some _ = Some _ => injection EV; clear EV; intro; subst v; exact I end).
  all: try (match type of EV with Some _ = Some _ => injection EV; clear EV; intro; subst v end);
       cbn [encodes penc]; hw_eval; mask_norm.
  all: first [solve_special | solve_op].
Qed.

(** An address, for the units that load and store themselves. *)
Lemma tr_addressing64_range a args ea:
  tr_addressing64 a args = Some ea -> mask 64 (snd (eval_kexpr W st ea)) = snd (eval_kexpr W st ea).
Proof.
  destruct a; cbn [tr_addressing64]; try discriminate;
  destruct args as [|a1 [|a2 [|]]]; try discriminate; intros E; inv E;
  unfold bin, rd, z64c; cbn [eval_kexpr eval_binop snd]; rewrite !W64; apply mask_mask.
Qed.

Lemma tr_addressing64_correct m a args ea (rs: regset) va:
  realizes base m ->
  tr_addressing64 a args = Some ea ->
  (forall r, In r args -> enc rs#r (st (KRpseudo r))) ->
  eval_addressing empty_ge Vundef a rs##args = Some va ->
  enc va (mask 64 (snd (eval_kexpr W st ea))).
Proof.
  intros REAL TA ENC EV. eapply tr_operation_correct with (op := Oleal a); eauto.
Qed.

End DATAPATH.
