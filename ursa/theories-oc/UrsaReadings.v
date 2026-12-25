(** * Ursa Major: two readings of the same bits

    A register of the CPU holds 64 bits; CompCert's assembly semantics has a
    value there, an integer or a pointer.  Here: what the operations of that
    semantics make of two values that can stand for the same bits ([same]).
    The answer: values that can stand for the same bits, too.  Either they
    have the same bits, or one of them is undefined, and an undefined value
    can stand for any bits.

    So the semantics can lose what a register holds, if a word is read as
    the wrong kind of value ([lost_product]), but it can't get it wrong. *)

Require Import Coqlib Maps AST Integers Floats Values Memory Memdata Globalenvs.
Require Import KIR RTLtoKIR RTLtoKIRproof HWFast UrsaCircuit UrsaLayer2 UrsaAdapter UrsaFlat UrsaLayout UrsaDecode.
Require UrsaLayer3 Asm.

Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Section READINGS.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).

(** ** Values *)

Definition same (v1 v2: val) : Prop := exists z, enc v1 z /\ enc v2 z.

Lemma enc_some v: exists z, enc v z.
Proof. destruct v; cbn; try (eexists; reflexivity). exists 0. exact I. Qed.

Lemma same_refl v: same v v.
Proof. destruct (enc_some v) as (z & E). exists z. auto. Qed.
Lemma same_undef_l v: same Vundef v.
Proof. destruct (enc_some v) as (z & E). exists z. split; [exact I | exact E]. Qed.
Lemma same_undef_r v: same v Vundef.
Proof. destruct (enc_some v) as (z & E). exists z. split; [exact E | exact I]. Qed.
Lemma same_sym v1 v2: same v1 v2 -> same v2 v1.
Proof. intros (z & A & B). exists z. auto. Qed.

(** A defined value has its bits. *)
Lemma enc_det v z1 z2: v <> Vundef -> enc v z1 -> enc v z2 -> z1 = z2.
Proof. destruct v; cbn; unfold penc; intros; congruence. Qed.

Lemma enc_bits v z: enc v z -> v = Vundef \/ bits_of base v = z.
Proof. destruct v; cbn; unfold penc; auto. Qed.

(** Two numbers of one type with the same bits are the same. *)
Lemma same_int a b: same (Vint a) (Vint b) -> a = b.
Proof. intros (z & A & B). cbn in *. rewrite <- (Int.repr_unsigned a), <- (Int.repr_unsigned b). congruence. Qed.
Lemma same_long a b: same (Vlong a) (Vlong b) -> a = b.
Proof. intros (z & A & B). cbn in *. rewrite <- (Int64.repr_unsigned a), <- (Int64.repr_unsigned b). congruence. Qed.
Lemma same_float a b: same (Vfloat a) (Vfloat b) -> a = b.
Proof.
  intros (z & A & B). cbn in *. rewrite <- (Float.of_to_bits a), <- (Float.of_to_bits b). f_equal.
  apply same_long. exists z. auto.
Qed.
Lemma same_single a b: same (Vsingle a) (Vsingle b) -> a = b.
Proof.
  intros (z & A & B). cbn in *. rewrite <- (Float32.of_to_bits a), <- (Float32.of_to_bits b). f_equal.
  apply same_int. exists z. auto.
Qed.

End READINGS.

Ltac same_inj :=
  repeat match goal with
  | H: same _ (Vint _) (Vint _) |- _ => apply same_int in H; subst
  | H: same _ (Vlong _) (Vlong _) |- _ => apply same_long in H; subst
  | H: same _ (Vfloat _) (Vfloat _) |- _ => apply same_float in H; subst
  | H: same _ (Vsingle _) (Vsingle _) |- _ => apply same_single in H; subst
  end.
Ltac same_undef := first [exact (same_undef_l _ _) | exact (same_undef_r _ _)].
Ltac same_done := cbn; same_inj; first [same_undef | exact (same_refl _ _)].

(** An operation on numbers: it is undefined on anything else. *)
Ltac same1 := intros a1 a2 A; destruct a1; try (cbn; same_undef); destruct a2; same_done.
Ltac same2 := intros a1 a2 b1 b2 A B; destruct a1; try (cbn; same_undef); destruct b1; try (cbn; same_undef);
  destruct a2; try (cbn; same_undef); destruct b2; same_done.

Create HintDb same discriminated.

Section OPERATIONS.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).
Notation same := (same base).
Notation op1 f := (forall a1 a2, same a1 a2 -> same (f a1) (f a2)) (only parsing).
Notation op2 f := (forall a1 a2 b1 b2, same a1 a2 -> same b1 b2 -> same (f a1 b1) (f a2 b2)) (only parsing).

Lemma same_neg: op1 Val.neg. Proof. same1. Qed.
Lemma same_negl: op1 Val.negl. Proof. same1. Qed.
Lemma same_notint: op1 Val.notint. Proof. same1. Qed.
Lemma same_notl: op1 Val.notl. Proof. same1. Qed.
Lemma same_zero_ext n: op1 (Val.zero_ext n). Proof. same1. Qed.
Lemma same_sign_ext n: op1 (Val.sign_ext n). Proof. same1. Qed.
Lemma same_zero_ext_l n: op1 (Val.zero_ext_l n). Proof. same1. Qed.
Lemma same_sign_ext_l n: op1 (Val.sign_ext_l n). Proof. same1. Qed.
Lemma same_longofint: op1 Val.longofint. Proof. same1. Qed.
Lemma same_longofintu: op1 Val.longofintu. Proof. same1. Qed.
Lemma same_loword: op1 Val.loword. Proof. same1. Qed.
Lemma same_hiword: op1 Val.hiword. Proof. same1. Qed.
Lemma same_negative: op1 Val.negative. Proof. same1. Qed.
Lemma same_negativel: op1 Val.negativel. Proof. same1. Qed.
Lemma same_negf: op1 Val.negf. Proof. same1. Qed.
Lemma same_absf: op1 Val.absf. Proof. same1. Qed.
Lemma same_negfs: op1 Val.negfs. Proof. same1. Qed.
Lemma same_absfs: op1 Val.absfs. Proof. same1. Qed.
Lemma same_singleoffloat: op1 Val.singleoffloat. Proof. same1. Qed.
Lemma same_floatofsingle: op1 Val.floatofsingle. Proof. same1. Qed.

Lemma same_intoffloat: op1 (fun v => Val.maketotal (Val.intoffloat v)). Proof. same1. Qed.
Lemma same_intuoffloat: op1 (fun v => Val.maketotal (Val.intuoffloat v)). Proof. same1. Qed.
Lemma same_floatofint: op1 (fun v => Val.maketotal (Val.floatofint v)). Proof. same1. Qed.
Lemma same_floatofintu: op1 (fun v => Val.maketotal (Val.floatofintu v)). Proof. same1. Qed.
Lemma same_intofsingle: op1 (fun v => Val.maketotal (Val.intofsingle v)). Proof. same1. Qed.
Lemma same_intuofsingle: op1 (fun v => Val.maketotal (Val.intuofsingle v)). Proof. same1. Qed.
Lemma same_singleofint: op1 (fun v => Val.maketotal (Val.singleofint v)). Proof. same1. Qed.
Lemma same_singleofintu: op1 (fun v => Val.maketotal (Val.singleofintu v)). Proof. same1. Qed.
Lemma same_longoffloat: op1 (fun v => Val.maketotal (Val.longoffloat v)). Proof. same1. Qed.
Lemma same_longuoffloat: op1 (fun v => Val.maketotal (Val.longuoffloat v)). Proof. same1. Qed.
Lemma same_floatoflong: op1 (fun v => Val.maketotal (Val.floatoflong v)). Proof. same1. Qed.
Lemma same_floatoflongu: op1 (fun v => Val.maketotal (Val.floatoflongu v)). Proof. same1. Qed.
Lemma same_longofsingle: op1 (fun v => Val.maketotal (Val.longofsingle v)). Proof. same1. Qed.
Lemma same_longuofsingle: op1 (fun v => Val.maketotal (Val.longuofsingle v)). Proof. same1. Qed.
Lemma same_singleoflong: op1 (fun v => Val.maketotal (Val.singleoflong v)). Proof. same1. Qed.
Lemma same_singleoflongu: op1 (fun v => Val.maketotal (Val.singleoflongu v)). Proof. same1. Qed.

Lemma same_add: op2 Val.add. Proof. same2. Qed.
Lemma same_sub: op2 Val.sub. Proof. same2. Qed.
Lemma same_mul: op2 Val.mul. Proof. same2. Qed.
Lemma same_mulhs: op2 Val.mulhs. Proof. same2. Qed.
Lemma same_mulhu: op2 Val.mulhu. Proof. same2. Qed.
Lemma same_and: op2 Val.and. Proof. same2. Qed.
Lemma same_or: op2 Val.or. Proof. same2. Qed.
Lemma same_xor: op2 Val.xor. Proof. same2. Qed.
Lemma same_shl: op2 Val.shl. Proof. same2. Qed.
Lemma same_shr: op2 Val.shr. Proof. same2. Qed.
Lemma same_shru: op2 Val.shru. Proof. same2. Qed.
Lemma same_ror: op2 Val.ror. Proof. same2. Qed.
Lemma same_mull: op2 Val.mull. Proof. same2. Qed.
Lemma same_mullhs: op2 Val.mullhs. Proof. same2. Qed.
Lemma same_mullhu: op2 Val.mullhu. Proof. same2. Qed.
Lemma same_andl: op2 Val.andl. Proof. same2. Qed.
Lemma same_orl: op2 Val.orl. Proof. same2. Qed.
Lemma same_xorl: op2 Val.xorl. Proof. same2. Qed.
Lemma same_shll: op2 Val.shll. Proof. same2. Qed.
Lemma same_shrl: op2 Val.shrl. Proof. same2. Qed.
Lemma same_shrlu: op2 Val.shrlu. Proof. same2. Qed.
Lemma same_rorl: op2 Val.rorl. Proof. same2. Qed.
Lemma same_longofwords: op2 Val.longofwords. Proof. same2. Qed.
Lemma same_addf: op2 Val.addf. Proof. same2. Qed.
Lemma same_subf: op2 Val.subf. Proof. same2. Qed.
Lemma same_mulf: op2 Val.mulf. Proof. same2. Qed.
Lemma same_divf: op2 Val.divf. Proof. same2. Qed.
Lemma same_addfs: op2 Val.addfs. Proof. same2. Qed.
Lemma same_subfs: op2 Val.subfs. Proof. same2. Qed.
Lemma same_mulfs: op2 Val.mulfs. Proof. same2. Qed.
Lemma same_divfs: op2 Val.divfs. Proof. same2. Qed.
Lemma same_sub_overflow: op2 Val.sub_overflow. Proof. same2. Qed.
Lemma same_subl_overflow: op2 Val.subl_overflow. Proof. same2. Qed.
Lemma same_divs: op2 (fun a b => Val.maketotal (Val.divs a b)). Proof. same2. Qed.
Lemma same_divu: op2 (fun a b => Val.maketotal (Val.divu a b)). Proof. same2. Qed.
Lemma same_divls: op2 (fun a b => Val.maketotal (Val.divls a b)). Proof. same2. Qed.
Lemma same_divlu: op2 (fun a b => Val.maketotal (Val.divlu a b)). Proof. same2. Qed.
(** Pointers have 64 bits: a 32-bit comparison is one of numbers. *)
Lemma same_cmpu p1 p2 c a1 a2 b1 b2: same a1 a2 -> same b1 b2 -> same (Val.cmpu p1 c a1 b1) (Val.cmpu p2 c a2 b2).
Proof. revert a1 a2 b1 b2. same2. Qed.

Lemma cmpu_same p1 p2 c a1 a2 b1 b2 r1 r2: same a1 a2 -> same b1 b2 ->
  Val.cmpu_bool p1 c a1 b1 = Some r1 -> Val.cmpu_bool p2 c a2 b2 = Some r2 -> r1 = r2.
Proof. intros A B E1 E2. destruct a1, b1; try discriminate; destruct a2, b2; try discriminate. same_inj. cbn in *. congruence. Qed.

(** *** Addresses: the operations are those of 64-bit words *)

Lemma enc_addl a b za zb: enc a za -> enc b zb -> enc (Val.addl a b) ((za + zb) mod M64).
Proof.
  intros A B. destruct a; try exact I; destruct b; try exact I; cbn in *; subst.
  - unfold Int64.add. rewrite Int64.unsigned_repr_eq. reflexivity.
  - unfold penc in *. subst zb. unfold Ptrofs.add, Ptrofs.of_int64. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with M64.
    rewrite (Ptrofs.unsigned_repr (Int64.unsigned _)) by (pose proof (Int64.unsigned_range_2 i); exact H).
    rewrite Zplus_mod_idemp_r, Zplus_mod_idemp_r. f_equal. lia.
  - unfold penc in *. subst za. unfold Ptrofs.add, Ptrofs.of_int64. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with M64.
    rewrite (Ptrofs.unsigned_repr (Int64.unsigned _)) by (pose proof (Int64.unsigned_range_2 i0); exact H).
    rewrite Zplus_mod_idemp_r, Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma enc_subl a b za zb: enc a za -> enc b zb -> enc (Val.subl a b) ((za - zb) mod M64).
Proof.
  intros A B. destruct a; try exact I; destruct b; try exact I; cbn in *; subst.
  - unfold Int64.sub. rewrite Int64.unsigned_repr_eq. reflexivity.
  - unfold penc in *. subst za. unfold Ptrofs.sub, Ptrofs.of_int64. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with M64.
    rewrite (Ptrofs.unsigned_repr (Int64.unsigned _)) by (pose proof (Int64.unsigned_range_2 i0); exact H).
    rewrite Zplus_mod_idemp_r, Zminus_mod_idemp_l. f_equal. lia.
  - destruct (eq_block _ _) as [->|]; [|exact I]. unfold penc in *. subst. cbn.
    unfold Ptrofs.to_int64, Ptrofs.sub. rewrite Int64.unsigned_repr_eq, Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with M64. change Int64.modulus with M64.
    rewrite Zmod_mod, Zminus_mod_idemp_l, Zminus_mod_idemp_r. f_equal. lia.
Qed.

Lemma enc_offset_ptr a o za: enc a za -> enc (Val.offset_ptr a o) ((za + Ptrofs.unsigned o) mod M64).
Proof.
  intros A. destruct a; try exact I. cbn in *. unfold penc in *. subst. unfold Ptrofs.add. rewrite Ptrofs.unsigned_repr_eq.
  change Ptrofs.modulus with M64. rewrite Zplus_mod_idemp_r, Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma same_addl: op2 Val.addl.
Proof. intros a1 a2 b1 b2 (za & A1 & A2) (zb & B1 & B2). eexists. split; apply enc_addl; eassumption. Qed.
Lemma same_subl: op2 Val.subl.
Proof. intros a1 a2 b1 b2 (za & A1 & A2) (zb & B1 & B2). eexists. split; apply enc_subl; eassumption. Qed.
Lemma same_offset_ptr o: op1 (fun v => Val.offset_ptr v o).
Proof. intros a1 a2 (za & A1 & A2). eexists. split; apply enc_offset_ptr; eassumption. Qed.

(** A comparison of 64 bits, where it is defined, is one of the words. *)
Definition zcmpu (c: comparison) (x y: Z) : bool :=
  match c with
  | Ceq => Z.eqb x y | Cne => negb (Z.eqb x y) | Clt => Z.ltb x y | Cle => Z.leb x y | Cgt => Z.ltb y x | Cge => Z.leb y x
  end.

Lemma zcmpu_zeq c x y: zcmpu c x y =
  match c with Ceq => if zeq x y then true else false | Cne => negb (if zeq x y then true else false)
  | Clt => if zlt x y then true else false | Cle => negb (if zlt y x then true else false)
  | Cgt => if zlt y x then true else false | Cge => negb (if zlt x y then true else false) end.
Proof.
  destruct c; cbn; repeat match goal with |- context [zeq ?a ?b] => destruct (zeq a b) | |- context [zlt ?a ?b] => destruct (zlt a b) end;
    repeat match goal with |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b) | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b) end; cbn; auto; lia.
Qed.

Lemma cmplu_words m c a b za zb r: realizes base m -> enc a za -> enc b zb ->
  Val.cmplu_bool (Mem.valid_pointer m) c a b = Some r -> r = zcmpu c za zb.
Proof.
  intros [RG DJ] A B E.
  assert (AT: forall bl o, Mem.valid_pointer m bl (Ptrofs.unsigned o) || Mem.valid_pointer m bl (Ptrofs.unsigned o - 1) = true ->
            (base bl + Ptrofs.unsigned o) mod M64 = base bl + Ptrofs.unsigned o /\ 0 < base bl + Ptrofs.unsigned o).
  { intros bl o V. specialize (RG _ _ V). split; [apply Z.mod_small; lia | lia]. }
  assert (DIFF: forall x y, x <> y -> Val.cmp_different_blocks c = Some r -> r = zcmpu c x y).
  { intros x y NE D. rewrite zcmpu_zeq. destruct c; try discriminate; injection D as <-; destruct (zeq x y); [contradiction | reflexivity | contradiction | reflexivity]. }
  destruct a as [| |x| | |bx ox]; try discriminate; destruct b as [| |y| | |bY oy]; try discriminate; cbn in A, B; unfold penc in *; subst; cbn in E.
  - injection E as <-. rewrite zcmpu_zeq. destruct c; reflexivity.
  - destruct (Int64.eq x Int64.zero) eqn:Z0; [|discriminate]. cbn in E. destruct (_ || _) eqn:V; [|discriminate].
    apply Int64.same_if_eq in Z0. subst x. destruct (AT _ _ V) as (-> & P). apply DIFF; [|exact E]. rewrite Int64.unsigned_zero. lia.
  - destruct (Int64.eq y Int64.zero) eqn:Z0; [|discriminate]. cbn in E. destruct (_ || _) eqn:V; [|discriminate].
    apply Int64.same_if_eq in Z0. subst y. destruct (AT _ _ V) as (-> & P). apply DIFF; [|exact E]. rewrite Int64.unsigned_zero. lia.
  - destruct (eq_block _ _) as [->|NE].
    + destruct (Mem.valid_pointer m bY (Ptrofs.unsigned ox) || _) eqn:V1; [|discriminate]. destruct (Mem.valid_pointer m bY (Ptrofs.unsigned oy) || _) eqn:V2; [|discriminate].
      cbn in E. injection E as <-. destruct (AT _ _ V1) as (-> & _). destruct (AT _ _ V2) as (-> & _). rewrite zcmpu_zeq.
      unfold Ptrofs.cmpu, Ptrofs.eq, Ptrofs.ltu. destruct c; repeat match goal with |- context [zeq ?a ?b] => destruct (zeq a b) | |- context [zlt ?a ?b] => destruct (zlt a b) end; auto; lia.
    + destruct (Mem.valid_pointer m bx (Ptrofs.unsigned ox)) eqn:V1; [|discriminate]. destruct (Mem.valid_pointer m bY (Ptrofs.unsigned oy)) eqn:V2; [|discriminate].
      cbn in E. destruct (AT bx ox) as (-> & _); [rewrite V1; reflexivity|]. destruct (AT bY oy) as (-> & _); [rewrite V2; reflexivity|].
      apply DIFF; [|exact E]. exact (DJ _ _ _ _ NE V1 V2).
Qed.

Lemma cmplu_same m1 m2 c a1 a2 b1 b2 r1 r2: realizes base m1 -> realizes base m2 -> same a1 a2 -> same b1 b2 ->
  Val.cmplu_bool (Mem.valid_pointer m1) c a1 b1 = Some r1 -> Val.cmplu_bool (Mem.valid_pointer m2) c a2 b2 = Some r2 -> r1 = r2.
Proof.
  intros R1 R2 (za & A1 & A2) (zb & B1 & B2) E1 E2.
  rewrite (cmplu_words _ _ _ _ _ _ _ R1 A1 B1 E1), (cmplu_words _ _ _ _ _ _ _ R2 A2 B2 E2). reflexivity.
Qed.

Lemma same_cmplu m1 m2 c a1 a2 b1 b2: realizes base m1 -> realizes base m2 -> same a1 a2 -> same b1 b2 ->
  same (Val.maketotal (Val.cmplu (Mem.valid_pointer m1) c a1 b1)) (Val.maketotal (Val.cmplu (Mem.valid_pointer m2) c a2 b2)).
Proof.
  intros R1 R2 A B. unfold Val.cmplu. destruct (Val.cmplu_bool _ c a1 b1) as [r1|] eqn:E1; [|exact (same_undef_l _ _)].
  destruct (Val.cmplu_bool _ c a2 b2) as [r2|] eqn:E2; [|exact (same_undef_r _ _)].
  rewrite (cmplu_same _ _ _ _ _ _ _ _ _ R1 R2 A B E1 E2). apply same_refl.
Qed.

(** What a wrong reading costs: the product of an address is undefined, and
    an undefined value stands for any bits. *)
Theorem lost_product b z v w: enc (Val.mull (word base (Some b) z) v) w.
Proof. exact I. Qed.

End OPERATIONS.

(** ** Memories *)

Section MEMORY.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).
Notation same := (same base).

(** The same blocks, with the same permissions. *)
Definition shaped (m1 m2: mem) : Prop :=
  Mem.support m1 = Mem.support m2 /\ forall b o k p, Mem.perm m1 b o k p <-> Mem.perm m2 b o k p.

Lemma shaped_refl m: shaped m m.
Proof. split; [reflexivity | tauto]. Qed.
Lemma shaped_sym m1 m2: shaped m1 m2 -> shaped m2 m1.
Proof. intros [A B]. split; [auto | intros; symmetry; apply B]. Qed.
Lemma shaped_trans m1 m2 m3: shaped m1 m2 -> shaped m2 m3 -> shaped m1 m3.
Proof. intros [A B] [C D]. split; [congruence | intros; rewrite B; apply D]. Qed.

Lemma shaped_block m1 m2 b: shaped m1 m2 -> (Mem.valid_block m1 b <-> Mem.valid_block m2 b).
Proof. intros [S _]. unfold Mem.valid_block. rewrite S. tauto. Qed.

Lemma shaped_layout m1 m2: shaped m1 m2 -> layout base m1 -> layout base m2.
Proof. intros [_ S] [A B]. constructor; intros; [eapply A | eapply B; eauto]; apply S; eauto. Qed.

Lemma shaped_placed m1 m2 m1' m2': shaped m1 m2 -> shaped m1' m2' -> placed base m1 m1' -> placed base m2 m2'.
Proof.
  intros S S' [A B]. constructor.
  - intros b o NV L. apply A; [rewrite (shaped_block _ _ _ S); exact NV | apply (proj2 S'); exact L].
  - intros b1 o1 b2 o2 NV NE L1 L2. apply B; [rewrite (shaped_block _ _ _ S); exact NV | exact NE | |]; apply (proj2 S'); assumption.
Qed.

Lemma shaped_store m1 ch b o v m1': Mem.store ch m1 b o v = Some m1' -> shaped m1 m1'.
Proof.
  intros ST. split; [symmetry; exact (Mem.support_store _ _ _ _ _ _ ST)|]. intros. split; [eapply Mem.perm_store_1 | eapply Mem.perm_store_2]; eauto.
Qed.

Lemma shaped_storev m1 ch a v m1': Mem.storev ch m1 a v = Some m1' -> shaped m1 m1'.
Proof. intros ST. destruct a; try discriminate. apply Mem.storev_store in ST. eapply shaped_store; eauto. Qed.

Lemma shaped_alloc m1 m2 lo hi m1' m2' b1 b2: shaped m1 m2 ->
  Mem.alloc m1 lo hi = (m1', b1) -> Mem.alloc m2 lo hi = (m2', b2) -> b1 = b2 /\ shaped m1' m2'.
Proof.
  intros [S P] A1 A2.
  assert (E: b1 = b2) by (rewrite (Mem.alloc_result _ _ _ _ _ A1), (Mem.alloc_result _ _ _ _ _ A2); unfold Mem.nextblock; rewrite S; reflexivity).
  subst b2. split; [reflexivity|]. split.
  { rewrite (Mem.support_alloc _ _ _ _ _ A1), (Mem.support_alloc _ _ _ _ _ A2), S. reflexivity. }
  assert (X: forall m m' n n', (forall b o k p, Mem.perm m b o k p -> Mem.perm n b o k p) -> Mem.alloc m lo hi = (m', b1) -> Mem.alloc n lo hi = (n', b1) ->
            forall b o k p, Mem.perm m' b o k p -> Mem.perm n' b o k p).
  { intros m m' n n' Q B1 B2 b o k p PM. pose proof (Mem.perm_alloc_inv _ _ _ _ _ B1 _ _ _ _ PM) as I. destruct (eq_block b b1) as [->|].
    - eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eauto | constructor].
    - eapply Mem.perm_alloc_1; eauto. }
  intros b' o k p. split; [apply (X m1 m1' m2 m2') | apply (X m2 m2' m1 m1')]; auto; intros; apply P; assumption.
Qed.

Lemma shaped_free m1 m2 b lo hi m1' m2': shaped m1 m2 -> Mem.free m1 b lo hi = Some m1' -> Mem.free m2 b lo hi = Some m2' -> shaped m1' m2'.
Proof.
  intros [S P] F1 F2. split.
  { rewrite (Mem.support_free _ _ _ _ _ F1), (Mem.support_free _ _ _ _ _ F2). exact S. }
  assert (X: forall m m' n n', (forall b o k p, Mem.perm m b o k p -> Mem.perm n b o k p) -> Mem.free m b lo hi = Some m' -> Mem.free n b lo hi = Some n' ->
            forall b o k p, Mem.perm m' b o k p -> Mem.perm n' b o k p).
  { intros m m' n n' Q B1 B2 b' o k p PM. pose proof (Mem.perm_free_3 _ _ _ _ _ B1 _ _ _ _ PM) as I.
    eapply Mem.perm_free_1; [exact B2 | | exact (Q _ _ _ _ I)]. destruct (eq_block b' b) as [->|]; [|auto]. right.
    destruct (zlt o lo); [auto|]. destruct (zle hi o); [auto|]. exfalso. eapply Mem.perm_free_2; [exact B1 | | exact PM]. lia. }
  intros b' o k p. split; [apply (X m1 m1' m2 m2') | apply (X m2 m2' m1 m1')]; auto; intros; apply P; assumption.
Qed.

(** What is at an address in use is in one block. *)
Lemma same_place m1 m2 b1 o1 b2 o2 k1 k2 p1 p2: layout base m1 -> shaped m1 m2 -> same (Vptr b1 o1) (Vptr b2 o2) ->
  Mem.perm m1 b1 (Ptrofs.unsigned o1) k1 p1 -> Mem.perm m2 b2 (Ptrofs.unsigned o2) k2 p2 -> b1 = b2 /\ o1 = o2.
Proof.
  intros [RG AP] S (z & E1 & E2) P1 P2. cbn in E1, E2. unfold penc in *.
  assert (L: forall b o k p, Mem.perm m1 b o k p -> live m1 b o) by (intros b o k p P; red; apply Mem.perm_max with k; eapply Mem.perm_implies; [exact P | constructor]).
  apply (proj2 S) in P2. apply L in P1, P2. pose proof (RG _ _ P1) as R1. pose proof (RG _ _ P2) as R2.
  rewrite Z.mod_small in E1 by lia. rewrite Z.mod_small in E2 by lia.
  destruct (eq_block b1 b2) as [->|NE]; [|exfalso; apply (AP _ _ _ _ NE P1 P2); congruence]. split; [reflexivity|].
  rewrite <- (Ptrofs.repr_unsigned o1), <- (Ptrofs.repr_unsigned o2). f_equal. lia.
Qed.

(** Both memories are what the bytes [pm] stand for. *)
Record alike (pm: Z -> Z) (m1 m2: mem) : Prop := {
  al_shape: shaped m1 m2; al_layout: layout base m1; al_1: image base m1 pm; al_2: image base m2 pm
}.

Lemma al_layout2 pm m1 m2: alike pm m1 m2 -> layout base m2.
Proof. intros [S L _ _]. exact (shaped_layout _ _ S L). Qed.
Lemma al_real1 pm m1 m2: alike pm m1 m2 -> realizes base m1.
Proof. intros A. exact (layout_realizes _ _ (al_layout _ _ _ A)). Qed.
Lemma al_real2 pm m1 m2: alike pm m1 m2 -> realizes base m2.
Proof. intros A. exact (layout_realizes _ _ (al_layout2 _ _ _ A)). Qed.

(** *** Loads and stores *)

Lemma same_load pm m1 m2 ch a1 a2 v1 v2: alike pm m1 m2 -> same a1 a2 ->
  Mem.loadv ch m1 a1 = Some v1 -> Mem.loadv ch m2 a2 = Some v2 -> same v1 v2.
Proof.
  intros AL (z & E1 & E2) L1 L2. destruct a1; try discriminate. destruct a2; try discriminate.
  exists (load_val ch (mask 64 (flat_adapter base pm (load_code ch) z 0))).
  split; [eapply ao_load; [apply flat_adapter_ok; [exact (al_real1 _ _ _ AL) | exact (al_1 _ _ _ AL)] | exact L1 | exact E1]
         | eapply ao_load; [apply flat_adapter_ok; [exact (al_real2 _ _ _ AL) | exact (al_2 _ _ _ AL)] | exact L2 | exact E2]].
Qed.

Lemma undef_bytes pm ch: forall a, bytes_match base (encode_val ch Vundef) pm a.
Proof.
  assert (F: forall q n a, bytes_match base (inj_value_rec n Vundef q) pm a) by (intros q; induction n; intros a; cbn; auto).
  intros a. destruct ch; cbn [encode_val]; first [apply match_undef | apply F].
Qed.

(** The bytes that a value with the bits [z] leaves. *)
Lemma match_enc pm a ch v z: enc v z -> bytes_match base (encode_val ch v) (flat_write pm a (size_chunk ch) z) a.
Proof. intros E. destruct (enc_bits _ _ _ E) as [->|<-]; [apply undef_bytes | apply match_encode]. Qed.

Lemma image_store_enc m ch b o v m' pm z a: realizes base m -> image base m pm -> Mem.store ch m b o v = Some m' -> enc v z -> a = base b + o ->
  image base m' (flat_write pm a (size_chunk ch) z).
Proof.
  intros REAL IM ST E ->. apply Mem.store_storebytes in ST.
  eapply image_storebytes; [exact REAL | exact IM | exact ST | | apply match_enc; exact E].
  intros x OUT. rewrite encode_val_length, <- size_chunk_conv in OUT. unfold flat_write.
  destruct (zle (base b + o) x); [|reflexivity]. destruct (zlt x (base b + o + size_chunk ch)); [lia | reflexivity].
Qed.

Lemma store_addr m ch b o v m' z: layout base m -> Mem.store ch m b (Ptrofs.unsigned o) v = Some m' -> penc base b o z -> z = base b + Ptrofs.unsigned o.
Proof.
  intros [RG _] ST E. unfold penc in E. rewrite E. apply Z.mod_small.
  assert (P: live m b (Ptrofs.unsigned o)).
  { destruct (Mem.store_valid_access_3 _ _ _ _ _ _ ST) as [RP _]. red. apply Mem.perm_cur_max. eapply Mem.perm_implies; [apply RP | constructor].
    pose proof (size_chunk_pos ch). lia. }
  specialize (RG _ _ P). lia.
Qed.

Lemma alike_store pm m1 m2 ch a1 a2 v1 v2 m1' m2': alike pm m1 m2 -> same a1 a2 -> same v1 v2 ->
  Mem.storev ch m1 a1 v1 = Some m1' -> Mem.storev ch m2 a2 v2 = Some m2' -> exists pm', alike pm' m1' m2'.
Proof.
  intros AL (za & A1 & A2) (z & E1 & E2) S1 S2. destruct a1; try discriminate. destruct a2; try discriminate.
  apply Mem.storev_store in S1, S2. exists (flat_write pm za (size_chunk ch) z).
  pose proof (al_layout _ _ _ AL) as LA. pose proof (al_layout2 _ _ _ AL) as LB. constructor.
  - eapply shaped_trans; [apply shaped_sym; exact (shaped_store _ _ _ _ _ _ S1)|]. eapply shaped_trans; [exact (al_shape _ _ _ AL) | exact (shaped_store _ _ _ _ _ _ S2)].
  - exact (shaped_layout _ _ (shaped_store _ _ _ _ _ _ S1) LA).
  - eapply image_store_enc; [exact (al_real1 _ _ _ AL) | exact (al_1 _ _ _ AL) | exact S1 | exact E1 | exact (store_addr _ _ _ _ _ _ _ LA S1 A1)].
  - eapply image_store_enc; [exact (al_real2 _ _ _ AL) | exact (al_2 _ _ _ AL) | exact S2 | exact E2 | exact (store_addr _ _ _ _ _ _ _ LB S2 A2)].
Qed.

End MEMORY.

#[export] Hint Resolve same_refl same_undef_l same_undef_r
  same_neg same_negl same_notint same_notl same_zero_ext same_sign_ext same_zero_ext_l same_sign_ext_l
  same_longofint same_longofintu same_loword same_hiword same_negative same_negativel same_negf same_absf same_negfs same_absfs
  same_singleoffloat same_floatofsingle
  same_add same_sub same_mul same_mulhs same_mulhu same_and same_or same_xor same_shl same_shr same_shru same_ror
  same_mull same_mullhs same_mullhu same_andl same_orl same_xorl same_shll same_shrl same_shrlu same_rorl same_longofwords
  same_addf same_subf same_mulf same_divf same_addfs same_subfs same_mulfs same_divfs same_sub_overflow same_subl_overflow
  same_addl same_subl same_offset_ptr: same.

(** ** Registers *)

Section REGISTERS.

Variable base: Values.block -> Z.
Notation same := (same base).

Definition regs_same (rs1 rs2: Asm.regset) : Prop := forall p, same (rs1 p) (rs2 p).

Lemma rs_set rs1 rs2 p v1 v2: regs_same rs1 rs2 -> same v1 v2 -> regs_same (Asm.Pregmap.set p v1 rs1) (Asm.Pregmap.set p v2 rs2).
Proof. intros R V q. unfold Asm.Pregmap.set. destruct (Asm.PregEq.eq q p); [exact V | exact (R q)]. Qed.

Lemma rs_next rs1 rs2: regs_same rs1 rs2 -> regs_same (Asm.nextinstr rs1) (Asm.nextinstr rs2).
Proof. intros R. apply rs_set; [exact R|]. apply same_offset_ptr. apply R. Qed.

Lemma rs_undef l: forall rs1 rs2, regs_same rs1 rs2 -> regs_same (Asm.undef_regs l rs1) (Asm.undef_regs l rs2).
Proof. induction l as [|p l IH]; intros rs1 rs2 R; [exact R|]. apply IH. apply rs_set; [exact R | apply same_undef_l]. Qed.

Lemma rs_pair p v1 v2 rs1 rs2: same v1 v2 -> regs_same rs1 rs2 -> regs_same (Asm.set_pair p v1 rs1) (Asm.set_pair p v2 rs2).
Proof. intros V R. destruct p; cbn; repeat apply rs_set; auto using same_hiword, same_loword. Qed.

Lemma rs_res r: forall v1 v2 rs1 rs2, same v1 v2 -> regs_same rs1 rs2 -> regs_same (Asm.set_res r v1 rs1) (Asm.set_res r v2 rs2).
Proof. induction r; intros v1 v2 rs1 rs2 V R; cbn; [apply rs_set; auto | exact R | auto using same_hiword, same_loword]. Qed.

Lemma rs_saved rs1 rs2: regs_same rs1 rs2 -> regs_same (Asm.undef_caller_save_regs rs1) (Asm.undef_caller_save_regs rs2).
Proof. intros R p. unfold Asm.undef_caller_save_regs. destruct (_ || _); [exact (R p) | apply same_undef_l]. Qed.

End REGISTERS.

#[export] Hint Resolve rs_set rs_next rs_undef rs_pair rs_res rs_saved: same.

(** ** What an instruction leaves *)

Section AFTER.

Import Asm.
Variable base: Values.block -> Z.
Notation same := (same base).
Notation regs_same := (regs_same base).
Notation alike := (alike base).
Variables m1 m2: mem.
Variable pm: Z -> Z.
Hypothesis A: alike pm m1 m2.

(** After an instruction. *)
Definition after (o1 o2: outcome) : Prop :=
  forall rs1' m1' l1 rs2' m2' l2, o1 = Next' rs1' m1' l1 -> o2 = Next' rs2' m2' l2 -> layout base m1' ->
    regs_same rs1' rs2' /\ exists pm', alike pm' m1' m2'.

Lemma after_regs rs1' rs2' l1 l2: regs_same rs1' rs2' -> after (Next' rs1' m1 l1) (Next' rs2' m2 l2).
Proof. intros X a b c d e f E1 E2 _. injection E1 as <- <- <-. injection E2 as <- <- <-. eauto. Qed.

Lemma after_stuck1 o: after Stuck o. Proof. intros a b c d e f E. discriminate. Qed.
Lemma after_stuck2 o: after o Stuck. Proof. intros a b c d e f _ E. discriminate. Qed.

Lemma after_goto f lbl rs1' rs2': regs_same rs1' rs2' -> rs1' PC = rs2' PC -> after (goto_label f lbl rs1' m1) (goto_label f lbl rs2' m2).
Proof.
  intros X E. unfold goto_label. destruct (label_pos _ _ _); [|apply after_stuck1]. rewrite <- E.
  destruct (rs1' PC); try apply after_stuck1. apply after_regs. auto with same.
Qed.

(** A new frame, and the two words that are saved in it. *)
Lemma frame_same sz ch1 ch2 o1 o2 v1 v2 w1 w2 n1 b1 k1 j1 n2 b2 k2 j2:
  same v1 v2 -> same w1 w2 -> Mem.alloc m1 0 sz = (n1, b1) -> Mem.alloc m2 0 sz = (n2, b2) ->
  Mem.storev ch1 n1 (Val.offset_ptr (Vptr b1 Ptrofs.zero) o1) v1 = Some k1 -> Mem.storev ch2 k1 (Val.offset_ptr (Vptr b1 Ptrofs.zero) o2) w1 = Some j1 ->
  Mem.storev ch1 n2 (Val.offset_ptr (Vptr b2 Ptrofs.zero) o1) v2 = Some k2 -> Mem.storev ch2 k2 (Val.offset_ptr (Vptr b2 Ptrofs.zero) o2) w2 = Some j2 ->
  layout base j1 -> b1 = b2 /\ exists pm', alike pm' j1 j2.
Proof.
  intros V W A1 A2 S1 T1 S2 T2 LA. destruct (shaped_alloc _ _ _ _ _ _ _ _ (al_shape _ _ _ _ A) A1 A2) as (<- & SH). split; [reflexivity|].
  assert (LN: layout base n1).
  { eapply shaped_layout; [|exact LA]. apply shaped_sym. eapply shaped_trans; [exact (shaped_storev _ _ _ _ _ S1) | exact (shaped_storev _ _ _ _ _ T1)]. }
  assert (AN: alike pm n1 n2).
  { constructor; [exact SH | exact LN | eapply image_alloc; [exact (al_1 _ _ _ _ A) | exact A1] | eapply image_alloc; [exact (al_2 _ _ _ _ A) | exact A2]]. }
  destruct (alike_store _ _ _ _ _ _ _ _ _ _ _ AN (same_refl _ _) V S1 S2) as (pm1 & AK).
  exact (alike_store _ _ _ _ _ _ _ _ _ _ _ AK (same_refl _ _) W T1 T2).
Qed.

(** The frame that is released is the same: its words were just read. *)
Lemma free_same sz b1 o1 b2 o2 m1' m2':
  same (Vptr b1 o1) (Vptr b2 o2) ->
  free' m1 b1 (Ptrofs.unsigned o1) (Ptrofs.unsigned o1 + sz) = Some m1' -> free' m2 b2 (Ptrofs.unsigned o2) (Ptrofs.unsigned o2 + sz) = Some m2' ->
  alike pm m1' m2'.
Proof.
  unfold free'. intros PTR F1 F2. destruct (zlt _ _) as [LT|] in F1; destruct (zlt _ _) in F2; try lia.
  2: { injection F1 as <-. injection F2 as <-. exact A. }
  assert (E: b1 = b2 /\ o1 = o2).
  { eapply same_place; [exact (al_layout _ _ _ _ A) | exact (al_shape _ _ _ _ A) | exact PTR | apply (Mem.free_range_perm _ _ _ _ _ F1); lia | apply (Mem.free_range_perm _ _ _ _ _ F2); lia]. }
  destruct E as [-> ->]. constructor.
  - eapply shaped_free; [exact (al_shape _ _ _ _ A) | exact F1 | exact F2].
  - pose proof (al_layout _ _ _ _ A) as [X Y]. constructor; intros; [eapply X | eapply Y; eauto]; eapply Mem.perm_free_3; eauto.
  - eapply image_free; [exact (al_1 _ _ _ _ A) | exact F1].
  - eapply image_free; [exact (al_2 _ _ _ _ A) | exact F2].
Qed.

End AFTER.

(** The two states look at the same register: it has the same number. *)
Ltac by_regs R rs1 rs2 :=
  repeat match goal with
  | |- after _ (match rs1 ?p with _ => _ end) (match rs2 ?p with _ => _ end) =>
      let X := fresh "X" in pose proof (R p) as X; destruct (rs1 p); try apply after_stuck1; destruct (rs2 p); try apply after_stuck2
  end; same_inj.
