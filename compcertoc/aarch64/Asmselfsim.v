(** The assembly semantics simulates itself under memory extension
    (AArch64).  Follows x86/Asmselfsim.v; instructions are handled by one
    lemma, [exec_instr_lessdef]. *)

Require Import Coqlib Mapsrel.
Require Import AST Integers Valuesrel Eventsrel CKLR LanguageInterface Smallstep.
Require Import Op Registersrel.
Require Export Asm Asmrel.

Require Import CallConv CallconvBig Injp.
Require Import CallconvBig InjectFootprint Injp Extends Ext.

(** ext *)
Section EXT.

Variable prog: program.
Variable w: ext_world.
Variable se: Genv.symtbl.
Let m10 := match w with extw m1 _ _ => m1 end.
Let init_sup := Mem.support m10.
Let ge := Genv.globalenv se prog.
Let sem := Asm.semantics prog.

Definition regset_lessdef (rs1 rs2: regset) := forall r, Val.lessdef (rs1 r) (rs2 r).

Inductive match_states : ext_world -> state -> state -> Prop :=
|match_states_normal:
  forall rs m rs' m' wp Hm flag
    (RLD: regset_lessdef rs rs')
    (ACI: ext_acci wp (extw m m' Hm))
    (ACE: ext_acce w (extw m m' Hm)),
  match_states wp (State rs m flag)
    (State rs' m' flag).

Inductive match_states' : ext_world -> (sup * state) -> (sup * state ) -> Prop  :=
|match_states'_intro:
  forall wp sup1 sup2 s1 s2
    (SUP1: sup1 = init_sup)
    (SUP2: sup2 = init_sup)
    (MS: match_states wp s1 s2),
    match_states' wp (sup1, s1) (sup2,s2).
  

Lemma find_funct_lessdef: forall vf vf' fd,
    Genv.find_funct ge vf = Some fd ->
    Val.lessdef vf vf' ->
    Genv.find_funct ge vf' = Some fd.
Proof.
  intros. unfold Genv.find_funct in *. inv H0; simpl in *; try congruence.
Qed.

Lemma regset_lessdef_set : forall rs1 rs2 r v1 v2,
    regset_lessdef rs1 rs2 ->
    Val.lessdef v1 v2 ->
    regset_lessdef (rs1 # r <- v1) (rs2 # r <- v2).
Proof.
  intros. red. intros.
  destruct (Pregmap.elt_eq r r0). subst.
  rewrite !Pregmap.gss. eauto.
  rewrite !Pregmap.gso; try congruence. eauto.
Qed.

Lemma regset_lessdef_nextinstr : forall rs1 rs2,
    regset_lessdef rs1 rs2 ->
    regset_lessdef (nextinstr rs1) (nextinstr rs2).
Proof.
  intros. unfold nextinstr.
  eapply regset_lessdef_set; eauto.
  generalize (H PC). intro.
  inv H0; constructor.
Qed.

Lemma regset_lessdef_undef_regs : forall l rs1 rs2,
    regset_lessdef rs1 rs2 ->
    regset_lessdef (undef_regs l rs1) (undef_regs l rs2).
Proof.
  induction l; intros; simpl; eauto.
  eapply IHl.
  eapply regset_lessdef_set; eauto.
Qed.
  
Lemma regset_lessdef_ptr : forall rs1 rs2 r b ofs,
    regset_lessdef rs1 rs2 ->
    rs1 r = Vptr b ofs ->
    rs2 r = Vptr b ofs.
Proof.
  intros. generalize (H r). intro.
  inv H1; congruence.
Qed.

Lemma regset_lessdef_int : forall rs1 rs2 r i,
    regset_lessdef rs1 rs2 ->
    rs1 r = Vint i ->
    rs2 r = Vint i.
Proof.
  intros. generalize (H r). intro.
  inv H1; congruence.
Qed.

Lemma regset_lessdef_set_pair : forall rs1 rs2 p v1 v2,
    regset_lessdef rs1 rs2 ->
    Val.lessdef v1 v2 ->
    regset_lessdef (set_pair p v1 rs1) (set_pair p v2 rs2).
Proof.
  intros. unfold set_pair. destruct p.
  eapply regset_lessdef_set; eauto.
  eapply regset_lessdef_set; eauto.  eapply regset_lessdef_set; eauto.
  inv H0; constructor; eauto.
  inv H0; constructor; eauto.
Qed.

Lemma regset_lessdef_undef_caller_save_regs : forall rs1 rs2,
    regset_lessdef rs1 rs2 ->
    regset_lessdef (undef_caller_save_regs rs1) (undef_caller_save_regs rs2).
Proof.
  intros. unfold undef_caller_save_regs. red. intros. destr; eauto.
Qed.

Lemma regset_lessdef_set_res : forall res rs1 rs2 v1 v2,
    regset_lessdef rs1 rs2 ->
    Val.lessdef v1 v2 ->
    regset_lessdef (set_res res v1 rs1) (set_res res v2 rs2).
Proof.
  induction res; intros; simpl; eauto.
  - eapply regset_lessdef_set; eauto.
  - eapply IHres2. eapply IHres1. eauto.
    inv H0; constructor.
    inv H0; constructor.
Qed.

Lemma regset_lessdef_cases rs1 rs2 r:
  regset_lessdef rs1 rs2 -> rs1 r = rs2 r \/ rs1 r = Vundef.
Proof. intros H. specialize (H r). inv H; auto. Qed.

Lemma ir0w_cases rs1 rs2 r:
  regset_lessdef rs1 rs2 -> ir0w rs1 r = ir0w rs2 r \/ ir0w rs1 r = Vundef.
Proof. intros H. destruct r; simpl; auto using regset_lessdef_cases. Qed.

Lemma ir0x_cases rs1 rs2 r:
  regset_lessdef rs1 rs2 -> ir0x rs1 r = ir0x rs2 r \/ ir0x rs1 r = Vundef.
Proof. intros H. destruct r; simpl; auto using regset_lessdef_cases. Qed.

(** An operation on register contents: a register either has the same value
    on both sides or is undefined on the left. *)
Ltac vcases :=
  repeat match goal with
  | [ H: regset_lessdef ?rs1 ?rs2 |- context[?rs1 ?r] ] =>
      let E := fresh "E" in destruct (regset_lessdef_cases rs1 rs2 r H) as [E | E]; rewrite E; clear E
  | [ H: regset_lessdef ?rs1 ?rs2 |- context[ir0w ?rs1 ?r] ] =>
      let E := fresh "E" in destruct (ir0w_cases rs1 rs2 r H) as [E | E]; rewrite E; clear E
  | [ H: regset_lessdef ?rs1 ?rs2 |- context[ir0x ?rs1 ?r] ] =>
      let E := fresh "E" in destruct (ir0x_cases rs1 rs2 r H) as [E | E]; rewrite E; clear E
  end.

Ltac vsolve :=
  first [ apply Val.lessdef_refl | apply Val.lessdef_undef
        | match goal with
          | |- context[match ?v with _ => _ end] => destruct v; simpl; vsolve
          end ].

Ltac vlessdef := vcases; simpl; vsolve.

Lemma cmpu_lessdef m1 m2 c v1 v2 w1 w2:
  Mem.extends m1 m2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 ->
  Val.lessdef (Val.cmpu (Mem.valid_pointer m1) c v1 v2) (Val.cmpu (Mem.valid_pointer m2) c w1 w2).
Proof.
  intros M L1 L2. unfold Val.cmpu.
  destruct (Val.cmpu_bool (Mem.valid_pointer m1) c v1 v2) as [b|] eqn:E; simpl; auto.
  rewrite (Val.cmpu_bool_lessdef _ _ _ _ _ _ _ _ (fun b0 ofs => Mem.valid_pointer_extends _ _ b0 ofs M) L1 L2 E). auto.
Qed.

Lemma cmplu_lessdef m1 m2 c v1 v2 w1 w2:
  Mem.extends m1 m2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 ->
  Val.lessdef (Val.maketotal (Val.cmplu (Mem.valid_pointer m1) c v1 v2)) (Val.maketotal (Val.cmplu (Mem.valid_pointer m2) c w1 w2)).
Proof.
  intros M L1 L2. unfold Val.cmplu.
  destruct (Val.cmplu_bool (Mem.valid_pointer m1) c v1 v2) as [b|] eqn:E; simpl; auto.
  rewrite (Val.cmplu_bool_lessdef _ _ _ _ _ _ _ _ (fun b0 ofs => Mem.valid_pointer_extends _ _ b0 ofs M) L1 L2 E). auto.
Qed.

Lemma op2_lessdef (f: val -> val -> val):
  (forall v, f Vundef v = Vundef) -> (forall v, f v Vundef = Vundef) ->
  forall v1 v2 w1 w2, Val.lessdef v1 w1 -> Val.lessdef v2 w2 -> Val.lessdef (f v1 v2) (f w1 w2).
Proof. intros A B v1 v2 w1 w2 L1 L2. inv L1; [inv L2|]; rewrite ?A, ?B; auto. Qed.

Lemma op1_lessdef (f: val -> val):
  f Vundef = Vundef -> forall v v', Val.lessdef v v' -> Val.lessdef (f v) (f v').
Proof. intros A v v' L. inv L; rewrite ?A; auto. Qed.

Ltac op2 := match goal with
  | |- Val.lessdef (?f ?a1 ?a2) (?f ?b1 ?b2) =>
      apply (op2_lessdef f); [reflexivity | intros v; destruct v; reflexivity | auto | auto]
  end.

Lemma compare_int_lessdef rs1 rs2 v1 v2 w1 w2 m1 m2:
  regset_lessdef rs1 rs2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 -> Mem.extends m1 m2 ->
  regset_lessdef (compare_int rs1 v1 v2 m1) (compare_int rs2 w1 w2 m2).
Proof.
  intros R L1 L2 M. unfold compare_int. repeat apply regset_lessdef_set; auto using cmpu_lessdef.
  - apply op1_lessdef; auto. op2.
  - op2.
Qed.

Lemma compare_long_lessdef rs1 rs2 v1 v2 w1 w2 m1 m2:
  regset_lessdef rs1 rs2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 -> Mem.extends m1 m2 ->
  regset_lessdef (compare_long rs1 v1 v2 m1) (compare_long rs2 w1 w2 m2).
Proof.
  intros R L1 L2 M. unfold compare_long. repeat apply regset_lessdef_set; auto using cmplu_lessdef.
  - apply op1_lessdef; auto. op2.
  - op2.
Qed.

Lemma compare_neg_int_lessdef rs1 rs2 v1 v2 w1 w2 m1 m2:
  regset_lessdef rs1 rs2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 ->
  regset_lessdef (compare_neg_int rs1 v1 v2 m1) (compare_neg_int rs2 w1 w2 m2).
Proof.
  intros R L1 L2. unfold compare_neg_int. repeat apply regset_lessdef_set; auto;
  inv L1; try (inv L2; [auto|]); try (destruct w1; simpl; auto; fail); simpl; auto.
Qed.

Lemma compare_neg_long_lessdef rs1 rs2 v1 v2 w1 w2 m1 m2:
  regset_lessdef rs1 rs2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 ->
  regset_lessdef (compare_neg_long rs1 v1 v2 m1) (compare_neg_long rs2 w1 w2 m2).
Proof.
  intros R L1 L2. unfold compare_neg_long. repeat apply regset_lessdef_set; auto;
  inv L1; try (inv L2; [auto|]); try (destruct w1; simpl; auto; fail); simpl; auto.
Qed.

Lemma regset_lessdef_vundef4 rs1 rs2 v1 v2 v3 v4:
  regset_lessdef rs1 rs2 ->
  regset_lessdef (rs1 #CN <- Vundef #CZ <- Vundef #CC <- Vundef #CV <- Vundef)
                 (rs2 #CN <- v1 #CZ <- v2 #CC <- v3 #CV <- v4).
Proof. intros. repeat apply regset_lessdef_set; auto. Qed.

Lemma compare_float_lessdef rs1 rs2 v1 v2 w1 w2:
  regset_lessdef rs1 rs2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 ->
  regset_lessdef (compare_float rs1 v1 v2) (compare_float rs2 w1 w2).
Proof.
  intros R L1 L2. unfold compare_float.
  inv L1; [inv L2|]; repeat destr; repeat apply regset_lessdef_set; auto.
Qed.

Lemma compare_single_lessdef rs1 rs2 v1 v2 w1 w2:
  regset_lessdef rs1 rs2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 ->
  regset_lessdef (compare_single rs1 v1 v2) (compare_single rs2 w1 w2).
Proof.
  intros R L1 L2. unfold compare_single.
  inv L1; [inv L2|]; repeat destr; repeat apply regset_lessdef_set; auto.
Qed.

Lemma eval_testcond_lessdef c rs1 rs2 b:
  regset_lessdef rs1 rs2 -> eval_testcond c rs1 = Some b -> eval_testcond c rs2 = Some b.
Proof.
  intros R. destruct c; simpl; vcases; auto; repeat destr; discriminate.
Qed.

Lemma eval_testzero_lessdef sz v1 v2 m1 m2 b:
  Mem.extends m1 m2 -> Val.lessdef v1 v2 -> eval_testzero sz v1 m1 = Some b -> eval_testzero sz v2 m2 = Some b.
Proof.
  intros M L. destruct sz; unfold eval_testzero; intros E.
  - exact (Val.cmpu_bool_lessdef _ _ _ _ _ _ _ _ (fun b0 ofs => Mem.valid_pointer_extends _ _ b0 ofs M) L (Val.lessdef_refl _) E).
  - exact (Val.cmplu_bool_lessdef _ _ _ _ _ _ _ _ (fun b0 ofs => Mem.valid_pointer_extends _ _ b0 ofs M) L (Val.lessdef_refl _) E).
Qed.

Lemma eval_testbit_lessdef sz v1 v2 n b:
  Val.lessdef v1 v2 -> eval_testbit sz v1 n = Some b -> eval_testbit sz v2 n = Some b.
Proof. intros L. destruct sz; inv L; auto; discriminate. Qed.

Lemma eval_addressing_lessdef a rs1 rs2:
  regset_lessdef rs1 rs2 -> Val.lessdef (eval_addressing ge a rs1) (eval_addressing ge a rs2).
Proof.
  intros R. destruct a; simpl; try apply Val.lessdef_undef;
    apply Val.addl_lessdef; auto; vlessdef.
Qed.

Lemma goto_label_lessdef f lbl rs1 rs2 m1 m2 (Hm: Mem.extends m1 m2) rs1' m1' b:
  goto_label f lbl rs1 m1 = Next' rs1' m1' b -> regset_lessdef rs1 rs2 ->
  exists rs2' m2' Hm', goto_label f lbl rs2 m2 = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
    ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  unfold goto_label. intros G R. repeat destr_in G.
  erewrite regset_lessdef_ptr by eauto.
  eexists _, _, Hm. split; [reflexivity|]. split; [|reflexivity]. apply regset_lessdef_set; auto.
Qed.

Lemma exec_load_lessdef chunk tr a rd rs1 rs2 m1 m2 (Hm: Mem.extends m1 m2) rs1' m1' b:
  exec_load ge chunk tr a rd rs1 m1 = Next' rs1' m1' b -> regset_lessdef rs1 rs2 ->
  (forall v w, Val.lessdef v w -> Val.lessdef (tr v) (tr w)) ->
  exists rs2' m2' Hm', exec_load ge chunk tr a rd rs2 m2 = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
    ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  unfold exec_load. intros E R T. destr_in E. destr_in E.
  exploit Mem.loadv_extends; [exact Hm | eauto | apply eval_addressing_lessdef; eauto |].
  intros (v' & L & D). rewrite L.
  eexists _, _, Hm. split; [reflexivity|]. split; [|reflexivity].
  apply regset_lessdef_nextinstr. apply regset_lessdef_set; auto.
Qed.

Lemma exec_store_lessdef chunk a v v' rs1 rs2 m1 m2 (Hm: Mem.extends m1 m2) rs1' m1' b:
  exec_store ge chunk a v rs1 m1 = Next' rs1' m1' b -> regset_lessdef rs1 rs2 -> Val.lessdef v v' ->
  exists rs2' m2' Hm', exec_store ge chunk a v' rs2 m2 = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
    ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  unfold exec_store. intros E R L. destr_in E. destr_in E.
  pose proof (eval_addressing_lessdef a _ _ R) as A.
  exploit Mem.storev_extends; [exact Hm | eauto | exact A | exact L |].
  intros (m2' & ST & M'). rewrite ST.
  eexists _, _, M'. split; [reflexivity|]. split.
  - apply regset_lessdef_nextinstr; auto.
  - eapply ext_acci_storev; eauto.
Qed.

Lemma ir0w_lessdef rs1 rs2 r: regset_lessdef rs1 rs2 -> Val.lessdef (ir0w rs1 r) (ir0w rs2 r).
Proof. intros H. destruct r; simpl; auto. Qed.

Lemma ir0x_lessdef rs1 rs2 r: regset_lessdef rs1 rs2 -> Val.lessdef (ir0x rs1 r) (ir0x rs2 r).
Proof. intros H. destruct r; simpl; auto. Qed.

Lemma shift_op_int_lessdef v v' s: Val.lessdef v v' -> Val.lessdef (eval_shift_op_int v s) (eval_shift_op_int v' s).
Proof. intros L. inv L; auto. destruct s; simpl; auto. Qed.

Lemma shift_op_long_lessdef v v' s: Val.lessdef v v' -> Val.lessdef (eval_shift_op_long v s) (eval_shift_op_long v' s).
Proof. intros L. inv L; auto. destruct s; simpl; auto. Qed.

Lemma extend_op_lessdef v v' x: Val.lessdef v v' -> Val.lessdef (eval_extend v x) (eval_extend v' x).
Proof. intros L. inv L; auto. destruct x; simpl; auto. Qed.

(** The value that an instruction computes. *)
Ltac vl :=
  first
  [ apply Val.lessdef_refl
  | match goal with H: regset_lessdef _ _ |- _ => exact (H _) end
  | apply ir0w_lessdef; eassumption
  | apply ir0x_lessdef; eassumption
  | apply shift_op_int_lessdef; vl
  | apply shift_op_long_lessdef; vl
  | apply extend_op_lessdef; vl
  | match goal with
    | R: regset_lessdef ?rs1 ?rs2 |- Val.lessdef (match eval_testcond ?c ?rs1 with _ => _ end) _ =>
        let T := fresh in destruct (eval_testcond c rs1) as [[|]|] eqn:T;
        [ rewrite (eval_testcond_lessdef _ _ _ _ R T); vl
        | rewrite (eval_testcond_lessdef _ _ _ _ R T); vl
        | apply Val.lessdef_undef ]
    end
  | match goal with
    | |- Val.lessdef (Val.maketotal (?f ?a1 ?a2)) (Val.maketotal (?f ?b1 ?b2)) =>
        apply (op2_lessdef (fun x y => Val.maketotal (f x y)));
        [reflexivity | intros v0; destruct v0; reflexivity | vl | vl]
    end
  | match goal with
    | |- Val.lessdef (Val.maketotal (?f ?a1)) (Val.maketotal (?f ?b1)) =>
        apply (op1_lessdef (fun x => Val.maketotal (f x))); [reflexivity | vl]
    end
  | match goal with
    | |- Val.lessdef (?f ?a1 ?a2) (?f ?b1 ?b2) =>
        apply (op2_lessdef f); [reflexivity | intros v0; destruct v0; reflexivity | vl | vl]
    end
  | match goal with
    | |- Val.lessdef (?f ?a1) (?f ?b1) => apply (op1_lessdef f); [reflexivity | vl]
    end
  | solve [ vlessdef ] ].

Lemma exec_instr_lessdef isup f i rs1 rs2 m1 m2 (Hm: Mem.extends m1 m2) rs1' m1' b:
  exec_instr isup ge f i rs1 m1 = Next' rs1' m1' b -> regset_lessdef rs1 rs2 ->
  exists rs2' m2' Hm', exec_instr isup ge f i rs2 m2 = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
    ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  intros E R.
  assert (NEXT: forall v2, regset_lessdef rs1' v2 -> m1' = m1 -> b = true ->
            exists rs2' m2' Hm', Next' v2 m2 true = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
              ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm')).
  { intros v2 L -> ->. eexists _, _, Hm. split; [reflexivity|]. split; [auto|reflexivity]. }
  assert (R0w: forall r, Val.lessdef (ir0w rs1 r) (ir0w rs2 r)) by (intros [r|]; simpl; auto).
  assert (R0x: forall r, Val.lessdef (ir0x rs1 r) (ir0x rs2 r)) by (intros [r|]; simpl; auto).
  destruct i; cbn [exec_instr] in E |- *;
    try discriminate E;
    try (eapply goto_label_lessdef; eassumption);
    try (repeat (match type of E with context[match ?sz with _ => _ end] =>
      match type of sz with isize => destruct sz | fsize => destruct sz end end));
    try (eapply exec_load_lessdef; [exact E | exact R |]; intros v v' L; inv L; auto; fail);
    try (eapply exec_store_lessdef; [exact E | exact R |]; auto; fail);
    repeat match type of E with
    | match eval_testcond ?c rs1 with _ => _ end = _ =>
        let T := fresh in destruct (eval_testcond c rs1) as [[|]|] eqn:T; [ | | discriminate E];
        rewrite (eval_testcond_lessdef _ _ _ _ R T)
    | match eval_testzero ?sz (rs1 ?r) m1 with _ => _ end = _ =>
        let T := fresh in destruct (eval_testzero sz (rs1 r) m1) as [[|]|] eqn:T; [ | | discriminate E];
        rewrite (eval_testzero_lessdef _ _ _ _ _ _ Hm (R r) T)
    | match eval_testbit ?sz (rs1 ?r) ?n with _ => _ end = _ =>
        let T := fresh in destruct (eval_testbit sz (rs1 r) n) as [[|]|] eqn:T; [ | | discriminate E];
        rewrite (eval_testbit_lessdef _ _ _ _ _ (R r) T)
    end;
    try (eapply goto_label_lessdef; eassumption);
    try (injection E; clear E; intros; subst; apply NEXT; [|reflexivity|reflexivity];
    repeat first [ eassumption | apply regset_lessdef_nextinstr
                 | apply compare_int_lessdef | apply compare_long_lessdef
                 | apply compare_neg_int_lessdef | apply compare_neg_long_lessdef
                 | apply compare_float_lessdef | apply compare_single_lessdef
                 | apply regset_lessdef_set ];
    try vl).
  - (* Pret *)
    unfold inner_sp in E |- *. destruct (rs1 SP) eqn:SPV; try discriminate.
    rewrite (regset_lessdef_ptr _ _ _ _ _ R SPV). injection E; clear E; intros; subst.
    eexists _, _, Hm. split; [reflexivity|]. split; [|reflexivity]. apply regset_lessdef_set; auto.
  - (* Pallocframe *)
    destruct (Mem.alloc m1 0 sz) as [ma stk] eqn:AL.
    destruct (Mem.storev Mint64 ma (Val.offset_ptr (Vptr stk Ptrofs.zero) linkofs) (rs1 SP)) as [mb|] eqn:ST1; [|discriminate].
    destruct (Mem.storev Mint64 mb (Val.offset_ptr (Vptr stk Ptrofs.zero) retaddrofs) (rs1 X30)) as [mc|] eqn:ST2; [|discriminate].
    injection E; clear E; intros; subst.
    destruct (Mem.alloc_extends _ _ _ _ _ _ 0 sz Hm AL (Z.le_refl _) (Z.le_refl _)) as (ma' & AL' & Ma).
    destruct (Mem.storev_extends _ _ _ _ _ _ _ _ Ma ST1 (Val.lessdef_refl _) (R SP)) as (mb' & ST1' & Mb).
    destruct (Mem.storev_extends _ _ _ _ _ _ _ _ Mb ST2 (Val.lessdef_refl _) (R X30)) as (mc' & ST2' & Mc).
    rewrite AL', ST1', ST2'. eexists _, _, Mc. split; [reflexivity|]. split.
    + repeat first [ apply regset_lessdef_nextinstr | apply regset_lessdef_set ]; auto.
    + transitivity (extw ma ma' Ma); [eapply ext_acci_alloc; eauto|].
      transitivity (extw mb mb' Mb); eapply ext_acci_storev; eauto.
  - (* Pfreeframe *)
    destruct (Mem.loadv Mint64 m1 (Val.offset_ptr (rs1 SP) linkofs)) as [v|] eqn:LD; [|discriminate].
    destruct (rs1 SP) as [| | | | |stk ofs] eqn:SPV; try discriminate.
    destruct (free' m1 stk (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + sz)) as [m1a|] eqn:FR; [|discriminate].
    injection E; clear E; intros; subst.
    rewrite (regset_lessdef_ptr _ _ _ _ _ R SPV).
    destruct (Mem.loadv_extends _ _ _ _ _ _ Hm LD (Val.lessdef_refl _)) as (v' & LD' & LV).
    rewrite LD'. unfold free' in FR |- *. destruct zlt.
    + destruct (Mem.free_parallel_extends _ _ _ _ _ _ Hm FR) as (m2a & FR' & M'). rewrite FR'.
      eexists _, _, M'. split; [reflexivity|]. split.
      * repeat first [ apply regset_lessdef_nextinstr | apply regset_lessdef_set ]; auto.
      * eapply ext_acci_free; eauto.
    + inv FR. eexists _, _, Hm. split; [reflexivity|]. split; [|reflexivity].
      repeat first [ apply regset_lessdef_nextinstr | apply regset_lessdef_set ]; auto.
  - (* Pbtbl *)
    assert (R': regset_lessdef (rs1#X16 <- Vundef) (rs2#X16 <- Vundef)) by (apply regset_lessdef_set; auto).
    destruct ((rs1#X16 <- Vundef) r1) eqn:RV; try discriminate.
    rewrite (regset_lessdef_int _ _ _ _ R' RV).
    destruct (list_nth_z tbl (Int.unsigned i)); [|discriminate].
    eapply goto_label_lessdef; eauto.
Qed.

Ltac rs_lessdef :=
  match goal with
  | [ |- regset_lessdef (nextinstr _) (nextinstr _) ] => eapply regset_lessdef_nextinstr; eauto
  | [ |- regset_lessdef (undef_regs ?l _) (undef_regs (?a :: ?b :: ?l) ?rs) ] =>
      change (undef_regs (a :: b :: l) rs) with (undef_regs l (rs#a <- Vundef #b <- Vundef))
  | [ |- regset_lessdef (undef_regs _ _) (undef_regs _ _) ] => eapply regset_lessdef_undef_regs; eauto
  | [ |- regset_lessdef (undef_caller_save_regs _) (undef_caller_save_regs _) ] =>
      eapply regset_lessdef_undef_caller_save_regs; eauto
  | [ |- regset_lessdef (_ # _ <- _ ) (_ # _ <- _) ] => eapply regset_lessdef_set; eauto
  | [ |- regset_lessdef (set_pair _ _ _ ) (set_pair _ _ _) ] => eapply regset_lessdef_set_pair; eauto
  | [ |- regset_lessdef (set_res _ _ _ ) (set_res _ _ _) ] => eapply regset_lessdef_set_res; eauto
  end.
Ltac rs_lessdefs := repeat rs_lessdef.

Lemma extcall_arg_extends rs1 rs2 m1 m2 l v:
  regset_lessdef rs1 rs2 -> Mem.extends m1 m2 -> extcall_arg rs1 m1 l v ->
  exists v', extcall_arg rs2 m2 l v' /\ Val.lessdef v v'.
Proof.
  intros R M E. inv E.
  - eexists. split; [constructor | apply R].
  - assert (A: Val.lessdef (Val.offset_ptr rs1#SP (Ptrofs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)))
                           (Val.offset_ptr rs2#SP (Ptrofs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)))).
    { generalize (R SP). intros L. inv L; auto. }
    destruct (Mem.loadv_extends _ _ _ _ _ _ M H0 A) as (v' & L & D).
    exists v'. split; auto. econstructor; eauto.
Qed.

Lemma extcall_arguments_extends rs1 rs2 m1 m2 sg args:
  regset_lessdef rs1 rs2 -> Mem.extends m1 m2 -> extcall_arguments rs1 m1 sg args ->
  exists args', extcall_arguments rs2 m2 sg args' /\ Val.lessdef_list args args'.
Proof.
  intros R M. unfold extcall_arguments. induction 1 as [|p ps v vs P Ps IH].
  - exists nil. split; constructor.
  - destruct IH as (vs' & A & B).
    assert (exists v', extcall_arg_pair rs2 m2 p v' /\ Val.lessdef v v') as (v' & C & D).
    { inv P.
      - edestruct extcall_arg_extends as (v' & C & D); eauto. exists v'. split; auto. constructor; auto.
      - edestruct (extcall_arg_extends rs1 rs2 m1 m2 hi) as (h' & C & D); eauto.
        edestruct (extcall_arg_extends rs1 rs2 m1 m2 lo) as (l' & C' & D'); eauto.
        eexists. split; [constructor; eauto | apply Val.longofwords_lessdef; auto]. }
    exists (v' :: vs'). split; constructor; auto.
Qed.

(** One step, for any [isup]. *)
Lemma step_extends isup s1 t s2:
  step isup ge s1 t s2 ->
  forall rs m live rs'0 m'0 (Hm: Mem.extends m m'0), s1 = State rs m live -> regset_lessdef rs rs'0 ->
  exists rs1 m1 live1 rs2 m2 Hm', s2 = State rs1 m1 live1 /\
    step isup ge (State rs'0 m'0 live) t (State rs2 m2 live1) /\ regset_lessdef rs1 rs2 /\
    ext_acci (extw m m'0 Hm) (extw m1 m2 Hm').
Proof.
  induction 1; intros rsx mx livex rs'0 m'0 Hm EQ RLD; inv EQ.
  - (* internal steps *)
    exploit exec_instr_lessdef; [exact EXEC | exact RLD |].
    intros (rs2' & m2' & Hm' & EX & RLD' & ACCI).
    eexists _, _, _, _, _, Hm'. split; [reflexivity|]. split; [|split; [exact RLD' | exact ACCI]].
    eapply exec_step_internal; eauto using regset_lessdef_ptr.
  - (* builtin steps *)
    exploit (eval_builtin_args_rel ext (extw mx m'0 Hm)); simpl.
    instantiate (1:= se). eapply Genv.match_stbls_id.
    red. intros. 
    eapply val_inject_id. apply RLD. eapply val_inject_id.
    generalize (RLD SP). eauto. constructor. eauto.
    intros [vargs' [EVAL' ARGSL]].
    exploit external_call_mem_extends; eauto.
    apply val_inject_list_lessdef; eauto.
    intros (res' & m'1 & CALL' & A & B & C & D).
    assert (ACCI: ext_acci (extw mx m'0 Hm) (extw m' m'1 B)).
    econstructor; eauto using external_call_tid, external_call_support.
    red. intros. eauto using external_call_max_perm.
    red. intros. eauto using external_call_max_perm.
    eexists _, _, _, _, _, B. split; [reflexivity|]. split; [|split; [|exact ACCI]].
    eapply exec_step_builtin; eauto using regset_lessdef_ptr.
    rs_lessdefs.
  - (* external function *)
    exploit extcall_arguments_extends; eauto. intros [args' [ARGS' Hll]].
    exploit external_call_mem_extends; eauto.
    intros (res' & m'1 & CALL' & A & B & C & D).
    assert (ACCI: ext_acci (extw mx m'0 Hm) (extw m' m'1 B)).
    econstructor; eauto using external_call_tid, external_call_support.
    red. intros. eauto using external_call_max_perm.
    red. intros. eauto using external_call_max_perm.
    eexists _, _, _, _, _, B. split; [reflexivity|]. split; [|split; [|exact ACCI]].
    eapply exec_step_external; eauto using regset_lessdef_ptr.
    unfold inner_sp in *. destr_in ISP. exploit regset_lessdef_ptr.
    eauto. apply Heqv. intro PTR. rewrite PTR. rewrite ISP. reflexivity.
    rs_lessdefs.
Qed.

Lemma step_correct:
  forall s1 t s2, step init_sup ge s1 t s2 ->
  forall wp s1' (MS : match_states wp s1 s1'),
  exists s2', step init_sup ge s1' t s2' /\ match_states wp s2 s2'.
Proof.
  intros s1 t s2 ST wp s1' MS. inv MS.
  exploit step_extends; [exact ST | reflexivity | exact RLD |].
  intros (rs1 & m1 & live1 & rs2 & m2 & Hm' & -> & ST' & RLD' & ACCI).
  eexists. split; [exact ST'|]. econstructor; eauto; etransitivity; eauto.
Qed.

Lemma initial_correct:
  forall q1 q2 st1, GS.match_query asm_ext w q1 q2 -> initial_state ge q1 st1 ->
               exists st2, initial_state ge q2 st2 /\ match_states (get w) st1 st2.
Proof.
  intros. destruct H0. destruct q2. inv H. inv H4. inv H5. clear Hm1.
  rewrite <- H4 in *. simpl in H3.
  eexists. split. econstructor; eauto. eapply find_funct_lessdef; eauto.
  eapply val_inject_id; eauto.
  generalize (H3 SP). intro. inv H5; congruence.
  generalize (H3 RA). intro. inv H5; congruence.
  econstructor; eauto. red. intros. eapply val_inject_id; eauto.
  instantiate (1:= Hm).
  constructor; eauto; red; intros; eauto. rewrite <- H4. reflexivity.
Qed.

Lemma initial_correct':
  forall q1 q2 st1, GS.match_query asm_ext w q1 q2 -> Smallstep.initial_state (sem se)  q1 st1 ->
               exists st2, Smallstep.initial_state (sem se) q2 st2 /\ match_states' (get w) st1 st2.
Proof.
  intros. simpl in H0. destruct st1. destruct H0. unfold m10 in init_sup.
  (* simpl in H. destruct q1, q2. inv H. simpl in *. *)
  exploit initial_correct; eauto.
  intros (st2 & A & B). exists (s, st2). split.
  constructor. eauto.
  destruct q1,q2. inv H. simpl. destruct H3. inv H1. inv Hm1. eauto.
  constructor; eauto.
  destruct q1,q2. inv H. simpl. destruct H3. inv H1. unfold init_sup, m10. rewrite <- H3. reflexivity.
  destruct q1,q2. inv H. simpl. destruct H3. inv H1. unfold init_sup, m10. rewrite <- H3. reflexivity.
Qed.

Lemma final_correct:
  forall wp st1 st2 r1, match_states wp st1 st2 -> final_state st1 r1 ->
                   exists r2 wp', final_state st2 r2 /\ (get w) o-> wp' /\ ext_acci wp wp' /\
                                                               GS.match_reply (asm_ext) (CallconvBig.set w wp') r1 r2.
Proof.
  intros. inv H0. inv H.
  eexists. exists (extw m m' Hm). split.
  - constructor.
  - split. auto. split. auto. constructor; cbn; auto.
    intros. eapply val_inject_id; eauto.
    constructor.
Qed.

Lemma external_correct:
  forall wp st1 st2 q1, match_states wp st1 st2 -> at_external ge st1 q1 ->
  exists wx q2, at_external ge st2 q2 /\ ext_acci wp (get wx) /\  GS.match_query (asm_ext) wx q1 q2 /\ se = se /\
  forall r1 r2 st1' wp'', (get wx) o-> wp'' -> GS.match_reply (asm_ext) (CallconvBig.set w wp'') r1 r2 -> after_external init_sup st1 r1 st1' ->
  exists st2', after_external init_sup st2 r2 st2' /\ match_states wp'' st1' st2'.
Proof.
  intros wp st1 st2 q1 Hst Hq1. destruct Hq1. inv Hst.
  exists (extw m m' Hm). eexists. intuition idtac.
  - econstructor; eauto. eapply find_funct_lessdef; eauto.
  - constructor; CKLR.uncklr; auto. simpl. intros.
    eapply val_inject_id; eauto. split. intro. rewrite H0 in H. inv H.
    constructor.
  - inv H2. destruct r2. inv H1. simpl in H2. simpl in H0, H3. inv H3.
    eexists. split. econstructor; eauto. inv H0. eauto.
    unfold inner_sp in *. generalize (H2 SP). intro. apply val_inject_id in H1.
    destr_in H8. inv H1. rewrite H8. reflexivity.
    econstructor; eauto. red. intros. apply val_inject_id; eauto.
    reflexivity. etransitivity. eauto. simpl in H0. inv H0. constructor; eauto.
Qed.

End EXT.

(** One step, for a module entered with any memory: a more defined state
    does the same (used by ursa/theories-oc/UrsaWords.v). *)
Lemma asm_step_le prog se nb rs1 m1 l t s1' rs2 m2:
  step nb (Genv.globalenv se prog) (State rs1 m1 l) t s1' ->
  (forall r, Val.lessdef (rs1 r) (rs2 r)) -> Mem.extends m1 m2 ->
  exists rs1' m1' l' rs2' m2', s1' = State rs1' m1' l' /\
    step nb (Genv.globalenv se prog) (State rs2 m2 l) t (State rs2' m2' l') /\
    (forall r, Val.lessdef (rs1' r) (rs2' r)) /\ Mem.extends m1' m2'.
Proof.
  intros ST RS ME.
  destruct (step_extends _ _ _ _ _ _ ST _ _ _ _ _ ME eq_refl RS) as (rs1' & m1' & l' & rs2' & m2' & ME' & -> & ST' & RS' & _).
  exists rs1', m1', l', rs2', m2'. auto.
Qed.

Theorem Asm_ext_selfsim prog :
  GS.forward_simulation (asm_ext) (Asm.semantics prog) (Asm.semantics prog).
Proof.
  constructor.
  eapply GS.Forward_simulation.
  + reflexivity.
  + intros se1 se2 w Hse Hse1. cbn -[semantics] in *.
    (* set (ms := fun wp (s1 s2: sup * state) =>
          fst s1 = fst s2 /\ match_states w wp (snd s1) (snd s2)). *)
  eapply GS.forward_simulation_step; subst.
  - intros. CKLR.uncklr. destruct q1, q2. inv H. simpl. destruct H1.
    simpl in H0. generalize (H0 PC). intro.
    apply val_inject_id in H2. inv H2. reflexivity. congruence.
  - apply initial_correct'.
  - intros. destruct s1 as [sup1 s1]. destruct H0. inv H. 
    exploit final_correct; eauto. constructor.
  - intros. destruct w. inv H. simpl in H0. exploit external_correct; eauto.
    intros (wA & q2 & A & B & C & D & E).
    exists wA, q2. split. eauto. split. eauto. split. eauto. split. eauto.
    intros. destruct s1'. destruct H2. exploit E; eauto.
    intros (st2' & F & G). exists (s, st2'). split. econstructor. eauto. eauto.
    econstructor; eauto.
  - simpl. intros. destruct s1 as [sup1 s1]. destruct s1' as [sup1' s1'].
    inv H. destruct s2 as [sup2 s2]. inv H0. destruct w.
    exploit step_correct; simpl; eauto. simpl. eauto. simpl.
    intros (s2' & A & B). exists (Mem.support m1, s2').
    repeat apply conj; eauto. constructor; eauto.
  + auto using well_founded_ltof.
Qed.

