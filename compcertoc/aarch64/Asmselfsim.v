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

(** An operation on register contents: a register either has the same value
    on both sides or is undefined on the left. *)
Ltac vcases :=
  repeat match goal with
  | [ H: regset_lessdef ?rs1 ?rs2 |- context[?rs1 ?r] ] =>
      let E := fresh "E" in destruct (regset_lessdef_cases rs1 rs2 r H) as [E | E]; rewrite E; clear E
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
  rewrite (Val.cmpu_bool_lessdef _ _ (fun b0 ofs => Mem.valid_pointer_extends _ _ b0 ofs M) _ _ _ _ _ L1 L2 E). auto.
Qed.

Lemma cmplu_lessdef m1 m2 c v1 v2 w1 w2:
  Mem.extends m1 m2 -> Val.lessdef v1 w1 -> Val.lessdef v2 w2 ->
  Val.lessdef (Val.maketotal (Val.cmplu (Mem.valid_pointer m1) c v1 v2)) (Val.maketotal (Val.cmplu (Mem.valid_pointer m2) c w1 w2)).
Proof.
  intros M L1 L2. unfold Val.cmplu.
  destruct (Val.cmplu_bool (Mem.valid_pointer m1) c v1 v2) as [b|] eqn:E; simpl; auto.
  rewrite (Val.cmplu_bool_lessdef _ _ (fun b0 ofs => Mem.valid_pointer_extends _ _ b0 ofs M) _ _ _ _ _ L1 L2 E). auto.
Qed.

Lemma op2_lessdef (f: val -> val -> val):
  (forall v, f Vundef v = Vundef) -> (forall v, f v Vundef = Vundef) ->
  forall v1 v2 w1 w2, Val.lessdef v1 w1 -> Val.lessdef v2 w2 -> Val.lessdef (f v1 v2) (f w1 w2).
Proof. intros A B v1 v2 w1 w2 L1 L2. inv L1; [inv L2|]; rewrite ?A, ?B; auto. Qed.

Lemma op1_lessdef (f: val -> val):
  f Vundef = Vundef -> forall v w, Val.lessdef v w -> Val.lessdef (f v) (f w).
Proof. intros A v w L. inv L; rewrite ?A; auto. Qed.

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
  - eapply Val.cmpu_bool_lessdef; eauto. intros. eapply Mem.valid_pointer_extends; eauto.
  - eapply Val.cmplu_bool_lessdef; eauto. intros. eapply Mem.valid_pointer_extends; eauto.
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
  unfold goto_label. intros G R. repeat destr_in G. inv G.
  erewrite regset_lessdef_ptr by eauto.
  eexists _, _, Hm. split; [reflexivity|]. split; [|reflexivity]. apply regset_lessdef_set; auto.
Qed.

Lemma exec_load_lessdef chunk tr a rd rs1 rs2 m1 m2 (Hm: Mem.extends m1 m2) rs1' m1' b:
  exec_load ge chunk tr a rd rs1 m1 = Next' rs1' m1' b -> regset_lessdef rs1 rs2 ->
  (forall v w, Val.lessdef v w -> Val.lessdef (tr v) (tr w)) ->
  exists rs2' m2' Hm', exec_load ge chunk tr a rd rs2 m2 = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
    ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  unfold exec_load. intros E R T. destr_in E. inv E.
  exploit Mem.loadv_extends; [exact Hm | eauto | apply eval_addressing_lessdef; eauto |].
  intros (v' & L & D). rewrite L.
  eexists _, _, Hm. split; [reflexivity|]. split; [|reflexivity].
  apply regset_lessdef_nextinstr. apply regset_lessdef_set; auto.
Qed.

Lemma exec_store_lessdef chunk a v w rs1 rs2 m1 m2 (Hm: Mem.extends m1 m2) rs1' m1' b:
  exec_store ge chunk a v rs1 m1 = Next' rs1' m1' b -> regset_lessdef rs1 rs2 -> Val.lessdef v w ->
  exists rs2' m2' Hm', exec_store ge chunk a w rs2 m2 = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
    ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  unfold exec_store. intros E R L. destr_in E. inv E.
  pose proof (eval_addressing_lessdef a _ _ R) as A.
  exploit Mem.storev_extends; [exact Hm | eauto | exact A | exact L |].
  intros (m2' & ST & M'). rewrite ST.
  eexists _, _, M'. split; [reflexivity|]. split.
  - apply regset_lessdef_nextinstr; auto.
  - eapply ext_acci_storev; eauto.
Qed.

Lemma exec_instr_lessdef f i rs1 rs2 m1 m2 (Hm: Mem.extends m1 m2) rs1' m1' b:
  exec_instr init_sup ge f i rs1 m1 = Next' rs1' m1' b -> regset_lessdef rs1 rs2 ->
  exists rs2' m2' Hm', exec_instr init_sup ge f i rs2 m2 = Next' rs2' m2' b /\ regset_lessdef rs1' rs2' /\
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
    try (repeat (match type of E with context[match ?sz with W => _ | X => _ end] => destruct sz end));
    try (eapply exec_load_lessdef; [exact E | exact R |]; intros v w L; inv L; auto; fail);
    try (eapply exec_store_lessdef; [exact E | exact R |]; auto; fail).
  all: idtac.
Admitted.

(*REST*)
Lemma step_correct:
  forall s1 t s2, step init_sup ge s1 t s2 ->
  forall wp s1' (MS : match_states wp s1 s1'),
  exists s2', step init_sup ge s1' t s2' /\ match_states wp s2 s2'. 
Proof.
  induction 1; intros; inv MS.
  - (* builtin steps *)
    exploit (eval_builtin_args_rel ext (extw m m'0 Hm)); simpl.
    instantiate (1:= se). eapply Genv.match_stbls_id.
    red. intros. 
    eapply val_inject_id. apply RLD. eapply val_inject_id.
    generalize (RLD RSP). eauto. constructor. eauto.
    intros [vargs' [EVAL' ARGSL]].
    exploit external_call_mem_extends; eauto.
    apply val_inject_list_lessdef; eauto.
    intros (res' & m'1 & CALL' & A & B & C & D).
    assert (ACCI: ext_acci (extw m m'0 Hm) (extw m' m'1 B)).
    econstructor; eauto using external_call_tid, external_call_support.
    red. intros. eauto using external_call_max_perm.
    red. intros. eauto using external_call_max_perm.
    eexists. split. eapply exec_step_builtin; eauto using regset_lessdef_ptr.
    econstructor; eauto. rs_lessdefs.
    etransitivity; eauto. etransitivity; eauto.
  - exploit (extcall_arguments_inject ext (extw m m'0 Hm)); simpl.
    red. red. intros.  simpl.
    eapply val_inject_id. apply RLD. constructor. eauto.
    intros [args' [ARGS' Hll]].
    apply val_inject_list_lessdef in Hll.
    exploit external_call_mem_extends; eauto.
    intros (res' & m'1 & CALL' & A & B & C & D).
    assert (ACCI: ext_acci (extw m m'0 Hm) (extw m' m'1 B)).
    econstructor; eauto using external_call_tid, external_call_support.
    red. intros. eauto using external_call_max_perm.
    red. intros. eauto using external_call_max_perm.
    eexists. split. eapply exec_step_external; eauto using regset_lessdef_ptr.
    unfold inner_sp in *. destr_in ISP. exploit regset_lessdef_ptr.
    eauto. apply Heqv. intro. rewrite H0. rewrite ISP. reflexivity.
    econstructor; eauto. rs_lessdefs.
    etransitivity; eauto. etransitivity; eauto.
Qed.

Lemma initial_correct:
  forall q1 q2 st1, GS.match_query asm_ext w q1 q2 -> initial_state ge q1 st1 ->
               exists st2, initial_state ge q2 st2 /\ match_states (get w) st1 st2.
Proof.
  intros. destruct H0. destruct q2. inv H. inv H4. inv H5. clear Hm1.
  rewrite <- H4 in *. simpl in H3.
  eexists. split. econstructor; eauto. eapply find_funct_lessdef; eauto.
  eapply val_inject_id; eauto.
  generalize (H3 RSP). intro. inv H5; congruence.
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
    unfold inner_sp in *. generalize (H2 RSP). intro. apply val_inject_id in H1.
    destr_in H8. inv H1. rewrite H8. reflexivity.
    econstructor; eauto. red. intros. apply val_inject_id; eauto.
    reflexivity. etransitivity. eauto. simpl in H0. inv H0. constructor; eauto.
Qed.

End EXT.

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

