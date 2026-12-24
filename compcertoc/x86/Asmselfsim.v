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
  
(*
Lemma ros_address_lessdef:
  forall ros rs rs',
  regset_lessdef rs rs' ->
  Val.lessdef (ros_address ge ros rs) (ros_address ge ros rs').
Proof.
  intros. unfold ros_address, Genv.find_funct. destruct ros; auto.
Qed.
 *)

Lemma find_funct_lessdef: forall vf vf' fd,
    Genv.find_funct ge vf = Some fd ->
    Val.lessdef vf vf' ->
    Genv.find_funct ge vf' = Some fd.
Proof.
  intros. unfold Genv.find_funct in *. inv H0; simpl in *; try congruence.
Qed.
(*
Lemma regs_lessdef_init_regs:
  forall params vl vl',
  Val.lessdef_list vl vl' ->
  regs_lessdef (init_regs vl params) (init_regs vl' params).
Proof.
  induction params; intros.
  simpl. red; intros. rewrite Regmap.gi. constructor.
  simpl. inv H.   red; intros. rewrite Regmap.gi. constructor.
  apply set_reg_lessdef. auto. auto.
Qed.
 *)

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
  
Lemma regset_lessdef_nextinstr_nf : forall rs1 rs2,
    regset_lessdef rs1 rs2 ->
    regset_lessdef (nextinstr_nf rs1) (nextinstr_nf rs2).
Proof.
  intros. unfold nextinstr_nf.
  eapply regset_lessdef_nextinstr; eauto.
  eapply regset_lessdef_undef_regs; eauto.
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

Lemma regset_lessdef_compare_ints : forall rs1 rs2 m1 m2 v1 v2 v11 v22,
    Mem.extends m1 m2 ->
    Val.lessdef v1 v2 ->
    Val.lessdef v11 v22 ->
    regset_lessdef rs1 rs2 ->
    regset_lessdef (compare_ints v1 v11 rs1 m1) (compare_ints v2 v22 rs2 m2).
Proof.
  intros. unfold compare_ints. destruct v1; destruct v2; inv H0;
    destruct v11; destruct v22; inv H1; try repeat eapply regset_lessdef_set; eauto.
Qed.

Lemma regset_lessdef_compare_longs : forall rs1 rs2 m1 m2 v1 v2 v11 v22,
    Mem.extends m1 m2 ->
    Val.lessdef v1 v2 ->
    Val.lessdef v11 v22 ->
    regset_lessdef rs1 rs2 ->
    regset_lessdef (compare_longs v1 v11 rs1 m1) (compare_longs v2 v22 rs2 m2).
Proof.
   intros. unfold compare_longs. destruct v1; destruct v2; inv H0;
     destruct v11; destruct v22; inv H1; try repeat eapply regset_lessdef_set; eauto.
   - apply val_inject_id. rstep.
     exploit (val_cmplu_inject ext (extw m1 m2 H)). 4: eauto.
     all: simpl; eauto. constructor. constructor. apply val_inject_id. constructor.
   - apply val_inject_id. rstep.
     exploit (val_cmplu_inject ext (extw m1 m2 H)). 4: eauto.
     all: simpl; eauto. constructor. constructor. apply val_inject_id. constructor.
   - apply val_inject_id. rstep.
     exploit (val_cmplu_inject ext (extw m1 m2 H)). 4: eauto.
     all: simpl; eauto. constructor. constructor. apply val_inject_id. constructor.
   - apply val_inject_id. rstep.
     exploit (val_cmplu_inject ext (extw m1 m2 H)). 4: eauto.
     all: simpl; eauto. constructor. constructor. apply val_inject_id. constructor.
   - apply val_inject_id. rstep.
     exploit (val_cmplu_inject ext (extw m1 m2 H)). 4: eauto.
     all: simpl; eauto; try constructor; try apply val_inject_id; eauto. constructor.
   - apply val_inject_id. rstep.
     exploit (val_cmplu_inject ext (extw m1 m2 H)). 4: eauto.
     all: simpl; eauto; try constructor; try apply val_inject_id; eauto. constructor.
Qed.

Lemma regset_lessdef_undef_regs1 : forall l rs1 rs2,
    regset_lessdef rs1 rs2 ->
    regset_lessdef (undef_regs l rs1) rs2.
Proof.
  induction l; intros; eauto.
  eapply IHl.
  simpl. red. intros. destruct (Pregmap.elt_eq r a).
  subst. rewrite Pregmap.gss. constructor.
  rewrite Pregmap.gso; eauto.
Qed.

Lemma undef_regs_undef : forall l rs r,
    rs r = Vundef ->
    undef_regs l rs r = Vundef.
Proof.
  induction l; intros; simpl; eauto.
  - destruct (Pregmap.elt_eq a r). subst.
    rewrite IHl. reflexivity. rewrite Pregmap.gss. reflexivity.
    apply IHl. rewrite Pregmap.gso. eauto. eauto.
Qed.

Lemma regset_lessdef_undef_regs2 : forall l rs1 rs2 r v,
      regset_lessdef (undef_regs l rs1) rs2 ->
      In r l ->
      regset_lessdef (undef_regs l rs1) (rs2 # r <- v).
Proof.
  induction l; intros.
  - inv H0.
  - inv H0. simpl in H. red. intros.
    simpl. destruct (Pregmap.elt_eq r r0).
    subst. rewrite !Pregmap.gss.
    erewrite undef_regs_undef; eauto. rewrite Pregmap.gss. eauto.
    rewrite Pregmap.gso. eauto. eauto.
    eapply IHl; eauto.
Qed.

Lemma regset_lessdef_compare_floats : forall rs1 rs2 v1 v2 v11 v22,
    regset_lessdef rs1 rs2 ->
    Val.lessdef v1 v2 ->
    Val.lessdef v11 v22 ->
    regset_lessdef (compare_floats v1 v11 rs1) (compare_floats v2 v22 rs2).
Proof.
  intros. unfold compare_floats.
  destruct v1; destruct v2; inv H0;
    destruct v11; destruct v22; inv H1;
    try eapply regset_lessdef_undef_regs; eauto.
  - repeat eapply regset_lessdef_undef_regs2; eauto.
    eapply regset_lessdef_undef_regs1; eauto. all: firstorder.
  - repeat eapply regset_lessdef_undef_regs2; eauto.
    eapply regset_lessdef_undef_regs1; eauto. all: firstorder.
  - repeat eapply regset_lessdef_undef_regs2; eauto.
    eapply regset_lessdef_undef_regs1; eauto. all: firstorder.
  - repeat eapply regset_lessdef_set; eauto.
Qed.

Lemma regset_lessdef_compare_floats32 : forall rs1 rs2 v1 v2 v11 v22,
    regset_lessdef rs1 rs2 ->
       Val.lessdef v1 v2 ->
    Val.lessdef v11 v22 ->
    regset_lessdef (compare_floats32 v1 v11 rs1) (compare_floats32 v2 v22 rs2).
Proof.
  intros. unfold compare_floats32.
  destruct v1; destruct v2; inv H0;
    destruct v11; destruct v22; inv H1;
    try eapply regset_lessdef_undef_regs; eauto.
  - repeat eapply regset_lessdef_undef_regs2; eauto.
    eapply regset_lessdef_undef_regs1; eauto. all: firstorder.
  - repeat eapply regset_lessdef_undef_regs2; eauto.
    eapply regset_lessdef_undef_regs1; eauto. all: firstorder.
  - repeat eapply regset_lessdef_undef_regs2; eauto.
    eapply regset_lessdef_undef_regs1; eauto. all: firstorder.
  - repeat eapply regset_lessdef_set; eauto.
Qed.

Local Hint Resolve Val.zero_ext_lessdef Val.sign_ext_lessdef Val.loword_lessdef
  Val.singleoffloat_lessdef
  : val.

Ltac rs_lessdef :=
  match goal with
  | [ |- regset_lessdef (nextinstr_nf _ ) (nextinstr_nf _) ] =>
      eapply regset_lessdef_nextinstr_nf; eauto
  | [ |- regset_lessdef (nextinstr _) (nextinstr _) ] =>
      eapply regset_lessdef_nextinstr; eauto
  | [ |- regset_lessdef (undef_regs _ _) (undef_regs _ _) ] =>
      eapply regset_lessdef_undef_regs; eauto
  | [ |- regset_lessdef (undef_caller_save_regs _) (undef_caller_save_regs _) ] =>
      eapply regset_lessdef_undef_caller_save_regs; eauto
  | [ |- regset_lessdef (_ # _ <- _ ) (_ # _ <- _) ] =>
      eapply regset_lessdef_set; eauto
  | [ |- regset_lessdef (set_pair _ _ _ ) (set_pair _ _ _) ] =>
      eapply regset_lessdef_set_pair; eauto 
  | [ |- regset_lessdef (set_res _ _ _ ) (set_res _ _ _) ] =>
      eapply regset_lessdef_set_res; eauto
  | [ |- regset_lessdef (compare_ints _ _ _ _) (compare_ints _ _ _ _) ] =>
      eapply regset_lessdef_compare_ints; eauto
  | [ |- regset_lessdef (compare_longs _ _ _ _) (compare_longs _ _ _ _) ] =>
      eapply regset_lessdef_compare_longs; eauto
  | [ |- regset_lessdef (compare_floats _ _ _) (compare_floats _ _ _) ] =>
      eapply regset_lessdef_compare_floats; eauto
  | [ |- regset_lessdef (compare_floats32 _ _ _) (compare_floats32 _ _ _) ] =>
      eapply regset_lessdef_compare_floats32; eauto
  | [ |- Val.lessdef _ _ ] =>
      eauto with val
  end.

Ltac rs_lessdefs := repeat rs_lessdef.


(** For exec_load *)


Lemma mull_lessdef :
forall v1 v1' v2 v2' : val,
  Val.lessdef v1 v1' -> Val.lessdef v2 v2' -> Val.lessdef (Val.mull v1 v2) (Val.mull v1' v2').
Proof.
  intros. destruct v1; inv H; destruct v2; inv H0; constructor.
Qed.

Lemma mul_lessdef :
forall v1 v1' v2 v2' : val,
  Val.lessdef v1 v1' -> Val.lessdef v2 v2' -> Val.lessdef (Val.mul v1 v2) (Val.mul v1' v2').
Proof.
  intros. destruct v1; inv H; destruct v2; inv H0; constructor.
Qed.

Lemma eval_addrmode_lessdef : forall rs1 rs2 a se,
    regset_lessdef rs1 rs2 ->
    Val.lessdef (eval_addrmode se a rs1) (eval_addrmode se a rs2).
Proof.
  intros. unfold eval_addrmode.
  replace Archi.ptr64 with true by reflexivity.
  destruct a. simpl. repeat destr; subst;
    repeat eapply Val.addl_lessdef; eauto;
    eapply mull_lessdef; eauto.
Qed.


(** For exec_store *)



Lemma exec_load_trans : forall chunk m1 a rs1 rd m1' rs1' m2 rs2 flag (Hm: Mem.extends m1 m2),
    exec_load se chunk m1 a rs1 rd = Next' rs1' m1' flag ->
    regset_lessdef rs1 rs2 ->
    exists m2' rs2' Hm',
      exec_load se chunk m2 a rs2 rd = Next' rs2' m2' flag /\
        regset_lessdef rs1' rs2' /\
        ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  intros.
  unfold exec_load in *. destr_in H. inv H.
  exploit eval_addrmode_lessdef. eauto. intro.
  exploit Mem.loadv_extends; eauto. intros [v' [Hl Hv]].
  exists m2. eexists. exists Hm. rewrite Hl. split. reflexivity.
  split.
  rs_lessdefs. reflexivity.
Qed.

Lemma exec_store_trans : forall chunk m1 a r rs1 l rs1' m1' flag m2 rs2 (Hm:Mem.extends m1 m2),
    exec_store se chunk m1 a rs1 r l = Next' rs1' m1' flag ->
    regset_lessdef rs1 rs2 ->
    exists m2' rs2' Hm',
      exec_store se chunk m2 a rs2 r l = Next' rs2' m2' flag /\
        regset_lessdef rs1' rs2' /\
        ext_acci (extw m1 m2 Hm) (extw m1' m2' Hm').
Proof.
  intros. unfold exec_store in *. destr_in H. inv H.
  exploit eval_addrmode_lessdef. eauto. intro.
  exploit Mem.storev_extends; eauto. intros [m2' [Hs He]].
  exploit ext_acci_storev. apply Heqo. apply Hs. eauto. intro Hci.
  exists m2'. eexists. exists He. rewrite Hs. split. reflexivity.
  split. rs_lessdefs. eauto.
Qed.

Lemma eval_testcond_lessdef : forall c rs1 rs2,
    regset_lessdef rs1 rs2 ->
    option_le eq (eval_testcond c rs1) (eval_testcond c rs2).
Proof.
  Ltac solve1 :=  erewrite regset_lessdef_int; eauto; constructor; eauto.
  Ltac solve2 := destr; erewrite regset_lessdef_int; try constructor;
      try erewrite regset_lessdef_int; eauto;
    constructor; eauto.
  intros. destruct c; simpl; destr; try constructor; try solve1; try solve2.
  - generalize (H OF). intro HOF. rewrite Heqv in HOF. inv HOF.
    destr; try constructor. solve2.
  - generalize (H OF). intro HOF. rewrite Heqv in HOF. inv HOF.
    destr; try constructor. solve2.
Qed.


        
Lemma step_correct:
  forall s1 t s2, step init_sup ge s1 t s2 ->
  forall wp s1' (MS : match_states wp s1 s1'),
  exists s2', step init_sup ge s1' t s2' /\ match_states wp s2 s2'. 
Proof.
  induction 1; intros; inv MS.
  - (* internal steps *)
    (* only for trivial instrs *)

    Ltac solve_exec_instr1 :=
      eexists; split;
      [econstructor; eauto using regset_lessdef_ptr;
       econstructor; eauto |
        econstructor; eauto; rs_lessdefs ].
    (* general pattern after state existention*)
     Ltac solve_exec_instr :=
      eexists; split;
      [econstructor; eauto using regset_lessdef_ptr;
       try econstructor; eauto |
        econstructor; eauto; try rs_lessdefs ].
     Ltac solve_exec_load :=
      exploit exec_load_trans; eauto;
      intros (m2' & rs2' & Hm' & Hl & Hrs & Haci);
      solve_exec_instr; etransitivity; eauto.
     Ltac solve_exec_store :=
     exploit exec_store_trans; eauto;
      intros (m2' & rs2' & Hm' & Hs & Hrs & Haci);
     solve_exec_instr; etransitivity; eauto.
     Ltac solve_using_rlib := apply val_inject_id; repeat rstep; apply val_inject_id; eauto.     
     destruct i; inv EXEC;
       try solve_exec_instr1;
       try solve_exec_load;
       try solve_exec_store;
       try solve_using_rlib.
    + destruct a; simpl. repeat destr; subst; repeat apply Val.add_lessdef; eauto;
        repeat apply mul_lessdef; eauto.
    + destruct a; simpl. repeat destr; subst; repeat apply Val.addl_lessdef; eauto;
        repeat apply mull_lessdef; eauto.
    + (* division *)
      repeat destr_in H1. solve_exec_instr.
      simpl.
      generalize (RLD RDX). intro Hrdx. rewrite Heqv in Hrdx. inv Hrdx.
      generalize (RLD RAX). intro Hrax. rewrite Heqv0 in Hrax. inv Hrax.
      generalize (RLD r1). intro Hr1. rewrite Heqv1 in Hr1. inv Hr1.
      rewrite Heqo. reflexivity. rs_lessdefs.
    + repeat destr_in H1. solve_exec_instr.
      simpl.
      generalize (RLD RDX). intro Hrdx. rewrite Heqv in Hrdx. inv Hrdx.
      generalize (RLD RAX). intro Hrax. rewrite Heqv0 in Hrax. inv Hrax.
      generalize (RLD r1). intro Hr1. rewrite Heqv1 in Hr1. inv Hr1.
      rewrite Heqo. reflexivity. rs_lessdefs.
    + repeat destr_in H1. solve_exec_instr.
      simpl.
      generalize (RLD RDX). intro Hrdx. rewrite Heqv in Hrdx. inv Hrdx.
      generalize (RLD RAX). intro Hrax. rewrite Heqv0 in Hrax. inv Hrax.
      generalize (RLD r1). intro Hr1. rewrite Heqv1 in Hr1. inv Hr1.
      rewrite Heqo. reflexivity. rs_lessdefs.
    + repeat destr_in H1. solve_exec_instr.
      simpl.
      generalize (RLD RDX). intro Hrdx. rewrite Heqv in Hrdx. inv Hrdx.
      generalize (RLD RAX). intro Hrax. rewrite Heqv0 in Hrax. inv Hrax.
      generalize (RLD r1). intro Hr1. rewrite Heqv1 in Hr1. inv Hr1.
      rewrite Heqo. reflexivity. rs_lessdefs.
    + exploit eval_testcond_lessdef; eauto.
      instantiate (1:= c).
      intro Hcond. inv Hcond. destr; rs_lessdef. constructor.
    + apply val_inject_id. repeat rstep.
      instantiate (2:= ext).
      instantiate (1:= extw m' m'0 Hm).
      red. red. intros. simpl. apply val_inject_id; eauto.
    + unfold goto_label in H1. repeat destr_in H1; subst. inv H.
      solve_exec_instr. simpl. unfold goto_label. rewrite Heqo.
      erewrite regset_lessdef_ptr; eauto. rs_lessdefs.
    + exploit eval_testcond_lessdef; eauto. instantiate (1:=c).
      intro Hcond. inv Hcond. rewrite <- H0 in H1. destr_in H1. unfold goto_label in H1.
      repeat destr_in H1. inv H. solve_exec_instr. simpl. rewrite <- H2. unfold goto_label.
      rewrite Heqo. erewrite regset_lessdef_ptr; eauto. rs_lessdefs.
      inv H1.
      solve_exec_instr. simpl. rewrite <- H2. reflexivity. rs_lessdef.
      rewrite <- H2 in H1. inv H1.
    + exploit eval_testcond_lessdef; eauto. instantiate (1:=c1). intro Hc1.
      exploit eval_testcond_lessdef; eauto. instantiate (1:=c2). intro Hc2.
      inv Hc1; inv Hc2.
      -- rewrite <- H0 in H1. rewrite <- H3 in H1. unfold goto_label in H1.
         repeat destr_in H1; inv H; solve_exec_instr; simpl; unfold goto_label.
         ++ rewrite <- H2. rewrite <- H4. rewrite Heqo. erewrite regset_lessdef_ptr; eauto.
         ++ rs_lessdefs.
         ++ rewrite <- H2. rewrite <- H4. reflexivity.
         ++ rs_lessdef.
         ++ rewrite <- H2. rewrite <- H4. reflexivity.
         ++ rs_lessdef.
      -- rewrite <- H0 in H1. rewrite <- H4 in H1. destr_in H1.
      -- rewrite <- H2 in H1. inv H1.
      -- rewrite <- H2 in H1. inv H1.
    + repeat destr_in H1. unfold goto_label in H2. repeat destr_in H2.
      rewrite Pregmap.gso in Heqv0; try congruence.
      rewrite Pregmap.gso in Heqv0; try congruence. rewrite H in Heqv0. inv Heqv0.
      solve_exec_instr. simpl.
      generalize (RLD r). intro HH. rewrite Heqv in HH. inv HH.
      rewrite Heqo. unfold goto_label. rewrite Heqo0. rewrite !Pregmap.gso; try congruence.
      erewrite regset_lessdef_ptr; eauto. rs_lessdefs.
    + unfold inner_sp in H1. repeat destr_in H1. destr_in Heqo. inv Heqo. solve_exec_instr. simpl.
      unfold inner_sp. erewrite regset_lessdef_ptr; eauto. rs_lessdefs.
    + repeat destr_in H1. exploit Mem.alloc_extends; eauto. reflexivity. reflexivity.
      intros (m'1 & ALLOC & ME1). exploit ext_acci_alloc. apply Heqp. eauto. intro Haci1.
      cbn [Val.offset_ptr] in *.
      assert (SV1: Mem.storev Mptr m0 (Vptr b0 (Ptrofs.add Ptrofs.zero ofs_link)) (rs RSP) = Some m1) by exact Heqo.
      assert (SV2: Mem.storev Mptr m1 (Vptr b0 (Ptrofs.add Ptrofs.zero ofs_ra)) (rs RA) = Some m') by (first [exact Heqo0 | congruence]).
      exploit (Mem.storev_extends Mptr m0 m'1); [exact ME1 | exact SV1 | apply Val.lessdef_refl | apply RLD |].
      intros (m'2 & STORE1 & ME2). exploit ext_acci_storev. apply SV1. apply STORE1. apply Val.lessdef_refl. intro Haci2.
      exploit (Mem.storev_extends Mptr m1 m'2); [exact ME2 | exact SV2 | apply Val.lessdef_refl | apply RLD |].
      intros (m'3 & STORE2 & ME3). exploit ext_acci_storev. apply SV2. apply STORE2. apply Val.lessdef_refl. intro Haci3.
      assert (HACI: ext_acci (extw m m'0 Hm) (extw m' m'3 ME3)).
      etransitivity. eauto. instantiate (1:= ME1). etransitivity. eauto.
      instantiate (1:= ME2). eauto.
      solve_exec_instr. cbn [exec_instr Val.offset_ptr]. rewrite ALLOC. cbn [Val.offset_ptr]. rewrite STORE1, STORE2. reflexivity.
      rs_lessdefs. etransitivity; eauto. etransitivity; eauto.
    + repeat destr_in H1. 
      exploit Mem.loadv_extends. apply Hm. apply Heqo. eauto.
      intros [v' [Hra Vra]].
      exploit Mem.loadv_extends. apply Hm. apply Heqo0. eauto.
      intros [v0' [Hlink Vlink]].
      unfold free' in Heqo1. destr_in Heqo1.
      --
        exploit Mem.free_parallel_extends; eauto. intros (m'1 & Hf & He).
        exploit ext_acci_free. apply Heqo1. eauto. intro Haci.
        solve_exec_instr. simpl. erewrite !regset_lessdef_ptr; eauto.
        rewrite Hra, Hlink. unfold free'. rewrite pred_dec_true; eauto. rewrite Hf.
        reflexivity. rs_lessdefs. instantiate (1:= He).
        etransitivity; eauto. etransitivity; eauto.
      -- inv Heqo1.
        solve_exec_instr. simpl. erewrite !regset_lessdef_ptr; eauto.
        rewrite Hra, Hlink. unfold free'. rewrite pred_dec_false; eauto.
        rs_lessdefs.
    + generalize (RLD rd) (RLD r2). intros H1 H2.
      destruct (rs rd); inv H1; destruct (rs r2); inv H2; constructor.
    + generalize (RLD rd) (RLD r2). intros H1 H2.
      destruct (rs rd); inv H1; destruct (rs r2); inv H2; constructor.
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
  set (w := extw m1 m2 ME).
  assert (NB: init_nb_match ext w nb nb).
  { intros v1 v2 V. unfold inner_sp. apply val_inject_id in V. inv V; [destruct v2; constructor; reflexivity | constructor]. }
  assert (RI: regset_inject ext w rs1 rs2) by (intros r; apply val_inject_id; apply RS).
  inv ST; match goal with P: rs1 PC = _ |- _ => pose proof (regset_lessdef_ptr _ _ _ _ _ RS P) as PC2 end.
  - (* an instruction *)
    assert (RI': regset_inject' ext w rs1 rs2).
    { intros r. split; [intros _; exact (RI r)|]. intros ->. match goal with P: rs1 PC = _ |- _ => rewrite P end. rewrite PC2. constructor. reflexivity. }
    pose proof (exec_instr_match ext w nb nb NB (Genv.globalenv se prog) (Genv.globalenv se prog) (Genv.match_stbls_id _) f i rs1 rs2 RI' m1 m2 (ext_match_mem_intro _ _ ME)) as (w' & _ & OM).
    rewrite EXEC in OM. inversion OM as [x y RS' u v MM' l1 l2 EQ|]; subst. inv MM'.
    eexists _, _, _, _, _. split; [reflexivity|]. split; [eapply exec_step_internal; eauto; symmetry; eassumption|].
    split; [intros r; apply val_inject_id; exact (RS' r) | assumption].
  - (* a builtin *)
    exploit (eval_builtin_args_rel ext w); [exact (Genv.match_stbls_id _) | exact RI | exact (RI RSP) | exact (ext_match_mem_intro _ _ ME) | eassumption |].
    intros (vargs' & EV2 & VL). apply val_inject_list_lessdef in VL.
    exploit external_call_mem_extends; [eassumption | exact ME | exact VL |]. intros (res' & m3 & CALL2 & V & ME2 & _ & _).
    eexists _, _, _, _, _. split; [reflexivity|]. split; [eapply exec_step_builtin; eauto|]. split; [|exact ME2].
    intros r. apply val_inject_id. refine (_ r : Val.inject (mi ext w) _ _).
    apply nextinstr_nf_inject. apply set_res_inject; [apply val_inject_id; exact V | apply undef_regs_inject; exact RI].
  - (* a runtime function *)
    exploit (extcall_arguments_inject ext w); [exact RI | exact (ext_match_mem_intro _ _ ME) | eassumption |].
    intros (vargs' & EV2 & VL). apply val_inject_list_lessdef in VL.
    exploit external_call_mem_extends; [eassumption | exact ME | exact VL |]. intros (res' & m3 & CALL2 & V & ME2 & _ & _).
    assert (SP2: rs2 RSP = rs1 RSP).
    { pose proof (RS RSP) as X. unfold inner_sp in ISP. destruct (rs1 RSP); try discriminate. inv X. auto. }
    eexists _, _, _, _, _. split; [reflexivity|]. split; [eapply exec_step_external; eauto; rewrite SP2; exact ISP|]. split; [|exact ME2].
    intros r. apply val_inject_id. refine (_ r : Val.inject (mi ext w) _ _).
    apply set_inject; [exact (RI RA)|]. apply set_pair_inject; [apply val_inject_id; exact V | apply under_caller_save_regs_inject; exact RI].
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

