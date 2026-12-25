(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*         Xavier Leroy, Collège de France and INRIA Paris             *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

(** Correctness proof for RISC-V code generation, as an open simulation.
    Follows x86/AsmgenproofC.v; the lemmas about RISC-V code are those of
    Asmgenproof1.v. *)

Require Import Coqlib Errors.
Require Import Integers Floats AST Linking.
Require Import Values Memory Events Globalenvs Smallstep.
Require Import Op Locations Mach Conventions Asm.
Require Import Asmgen Asmgenproof0 Asmgenproof1.
Require Export Asmgenproof.
Require Import LanguageInterface CKLR Extends.
Require Import CallconvBig Ext.

Definition match_prog (p: Mach.program) (tp: Asm.program) :=
  match_program (fun _ f tf => Asmgen.transf_fundef f = OK tf) eq p tp.

Lemma transf_program_match:
  forall p tp, transf_program p = OK tp -> match_prog p tp.
Proof.
  intros. eapply match_transform_partial_program; eauto.
Qed.

Section PRESERVATION.

Variable prog: Mach.program.
Variable tprog: Asm.program.
Hypothesis TRANSF: match_prog prog tprog.

Variable w: ext_world.

Variable se: Genv.symtbl.
Let ge := Genv.globalenv se prog.
Let tge := Genv.globalenv se tprog.

Lemma functions_translated:
  forall vf f,
  Genv.find_funct ge vf = Some f ->
  exists b tf,
  Genv.find_funct_ptr tge b = Some tf /\ Asmgen.transf_fundef f = OK tf /\ vf = Vptr b Ptrofs.zero.
Proof.
  intros.
  destruct vf; try discriminate. simpl in H. destruct Ptrofs.eq_dec; try discriminate; subst.
  edestruct @Genv.find_funct_transf_partial_id with (v := Vptr b Ptrofs.zero) as (? & ? & ?); eauto.
  - cbn. destruct Ptrofs.eq_dec; eauto. congruence.
  - cbn in *. destruct Ptrofs.eq_dec; try discriminate. eauto.
Qed.

Lemma functions_transl:
  forall fb f tf,
  Genv.find_funct_ptr ge fb = Some (Internal f) ->
  transf_function f = OK tf ->
  Genv.find_funct_ptr tge fb = Some (Internal tf).
Proof.
  intros. exploit (functions_translated (Vptr fb Ptrofs.zero)); eauto.
  intros [tf' [A [B [C D]]]]. inv D.
  monadInv C. rewrite H0 in EQ; inv EQ; auto.
Qed.

Section WITH_WORLD.
Variable init_rs: regset.
Variable init_sup: sup.

Lemma exec_straight_exec:
  forall fb f c ep tf tc c' rs m rs' m',
  transl_code_at_pc ge (rs PC) fb f c ep tf tc ->
  exec_straight init_sup tge tf tc rs m c' rs' m' ->
  plus (step init_sup) tge (State rs m true) E0 (State rs' m' true).
Proof.
  intros. inv H.
  eapply exec_straight_steps_1; eauto.
  eapply transf_function_no_overflow; eauto.
  eapply functions_transl; eauto.
Qed.

Lemma exec_straight_at:
  forall fb f c ep tf tc c' ep' tc' rs m rs' m',
  transl_code_at_pc ge (rs PC) fb f c ep tf tc ->
  transl_code f c' ep' = OK tc' ->
  exec_straight init_sup tge tf tc rs m tc' rs' m' ->
  transl_code_at_pc ge (rs' PC) fb f c' ep' tf tc'.
Proof.
  intros. inv H.
  exploit exec_straight_steps_2; eauto.
  eapply transf_function_no_overflow; eauto.
  eapply functions_transl; eauto.
  intros [ofs' [PC' CT']].
  rewrite PC'. constructor; auto.
Qed.

(** * Proof of semantic preservation *)

(** Semantic preservation is proved using simulation diagrams
  of the following form.
<<
           st1 --------------- st2
            |                   |
           t|                  *|t
            |                   |
            v                   v
           st1'--------------- st2'
>>
  The invariant is the [match_states] predicate below, which includes:
- The PPC code pointed by the PC register is the translation of
  the current Mach code sequence.
- Mach register values and PPC register values agree.
*)

Inductive match_states: ext_world -> Mach.state -> Asm.state -> Prop :=
  | match_states_intro:
      forall s fb sp c ep ms m m' rs f tf tc wp Hm
        (STACKS: match_stack ge init_rs init_sup (Mem.support m') s)
        (SPVB: valid_blockv (Mem.support m') sp)
        (SPLT: inner_sp init_sup sp = Some true)
        (FIND: Genv.find_funct_ptr ge fb = Some (Internal f))
        (ACI: ext_acci wp (extw m m' Hm))
        (ACE: ext_acce w (extw m m' Hm))
        (AT: transl_code_at_pc ge (rs PC) fb f c ep tf tc)
        (AG: agree ms sp rs)
        (DXP: ep = true -> rs#X30 = parent_sp s),
      match_states wp (Mach.State s (Vptr fb Ptrofs.zero) sp c ms m)
                   (Asm.State rs m' true)
  | match_states_call:
      forall s vf ms m m' rs wp Hm
        (STACKS: match_stack ge init_rs init_sup (Mem.support m') s)
        (ACI: ext_acci wp (extw m m' Hm))
        (ACE: ext_acce w (extw m m' Hm))
        (AG: agree ms (parent_sp s) rs)
        (ATPC: Val.lessdef vf (rs PC))
        (ATLR: rs RA = parent_ra s),
      match_states wp (Mach.Callstate s vf ms m)
                   (Asm.State rs m' true)
  | match_states_return:
      forall s ms m m' rs live wp Hm
        (STACKS: match_stack ge init_rs init_sup (Mem.support m') s)
        (ACI: ext_acci wp (extw m m' Hm))
        (ACE: ext_acce w (extw m m' Hm))
        (AG: agree ms (parent_sp s) rs)
        (ATPC: rs PC = parent_ra s)
        (LIVE: inner_sp init_sup rs#SP = Some live),
      match_states wp (Mach.Returnstate s ms m)
                   (Asm.State rs m' live).

Lemma exec_straight_support tf c rs m k rs' m':
  exec_straight init_sup tge tf c rs m k rs' m' ->
  valid_blockv (Mem.support m) init_rs#SP ->
  valid_blockv (Mem.support m') init_rs#SP.
Proof.
  induction 1; eauto using valid_blockv_support, exec_instr_support.
Qed.

Lemma exec_straight_steps:
  forall s fb f rs1 i c ep tf tc m1' m2 m2' sp ms2 Hm wp,
  match_stack ge init_rs init_sup (Mem.support m2') s ->
  ext_acci wp (extw m2 m2' Hm) ->
  ext_acce w (extw m2 m2' Hm) ->
  Genv.find_funct_ptr ge fb = Some (Internal f) ->
  transl_code_at_pc ge (rs1 PC) fb f (i :: c) ep tf tc ->
  inner_sp init_sup sp = Some true ->
  valid_blockv (Mem.support m2') sp ->
  (forall k c (TR: transl_instr f i ep k = OK c),
   exists rs2,
       exec_straight init_sup tge tf c rs1 m1' k rs2 m2'
    /\ agree ms2 sp rs2
    /\ (it1_is_parent ep i = true -> rs2#X30 = parent_sp s)) ->
  exists st',
  plus (step init_sup) tge (State rs1 m1' true) E0 st' /\
  match_states wp (Mach.State s (Vptr fb Ptrofs.zero) sp c ms2 m2) st'.
Proof.
  intros. inversion H3. subst. monadInv H10.
  exploit H6; eauto. intros [rs2 [A [B C]]].
  exists (State rs2 m2' true); split.
  eapply exec_straight_exec; eauto.
  econstructor; eauto.
  eapply exec_straight_at; eauto.
Qed.

Lemma exec_straight_steps_goto:
  forall s fb f rs1 i c ep tf tc m1' m2 m2' sp ms2 lbl c' wp Hm,
  match_stack ge init_rs init_sup (Mem.support m2') s ->
  ext_acci wp (extw m2 m2' Hm) ->
  ext_acce w (extw m2 m2' Hm) ->
  Genv.find_funct_ptr ge fb = Some (Internal f) ->
  Mach.find_label lbl f.(Mach.fn_code) = Some c' ->
  transl_code_at_pc ge (rs1 PC) fb f (i :: c) ep tf tc ->
  it1_is_parent ep i = false ->
  inner_sp init_sup sp = Some true ->
  valid_blockv (Mem.support m2') sp ->
  (forall k c (TR: transl_instr f i ep k = OK c),
   exists jmp, exists k', exists rs2,
       exec_straight init_sup tge tf c rs1 m1' (jmp :: k') rs2 m2'
    /\ agree ms2 sp rs2
    /\ exec_instr init_sup tge tf jmp rs2 m2' = goto_label tf lbl rs2 m2') ->
  exists st',
  plus (step init_sup) tge (State rs1 m1' true) E0 st' /\
  match_states wp (Mach.State s (Vptr fb Ptrofs.zero) sp c' ms2 m2) st'.
Proof.
  intros. inversion H4. subst. monadInv H12.
  exploit H8; eauto. intros [jmp [k' [rs2 [A [B C]]]]].
  generalize (functions_transl _ _ _ H10 H11); intro FN.
  generalize (transf_function_no_overflow _ _ H11); intro NOOV.
  exploit exec_straight_steps_2; eauto.
  intros [ofs' [PC2 CT2]].
  exploit find_label_goto_label; eauto.
  intros [tc' [rs3 [GOTO [AT' OTH]]]].
  exists (State rs3 m2' true); split.
  eapply plus_right'.
  eapply exec_straight_steps_1; eauto.
  econstructor; eauto.
  eapply find_instr_tail. eauto.
  rewrite C. eexact GOTO.
  traceEq.
  econstructor; eauto.
  - apply agree_exten with rs2; auto with asmgen.
  - congruence.
Qed.

Lemma exec_straight_opt_steps_goto:
  forall s fb f rs1 i c ep tf tc m1' m2 m2' sp ms2 lbl c' wp Hm,
  match_stack ge init_rs init_sup (Mem.support m2') s ->
  ext_acci wp (extw m2 m2' Hm) ->
  ext_acce w (extw m2 m2' Hm) ->
  Genv.find_funct_ptr ge fb = Some (Internal f) ->
  Mach.find_label lbl f.(Mach.fn_code) = Some c' ->
  transl_code_at_pc ge (rs1 PC) fb f (i :: c) ep tf tc ->
  it1_is_parent ep i = false ->
  inner_sp init_sup sp = Some true ->
  valid_blockv (Mem.support m2') sp ->
  (forall k c (TR: transl_instr f i ep k = OK c),
   exists jmp, exists k', exists rs2,
       exec_straight_opt init_sup tge tf c rs1 m1' (jmp :: k') rs2 m2'
    /\ agree ms2 sp rs2
    /\ exec_instr init_sup tge tf jmp rs2 m2' = goto_label tf lbl rs2 m2') ->
  exists st',
  plus (step init_sup) tge (State rs1 m1' true) E0 st' /\
  match_states wp (Mach.State s (Vptr fb Ptrofs.zero) sp c' ms2 m2) st'.
Proof.
  intros. inversion H4. subst. monadInv H12.
  exploit H8; eauto. intros [jmp [k' [rs2 [A [B C]]]]].
  generalize (functions_transl _ _ _ H10 H11); intro FN.
  generalize (transf_function_no_overflow _ _ H11); intro NOOV.
  inv A.
- exploit find_label_goto_label; eauto.
  intros [tc' [rs3 [GOTO [AT' OTH]]]].
  exists (State rs3 m2' true); split.
  apply plus_one. econstructor; eauto.
  eapply find_instr_tail. eauto.
  rewrite C. eexact GOTO.
  econstructor; eauto.
  + apply agree_exten with rs2; auto with asmgen.
  + congruence.
- exploit exec_straight_steps_2; eauto.
  intros [ofs' [PC2 CT2]].
  exploit find_label_goto_label; eauto.
  intros [tc' [rs3 [GOTO [AT' OTH]]]].
  exists (State rs3 m2' true); split.
  eapply plus_right'.
  eapply exec_straight_steps_1; eauto.
  econstructor; eauto.
  eapply find_instr_tail. eauto.
  rewrite C. eexact GOTO.
  traceEq.
  econstructor; eauto.
  + apply agree_exten with rs2; auto with asmgen.
  + congruence.
Qed.

Lemma alloc_sp_fresh m lo hi m' stk ofs:
  Mem.sup_include init_sup (Mem.support m) ->
  Mem.alloc m lo hi = (m', stk) ->
  inner_sp init_sup (Vptr stk ofs) = Some true.
Proof.
  intros Hm Hstk.
  apply Mem.alloc_result in Hstk. cbn. subst.
  destruct Mem.sup_dec; auto. exfalso. eapply freshness; eauto.
Qed.

(** We need to show that, in the simulation diagram, we cannot
  take infinitely many Mach transitions that correspond to zero
  transitions on the PPC side.  Actually, all Mach transitions
  correspond to at least one Asm transition, except the
  transition from [Mach.Returnstate] to [Mach.State].
  So, the following integer measure will suffice to rule out
  the unwanted behaviour. *)

Definition measure (s: Mach.state) : nat :=
  match s with
  | Mach.State _ _ _ _ _ _ => 0%nat
  | Mach.Callstate _ _ _ _ => 0%nat
  | Mach.Returnstate _ _ _ => 1%nat
  end.

Lemma support_storev chunk m ptr v m':
  Mem.storev chunk m ptr v = Some m' ->
  Mem.support m' = Mem.support m.
Proof.
  intros H. symmetry. eapply Mem.support_storev; eauto.
Qed.

Remark preg_of_not_X30: forall r, negb (mreg_eq r R30) = true -> IR X30 <> preg_of r.
Proof.
  intros. change (IR X30) with (preg_of R30). red; intros.
  exploit preg_of_injective; eauto. intros; subst r; discriminate.
Qed.

Lemma sp_val': forall ms sp rs, agree ms sp rs -> sp = rs SP.
Proof.
  intros. eapply sp_val; eauto.
Qed.

Lemma ext_acci_free' m tm stk ofs sz m' tm' Hm Hm':
  Mem.free m stk ofs (ofs + sz) = Some m' ->
  free' tm stk ofs (ofs + sz) = Some tm' ->
  ext_acci (extw m tm Hm) (extw m' tm' Hm').
Proof.
  unfold free'. intros F F'. destruct zlt.
  - eapply ext_acci_free; eauto.
  - inv F'. econstructor; eauto; try (red; intros; congruence);
      try (erewrite <- Mem.support_free; eauto).
    + red. intros. eauto with mem.
    + red. intros. intro.
      match goal with P: Mem.perm m _ _ _ _ |- _ =>
        eapply Mem.perm_free_inv in P; eauto; destruct P as [[-> P]|]; [extlia | congruence] end.
Qed.

Lemma support_free' m b lo hi m':
  free' m b lo hi = Some m' -> Mem.support m' = Mem.support m.
Proof.
  unfold free'. destruct zlt; intros F.
  - eapply Mem.support_free; eauto.
  - congruence.
Qed.

(** This is the simulation diagram.  We prove it by case analysis on the Mach transition. *)

Theorem step_simulation:
  forall S1 t S2, Mach.step return_address_offset ge S1 t S2 ->
  forall wp S1' (MS: match_states wp S1 S1'),
  (exists S2', plus (step init_sup) tge S1' t S2' /\ match_states wp S2 S2')
  \/ (measure S2 < measure S1 /\ t = E0 /\ match_states wp S2 S1')%nat.
Proof.
  induction 1; intros; inv MS.

- (* Mlabel *)
  left; eapply exec_straight_steps; eauto; intros.
  monadInv TR. econstructor; split. apply exec_straight_one. simpl; eauto. auto.
  split. apply agree_nextinstr; auto. simpl; congruence.

- (* Mgetstack *)
  unfold load_stack in H.
  exploit Mem.loadv_extends; eauto. intros [v' [A B]].
  rewrite (sp_val _ _ _ AG) in A.
  left; eapply exec_straight_steps; eauto. intros. simpl in TR.
  exploit loadind_correct; eauto with asmgen. intros [rs' [P [Q R]]].
  exists rs'; split. eauto.
  split. eapply agree_set_mreg; eauto with asmgen. congruence.
  simpl; congruence.

- (* Msetstack *)
  unfold store_stack in H.
  assert (Val.lessdef (rs src) (rs0 (preg_of src))) by (eapply preg_val; eauto).
  exploit Mem.storev_extends; eauto. intros [m2' [A B]].
  erewrite <- support_storev in STACKS, SPVB; eauto.
  exploit ext_acci_storev. apply H. eauto. eauto. intro ACCI.
  left; eapply exec_straight_steps; eauto.
  instantiate (1:= B). etransitivity; eauto. etransitivity; eauto.
  rewrite (sp_val _ _ _ AG) in A. intros. simpl in TR.
  exploit storeind_correct; eauto with asmgen. intros [rs' [P Q]].
  exists rs'; split. eauto.
  split. eapply agree_undef_regs; eauto with asmgen.
  simpl; intros. rewrite Q; auto with asmgen.

- (* Mgetparam *)
  cbn in H. destruct Ptrofs.eq_dec as [_|]; try congruence.
  assert (f0 = f) by congruence; subst f0.
  unfold load_stack in *.
  exploit Mem.loadv_extends. eauto. eexact H0. auto.
  intros [parent' [A B]]. rewrite (sp_val' _ _ _ AG) in A.
  exploit lessdef_parent_sp; eauto. clear B; intros B; subst parent'.
  exploit Mem.loadv_extends. eauto. eexact H1. auto.
  intros [v' [C D]].
Opaque loadind.
  left; eapply exec_straight_steps; eauto; intros. monadInv TR.
  destruct ep.
(* X30 contains parent *)
  exploit loadind_correct. eexact EQ.
  instantiate (2 := rs0). simpl; rewrite DXP; eauto. simpl; congruence.
  intros [rs1 [P [Q R]]].
  exists rs1; split. eauto.
  split. eapply agree_set_mreg. eapply agree_set_mreg; eauto. congruence. auto with asmgen.
  simpl; intros. rewrite R; auto with asmgen.
  apply preg_of_not_X30; auto.
(* X30 does not contain parent *)
  rewrite chunk_of_Tptr in A.
  exploit loadind_ptr_correct. eexact A. congruence. intros [rs1 [P [Q R]]].
  exploit loadind_correct. eexact EQ. instantiate (2 := rs1). simpl; rewrite Q. eauto. simpl; congruence.
  intros [rs2 [S [T U]]].
  exists rs2; split. eapply exec_straight_trans; eauto.
  split. eapply agree_set_mreg. eapply agree_set_mreg. eauto. eauto.
  instantiate (1 := rs1#X30 <- (rs2#X30)). intros.
  rewrite Pregmap.gso; auto with asmgen.
  congruence.
  intros. unfold Pregmap.set. destruct (PregEq.eq r' X30). congruence. auto with asmgen.
  simpl; intros. rewrite U; auto with asmgen.
  apply preg_of_not_X30; auto.

- (* Mop *)
  exploit eval_operation_lessdef. eapply preg_vals; eauto. eauto. eexact H.
  intros [v' [A B]]. rewrite (sp_val _ _ _ AG) in A.
  left; eapply exec_straight_steps; eauto; intros. simpl in TR.
  exploit transl_op_correct; eauto. intros [rs2 [P [Q R]]].
  exists rs2; split. eauto. split.
  apply agree_set_undef_mreg with rs0; auto.
  apply Val.lessdef_trans with v'; auto.
  simpl; intros. InvBooleans.
  rewrite R; auto. apply preg_of_not_X30; auto.
Local Transparent destroyed_by_op.
  destruct op; try exact I; simpl; congruence.

- (* Mload *)
  exploit eval_addressing_lessdef. eapply preg_vals; eauto. eexact H.
  intros [a' [A B]]. rewrite (sp_val _ _ _ AG) in A.
  exploit Mem.loadv_extends; eauto. intros [v' [C D]].
  left; eapply exec_straight_steps; eauto; intros. simpl in TR.
  exploit transl_load_correct; eauto. intros [rs2 [P [Q R]]].
  exists rs2; split. eauto.
  split. eapply agree_set_undef_mreg; eauto. congruence.
  intros; auto with asmgen.
  simpl; congruence.

- (* Mstore *)
  exploit eval_addressing_lessdef. eapply preg_vals; eauto. eexact H.
  intros [a' [A B]]. rewrite (sp_val _ _ _ AG) in A.
  assert (Val.lessdef (rs src) (rs0 (preg_of src))) by (eapply preg_val; eauto).
  exploit Mem.storev_extends; eauto. intros [m2' [C D]].
  erewrite <- support_storev in STACKS, SPVB; eauto.
  exploit ext_acci_storev. apply H0. eauto. eauto. intro ACCI.
  left; eapply exec_straight_steps; eauto.
  instantiate (1:= D). etransitivity; eauto. etransitivity; eauto.
  intros. simpl in TR. exploit transl_store_correct; eauto. intros [rs2 [P Q]].
  exists rs2; split. eauto.
  split. eapply agree_undef_regs; eauto with asmgen.
  simpl; congruence.

- (* Mcall *)
  cbn in H. destruct Ptrofs.eq_dec as [_|]; try congruence.
  assert (f0 = f) by congruence.  subst f0.
  inv AT.
  assert (NOOV: list_length_z tf.(fn_code) <= Ptrofs.max_unsigned).
  { eapply transf_function_no_overflow; eauto. }
  destruct ros as [rf|fid]; simpl in H; monadInv H4.
+ (* Indirect call *)
  generalize (code_tail_next_int _ _ _ _ NOOV H5). intro CT1.
  assert (TCA: transl_code_at_pc ge (Vptr fb (Ptrofs.add ofs Ptrofs.one)) fb f c false tf x).
  { econstructor; eauto. }
  exploit return_address_offset_correct; eauto. intros; subst ra.
  left; econstructor; split.
  apply plus_one. eapply exec_step_internal. Simpl. rewrite <- H1; simpl; eauto.
  eapply functions_transl; eauto. eapply find_instr_tail; eauto.
  simpl. eauto.
  econstructor; eauto.
  econstructor; eauto.
  simpl. rewrite Ptrofs.add_zero_l. eauto.
  simpl. eapply agree_exten; eauto. intros. Simpl.
  simpl. Simpl. rewrite <- (ireg_of_eq rf x0); eauto. eapply agree_mregs; eauto.
  Simpl. cbn. rewrite Ptrofs.add_zero_l. rewrite <- H1. cbn. auto.
+ (* Direct call *)
  generalize (code_tail_next_int _ _ _ _ NOOV H5). intro CT1.
  assert (TCA: transl_code_at_pc ge (Vptr fb (Ptrofs.add ofs Ptrofs.one)) fb f c false tf x).
  { econstructor; eauto. }
  exploit return_address_offset_correct; eauto. intros; subst ra.
  left; econstructor; split.
  apply plus_one. eapply exec_step_internal. eauto.
  eapply functions_transl; eauto. eapply find_instr_tail; eauto.
  reflexivity.
  econstructor; eauto.
  econstructor; eauto.
  simpl. rewrite Ptrofs.add_zero_l. eauto.
  simpl. eapply agree_exten; eauto. intros. Simpl.
  simpl. Simpl.
  Simpl. rewrite <- H1. cbn. rewrite Ptrofs.add_zero_l. auto.

- (* Mtailcall *)
  cbn in H. destruct Ptrofs.eq_dec as [_|]; try congruence.
  assert (f0 = f) by congruence.  subst f0.
  inversion AT; subst.
  assert (NOOV: list_length_z tf.(fn_code) <= Ptrofs.max_unsigned).
  { eapply transf_function_no_overflow; eauto. }
  destruct ros as [rf|fid]; simpl in H; monadInv H6.
+ (* Indirect call *)
  exploit make_epilogue_correct; eauto. intros (rs1 & m1 & Hm1 & U & V & W & X & Y & Z).
  assert (ACCI: ext_acci (extw m m'0 Hm) (extw m' m1 Hm1)) by (eapply ext_acci_free'; eauto).
  exploit exec_straight_steps_2; eauto using functions_transl.
  intros (ofs' & P & Q).
  (* the register is not RA, so this is a jump and not a return *)
  assert (NRA: x0 <> X1).
  { intros ->. pose proof (ireg_of_eq _ _ EQ1) as PR. destruct rf; discriminate PR. }
  left; econstructor; split.
  (* execution *)
  eapply plus_right'. eapply exec_straight_exec; eauto.
  econstructor. eexact P. eapply functions_transl; eauto. eapply find_instr_tail. eexact Q.
  simpl. rewrite dec_eq_false by exact NRA. reflexivity.
  traceEq.
  (* match states *)
  econstructor; eauto.
  erewrite support_free'; eauto.
  etransitivity; eauto. etransitivity; eauto.
  apply agree_set_other; auto with asmgen.
  simpl. Simpl. rewrite Z by (rewrite <- (ireg_of_eq _ _ EQ1); eauto with asmgen).
  rewrite <- (ireg_of_eq _ _ EQ1). eapply agree_mregs; eauto.
+ (* Direct call *)
  exploit make_epilogue_correct; eauto. intros (rs1 & m1 & Hm1 & U & V & W & X & Y & Z).
  assert (ACCI: ext_acci (extw m m'0 Hm) (extw m' m1 Hm1)) by (eapply ext_acci_free'; eauto).
  exploit exec_straight_steps_2; eauto using functions_transl.
  intros (ofs' & P & Q).
  left; econstructor; split.
  (* execution *)
  eapply plus_right'. eapply exec_straight_exec; eauto.
  econstructor. eexact P. eapply functions_transl; eauto. eapply find_instr_tail. eexact Q.
  simpl. reflexivity.
  traceEq.
  (* match states *)
  econstructor; eauto.
  erewrite support_free'; eauto.
  etransitivity; eauto. etransitivity; eauto.
  apply agree_set_other; auto with asmgen.
  apply agree_set_other; auto with asmgen.
  all: Simpl.

- (* Mbuiltin *)
  inv AT. monadInv H4.
  exploit functions_transl; eauto. intro FN.
  generalize (transf_function_no_overflow _ _ H3); intro NOOV.
  exploit builtin_args_match; eauto. intros [vargs' [P Q]].
  exploit external_call_mem_extends; eauto.
  intros [vres' [m2' [A [B [C [D E]]]]]].
  assert (ACCI: ext_acci (extw m m'0 Hm) (extw m' m2' C)).
  econstructor; eauto using external_call_tid, external_call_support.
  red. intros. eauto using external_call_max_perm.
  red. intros. eauto using external_call_max_perm.
  left. econstructor; split. apply plus_one.
  eapply exec_step_builtin. eauto. eauto.
  eapply find_instr_tail; eauto.
  erewrite <- sp_val by eauto.
  eauto. eauto. eauto. destruct D.
  assert (Mem.sup_include (Mem.support m'0) (Mem.support m2'))
    by eauto using Mem.unchanged_on_support.
  econstructor; eauto.
  eapply match_stack_incr_bound; eauto.
  eapply valid_blockv_support; eauto.
  etransitivity; eauto. etransitivity; eauto.
  instantiate (2 := tf); instantiate (1 := x).
  unfold nextinstr. rewrite Pregmap.gss.
  rewrite set_res_other. rewrite undef_regs_other_2.
  rewrite ! Pregmap.gso by congruence.
  rewrite <- H1. simpl. econstructor; eauto.
  eapply code_tail_next_int; eauto.
  rewrite preg_notin_charact. intros. auto with asmgen.
  auto with asmgen.
  apply agree_nextinstr. eapply agree_set_res; auto.
  eapply agree_undef_regs; eauto. intros. rewrite undef_regs_other_2; auto.
  rewrite ! Pregmap.gso; auto with asmgen.
  congruence.

- (* Mgoto *)
  cbn in H. destruct Ptrofs.eq_dec as [_|]; try congruence.
  assert (f0 = f) by congruence. subst f0.
  inv AT. monadInv H4.
  exploit find_label_goto_label; eauto. intros [tc' [rs' [GOTO [AT2 INV]]]].
  left; exists (State rs' m' true); split.
  apply plus_one. econstructor; eauto.
  eapply functions_transl; eauto.
  eapply find_instr_tail; eauto.
  simpl; eauto.
  econstructor; eauto.
  eapply agree_exten; eauto with asmgen.
  congruence.

- (* Mcond true *)
  cbn in H0. destruct Ptrofs.eq_dec as [_|]; try congruence.
  assert (f0 = f) by congruence. subst f0.
  exploit eval_condition_lessdef. eapply preg_vals; eauto. eauto. eauto. intros EC.
  left; eapply exec_straight_opt_steps_goto; eauto.
  intros. simpl in TR.
  exploit transl_cbranch_correct_true; eauto. intros (rs' & jmp & A & B & C).
  exists jmp; exists k; exists rs'.
  split. eexact A.
  split. apply agree_exten with rs0; auto with asmgen.
  exact B.

- (* Mcond false *)
  exploit eval_condition_lessdef. eapply preg_vals; eauto. eauto. eauto. intros EC.
  left; eapply exec_straight_steps; eauto. intros. simpl in TR.
  exploit transl_cbranch_correct_false; eauto. intros (rs' & A & B).
  exists rs'.
  split. eexact A.
  split. apply agree_exten with rs0; auto with asmgen.
  simpl; congruence.

- (* Mjumptable *)
  cbn in H1. destruct Ptrofs.eq_dec as [_|]; try congruence.
  assert (f0 = f) by congruence. subst f0.
  inv AT. monadInv H6.
  exploit functions_transl; eauto. intro FN.
  generalize (transf_function_no_overflow _ _ H5); intro NOOV.
  exploit find_label_goto_label. eauto. eauto.
  instantiate (2 := rs0#X6 <- Vundef #X31 <- Vundef).
  Simpl. eauto.
  eauto.
  intros [tc' [rs' [A [B C]]]].
  exploit ireg_val; eauto. rewrite H. intros LD; inv LD.
  left; econstructor; split.
  apply plus_one. econstructor; eauto.
  eapply find_instr_tail; eauto.
  simpl. rewrite <- H9. unfold Mach.label in H0; unfold label; rewrite H0. eexact A.
  econstructor; eauto.
  eapply agree_undef_regs; eauto.
  simpl. intros. rewrite C; auto with asmgen. Simpl.
  congruence.

- (* Mreturn *)
  cbn in H. destruct Ptrofs.eq_dec as [_|]; try congruence.
  assert (f0 = f) by congruence. subst f0.
  inversion AT; subst.
  match goal with T: transl_code _ (Mreturn :: _) _ = OK _ |- _ => simpl in T; monadInv T end.
  assert (NOOV: list_length_z tf.(fn_code) <= Ptrofs.max_unsigned).
  { eapply transf_function_no_overflow; eauto. }
  assert (exists b, inner_sp init_sup (parent_sp s) = Some b) as [b LIVE].
  { pose proof (parent_sp_ptr _ _ _ _ _ STACKS) as [? [? ->]].
    unfold inner_sp. eexists. reflexivity. }
  exploit make_epilogue_correct; eauto. intros (rs1 & m1 & Hm1 & U & V & W & X & Y & Z).
  assert (ACCI: ext_acci (extw m m'0 Hm) (extw m' m1 Hm1)) by (eapply ext_acci_free'; eauto).
  exploit exec_straight_steps_2; eauto using functions_transl.
  intros (ofs' & P & Q).
  left; econstructor; split.
  (* execution *)
  eapply plus_right'. eapply exec_straight_exec; eauto.
  econstructor. eexact P. eapply functions_transl; eauto. eapply find_instr_tail. eexact Q.
  simpl. rewrite Y, LIVE. reflexivity.
  traceEq.
  (* match states *)
  econstructor; eauto.
  erewrite support_free'; eauto.
  etransitivity; eauto. etransitivity; eauto.
  apply agree_set_other; auto with asmgen.
  Simpl. rewrite Y. auto.

- (* internal function *)
  exploit functions_translated; eauto. intros (b & tf & A & B & ?). subst vf. 
  assert (PCV: rs0 PC = Vptr b Ptrofs.zero) by (inv ATPC; auto). monadInv B.
  generalize EQ; intros EQ'. monadInv EQ'.
  destruct (zlt Ptrofs.max_unsigned (list_length_z x0.(fn_code))); inversion EQ1. clear EQ1. subst x0.
  unfold store_stack in *.
  exploit Mem.alloc_extends. eauto. eauto. apply Z.le_refl. apply Z.le_refl.
  intros [m1' [C D]].
  exploit Mem.storev_extends. eexact D. eexact H1. eauto. eauto.
  intros [m2' [F G]].
  simpl chunk_of_type in F.
  exploit Mem.storev_extends. eexact G. eexact H2. eauto. eauto.
  intros [m3' [P Q]].
  change (chunk_of_type Tptr) with Mint64 in *.
  assert (ACCI1: ext_acci (extw m m' Hm) (extw m1 m1' D)).
  eapply ext_acci_alloc; eauto.
  assert (ACCI2: ext_acci (extw m1 m1' D) (extw m2 m2' G)).
  eapply ext_acci_storev; eauto.
  assert (ACCI3: ext_acci (extw m2 m2' G) (extw m3 m3' Q)).
  eapply ext_acci_storev; eauto.
  assert (SUP: Mem.support m3' = Mem.sup_incr (Mem.support m')).
  { apply Mem.support_alloc in C.
    apply support_storev in F.
    apply support_storev in P.
    congruence. }
  (* Execution of function prologue *)
  monadInv EQ0. rewrite transl_code'_transl_code in EQ1.
  set (x1 := Pcfi_rel_offset (Ptrofs.to_int (fn_retaddr_ofs f)) :: x0) in *.
  set (tfbody := Pallocframe (fn_stacksize f) (fn_link_ofs f) ::
                 storeind_ptr RA SP (fn_retaddr_ofs f) x1) in *.
  set (tf := {| fn_sig := Mach.fn_sig f; fn_code := tfbody |}) in *.
  set (rs2 := nextinstr (rs0#X30 <- (parent_sp s) #SP <- sp #X31 <- Vundef)).
  exploit (storeind_ptr_correct init_sup tge tf SP (fn_retaddr_ofs f) RA x1 rs2 m2').
    change (rs2 X1) with (rs0 X1). rewrite ATLR.
    change (rs2 X2) with sp. eexact P.
    congruence. congruence.
  intros (rs3 & U & V).
  set (rs4 := nextinstr rs3).
  assert (EXEC_PROLOGUE:
            exec_straight init_sup tge tf
              tf.(fn_code) rs0 m'
              x0 rs4 m3').
  { change (fn_code tf) with tfbody; unfold tfbody.
    apply exec_straight_step with rs2 m2'.
    unfold exec_instr. rewrite C. fold sp.
    rewrite <- (sp_val _ _ _ AG). change Mptr with Mint64. rewrite F. reflexivity.
    reflexivity.
    eapply exec_straight_trans with (rs2 := rs3) (m2 := m3').
    eexact U. eapply exec_straight_one; eauto.
  }
  exploit exec_straight_steps_2; eauto using functions_transl. lia. constructor.
  intros (ofs' & X & Y).
  left; exists (State rs4 m3' true); split.
  eapply exec_straight_steps_1; eauto. lia. constructor.
  econstructor; eauto.
  eapply match_stack_incr_bound. rewrite SUP. eauto. eauto.
  constructor. rewrite SUP.
  erewrite <- Mem.support_alloc; eauto.
  eapply Mem.valid_new_block; eauto.
  eapply alloc_sp_fresh; eauto. eapply match_stack_support; eauto.
  etransitivity. eauto. etransitivity. eauto. etransitivity; eauto.
  etransitivity. eauto. etransitivity. eauto. etransitivity; eauto.
  rewrite X; econstructor; eauto.
  apply agree_exten with rs2; eauto with asmgen.
  unfold rs2.
  apply agree_nextinstr. apply agree_set_other; auto with asmgen.
  apply agree_change_sp with (parent_sp s).
  apply agree_undef_regs with rs0. auto.
Local Transparent destroyed_at_function_entry. simpl.
  simpl; intros; Simpl.
  unfold sp; congruence.
  intros. unfold rs4. rewrite nextinstr_inv by auto with asmgen. apply V; auto with asmgen.
  intros. unfold rs4. rewrite nextinstr_inv by congruence. rewrite V by congruence. reflexivity.

- (* external function *)
  exploit functions_translated; eauto.
  intros (b & tf & A & B & C). simpl in B. inv B.
  assert (exists b, inner_sp init_sup (rs0#SP) = Some b) as [? LIVE].
    inv AG. rewrite agree_sp.
    pose proof (parent_sp_ptr _ _ _ _ _ STACKS) as [? [? ->]].
    unfold inner_sp. eexists. eauto.
  exploit extcall_arguments_match; eauto.
  intros [args' [C D]].
  exploit external_call_mem_extends; eauto.
  intros [res' [m2' [P [Q [R [S T]]]]]].
  assert (ACCI: ext_acci (extw m m'0 Hm) (extw m' m2' R)).
  econstructor; eauto using external_call_tid, external_call_support.
  red. intros. eauto using external_call_max_perm.
  red. intros. eauto using external_call_max_perm.
  left; econstructor; split.
  apply plus_one. eapply exec_step_external; eauto.
  inv ATPC. auto. destruct S.
  assert (Mem.sup_include (Mem.support m'0) (Mem.support m2'))
    by eauto using Mem.unchanged_on_support.
  econstructor; eauto.
  eapply match_stack_incr_bound; eauto. etransitivity; eauto. etransitivity; eauto.
  unfold loc_external_result. apply agree_set_other; auto. apply agree_set_pair; auto.
  apply agree_undef_caller_save_regs; auto.
  rewrite Pregmap.gso by discriminate.
  unfold set_pair, loc_external_result. induction loc_result; cbn.
  unfold undef_caller_save_regs. rewrite Pregmap.gso by (destruct r; discriminate).
    destruct preg_eq; try congruence. auto.
  rewrite Pregmap.gso by (destruct rlo; cbn; congruence).
  rewrite Pregmap.gso by (destruct rhi; cbn; congruence).
  auto.

- (* return *)
  inv STACKS. simpl in *.
  right. split. lia. split. auto.
  erewrite agree_sp in LIVE by eauto.
  rewrite LIVE in H6. inv H6.
  econstructor; eauto.
  congruence.
Qed.

End WITH_WORLD.

Infix "@" := GS.cc_compose (at level 30, right associativity).
Let cc : GS.callconv li_mach li_asm := mach_ext @ cc_mach_asm.

Lemma transf_initial_states:
  forall rs0 nb0 q1 q2 st1, GS.match_query cc (se, (w, (rs0, nb0))) q1 q2 -> Mach.initial_state ge q1 st1 ->
  exists st2, Asm.initial_state tge q2 st2 /\ match_states rs0 nb0 w st1 st2.
Proof.
  intros. destruct H as (qi & Hq1i & Hqi2). destruct Hq1i. inv Hqi2. inv H0.
  CKLR.uncklr. setoid_rewrite ext_lessdef in H6.
  edestruct functions_translated as (b & tf & ? & Htf & Hpc1); eauto.
  inversion H1; try congruence.
  inversion H3; try congruence.
  inversion H5; try congruence.
  subst.
  monadInv Htf. destruct w eqn: Hw. inv H7.
  econstructor; split.
  - econstructor; eauto.
    rewrite <- H9. eauto.
  - econstructor; cbn; eauto.
    + constructor; eauto.
    + reflexivity.
    + rewrite Hw. reflexivity.
    + split; auto.
      setoid_rewrite <- H18; eauto.
Qed.

Definition local_set (w: GS.ccworld cc) (wp: ext_world) :=
  (fst w, (wp, snd (snd w))).

Lemma transf_external_states:
  forall wp rs0 nb0 st1 st2 q1, match_states rs0 nb0 wp st1 st2 -> Mach.at_external ge st1 q1 ->
  exists wx q2, Asm.at_external tge st2 q2 /\ ext_acci wp (fst (get wx)) /\ GS.match_query cc wx q1 q2 /\ GS.match_senv cc wx se se /\
  forall r1 r2 st1' wp'', ext_acce (fst (get wx)) wp'' -> GS.match_reply cc (local_set wx wp'') r1 r2 -> Mach.after_external st1 r1 st1' ->
  exists st2', Asm.after_external nb0 st2 r2 st2' /\ match_states rs0 nb0 wp'' st1' st2'.
Proof.
  intros wp rs0 nb0 st1 st2 q1 Hst Hq1. inv Hq1. inv Hst.
  edestruct functions_translated as (fb & tf & TFIND & Htf & ?); eauto.
  subst. inv ATPC. monadInv Htf.
  eexists (se, ((extw m m' Hm), (rs1, Mem.support m'))), (rs1, m'). intuition idtac.
  - econstructor.
    rewrite <- H2. cbn. destruct Ptrofs.eq_dec; try congruence. eauto.
  - eexists (mq _ _ _ (fun r => rs1 (preg_of r)) m'). split.
    + econstructor; intros; uncklr; eauto.
      * congruence.
      * eapply agree_sp_def; eauto.
      * eapply parent_ra_def; eauto.
      * eapply agree_mregs; eauto.
      * constructor.
    + rewrite H2. rewrite <- ATLR. erewrite <- (agree_sp _ _ _ AG).
      constructor; auto.
      * congruence.
      * erewrite agree_sp; eauto.
        inv STACKS; cbn; eauto.
        eapply valid_blockv_support; eauto.
      * rewrite ATLR. eapply parent_ra_def; eauto.
  - cbn. auto.
  - inv H3. cbn in H1. destruct H1 as (rx & Hr1i & Hri2).
    inv Hri2. inv Hr1i. inv H11. simpl in H0.
    assert (exists b, inner_sp nb0 (rs'0#SP) = Some b) as [? LIVE].
      rewrite H1. inv AG. rewrite agree_sp.
      pose proof (parent_sp_ptr _ _ _ _ _ STACKS) as [? [? ->]].
      eexists. unfold inner_sp. eauto.
    eexists. split; econstructor; eauto.
    + eapply match_stack_incr_bound; eauto.
    + reflexivity.
    + etransitivity. eauto. inv H0. constructor; eauto.
    + setoid_rewrite ext_lessdef in H9. split; auto.
      * rewrite H1. eapply agree_sp; eauto.
      * eapply agree_sp_def; eauto.
      * intro. rewrite <- H5. eauto.
    + congruence.
Qed.

Lemma transf_final_states:
  forall wp rs0 nb0 st1 st2 r1, match_states rs0 nb0 wp st1 st2 -> Mach.final_state st1 r1 ->
  exists r2 wp', Asm.final_state st2 r2 /\ ext_acce w wp' /\ ext_acci wp wp' /\ GS.match_reply cc (se, (wp', (rs0, nb0))) r1 r2.
Proof.
  intros. inv H0. inv H. cbn in *.
  inv STACKS. erewrite agree_sp in LIVE; eauto.
  destruct live. { destruct H4; cbn in *. destruct Mem.sup_dec; congruence. }
  exists (rs1, m'). exists (extw m m' Hm). intuition auto.
  - constructor.
  - exists (mr (fun r => rs1 (preg_of r)) m'). split.
    + constructor; intros; uncklr; eauto.
      eapply agree_mregs; eauto. constructor.
    + constructor; eauto.
      eapply agree_sp; eauto.
Qed.

End PRESERVATION.

Infix "@" := GS.cc_compose (at level 30, right associativity).
Theorem transf_program_correct prog tprog:
  match_prog prog tprog ->
  GS.forward_simulation (mach_ext @ cc_mach_asm)
    (Mach.semantics return_address_offset prog)
    (Asm.semantics tprog).
Proof.
  set (ms := fun '(se, (w, (rs0, nb0))) wp s1 '(nb, s2) =>
               match_states prog w se rs0 nb0 wp s1 s2 /\ nb = nb0).
  intro MATCH. constructor.
  eapply GS.Forward_simulation.
  + fsim_skel MATCH.
  + intros se1 se2 w Hse Hse1.
    (* Compute (GS.gworld (mach_ext @ cc_mach_asm)). *)
    eapply GS.forward_simulation_star with
      (match_states := fun wp s1 s2 => ms w (fst wp) s1 s2)
      (measure := measure);
    destruct w as [se [[ ] [rs0 nb0]]], Hse as [[ ] [ ]];
    intros.
  - destruct H as (qi & Hq1i & Hqi2). destruct Hq1i. inv Hqi2. cbn.
    setoid_rewrite ext_lessdef in H2. inv H2; try congruence.
    uncklr. inv H0; try congruence.
    eapply (Genv.is_internal_transf_partial_id MATCH); eauto.
    intros [|] ? Hf; monadInv Hf; auto.
  - edestruct transf_initial_states as (s2 & Hs2 & Hs); eauto.
    exists (Mem.support (snd q2), s2). cbn. intuition auto.
    destruct H as (? & ? & ?). destruct H1. auto.
  - destruct s2 as [nb s2], H as [H Hnb]; subst.
    edestruct transf_final_states as (? & ? & ? & ? & ? & ?); cbn; eauto.
    exists x, (x0, tt). intuition auto. split; eauto. split; eauto.
  - destruct s2 as [nb s2], H as [H Hnb]; subst.
    edestruct transf_external_states as (wA & q2 & Hq2 & ACI & Hq & Hse & Hr); eauto.
    exists wA, q2. intuition auto. destruct wA as [sex [a b]]. destruct gw as [gw xx].
    simpl in ACI. simpl. split. auto. auto.
    edestruct Hr as (s2' & Hs2' & Hs'); eauto.
    destruct wA as [sex [a b]]. destruct gw'' as [gw'' xx].
    simpl in H1. destruct H1 as [ACE1 ACE2]. simpl. eauto.
    destruct wA as [sex [a b]]. destruct gw'' as [gw'' xx].
    simpl. simpl in H2. apply H2.
    eexists (_,s2'); cbn; eauto.
  - destruct s2 as [nb s2], H0 as [H0 Hnb]; subst.
    edestruct step_simulation as [(s2' & Hs2' & Hs') | ?]; cbn in *; intuition eauto 10.
    left. eexists (_, _). intuition eauto.
    revert Hs2'. generalize nb0, (Genv.globalenv se1 tprog); clear; intros.
    pattern s2, t, s2'. revert s2 t s2' Hs2'. apply plus_ind2; intros.
    * apply plus_one. auto.
    * eapply plus_trans; eauto.
      apply plus_one. auto.
  + auto using well_founded_ltof.
Qed.
