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

(** Correctness proof for AArch64 code generation: labels, branches and
    return addresses.  The simulation is in AsmgenproofC.v. *)

Require Import Coqlib Errors.
Require Import Integers Floats AST Linking.
Require Import Values Memory Events Globalenvs Smallstep.
Require Import Op Locations Mach Conventions Asm.
Require Import Asmgen Asmgenproof0 Asmgenproof1.
Require Import LanguageInterface.

Definition match_prog (p: Mach.program) (tp: Asm.program) :=
  match_program (fun _ f tf => Asmgen.transf_fundef f = OK tf) eq p tp.

Lemma transf_program_match:
  forall p tp, transf_program p = OK tp -> match_prog p tp.
Proof.
  intros. eapply match_transform_partial_program; eauto.
Qed.

(** * Properties of control flow *)

Lemma transf_function_no_overflow:
  forall f tf,
  transf_function f = OK tf -> list_length_z tf.(fn_code) <= Ptrofs.max_unsigned.
Proof.
  intros. monadInv H. destruct (zlt Ptrofs.max_unsigned (list_length_z x.(fn_code))); inv EQ0.
  lia.
Qed.

(** The following lemmas show that the translation from Mach to Asm
  preserves labels, in the sense that the following diagram commutes:
<<
                          translation
        Mach code ------------------------ Asm instr sequence
            |                                          |
            | Mach.find_label lbl       find_label lbl |
            |                                          |
            v                                          v
        Mach code tail ------------------- Asm instr seq tail
                          translation
>>
  The proof demands many boring lemmas showing that Asm constructor
  functions do not introduce new labels.
*)

Section TRANSL_LABEL.

Remark loadimm_z_label: forall sz rd l k, tail_nolabel k (loadimm_z sz rd l k).
Proof.
  intros; destruct l as [ | [n1 p1] l]; simpl; TailNoLabel.
  induction l as [ | [n p] l]; simpl; TailNoLabel.
Qed.

Remark loadimm_n_label: forall sz rd l k, tail_nolabel k (loadimm_n sz rd l k).
Proof.
  intros; destruct l as [ | [n1 p1] l]; simpl; TailNoLabel.
  induction l as [ | [n p] l]; simpl; TailNoLabel.
Qed.

Remark loadimm_label: forall sz rd n k, tail_nolabel k (loadimm sz rd n k).
Proof.
  unfold loadimm; intros. destruct Nat.leb; [apply loadimm_z_label|apply loadimm_n_label].
Qed.
Hint Resolve loadimm_label: labels.

Remark loadimm32_label: forall r n k, tail_nolabel k (loadimm32 r n k).
Proof.
  unfold loadimm32; intros. destruct (is_logical_imm32 n); TailNoLabel.
Qed.
Hint Resolve loadimm32_label: labels.

Remark loadimm64_label: forall r n k, tail_nolabel k (loadimm64 r n k).
Proof.
  unfold loadimm64; intros. destruct (is_logical_imm64 n); TailNoLabel.
Qed.
Hint Resolve loadimm64_label: labels.

Remark addimm_aux: forall insn rd r1 n k,
  (forall rd r1 n, nolabel (insn rd r1 n)) ->
  tail_nolabel k (addimm_aux insn rd r1 n k).
Proof.
  unfold addimm_aux; intros.
  destruct Z.eqb. TailNoLabel. destruct Z.eqb; TailNoLabel.
Qed.

Remark addimm32_label: forall rd r1 n k, tail_nolabel k (addimm32 rd r1 n k).
Proof.
  unfold addimm32; intros.
  destruct Int.eq. apply addimm_aux; intros; red; auto.
  destruct Int.eq. apply addimm_aux; intros; red; auto.
  destruct Int.lt; eapply tail_nolabel_trans; TailNoLabel.
Qed.
Hint Resolve addimm32_label: labels.

Remark addimm64_label: forall rd r1 n k, tail_nolabel k (addimm64 rd r1 n k).
Proof.
  unfold addimm64; intros.
  destruct Int64.eq. apply addimm_aux; intros; red; auto.
  destruct Int64.eq. apply addimm_aux; intros; red; auto.
  destruct Int64.lt; eapply tail_nolabel_trans; TailNoLabel.
Qed.
Hint Resolve addimm64_label: labels.

Remark logicalimm32_label: forall insn1 insn2 rd r1 n k,
  (forall rd r1 n, nolabel (insn1 rd r1 n)) ->
  (forall rd r1 r2 s, nolabel (insn2 rd r1 r2 s)) ->
  tail_nolabel k (logicalimm32 insn1 insn2 rd r1 n k).
Proof.
  unfold logicalimm32; intros.
  destruct (is_logical_imm32 n). TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
Qed.

Remark logicalimm64_label: forall insn1 insn2 rd r1 n k,
  (forall rd r1 n, nolabel (insn1 rd r1 n)) ->
  (forall rd r1 r2 s, nolabel (insn2 rd r1 r2 s)) ->
  tail_nolabel k (logicalimm64 insn1 insn2 rd r1 n k).
Proof.
  unfold logicalimm64; intros.
  destruct (is_logical_imm64 n). TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
Qed.

Remark move_extended_label: forall rd r1 ex a k, tail_nolabel k (move_extended rd r1 ex a k).
Proof.
  unfold move_extended, move_extended_base; intros. destruct Int.eq, ex; TailNoLabel.
Qed.
Hint Resolve move_extended_label: labels.

Remark arith_extended_label: forall insnX insnS rd r1 r2 ex a k,
  (forall rd r1 r2 x, nolabel (insnX rd r1 r2 x)) ->
  (forall rd r1 r2 s, nolabel (insnS rd r1 r2 s)) ->
  tail_nolabel k (arith_extended insnX insnS rd r1 r2 ex a k).
Proof.
  unfold arith_extended; intros. destruct Int.ltu.
  TailNoLabel.
  destruct ex; simpl; TailNoLabel.
Qed.

Remark loadsymbol_label: forall r id ofs k, tail_nolabel k (loadsymbol r id ofs k).
Proof.
  intros; unfold loadsymbol.
  destruct (SelectOp.symbol_is_relocatable id); TailNoLabel. destruct Ptrofs.eq; TailNoLabel.
Qed.
Hint Resolve loadsymbol_label: labels.

Remark transl_cond_label: forall cond args k c,
  transl_cond cond args k = OK c -> tail_nolabel k c.
Proof.
  unfold transl_cond; intros; destruct cond; TailNoLabel.
- destruct is_arith_imm32; TailNoLabel. destruct is_arith_imm32; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
- destruct is_arith_imm32; TailNoLabel. destruct is_arith_imm32; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
- destruct is_logical_imm32; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
- destruct is_logical_imm32; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
- destruct is_arith_imm64; TailNoLabel. destruct is_arith_imm64; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
- destruct is_arith_imm64; TailNoLabel. destruct is_arith_imm64; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
- destruct is_logical_imm64; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
- destruct is_logical_imm64; TailNoLabel. eapply tail_nolabel_trans; TailNoLabel.
Qed.

Remark transl_cond_branch_default_label: forall cond args lbl k c,
  transl_cond_branch_default cond args lbl k = OK c -> tail_nolabel k c.
Proof.
  unfold transl_cond_branch_default; intros.
  eapply tail_nolabel_trans; [eapply transl_cond_label;eauto|TailNoLabel].
Qed.
Hint Resolve transl_cond_branch_default_label: labels.

Remark transl_cond_branch_label: forall cond args lbl k c,
  transl_cond_branch cond args lbl k = OK c -> tail_nolabel k c.
Proof.
  unfold transl_cond_branch; intros; destruct args; TailNoLabel; destruct cond; TailNoLabel.
- destruct c0; TailNoLabel.
- destruct c0; TailNoLabel.
- destruct (Int.is_power2 n); TailNoLabel.
- destruct (Int.is_power2 n); TailNoLabel.
- destruct c0; TailNoLabel.
- destruct c0; TailNoLabel.
- destruct (Int64.is_power2' n); TailNoLabel.
- destruct (Int64.is_power2' n); TailNoLabel.
Qed.

Remark transl_op_label:
  forall op args r k c,
  transl_op op args r k = OK c -> tail_nolabel k c.
Proof.
  unfold transl_op; intros; destruct op; TailNoLabel.
- destruct (preg_of r); try discriminate; destruct (preg_of m); inv H; TailNoLabel.
- destruct (Float.eq_dec n Float.zero); TailNoLabel.
- destruct (Float32.eq_dec n Float32.zero); TailNoLabel.
- apply logicalimm32_label; unfold nolabel; auto.
- apply logicalimm32_label; unfold nolabel; auto.
- apply logicalimm32_label; unfold nolabel; auto.
- unfold shrx32. destruct Int.eq; TailNoLabel.
- apply arith_extended_label; unfold nolabel; auto.
- apply arith_extended_label; unfold nolabel; auto.
- apply logicalimm64_label; unfold nolabel; auto.
- apply logicalimm64_label; unfold nolabel; auto.
- apply logicalimm64_label; unfold nolabel; auto.
- unfold shrx64. destruct Int.eq; TailNoLabel.
- eapply tail_nolabel_trans. eapply transl_cond_label; eauto. TailNoLabel.
- destruct (preg_of r); try discriminate; TailNoLabel;
  (eapply tail_nolabel_trans; [eapply transl_cond_label; eauto | TailNoLabel]).
Qed.

Remark transl_addressing_label:
  forall sz addr args insn k c,
  transl_addressing sz addr args insn k = OK c ->
  (forall ad, nolabel (insn ad)) ->
  tail_nolabel k c.
Proof.
  unfold transl_addressing; intros; destruct addr; TailNoLabel;
  eapply tail_nolabel_trans; TailNoLabel.
  eapply tail_nolabel_trans. apply arith_extended_label; unfold nolabel; auto. TailNoLabel.
Qed.

Remark transl_load_label:
  forall chunk addr args dst k c,
  transl_load chunk addr args dst k = OK c -> tail_nolabel k c.
Proof.
  unfold transl_load; intros; destruct chunk; TailNoLabel; eapply transl_addressing_label; eauto; unfold nolabel; auto.
Qed.

Remark transl_store_label:
  forall chunk addr args src k c,
  transl_store chunk addr args src k = OK c -> tail_nolabel k c.
Proof.
  unfold transl_store; intros; destruct chunk; TailNoLabel; eapply transl_addressing_label; eauto; unfold nolabel; auto.
Qed.

Remark indexed_memory_access_label:
  forall insn sz base ofs k,
  (forall ad, nolabel (insn ad)) ->
  tail_nolabel k (indexed_memory_access insn sz base ofs k).
Proof.
  unfold indexed_memory_access; intros. destruct offset_representable.
  TailNoLabel.
  eapply tail_nolabel_trans; TailNoLabel.
Qed.

Remark loadind_label:
  forall base ofs ty dst k c,
  loadind base ofs ty dst k = OK c -> tail_nolabel k c.
Proof.
  unfold loadind; intros.
  destruct ty, (preg_of dst); inv H; apply indexed_memory_access_label; intros; exact I.
Qed.

Remark storeind_label:
  forall src base ofs ty k c,
  storeind src base ofs ty k = OK c -> tail_nolabel k c.
Proof.
  unfold storeind; intros.
  destruct ty, (preg_of src); inv H; apply indexed_memory_access_label; intros; exact I.
Qed.

Remark loadptr_label:
  forall base ofs dst k, tail_nolabel k (loadptr base ofs dst k).
Proof.
  intros. apply indexed_memory_access_label. unfold nolabel; auto.
Qed.

Remark storeptr_label:
  forall src base ofs k, tail_nolabel k (storeptr src base ofs k).
Proof.
  intros. apply indexed_memory_access_label. unfold nolabel; auto.
Qed.

Remark make_epilogue_label:
  forall f k, tail_nolabel k (make_epilogue f k).
Proof.
  unfold make_epilogue; intros. eapply tail_nolabel_trans. apply loadptr_label. TailNoLabel.
Qed.

Lemma transl_instr_label:
  forall f i ep k c,
  transl_instr f i ep k = OK c ->
  match i with Mlabel lbl => c = Plabel lbl :: k | _ => tail_nolabel k c end.
Proof.
  unfold transl_instr; intros; destruct i; TailNoLabel.
- eapply loadind_label; eauto.
- eapply storeind_label; eauto.
- destruct ep. eapply loadind_label; eauto.
  eapply tail_nolabel_trans. apply loadptr_label. eapply loadind_label; eauto.
- eapply transl_op_label; eauto.
- eapply transl_load_label; eauto.
- eapply transl_store_label; eauto.
- destruct s0; monadInv H; TailNoLabel.
- destruct s0; monadInv H; (eapply tail_nolabel_trans; [eapply make_epilogue_label|TailNoLabel]).
- eapply transl_cond_branch_label; eauto.
- eapply tail_nolabel_trans; [eapply make_epilogue_label|TailNoLabel].
Qed.

Lemma transl_instr_label':
  forall lbl f i ep k c,
  transl_instr f i ep k = OK c ->
  find_label lbl c = if Mach.is_label lbl i then Some k else find_label lbl k.
Proof.
  intros. exploit transl_instr_label; eauto.
  destruct i; try (intros [A B]; apply B).
  intros. subst c. simpl. auto.
Qed.

Lemma transl_code_label:
  forall lbl f c ep tc,
  transl_code f c ep = OK tc ->
  match Mach.find_label lbl c with
  | None => find_label lbl tc = None
  | Some c' => exists tc', find_label lbl tc = Some tc' /\ transl_code f c' false = OK tc'
  end.
Proof.
  induction c; simpl; intros.
  inv H. auto.
  monadInv H. rewrite (transl_instr_label' lbl _ _ _ _ _ EQ0).
  generalize (Mach.is_label_correct lbl a).
  destruct (Mach.is_label lbl a); intros.
  subst a. simpl in EQ. exists x; auto.
  eapply IHc; eauto.
Qed.

Lemma transl_find_label:
  forall lbl f tf,
  transf_function f = OK tf ->
  match Mach.find_label lbl f.(Mach.fn_code) with
  | None => find_label lbl tf.(fn_code) = None
  | Some c => exists tc, find_label lbl tf.(fn_code) = Some tc /\ transl_code f c false = OK tc
  end.
Proof.
  intros. monadInv H. destruct (zlt Ptrofs.max_unsigned (list_length_z x.(fn_code))); inv EQ0.
  monadInv EQ. simpl. rewrite transl_code'_transl_code in EQ0.
  eapply transl_code_label; eauto.
Qed.

End TRANSL_LABEL.

(** A valid branch in a piece of Mach code translates to a valid ``go to''
  transition in the generated Asm code. *)

Lemma find_label_goto_label:
  forall (ge: Mach.genv) f tf lbl rs m c' b ofs,
  Genv.find_funct_ptr ge b = Some (Internal f) ->
  transf_function f = OK tf ->
  rs PC = Vptr b ofs ->
  Mach.find_label lbl f.(Mach.fn_code) = Some c' ->
  exists tc', exists rs',
     goto_label tf lbl rs m = Next rs' m
  /\ transl_code_at_pc ge (rs' PC) b f c' false tf tc'
  /\ forall r, r <> PC -> rs'#r = rs#r.
Proof.
  intros. exploit (transl_find_label lbl f tf); eauto. rewrite H2.
  intros [tc [A B]].
  exploit label_pos_code_tail; eauto. instantiate (1 := 0).
  intros [pos' [P [Q R]]].
  exists tc; exists (rs#PC <- (Vptr b (Ptrofs.repr pos'))).
  split. unfold goto_label. rewrite P. rewrite H1. auto.
  split. rewrite Pregmap.gss. constructor; auto.
  rewrite Ptrofs.unsigned_repr. replace (pos' - 0) with pos' in Q.
  auto. lia.
  generalize (transf_function_no_overflow _ _ H0). lia.
  intros. apply Pregmap.gso; auto.
Qed.

(** Existence of return addresses *)

Lemma return_address_exists:
  forall f sg ros c, is_tail (Mcall sg ros :: c) f.(Mach.fn_code) ->
  exists ra, return_address_offset f c ra.
Proof.
  intros. eapply Asmgenproof0.return_address_exists; eauto.
- intros. exploit transl_instr_label; eauto.
  destruct i; try (intros [A B]; apply A). intros. subst c0. repeat constructor.
- intros. monadInv H0.
  destruct (zlt Ptrofs.max_unsigned (list_length_z x.(fn_code))); inv EQ0. monadInv EQ.
  rewrite transl_code'_transl_code in EQ0.
  exists x; exists true; split; auto. unfold fn_code.
  repeat constructor.
- exact transf_function_no_overflow.
Qed.

(** The support of the memory only grows. *)

Lemma exec_instr_support init_sup (tge: Asm.genv) f i rs m rs' m' b:
  exec_instr init_sup tge f i rs m = Next' rs' m' b ->
  Mem.sup_include (Mem.support m) (Mem.support m').
Proof.
  destruct i; simpl;
  try (unfold exec_load; destruct (Mem.loadv _ _ _));
  try unfold exec_store;
  unfold goto_label;
  unfold free';
  repeat
    match goal with
      | |- match ?x with _ => _ end = Next' _ _ _ -> _ =>
        let H := fresh in
        destruct x eqn:H;
        try apply Mem.support_free in H;
        try apply Mem.support_store in H;
        try (destruct zle; [apply Mem.support_store in H | discriminate H]);
        try apply Mem.support_storev in H;
        try apply Mem.support_alloc in H
    end;
  inversion 1;
  try (replace (Mem.support m) with (Mem.support m') by congruence); eauto.
  - replace (Mem.support m') with (Mem.sup_incr (Mem.support m)) by congruence.
    eauto.
  - match goal with F: (if zlt _ _ then _ else _) = Some _ |- _ => destruct zlt end.
    + match goal with F: Mem.free _ _ _ _ = Some _ |- _ => apply Mem.support_free in F; rewrite <- F end. subst. eauto.
    + congruence.
Qed.
