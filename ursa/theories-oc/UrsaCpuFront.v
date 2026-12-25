(** * Ursa Major: the compiler, for any back end

    [compile_with back]: the compiler of [UrsaTheorem.compile] with
    another translation [back] from RTL to assembly.  Its front end, its
    passes on RTL and the split are those of the compiler; the proofs that
    invert it are those of [UrsaFrontOC] and [UrsaFastEnd]. *)

Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends Injp Ext InvariantC ValueAnalysis.
Require Import CallconvBig VCompBig CallConvLibs Composition Invariant.
Require Import Compopts CallConv Compiler Compilerproof RTLselfsim.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require HWAddr HWAddrproof HWCoalesce HWCoalesceproof HWInline HWInlineproof HWUnroll HWUnrollproof.
Require HWRename HWRenameproof HWSched HWSchedproof.
Require CallconvAlgebra Clight RTL RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaCircuit UrsaUnits.
Require Import UrsaFrontOC HWFast UrsaAdapter UrsaFastLift UrsaSplitFastproof UrsaTheorem.

Local Open Scope error_monad_scope.

Section BACK.

Variable A: Type.
Variable back: RTL.program -> res A.

Definition transf_rtl_program_hw_w (p: RTL.program) : res (A * list (kdesign * RTL.function)) :=
  do p1 <- transf_rtl_opt p;
  do p1a <- time "Hardware address hoisting" (HWAddr.transf_program is_hardware_function) p1;
  do p1' <- time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p1a;
  do (p2, designs) <- ursa_split p1';
  do asm <- back p2;
  OK (asm, designs).

Definition transf_c_program_hw_w (p: Csyntax.program) : res (A * list (kdesign * RTL.function)) :=
  do p1 <- SimplExpr.transl_program p;
  let p1' := print print_Clight p1 in
  do p2 <- SimplLocals.transf_program p1';
  do p3 <- Cshmgen.transl_program p2;
  do p4 <- Cminorgen.transl_program p3;
  let p4' := print print_Cminor p4 in
  do p5 <- Selection.sel_program p4';
  do p6 <- RTLgen.transl_program p5;
  transf_rtl_program_hw_w p6.


Lemma transf_c_program_hw_inv_w p asm designs:
  transf_c_program_hw_w p = OK (asm, designs) ->
  exists p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 tp,
    SimplExpr.transl_program p = OK p1 /\
    SimplLocalsproofC.match_prog p1 p2 /\
    Cshmgenproof.match_prog p2 p3 /\
    CminorgenproofC.match_prog p3 p4 /\
    SelectionproofC.match_prog p4 p5 /\
    RTLgenproofC.match_prog p5 p6 /\
    match_if optim_tailcalls TailcallproofC.match_prog p6 p7 /\
    InliningproofC.match_prog p7 p8 /\
    Renumberproof.match_prog p8 p9 /\
    match_if optim_constprop ConstpropproofC.match_prog p9 p10 /\
    match_if optim_constprop Renumberproof.match_prog p10 p11 /\
    match_if optim_CSE CSEproofC.match_prog p11 p12 /\
    match_if optim_redundancy DeadcodeproofC.match_prog p12 p13 /\
    (exists p13a, HWAddrproof.match_prog false p13 p13a /\ HWCoalesceproof.match_prog p13a p14) /\
    ursa_split p14 = OK (tp, designs) /\
    back tp = OK asm.
Proof.
  intros T. unfold transf_c_program_hw_w in T.
  destruct (SimplExpr.transl_program p) as [p1|e] eqn:P1; simpl in T; try discriminate.
  unfold print in T.
  destruct (SimplLocals.transf_program p1) as [p2|e] eqn:P2; simpl in T; try discriminate.
  destruct (Cshmgen.transl_program p2) as [p3|e] eqn:P3; simpl in T; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|e] eqn:P4; simpl in T; try discriminate.
  destruct (Selection.sel_program p4) as [p5|e] eqn:P5; simpl in T; try discriminate.
  destruct (RTLgen.transl_program p5) as [p6|e] eqn:P6; simpl in T; try discriminate.
  unfold transf_rtl_program_hw_w in T.
  destruct (transf_rtl_opt p6) as [p13|e] eqn:P13; simpl in T; try discriminate.
  destruct (time "Hardware address hoisting" (HWAddr.transf_program is_hardware_function) p13)
    as [p13a|e] eqn:P13a; simpl in T; try discriminate.
  unfold time in P13a.
  destruct (time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p13a)
    as [p14|e] eqn:P14; simpl in T; try discriminate.
  unfold time in P14.
  destruct (ursa_split p14) as [[tp ds]|e] eqn:PS; simpl in T; try discriminate.
  destruct (back tp) as [a|e] eqn:PB; simpl in T; try discriminate.
  inv T.
  unfold transf_rtl_opt, time in P13. rewrite ! compose_print_identity in P13. simpl in P13.
  set (p7 := total_if optim_tailcalls Tailcall.transf_program p6) in *.
  destruct (Inlining.transf_program p7) as [p8|e] eqn:P8; simpl in P13; try discriminate.
  set (p9 := Renumber.transf_program p8) in *.
  set (p10 := total_if optim_constprop Constprop.transf_program p9) in *.
  set (p11 := total_if optim_constprop Renumber.transf_program p10) in *.
  destruct (partial_if optim_CSE CSE.transf_program p11) as [p12|e] eqn:P12; simpl in P13; try discriminate.
  exists p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, tp.
  split; [auto|].
  split; [apply SimplLocalsproofC.match_transf_program; auto|].
  split; [apply Cshmgenproof.transf_program_match; auto|].
  split; [apply CminorgenproofC.transf_program_match; auto|].
  split; [apply SelectionproofC.transf_program_match; auto|].
  split; [apply RTLgenproofC.transf_program_match; auto|].
  split; [apply total_if_match; apply TailcallproofC.transf_program_match|].
  split; [apply InliningproofC.transf_program_match; auto|].
  split; [apply Renumberproof.transf_program_match; auto|].
  split; [apply total_if_match; apply ConstpropproofC.transf_program_match|].
  split; [apply total_if_match; apply Renumberproof.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply CSEproofC.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply DeadcodeproofC.transf_program_match|].
  split. { exists p13a. split; [eapply (HWAddrproof.transf_program_match false); eauto|].
           eapply HWCoalesceproof.transf_program_match; eauto. }
  split; auto.
Qed.

Section FAST.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.

Definition transf_rtl_program_hw_fast_w (p: RTL.program) : res (A * list (kdesign * RTL.function)) :=
  do p0 <- (if HWFast.o_hwinline opts
            then time "Hardware inlining" (HWInline.transf_program is_hardware_function) p
            else OK p);
  do p0u <- time "Hardware unrolling" (HWUnroll.transf_program is_hardware_function) p0;
  do p1 <- transf_rtl_opt p0u;
  do p1a <- time "Hardware address hoisting"
              (HWAddr.transf_program_gen (HWFast.o_memport opts || HWFast.o_ext opts) is_hardware_function) p1;
  do p1r <- time "Hardware register renaming" (HWRename.transf_program is_hardware_function) p1a;
  do p1s <- time "Hardware scheduling" (HWSched.transf_program is_hardware_function) p1r;
  do p1' <- time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p1s;
  do (p2, designs) <- time "Hardware translation" (ursa_split_fast opts) p1';
  do asm <- back p2;
  OK (asm, designs).

Definition transf_c_program_hw_fast_w (p: Csyntax.program) : res (A * list (kdesign * RTL.function)) :=
  do p1 <- SimplExpr.transl_program p;
  let p1' := print print_Clight p1 in
  do p2 <- SimplLocals.transf_program p1';
  do p3 <- Cshmgen.transl_program p2;
  do p4 <- Cminorgen.transl_program p3;
  let p4' := print print_Cminor p4 in
  do p5 <- Selection.sel_program p4';
  do p6 <- RTLgen.transl_program p5;
  transf_rtl_program_hw_fast_w p6.


Lemma transf_c_program_hw_fast_inv_w p asm designs:
  transf_c_program_hw_fast_w p = OK (asm, designs) ->
  exists p1 p2 p3 p4 p5 p6 p6' p6u p7 p8 p9 p10 p11 p12 p13 p14 tp,
    SimplExpr.transl_program p = OK p1 /\
    SimplLocalsproofC.match_prog p1 p2 /\
    Cshmgenproof.match_prog p2 p3 /\
    CminorgenproofC.match_prog p3 p4 /\
    SelectionproofC.match_prog p4 p5 /\
    RTLgenproofC.match_prog p5 p6 /\
    (p6' = p6 \/ HWInlineproof.match_prog p6 p6') /\
    HWUnrollproof.match_prog p6' p6u /\
    match_if Compopts.optim_tailcalls TailcallproofC.match_prog p6u p7 /\
    InliningproofC.match_prog p7 p8 /\
    Renumberproof.match_prog p8 p9 /\
    match_if Compopts.optim_constprop ConstpropproofC.match_prog p9 p10 /\
    match_if Compopts.optim_constprop Renumberproof.match_prog p10 p11 /\
    match_if Compopts.optim_CSE CSEproofC.match_prog p11 p12 /\
    match_if Compopts.optim_redundancy DeadcodeproofC.match_prog p12 p13 /\
    (exists p13a p13r p13s, HWAddrproof.match_prog (o_ext opts) p13 p13a /\ HWRenameproof.match_prog p13a p13r /\
       HWSchedproof.match_prog p13r p13s /\ HWCoalesceproof.match_prog p13s p14) /\
    ursa_split_fast opts p14 = OK (tp, designs) /\
    back tp = OK asm.
Proof.
  intros T. unfold transf_c_program_hw_fast_w in T.
  destruct (SimplExpr.transl_program p) as [p1|e] eqn:P1; simpl in T; try discriminate.
  unfold print in T.
  destruct (SimplLocals.transf_program p1) as [p2|e] eqn:P2; simpl in T; try discriminate.
  destruct (Cshmgen.transl_program p2) as [p3|e] eqn:P3; simpl in T; try discriminate.
  destruct (Cminorgen.transl_program p3) as [p4|e] eqn:P4; simpl in T; try discriminate.
  destruct (Selection.sel_program p4) as [p5|e] eqn:P5; simpl in T; try discriminate.
  destruct (RTLgen.transl_program p5) as [p6|e] eqn:P6; simpl in T; try discriminate.
  unfold transf_rtl_program_hw_fast_w in T.
  destruct (if o_hwinline opts
            then time "Hardware inlining" (HWInline.transf_program is_hardware_function) p6
            else OK p6) as [p6'|e] eqn:P6'; simpl in T; try discriminate.
  assert (I6: p6' = p6 \/ HWInlineproof.match_prog p6 p6').
  { destruct (o_hwinline opts).
    - right. unfold time in P6'. eapply HWInlineproof.hw_transf_program_match; eauto.
    - left. congruence. }
  clear P6'.
  destruct (time "Hardware unrolling" (HWUnroll.transf_program is_hardware_function) p6')
    as [p6u|e] eqn:P6u; simpl in T; try discriminate.
  unfold time in P6u.
  destruct (transf_rtl_opt p6u) as [p13|e] eqn:P13; simpl in T; try discriminate.
  rewrite NOMEM in T. cbn [orb] in T.
  destruct (time "Hardware address hoisting" (HWAddr.transf_program_gen (o_ext opts) is_hardware_function) p13)
    as [p13a|e] eqn:P13a; simpl in T; try discriminate.
  unfold time in P13a.
  destruct (time "Hardware register renaming" (HWRename.transf_program is_hardware_function) p13a)
    as [p13r|e] eqn:P13r; simpl in T; try discriminate.
  unfold time in P13r.
  destruct (time "Hardware scheduling" (HWSched.transf_program is_hardware_function) p13r)
    as [p13s|e] eqn:P13s; simpl in T; try discriminate.
  unfold time in P13s.
  destruct (time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p13s)
    as [p14|e] eqn:P14; simpl in T; try discriminate.
  unfold time in P14.
  destruct (time "Hardware translation" (ursa_split_fast opts) p14) as [[tp ds]|e] eqn:PS; simpl in T; try discriminate.
  unfold time in PS.
  destruct (back tp) as [a|e] eqn:PB; simpl in T; try discriminate.
  inv T.
  unfold transf_rtl_opt, time in P13. rewrite ! compose_print_identity in P13. simpl in P13.
  set (p7 := total_if Compopts.optim_tailcalls Tailcall.transf_program p6u) in *.
  destruct (Inlining.transf_program p7) as [p8|e] eqn:P8; simpl in P13; try discriminate.
  set (p9 := Renumber.transf_program p8) in *.
  set (p10 := total_if Compopts.optim_constprop Constprop.transf_program p9) in *.
  set (p11 := total_if Compopts.optim_constprop Renumber.transf_program p10) in *.
  destruct (partial_if Compopts.optim_CSE CSE.transf_program p11) as [p12|e] eqn:P12; simpl in P13; try discriminate.
  exists p1, p2, p3, p4, p5, p6, p6', p6u, p7, p8, p9, p10, p11, p12, p13, p14, tp.
  split; [auto|].
  split; [apply SimplLocalsproofC.match_transf_program; auto|].
  split; [apply Cshmgenproof.transf_program_match; auto|].
  split; [apply CminorgenproofC.transf_program_match; auto|].
  split; [apply SelectionproofC.transf_program_match; auto|].
  split; [apply RTLgenproofC.transf_program_match; auto|].
  split; [exact I6|].
  split; [eapply HWUnrollproof.transf_program_match; eauto|].
  split; [apply total_if_match; apply TailcallproofC.transf_program_match|].
  split; [apply InliningproofC.transf_program_match; auto|].
  split; [apply Renumberproof.transf_program_match; auto|].
  split; [apply total_if_match; apply ConstpropproofC.transf_program_match|].
  split; [apply total_if_match; apply Renumberproof.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply CSEproofC.transf_program_match|].
  split; [eapply partial_if_match; eauto; apply DeadcodeproofC.transf_program_match|].
  split. { exists p13a, p13r, p13s. split; [eapply (HWAddrproof.transf_program_match (o_ext opts)); eauto|].
           split; [eapply HWRenameproof.transf_program_match; eauto|].
           split; [eapply HWSchedproof.transf_program_match; eauto|].
           eapply HWCoalesceproof.transf_program_match; eauto. }
  split; auto.
Qed.

End FAST.

Definition compile_with (fast: setting) (p: Csyntax.program) : res (A * list (kdesign * RTL.function)) :=
  match fast with
  | None => transf_c_program_hw_w p
  | Some opts => transf_c_program_hw_fast_w opts p
  end.

End BACK.

(** It is the compiler, with its back end. *)
Lemma compile_with_compile fast p: compile_with _ transf_rtl_backend fast p = compile fast p.
Proof. destruct fast; reflexivity. Qed.
