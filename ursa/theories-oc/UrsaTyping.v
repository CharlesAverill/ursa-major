(** * Principal typing of RTL states

    [RTLtyping.wt_state] types each frame with *some* type environment.
    The hardware stubs read the unit's registers with transfers chosen
    from the *principal* environment, the one computed by
    [RTLtyping.type_function].  [pt_state] is [wt_state] with every frame
    typed by its principal environment; it is preserved by the RTL
    semantics ([pt_preserves]) and by its MMIO-reserved variant
    ([pt_reserve_preserves]). *)

Require Import Coqlib.
Require Import Errors.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Events.
Require Import Smallstep.
Require Import LanguageInterface.
Require Import Invariant.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import RTLtyping.
Require Import UrsaDevice.

Inductive pt_stackframes (ty: xtype): list stackframe -> signature -> Prop :=
  | pt_stackframes_nil sg:
      sig_res sg = ty ->
      pt_stackframes ty nil sg
  | pt_stackframes_cons s res f sp pc rs env sg:
      type_function f = OK env ->
      wt_regset env rs ->
      env res = proj_sig_res sg ->
      pt_stackframes ty s (fn_sig f) ->
      pt_stackframes ty (Stackframe res f sp pc rs :: s) sg.

Section SUBJECT_REDUCTION.

Variable p: program.
Variable se: Genv.symtbl.
Variable ty: xtype.

Hypothesis wt_p: wt_program p.

Let ge := Genv.globalenv se p.

Inductive pt_state: state -> Prop :=
  | pt_state_intro s f sp pc rs m env:
      pt_stackframes ty s (fn_sig f) ->
      type_function f = OK env ->
      wt_regset env rs ->
      pt_state (State s f sp pc rs m)
  | pt_state_call s vf fd args m:
      pt_stackframes ty s (funsig fd) ->
      wt_fundef fd ->
      Val.has_type_list args (proj_sig_args (funsig fd)) ->
      Genv.find_funct ge vf = Some fd ->
      pt_state (Callstate s vf args m)
  | pt_state_return s v m sg:
      pt_stackframes ty s sg ->
      Val.has_type v (proj_sig_res sg) ->
      pt_state (Returnstate s v m).

Lemma pt_stackframes_change_sig s sg1 sg2:
  sig_res sg1 = sig_res sg2 -> pt_stackframes ty s sg1 -> pt_stackframes ty s sg2.
Proof.
  intros E S. inv S.
  - constructor; congruence.
  - econstructor; eauto. rewrite H1. unfold proj_sig_res. rewrite E. auto.
Qed.

Lemma find_funct_wt vf fd: Genv.find_funct ge vf = Some fd -> wt_fundef fd.
Proof.
  intros F. pattern fd. apply Genv.find_funct_prop with unit se p vf; auto.
Qed.

Lemma pt_subject_reduction st1 t st2:
  step ge st1 t st2 -> pt_state st1 -> pt_state st2.
Proof.
  induction 1; intros WT; inv WT;
  try (match goal with TF: type_function ?f = OK ?env, C: (fn_code ?f) ! _ = Some _ |- _ =>
         pose proof (wt_instrs _ _ (type_function_correct _ _ TF) _ _ C) as WTI end).
  - (* Inop *) econstructor; eauto.
  - (* Iop *) econstructor; eauto. eapply wt_exec_Iop; eauto.
  - (* Iload *) econstructor; eauto. eapply wt_exec_Iload; eauto.
  - (* Istore *) econstructor; eauto.
  - (* Icall *)
    econstructor; eauto.
    + econstructor; eauto. inv WTI; auto.
    + eapply find_funct_wt; eauto.
    + inv WTI. rewrite <- H8. apply wt_regset_list. auto.
  - (* Itailcall *)
    econstructor; eauto.
    + inv WTI. apply pt_stackframes_change_sig with (fn_sig f); auto.
    + eapply find_funct_wt; eauto.
    + inv WTI. rewrite <- H7. apply wt_regset_list. auto.
  - (* Ibuiltin *) econstructor; eauto. eapply wt_exec_Ibuiltin; eauto.
  - (* Icond *) econstructor; eauto.
  - (* Ijumptable *) econstructor; eauto.
  - (* Ireturn *)
    econstructor; eauto.
    inv WTI; simpl. auto. rewrite <- H3. auto.
  - (* internal function *)
    try (match goal with F1: Genv.find_funct _ _ = Some _, F2: Genv.find_funct _ _ = Some _ |- _ =>
      rewrite F1 in F2; inv F2 end).
    try (match goal with W: wt_fundef (Internal _) |- _ => inv W end).
    match goal with W: wt_function _ _ |- _ => destruct (type_function_complete _ _ W) as (env' & TF) end.
    pose proof (type_function_correct _ _ TF) as WF.
    econstructor; eauto.
    apply wt_init_regs. inv WF. rewrite wt_params. auto.
  - (* external function *)
    try (match goal with F1: Genv.find_funct _ _ = Some _, F2: Genv.find_funct _ _ = Some _ |- _ =>
      rewrite F1 in F2; inv F2 end).
    econstructor; eauto.
    eapply external_call_well_typed; eauto.
  - (* return *)
    match goal with S: pt_stackframes _ (_ :: _) _ |- _ => inv S end.
    econstructor; eauto.
    apply wt_regset_assign; auto. congruence.
Qed.

End SUBJECT_REDUCTION.

Definition pt_inv (p: program) : inv_world wt_c -> state -> Prop :=
  fun '(se, sg) => pt_state p se (sig_res sg).

Lemma pt_preserves p:
  wt_program p -> preserves (semantics p) wt_c wt_c (pt_inv p).
Proof.
  intros PROG_WT [se sg] xse SE_VALID Hxse. destruct Hxse.
  split; cbn.
  - intros. eapply pt_subject_reduction; eauto.
  - intros q s [Hsg Hwt] Hq. subst. destruct Hq as [vf f vargs m Hvf]. cbn in *.
    econstructor; eauto.
    + constructor. reflexivity.
    + eapply Genv.find_funct_prop; eauto.
    + cbn. auto.
  - intros s q Hs Hq. destruct Hq. inv Hs.
    match goal with F1: Genv.find_funct _ _ = Some _, F2: Genv.find_funct _ _ = Some _ |- _ =>
      rewrite F1 in F2; inv F2 end.
    cbn in *.
    eexists (_, _); cbn. intuition eauto.
    match goal with AF: after_external _ _ _ |- _ => inv AF end. econstructor; eauto.
  - intros s r Hs Hr. destruct Hr. inv Hs.
    match goal with S: pt_stackframes _ nil _ |- _ => inv S end. cbn.
    unfold proj_sig_res in *. congruence.
Qed.

Lemma pt_reserve_preserves p:
  wt_program p -> preserves (reserve_mmio (semantics p)) wt_c wt_c (pt_inv p).
Proof.
  intros PROG_WT w se VALID SI.
  destruct (pt_preserves p PROG_WT w se VALID SI) as [PS PI PE PF].
  split; cbn.
  - exact PS.
  - exact PI.
  - intros s q Hs [A _]. eauto.
  - exact PF.
Qed.

(** What the stubs use: the registers of a frame are typed by the
    principal environment of its function. *)
Lemma pt_state_regs p se ty s f sp pc rs m env:
  pt_state p se ty (State s f sp pc rs m) -> type_function f = OK env -> wt_regset env rs.
Proof.
  intros P T. inv P. match goal with TF: type_function f = OK _ |- _ => rewrite T in TF; inv TF end. auto.
Qed.
