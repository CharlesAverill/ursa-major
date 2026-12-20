(** * Ursa Major: lifting the back end to the device products

    [kasm_fsim]: a big-step simulation [cc_compcert] from [L1] (C
    interface) to [L2] (assembly) lifts to one from [L1] next to the
    value-level units to [L2] next to the Kôika circuits. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant.
Require Import KIR KIRwf RTLtoKIR RTLtoKIRproof HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnit.
Require Import UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaVRel UrsaKAsm.
Require Asm.

Local Open Scope Z_scope.

(** ** Worlds of [cc_compcert] *)

Definition gw_j (gw: GS.gworld cc_compcert) : meminj :=
  match gw with (_, (_, (w, _))) => injp_mi w end.

Definition wj (wa: GS.ccworld cc_compcert) : meminj := gw_j (get wa).

Lemma gw_acci_incr (gw gw': GS.gworld cc_compcert):
  gw *-> gw' -> inject_incr (gw_j gw) (gw_j gw').
Proof.
  destruct gw as [? [? [wj we]]], gw' as [? [? [wj' we']]].
  intros [_ [_ [A _]]]. cbn in A |- *. inv A. auto.
Qed.

Lemma gw_acce_incr (gw gw': GS.gworld cc_compcert):
  gw o-> gw' -> inject_incr (gw_j gw) (gw_j gw').
Proof.
  destruct gw as [? [? [wj we]]], gw' as [? [? [wj' we']]].
  intros [_ [_ [A _]]]. cbn in A |- *. inv A. auto.
Qed.

Lemma gw_acce_refl (gw: GS.gworld cc_compcert): gw o-> gw.
Proof.
  destruct gw as [u1 [u2 [wj we]]]. destruct u1, u2. repeat split; cbn; try exact I; reflexivity.
Qed.

(** ** Locations at the C/assembly boundary *)

Lemma make_locset_rs_lessdef rs rs' m m' sp sp' l:
  (forall r, Val.lessdef (rs r) (rs' r)) -> Mem.extends m m' -> Val.lessdef sp sp' ->
  Val.lessdef (make_locset_rs rs m sp l) (make_locset_rs rs' m' sp' l).
Proof.
  intros RS ME SP. destruct l as [r|sl ofs ty]; [cbn; auto|]. destruct sl; try (cbn; auto; fail).
  unfold make_locset_rs, Mach.load_stack.
  set (o := Ptrofs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)).
  assert (A: Val.lessdef (Val.offset_ptr sp o) (Val.offset_ptr sp' o)) by (inv SP; cbn; auto).
  destruct (Mem.loadv (chunk_of_type ty) m (Val.offset_ptr sp o)) as [v|] eqn:LD.
  - destruct (Mem.loadv_extends _ _ _ _ _ _ ME LD A) as (v' & LD' & V).
    rewrite LD'. exact V.
  - constructor.
Qed.

Lemma inject_lessdef_compose j v1 v2 v3:
  Val.inject j v1 v2 -> Val.lessdef v2 v3 -> Val.inject j v1 v3.
Proof. intros A B. inv B; auto. inv A; auto. Qed.

Local Transparent Archi.ptr64.

Lemma loc_result_one sg: exists r, loc_result sg = One r /\ is_callee_save r = false.
Proof.
  unfold loc_result. change Archi.ptr64 with true. cbn iota. unfold loc_result_64.
  destruct (proj_sig_res sg); eexists; split; reflexivity.
Qed.

Lemma asm_ret_res sg v rs:
  rs_getpair (map_rpair Asm.preg_of (loc_result sg)) (asm_ret sg v rs) = v.
Proof.
  destruct (loc_result_one sg) as (r & E & _). unfold asm_ret. rewrite E. cbn.
  rewrite Asm.Pregmap.gso. apply Asm.Pregmap.gss. apply Asmgenproof0.preg_of_not_PC.
Qed.

Lemma asm_ret_other sg v rs r r0:
  loc_result sg = One r0 -> r <> Asm.PC -> r <> Asm.preg_of r0 ->
  asm_ret sg v rs r = rs r.
Proof.
  intros E N1 N2. unfold asm_ret. rewrite E. cbn.
  rewrite Asm.Pregmap.gso by auto. rewrite Asm.Pregmap.gso by auto. reflexivity.
Qed.

Lemma asm_ret_lessdef sg v rs rs':
  (forall r, Val.lessdef (rs r) (rs' r)) ->
  forall r, Val.lessdef (asm_ret sg v rs r) (asm_ret sg v rs' r).
Proof.
  intros RS r. destruct (loc_result_one sg) as (r0 & E & _).
  unfold asm_ret. rewrite E. cbn. unfold Asm.Pregmap.set.
  destruct (Asm.PregEq.eq r Asm.PC); auto.
  destruct (Asm.PregEq.eq r (Asm.preg_of r0)); auto.
Qed.

Lemma getpair_lessdef (ls ls': loc -> val) p:
  (forall l, Val.lessdef (ls l) (ls' l)) -> Val.lessdef (Locmap.getpair p ls) (Locmap.getpair p ls').
Proof.
  intros L. destruct p; cbn; auto. apply Val.longofwords_lessdef; auto.
Qed.

Lemma args_inject_lessdef j args l (ls ls': loc -> val):
  Val.inject_list j args (List.map (fun p => Locmap.getpair p ls) l) ->
  (forall l, Val.lessdef (ls l) (ls' l)) ->
  Val.inject_list j args (List.map (fun p => Locmap.getpair p ls') l).
Proof.
  revert args. induction l as [|p l IH]; intros args A L; inv A; constructor; auto.
  eapply inject_lessdef_compose; eauto. apply getpair_lessdef; auto.
Qed.

Lemma wj_eq a b c d e j m tm Hm sg rs w4:
  wj (a, (b, (c, (d, (e, (cajw (injpw j m tm Hm) sg rs, w4)))))) = j.
Proof. reflexivity. Qed.

(** An MMIO call (or any call through a symbol) across [cc_compcert]:
    the C view of the assembly query, and the replies that are related. *)
Lemma cc_compcert_call wa se1 se2 q1 q2 id b1:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  cq_vf q1 = Vptr b1 Ptrofs.zero ->
  Genv.find_symbol se1 id = Some b1 ->
  exists b2 rs2 m2,
    q2 = (rs2, m2) /\ rs2 Asm.PC = Vptr b2 Ptrofs.zero /\
    Genv.find_symbol se2 id = Some b2 /\
    Val.inject_list (wj wa) (cq_args q1) (asm_args (cq_sg q1) rs2 m2) /\
    Mem.inject (wj wa) (cq_mem q1) m2 /\
    (forall v1 v2, Val.inject (wj wa) v1 v2 -> Val.has_type v1 (proj_sig_res (cq_sg q1)) ->
       GS.match_reply cc_compcert wa (cr v1 (cq_mem q1)) (asm_ret (cq_sg q1) v2 rs2, m2)).
Proof.
  destruct wa as [se [w1 [se' [w2 [se'' [w3 w4]]]]]].
  intros SE Q VF SYM. cbn in SE, Q.
  destruct w1 as [ge m0], w2 as [se0 sg0].
  destruct SE as [SE1 [SE2 [SE3 SE4]]]. subst. inv SE1. inv SE2.
  destruct Q as (q3 & Q1 & q4 & Q2 & q5 & Q3 & Q4). inv Q1. inv Q2.
  match goal with H: sound_query _ _ _ |- _ => inv H end.
  match goal with H: _ = cq_sg _ /\ _ |- _ => destruct H as [ESG _] end. cbn in ESG. subst sg0.
  inv Q3. destruct q2 as [rs2 m2]. destruct Q4 as (RS & PCD & MM). cbn in VF. subst vf.
  inv MM. rename Hm0 into HE.
  assert (RSL: forall r, Val.lessdef (rs r) (rs2 r)).
  { intros r. apply val_inject_id. apply RS. }
  cbn in SE3. inv SE3.
  match goal with H: Genv.match_stbls j _ _ |- _ => rename H into MS end.
  destruct (Genv.find_symbol_match (f := j) (se := se') (tse := se2) MS id SYM) as (b2 & F & SYM2).
  assert (TV: rs Asm.PC = Vptr b2 Ptrofs.zero).
  { match goal with H: Val.inject j (Vptr b1 Ptrofs.zero) _ |- _ => inv H end.
    match goal with H: j b1 = Some _ |- _ => rewrite F in H; inv H end.
    try rewrite Ptrofs.add_zero; auto. }
  exists b2, rs2, m2. split; [reflexivity|].
  split. { specialize (RSL Asm.PC). rewrite TV in RSL. inv RSL; auto. }
  split; [exact SYM2|].
  rewrite wj_eq. cbn [cq_args cq_sg cq_mem cr_retval cr_mem].
  split.
  { unfold asm_args. apply args_inject_lessdef with (ls := make_locset_rs rs tm (rs (Asm.IR Asm.RSP))).
    - exact H4.
    - intros l. apply make_locset_rs_lessdef; auto. }
  split. { eapply Mem.inject_extends_compose; eauto. }
  intros v1 v2 V TY. cbn.
  exists (cr v1 m0). split. { constructor. constructor. apply ro_acc_refl. }
  exists (cr v1 m0). split. { constructor. exact TY. }
  exists (asm_ret sg v2 rs, tm). split.
  - destruct (loc_result_one sg) as (r0 & E0 & CS0).
    constructor.
    + rewrite asm_ret_res. exact V.
    + intros r CS. eapply asm_ret_other; eauto.
      * apply Asmgenproof0.preg_of_not_PC.
      * intros EQ. apply Asmgenproof0.preg_of_injective in EQ. subst. congruence.
    + eapply asm_ret_other; eauto. discriminate.
      intros EQ. symmetry in EQ. apply (Asmgenproof0.preg_of_not_SP r0). auto.
    + unfold asm_ret. apply Asm.Pregmap.gss.
  - split.
    + intros r. apply val_inject_id. apply asm_ret_lessdef. auto.
    + constructor.
Qed.
