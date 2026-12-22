(** Ursa Major: a call answered with a store, across [cc_compcert].

    [UrsaKAsmProof.cc_compcert_call] relates replies that keep the
    memory.  Here the reply's memory is the query's after a store at
    related addresses, of related values: the store is a step of the
    world ([injp_acc_tl_storev], [ro_acc_store]). *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers RTL Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant.
Require Import UrsaKAsm UrsaKAsmProof.
Require Asm.

Lemma cc_compcert_store wa se1 se2 q1 rs2 m2 id b1 ch a1 a2 v1 v2 m1':
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 (rs2, m2) ->
  cq_vf q1 = Vptr b1 Ptrofs.zero ->
  Genv.find_symbol se1 id = Some b1 ->
  Mem.storev ch (cq_mem q1) a1 v1 = Some m1' ->
  Val.inject (wj wa) a1 a2 -> Val.inject (wj wa) v1 v2 ->
  exists m2' gw',
    Mem.storev ch m2 a2 v2 = Some m2' /\
    get wa o-> gw' /\ get wa *-> gw' /\ gw_j gw' = wj wa /\
    (forall r1 r2, Val.inject (wj wa) r1 r2 -> Val.has_type r1 (proj_sig_res (cq_sg q1)) ->
       GS.match_reply cc_compcert (set wa gw') (cr r1 m1') (asm_ret (cq_sg q1) r2 rs2, m2')).
Proof.
  destruct wa as [se [w1 [se' [w2 [se'' [w3 w4]]]]]].
  intros SE Q VF SYM ST IA IV. cbn in SE, Q.
  destruct w1 as [ge m0], w2 as [se0 sg0].
  destruct SE as [SE1 [SE2 [SE3 SE4]]]. subst. inv SE1. inv SE2.
  destruct Q as (q3 & Q1 & q4 & Q2 & q5 & Q3 & Q4). inv Q1. inv Q2.
  match goal with H: sound_query _ _ _ |- _ => inv H end.
  match goal with H: _ = cq_sg _ /\ _ |- _ => destruct H as [ESG _] end. cbn in ESG. subst sg0.
  inv Q3. destruct Q4 as (RS & PCD & MM). cbn in VF. subst vf.
  inv MM. match goal with H: Mem.extends tm m2 |- _ => rename H into HE end.
  assert (RSL: forall r, Val.lessdef (rs r) (rs2 r)).
  { intros r. apply val_inject_id. apply RS. }
  rewrite wj_eq in IA, IV |- *. cbn [cq_mem cq_sg] in ST |- *.
  exploit Mem.storev_mapped_inject; [exact Hm | exact ST | exact IA | exact IV |]. intros (tm' & ST' & MI').
  destruct (Mem.storev_extends ch tm m2 a2 v2 tm' a2 v2 HE ST' (Val.lessdef_refl _) (Val.lessdef_refl _))
    as (m2' & ST2 & ME').
  exists m2', (tt, (tt, (injpw j m1' tm' MI', extw tm' m2' ME'))).
  assert (TL: injp_acc_tl (injpw j m0 tm Hm) (injpw j m1' tm' MI')) by (eapply injp_acc_tl_storev; eauto).
  assert (EI: ext_acci (extw tm m2 HE) (extw tm' m2' ME')).
  { eapply ext_acci_storev; [exact ST' | exact ST2 | apply Val.lessdef_refl]. }
  split; [exact ST2|]. split; [|split; [|split]].
  - split; [exact I|]. split; [exact I|]. split.
    + eapply injp_acc_tl_e, injp_acc_tl_storev; [exact ST | exact ST' | exact IA].
    + cbn. inv EI. constructor; auto.
  - split; [exact I|]. split; [exact I|]. split.
    + eapply injp_acc_tl_i, injp_acc_tl_storev; [exact ST | exact ST' | exact IA].
    + eapply ext_acci_storev; [exact ST' | exact ST2 | apply Val.lessdef_refl].
  - reflexivity.
  - intros r1 r2 V TY.
    exists (cr r1 m1'). split.
    { constructor. constructor. destruct a1; try discriminate. eapply ro_acc_store. eapply Mem.storev_store. exact ST. }
    exists (cr r1 m1'). split. { constructor. exact TY. }
    exists (asm_ret sg r2 rs, tm'). split.
    + destruct (loc_result_one sg) as (r0 & E0 & CS0).
      constructor.
      * rewrite asm_ret_res. exact V.
      * intros r CS. eapply asm_ret_other; eauto.
        -- apply Asmgenproof0.preg_of_not_PC.
        -- intros EQ. apply Asmgenproof0.preg_of_injective in EQ. subst. congruence.
      * eapply asm_ret_other; eauto. discriminate.
        intros EQ. symmetry in EQ. apply (Asmgenproof0.preg_of_not_SP r0). auto.
      * unfold asm_ret. apply Asm.Pregmap.gss.
    + split.
      * intros r. apply val_inject_id. apply asm_ret_lessdef. auto.
      * constructor.
Qed.
