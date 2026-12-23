(** * Ursa Major: the bus that does not wait, at the assembly level

    [UrsaBus.nbproduct] for the assembly program ([nbproduct_asm]): it is
    deterministic for each timing ([nbproduct_asm_determinate]), and the
    back end carries the simulation to it ([nbasm_fsim]), as
    [UrsaValues.vasm_fsim] does for units that the CPU waits for. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers RTL Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant.
Require Import KIR KIRwf RTLtoKIR RTLtoKIRproof HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnit.
Require Import UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaVRel UrsaKAsm UrsaKAsmProof.
Require Import HWFast HWFast0 HWFast0proof HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift.
Require Import UrsaKAsmStore.
Require KoikaUnit.
Require Asm.
From Stdlib Require Import Classical.


Require Import UrsaValues UrsaPoll UrsaBus.

Local Open Scope Z_scope.

Section NBASM.

Variable H: int -> option function.
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.

Inductive vbusy_asm (se: Genv.symtbl) : vdev -> query Asm.li_asm -> reply Asm.li_asm -> Prop :=
  | vbusy_asm_intro d b rs m v m':
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      vbusy H se d (cview b (mmio_read_sig MK_i64) rs m) (cr v m') ->
      vbusy_asm se d (rs, m) (asm_ret (mmio_read_sig MK_i64) v rs, m').

Section PRODUCT.

Variable L: semantics Asm.li_asm Asm.li_asm.

Definition nbstate_asm : Type := (Smallstep.state L * vdev * timing)%type.

Inductive nbstep_asm (se: Genv.symtbl) : nbstate_asm -> trace -> nbstate_asm -> Prop :=
  | nbstep_asm_internal s t s' d o:
      Step (L se) s t s' -> nbstep_asm se (s, d, o) t (s', d, o)
  | nbstep_asm_tick s q d d' o:
      at_external (L se) s q -> o O = O -> vtick_asm tick2 se d q d' ->
      nbstep_asm se (s, d, o) E0 (s, d', tnext o)
  | nbstep_asm_busy s q r s' d (o: timing) n:
      at_external (L se) s q -> o O = Datatypes.S n -> vbusy_asm se d q r -> after_external (L se) s r s' ->
      nbstep_asm se (s, d, o) E0 (s', d, tless o)
  | nbstep_asm_mmio s q r s' d d' o:
      at_external (L se) s q -> vans_asm ans2 se d q r d' -> after_external (L se) s r s' ->
      nbstep_asm se (s, d, o) E0 (s', d', o).

Variable o: timing.

Definition nbproduct_asm : semantics (li_dev Asm.li_asm vdev) (li_dev Asm.li_asm vdev) :=
  {| skel := skel L;
     state := nbstate_asm;
     activate se :=
       {| genvtype := unit;
          step _ := nbstep_asm se;
          valid_query (q: query (li_dev Asm.li_asm vdev)) := valid_query (L se) (fst q);
          initial_state q (s: nbstate_asm) := vinitial L se q (fst s) /\ snd s = o;
          at_external (s: nbstate_asm) q := vat_external L se (fst s) q;
          after_external (s: nbstate_asm) r (s': nbstate_asm) := vafter_external L se (fst s) r (fst s') /\ snd s' = snd s;
          final_state (s: nbstate_asm) r := vfinal L se (fst s) r;
          globalenv := tt |} |}.

Lemma nbasm_star se s t s' d o1: Star (L se) s t s' -> Star (nbproduct_asm se) (s, d, o1) t (s', d, o1).
Proof.
  induction 1 as [| s1 t1 s2 t2 s3 t0 H1 H2 IH Ht]; [apply star_refl|].
  apply star_step with (t1 := t1) (s2 := (s2, d, o1)) (t2 := t2); auto. cbn. apply nbstep_asm_internal; auto.
Qed.

Lemma nbasm_plus se s t s' d o1: Plus (L se) s t s' -> Plus (nbproduct_asm se) (s, d, o1) t (s', d, o1).
Proof.
  destruct 1 as [s1 t1 s2 t2 s3 t0 H1 H2 Ht].
  apply plus_left with (t1 := t1) (s2 := (s2, d, o1)) (t2 := t2); auto.
  cbn. apply nbstep_asm_internal; auto. apply nbasm_star; auto.
Qed.

(** ** It is deterministic *)

Hypothesis LDET: determinate L.
Variable used: Prop.   (* there are units *)
Hypothesis tick_used: forall se d q d', tick2 se d q d' -> used.
Hypothesis ans_used: forall se d q r d', ans2 se d q r d' -> used.
Hypothesis read_inj: used -> forall k1 k2, mmio_read_ident k1 = mmio_read_ident k2 -> k1 = k2.
Hypothesis write_inj: used -> forall k1 k2, mmio_write_ident k1 = mmio_write_ident k2 -> k1 = k2.
Hypothesis read_write: used -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.
Hypothesis tick_det: forall se d q d1 d2, tick2 se d q d1 -> tick2 se d q d2 -> d1 = d2.
Hypothesis ans_det: forall se d q r1 r2 d1 d2,
  ans2 se d q r1 d1 -> ans2 se d q r2 d2 -> r1 = r2 /\ d1 = d2.
Hypothesis tick_ans: forall se d q r d1 d2, tick2 se d q d1 -> ans2 se d q r d2 -> False.

Hypothesis busy_used: forall se d q r, vbusy H se d q r -> used.
Hypothesis busy_ans: forall se d q r r' d', vbusy H se d q r -> ans2 se d q r' d' -> False.

Lemma vbusy_asm_det se d q r1 r2: vbusy_asm se d q r1 -> vbusy_asm se d q r2 -> r1 = r2.
Proof.
  intros A1 A2. inv A1. inv A2.
  match goal with B1: vbusy _ _ _ (cview ?b1 _ _ _) _, B2: vbusy _ _ _ (cview ?b2 _ _ _) _ |- _ =>
    assert (b1 = b2) by congruence; subst; inversion B1; inversion B2; subst end.
  congruence.
Qed.

Lemma vbusy_vans_asm se d q r r' d': vbusy_asm se d q r -> vans_asm ans2 se d q r' d' -> False.
Proof.
  intros B A. inv B. inv A;
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: _ = Vptr ?b1 _, X1: vbusy _ _ _ (cview ?b1 _ _ _) _,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: _ = Vptr ?b2 _, X2: ans2 _ _ (cview ?b2 _ _ _) _ _ |- _ =>
      destruct (same_ident _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      pose proof (busy_used _ _ _ _ X1) as US;
      first [ apply (read_inj US) in E; subst; exact (busy_ans _ _ _ _ _ _ X1 X2)
            | exact (read_write US _ _ E) ]
  end.
Qed.

Lemma vbusy_asm_mmio se d q r: vbusy_asm se d q r -> mmio_asm se q.
Proof. intros T; inv T. eapply mmio_asm_read; eauto. Qed.

Theorem nbproduct_asm_determinate: determinate nbproduct_asm.
Proof.
  pose proof (fun se d q => vtick_asm_det tick2 used tick_used read_inj tick_det se d q) as TD.
  pose proof (fun se d q => vans_asm_det ans2 used ans_used read_inj write_inj read_write ans_det se d q) as AD.
  pose proof (fun se d q => vtick_vans_asm tick2 ans2 used tick_used read_inj read_write tick_ans se d q) as TA.
  intros se. specialize (LDET se). destruct LDET as [D1 D2 D3 D4 D5 D6 D7 D8 D9].
  assert (NS: forall s q t s', at_external (L se) s q -> Step (L se) s t s' -> False).
  { intros s q t s' A B. eapply D4; eauto. }
  constructor; cbn.
  - intros s t1 s1 t2 s2 S1 S2. inv S1; inv S2; try (exfalso; eauto; fail);
    try (match goal with A: at_external _ ?s ?q, B: at_external _ ?s ?q' |- _ =>
           tryif constr_eq A B then fail else (assert (q' = q) by eauto; subst q') end);
    try (exfalso; congruence); try (exfalso; eauto using vbusy_vans_asm; fail).
    + match goal with A: Step _ _ _ _, B: Step _ _ _ _ |- _ =>
        tryif constr_eq A B then fail else destruct (D1 _ _ _ _ _ A B) as [M E] end.
      split; auto. intros EQ. rewrite (E EQ). auto.
    + split; [constructor|]. intros _. f_equal. f_equal. eapply TD; eauto.
    + split; [constructor|]. intros _.
      match goal with A: vbusy_asm _ _ _ ?r1, B: vbusy_asm _ _ _ ?r2 |- _ =>
        tryif constr_eq A B then fail else (assert (r2 = r1) by (eapply vbusy_asm_det; eauto); subst r2) end.
      f_equal. f_equal. eauto.
    + split; [constructor|]. intros _.
      match goal with X1: vans_asm _ _ _ _ ?r1 _, X2: vans_asm _ _ _ _ ?r2 _ |- _ =>
        tryif constr_eq X1 X2 then fail else destruct (AD _ _ _ _ _ _ _ X1 X2) as [-> ->] end.
      f_equal. f_equal. eauto.
  - intros s t s' S1. inv S1; cbn; auto. eapply D2; eauto.
  - intros q [[s1 d1] o1] [[s2 d2] o2] [I1 E1] [I2 E2]. cbn [fst snd] in *. subst. inv I1. inv I2. f_equal. f_equal. eauto.
  - intros [[s d] o1] q A t s' S1. cbn [fst] in A. inv A. inv S1; eauto.
    + match goal with N: ~ mmio_asm _ ?q, B: at_external _ s ?q' |- _ => assert (q' = q) by eauto; subst q'; apply N end.
      eauto using vtick_asm_mmio.
    + match goal with N: ~ mmio_asm _ ?q, B: vbusy_asm _ _ ?q' _ |- _ => assert (q' = q) by eauto; subst q'; apply N end.
      eauto using vbusy_asm_mmio.
    + match goal with N: ~ mmio_asm _ ?q, B: vans_asm _ _ _ ?q' _ _ |- _ => assert (q' = q) by eauto; subst q'; apply N end.
      eauto using vans_asm_mmio.
  - intros [[s d] o1] q1 q2 A1 A2. cbn [fst] in *. inv A1. inv A2. f_equal. eauto.
  - intros [[s d] o1] r [[s1 d1] o2] [[s2 d2] o3] [A1 E1] [A2 E2]. cbn [fst snd] in *. subst. inv A1. inv A2. f_equal. f_equal. eauto.
  - intros [[s d] o1] r F t s' S1. cbn [fst] in F. inv F. inv S1; eauto. eapply D7; eauto.
  - intros [[s d] o1] r q F A. cbn [fst] in *. inv F. inv A. eauto.
  - intros [[s d] o1] r1 r2 F1 F2. cbn [fst] in *. inv F1. inv F2. f_equal. eauto.
Qed.

End PRODUCT.
End NBASM.

(** ** The answer BUSY, through the compiler *)

Lemma vbusy_lift H wa se1 se2 q1 q2 r1 d d2:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vbusy H se1 d q1 r1 -> drelv (wj wa) d d2 ->
  exists r2 gw', vbusy_asm H se2 d2 q2 r2 /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv (gw_j gw') d d2 /\ GS.match_reply cc_compcert (set wa gw') r1 r2.
Proof.
  intros SE Q SIG A DI. inv A.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1 end.
  edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
  assert (ESG: sg = mmio_read_sig MK_i64) by (exact (SIG MK_i64 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  exists (asm_ret (mmio_read_sig MK_i64) busy_reply rs2, m2), (get wa).
  split; [|split; [|split; [|split]]].
  - eapply vbusy_asm_intro; eauto. unfold cview. rewrite ARGS.
    econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
  - apply gw_acce_refl.
  - reflexivity.
  - exact DI.
  - rewrite set_get. apply REP; [constructor | exact I].
Qed.

(** ** The forward simulation *)

Section LIFT.

Variables tick1 tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variables ans1 ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable H: int -> option function.
Variable used: Prop.
Hypothesis tick1_used: forall se d q d', tick1 se d q d' -> used.
Hypothesis ans1_used: forall se d q r d', ans1 se d q r d' -> used.

Hypothesis dev_tick: forall wa se1 se2 q1 q2 d d' k,
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  tick1 se1 d q1 d' -> drelv (wj wa) d k ->
  exists k', vtick_asm tick2 se2 k q2 k' /\ drelv (wj wa) d' k'.
Hypothesis dev_answer: forall wa se1 se2 q1 q2 r1 d d' k,
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  ans1 se1 d q1 r1 d' -> drelv (wj wa) d k ->
  exists r2 k' gw', vans_asm ans2 se2 k q2 r2 k' /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv (gw_j gw') d' k' /\ GS.match_reply cc_compcert (set wa gw') r1 r2.

Hypothesis busy_used: forall se d q r, vbusy H se d q r -> used.

Variable L1: semantics li_c li_c.
Variable L2: semantics Asm.li_asm Asm.li_asm.

Hypothesis ext_nostep: forall se s q t s',
  at_external (L1 se) s q -> Step (L1 se) s t s' -> False.
Hypothesis ext_det: forall se s q q',
  at_external (L1 se) s q -> at_external (L1 se) s q' -> q = q'.
Hypothesis ext_nofinal: forall se s q r,
  at_external (L1 se) s q -> final_state (L1 se) s r -> False.
Hypothesis ext_mmio_sig: forall se s q kk b,
  used -> Genv.valid_for (skel L1) se ->
  at_external (L1 se) s q -> cq_vf q = Vptr b Ptrofs.zero ->
  (Genv.find_symbol se (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
  (Genv.find_symbol se (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk).

Theorem nbasm_fsim o0:
  GS.forward_simulation cc_compcert L1 L2 ->
  GS.forward_simulation cc_compcert_v (nbproduct H tick1 ans1 L1 o0) (nbproduct_asm H tick2 ans2 L2 o0).
Proof.
  intros [FS]. destruct FS as [ind ord ms SK LTS WFo]. constructor.
  set (PM := fun se1 se2 wb gw (i: ind) (p1: nbstate L1) (p2: nbstate_asm L2) =>
    let '(s1, d, o1) := p1 in let '(s2, k, o2) := p2 in o1 = o2 /\
    ((exists gw', gw *-> gw' /\ ms se1 se2 wb gw' i s1 s2 /\ drelv (gw_j gw') d k)
    \/ (exists wa q1 q2, gw *-> get wa /\ at_external (L1 se1) s1 q1 /\ mmio_query se1 q1 /\
          at_external (L2 se2) s2 q2 /\ GS.match_query cc_compcert wa q1 q2 /\
          GS.match_senv cc_compcert wa se1 se2 /\ drelv (wj wa) d k /\
          forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply cc_compcert (set wa gw2) r1 r2 ->
          after_external (L1 se1) s1 r1 s1' ->
          exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2'))).
  apply GS.Forward_simulation with (fsim_order := ord) (fsim_match_states := PM); auto.
  intros se1 se2 wb Hse VF. specialize (LTS se1 se2 wb Hse VF) as FP.
  (* the external calls of the source, as seen through the back end *)
  assert (EXT: forall gw i s1 s2 q1, ms se1 se2 wb gw i s1 s2 -> at_external (L1 se1) s1 q1 ->
            exists wa q2, at_external (L2 se2) s2 q2 /\ gw *-> get wa /\
            GS.match_query cc_compcert wa q1 q2 /\ GS.match_senv cc_compcert wa se1 se2 /\
            forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply cc_compcert (set wa gw2) r1 r2 ->
            after_external (L1 se1) s1 r1 s1' ->
            exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2').
  { intros gw i s1 s2 q1 M AT.
    destruct (GS.fsim_match_external FP gw i s1 s2 q1 M AT)
      as (wa & q2 & AT2 & ACC & MQ & MS & CONT).
    exists wa, q2. repeat (split; auto).
    intros gw2 r1 r2 s1' ACE MR AFT. eapply CONT; eauto. }
  constructor.
  - (* valid queries *)
    intros [q1 d] [q2 k] [Hq _]. cbn. eapply GS.fsim_match_valid_query; eauto.
  - (* initial states *)
    intros [q1 d] [q2 k] [[s1 d'] o] [Hq R] [INIT EO] Hse'. cbn [fst snd] in *. subst o. inv INIT.
    edestruct (GS.fsim_match_initial_states FP) as (i & s2 & INIT2 & M); eauto.
    exists i, (s2, k, o0). split.
    + split; [constructor; auto | reflexivity].
    + split; [reflexivity|]. left. exists (get wb). split; [reflexivity|]. split; auto.
  - (* final states *)
    intros gw i [[s1 d] o1] [[s2 k] o2] r1 [EO M] F. subst o2. cbn [fst snd] in *. inv F.
    destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
    + edestruct (GS.fsim_match_final_states FP) as (r2 & gw'' & F2 & A1 & A2 & MR); eauto.
      exists (r2, k), gw''. split; [constructor; auto|]. split; auto. split; [etransitivity; eauto|].
      split; [exact MR|]. cbn [snd]. rewrite wj_set.
      eapply drelv_incr; [eapply gw_acci_incr; eauto | exact R].
    + exfalso. eauto.
  - (* external calls *)
    intros gw i [[s1 d] o1] [[s2 k] o2] qd [EO M] X. subst o2. cbn [fst snd] in *. inv X.
    destruct M as [(gw' & ACC & M & R) | (wa & q1' & q2 & _ & AT & MM & _)].
    + match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        rename A into AT; rename N into NM; rename q into q1 end.
      destruct (GS.fsim_match_external FP gw' i s1 s2 q1 M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
      exists wa, (q2, k). split.
      { constructor; auto. intros MM2. apply NM. eapply cc_compcert_mmio_reflect; eauto. }
      split; [etransitivity; eauto|]. split.
      { split; [exact MQ|]. eapply drelv_incr; [eapply gw_acci_incr; eauto | exact R]. }
      split; auto.
      intros [r1 d'] [r2 k'] [[s1' d''] o1'] gw'' ACC' [MR R'] [AFT EO']. cbn [fst snd] in *. subst o1'. inv AFT.
      match goal with A: after_external _ s1 r1 s1' |- _ => rename A into AFT end.
      edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
      exists i', (s2', k', o1). split; [split; [constructor; auto | reflexivity]|].
      split; [reflexivity|]. left. exists gw''. split; [reflexivity|]. split; auto.
      cbn [snd] in R'. rewrite wj_set in R'. exact R'.
    + exfalso. match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        assert (q = q1') by eauto; subst; auto end.
  - (* steps *)
    intros [[s1 d] o1] t [[s1' d'] o1'] STEP gw i [[s2 k] o2] [EO M]. subst o2. inv STEP.
    + (* a step of the program *)
      match goal with A: Step _ s1 t s1' |- _ => rename A into ST end.
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
      * edestruct (GS.fsim_simulation FP) as (i' & s2' & STEPS & M'); eauto.
        exists i', (s2', k, o1'). split.
        { destruct STEPS as [P | [S O]].
          - left. apply nbasm_plus; auto.
          - right. split; auto. apply nbasm_star; auto. }
        split; [reflexivity|]. left. exists gw'. auto.
      * exfalso. eauto.
    + (* a clock cycle of a unit *)
      match goal with A: at_external _ s1' ?q, T: tick1 _ _ ?q _ |- _ =>
        rename A into AT; rename T into TK; rename q into q end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk).
      { intros kk b E S. exact (proj1 (ext_mmio_sig se1 s1' _ kk b (tick1_used _ _ _ _ TK) VF AT E) S). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1' s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (dev_tick wa se1 se2 q q2 d d' k) as (k' & KT & R'); eauto.
        { eapply drelv_incr; [eapply gw_acci_incr; eauto | exact R]. }
        exists i, (s2, k', tnext o1). split.
        { left. apply plus_one. cbn. eapply nbstep_asm_tick; eauto. }
        split; [reflexivity|]. right. exists wa, q, q2. split; [etransitivity; eauto|]. auto 10.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_tick wa se1 se2 q q2 d d' k) as (k' & KT & R'); eauto.
        exists i, (s2, k', tnext o1). split.
        { left. apply plus_one. cbn. eapply nbstep_asm_tick; eauto. }
        split; [reflexivity|]. right. exists wa, q, q2. auto 10.
    + (* a read of the status of a busy unit *)
      match goal with A: at_external _ s1 ?q, T: vbusy _ _ _ ?q ?r,
                      F: after_external _ s1 ?r s1' |- _ =>
        rename A into AT; rename T into BS; rename F into AFT; rename q into q; rename r into r1 end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk).
      { intros kk b E S. exact (proj1 (ext_mmio_sig se1 s1 q kk b (busy_used _ _ _ _ BS) VF AT E) S). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1 s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (vbusy_lift H wa se1 se2 q q2 r1 d' k) as (r2 & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        { eapply drelv_incr; [eapply gw_acci_incr; eauto | exact R]. }
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k, tless o1). split.
        { left. apply plus_one. cbn. eapply nbstep_asm_busy; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|]; etransitivity; [exact ACC2|exact AI2]|]. split; auto.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (vbusy_lift H wa se1 se2 q q2 r1 d' k) as (r2 & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k, tless o1). split.
        { left. apply plus_one. cbn. eapply nbstep_asm_busy; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|exact AI2]|]. auto.
    + (* an access to a unit's registers *)
      match goal with A: at_external _ s1 ?q, T: ans1 _ _ ?q ?r _,
                      F: after_external _ s1 ?r s1' |- _ =>
        rename A into AT; rename T into AN; rename F into AFT; rename q into q; rename r into r1 end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
                (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk)).
      { intros kk b E. exact (ext_mmio_sig se1 s1 q kk b (ans1_used _ _ _ _ _ AN) VF AT E). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1 s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (dev_answer wa se1 se2 q q2 r1 d d' k) as (r2 & k' & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        { eapply drelv_incr; [eapply gw_acci_incr; eauto | exact R]. }
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k', o1'). split.
        { left. apply plus_one. cbn. eapply nbstep_asm_mmio; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|]; etransitivity; [exact ACC2|exact AI2]|]. split; auto.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_answer wa se1 se2 q q2 r1 d d' k) as (r2 & k' & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k', o1'). split.
        { left. apply plus_one. cbn. eapply nbstep_asm_mmio; eauto. }
        split; [reflexivity|]. left. exists gw2. split; [etransitivity; [exact ACC|exact AI2]|]. auto.
Qed.

End LIFT.
