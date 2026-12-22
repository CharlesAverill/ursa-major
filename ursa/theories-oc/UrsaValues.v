(** * Ursa Major: the assembly program next to the value-level units

    [kproduct_asm] runs the assembly program next to the circuits.  Where
    the program reads a register of a circuit, it gets any value that the
    register's bits encode: this is what a forward simulation needs, but
    the system is then not deterministic.  Here the program runs next to
    the value-level units, of which the circuits are implementations
    ([UrsaLayer3.tick_sim], [UrsaFastLift.tick_sim_f]).  This system is
    deterministic ([vproduct_asm_determinate]), so the forward simulation
    ([vasm_fsim]) gives a backward one ([UrsaBackward]). *)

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


Local Open Scope Z_scope.

(** ** The system *)

Section VASM.

(** The units' clock cycles and answers, as relations on the C view of
    the calls. *)
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.

Inductive vtick_asm (se: Genv.symtbl) : vdev -> query Asm.li_asm -> vdev -> Prop :=
  | vtick_asm_intro d b rs m d' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      tick2 se d (cview b (mmio_read_sig kk) rs m) d' ->
      vtick_asm se d (rs, m) d'.

Inductive vans_asm (se: Genv.symtbl) : vdev -> query Asm.li_asm -> reply Asm.li_asm -> vdev -> Prop :=
  | vans_asm_read d b rs m v m' d' kk:
      Genv.find_symbol se (mmio_read_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      ans2 se d (cview b (mmio_read_sig kk) rs m) (cr v m') d' ->
      vans_asm se d (rs, m) (asm_ret (mmio_read_sig kk) v rs, m') d'
  | vans_asm_write d b rs m v m' d' kk:
      Genv.find_symbol se (mmio_write_ident kk) = Some b ->
      rs Asm.PC = Vptr b Ptrofs.zero ->
      ans2 se d (cview b (mmio_write_sig kk) rs m) (cr v m') d' ->
      vans_asm se d (rs, m) (asm_ret (mmio_write_sig kk) v rs, m') d'.

Section PRODUCT.

Variable L: semantics Asm.li_asm Asm.li_asm.

Definition vstate : Type := (Smallstep.state L * vdev)%type.

Section WITH_SE.

Variable se: Genv.symtbl.

Inductive vstep : vstate -> trace -> vstate -> Prop :=
  | vstep_internal s t s' d:
      Step (L se) s t s' -> vstep (s, d) t (s', d)
  | vstep_tick s q d d':
      at_external (L se) s q -> vtick_asm se d q d' -> vstep (s, d) E0 (s, d')
  | vstep_mmio s q r s' d d':
      at_external (L se) s q -> vans_asm se d q r d' -> after_external (L se) s r s' ->
      vstep (s, d) E0 (s', d').

Inductive vinitial : query (li_dev Asm.li_asm vdev) -> vstate -> Prop :=
  | vinitial_intro q s d: initial_state (L se) q s -> vinitial (q, d) (s, d).

Inductive vat_external : vstate -> query (li_dev Asm.li_asm vdev) -> Prop :=
  | vat_external_intro s d q:
      at_external (L se) s q -> ~ mmio_asm se q -> vat_external (s, d) (q, d).

Inductive vafter_external : vstate -> reply (li_dev Asm.li_asm vdev) -> vstate -> Prop :=
  | vafter_external_intro s d r d' s':
      after_external (L se) s r s' -> vafter_external (s, d) (r, d') (s', d').

Inductive vfinal : vstate -> reply (li_dev Asm.li_asm vdev) -> Prop :=
  | vfinal_intro s d r: final_state (L se) s r -> vfinal (s, d) (r, d).

End WITH_SE.

Definition vproduct_asm : semantics (li_dev Asm.li_asm vdev) (li_dev Asm.li_asm vdev) :=
  {| skel := skel L;
     state := vstate;
     activate se :=
       {| genvtype := unit;
          step _ := vstep se;
          valid_query (q: query (li_dev Asm.li_asm vdev)) := valid_query (L se) (fst q);
          initial_state := vinitial se;
          at_external := vat_external se;
          after_external := vafter_external se;
          final_state := vfinal se;
          globalenv := tt |} |}.

Lemma vproduct_star se s t s' d:
  Star (L se) s t s' -> Star (vproduct_asm se) (s, d) t (s', d).
Proof.
  induction 1 as [| s1 t1 s2 t2 s3 t0 H1 H2 IH Ht].
  - apply star_refl.
  - apply star_step with (t1 := t1) (s2 := (s2, d)) (t2 := t2); auto.
    cbn. apply vstep_internal; auto.
Qed.

Lemma vproduct_plus se s t s' d:
  Plus (L se) s t s' -> Plus (vproduct_asm se) (s, d) t (s', d).
Proof.
  destruct 1 as [s1 t1 s2 t2 s3 t0 H1 H2 Ht].
  apply plus_left with (t1 := t1) (s2 := (s2, d)) (t2 := t2); auto.
  cbn. apply vstep_internal; auto. apply vproduct_star; auto.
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

Lemma same_ident (se: Genv.symtbl) id1 id2 b1 b2 (rs: Asm.regset):
  Genv.find_symbol se id1 = Some b1 -> Genv.find_symbol se id2 = Some b2 ->
  rs Asm.PC = Vptr b1 Ptrofs.zero -> rs Asm.PC = Vptr b2 Ptrofs.zero -> id1 = id2 /\ b1 = b2.
Proof.
  intros F1 F2 P1 P2. assert (b1 = b2) by congruence. subst b2. split; auto.
  eapply Genv.find_symbol_injective; eauto.
Qed.

Lemma vtick_asm_det se d q d1 d2: vtick_asm se d q d1 -> vtick_asm se d q d2 -> d1 = d2.
Proof.
  intros T1 T2. inv T1. inv T2.
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: _ = Vptr ?b1 _, X1: tick2 _ _ (cview ?b1 _ _ _) d1,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: _ = Vptr ?b2 _, X2: tick2 _ _ (cview ?b2 _ _ _) d2 |- _ =>
      destruct (same_ident _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      apply (read_inj (tick_used _ _ _ _ X1)) in E; subst; exact (tick_det _ _ _ _ _ X1 X2)
  end.
Qed.

Lemma vans_asm_det se d q r1 r2 d1 d2:
  vans_asm se d q r1 d1 -> vans_asm se d q r2 d2 -> r1 = r2 /\ d1 = d2.
Proof.
  intros A1 A2. inv A1; inv A2;
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: _ = Vptr ?b1 _, X1: ans2 _ _ (cview ?b1 _ _ _) _ d1,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: _ = Vptr ?b2 _, X2: ans2 _ _ (cview ?b2 _ _ _) _ d2 |- _ =>
      destruct (same_ident _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      pose proof (ans_used _ _ _ _ _ X1) as US;
      first [ apply (read_inj US) in E | apply (write_inj US) in E
            | exfalso; exact (read_write US _ _ E) | exfalso; exact (read_write US _ _ (eq_sym E)) ];
      subst; destruct (ans_det _ _ _ _ _ _ _ X1 X2) as [R1 R2]; inv R1; auto
  end.
Qed.

Lemma vtick_vans_asm se d q r d1 d2: vtick_asm se d q d1 -> vans_asm se d q r d2 -> False.
Proof.
  intros T A. inv T. inv A;
  match goal with
  | F1: Genv.find_symbol _ ?i1 = Some ?b1, P1: _ = Vptr ?b1 _, X1: tick2 _ _ (cview ?b1 _ _ _) d1,
    F2: Genv.find_symbol _ ?i2 = Some ?b2, P2: _ = Vptr ?b2 _, X2: ans2 _ _ (cview ?b2 _ _ _) _ d2 |- _ =>
      destruct (same_ident _ _ _ _ _ _ F1 F2 P1 P2) as [E EB]; subst;
      pose proof (tick_used _ _ _ _ X1) as US;
      first [ apply (read_inj US) in E; subst; exact (tick_ans _ _ _ _ _ _ X1 X2)
            | exact (read_write US _ _ E) ]
  end.
Qed.

Lemma vtick_asm_mmio se d q d': vtick_asm se d q d' -> mmio_asm se q.
Proof. intros T; inv T. eapply mmio_asm_read; eauto. Qed.

Lemma vans_asm_mmio se d q r d': vans_asm se d q r d' -> mmio_asm se q.
Proof. intros T; inv T; [eapply mmio_asm_read | eapply mmio_asm_write]; eauto. Qed.

Theorem vproduct_asm_determinate: determinate vproduct_asm.
Proof.
  intros se. specialize (LDET se). destruct LDET as [D1 D2 D3 D4 D5 D6 D7 D8 D9].
  assert (NS: forall s q t s', at_external (L se) s q -> Step (L se) s t s' -> False).
  { intros s q t s' A B. eapply D4; eauto. }
  constructor; cbn.
  - intros s t1 s1 t2 s2 S1 S2. inv S1; inv S2; try (exfalso; eauto; fail).
    + destruct (D1 _ _ _ _ _ H H4) as [M E]. split; auto. intros EQ. rewrite (E EQ). auto.
    + assert (q0 = q) by eauto. subst. split; [constructor|]. intros _.
      rewrite (vtick_asm_det _ _ _ _ _ H0 H6). auto.
    + assert (q0 = q) by eauto. subst. exfalso. eapply vtick_vans_asm; eauto.
    + assert (q0 = q) by eauto. subst. exfalso. eapply vtick_vans_asm; eauto.
    + assert (q0 = q) by eauto. subst. split; [constructor|]. intros _.
      match goal with X1: vans_asm _ _ _ ?r1 _, X2: vans_asm _ _ _ ?r2 _ |- _ =>
        tryif constr_eq X1 X2 then fail else destruct (vans_asm_det _ _ _ _ _ _ _ X1 X2) as [-> ->] end.
      f_equal. eauto.
  - intros s t s' S1. inv S1; cbn; auto. eapply D2; eauto.
  - intros q s1 s2 I1 I2. inv I1. inv I2. f_equal. eauto.
  - intros s q A t s' S1. inv A. inv S1; eauto.
    + assert (q = q0) by eauto. subst. eauto using vtick_asm_mmio.
    + assert (q = q0) by eauto. subst. eauto using vans_asm_mmio.
  - intros s q1 q2 A1 A2. inv A1. inv A2. f_equal. eauto.
  - intros s r s1 s2 A1 A2. inv A1. inv A2. f_equal. eauto.
  - intros s r F t s' S1. inv F. inv S1; eauto. eapply D7; eauto.
  - intros s r q F A. inv F. inv A. eauto.
  - intros s r1 r2 F1 F2. inv F1. inv F2. f_equal. eauto.
Qed.

End PRODUCT.

End VASM.

(** ** The forward simulation, for any device *)

(** The convention: that of the compiler for the program, and the same
    units with values related by the world's injection. *)
Definition drelv (j: meminj) (d d2: vdev) : Prop := forall u, vunit_inject j (d u) (d2 u).

Lemma drelv_incr j j' d k: inject_incr j j' -> drelv j d k -> drelv j' d k.
Proof. intros I D u. eapply vunit_inject_incr; eauto. Qed.

Definition cc_compcert_v : GS.callconv (li_dev li_c vdev) (li_dev Asm.li_asm vdev) :=
  @GS.mk_callconv (li_dev li_c vdev) (li_dev Asm.li_asm vdev)
    (GS.ccworld cc_compcert) (GS.ccworld_world cc_compcert)
    (GS.match_senv cc_compcert)
    (fun w (q1: query (li_dev li_c vdev)) (q2: query (li_dev Asm.li_asm vdev)) =>
       GS.match_query cc_compcert w (fst q1) (fst q2) /\ drelv (wj w) (snd q1) (snd q2))
    (fun w (r1: reply (li_dev li_c vdev)) (r2: reply (li_dev Asm.li_asm vdev)) =>
       GS.match_reply cc_compcert w (fst r1) (fst r2) /\ drelv (wj w) (snd r1) (snd r2))
    (GS.match_senv_public_preserved cc_compcert)
    (GS.match_senv_valid_for cc_compcert).

Section LIFT.

Variables tick1 tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variables ans1 ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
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

Theorem vasm_fsim:
  GS.forward_simulation cc_compcert L1 L2 ->
  GS.forward_simulation cc_compcert_v (product vdev tick1 ans1 L1) (vproduct_asm tick2 ans2 L2).
Proof.
  intros [FS]. destruct FS as [ind ord ms SK LTS WFo]. constructor.
  set (PM := fun se1 se2 wb gw (i: ind) (p1: pstate vdev L1) (p2: vstate L2) =>
    let (s1, d) := p1 in let (s2, k) := p2 in
    (exists gw', gw *-> gw' /\ ms se1 se2 wb gw' i s1 s2 /\ drelv (gw_j gw') d k)
    \/ (exists wa q1 q2, gw *-> get wa /\ at_external (L1 se1) s1 q1 /\ mmio_query se1 q1 /\
          at_external (L2 se2) s2 q2 /\ GS.match_query cc_compcert wa q1 q2 /\
          GS.match_senv cc_compcert wa se1 se2 /\ drelv (wj wa) d k /\
          forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply cc_compcert (set wa gw2) r1 r2 ->
          after_external (L1 se1) s1 r1 s1' ->
          exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2')).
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
    intros [q1 d] [q2 k] [s1 d'] [Hq R] INIT Hse'. inv INIT.
    edestruct (GS.fsim_match_initial_states FP) as (i & s2 & INIT2 & M); eauto.
    exists i, (s2, k). split.
    + constructor; auto.
    + left. exists (get wb). split; [reflexivity|]. split; auto.
  - (* final states *)
    intros gw i [s1 d] [s2 k] r1 M F. inv F.
    destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
    + edestruct (GS.fsim_match_final_states FP) as (r2 & gw'' & F2 & A1 & A2 & MR); eauto.
      exists (r2, k), gw''. split; [constructor; auto|]. split; auto. split; [etransitivity; eauto|].
      split; [exact MR|]. cbn [snd]. rewrite wj_set.
      eapply drelv_incr; [eapply gw_acci_incr; eauto | exact R].
    + exfalso. eauto.
  - (* external calls *)
    intros gw i [s1 d] [s2 k] qd M X. inv X.
    destruct M as [(gw' & ACC & M & R) | (wa & q1' & q2 & _ & AT & MM & _)].
    + match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        rename A into AT; rename N into NM; rename q into q1 end.
      destruct (GS.fsim_match_external FP gw' i s1 s2 q1 M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
      exists wa, (q2, k). split.
      { constructor; auto. intros MM2. apply NM. eapply cc_compcert_mmio_reflect; eauto. }
      split; [etransitivity; eauto|]. split.
      { split; [exact MQ|]. eapply drelv_incr; [eapply gw_acci_incr; eauto | exact R]. }
      split; auto.
      intros [r1 d'] [r2 k'] [s1' d''] gw'' ACC' [MR R'] AFT. inv AFT.
      match goal with A: after_external _ s1 r1 s1' |- _ => rename A into AFT end.
      edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
      exists i', (s2', k'). split; [constructor; auto|].
      left. exists gw''. split; [reflexivity|]. split; auto.
      cbn [snd] in R'. rewrite wj_set in R'. exact R'.
    + exfalso. match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        assert (q = q1') by eauto; subst; auto end.
  - (* steps *)
    intros [s1 d] t [s1' d'] STEP gw i [s2 k] M. inv STEP.
    + (* a step of the program *)
      match goal with A: Step _ s1 t s1' |- _ => rename A into ST end.
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
      * edestruct (GS.fsim_simulation FP) as (i' & s2' & STEPS & M'); eauto.
        exists i', (s2', k). split.
        { destruct STEPS as [P | [S O]].
          - left. apply vproduct_plus; auto.
          - right. split; auto. apply vproduct_star; auto. }
        left. exists gw'. auto.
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
        exists i, (s2, k'). split.
        { left. apply plus_one. cbn. eapply vstep_tick; eauto. }
        right. exists wa, q, q2. split; [etransitivity; eauto|]. auto 10.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_tick wa se1 se2 q q2 d d' k) as (k' & KT & R'); eauto.
        exists i, (s2, k'). split.
        { left. apply plus_one. cbn. eapply vstep_tick; eauto. }
        right. exists wa, q, q2. auto 10.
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
        exists i', (s2', k'). split.
        { left. apply plus_one. cbn. eapply vstep_mmio; eauto. }
        left. exists gw2. split; [etransitivity; [exact ACC|]; etransitivity; [exact ACC2|exact AI2]|]. split; auto.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_answer wa se1 se2 q q2 r1 d d' k) as (r2 & k' & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k'). split.
        { left. apply plus_one. cbn. eapply vstep_mmio; eauto. }
        left. exists gw2. split; [etransitivity; [exact ACC|exact AI2]|]. auto.
Qed.

End LIFT.
