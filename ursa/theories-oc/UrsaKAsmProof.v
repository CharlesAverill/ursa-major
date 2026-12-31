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
Require Import PregClass.
Require Conventions2.

Require Import UrsaAdapter UrsaDeviceLift.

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
  destruct (Conventions2.loc_result_always_one sg) as [r E]. exists r. split; auto.
  pose proof (loc_result_caller_save sg) as C. rewrite E in C. exact C.
Qed.

Lemma asm_ret_res sg v rs:
  rs_getpair (map_rpair Asm.preg_of (loc_result sg)) (asm_ret sg v rs) = v.
Proof.
  destruct (loc_result_one sg) as (r & E & _). unfold asm_ret. rewrite E. cbn.
  rewrite Asm.Pregmap.gso. apply Asm.Pregmap.gss. apply Asmgenproof0.preg_of_not_PC.
Qed.

Lemma undef_saved rs r: is_callee_save r = true -> Asm.undef_caller_save_regs rs (Asm.preg_of r) = rs (Asm.preg_of r).
Proof.
  intros CS. unfold Asm.undef_caller_save_regs. destruct (orb _ _) eqn:O; auto.
  exfalso. apply orb_false_elim in O. destruct O as [_ O]. destruct (in_dec _ _ _) as [IN|NIN]; [discriminate|]. apply NIN. apply in_map.
  apply filter_In. split; auto. apply all_mregs_complete.
Qed.

Lemma asm_ret_saved sg v rs r: is_callee_save r = true -> asm_ret sg v rs (Asm.preg_of r) = rs (Asm.preg_of r).
Proof.
  intros CS. destruct (loc_result_one sg) as (r0 & E & CS0). unfold asm_ret. rewrite E. cbn.
  rewrite Asm.Pregmap.gso by apply Asmgenproof0.preg_of_not_PC.
  rewrite Asm.Pregmap.gso by (intros EQ; apply Asmgenproof0.preg_of_injective in EQ; congruence). apply undef_saved. exact CS.
Qed.

Lemma asm_ret_stack sg v rs: asm_ret sg v rs preg_sp = rs preg_sp.
Proof.
  destruct (loc_result_one sg) as (r0 & E & _). unfold asm_ret. rewrite E. cbn [map_rpair Asm.set_pair]. unfold Asm.Pregmap.set.
  destruct (Asm.PregEq.eq _ _) as [X|_]; [discriminate X|].
  destruct (Asm.PregEq.eq _ _) as [X|_]; [symmetry in X; elim (Asmgenproof0.preg_of_not_SP r0 X) | reflexivity].
Qed.

Lemma asm_ret_lessdef sg v rs rs':
  (forall r, Val.lessdef (rs r) (rs' r)) ->
  forall r, Val.lessdef (asm_ret sg v rs r) (asm_ret sg v rs' r).
Proof.
  intros RS r. destruct (loc_result_one sg) as (r0 & E & _).
  unfold asm_ret. rewrite E. cbn. unfold Asm.Pregmap.set.
  destruct (Asm.PregEq.eq r Asm.PC); auto.
  destruct (Asm.PregEq.eq r (Asm.preg_of r0)); auto.
  unfold Asm.undef_caller_save_regs. destruct (orb _ _); auto.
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
  { unfold asm_args. apply args_inject_lessdef with (ls := make_locset_rs rs tm (rs preg_sp)).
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
    + intros r CS. apply asm_ret_saved. exact CS.
    + apply asm_ret_stack.
    + unfold asm_ret. apply Asm.Pregmap.gss.
  - split.
    + intros r. apply val_inject_id. apply asm_ret_lessdef. auto.
    + constructor.
Qed.

(** Calls to the MMIO functions are recognized on both sides. *)
Lemma cc_compcert_mmio_reflect wa se1 se2 q1 q2:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  mmio_asm se2 q2 -> mmio_query se1 q1.
Proof.
  destruct wa as [se [w1 [se' [w2 [se'' [w3 w4]]]]]].
  intros SE Q MM2. cbn in SE, Q.
  destruct w1 as [ge m0], w2 as [se0 sg0].
  destruct SE as [SE1 [SE2 [SE3 SE4]]]. subst. inv SE1. inv SE2.
  destruct Q as (q3 & Q1 & q4 & Q2 & q5 & Q3 & Q4). inv Q1. inv Q2.
  inv Q3. destruct q2 as [rs2 m2]. destruct Q4 as (RS & PCD & MM).
  cbn in SE3. inv SE3.
  match goal with H: Genv.match_stbls j _ _ |- _ => rename H into MS end.
  assert (L: forall id b2, Genv.find_symbol se2 id = Some b2 -> rs2 Asm.PC = Vptr b2 Ptrofs.zero ->
             exists b1, Genv.find_symbol se' id = Some b1 /\ vf = Vptr b1 Ptrofs.zero).
  { intros id b2 S2 PC2.
    assert (P: rs Asm.PC = Vptr b2 Ptrofs.zero).
    { specialize (RS Asm.PC). apply val_inject_id in RS. rewrite PC2 in RS. inv RS; congruence. }
    match goal with H: Val.inject j vf _ |- _ => rename H into VF end.
    unfold tvf in VF. rewrite P in VF. inv VF; [|congruence].
    match goal with H: j ?b1 = Some (b2, ?dl) |- _ => rename H into J end.
    assert (S1: Genv.find_symbol se' id = Some b1).
    { unfold Genv.find_symbol in *. eapply Genv.mge_symb; eauto. }
    destruct (Genv.find_symbol_match (f := j) (se := se') (tse := se2) MS id S1) as (tb & F & _).
    rewrite F in J. inv J. exists b1. split; auto.
    match goal with H: Ptrofs.zero = Ptrofs.add _ _ |- _ => rename H into E end.
    rewrite Ptrofs.add_zero in E. subst. reflexivity. }
  inv MM2.
  - match goal with S: Genv.find_symbol se2 _ = Some _, P: rs2 Asm.PC = _ |- _ =>
      destruct (L _ _ S P) as (b1 & S1 & ->) end. eapply mmio_query_read; eauto.
  - match goal with S: Genv.find_symbol se2 _ = Some _, P: rs2 Asm.PC = _ |- _ =>
      destruct (L _ _ S P) as (b1 & S1 & ->) end. eapply mmio_query_write; eauto.
Qed.

(** ** The units of the source and the circuits of the target *)

Section DEVICE.

Variable base: block -> Z.
Variable designs: list (kdesign * RTL.function).
Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf designs.

Let Hu := units_of designs.

(** The source units are related to the circuits through units at the
    level of the target program: values injected by the current world. *)
Definition drel (j: meminj) (d: vdev) (k: kdev) : Prop :=
  exists d2, (forall u, vunit_inject j (d u) (d2 u)) /\ kdev_rel base designs d2 k.

(** The convention of the lifting: [cc_compcert] for the program, and
    the states of the units, passed in queries and replies, related
    through the injection of the world. *)
Definition cc_compcert_k : GS.callconv (li_dev li_c vdev) (li_dev Asm.li_asm kdev) :=
  @GS.mk_callconv (li_dev li_c vdev) (li_dev Asm.li_asm kdev)
    (GS.ccworld cc_compcert) (GS.ccworld_world cc_compcert)
    (GS.match_senv cc_compcert)
    (fun w (q1: query (li_dev li_c vdev)) (q2: query (li_dev Asm.li_asm kdev)) =>
       GS.match_query cc_compcert w (fst q1) (fst q2) /\ drel (wj w) (snd q1) (snd q2))
    (fun w (r1: reply (li_dev li_c vdev)) (r2: reply (li_dev Asm.li_asm kdev)) =>
       GS.match_reply cc_compcert w (fst r1) (fst r2) /\ drel (wj w) (snd r1) (snd r2))
    (GS.match_senv_public_preserved cc_compcert)
    (GS.match_senv_valid_for cc_compcert).

Lemma wj_set (w: GS.ccworld cc_compcert) gw: wj (set w gw) = gw_j gw.
Proof. unfold wj. rewrite get_set. reflexivity. Qed.

Lemma drel_incr j j' d k: inject_incr j j' -> drel j d k -> drel j' d k.
Proof.
  intros I (d2 & D & K). exists d2. split; auto. intros u. eapply vunit_inject_incr; eauto.
Qed.

Lemma vunit_inject_upd j d d2 u x x2:
  (forall u, vunit_inject j (d u) (d2 u)) -> vunit_inject j x x2 ->
  forall u', vunit_inject j (vupd d u x u') (vupd d2 u x2 u').
Proof. intros D X u'. unfold vupd. destruct Int.eq_dec; auto. Qed.

Lemma inject_list_ints2 j u i l:
  Val.inject_list j (Vint u :: Vint i :: nil) l -> l = Vint u :: Vint i :: nil.
Proof.
  intros A. inversion A as [|a1 b1 l1 l1' V1 A1]; subst.
  inversion A1 as [|a2 b2 l2 l2' V2 A2]; subst. inv A2. inv V1. inv V2. reflexivity.
Qed.

Lemma inject_list_ints3 j u i v l:
  Val.inject_list j (Vint u :: Vint i :: v :: nil) l ->
  exists v2, l = Vint u :: Vint i :: v2 :: nil /\ Val.inject j v v2.
Proof.
  intros A. inversion A as [|a1 b1 l1 l1' V1 A1]; subst.
  inversion A1 as [|a2 b2 l2 l2' V2 A2]; subst.
  inversion A2 as [|a3 b3 l3 l3' V3 A3]; subst. inv A3. inv V1. inv V2. eauto.
Qed.

Lemma dev_tick wa se1 se2 q1 q2 d d' k:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vtick_q Hu se1 d q1 d' -> drel (wj wa) d k ->
  exists k', ktick_asm base designs se2 k q2 k' /\ drel (wj wa) d' k'.
Proof.
  intros SE Q SIG T (d2 & DI & KR). inv T.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1; rename kk into k0 end.
  edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI.
  assert (ESG: sg = mmio_read_sig k0) by (exact (SIG k0 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  edestruct (vtick_inject injp (injpw (wj wa) _ _ MI) f) as (x2' & VT2 & X');
    [constructor | exact (DI u) | eassumption |].
  edestruct (tick_sim base designs OK WF se2 d2
               (cq (Vptr b2 Ptrofs.zero) (mmio_read_sig k0) (Vint u :: Vint i :: nil) m2)
               (vupd d2 u x2') k) as (k' & KT & KR').
  { econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto. }
  { exact KR. }
  exists k'. split.
  - econstructor; eauto. unfold cview. rewrite ARGS. exact KT.
  - exists (vupd d2 u x2'). split; auto. apply vunit_inject_upd; auto.
Qed.

Lemma dev_answer wa se1 se2 q1 q2 r1 d d' k:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  vanswer_t Hu se1 d q1 r1 d' -> drel (wj wa) d k ->
  exists r2 k', kanswer_asm base designs se2 k q2 r2 k' /\ drel (wj wa) d' k' /\
           GS.match_reply cc_compcert wa r1 r2.
Proof.
  intros SE Q SIG A (d2 & DI & KR). inv A.
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    edestruct (answer_sim base designs OK se2 d2
                 (cq (Vptr b2 Ptrofs.zero) (mmio_read_sig k0) (Vint u :: Vint i :: nil) m2)
                 (cr (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) m2) d2 k) as (k' & KA & KR').
    { econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto. }
    { exact KR. }
    exists (asm_ret (mmio_read_sig k0) (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) rs2, m2), k'.
    split; [|split].
    + eapply kanswer_asm_read; eauto. unfold cview. rewrite ARGS. exact KA.
    + exists d2; auto.
    + apply REP; auto. apply typed_as_inject; [exact (vread_inject injp (injpw (wj wa) _ _ MI) _ _ _ (DI u)) |].
      first [assumption | match goal with X: true = true -> _ |- _ => exact (X eq_refl) end].
  - match goal with S: Genv.find_symbol se1 (mmio_write_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_write_sig k0) by (exact (proj2 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints3 in ARGS. destruct ARGS as (v2 & ARGS & V).
    edestruct (vwrite_inject injp (injpw (wj wa) _ _ MI) f) as (x2' & VW2 & X');
      [exact (DI u) | exact V | eassumption |].
    edestruct (answer_sim base designs OK se2 d2
                 (cq (Vptr b2 Ptrofs.zero) (mmio_write_sig k0) (Vint u :: Vint i :: v2 :: nil) m2)
                 (cr Vundef m2) (vupd d2 u x2') k) as (k' & KA & KR').
    { econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto. }
    { exact KR. }
    exists (asm_ret (mmio_write_sig k0) Vundef rs2, m2), k'.
    split; [|split].
    + eapply kanswer_asm_write; eauto. unfold cview. rewrite ARGS. exact KA.
    + exists (vupd d2 u x2'). split; auto. apply vunit_inject_upd; auto.
    + apply REP; constructor.
Qed.

End DEVICE.

(** ** The lifting theorem *)

Section LIFT.

Variable base: block -> Z.
Variable designs: list (kdesign * RTL.function).
Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf designs.

Variable L1: semantics li_c li_c.
Variable L2: semantics Asm.li_asm Asm.li_asm.

(** What the lifting needs of the source program (true of RTL programs
    whose MMIO functions are declared with the MMIO signatures): a
    pending external call is all the state does, and an MMIO call has
    the signature of its MMIO function. *)
Hypothesis ext_nostep: forall se s q t s',
  at_external (L1 se) s q -> Step (L1 se) s t s' -> False.
Hypothesis ext_det: forall se s q q',
  at_external (L1 se) s q -> at_external (L1 se) s q' -> q = q'.
Hypothesis ext_nofinal: forall se s q r,
  at_external (L1 se) s q -> final_state (L1 se) s r -> False.
Hypothesis ext_mmio_sig: forall se s q kk b,
  designs <> nil -> Genv.valid_for (skel L1) se ->
  at_external (L1 se) s q -> cq_vf q = Vptr b Ptrofs.zero ->
  (Genv.find_symbol se (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
  (Genv.find_symbol se (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk).

Lemma units_of_nonnil u f: units_of designs u = Some f -> designs <> nil.
Proof. intros U E. rewrite E in U. discriminate. Qed.

Lemma vreset_inject j: vunit_inject j vreset vreset.
Proof. constructor; cbn; auto; intros r; rewrite Regmap.gi; auto. Qed.

(** The assembly program next to the circuits. *)
Lemma kproduct_is (L: semantics Asm.li_asm Asm.li_asm):
  is_product kdev L mmio_asm (ktick_asm base designs) (kanswer_asm base designs) (fun se => kproduct_asm base designs L se).
Proof.
  assert (T: forall se k q k', ktick_asm base designs se k q k' -> mmio_asm se q).
  { intros se k q k' X. inv X. eapply mmio_asm_read; eauto. }
  assert (A: forall se k q r k', kanswer_asm base designs se k q r k' -> mmio_asm se q).
  { intros se k q r k' X. inv X; [eapply mmio_asm_read; eauto | eapply mmio_asm_write; eauto]. }
  constructor.
  - reflexivity.
  - intros se [q d] [s d']. cbn. split; [intros I; inv I; auto | intros [I ->]; constructor; auto].
  - intros se [s d] [q d']. cbn. split; [intros X; inv X; auto | intros (X & N & ->); constructor; auto].
  - intros se [s d] [r d'] [s' d'']. cbn. split; [intros X; inv X; auto | intros (X & ->); constructor; auto].
  - intros se [s d] [r d']. cbn. split; [intros X; inv X; auto | intros (X & ->); constructor; auto].
  - intros se [s d] t [s' d']. cbn. split.
    + intros X. inv X; eauto 12.
    + intros [[X ->] | [(-> & -> & q & X & M & K) | (-> & q & r & X & M & K & F)]].
      * apply kstep_internal; auto.
      * eapply kstep_tick; eauto.
      * eapply kstep_mmio; eauto.
Qed.

Lemma drel_acc gw gw' d k: gw *-> gw' -> drel base designs (gw_j gw) d k -> drel base designs (gw_j gw') d k.
Proof. intros A. apply drel_incr. apply gw_acci_incr. exact A. Qed.

(** An instance of [device_lift]. *)
Theorem kasm_fsim:
  GS.forward_simulation cc_compcert L1 L2 ->
  GS.forward_simulation (cc_compcert_k base designs)
    (vproduct_t (units_of designs) L1) (kproduct_asm base designs L2).
Proof.
  intros FS.
  refine (device_lift cc_compcert L1 L2 _ _ _ _ (product_is _ _ L1) _ _ _ _ (kproduct_is L2)
            ext_nostep ext_det ext_nofinal _ (fun gw => drel base designs (gw_j gw)) drel_acc _ _ FS).
  - intros. eapply cc_compcert_mmio_reflect; eauto.
  - intros w se1 se2 q1 q2 d1 d1' d2 MS MQ [VF [s AT]] MM TK R.
    edestruct (dev_tick base designs OK WF w se1 se2 q1 q2 d1 d1' d2) as (k' & KT & R'); eauto.
    { intros kk b E S. inv TK. exact (proj1 (ext_mmio_sig se1 s _ kk b (units_of_nonnil _ _ ltac:(eassumption)) VF AT E) S). }
    exists k'. split; [inv KT; eapply mmio_asm_read; eauto | auto].
  - intros w se1 se2 q1 q2 r1 d1 d1' d2 MS MQ [VF [s AT]] MM AN R.
    edestruct (dev_answer base designs OK w se1 se2 q1 q2 r1 d1 d1' d2) as (r2 & k' & KA & R' & MR); eauto.
    { intros kk b E. assert (NN: designs <> nil) by (inv AN; eapply units_of_nonnil; eauto).
      exact (ext_mmio_sig se1 s q1 kk b NN VF AT E). }
    exists r2, k', (get w). split; [inv KA; [eapply mmio_asm_read; eauto | eapply mmio_asm_write; eauto]|].
    split; [exact KA|]. split; [apply gw_acce_refl|]. split; [reflexivity|]. split; [exact R'|]. rewrite set_get. exact MR.
Qed.

End LIFT.

(** ** RTL programs satisfy the hypotheses of the lifting *)

Section RTL.

Variable tp: RTL.program.

Lemma rtl_ext_nostep se s q t s':
  at_external (RTL.semantics tp se) s q -> Step (RTL.semantics tp se) s t s' -> False.
Proof.
  intros A S. inv A. inv S; cbn in FIND; rewrite H in FIND; inv FIND.
  match goal with E: external_call _ _ _ _ _ _ _ |- _ => exact E end.
Qed.

Lemma rtl_ext_det se s q q':
  at_external (RTL.semantics tp se) s q -> at_external (RTL.semantics tp se) s q' -> q = q'.
Proof. intros A B. inv A. inv B. cbn in *. congruence. Qed.

Lemma rtl_ext_nofinal se s q r:
  at_external (RTL.semantics tp se) s q -> final_state (RTL.semantics tp se) s r -> False.
Proof. intros A B. inv A. inv B. Qed.

Lemma rtl_ext_mmio_sig (designs: list (kdesign * RTL.function)):
  (designs <> nil -> mmio_decls_ok tp = true) ->
  forall se s q kk b,
  designs <> nil -> Genv.valid_for (skel (RTL.semantics tp)) se ->
  at_external (RTL.semantics tp se) s q -> cq_vf q = Vptr b Ptrofs.zero ->
  (Genv.find_symbol se (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
  (Genv.find_symbol se (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk).
Proof.
  intros DECL se s q kk b NN VALID A VFb. inv A. cbn in VFb. subst vf. cbn [cq_sg].
  match goal with F: Genv.find_funct _ _ = Some _ |- _ => rename F into FF end.
  destruct (mmio_declared_spec tp kk (DECL NN)) as [DR DW].
  rewrite Genv.find_funct_find_funct_ptr in FF. apply Genv.find_funct_ptr_iff in FF.
  rewrite Genv.find_def_spec in FF.
  split; intros S; erewrite Genv.find_invert_symbol in FF by eauto.
  - rewrite DR in FF. inv FF. auto.
  - rewrite DW in FF. inv FF. auto.
Qed.

End RTL.
