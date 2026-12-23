(** * Ursa Major: the value-level units of both compilers, as devices of
    [UrsaValues.vproduct_asm]: they are deterministic, and their cycles
    and answers are related across [cc_compcert]. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers RTL Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant.
Require Import KIR KIRwf RTLtoKIR RTLtoKIRproof HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnit.
Require Import UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaVRel UrsaKAsm UrsaKAsmProof.
Require Import HWFast HWFast0 HWFast0proof HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift UrsaKAsmStore UrsaValues.
Require Import UrsaKAsmStore.
Require KoikaUnit.
Require Asm.
From Stdlib Require Import Classical.


Local Open Scope Z_scope.

(** ** The units of the default compiler *)

Section DEFAULT.

Variable designs: list (kdesign * RTL.function).
Let Hu := units_of designs.

Lemma tick_used_d se d q d': vtick_q Hu se d q d' -> designs <> nil.
Proof. intros T. inv T. eapply units_of_nonnil; eauto. Qed.

Lemma ans_used_d se d q r d': vanswer_t Hu se d q r d' -> designs <> nil.
Proof. intros T. inv T; eapply units_of_nonnil; eauto. Qed.

Lemma ans_used_d2 se d q r d': vanswer Hu se d q r d' -> designs <> nil.
Proof. intros T. inv T; eapply units_of_nonnil; eauto. Qed.

Lemma vtick_det f m x x1 x2: vtick f m x x1 -> vtick f m x x2 -> x1 = x2.
Proof.
  intros T1 T2. inversion T1; inversion T2; subst; try congruence; try contradiction;
    repeat match goal with
    | A: ?a = Some ?b, B: ?a = Some ?c |- _ => tryif constr_eq A B then fail else (rewrite A in B; inv B)
    end; try congruence; try discriminate;
    try (match goal with
         | N: needs_upcall _ = true, O: tr_operation _ _ = Some _ |- _ => cbn in N; rewrite O in N; discriminate
         | N: needs_upcall _ = true, O: tr_condition _ _ = Some _ |- _ => cbn in N; rewrite O in N; discriminate
         | N: needs_upcall _ = true |- _ => cbn in N; discriminate
         | A: vu_cmd _ = cmd_start, B: vu_cmd _ = cmd_resume |- _ => rewrite A in B; discriminate
         end).
Qed.

Lemma tick_det_d se d q d1 d2: vtick_q Hu se d q d1 -> vtick_q Hu se d q d2 -> d1 = d2.
Proof.
  intros T1 T2. inv T1. inv T2. assert (f0 = f) by congruence. subst. f_equal. eapply vtick_det; eauto.
Qed.

Lemma ans_det_d se d q r1 r2 d1 d2:
  vanswer Hu se d q r1 d1 -> vanswer Hu se d q r2 d2 -> r1 = r2 /\ d1 = d2.
Proof.
  intros A1 A2. inv A1; inv A2; auto.
  assert (f0 = f) by congruence. subst. split; auto. f_equal. congruence.
Qed.

Lemma tick_ans_d se d q r d1 d2: vtick_q Hu se d q d1 -> vanswer Hu se d q r d2 -> False.
Proof. intros T A. inv T. inv A. auto. Qed.

Lemma dev_tick_dv wa se1 se2 q1 q2 d d' d2:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vtick_q Hu se1 d q1 d' -> drelv (wj wa) d d2 ->
  exists d2', vtick_asm (vtick_q Hu) se2 d2 q2 d2' /\ drelv (wj wa) d' d2'.
Proof.
  intros SE Q SIG T DI. inv T.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1; rename kk into k0 end.
  edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI.
  assert (ESG: sg = mmio_read_sig k0) by (exact (SIG k0 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  edestruct (vtick_inject injp (injpw (wj wa) _ _ MI) f) as (x2' & VT2 & X');
    [constructor | exact (DI u) | eassumption |].
  exists (vupd d2 u x2'). split.
  - econstructor; eauto. unfold cview. rewrite ARGS.
    econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
  - intros uu; apply vunit_inject_upd; auto.
Qed.

Lemma dev_answer_dv wa se1 se2 q1 q2 r1 d d' d2:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  vanswer_t Hu se1 d q1 r1 d' -> drelv (wj wa) d d2 ->
  exists r2 d2' gw', vans_asm (vanswer Hu) se2 d2 q2 r2 d2' /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv (gw_j gw') d' d2' /\ GS.match_reply cc_compcert (set wa gw') r1 r2.
Proof.
  intros SE Q SIG A DI. inv A.
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    exists (asm_ret (mmio_read_sig k0) (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) rs2, m2), d2, (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_asm_read; eauto. unfold cview. rewrite ARGS.
      econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
    + apply gw_acce_refl.
    + reflexivity.
    + exact DI.
    + rewrite set_get. apply REP; auto. apply typed_as_inject; [exact (vread_inject injp (injpw (wj wa) _ _ MI) _ _ _ (DI u)) |].
      first [assumption | match goal with X: true = true -> _ |- _ => exact (X eq_refl) end].
  - match goal with S: Genv.find_symbol se1 (mmio_write_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_write_sig k0) by (exact (proj2 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints3 in ARGS. destruct ARGS as (v2 & ARGS & V).
    edestruct (vwrite_inject injp (injpw (wj wa) _ _ MI) f) as (x2' & VW2 & X');
      [exact (DI u) | exact V | eassumption |].
    exists (asm_ret (mmio_write_sig k0) Vundef rs2, m2), (vupd d2 u x2'), (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_asm_write; eauto. unfold cview. rewrite ARGS. econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
    + apply gw_acce_refl.
    + reflexivity.
    + intros uu; apply vunit_inject_upd; auto.
    + rewrite set_get. apply REP; constructor.
Qed.

End DEFAULT.

(** ** The units of [-fhw-fast] *)

Section FASTDEV.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Variable designs: list (kdesign * RTL.function).
Let Hu := units_of designs.

Lemma tick_used_f se d q d': vtick_qf opts Hu se d q d' -> designs <> nil.
Proof. intros T. inv T. eapply units_of_nonnil; eauto. Qed.

Lemma ans_used_f ty se d q r d': vanswer_f opts Hu ty se d q r d' -> designs <> nil.
Proof. intros T. inv T; eapply units_of_nonnil; eauto. Qed.

Lemma vfast_n_det f m x x1 x2: vfast_n opts f m x x1 -> vfast_n opts f m x x2 -> x1 = x2.
Proof.
  intros V1 V2. inv V1; inv V2; try contradiction; try congruence.
  - eapply vfast_det; eauto.
  - f_equal. eapply vfast_det; eauto.
Qed.

Lemma tick_det_f se d q d1 d2: vtick_qf opts Hu se d q d1 -> vtick_qf opts Hu se d q d2 -> d1 = d2.
Proof.
  intros T1 T2. inv T1. inv T2. assert (f0 = f) by congruence. subst. f_equal. eapply vfast_n_det; eauto.
Qed.

Lemma ans_det_f ty se d q r1 r2 d1 d2:
  vanswer_f opts Hu ty se d q r1 d1 -> vanswer_f opts Hu ty se d q r2 d2 -> r1 = r2 /\ d1 = d2.
Proof.
  intros A1 A2. inv A1; inv A2; auto;
  match goal with A: Hu ?u = Some ?f, B: Hu ?u = Some ?g |- _ =>
    tryif constr_eq A B then fail else (assert (g = f) by congruence; subst g) end.
  - exfalso. match goal with R: _ = _ -> vready _ /\ _, I: Int.unsigned _ = _ |- _ => destruct (R I) end. congruence.
  - exfalso. match goal with R: _ = _ -> vready _ /\ _, I: Int.unsigned _ = _ |- _ => destruct (R I) end. congruence.
  - match goal with A: xposted _ _ _ = Some _, B: xposted _ _ _ = Some _ |- _ =>
      tryif constr_eq A B then fail else (rewrite A in B; inv B) end.
    match goal with A: Mem.storev _ _ _ _ = Some _, B: Mem.storev _ _ _ _ = Some _ |- _ =>
      tryif constr_eq A B then fail else (rewrite A in B; inv B) end. auto.
  - split; auto. f_equal. congruence.
Qed.

Lemma tick_ans_f ty se d q r d1 d2: vtick_qf opts Hu se d q d1 -> vanswer_f opts Hu ty se d q r d2 -> False.
Proof.
  intros T A. inv T. inv A; auto.
Qed.

Lemma dev_tick_fv wa se1 se2 q1 q2 d d' d2:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vtick_qf opts Hu se1 d q1 d' -> drelv (wj wa) d d2 ->
  exists d2', vtick_asm (vtick_qf opts Hu) se2 d2 q2 d2' /\ drelv (wj wa) d' d2'.
Proof.
  intros SE Q SIG T DI. inv T.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1; rename kk into k0 end.
  edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI.
  assert (ESG: sg = mmio_read_sig k0) by (exact (SIG k0 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  edestruct (vfast_inject injp (injpw (wj wa) _ _ MI) opts f) as (x2' & VT2 & X');
    [constructor | exact (DI u) | eassumption |].
  exists (vupd d2 u x2'). split.
  - econstructor; eauto. unfold cview. rewrite ARGS.
    econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto.
  - intros uu; apply vunit_inject_upd; auto.
Qed.

Lemma dev_answer_fv wa se1 se2 q1 q2 r1 d d' d2:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  vanswer_f opts Hu true se1 d q1 r1 d' -> drelv (wj wa) d d2 ->
  exists r2 d2' gw', vans_asm (vanswer_f opts Hu false) se2 d2 q2 r2 d2' /\ get wa o-> gw' /\ get wa *-> gw' /\
           drelv (gw_j gw') d' d2' /\ GS.match_reply cc_compcert (set wa gw') r1 r2.
Proof.
  intros SE Q SIG A DI. inv A.
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    exists (asm_ret (mmio_read_sig k0) (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) rs2, m2), d2, (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_asm_read; eauto. unfold cview. rewrite ARGS.
      eapply vanswer_f_read; eauto; [|discriminate | rewrite <- (vready_inject _ _ _ (DI u)); assumption].
      intros I. match goal with R0: _ = _ -> vready _ /\ _ |- _ => destruct (R0 I) as (RD & XP) end.
      split; [rewrite <- (vready_inject _ _ _ (DI u)); auto|].
      rewrite <- (xposted_inject _ _ _ _ _ (DI u)). auto.
    + apply gw_acce_refl.
    + reflexivity.
    + exact DI.
    + rewrite set_get. apply REP; auto. apply typed_as_inject; [exact (vread_inject injp (injpw (wj wa) _ _ MI) _ _ _ (DI u)) |].
      first [assumption | match goal with X: true = true -> _ |- _ => exact (X eq_refl) end].
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    match goal with X: Mem.storev _ _ _ _ = Some _ |- _ => rename X into ST end.
    match goal with X: xposted _ _ _ = Some _ |- _ => rename X into XP end.
    pose proof Q as Q'.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & EQ2 & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
    rewrite EQ2 in Q' |- *.
    edestruct (cc_compcert_store wa se1 se2 _ rs2 m2 _ _ ch (vu_ret (d u)) (vu_ret (d2 u))
                 (vu_regs (d u))#src (vu_regs (d2 u))#src m' SE Q' eq_refl S1 ST
                 (vi_ret _ _ _ (DI u)) (vi_regs _ _ _ (DI u) src))
      as (m2' & gw' & ST2 & AE & AI & WJ & REP).
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    exists (asm_ret (mmio_read_sig k0) (typed_as (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i))) rs2, m2'),
           (vupd d2 u (mkvunit st_idle cmd_resume s (vu_ret (d2 u)) (vu_regs (d2 u)))), gw'.
    split; [|split; [|split; [|split]]]; auto.
    + eapply vans_asm_read; eauto. unfold cview. rewrite ARGS.
      eapply vanswer_f_store with (ch := ch) (src := src); eauto; [|discriminate|].
      * rewrite <- (vready_inject _ _ _ (DI u)). auto.
      * rewrite <- (xposted_inject _ _ _ _ _ (DI u)). auto.
    + rewrite WJ. intros uu; apply vunit_inject_upd; auto. destruct (DI u). constructor; cbn; auto.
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
    exists (asm_ret (mmio_write_sig k0) Vundef rs2, m2), (vupd d2 u x2'), (get wa).
    split; [|split; [|split; [|split]]].
    + eapply vans_asm_write; eauto. unfold cview. rewrite ARGS. eapply vanswer_f_write; eauto. rewrite <- (vready_inject _ _ _ (DI u)); assumption.
    + apply gw_acce_refl.
    + reflexivity.
    + intros uu; apply vunit_inject_upd; auto.
    + rewrite set_get. apply REP; constructor.
Qed.

End FASTDEV.

