(** * Ursa Major: the circuits of the theorem, with their bus port

    In the main theorem ([UrsaCircuitsWhole]) the CPU acts on the circuits'
    register files, and a circuit's clock ticks when the system says so.
    A real unit has a port, and a clock that may be disabled.  Here:
    - [ports_reach]: the registers of every circuit, in every state that a
      run of the theorem's system goes through, are those that the netlist
      with the port ([UrsaBusPort.bus_design]) has after some sequence of
      clock cycles, each with a write on the bus, or with the clock of the
      unit enabled;
    - [ports_read], [ports_read_busy]: what a cycle latches for the CPU to
      read is what the theorem's system answers: the register, and BUSY
      while the unit is not ready.

    So the write port, the read port and the clock enable are Kôika
    designs, and part of what is proved.  What puts the bus words on the
    wires is not. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition.
Require Import Invariant.
Require Import Maps CKLR Inject InjectFootprint Extends Injp Ext InvariantC ValueAnalysis.
Require Import Compopts CallConv Compiler RTLselfsim.
Require SimplLocalsproofC Cshmgenproof CminorgenproofC SelectionproofC RTLgenproofC.
Require TailcallproofC InliningproofC Renumberproof ConstpropproofC CSEproofC DeadcodeproofC.
Require HWCoalesceproof HWInline HWInlineproof HWUnroll HWUnrollproof.
Require HWRename HWRenameproof HWSched HWSchedproof.
Require CallconvAlgebra.
Require Clight RTL Asm RTLtyping.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import UrsaKAsm UrsaKAsmProof UrsaBackOC UrsaFrontOC.
Require Import HWFast UrsaFastLift UrsaSplitFastproof.
Require Import Maps Op Registers RTL Locations Conventions Events CKLR Inject InjectFootprint Extends Injp Ext CAnew CA.
Require Import ValueAnalysis.
Require Import KIRwf RTLtoKIR UrsaCircuit UrsaUnit UrsaVRel UrsaKAsmStore HWFast HWFast0 HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift UrsaValues UrsaValuesDev UrsaFastEnd.
Require HWAddrproof.
Require Import Linking.
Require Import UrsaBackward ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit.
Require Import UrsaClosed UrsaFromC.
Require Import UrsaLayout UrsaAdapterRef UrsaFlat UrsaPoll UrsaBus UrsaBusAsm UrsaBusWhole.
Require KoikaUnit UrsaNetlist.
From Stdlib Require Import Classical.

Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet.
Import KoikaUnit.

Local Open Scope Z_scope.

(** ** What a read latches *)

Section READS.

Variable kd: kdesign.
Variables (e: kenv kd) (after: kenv (bus_design kd)).

(** What the theorem's system answers to a read is what is latched. *)
Theorem ports_read idx v:
  reads_reg kd e idx after -> idx_on kd idx -> kget kd e idx = Some v ->
  (idx = kreg_index KRstatus -> kready (existT _ kd e)) -> latched kd after = Some v.
Proof.
  intros L ON G RDY. rewrite (L v ON G). f_equal.
  unfold seen. destruct (Z.eqb_spec idx (kreg_index KRstatus)) as [E|]; [|reflexivity].
  destruct (RDY E) as [_ C]. unfold kgetu in C. cbn [projT1 projT2] in C. rewrite C. reflexivity.
Qed.

Lemma low_on i: i <= 16 -> idx_on kd i.
Proof. intros B r M ->. destruct r; try reflexivity. cbn [kreg_index] in B. lia. Qed.

Theorem ports_read_busy e':
  port_rel kd e' e -> reads_reg kd e (kreg_index KRstatus) after -> ~ kready (existT _ kd e) -> latched kd after = Some st_busy.
Proof.
  intros (st & RD & _) L NR. pose proof (kget_ctl kd st e KRstatus RD eq_refl eq_refl) as GS.
  pose proof (kget_ctl kd st e KRcmd RD eq_refl eq_refl) as GC. rewrite (L _ (low_on (kreg_index KRstatus) ltac:(cbn; lia)) GS). f_equal.
  unfold seen. rewrite Z.eqb_refl, GC. destruct (Z.eqb_spec (st KRcmd) 0) as [C|]; [|reflexivity].
  destruct (Z.eq_dec (st KRstatus) st_busy) as [B|NB]; [exact B|]. exfalso. apply NR.
  unfold kready, kgetu. cbn [projT1 projT2]. rewrite GS, GC, C. split; [congruence | reflexivity].
Qed.

End READS.

(** A write to an index that no register can have does nothing. *)
Lemma kput_far kd (OK: bus_ok kd = true) e idx z: 2 ^ 31 <= idx -> kput kd e idx z = e.
Proof.
  intros F. unfold kput. destruct (kreg_of_widx idx) as [r|] eqn:K; [|reflexivity].
  destruct (kmap kd r) as [i|] eqn:M; [|reflexivity]. exfalso.
  unfold kreg_of_widx, kreg_of_idx in K.
  repeat match type of K with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
  destruct (Z_lt_dec 16 idx); [|discriminate]. injection K as <-.
  apply kmap_is_mapped in M. cbn in M. apply existsb_exists in M. destruct M as (p & IN & E). apply Pos.eqb_eq in E.
  pose proof (ok_small kd OK p IN) as SM. unfold small in SM. rewrite two_power_nat_equiv in SM. cbn [kreg_index] in SM.
  change (Z.of_nat 31) with 31 in SM. subst p. lia.
Qed.

(** ** Every state of the circuits *)

Section SYSTEM.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable o0: timing.
Let se := Genv.symboltbl (erased p1).

Notation P := (circuits_placed base designs tick2 ans2 asm lib p1 o0).
Notation R := (kdev_rel base designs).

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis PCW: forall kd f, In (kd, f) designs -> (1 <= kd_pc_width kd)%nat.

(** The CPU's accesses are to registers on the port. *)
Hypothesis ACC: forall u kd f i b sg l m r d d', dunit_of designs u = Some (kd, f) ->
  ans2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' -> idx_on kd (Int.unsigned i).

(** A unit's registers are those of its netlist with a port, after some
    clock cycles from reset. *)
Definition punit (kd: kdesign) (ku: kunit) : Prop :=
  exists l e, ku = existT _ kd e /\ port_rel kd (prun kd l (kreset (bus_design kd))) e.

Definition ported (k: kdev) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> punit kd (k u).

Lemma ported_init k: UrsaLayer3.kinit designs k -> ported k.
Proof.
  intros I u kd f D. exists nil, (kreset kd). split; [exact (I u kd f D)|]. apply port_reset. eapply PCW. eapply dunit_of_in; eauto.
Qed.

Lemma ported_upd k u kd f ku:
  ported k -> dunit_of designs u = Some (kd, f) -> punit kd ku -> ported (kupd k u ku).
Proof.
  intros PK D PR u' kd' f' D'. unfold kupd. destruct (Int.eq_dec u' u) as [->|]; [|eauto].
  rewrite D in D'. inv D'. exact PR.
Qed.

Lemma punit_put kd ku idx z: bus_ok kd = true -> idx_on kd idx -> punit kd ku -> 0 <= idx -> punit kd (kputu ku idx z).
Proof.
  intros OK ON (l & e & KU & PR) I0. subst ku. unfold kputu. cbn [projT1 projT2].
  destruct (Z_lt_le_dec idx (2 ^ 31)) as [L|L].
  - exists (l ++ words (w_write idx 0) z (fun _ _ _ => 0) :: nil), (kput kd e idx z). split; [reflexivity|].
    rewrite prun_app. cbn [prun fold_left]. apply port_write; auto; unfold ix; lia.
  - exists l, e. rewrite (kput_far kd OK) by auto. auto.
Qed.

Lemma ported_answer k q r k' d d': kanswer base designs se k q r k' -> ans2 se d q r d' -> ported k -> ported k'.
Proof.
  intros A AN PK. inv A; auto;
    match goal with D: dunit_of _ _ = Some (?kd, _) |- _ => pose proof (BOK _ _ (dunit_of_in _ _ _ _ D)) as OK; eapply ported_upd; eauto end.
  - apply punit_put; [exact OK | apply low_on; cbn; lia | | cbn; lia]. apply punit_put; [exact OK | apply low_on; cbn; lia | eauto | cbn; lia].
  - apply punit_put; [exact OK | eapply ACC; eauto | eauto | apply Int.unsigned_range].
Qed.

(** What the units' correctness needs of the memory in which they run. *)
Variable fits: mem -> Prop.
Hypothesis fits_ok: forall m, realizes base m -> fits m.
Hypothesis ans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Hypothesis tick_ok: forall d q d' k,
  tick2 se d q d' -> R d k -> fits (cq_mem q) -> exists k', ktick_x base designs se k q k' /\ R d' k'.
Hypothesis ans_keeps: forall d q r d' k k',
  ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Hypothesis init_ok: forall k, UrsaLayer3.kinit designs k -> R (fun _ => vreset) k.
(** The rule of a unit whose clock ticks does not abort. *)
Hypothesis tick_runs: forall d d' k b sg u i m kd f e,
  tick2 se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' -> R d k -> fits m ->
  dunit_of designs u = Some (kd, f) -> k u = existT _ kd e ->
  exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext (adapter base m) st) <> None.

Lemma ported_tick d d' k q k': ktick_x base designs se k q k' -> tick2 se d q d' -> R d k -> fits (cq_mem q) -> ported k -> ported k'.
Proof.
  intros X T REL F PK. inv X. cbn [cq_mem] in F.
  match goal with D: dunit_of _ _ = Some (?kd, _) |- _ => pose proof (BOK _ _ (dunit_of_in _ _ _ _ D)) as OK;
    destruct (PK _ _ _ D) as (l & e & KU & PR); eapply ported_upd; eauto;
    destruct (tick_runs _ _ _ _ _ _ _ _ _ _ _ T REL F D KU) as (st & RD & NA) end.
  rewrite KU. unfold ncycu. cbn [projT1 projT2].
  exists (l ++ words (w_tick 0) 0 (adapter base m) :: nil). eexists. split; [reflexivity|].
  rewrite prun_app. cbn [prun fold_left]. eapply port_tick; eauto. unfold ix; lia.
Qed.

Lemma ported_step s d k o t s' d' k' o':
  layout base (circuits_mem base designs tick2 ans2 asm lib p1 o0 (s, (d, k), o)) -> R d k -> ported k ->
  Closed.step P (Closed.globalenv P) (s, (d, k), o) t (s', (d', k'), o') -> ported k'.
Proof.
  intros LAY REL PK [ST _]. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - cbn in ST1. inv ST1; auto.
    + match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => inv T end.
      eapply ported_tick; eauto. cbn [cview cq_mem]. eapply layout_fits; eauto.
    + match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => inv T end; eapply ported_answer; eauto.
  - destruct AT as (_ & _ & A3). destruct AF as (_ & B2 & _). cbn [fst snd] in *.
    inv EN. cbn [snd] in *. subst. inv B2. exact PK.
Qed.

Theorem ports_reach s d k o:
  reachable base designs tick2 ans2 asm lib p1 o0 (s, (d, k), o) -> ported k.
Proof.
  intros (s0 & t & I & ST).
  assert (X: forall s1 t s2, star (Closed.step P) (Closed.globalenv P) s1 t s2 ->
            ginv base designs tick2 ans2 asm lib p1 o0 s1 -> ported (snd (snd (fst s1))) -> ported (snd (snd (fst s2)))).
  { induction 1 as [|s1 t1 s2 t2 s3 t3 S1 _ IH _]; auto. intros INV PK. apply IH.
    - eapply ginv_step; eauto.
    - destruct INV as [LAY REL]. destruct s1 as [[s1 [d1 k1]] o1], s2 as [[s2 [d2 k2]] o2]. eapply ported_step; eauto. }
  apply (X _ _ _ ST).
  - eapply ginv_init; eauto.
  - destruct I as [(q & (_ & _ & K) & (_ & E & _)) _]. rewrite E. apply ported_init. exact K.
Qed.

End SYSTEM.

(** ** The theorems *)

(** All the registers of a default unit are on its port. *)
Lemma default_on designs kd f i: designs_ok designs -> In (kd, f) designs -> idx_on kd i.
Proof.
  intros OK IN r M _. destruct r; try reflexivity. destruct (OK _ _ IN) as [KD _].
  unfold reach, on_port. cbn [kd_mapped] in M. rewrite KD in M |- *. exact M.
Qed.

(** A fast unit has those that the CPU uses, as its device demands. *)
Lemma fast_on opts designs ty kd f i u b sg l m r d d' se0:
  o_memport opts = false -> o_fports opts = O ->
  designs_ok_fast opts designs -> In (kd, f) designs -> dunit_of designs u = Some (kd, f) ->
  vanswer_f opts (units_of designs) ty se0 d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: l) m) r d' -> idx_on kd (Int.unsigned i).
Proof.
  intros NOMEM NOFPU OK IN D AN. destruct (OK _ _ IN) as (KD & _).
  assert (BI: bus_idx opts f (Int.unsigned i) \/ Int.unsigned i <= 16).
  { inv AN; match goal with U: units_of _ _ = Some ?f1 |- _ =>
      assert (f1 = f) by (unfold units_of, dunit_of in *; rewrite D in U; congruence); subst end;
      [left; assumption | right; match goal with E: Int.unsigned i = _ |- _ => rewrite E; cbn; lia end | left; assumption]. }
  intros r0 M E. destruct r0; try reflexivity. destruct BI as [BI|LO]; [|rewrite E in LO; cbn [kreg_index] in LO; lia].
  assert (X: on_bus opts f r0 = true).
  { rewrite <- (BI ltac:(rewrite E; cbn [kreg_index]; lia)). f_equal. rewrite E. cbn [kreg_index]. lia. }
  unfold reach, on_port. unfold on_bus in X. cbn [kd_mapped] in M. rewrite KD in M |- *.
  cbn [kd_port HWFast.transl_function]. rewrite NOMEM in X |- *. cbn [orb] in X.
  destruct (in_dec peq r0 (stub_regs opts f)); [|discriminate]. apply existsb_exists. exists r0. split; [assumption | apply Pos.eqb_refl].
Qed.

(** The compiler's units, whenever they pass [bus_ok], which ursa-hwgen
    checks. *)
Theorem ursa_ports {ADP: Adapter} p asm designs base lib p1 o s d k o':
  transf_c_program_hw p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  let H := units_of designs in
  reachable base designs (vtick_q H) (vanswer H) asm lib p1 o (s, (d, k), o') -> ported designs k.
Proof.
  intros T BOK H RE.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
  eapply ports_reach with (fits := realizes base); [exact BOK | | | | | | | | | exact RE].
  - intros kd f IN. destruct (OKD kd f IN) as [KD _]. rewrite KD. apply pc_width_pos.
  - intros u kd f i b sg l m r d0 d' D _. eapply default_on; eauto. eapply dunit_of_in; eauto.
  - auto.
  - intros. eapply vanswer_shrinks; eauto.
  - intros. eapply tick_ok_d; eauto.
  - intros. eapply ans_keeps_d; eauto.
  - intros. eapply init_ok_d; eauto.
  - intros d0 d' k0 b sg u i m kd f e TK REL REAL D KU. subst H. inv TK.
    match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd1 & D1); rewrite D in D1; inv D1 end.
    destruct (OKD _ _ (dunit_of_in _ _ _ _ D)) as (KD & B). destruct (REL _ _ _ D) as (e1 & st & KU1 & E & KR).
    assert (RD: krel (projT1 (k0 u)) st (projT2 (k0 u))) by (rewrite KU1; exact KR). rewrite KU in RD. cbn [projT1 projT2] in RD.
    exists st. split; [exact RD|].
    match goal with V: vtick ?f1 ?m1 ?x1 ?x2, D0: dunit_of _ _ = Some (?kd, _) |- _ =>
      destruct (unit_tick base (kd_name kd) f1 B m1 x1 x2 _ REAL V (unit_enc_ext base f1 (adapter base m) (d0 u) st E)) as (s1 & K & _) end.
    rewrite KD, K. discriminate.
Qed.

(** The rule of a fast unit does not abort in a cycle that its
    specification allows. *)
Lemma fast_tick_runs {ADP: Adapter} base opts designs se0 d0 d' k0 b sg u i m kd f e:
  o_memport opts = false -> o_fports opts = O -> designs_ok_fast opts designs ->
  adapter_ok base m (adapter base m) ->
  vtick_qf opts (units_of designs) se0 d0 (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) d' ->
  kdev_rel base designs d0 k0 -> realizes base m -> dunit_of designs u = Some (kd, f) -> k0 u = existT _ kd e ->
  exists st, krel kd st e /\ kcycle (kreg_width kd) (kd_rule kd) (with_ext (adapter base m) st) <> None.
Proof.
  intros NOMEM NOFPU OKF ADOK TK REL REAL D KU. inv TK.
    match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd1 & D1); rewrite D in D1; inv D1 end.
  destruct (OKF _ _ (dunit_of_in _ _ _ _ D)) as (KD & B & CK). destruct (REL _ _ _ D) as (e1 & st & KU1 & E & KR).
  assert (RD: krel (projT1 (k0 u)) st (projT2 (k0 u))) by (rewrite KU1; exact KR). rewrite KU in RD. cbn [projT1 projT2] in RD.
  exists st. split; [exact RD|].
  match goal with V: vfast_of _ ?f1 ?m1 ?x1 ?x2, D0: dunit_of _ _ = Some (?kd, _) |- _ =>
    destruct (fast_design_vfast_n opts NOMEM NOFPU f1 CK base (kd_name kd) B (with_ext (adapter base m) st) m1 x1 x2
                (unit_enc_ext _ _ _ _ _ (proj1 (unit_enc_fast _ _ _ _) E)) REAL ADOK V) as (s1 & K & _) end.
  rewrite KD, K. discriminate.
Qed.

Theorem ursa_fast_ports {ADP: Adapter} opts p asm designs base lib p1 o s d k o':
  o_memport opts = false -> o_fports opts = O ->
  transf_c_program_hw_fast opts p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true) ->
  (forall m, realizes base m -> adapter_ok base m (adapter base m)) ->
  let H := units_of designs in
  reachable base designs (vtick_qf opts H) (vanswer_f opts H false) asm lib p1 o (s, (d, k), o') -> ported designs k.
Proof.
  intros NOMEM NOFPU T BOK AOK H RE.
  destruct (transf_c_program_hw_fast_inv opts NOMEM _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  destruct (ursa_split_fast_designs opts p14 tp designs S) as [OKF WF].
  eapply ports_reach with (fits := fun m => realizes base m /\ adapter_ok base m (adapter base m)); [exact BOK | | | | | | | | | exact RE].
  - intros kd f IN. destruct (OKF kd f IN) as (KD & _). rewrite KD.
    change (1 <= fast_pcw opts f)%nat. unfold fast_pcw, memo2. pose proof (pc_width_pos f). lia.
  - intros u kd f i b sg l m r d0 d' D AN. eapply fast_on; eauto. eapply dunit_of_in; eauto.
  - auto.
  - intros. eapply vanswer_f_shrinks; eauto.
  - intros. eapply tick_ok_f; eauto.
  - intros. eapply ans_keeps_f; eauto.
  - intros. eapply init_ok_f; eauto.
  - intros d0 d' k0 b sg u i m kd f e TK REL [REAL ADOK] D KU. exact (fast_tick_runs base opts designs _ _ _ _ _ _ _ _ _ _ _ _ NOMEM NOFPU OKF ADOK TK REL REAL D KU).
Qed.
