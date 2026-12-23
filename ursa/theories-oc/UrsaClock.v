(** * Ursa Major: units that run on their own clock

    In the systems so far a unit's clock ticks while the CPU waits for an
    answer to a read of its status.  A real clock does not wait for the
    CPU: the unit runs while the CPU executes the instructions of its
    polling loop.  Here is that system ([circuits_free]), for the default
    compiler: at any moment, between any two steps of the CPU, any unit
    that is running can have a clock cycle.  A read of its status gets
    BUSY, or the final status, as the unit is at that moment.

    [ursa_free_clock]: if the source program does not go wrong, whatever
    this system does in a finite run, the source does too, and the run
    does not get stuck (but for lack of room).

    Why: a default unit's clock cycle depends on its registers only, not
    on memory ([UrsaNoExt.ncyc_noext]), so cycles commute with the CPU's
    steps; and the CPU does not touch a running unit but to read its
    status ([UrsaDevice.vanswer] refuses other accesses, and that the
    program never makes them is part of its proof).  So the cycles can be
    put off until the CPU sees that the unit is ready: the system of
    [UrsaCircuitsWhole], for some timing.

    This is about finite runs, so it does not say that a unit that is
    never clocked is an error, nor that a run with infinitely many events
    has those of one infinite run of the source.  A [-fhw-fast] unit reads
    memory in its cycles, so the argument is not for it. *)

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

Require Import UrsaCircuitsWhole.
Require UrsaNoExt.
From Stdlib Require Import FunctionalExtensionality.

Local Open Scope Z_scope.

(** Which unit an MMIO call is about: the first argument. *)
Definition arg1 (rs: Asm.regset) (m: mem) : val := List.hd Vundef (asm_args (mmio_read_sig MK_i64) rs m).
Definition names_unit (q: query Asm.li_asm) (u: int) : Prop := arg1 (fst q) (snd q) = Vint u.

Lemma read_args kk rs m: exists l, asm_args (mmio_read_sig kk) rs m = arg1 rs m :: l.
Proof.
  unfold arg1, asm_args, loc_arguments. change Archi.ptr64 with true. cbv iota.
  destruct kk, Archi.win64; eexists; reflexivity.
Qed.

Lemma write_args kk rs m: exists l, asm_args (mmio_write_sig kk) rs m = arg1 rs m :: l.
Proof.
  unfold arg1, asm_args, loc_arguments. change Archi.ptr64 with true. cbv iota.
  destruct kk, Archi.win64; eexists; reflexivity.
Qed.

Section FREE.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf designs.
Notation H := (units_of designs).
Notation tick2 := (vtick_q H).
Notation ans2 := (vanswer H).

Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).

Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation G o := (circuits_whole base designs tick2 ans2 asm lib p1 o).

(** ** The system *)

(** The CPU; the units as it has last seen them, with the values that
    their registers stand for; the units as they are. *)
Definition fstate : Type := (Smallstep.state (Asm.semantics asm) * gdev * kdev)%type.

(** Cycles that the CPU learns of when it reads the status. *)
Inductive catch_up (q: query Asm.li_asm) : gdev -> gdev -> Prop :=
  | catch_nil g: catch_up q g g
  | catch_cons g1 g2 g3: gtick_asm base designs tick2 se g1 q g2 -> catch_up q g2 g3 -> catch_up q g1 g3.

Inductive fbusy (b: kdev) : query Asm.li_asm -> reply Asm.li_asm -> Prop :=
  | fbusy_intro b0 rs m v m':
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b0 ->
      rs Asm.PC = Vptr b0 Ptrofs.zero ->
      kbusy designs se b (cview b0 (mmio_read_sig MK_i64) rs m) (cr v m') ->
      fbusy b (rs, m) (asm_ret (mmio_read_sig MK_i64) v rs, m').

Inductive fstep : fstate -> trace -> fstate -> Prop :=
  (* the CPU *)
  | f_prog s t s' g b:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> fstep (s, g, b) t (s', g, b)
  | f_lib s q t r s' g b:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      fstep (s, g, b) t (s', g, b)
  (* a clock cycle of a unit, whatever the CPU does, and whatever the
     adapter would answer *)
  | f_clock s g b u kd f xt:
      dunit_of designs u = Some (kd, f) -> ~ kready (b u) ->
      fstep (s, g, b) E0 (s, g, kupd b u (ncycu xt (b u)))
  (* a read of the status of a unit that runs *)
  | f_busy s q r s' g b:
      Smallstep.at_external L s q -> fbusy b q r -> Smallstep.after_external L s r s' ->
      fstep (s, g, b) E0 (s', g, b)
  (* another access: the registers of the unit as it is, answered as
     before *)
  | f_access s q r s' g d k d' k' b u:
      Smallstep.at_external L s q -> names_unit q u ->
      catch_up q g (d, k) -> k u = b u ->
      gans_asm base designs ans2 se (d, k) q r (d', k') -> Smallstep.after_external L s r s' ->
      fstep (s, g, b) E0 (s', (d', k'), kupd b u (k' u)).

Definition f_mem (s: fstate) : mem := asm_mem (snd (fst (fst s))).

(** New blocks go where there is room, as in [circuits_placed]. *)
Definition circuits_free : Closed.semantics :=
  {| Closed.state := fstate;
     Closed.genvtype := unit;
     Closed.step _ s t s' := fstep s t s' /\ placed base (f_mem s) (f_mem s');
     Closed.initial_state s := exists s0, Closed.initial_state (P (fun _ => O)) (s0, (fun _ => O)) /\ s = (s0, snd (snd s0));
     Closed.final_state s i := exists r, finish_asm r i /\ Smallstep.final_state L (fst (fst s)) r;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

(** ** How far the units are ahead of what the CPU has seen *)

Definition xt0 : Z -> Z -> Z -> Z := fun _ _ _ => 0.

Fixpoint citer (n: nat) (ku: kunit) : kunit := match n with O => ku | Datatypes.S n => citer n (ncycu xt0 ku) end.

Lemma citer_S n ku: citer (Datatypes.S n) ku = ncycu xt0 (citer n ku).
Proof. revert ku. induction n as [|n IH]; intros ku; [reflexivity|]. change (citer (Datatypes.S (Datatypes.S n)) ku) with (citer (Datatypes.S n) (ncycu xt0 ku)). rewrite IH. reflexivity. Qed.

Definition lag (n: nat) (k b: kunit) : Prop := b = citer n k /\ forall j, (j < n)%nat -> ~ kready (citer j k).

Definition lagged (k b: kdev) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> exists n, lag n (k u) (b u).

Lemma lag_unready n k b: lag n k b -> ~ kready b -> ~ kready k.
Proof. intros [E A] NR. destruct n; [subst; exact NR | exact (A O ltac:(lia))]. Qed.

Lemma lag_ready n k b: lag n k b -> kready k -> n = O /\ b = k.
Proof. intros [E A] RK. destruct n; [subst; auto | destruct (A O ltac:(lia) RK)]. Qed.

Lemma lag_tick n k b: lag (Datatypes.S n) k b -> lag n (ncycu xt0 k) b.
Proof. intros [E A]. split; [exact E|]. intros j J. exact (A (Datatypes.S j) ltac:(lia)). Qed.

(** The units are default units: the adapter does not matter. *)
Lemma cyc_any u kd f ku xt:
  dunit_of designs u = Some (kd, f) -> projT1 ku = kd -> ncycu xt ku = ncycu xt0 ku.
Proof.
  intros D E. destruct ku as [d0 e]. cbn [projT1] in E. subst d0. unfold ncycu. cbn [projT1 projT2]. f_equal.
  apply UrsaNoExt.ncyc_noext. destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. rewrite KD. apply UrsaNoExt.default_noext.
Qed.

Lemma citer_design n ku: projT1 (citer n ku) = projT1 ku.
Proof. revert ku. induction n as [|n IH]; intros ku; [reflexivity|]. cbn [citer]. rewrite IH. reflexivity. Qed.

(** Each register of the circuit is one of the unit's. *)
Lemma pos_of_ex: forall l k, list_norepet l -> (k < List.length l)%nat -> exists p, KoikaUnit.pos_of p l = Some k.
Proof.
  induction l as [|q l IH]; intros k N L; cbn in L; [lia|]. inv N. destruct k as [|k].
  - exists q. cbn. rewrite Pos.eqb_refl. reflexivity.
  - destruct (IH k) as (p & E); [assumption | lia |]. exists p. cbn. destruct (Pos.eqb_spec p q) as [->|]; [|rewrite E; reflexivity].
    exfalso. apply KoikaUnit.pos_of_nth in E. apply nth_error_In in E. contradiction.
Qed.

Lemma kmap_onto (d: kdesign) i: list_norepet (kd_regs d) -> exists r, KoikaUnit.kmap d r = Some i.
Proof.
  intros N. pose proof (Vect.index_to_nat_bounded i) as L.
  assert (X: exists r, KoikaUnit.kpos d r = Vect.index_to_nat i).
  { destruct (Vect.index_to_nat i) as [|[|[|[|k]]]] eqn:E; [exists KRcmd | exists KRstatus | exists KRpc | exists KRret |]; try reflexivity.
    destruct (pos_of_ex (kd_regs d) k N) as (p & P); [unfold KoikaUnit.kn in L; lia|]. exists (KRpseudo p). cbn. rewrite P. reflexivity. }
  destruct X as (r & E). exists r. unfold KoikaUnit.kmap. rewrite E. apply Vect.index_of_nat_to_nat.
Qed.

(** The clock of a unit that is ready changes nothing: that is why the
    system above has no such steps. *)
Lemma ready_idle u kd f ku xt:
  dunit_of designs u = Some (kd, f) -> projT1 ku = kd -> kready ku -> ncycu xt ku = ku.
Proof.
  intros D E RDY. destruct ku as [d0 e]. cbn [projT1] in E. subst d0. unfold ncycu. cbn [projT1 projT2]. f_equal.
  destruct (OK _ _ (dunit_of_in _ _ _ _ D)) as [KD _]. pose proof (WF _ _ (dunit_of_in _ _ _ _ D)) as W0.
  set (st := fun r => match KoikaUnit.kmap kd r with
                      | Some i => UrsaBits.bz (Environments.getenv (KIRtoKoika.REnv (KoikaUnit.kn kd)) e i)
                      | None => match r with KRext a b c => xt a b c | _ => 0 end end).
  assert (KR: KoikaUnit.krel kd st e) by (intros r i M; unfold st; rewrite M; reflexivity).
  assert (XT: forall a b c, st (KRext a b c) = xt a b c) by (intros; unfold st; rewrite KoikaUnit.kmap_ext; reflexivity).
  destruct RDY as [NB NC]. unfold kgetu in NB, NC. cbn [projT1 projT2] in NB, NC.
  rewrite (KoikaUnit.kget_ctl kd st e KRstatus KR eq_refl eq_refl) in NB. rewrite (KoikaUnit.kget_ctl kd st e KRcmd KR eq_refl eq_refl) in NC.
  injection NC as NC.
  assert (K: kcycle (kreg_width kd) (kd_rule kd) st = Some st).
  { rewrite KD. cbn [kd_rule RTLtoKIR.transl_function]. unfold kcycle, unit_rule, cmd_is. cbn [exec_kaction eval_kexpr bin eval_binop snd].
    unfold bin. cbn [eval_kexpr eval_binop snd bool_val]. rewrite NC.
    change (mask ctl_width cmd_start) with 1. change (mask ctl_width cmd_resume) with 2. change (mask ctl_width st_busy) with st_busy.
    destruct (Z.eqb_spec (st KRstatus) st_busy); [congruence|]. reflexivity. }
  rewrite <- UrsaNetlist.kcyc_ncyc.
  pose proof (KoikaUnit.krel_cycle kd xt st st e W0 K XT KR) as KR2.
  apply Environments.equiv_eq. intros i.
  destruct (kmap_onto kd i) as (r & M).
  { rewrite KD. cbn [kd_regs RTLtoKIR.transl_function]. unfold used_regs. apply PTree.elements_keys_norepet. }
  apply UrsaBits.bz_inj. rewrite (KR2 r i M), (KR r i M). reflexivity.
Qed.

Notation R := (kdev_rel base designs).

Lemma rel_design d k u kd f: R d k -> dunit_of designs u = Some (kd, f) -> projT1 (k u) = kd.
Proof. intros REL D. destruct (REL _ _ _ D) as (e & st & KU & _). rewrite KU. reflexivity. Qed.

Lemma rel_ready d k u kd f: R d k -> dunit_of designs u = Some (kd, f) -> (vready (d u) <-> kready (k u)).
Proof. intros REL D. destruct (REL _ _ _ D) as (e & st & KU & E & KR). rewrite KU. exact (kready_iff _ _ _ _ _ _ E KR). Qed.

Lemma dunit_units u kd f: dunit_of designs u = Some (kd, f) -> H u = Some f.
Proof. unfold dunit_of, units_of. destruct (List.find _ designs) as [[kd' f']|]; intros E; inv E. reflexivity. Qed.

Lemma placed_refl m: placed base m m.
Proof.
  constructor.
  - intros b o NV LV. destruct NV. unfold live in LV. eapply Mem.perm_valid_block; eauto.
  - intros b1 o1 b2 o2 NV _ LV _. destruct NV. unfold live in LV. eapply Mem.perm_valid_block; eauto.
Qed.

(** ** Every finite run is one of the system that waits, for some timing *)

Notation gst := (Smallstep.state (Asm.semantics asm) * gdev)%type.

Definition zeros : timing := fun _ => O.

(** From [s1] to [s2], whatever the timing after that is. *)
Definition prun (s1: gst) (t: trace) (s2: gst) : Prop :=
  forall o2, exists o1, star (Closed.step (P zeros)) tt (s1, o1) t (s2, o2).

Lemma prun_refl s: prun s E0 s.
Proof. intros o. exists o. apply star_refl. Qed.

Lemma prun_trans s1 t1 s2 t2 s3: prun s1 t1 s2 -> prun s2 t2 s3 -> prun s1 (t1 ** t2) s3.
Proof.
  intros A B o3. destruct (B o3) as (o2 & SB). destruct (A o2) as (o1 & SA). exists o1. eapply star_trans; eauto.
Qed.

Definition g_mem (s: gst) : mem := asm_mem (snd (fst s)).

Lemma prun_one (s1: gst) t (s2: gst) :
  (forall o2, exists o1, gstep base designs tick2 ans2 (Asm.semantics asm) se (s1, o1) t (s2, o2)) ->
  placed base (g_mem s1) (g_mem s2) -> prun s1 t s2.
Proof.
  intros ST PL o2. destruct (ST o2) as (o1 & X). exists o1. apply star_one. split; [|exact PL].
  apply cstep_prog. exact X.
Qed.

Definition ocons (n: nat) (o: timing) : timing := fun k => match k with O => n | Datatypes.S k => o k end.

Lemma tnext_cons n o: tnext (ocons n o) = o.
Proof. reflexivity. Qed.

Definition omore (o: timing) : timing := ocons (Datatypes.S (o O)) (tnext o).

Lemma tless_more o: tless (omore o) = o.
Proof. apply functional_extensionality. intros [|k]; reflexivity. Qed.

Lemma ext_mem s q r s': Smallstep.at_external L s q -> Smallstep.after_external L s r s' ->
  asm_mem (snd s) = snd q /\ asm_mem (snd s') = snd r.
Proof. intros A B. split; [eapply at_mem; eauto | eapply after_mem; eauto]. Qed.

Lemma catch_prun s q g g': Smallstep.at_external L s q -> catch_up q g g' -> prun (s, g) E0 (s, g').
Proof.
  intros AT C. induction C as [g|g1 g2 g3 T C IH]; [apply prun_refl|].
  change E0 with (E0 ** E0). eapply prun_trans; [|exact IH]. apply prun_one; [|apply placed_refl].
  intros o2. exists (ocons O o2).
  exact (gstep_tick base designs tick2 ans2 (Asm.semantics asm) se s q g1 g2 (ocons O o2) AT eq_refl T).
Qed.

(** An MMIO call changes the unit that it names, and no other. *)
Lemma tick_other d k q d' k' u v: gtick_asm base designs tick2 se (d, k) q (d', k') -> names_unit q u -> v <> u -> k' v = k v.
Proof.
  intros T N NE. inv T. unfold names_unit in N. cbn [fst snd] in N. unfold cview in *.
  match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv X end.
  destruct (read_args kk rs m) as (l & E). match goal with A: _ = asm_args _ _ _ |- _ => rewrite E in A; inv A end.
  assert (u0 = u) by congruence. subst u0. unfold kupd. destruct (Int.eq_dec v u); [contradiction | reflexivity].
Qed.

Lemma catch_other q u v: forall g g', catch_up q g g' -> names_unit q u -> v <> u -> snd g' v = snd g v.
Proof.
  induction 1 as [g|[d1 k1] [d2 k2] g3 T C IH]; intros N NE; [reflexivity|].
  rewrite (IH N NE). cbn [snd]. eapply tick_other; eauto.
Qed.

Lemma ans_other d k q r d' k' u v: gans_asm base designs ans2 se (d, k) q r (d', k') -> names_unit q u -> v <> u -> k' v = k v.
Proof.
  intros A N NE. unfold names_unit in N.
  assert (X: exists b sg rs m0 v0 m1, (exists l, asm_args sg rs m0 = Vint u :: l) /\
            kanswer base designs se k (cview b sg rs m0) (cr v0 m1) k').
  { inv A; cbn [fst snd] in N.
    - exists b, (mmio_read_sig kk), rs, m, v0, m'. split; [|assumption]. destruct (read_args kk rs m) as (l & E). rewrite E, N. eauto.
    - exists b, (mmio_write_sig kk), rs, m, v0, m'. split; [|assumption]. destruct (write_args kk rs m) as (l & E). rewrite E, N. eauto. }
  destruct X as (b & sg & rs & m0 & v0 & m1 & (l & E) & K). unfold cview in K. rewrite E in K.
  inv K; try reflexivity; unfold kupd; destruct (Int.eq_dec v u); try contradiction; reflexivity.
Qed.

Theorem fstep_match s g b t s' g' b':
  fstep (s, g, b) t (s', g', b') -> placed base (asm_mem (snd s)) (asm_mem (snd s')) ->
  R (fst g) (snd g) -> lagged (snd g) b -> prun (s, g) t (s', g') /\ lagged (snd g') b'.
Proof.
  intros ST PL REL LAG. inv ST.
  - split; [|exact LAG]. apply prun_one; [|exact PL]. intros o2. exists o2. apply gstep_internal. assumption.
  - split; [|exact LAG]. intros o2. exists o2. apply star_one. split; [|exact PL].
    eapply (@cstep_env (li_dev Asm.li_asm gdev) _ _ _ _ _ (q, g') t (r, g')).
    + repeat split; auto.
    + constructor; auto.
    + repeat split; auto.
  - split; [apply prun_refl|]. intros v kd' f' D'. unfold kupd. destruct (Int.eq_dec v u) as [->|NE]; [|eauto].
    destruct (LAG _ _ _ D') as (n & E & A). exists (Datatypes.S n). split.
    + rewrite citer_S, <- E. eapply cyc_any; eauto. rewrite E, citer_design. eapply rel_design; eauto.
    + intros j J. destruct (Nat.eq_dec j n) as [->|]; [rewrite <- E; assumption | apply A; lia].
  - split; [|exact LAG]. apply prun_one; [|exact PL]. intros o2. exists (omore o2).
    match goal with X: fbusy _ _ _ |- _ => inv X end. destruct g' as [d k]. cbn [fst snd] in *.
    match goal with X: kbusy _ _ _ _ _ |- _ => inv X end.
    match goal with D: dunit_of _ _ = Some _, NR: ~ kready _ |- _ =>
      destruct (LAG _ _ _ D) as (n & LN); pose proof (lag_unready _ _ _ LN NR) as NK end.
    match goal with A: Smallstep.at_external _ _ ?q0, F: Smallstep.after_external _ _ ?r0 _ |- _ =>
      assert (GB: gbusy_asm designs se (d, k) q0 r0) end.
    2: { match goal with A: Smallstep.at_external _ _ ?q0, F: Smallstep.after_external _ _ ?r0 _ |- _ =>
           pose proof (gstep_busy base designs tick2 ans2 (Asm.semantics asm) se _ _ _ _ (d, k) (omore o2) (o2 O) A eq_refl GB F) as X end.
         rewrite tless_more in X. exact X. }
    eapply gbusy_asm_intro; [eassumption | assumption | |]; unfold cview in *;
      match goal with E: _ = asm_args _ _ _ |- _ => rewrite <- E end.
    + econstructor; eauto.
    + econstructor; eauto; [eapply dunit_units; eauto|]. rewrite (rel_ready _ _ _ _ _ REL ltac:(eassumption)). exact NK.
  - destruct g as [d0 k0]. cbn [fst snd] in *. split.
    + rewrite <- (E0_left E0). eapply prun_trans; [eapply catch_prun; eauto|]. apply prun_one; [|exact PL].
      intros o2. exists o2. eapply gstep_mmio; eauto.
    + intros v kd' f' D'. unfold kupd. destruct (Int.eq_dec v u) as [->|NE].
      * exists O. split; [reflexivity | intros j J; lia].
      * destruct (LAG _ _ _ D') as (n & LN). exists n.
        rewrite (ans_other _ _ _ _ _ _ u v ltac:(eassumption) ltac:(eassumption) NE).
        pose proof (catch_other _ u v _ _ ltac:(eassumption) ltac:(eassumption) NE) as X. cbn [snd] in X. rewrite X. exact LN.
Qed.

(** ** It does not get stuck *)

Lemma fans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Proof. intros. eapply vanswer_shrinks; eauto. Qed.
Lemma ftick_ok: forall d q d' k,
  tick2 se d q d' -> R d k -> realizes base (cq_mem q) -> exists k', ktick_x base designs se k q k' /\ R d' k'.
Proof. intros. eapply tick_ok_d; eauto. Qed.
Lemma fans_keeps: forall d q r d' k k', ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Proof. intros. eapply ans_keeps_d; eauto. Qed.

Notation INV := (ginv base designs tick2 ans2 asm lib p1 zeros).

Lemma inv_star s t s': star (Closed.step (P zeros)) tt s t s' -> INV s -> INV s'.
Proof. intros ST I. exact (ginv_star base designs tick2 ans2 asm lib p1 zeros _ (fun m X => X) fans_shrinks ftick_ok fans_keeps _ _ _ ST I). Qed.

(** Where the waiting system, with the CPU going on at once ([zeros]),
    can go from [s]: on, or it has finished.  This will come from the
    source program. *)
Definition goes_on (s: gst) : Prop :=
  forall s', star (Closed.step (P zeros)) tt (s, zeros) E0 (s', zeros) ->
    (exists i, Closed.final_state (P zeros) (s', zeros) i) \/
    (exists t s2, Closed.step (P zeros) tt (s', zeros) t s2).

Lemma ldet: lts_determinate L se.
Proof. exact (Asm.semantics_determinate asm se). Qed.

Lemma gans_mmio g q r g': gans_asm base designs ans2 se g q r g' -> mmio_asm se q.
Proof. intros A. inv A; [eapply mmio_asm_read; eauto | eapply mmio_asm_write; eauto]. Qed.

Lemma gtick_mmio g q g': gtick_asm base designs tick2 se g q g' -> mmio_asm se q.
Proof. intros A. inv A. eapply mmio_asm_read; eauto. Qed.

(** An answer goes to a unit that is ready, and names it. *)
Lemma gans_ready d k q r g': R d k -> gans_asm base designs ans2 se (d, k) q r g' ->
  exists u kd f, names_unit q u /\ dunit_of designs u = Some (kd, f) /\ kready (k u).
Proof.
  intros REL A.
  assert (X: exists b sg rs m0 r0 d', q = (rs, m0) /\ (exists l, asm_args sg rs m0 = arg1 rs m0 :: l) /\ ans2 se d (cview b sg rs m0) r0 d').
  { inv A.
    - exists b, (mmio_read_sig kk), rs, m, (cr v m'), d'. split; [reflexivity|]. split; [apply read_args | assumption].
    - exists b, (mmio_write_sig kk), rs, m, (cr v m'), d'. split; [reflexivity|]. split; [apply write_args | assumption]. }
  destruct X as (b & sg & rs & m0 & r0 & d' & -> & (l & E) & AN). unfold cview in AN. rewrite E in AN. unfold names_unit. cbn [fst snd].
  inv AN; match goal with U: units_of _ _ = Some _ |- _ => destruct (units_of_dunit _ _ _ U) as (kd & D) end;
    eexists _, kd, _; (split; [first [reflexivity | eassumption | symmetry; eassumption]|]); (split; [exact D|]);
    apply (rel_ready _ _ _ _ _ REL D); assumption.
Qed.

Lemma gtick_names d k q g': gtick_asm base designs tick2 se (d, k) q g' ->
  exists u kd f xt, names_unit q u /\ dunit_of designs u = Some (kd, f) /\ ~ kready (k u) /\ snd g' = kupd k u (ncycu xt (k u)).
Proof.
  intros T. inv T. unfold names_unit. cbn [fst snd]. unfold cview in *.
  match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv X end.
  destruct (read_args kk rs m) as (l & E). match goal with A: _ = asm_args _ _ _ |- _ => rewrite E in A; inv A end.
  eexists _, kd, f, _. split; [first [reflexivity | eassumption | symmetry; eassumption]|]. eauto.
Qed.

Lemma kupd_same k u x: kupd k u x u = x.
Proof. unfold kupd. destruct (Int.eq_dec u u); congruence. Qed.

(** The CPU waits for the status of a unit that is already done: it gets
    there. *)
Lemma catches n: forall s d k b q u kd f,
  goes_on (s, (d, k)) -> INV ((s, (d, k)), zeros) ->
  Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u -> dunit_of designs u = Some (kd, f) ->
  lag n (k u) (b u) -> kready (b u) ->
  exists d1 k1 r d2 k2 s2, catch_up q (d, k) (d1, k1) /\ k1 u = b u /\
    gans_asm base designs ans2 se (d1, k1) q r (d2, k2) /\ Smallstep.after_external L s r s2 /\
    placed base (asm_mem (snd s)) (asm_mem (snd s2)).
Proof.
  pose proof ldet as D. induction n as [|n IH]; intros s d k b q u kd f GO I AT MM NU DU LN RB.
  all: destruct (GO _ (star_refl _ _ _)) as [(i & r & _ & F) | (t & [[s2 g2] o2] & [ST PL])].
  1, 3: exfalso; destruct F as [F _]; exact (sd_final_noext D _ _ _ F AT).
  all: inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst;
    [|exfalso; destruct AT1 as (A1 & N1 & _); rewrite (sd_at_external_determ D _ _ _ AT A1) in MM; exact (N1 MM)].
  all: cbn in ST1; inv ST1; try (match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end);
    try (exfalso; eapply (sd_at_external_nostep D); eauto; fail);
    match goal with A: Smallstep.at_external _ _ ?q0 |- _ => assert (q0 = q) by (eapply (sd_at_external_determ D); eauto); subst q0 end.
  - (* a tick, though the unit is ready *)
    exfalso. match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => destruct (gtick_names _ _ _ _ T) as (u1 & kd1 & f1 & xt & N1 & D1 & NR & _) end.
    unfold names_unit in *. assert (u1 = u) by congruence. subst u1. destruct LN as [E _]. cbn [citer] in E. rewrite <- E in NR. exact (NR RB).
  - destruct g2 as [d2 k2]. destruct LN as [E _]. cbn [citer] in E. exists d, k. eexists _, d2, k2, s2.
    split; [apply catch_nil|]. split; [symmetry; exact E|]. split; [eassumption|]. split; [eassumption | exact PL].
  - (* a cycle *)
    match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => rename T into TK end.
    destruct (gtick_names _ _ _ _ TK) as (u1 & kd1 & f1 & xt & N1 & D1 & NR & EK).
    unfold names_unit in N1, NU. assert (u1 = u) by congruence. subst u1. destruct g2 as [d1 k1]. cbn [snd] in EK. subst k1.
    assert (S1: Closed.step (P zeros) tt ((s2, (d, k)), zeros) E0 ((s2, (d1, kupd k u (ncycu xt (k u)))), zeros)) by (split; [exact ST | exact PL]).
    destruct (IH s2 d1 (kupd k u (ncycu xt (k u))) b q u kd f) as (d3 & k3 & r & d4 & k4 & s4 & C & E & A & F & PL2); auto.
    + intros s' SS. apply GO. eapply star_step; [exact S1 | exact SS | reflexivity].
    + eapply inv_star; [apply star_one; exact S1 | exact I].
    + rewrite kupd_same. rewrite (cyc_any u kd f (k u) xt DU) by (eapply rel_design; [exact (proj2 I) | exact DU]).
      apply lag_tick. exact LN.
    + exists d3, k3, r, d4, k4, s4. split; [eapply catch_cons; eauto|]. auto.
  - (* an answer, though the unit is not ready *)
    exfalso. match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => destruct (gans_ready _ _ _ _ _ (proj2 I) T) as (u1 & kd1 & f1 & N1 & D1 & RD) end.
    unfold names_unit in *. assert (u1 = u) by congruence. subst u1. destruct (lag_ready _ _ _ LN RD) as [X _]. discriminate X.
Qed.

Theorem fstep_progress s g b:
  goes_on (s, g) -> INV ((s, g), zeros) -> lagged (snd g) b ->
  (exists i, Closed.final_state circuits_free (s, g, b) i) \/
  (exists t s', Closed.step circuits_free tt (s, g, b) t s').
Proof.
  intros GO I LAG. destruct g as [d k]. cbn [snd] in LAG. pose proof ldet as D.
  destruct (GO _ (star_refl _ _ _)) as [(i & r & FI & F) | (t & [[s2 g2] o2] & [ST PL])].
  { left. exists i, (fst r). split; [exact FI | exact (proj1 F)]. }
  right. inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  - cbn in ST1. inv ST1.
    + exists t, (s2, (d, k), b). split; [apply f_prog; assumption | exact PL].
    + match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => pose proof (gtick_mmio _ _ _ T) as MM;
        destruct (gtick_names _ _ _ _ T) as (u & kd & f & xt & N1 & D1 & NR & _) end.
      destruct (classic (kready (b u))) as [RB|NB].
      * destruct (LAG _ _ _ D1) as (n & LN).
        destruct (catches n s2 d k b _ u kd f GO I ltac:(eassumption) MM N1 D1 LN RB) as (d1 & k1 & r & d3 & k3 & s4 & C & E & A & F & PL2).
        eexists E0, (s4, (d3, k3), _). split; [eapply f_access; eauto | exact PL2].
      * eexists E0, (s2, (d, k), _). split; [eapply (f_clock _ _ _ u kd f xt0); eauto | apply placed_refl].
    + match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end.
    + match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => destruct (gans_ready _ _ _ _ _ (proj2 I) T) as (u & kd & f & N1 & D1 & RD) end.
      destruct (LAG _ _ _ D1) as (n & LN). destruct (lag_ready _ _ _ LN RD) as [_ E]. destruct g2 as [d2 k2].
      eexists E0, (s2, (d2, k2), _). split; [eapply f_access; eauto using catch_nil | exact PL].
  - destruct AT1 as (A1 & N1 & Q1). destruct AF as (B1 & B2 & B3). destruct q1 as [q gq], r as [r gr].
    inversion EN as [q0 g0 t0 r0 E1]; subst. cbn [fst snd] in *.
    exists t, (s2, (d, k), b). split; [eapply f_lib; eauto | exact PL].
Qed.

(** ** Whole runs *)

Lemma inv_timing s o1 o2: INV (s, o1) -> INV (s, o2).
Proof. intros I. exact I. Qed.

Lemma prun_inv s t s': prun s t s' -> INV (s, zeros) -> INV (s', zeros).
Proof. intros PR I. destruct (PR zeros) as (o1 & ST). eapply inv_star; [exact ST | exact (inv_timing _ _ _ I)]. Qed.

Lemma fstar_match s t s': star (Closed.step circuits_free) tt s t s' ->
  INV (fst s, zeros) -> lagged (snd (snd (fst s))) (snd s) ->
  prun (fst s) t (fst s') /\ INV (fst s', zeros) /\ lagged (snd (snd (fst s'))) (snd s').
Proof.
  induction 1 as [s|s1 t1 s2 t2 s3 t [ST PL] _ IH E]; intros I LAG.
  - split; [apply prun_refl | auto].
  - destruct s1 as [[s1 g1] b1], s2 as [[s2 g2] b2]. cbn [fst snd] in *.
    destruct (fstep_match _ _ _ _ _ _ _ ST PL (proj2 I) LAG) as [PR LAG2].
    pose proof (prun_inv _ _ _ PR I) as I2. destruct (IH I2 LAG2) as (PR3 & I3 & LAG3).
    split; [subst t; eapply prun_trans; eauto | auto].
Qed.

(** The timing is part of the state: the steps are the same whichever the
    run starts with. *)
Lemma step_any o1 o2 s t s': Closed.step (P o1) tt s t s' -> Closed.step (P o2) tt s t s'.
Proof.
  intros [ST PL]. split; [|exact PL]. inversion ST as [x y z ST1 | x q y r z AT EN AF]; subst.
  - apply cstep_prog. exact ST1.
  - eapply cstep_env; [exact AT | exact EN | exact AF].
Qed.

Lemma star_any o1 o2 s t s': star (Closed.step (P o1)) tt s t s' -> star (Closed.step (P o2)) tt s t s'.
Proof. induction 1; [apply star_refl|]. eapply star_step; [eapply step_any; eassumption | eassumption | assumption]. Qed.

Section SAFE.

Variable src: Closed.semantics.
Hypothesis SRC: forall o, only_source_unless (no_room base designs tick2 ans2 asm lib p1 o) src (P o).
Hypothesis SAFE: forall beh, program_behaves src beh -> not_wrong beh.

Lemma init_timing s o1 o2: Closed.initial_state (P o1) (s, o1) -> Closed.initial_state (P o2) (s, o2).
Proof.
  intros [(q & Q & (I & E & _)) LAY]. split; [|exact LAY]. exists q. split; [exact Q|]. split; [exact I|]. split; [exact E | reflexivity].
Qed.

(** A finite run of the units on their own clock. *)
Theorem free_run s0 t s:
  Closed.initial_state circuits_free s0 -> star (Closed.step circuits_free) tt s0 t s ->
  (* what happened is what the source does *)
  (exists beh, program_behaves src beh /\ behavior_prefix t beh) /\
  (* so is the end, if this is one *)
  (forall r, Closed.final_state circuits_free s r -> program_behaves src (Terminates t r)) /\
  (* and if not, it goes on, or there is no room for a new block *)
  ((exists r, Closed.final_state circuits_free s r) \/ (exists t' s', Closed.step circuits_free tt s t' s') \/
   (exists o, no_room base designs tick2 ans2 asm lib p1 o t)).
Proof.
  intros (g0 & I0 & ->) ST.
  assert (INV0: INV (g0, zeros)) by (exact (ginv_init base designs tick2 ans2 asm lib p1 zeros (fun k => init_ok_d base designs OK k) _ I0)).
  assert (LAG0: lagged (snd (snd g0)) (snd (snd g0))).
  { intros u kd f D. exists O. split; [reflexivity | intros j J; lia]. }
  destruct (fstar_match _ _ _ ST INV0 LAG0) as (PR & I & LAG). destruct s as [[s g] b]. cbn [fst snd] in *.
  destruct (PR zeros) as (o1 & RUN). apply (star_any zeros o1) in RUN. pose proof (init_timing _ _ o1 I0) as I1.
  assert (BEH: forall b0, state_behaves (P o1) ((s, g), zeros) b0 -> program_behaves (P o1) (behavior_app t b0)).
  { intros b0 SB. eapply program_runs; [exact I1|]. eapply state_behaves_app; [exact RUN | exact SB]. }
  split; [|split].
  - destruct (state_behaves_exists (P o1) ((s, g), zeros)) as (b0 & SB).
    destruct (only_source_safe _ _ _ (SRC o1) SAFE _ (BEH _ SB)) as [B | (t1 & E & _ & b1 & B1 & PF)].
    + eexists. split; [exact B | exists b0; reflexivity].
    + exists b1. split; [exact B1|]. destruct PF as (b2 & ->).
      destruct b0; cbn in E; inv E. exists (behavior_app t0 b2). rewrite <- behavior_app_assoc. reflexivity.
  - intros r (rr & FI & F).
    assert (FP: Closed.final_state (P o1) ((s, g), zeros) r) by (exists (rr, g); split; [exact FI | split; [exact F | reflexivity]]).
    assert (B: program_behaves (P o1) (Terminates t r)).
    { eapply program_runs; [exact I1|]. eapply state_terminates; [exact RUN | exact FP]. }
    destruct (only_source_safe _ _ _ (SRC o1) SAFE _ B) as [B1 | (t1 & E & _)]; [exact B1 | discriminate E].
  - destruct (classic (goes_on (s, g))) as [GO|NG].
    + destruct (fstep_progress s g b GO I LAG) as [F|X]; auto.
    + right. right. exists o1. unfold goes_on in NG. apply not_all_ex_not in NG. destruct NG as (s' & N).
      apply imply_to_and in N. destruct N as [RUN2 N]. apply not_or_and in N. destruct N as [NF NS].
      assert (GW: program_behaves (P o1) (Goes_wrong t)).
      { eapply program_runs; [exact I1|]. eapply state_goes_wrong.
        - eapply star_trans; [exact RUN | exact (star_any zeros o1 _ _ _ RUN2) | symmetry; apply E0_right].
        - intros t' s2 X. apply NS. exists t', s2. exact (step_any o1 zeros _ _ _ X).
        - intros r X. apply NF. exists r. exact X. }
      destruct (only_source_safe _ _ _ (SRC o1) SAFE _ GW) as [B | (t1 & E & NR & _)].
      * destruct (SAFE _ B).
      * inv E. exact NR.
Qed.

End SAFE.

End FREE.

(** ** The theorem *)

Theorem ursa_free_clock {ADP: Adapter} p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let F := circuits_free base designs asm lib p1 in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      forall s0 t s, Closed.initial_state F s0 -> star (Closed.step F) (Closed.globalenv F) s0 t s ->
        (exists beh, program_behaves src beh /\ behavior_prefix t beh) /\
        (forall r, Closed.final_state F s r -> program_behaves src (Terminates t r)) /\
        ((exists r, Closed.final_state F s r) \/ (exists t' s', Closed.step F (Closed.globalenv F) s t' s') \/
         (exists o, no_room base designs (vtick_q (units_of designs)) (vanswer (units_of designs)) asm lib p1 o t)).
Proof.
  intros T. destruct (ursa_circuits_whole p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib src F SAFE s0 t s I ST.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
  exact (free_run base designs OKD WF asm lib p1 src (fun o => X base lib o) SAFE s0 t s I ST).
Qed.
