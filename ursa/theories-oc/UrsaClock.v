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

Require Import UrsaCircuitsWhole UrsaTheorem UrsaRuns.
Require UrsaNoExt.
From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require ClassicalEpsilon.

Local Open Scope Z_scope.

(** Inverts a fact about an MMIO call, and keeps the list of its arguments as
    [asm_args sg rs m].  Where the calling convention has no parameter (RV64),
    [inv] would compute that list and lose it. *)
Ltac inv_args X :=
  unfold cview in X;
  match type of X with context [asm_args ?sg ?rs ?m] =>
    let args := fresh "args" in let E := fresh "E" in
    remember (asm_args sg rs m) as args eqn:E in X; inv X
  end.


Section FREE.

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
Notation catch_up := (catch_up base designs tick2 p1).
Notation prun := (prun base designs tick2 ans2 asm lib p1).
Notation kplus := (kplus base designs tick2 ans2 asm lib p1).
Notation goes_on := (goes_on base designs tick2 ans2 asm lib p1).
Notation never_stuck := (never_stuck base designs tick2 ans2 asm lib p1).

(** ** The system *)

(** The CPU; the units as it has last seen them, with the values that
    their registers stand for; the units as they are. *)
Definition fstate : Type := (Smallstep.state (Asm.semantics asm) * gdev * kdev)%type.

Inductive fbusy (b: kdev) : query Asm.li_asm -> reply Asm.li_asm -> Prop :=
  | fbusy_intro b0 rs m v m':
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b0 ->
      rs Asm.PC = Vptr b0 Ptrofs.zero ->
      kbusy designs se b (cview b0 (mmio_read_sig MK_i64) rs m) (cr v m') ->
      fbusy b (rs, m) (asm_ret (mmio_read_sig MK_i64) v rs, m').

Inductive fstep : label -> fstate -> trace -> fstate -> Prop :=
  (* the CPU *)
  | f_prog s t s' g b:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> fstep Cpu (s, g, b) t (s', g, b)
  | f_lib s q t r s' g b:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      fstep Cpu (s, g, b) t (s', g, b)
  (* a clock cycle of a unit, whatever the CPU does, and whatever the
     adapter would answer *)
  | f_clock s g b u kd f xt:
      dunit_of designs u = Some (kd, f) -> ~ kready (b u) ->
      fstep (Clock u) (s, g, b) E0 (s, g, kupd b u (ncycu xt (b u)))
  (* a read of the status of a unit that runs *)
  | f_busy s q r s' g b u:
      Smallstep.at_external L s q -> names_unit q u -> fbusy b q r -> Smallstep.after_external L s r s' ->
      fstep (Busy u) (s, g, b) E0 (s', g, b)
  (* another access: the registers of the unit as it is, answered as
     before *)
  | f_access s q r s' g d k d' k' b u:
      Smallstep.at_external L s q -> names_unit q u ->
      catch_up q g (d, k) -> k u = b u ->
      gans_asm base designs ans2 se (d, k) q r (d', k') -> Smallstep.after_external L s r s' ->
      fstep Cpu (s, g, b) E0 (s', (d', k'), kupd b u (k' u)).

Definition f_mem (s: fstate) : mem := asm_mem (snd (fst (fst s))).

(** New blocks go where there is room, as in [circuits_placed]. *)
Definition circuits_free : Closed.semantics :=
  {| Closed.state := fstate;
     Closed.genvtype := unit;
     Closed.step _ s t s' := (exists l, fstep l s t s') /\ placed base (f_mem s) (f_mem s');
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

(** ** Every finite run is one of the system that waits, for some timing *)

(** An MMIO call changes the unit that it names, and no other. *)
Lemma tick_other d k q d' k' u v: gtick_asm base designs tick2 se (d, k) q (d', k') -> names_unit q u -> v <> u -> k' v = k v.
Proof.
  intros T N NE. inv T. unfold names_unit in N. cbn [fst snd] in N. unfold cview in *.
  match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv_args X end.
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

(** What a step is in the system that waits: a clock cycle of a unit is
    none, until the CPU learns of it. *)
Definition explained (l: label) (s: Smallstep.state (Asm.semantics asm)) (g: gdev) (b: kdev) (t: trace)
                     (s': Smallstep.state (Asm.semantics asm)) (g': gdev) (b': kdev) : Prop :=
  match l with
  | Clock u => s' = s /\ g' = g /\ t = E0 /\ ~ kready (b u) /\ exists xt, b' = kupd b u (ncycu xt (b u))
  | Busy u => kplus Waits (s, g) t (s', g') /\ g' = g /\ b' = b /\ (exists x, dunit_of designs u = Some x) /\ ~ kready (b u) /\
      exists q, Smallstep.at_external L s q /\ mmio_asm se q /\ names_unit q u
  | Cpu => exists n, kplus (Ticks n) (s, g) t (s', g') /\
      (n = O -> forall v x, dunit_of designs v = Some x -> kready (snd g v) \/ (snd g' v = snd g v /\ b' v = b v))
  end.

Theorem fstep_kind l s g b t s' g' b':
  fstep l (s, g, b) t (s', g', b') -> placed base (asm_mem (snd s)) (asm_mem (snd s')) ->
  R (fst g) (snd g) -> lagged (snd g) b -> explained l s g b t s' g' b' /\ lagged (snd g') b'.
Proof.
  intros ST PL REL LAG. inv ST; cbn [explained].
  - split; [|exact LAG]. exists O. split; [|auto]. apply kplus_one; [|exact PL]. intros o. apply gstep_internal. assumption.
  - split; [|exact LAG]. exists O. split; [|auto]. intros o2. rewrite before_0. apply plus_one. split; [|exact PL].
    eapply (@cstep_env (li_dev Asm.li_asm gdev) _ _ _ _ _ (q, g') t (r, g')).
    + repeat split; auto.
    + constructor; auto.
    + repeat split; auto.
  - split; [repeat split; eauto|]. intros v kd' f' D'. unfold kupd. destruct (Int.eq_dec v u) as [->|NE]; [|eauto].
    destruct (LAG _ _ _ D') as (n & E & A). exists (Datatypes.S n). split.
    + rewrite citer_S, <- E. eapply cyc_any; eauto. rewrite E, citer_design. eapply rel_design; eauto.
    + intros j J. destruct (Nat.eq_dec j n) as [->|]; [rewrite <- E; assumption | apply A; lia].
  - split; [|exact LAG].
    match goal with X: fbusy _ _ _ |- _ => inv X end. destruct g' as [d k]. cbn [fst snd] in *.
    match goal with X: kbusy _ _ _ _ _ |- _ => inv_args X end.
    match goal with E: _ = asm_args _ _ _ |- _ => rename E into EA end.
    assert (UU: u0 = u).
    { destruct (read_args MK_i64 rs m') as (l & E). rewrite <- EA in E. injection E as E1 _.
      match goal with N: names_unit _ u |- _ => unfold names_unit in N; cbn [fst snd] in N end. congruence. }
    subst u0.
    match goal with D: dunit_of _ _ = Some _, NR: ~ kready _ |- _ =>
      destruct (LAG _ _ _ D) as (n & LN); pose proof (lag_unready _ _ _ LN NR) as NK end.
    split; [|split; [reflexivity|]; split; [reflexivity|]; split; [eauto|]; split; [assumption|]; eexists; split; [eassumption|]; split; [eapply mmio_asm_read; eauto | assumption]].
    eapply kplus_busy; [eassumption | | eassumption | exact PL].
    eapply gbusy_asm_intro; [eassumption | assumption | |]; unfold cview in *; rewrite <- EA.
    + econstructor; eauto.
    + econstructor; eauto; [eapply dunit_units; eauto|]. rewrite (rel_ready _ _ _ _ _ REL ltac:(eassumption)). exact NK.
  - destruct g as [d0 k0]. cbn [fst snd] in *.
    match goal with C: catch_up _ _ _ |- _ => destruct (catch_count _ _ _ _ _ _ _ C) as (n & CN) end. split.
    + exists n. split.
      * eapply kplus_catch; eauto. apply kplus_one; [|exact PL]. intros o. eapply gstep_mmio; eauto.
      * intros -> v x D'. inv CN. unfold kupd. destruct (Int.eq_dec v u) as [->|NE].
        -- left. destruct (gans_ready _ _ _ _ _ REL ltac:(eassumption)) as (u1 & kd1 & f1 & N1 & _ & RD).
           unfold names_unit in *. assert (u1 = u) by congruence. subst u1. exact RD.
        -- right. split; [eapply ans_other; eauto | reflexivity].
    + intros v kd' f' D'. unfold kupd. destruct (Int.eq_dec v u) as [->|NE].
      * exists O. split; [reflexivity | intros j J; lia].
      * destruct (LAG _ _ _ D') as (m & LN). exists m.
        rewrite (ans_other _ _ _ _ _ _ u v ltac:(eassumption) ltac:(eassumption) NE).
        pose proof (catch_other _ u v _ _ ltac:(eassumption) ltac:(eassumption) NE) as X. cbn [snd] in X. rewrite X. exact LN.
Qed.

Theorem fstep_match s g b t s' g' b':
  (exists l, fstep l (s, g, b) t (s', g', b')) -> placed base (asm_mem (snd s)) (asm_mem (snd s')) ->
  R (fst g) (snd g) -> lagged (snd g) b -> prun (s, g) t (s', g') /\ lagged (snd g') b'.
Proof.
  intros [l ST] PL REL LAG. destruct (fstep_kind _ _ _ _ _ _ _ _ ST PL REL LAG) as [X L2]. split; [|exact L2].
  destruct l; cbn [explained] in X.
  - destruct X as (n & K & _). eapply kplus_prun; eauto.
  - destruct X as (-> & -> & -> & _). apply prun_refl.
  - destruct X as (K & _). eapply kplus_prun; eauto.
Qed.

(** ** It does not get stuck *)

Lemma fans_shrinks: forall se d q r d', ans2 se d q r d' -> shrinks (cq_mem q) (cr_mem r).
Proof. intros. eapply vanswer_shrinks; eauto. Qed.
Lemma ftick_ok: forall d q d' k,
  tick2 se d q d' -> R d k -> realizes base (cq_mem q) ->
  (exists k', ktick_x base designs se k q k') /\ (forall k', ktick_x base designs se k q k' -> R d' k').
Proof. intros. eapply tick_ok_d; eauto. Qed.
Lemma fans_keeps: forall d q r d' k k', ans2 se d q r d' -> kanswer base designs se k q r k' -> R d k -> R d' k'.
Proof. intros. eapply ans_keeps_d; eauto. Qed.

Notation INV := (ginv base designs tick2 ans2 asm lib p1 zeros).

Lemma inv_star s t s': star (Closed.step (P zeros)) tt s t s' -> INV s -> INV s'.
Proof. intros ST I. exact (ginv_star base designs tick2 ans2 asm lib p1 zeros _ (fun m X => X) fans_shrinks ftick_ok fans_keeps _ _ _ ST I). Qed.

Lemma ldet: lts_determinate L se.
Proof. exact (Asm.semantics_determinate asm se). Qed.

Lemma gans_mmio g q r g': gans_asm base designs ans2 se g q r g' -> mmio_asm se q.
Proof. intros A. inv A; [eapply mmio_asm_read; eauto | eapply mmio_asm_write; eauto]. Qed.

Lemma gtick_mmio g q g': gtick_asm base designs tick2 se g q g' -> mmio_asm se q.
Proof. intros A. inv A. eapply mmio_asm_read; eauto. Qed.

Lemma gtick_names d k q g': gtick_asm base designs tick2 se (d, k) q g' ->
  exists u kd f xt, names_unit q u /\ dunit_of designs u = Some (kd, f) /\ ~ kready (k u) /\ snd g' = kupd k u (ncycu xt (k u)).
Proof.
  intros T. inv T. unfold names_unit. cbn [fst snd]. unfold cview in *.
  match goal with X: ktick_x _ _ _ _ _ _ |- _ => inv_args X end.
  destruct (read_args kk rs m) as (l & E). match goal with A: _ = asm_args _ _ _ |- _ => rewrite E in A; inv A end.
  eexists _, kd, f, _. split; [first [reflexivity | eassumption | symmetry; eassumption]|]. eauto.
Qed.

(** An access to a unit does not need room in memory. *)
Lemma mmio_placed s g o t s' g' o' q:
  Closed.step (G zeros) tt ((s, g), o) t ((s', g'), o') -> Smallstep.at_external L s q -> mmio_asm se q ->
  placed base (asm_mem (snd s)) (asm_mem (snd s')).
Proof.
  pose proof ldet as D. intros ST AT MM. inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  2: { exfalso. destruct AT1 as (A1 & N1 & _). rewrite (sd_at_external_determ D _ _ _ AT A1) in MM. exact (N1 MM). }
  cbn in ST1. inv ST1; try (exfalso; eapply (sd_at_external_nostep D); eauto; fail); try apply placed_refl;
    match goal with A: Smallstep.at_external _ _ ?q0, F: Smallstep.after_external _ _ ?r0 _ |- _ =>
      destruct (ext_mem asm p1 _ _ _ _ A F) as [M1 M2]; rewrite M1, M2 end.
  - match goal with X: gbusy_asm _ _ _ _ _ |- _ => inv X end. match goal with X: kbusy _ _ _ _ _ |- _ => inv_args X end. apply placed_refl.
  - match goal with X: gans_asm _ _ _ _ _ _ _ _ |- _ => inv X end; match goal with X: vanswer _ _ _ _ _ _ |- _ => inv X end; apply placed_refl.
Qed.

(** The CPU waits for the status of a unit that is already done: it gets
    there. *)
Lemma catches n: forall s d k b q u kd f,
  never_stuck (s, (d, k)) -> INV ((s, (d, k)), zeros) ->
  Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u -> dunit_of designs u = Some (kd, f) ->
  lag n (k u) (b u) -> kready (b u) ->
  exists d1 k1 r d2 k2 s2, catch_up q (d, k) (d1, k1) /\ k1 u = b u /\
    gans_asm base designs ans2 se (d1, k1) q r (d2, k2) /\ Smallstep.after_external L s r s2 /\
    placed base (asm_mem (snd s)) (asm_mem (snd s2)).
Proof.
  pose proof ldet as D. induction n as [|n IH]; intros s d k b q u kd f GO I AT MM NU DU LN RB.
  all: destruct (GO zeros _ zeros (star_refl _ _ _)) as [(i & r & _ & F) | (t & [[s2 g2] o2] & ST)];
    try pose proof (mmio_placed _ _ _ _ _ _ _ _ ST AT MM) as PL.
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
    + eapply never_stuck_tick; eauto.
    + eapply inv_star; [apply star_one; exact S1 | exact I].
    + rewrite kupd_same. rewrite (cyc_any u kd f (k u) xt DU) by (eapply rel_design; [exact (proj2 I) | exact DU]).
      apply lag_tick. exact LN.
    + exists d3, k3, r, d4, k4, s4. split; [eapply catch_cons; eauto|]. auto.
  - (* an answer, though the unit is not ready *)
    exfalso. match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => destruct (gans_ready _ _ _ _ _ (proj2 I) T) as (u1 & kd1 & f1 & N1 & D1 & RD) end.
    unfold names_unit in *. assert (u1 = u) by congruence. subst u1. destruct (lag_ready _ _ _ LN RD) as [X _]. discriminate X.
Qed.

(** The CPU can go on: not only the clock of some unit. *)
Theorem fstep_progress s g b:
  goes_on (s, g) -> INV ((s, g), zeros) -> lagged (snd g) b ->
  (exists i, Closed.final_state circuits_free (s, g, b) i) \/
  (exists l t s', (forall u, l <> Clock u) /\ fstep l (s, g, b) t s' /\ placed base (f_mem (s, g, b)) (f_mem s')).
Proof.
  intros GO I LAG. destruct g as [d k]. cbn [snd] in LAG. pose proof ldet as D.
  destruct (GO zeros _ zeros (star_refl _ _ _)) as [(i & r & FI & F) | (t & [[s2 g2] o2] & [ST PL])].
  { left. exists i, (fst r). split; [exact FI | exact (proj1 F)]. }
  right. inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  - cbn in ST1. inv ST1.
    + exists Cpu, t, (s2, (d, k), b). split; [discriminate|]. split; [apply f_prog; assumption | exact PL].
    + match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => pose proof (gtick_mmio _ _ _ T) as MM;
        destruct (gtick_names _ _ _ _ T) as (u & kd & f & xt & N1 & D1 & NR & _) end.
      destruct (classic (kready (b u))) as [RB|NB].
      * destruct (LAG _ _ _ D1) as (n & LN).
        destruct (catches n s2 d k b _ u kd f (goes_never_stuck _ _ _ _ _ _ _ _ GO) I ltac:(eassumption) MM N1 D1 LN RB) as (d1 & k1 & r & d3 & k3 & s4 & C & E & A & F & PL2).
        eexists Cpu, E0, (s4, (d3, k3), _). split; [discriminate|]. split; [eapply f_access; eauto | exact PL2].
      * (* it gets BUSY: what the waiting system does for another timing *)
        destruct (GO (fun _ => 1%nat) _ _ (star_refl _ _ _)) as [(i & r & _ & F) | (t1 & [[s3 g3] o3] & [ST2 PL2])].
        { exfalso. destruct F as [F _]. exact (sd_final_noext D _ _ _ F ltac:(eassumption)). }
        inversion ST2 as [x1 y1 z1 ST3 | x1 q2 y1 r1 z1 AT2 EN2 AF2]; subst.
        2: { exfalso. destruct AT2 as (A2 & N2 & _). match goal with A: Smallstep.at_external _ _ ?q0, M: mmio_asm _ ?q0 |- _ => rewrite (sd_at_external_determ D _ _ _ A A2) in M; exact (N2 M) end. }
        cbn in ST3. inv ST3; try (match goal with O0: 1%nat = O |- _ => discriminate O0 end); try discriminate;
          try (exfalso; eapply (sd_at_external_nostep D); eauto; fail);
          match goal with A1: Smallstep.at_external _ _ ?q0, A2: Smallstep.at_external _ _ ?q1 |- _ => tryif constr_eq q0 q1 then fail else (assert (q0 = q1) by (eapply (sd_at_external_determ D); eauto); subst q0) end.
        -- match goal with X: gbusy_asm _ _ _ _ _ |- _ => inv X end. unfold cview in *.
           match goal with X: kbusy _ _ _ _ _ |- _ => inv_args X end.
           eexists (Busy u), E0, (s3, (d, k), b). split; [discriminate|]. split; [|exact PL2].
           eapply f_busy; [eassumption | exact N1 | | eassumption]. econstructor; [eassumption | assumption |].
           unfold cview. match goal with E: _ :: _ = asm_args _ _ _ |- _ => rewrite <- E end.
           match goal with E: _ :: _ = asm_args _ ?rs ?m |- _ => destruct (read_args MK_i64 rs m) as (l & EA); rewrite <- E in EA; injection EA as EU _ end.
           unfold names_unit in N1. cbn [fst snd] in N1. rewrite N1 in EU. injection EU as ->. econstructor; eauto.
        -- exfalso. match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => destruct (gans_ready _ _ _ _ _ (proj2 I) T) as (u2 & kd2 & f2 & N2 & D2 & RD) end.
           unfold names_unit in N1, N2. assert (u2 = u) by congruence. subst u2. exact (NR RD).
    + match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end.
    + match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => destruct (gans_ready _ _ _ _ _ (proj2 I) T) as (u & kd & f & N1 & D1 & RD) end.
      destruct (LAG _ _ _ D1) as (n & LN). destruct (lag_ready _ _ _ LN RD) as [_ E]. destruct g2 as [d2 k2].
      eexists Cpu, E0, (s2, (d2, k2), _). split; [discriminate|]. split; [eapply f_access; eauto using catch_nil | exact PL].
  - destruct AT1 as (A1 & N1 & Q1). destruct AF as (B1 & B2 & B3). destruct q1 as [q gq], r as [r gr].
    inversion EN as [q0 g0 t0 r0 E1]; subst. cbn [fst snd] in *.
    exists Cpu, t, (s2, (d, k), b). split; [discriminate|]. split; [eapply f_lib; eauto | exact PL].
Qed.

(** *** A unit that never stops *)

(** The CPU waits for a unit that is not ready: the system that waits can
    have a clock cycle. *)
Lemma ticks_on s g q u kd f:
  never_stuck (s, g) -> INV ((s, g), zeros) -> Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u ->
  dunit_of designs u = Some (kd, f) -> ~ kready (snd g u) ->
  exists g1, Closed.step (P zeros) tt ((s, g), zeros) E0 ((s, g1), zeros) /\ never_stuck (s, g1) /\ snd g1 u = ncycu xt0 (snd g u).
Proof.
  pose proof ldet as D. destruct g as [d k]. cbn [snd]. intros GO I AT MM NU DU NR.
  destruct (GO zeros _ zeros (star_refl _ _ _)) as [(i & r & _ & F) | (t & [[s2 g2] o2] & ST)].
  { exfalso. destruct F as [F _]. exact (sd_final_noext D _ _ _ F AT). }
  pose proof (mmio_placed _ _ _ _ _ _ _ _ ST AT MM) as PL.
  inversion ST as [x y z ST1 | x q1 y r z AT1 EN AF]; subst.
  2: { exfalso. destruct AT1 as (A1 & N1 & _). rewrite (sd_at_external_determ D _ _ _ AT A1) in MM. exact (N1 MM). }
  cbn in ST1. inv ST1; try (match goal with O0: zeros O = Datatypes.S _ |- _ => discriminate O0 end);
    try (exfalso; eapply (sd_at_external_nostep D); eauto; fail);
    match goal with A: Smallstep.at_external _ _ ?q0 |- _ => assert (q0 = q) by (eapply (sd_at_external_determ D); eauto); subst q0 end.
  - match goal with T: gtick_asm _ _ _ _ _ _ _ |- _ => destruct (gtick_names _ _ _ _ T) as (u1 & kd1 & f1 & xt & N1 & D1 & _ & EK) end.
    unfold names_unit in N1, NU. assert (u1 = u) by congruence. subst u1.
    exists g2. split; [split; [exact ST | exact PL]|]. split; [eapply never_stuck_tick; eauto|]. rewrite EK, kupd_same. apply (cyc_any u kd f _ _ DU).
    eapply rel_design; [exact (proj2 I) | exact DU].
  - exfalso. match goal with T: gans_asm _ _ _ _ _ _ _ _ |- _ => destruct (gans_ready _ _ _ _ _ (proj2 I) T) as (u1 & kd1 & f1 & N1 & D1 & RD) end.
    unfold names_unit in *. assert (u1 = u) by congruence. subst u1. exact (NR RD).
Qed.

Theorem never_ready s q u kd f: Smallstep.at_external L s q -> mmio_asm se q -> names_unit q u -> dunit_of designs u = Some (kd, f) ->
  forall g, never_stuck (s, g) -> INV ((s, g), zeros) -> (forall n, ~ kready (citer n (snd g u))) ->
  forever_silent (Closed.step (P zeros)) tt ((s, g), zeros).
Proof.
  intros AT MM NU DU. cofix CIH. intros g GO I NR.
  destruct (ticks_on s g q u kd f GO I AT MM NU DU (NR O)) as (g1 & ST & GO1 & E).
  econstructor; [exact ST|]. apply CIH.
  - exact GO1.
  - eapply inv_star; [apply star_one; exact ST | exact I].
  - intros n. rewrite E. exact (NR (Datatypes.S n)).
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

(** ** Infinite runs *)

(** A clock cycle of a ready unit, which is not a step above, or a step. *)
Definition lstep (l: label) (x: fstate) (t: trace) (x': fstate) : Prop :=
  (exists u, l = Clock u /\ kready (snd x u) /\ x' = x /\ t = E0) \/
  (fstep l x t x' /\ placed base (f_mem x) (f_mem x')).

Section ENDLESSRUN.

Variables (x: nat -> fstate) (tr: nat -> trace) (lb: nat -> label).
Hypothesis STEP: forall i, lstep (lb i) (x i) (tr i) (x (Datatypes.S i)).
Hypothesis FAIR: fair_run lb.
Hypothesis I0: INV (fst (x O), zeros).
Hypothesis L0: lagged (snd (snd (fst (x O)))) (snd (x O)).
Hypothesis GO: forall i, never_stuck (fst (x i)).

Definition gh (i: nat) : kdev := snd (snd (fst (x i))).
Definition bd (i: nat) : kdev := snd (x i).

Definition clocked_ready (i: nat) : Prop := exists u, lb i = Clock u /\ kready (bd i u) /\ x (Datatypes.S i) = x i /\ tr i = E0.
Definition explains (i: nat) : Prop :=
  explained (lb i) (fst (fst (x i))) (snd (fst (x i))) (bd i) (tr i) (fst (fst (x (Datatypes.S i)))) (snd (fst (x (Datatypes.S i)))) (bd (Datatypes.S i)).

Lemma one i: INV (fst (x i), zeros) -> lagged (gh i) (bd i) ->
  (clocked_ready i \/ explains i) /\ prun (fst (x i)) (tr i) (fst (x (Datatypes.S i))) /\ lagged (gh (Datatypes.S i)) (bd (Datatypes.S i)).
Proof.
  intros I LAG. unfold gh, bd, clocked_ready, explains, bd in *. destruct (STEP i) as [(u & A & B & C & D)|[ST PL]].
  - rewrite C, D. split; [left; exists u; auto|]. split; [apply prun_refl | exact LAG].
  - destruct (x i) as [[s g] b], (x (Datatypes.S i)) as [[s' g'] b']. cbn [fst snd] in *.
    destruct (fstep_kind _ _ _ _ _ _ _ _ ST PL (proj2 I) LAG) as [X L2]. split; [right; exact X|]. split; [|exact L2].
    exact (proj1 (fstep_match _ _ _ _ _ _ _ (ex_intro _ _ ST) PL (proj2 I) LAG)).
Qed.

Lemma upto i: INV (fst (x i), zeros) /\ lagged (gh i) (bd i) /\ prun (fst (x O)) (seg tr O i) (fst (x i)).
Proof.
  assert (SEG: forall n i, seg tr i (Datatypes.S n) = seg tr i n ** tr (i + n)%nat).
  { induction n as [|n IH]; intros j; [cbn; rewrite E0_right, Nat.add_0_r; reflexivity|].
    change (seg tr j (Datatypes.S (Datatypes.S n))) with (tr j ** seg tr (Datatypes.S j) (Datatypes.S n)). rewrite IH.
    cbn [seg]. rewrite Eapp_assoc. replace (Datatypes.S j + n)%nat with (j + Datatypes.S n)%nat by lia. reflexivity. }
  induction i as [|i (I & LG & PR)]; [split; [exact I0 | split; [exact L0 | apply prun_refl]]|].
  destruct (one i I LG) as (_ & P1 & L2). split; [exact (prun_inv _ _ _ P1 I)|]. split; [exact L2|].
  rewrite SEG. eapply prun_trans; [exact PR | exact P1].
Qed.

Lemma cases i: clocked_ready i \/ explains i.
Proof. destruct (upto i) as (I & LG & _). exact (proj1 (one i I LG)). Qed.

Definition kind_of (i: nat) (k: kind) : Prop :=
  match lb i with
  | Clock _ => k = Ticks O
  | Busy _ => k = Waits
  | Cpu => exists n, k = Ticks n /\ kplus k (fst (x i)) (tr i) (fst (x (Datatypes.S i))) /\
      (n = O -> forall v y, dunit_of designs v = Some y -> kready (gh i v) \/ (gh (Datatypes.S i) v = gh i v /\ bd (Datatypes.S i) v = bd i v))
  end.

Lemma kind_ex i: exists k, kind_of i k.
Proof.
  unfold kind_of. destruct (cases i) as [(u & E & _)|X]; [rewrite E; eauto|]. unfold explains in X. destruct (lb i); cbn [explained] in X; eauto.
  destruct X as (n & K & Z). exists (Ticks n), n. split; [reflexivity|].
  unfold gh. destruct (x i) as [[s g] b], (x (Datatypes.S i)) as [[s' g'] b']. auto.
Qed.

(** A unit's registers from one step to the next, if the CPU learns of no
    cycle. *)
Lemma quiet i u y: dunit_of designs u = Some y -> (lb i = Cpu -> kind_of i (Ticks O)) -> ~ kready (gh i u) ->
  gh (Datatypes.S i) u = gh i u /\
  (kready (bd i u) -> bd (Datatypes.S i) u = bd i u) /\
  (forall n, lag n (gh i u) (bd i u) -> exists m, (n <= m)%nat /\ (lb i = Clock u -> ~ kready (bd i u) -> (n < m)%nat) /\ lag m (gh i u) (bd (Datatypes.S i) u)).
Proof.
  intros DU K NR.
  assert (KEEP: gh (Datatypes.S i) u = gh i u -> bd (Datatypes.S i) u = bd i u -> lb i <> Clock u \/ kready (bd i u) ->
    gh (Datatypes.S i) u = gh i u /\ (kready (bd i u) -> bd (Datatypes.S i) u = bd i u) /\
    (forall n, lag n (gh i u) (bd i u) -> exists m, (n <= m)%nat /\ (lb i = Clock u -> ~ kready (bd i u) -> (n < m)%nat) /\ lag m (gh i u) (bd (Datatypes.S i) u))).
  { intros E1 E2 N. split; [exact E1|]. split; [auto|]. intros n LN. exists n. split; [lia|]. split; [intros A B; exfalso; tauto | rewrite E2; exact LN]. }
  destruct (cases i) as [(v & E & RV & X & _)|X].
  - apply KEEP; [unfold gh; rewrite X; reflexivity | unfold bd; rewrite X; reflexivity|].
    destruct (Int.eq_dec v u) as [->|NE]; [right; exact RV | left; congruence].
  - unfold explains in X. destruct (lb i) as [|v|v] eqn:LB; cbn [explained] in X.
    + specialize (K eq_refl). unfold kind_of in K. rewrite LB in K. destruct K as (n & E & _ & Z). injection E as <-.
      destruct (Z eq_refl _ _ DU) as [RD | [E1 E2]]; [contradiction|]. apply KEEP; [exact E1 | exact E2 | left; discriminate].
    + destruct X as (_ & EG & _ & NV & xt & EB). assert (E1: gh (Datatypes.S i) u = gh i u) by (unfold gh; rewrite EG; reflexivity).
      destruct (Int.eq_dec v u) as [->|NE].
      * split; [exact E1|]. split; [contradiction|]. intros n [E A]. exists (Datatypes.S n). split; [lia|]. split; [lia|]. split.
        -- rewrite EB, kupd_same, citer_S, <- E. destruct y as [kd f]. eapply cyc_any; eauto. rewrite E, citer_design.
           destruct (upto i) as (I & _). eapply rel_design; [exact (proj2 I) | exact DU].
        -- intros j J. destruct (Nat.eq_dec j n) as [->|]; [rewrite <- E; exact NV | apply A; lia].
      * apply KEEP; [exact E1 | | left; congruence]. rewrite EB. unfold kupd. destruct (Int.eq_dec u v); congruence.
    + destruct X as (_ & EG & EB & _). apply KEEP; [unfold gh; rewrite EG; reflexivity | rewrite EB; reflexivity | left; discriminate].
Qed.

(** The run is one of the waiting system.  Or the CPU gets BUSY for ever
    from a unit that never stops: then at later and later moments the
    waiting system can have clock cycles for ever. *)
Theorem free_endless:
  (exists o b, state_behaves (P zeros) (fst (x O), o) b /\ is_run tr b) \/
  (forall n, exists j o, (n <= j)%nat /\ state_behaves (P zeros) (fst (x O), o) (Diverges (seg tr O j))).
Proof.
  set (k := fun i => proj1_sig (ClassicalEpsilon.constructive_indefinite_description _ (kind_ex i))).
  assert (K: forall i, kind_of i (k i)) by (intros i; exact (proj2_sig (ClassicalEpsilon.constructive_indefinite_description _ (kind_ex i)))).
  assert (PLUS: forall i, (forall u, lb i <> Clock u) -> kplus (k i) (fst (x i)) (tr i) (fst (x (Datatypes.S i)))).
  { intros i NC. pose proof (K i) as KI. unfold kind_of in KI. destruct (cases i) as [(u & E & _)|X]; [destruct (NC u E)|]. unfold explains in X.
    destruct (lb i) as [|u|u]; [destruct KI as (n & _ & KP & _); exact KP | destruct (NC u eq_refl) |]. rewrite KI. cbn [explained] in X. destruct X as [X _].
    destruct (x i) as [[s g] b], (x (Datatypes.S i)) as [[s' g'] b']. exact X. }
  destruct FAIR as [F1 F2]. destruct (classic (fair_kinds k)) as [FK|NF].
  - left. apply (kinds_endless base designs tick2 ans2 asm lib p1 (fun i => fst (x i)) tr k FK).
    + intros i. destruct (lb i) as [|u|u] eqn:LB; try (intros o2; apply plus_star; apply PLUS; intros; congruence).
      pose proof (K i) as KI. unfold kind_of in KI. rewrite LB in KI. rewrite KI. intros o2. rewrite before_0.
      destruct (cases i) as [(v & _ & _ & X & T)|X]; [rewrite X, T; apply star_refl|]. unfold explains in X. rewrite LB in X. cbn [explained] in X.
      destruct X as (E1 & E2 & T & _). rewrite T. destruct (x i) as [[s g] b], (x (Datatypes.S i)) as [[s' g'] b']. cbn [fst snd] in *. subst. apply star_refl.
    + intros i. destruct (F1 i) as (j & LE & NC). exists j. split; [exact LE | exact (PLUS j NC)].
  - (* the CPU gets BUSY for ever, from a unit that never stops *)
    right. intros late.
    apply not_all_ex_not in NF. destruct NF as (i0 & NF). apply not_or_and in NF. destruct NF as [NT NW].
    assert (NT1: forall j n, (i0 <= j)%nat -> k j <> Ticks (Datatypes.S n)) by (intros j n LE E; apply NT; eauto).
    assert (NW1: forall n, exists j u, (n <= j)%nat /\ lb j = Busy u).
    { intros n. apply NNPP. intros X. apply NW. exists n. intros j LE E. apply X. pose proof (K j) as KJ. unfold kind_of in KJ.
      destruct (lb j) as [|u|u] eqn:LB; [destruct KJ as (m & A & _); congruence | congruence | eauto]. }
    assert (BU: forall j u, lb j = Busy u -> (exists y, dunit_of designs u = Some y) /\ ~ kready (bd j u) /\
              exists q, Smallstep.at_external L (fst (fst (x j))) q /\ mmio_asm se q /\ names_unit q u).
    { intros j u LB. destruct (cases j) as [(v & E & _)|X]; [congruence|]. unfold explains in X. rewrite LB in X. cbn [explained] in X. tauto. }
    destruct (busy_forever designs lb) as (u & BF); [intros j u LB; exact (proj1 (BU j u LB)) | exact NW1|].
    destruct (BF (max i0 late)) as (j0 & LE0 & LB0). destruct (BU _ _ LB0) as (([kd f] & DU) & NB0 & (q & AT & MM & NU)).
    destruct (upto j0) as (IJ & LJ & PJ). destruct (LJ _ _ _ DU) as (n0 & LN0). pose proof (lag_unready _ _ _ LN0 NB0) as NK.
    assert (CP: forall j, (j0 <= j)%nat -> lb j = Cpu -> kind_of j (Ticks O)).
    { intros j LE LB. pose proof (K j) as KJ. pose proof KJ as KJ2. unfold kind_of in KJ. rewrite LB in KJ. destruct KJ as (n & E & _).
      rewrite E in KJ2. destruct n; [exact KJ2|]. exfalso. apply (NT1 j n); [lia | exact E]. }
    assert (GH: forall d, gh (j0 + d)%nat u = gh j0 u).
    { induction d as [|d IH]; [rewrite Nat.add_0_r; reflexivity|]. rewrite <- IH. replace (j0 + Datatypes.S d)%nat with (Datatypes.S (j0 + d)) by lia.
      refine (proj1 (quiet (j0 + d)%nat u _ DU (CP (j0 + d)%nat ltac:(lia)) _)). rewrite IH. exact NK. }
    assert (NB: forall d, ~ kready (bd (j0 + d)%nat u)).
    { intros d RD. assert (ST: forall e, bd (j0 + d + e)%nat u = bd (j0 + d)%nat u).
      { induction e as [|e IH]; [rewrite Nat.add_0_r; reflexivity|]. rewrite <- IH. replace (j0 + d + Datatypes.S e)%nat with (Datatypes.S (j0 + (d + e))) by lia.
        replace (j0 + d + e)%nat with (j0 + (d + e))%nat in * by lia.
        refine (proj1 (proj2 (quiet (j0 + (d + e))%nat u _ DU (CP (j0 + (d + e))%nat ltac:(lia)) _)) _); [rewrite GH; exact NK | rewrite IH; exact RD]. }
      destruct (BF (j0 + d)%nat) as (j & LE & LB). apply (proj1 (proj2 (BU _ _ LB))).
      replace j with (j0 + d + (j - (j0 + d)))%nat by lia. rewrite ST. exact RD. }
    assert (GROW: forall c, exists d n, (c <= n)%nat /\ lag n (gh j0 u) (bd (j0 + d)%nat u)).
    { induction c as [|c (d & n & LE & LN)]; [exists O, n0; rewrite Nat.add_0_r; split; [lia | exact LN0]|].
      assert (MONO: forall e, exists m, (n <= m)%nat /\ lag m (gh j0 u) (bd (j0 + d + e)%nat u)).
      { induction e as [|e (m & LM & LG)]; [exists n; rewrite Nat.add_0_r; auto|].
        replace (j0 + d + Datatypes.S e)%nat with (Datatypes.S (j0 + (d + e))) by lia. replace (j0 + d + e)%nat with (j0 + (d + e))%nat in * by lia.
        destruct (quiet (j0 + (d + e))%nat u _ DU (CP (j0 + (d + e))%nat ltac:(lia))) as (_ & _ & Q); [rewrite GH; exact NK|]. rewrite GH in Q.
        destruct (Q m LG) as (m2 & A & _ & B). exists m2. split; [lia | exact B]. }
      destruct (F2 u (j0 + d)%nat) as [(j & LJ2 & LB) | (N & NOB)].
      - destruct (MONO (j - (j0 + d))%nat) as (m & LM & LG). replace (j0 + d + (j - (j0 + d)))%nat with (j0 + (j - j0))%nat in LG by lia.
        destruct (quiet (j0 + (j - j0))%nat u _ DU (CP (j0 + (j - j0))%nat ltac:(lia))) as (_ & _ & Q); [rewrite GH; exact NK|]. rewrite GH in Q.
        destruct (Q m LG) as (m2 & _ & A & B). exists (Datatypes.S (j - j0)), m2. split.
        + assert (m < m2)%nat; [|lia]. apply A; [|apply NB]. replace (j0 + (j - j0))%nat with j by lia. exact LB.
        + replace (j0 + Datatypes.S (j - j0))%nat with (Datatypes.S (j0 + (j - j0))) by lia. exact B.
      - exfalso. destruct (BF N) as (j & LE2 & LB). exact (NOB j LE2 LB). }
    assert (NEVER: forall n, ~ kready (citer n (gh j0 u))).
    { intros n. destruct (GROW (Datatypes.S n)) as (d & m & LE & [_ A]). apply A. lia. }
    destruct (PJ zeros) as (o1 & RUN). exists j0, o1. split; [lia|].
    eapply (state_diverges (P zeros)); [exact RUN|]. unfold gh in NEVER. pose proof (GO j0) as GJ. destruct (fst (x j0)) as [s g]. cbn [fst snd] in *.
    exact (never_ready s q u kd f AT MM NU DU g GJ IJ NEVER).
Qed.

End ENDLESSRUN.

Lemma d_follows s t v': INV s ->
  Closed.step (compiled_whole lib p1 (nbproduct_asm H tick2 ans2 (Asm.semantics asm) zeros)) tt (erase base designs tick2 ans2 asm lib p1 zeros s) t v' ->
  exists s', Closed.step (G zeros) tt s t s'.
Proof.
  intros I ST. edestruct (step_follow base designs tick2 ans2 asm lib p1 zeros (realizes base)) as (s' & X & _); [| | | exact I | exact ST | eauto].
  - auto.
  - exact ftick_ok.
  - intros. eapply answer_sim; eauto.
Qed.

Section SAFE.

Variable src: Closed.semantics.
Hypothesis SRC: forall o, only_source_behaviors src (compiled_whole lib p1 (nbproduct_asm H tick2 ans2 (Asm.semantics asm) o)).
Hypothesis SAFE: forall beh, program_behaves src beh -> not_wrong beh.

(** A finite run of the units on their own clock. *)
Theorem free_run s0 t s:
  Closed.initial_state circuits_free s0 -> star (Closed.step circuits_free) tt s0 t s ->
  (* what happened is what the source does *)
  (exists beh, program_behaves src beh /\ behavior_prefix t beh) /\
  (* so is the end, if this is one *)
  (forall r, Closed.final_state circuits_free s r -> program_behaves src (Terminates t r)) /\
  (* and if not, it goes on, or there is no room for a new block *)
  ((exists r, Closed.final_state circuits_free s r) \/
   (exists l t' s', (forall u, l <> Clock u) /\ fstep l s t' s' /\ placed base (f_mem s) (f_mem s')) \/
   out_of_room base designs tick2 ans2 asm lib p1 (fst s)).
Proof.
  intros (g0 & I0 & ->) ST.
  assert (INV0: INV (g0, zeros)) by (exact (ginv_init base designs tick2 ans2 asm lib p1 zeros (fun k => init_ok_d base designs OK k) _ I0)).
  assert (LAG0: lagged (snd (snd g0)) (snd (snd g0))).
  { intros u kd f D. exists O. split; [reflexivity | intros j J; lia]. }
  destruct (fstar_match _ _ _ ST INV0 LAG0) as (PR & I & LAG). destruct s as [[s g] b]. cbn [fst snd] in *.
  destruct (safe_run base designs tick2 ans2 asm lib p1 src SRC SAFE inv_star d_follows g0 t (s, g) I0 PR I) as (A & B & C).
  split; [exact A|]. split.
  - intros r (rr & FI & F). apply B. exists (rr, g). split; [exact FI | split; [exact F | reflexivity]].
  - destruct C as [GO | NR]; [|auto]. destruct (fstep_progress s g b GO I LAG) as [F|X]; auto.
Qed.

End SAFE.

End FREE.

(** ** The theorem *)

Theorem ursa_free_clock p asm designs:
  transf_c_program_hw p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib, let src := source_c lib p in let F := circuits_free base designs asm lib p1 in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      forall s0 t s, Closed.initial_state F s0 -> star (Closed.step F) (Closed.globalenv F) s0 t s ->
        (exists beh, program_behaves src beh /\ behavior_prefix t beh) /\
        (forall r, Closed.final_state F s r -> program_behaves src (Terminates t r)) /\
        ((exists r, Closed.final_state F s r) \/
         (* the CPU can go on *)
         (exists l t' s', (forall u, l <> Clock u) /\ fstep base designs asm lib p1 l s t' s' /\ placed base (f_mem asm s) (f_mem asm s')) \/
         out_of_room base designs (vtick_q (units_of designs)) (vanswer (units_of designs)) asm lib p1 (fst s)).
Proof.
  intros T. destruct (ursa_timing_default p asm designs T) as (p1 & P1 & X).
  exists p1. split; [exact P1|]. intros base lib src F SAFE s0 t s I ST.
  destruct (transf_c_program_hw_inv _ _ _ T)
    as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
  assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
  pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
  exact (free_run base designs OKD WF asm lib p1 src (proj1 (proj2 (X lib))) SAFE s0 t s I ST).
Qed.
