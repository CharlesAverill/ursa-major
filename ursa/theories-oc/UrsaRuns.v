(** * Ursa Major: finite runs next to the circuits, whatever the timing

    What UrsaClock.v (units on their own clock) and UrsaMain.v (units that
    run while the CPU waits) share: which unit an MMIO call is about, runs
    of the waiting system for some timing ([prun]), and what the
    whole-program theorem says of a state that such a run reaches
    ([safe_run]). *)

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


Section RUNS.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable tick2: Genv.symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans2: Genv.symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation P o := (circuits_placed base designs tick2 ans2 asm lib p1 o).
Notation G o := (circuits_whole base designs tick2 ans2 asm lib p1 o).

(** Cycles that the CPU learns of when it reads the status. *)
Inductive catch_up (q: query Asm.li_asm) : gdev -> gdev -> Prop :=
  | catch_nil g: catch_up q g g
  | catch_cons g1 g2 g3: gtick_asm base designs tick2 se g1 q g2 -> catch_up q g2 g3 -> catch_up q g1 g3.

Lemma placed_refl m: placed base m m.
Proof.
  constructor.
  - intros b o NV LV. destruct NV. unfold live in LV. eapply Mem.perm_valid_block; eauto.
  - intros b1 o1 b2 o2 NV _ LV _. destruct NV. unfold live in LV. eapply Mem.perm_valid_block; eauto.
Qed.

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

Lemma kupd_same k u x: kupd k u x u = x.
Proof. unfold kupd. destruct (Int.eq_dec u u); congruence. Qed.

(** Where the waiting system, with the CPU going on at once ([zeros]),
    can go from [s]: on, or it has finished.  This will come from the
    source program. *)
Definition goes_on (s: gst) : Prop :=
  forall s', star (Closed.step (P zeros)) tt (s, zeros) E0 (s', zeros) ->
    (exists i, Closed.final_state (P zeros) (s', zeros) i) \/
    (exists t s2, Closed.step (P zeros) tt (s', zeros) t s2).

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

(** What the whole-program theorem says of a state that some run reaches. *)
Theorem safe_run g0 t g:
  Closed.initial_state (P zeros) (g0, zeros) -> prun g0 t g ->
  (exists beh, program_behaves src beh /\ behavior_prefix t beh) /\
  (forall r, Closed.final_state (P zeros) (g, zeros) r -> program_behaves src (Terminates t r)) /\
  (goes_on g \/ (exists o, no_room base designs tick2 ans2 asm lib p1 o t)).
Proof.
  intros I0 PR. destruct (PR zeros) as (o1 & RUN). apply (star_any zeros o1) in RUN. pose proof (init_timing _ _ o1 I0) as I1.
  assert (BEH: forall b0, state_behaves (P o1) (g, zeros) b0 -> program_behaves (P o1) (behavior_app t b0)).
  { intros b0 SB. eapply program_runs; [exact I1|]. eapply state_behaves_app; [exact RUN | exact SB]. }
  split; [|split].
  - destruct (state_behaves_exists (P o1) (g, zeros)) as (b0 & SB).
    destruct (only_source_safe _ _ _ (SRC o1) SAFE _ (BEH _ SB)) as [B | (t1 & E & _ & b1 & B1 & PF)].
    + eexists. split; [exact B | exists b0; reflexivity].
    + exists b1. split; [exact B1|]. destruct PF as (b2 & ->).
      destruct b0; cbn in E; inv E. exists (behavior_app t0 b2). rewrite <- behavior_app_assoc. reflexivity.
  - intros r F.
    assert (B: program_behaves (P o1) (Terminates t r)).
    { eapply program_runs; [exact I1|]. eapply state_terminates; [exact RUN | exact F]. }
    destruct (only_source_safe _ _ _ (SRC o1) SAFE _ B) as [B1 | (t1 & E & _)]; [exact B1 | discriminate E].
  - destruct (classic (goes_on g)) as [GO|NG]; [left; exact GO | right].
    exists o1. unfold goes_on in NG. apply not_all_ex_not in NG. destruct NG as (s' & N).
    apply imply_to_and in N. destruct N as [RUN2 N]. apply not_or_and in N. destruct N as [NF NS].
    assert (GW: program_behaves (P o1) (Goes_wrong t)).
    { eapply program_runs; [exact I1|]. eapply state_goes_wrong.
      - eapply star_trans; [exact RUN | exact (star_any zeros o1 _ _ _ RUN2) | symmetry; apply E0_right].
      - intros t' s2 X. apply NS. exists t', s2. exact (step_any o1 zeros _ _ _ X).
      - intros r X. apply NF. exists r. exact X. }
    destruct (only_source_safe _ _ _ (SRC o1) SAFE _ GW) as [B | (t1 & E & NR & _)].
    + destruct (SAFE _ B).
    + inv E. exact NR.
Qed.

End SAFE.

End RUNS.
