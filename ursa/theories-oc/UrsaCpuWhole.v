(** * Ursa Major: whole programs next to their circuits, for any CPU

    [ursa_circuits_cpu]: as [UrsaTheorem.ursa_circuits], for any back end
    [C] ([UrsaCpu.cpu]) with a start, an exit and library functions
    ([cpu_run]).  Every behavior of the assembly program next to the
    circuits is one of the source program, or improves on one that goes
    wrong.  A run never stops for lack of room here: where the memory is
    not laid out, a clock cycle leaves what the unit's specification says
    ([UrsaCpu.gtick_c]), and where it is, what the netlist computes
    ([UrsaCpu.open_layout]). *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition Invariant.
Require SimplExpr Csyntax Clight Asm.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnits UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaFrontOC HWFast UrsaFastLift UrsaSplitFastproof.
Require Import UrsaKAsm UrsaKAsmProof UrsaValues UrsaValuesDev UrsaBus UrsaBusAsm UrsaBusWhole UrsaBackward UrsaFastEnd UrsaCircuitsWhole.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC UrsaTheorem UrsaOpen UrsaCpuFront UrsaCpu.
Import LanguageInterface Smallstep CallconvBig.

(** ** Closing a refinement *)

Section CLOSE.

Context {li2 li3: language_interface}.
Variables (eq: query li3 -> query li2) (er: reply li3 -> reply li2) (Iq: query li3 -> Prop) (Ir: reply li3 -> Prop).
Variables (L2: semantics li2 li2) (L3: semantics li3 li3) (es: state L3 -> state L2) (Is: state L3 -> Prop).
Variable se: Genv.symtbl.
Hypothesis RF: refines eq er Iq Ir L2 L3 es Is se.
Hypothesis DET: lts_determinate (L2 se) se.
Variables (e2: env_sem li2) (e3: env_sem li3) (s2: query li2 -> Prop) (s3: query li3 -> Prop) (f2: reply li2 -> int -> Prop) (f3: reply li3 -> int -> Prop).
Hypothesis E1: forall q t r, Iq q -> e3 se q t r -> e2 se (eq q) t (er r) /\ Ir r.
Hypothesis E2: forall q t r2, Iq q -> e2 se (eq q) t r2 -> exists r, e3 se q t r /\ er r = r2.
Hypothesis S1: forall q, s3 q -> s2 (eq q) /\ Iq q.
Hypothesis S2: forall q2, s2 q2 -> exists q, s3 q /\ eq q = q2.
Hypothesis F1: forall r i, f3 r i <-> f2 (er r) i.

Lemma close_refines src:
  Closed.backward_simulation src (closed L2 e2 s2 f2 se) -> Closed.backward_simulation src (closed L3 e3 s3 f3 se).
Proof.
  destruct RF. intros [ind ord ms [WF IE MI MF PR SIM PUB]].
  apply (@Closed.Backward_simulation src (closed L3 e3 s3 f3 se) ind ord (fun i s1 s => ms i s1 (es s) /\ Is s)).
  constructor; [exact WF | | | | | | exact PUB].
  - intros s1 I1. destruct (IE s1 I1) as (x & q2 & Q2 & I2). destruct (S2 _ Q2) as (q & Q & <-).
    destruct (rf_init2 _ _ (proj2 (S1 _ Q)) I2) as (s & I3). exists s, q. auto.
  - intros s1 s I1 (q & Q & I3). destruct (S1 _ Q) as [Q2 IQ]. destruct (rf_init _ _ IQ I3) as [I2 IS].
    destruct (MI s1 (es s) I1) as (i & s1' & I1' & M); [exists (eq q); auto|]. exists i, s1'. auto.
  - intros i s1 s r [M IS] SAFE (rr & FF & F3). destruct (rf_final _ _ IS F3) as [F4 _].
    apply (MF i s1 (es s) r M SAFE). exists (er rr). split; [apply F1; exact FF | exact F4].
  - intros i s1 s [M IS] SAFE. destruct (PR _ _ _ M SAFE) as [(r & rr & FF & F2) | (t & x & ST)].
    + left. destruct (rf_final2 _ _ IS F2) as (r3 & F3). destruct (rf_final _ _ IS F3) as [F4 _].
      pose proof (sd_final_determ DET _ _ _ F2 F4) as E. subst rr. exists r, r3. split; [apply F1; exact FF | exact F3].
    + right. inversion ST as [a b c ST2 | a q2 b r2 c AT EN AF]; subst.
      * destruct (rf_step2 _ _ _ IS ST2) as (t' & s' & ST3). exists t', s'. apply cstep_prog. exact ST3.
      * destruct (rf_ext2 _ _ IS AT) as (q & AT3). destruct (rf_ext _ _ IS AT3) as [AT4 IQ].
        pose proof (sd_at_external_determ DET _ _ _ AT AT4) as E. subst q2.
        destruct (E2 _ _ _ IQ EN) as (r & EN3 & <-). destruct (E1 _ _ _ IQ EN3) as [_ IR].
        destruct (rf_after2 _ _ _ IS IR AF) as (s' & AF3). exists t, s'. eapply cstep_env; eauto.
  - intros s t s' ST i s1 [M IS] SAFE.
    assert (X: Closed.step (closed L2 e2 s2 f2 se) tt (es s) t (es s') /\ Is s').
    { inversion ST as [a b c ST3 | a q b r c AT EN AF]; subst.
      - destruct (rf_step _ _ _ IS ST3) as [ST2 IS']. split; [apply cstep_prog; exact ST2 | exact IS'].
      - destruct (rf_ext _ _ IS AT) as [AT2 IQ]. destruct (E1 _ _ _ IQ EN) as [EN2 IR].
        destruct (rf_after _ _ _ IS IR AF) as [AF2 IS']. split; [eapply cstep_env; eauto | exact IS']. }
    destruct X as [ST2 IS']. destruct (SIM _ _ _ ST2 _ _ M SAFE) as (i' & s1' & Y & M'). exists i', s1'. auto.
Qed.

End CLOSE.

(** ** What a whole program needs of the CPU *)

Record cpu_run (C: cpu) : Type := {
  (* library functions, the initial call of [main], and its return *)
  run_env: (ident -> option (String.string * signature)) -> env_sem (cpu_li C);
  run_start: AST.program unit unit -> query (cpu_li C) -> Prop;
  run_finish: reply (cpu_li C) -> int -> Prop;
  (* they are those of C, through the convention *)
  run_env_ok: forall lib, ecompat (cpu_cc C) (env_c lib) (run_env lib);
  run_start_ok: forall sk, icompat (cpu_cc C) (Genv.symboltbl sk) (start_c sk) finish_c (run_start sk) run_finish;
  run_acce_incr: forall w w': GS.gworld (cpu_cc C), w o-> w' -> inject_incr (cpu_inj C w) (cpu_inj C w');
  (* and deterministic *)
  run_env_length: forall lib se q t r, run_env lib se q t r -> (length t <= 1)%nat;
  run_env_det: forall lib se q t1 r1 t2 r2, run_env lib se q t1 r1 -> run_env lib se q t2 r2 ->
    match_traces se t1 t2 /\ (t1 = t2 -> r1 = r2);
  run_start_det: forall sk q1 q2, run_start sk q1 -> run_start sk q2 -> q1 = q2;
  run_finish_det: forall r i1 i2, run_finish r i1 -> run_finish r i2 -> i1 = i2
}.

Section WHOLE.

Variable C: cpu.
Variable W: cpu_run C.
Variable lib: ident -> option (String.string * signature).

Definition whole_c (p1: Clight.program) (L: semantics (li_dev (cpu_li C) vdev) (li_dev (cpu_li C) vdev)) : Closed.semantics :=
  closed L (env_dev (run_env C W lib) vdev) (start_dev (run_start C W (erased p1))) (finish_dev (run_finish C W)) (Genv.symboltbl (erased p1)).

Lemma chain_env: ecompat (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv C) (env_c lib) (env_dev (run_env C W lib) vdev).
Proof.
  eapply ecompat_compose; [apply ecompat_front|]. eapply ecompat_compose; [apply ecompat_ready|].
  intros w se1 se2 [q1 d] [q2 d2] t r1 S [Q D] X. inv X. cbn [fst snd] in Q, D.
  match goal with H: env_c _ _ _ _ _ |- _ => destruct (run_env_ok C W lib w se1 se2 q1 q2 t r S Q H) as (r2 & gw & A & X2 & R) end.
  exists (r2, d2), gw. split; [exact A|]. split; [constructor; exact X2|].
  split; [exact R|]. cbn [snd]. rewrite cwj_set. eapply drelv_incr; [|exact D]. eapply run_acce_incr; [exact W | exact A].
Qed.

Lemma chain_start sk:
  icompat (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv C) (Genv.symboltbl sk)
    (start_c sk) finish_c (start_dev (run_start C W sk)) (finish_dev (run_finish C W)).
Proof.
  eapply icompat_compose; [apply icompat_front|]. eapply icompat_compose; [apply icompat_ready|].
  intros [q1 d] [Q1 D]. cbn [fst snd] in Q1, D. subst d.
  destruct (run_start_ok C W sk q1 Q1) as (w & q2 & S & MQ & Q2 & FIN).
  exists w, (q2, fun _ => vreset). split; [exact S|]. split.
  { split; [exact MQ|]. intros u. constructor; cbn; auto. }
  split; [split; [exact Q2 | reflexivity]|].
  intros gw [r1 d1] [r2 d2] i [R _] F. exact (FIN gw r1 r2 i R F).
Qed.

Lemma whole_c_det p1 L: determinate L -> Closed.determinate (whole_c p1 L).
Proof.
  intros D. apply closed_determinate.
  - intros q t r X. inv X. eapply run_env_length; eauto.
  - intros q t1 r1 t2 r2 X Y. inversion X; subst. inversion Y; subst.
    match goal with A: run_env _ _ _ _ _ _ _, B: run_env _ _ _ _ _ _ _ |- _ =>
      tryif constr_eq A B then fail else destruct (run_env_det _ _ _ _ _ _ _ _ _ A B) as [M E] end.
    split; [exact M|]. intros EQ. rewrite (E EQ). reflexivity.
  - intros [q1 d1] [q2 d2] [A1 B1] [A2 B2]. cbn [fst snd] in *. subst. f_equal. eapply run_start_det; eauto.
  - intros r i1 i2 F1 F2. eapply run_finish_det; [exact F1 | exact F2].
  - apply D.
Qed.

Lemma c_backward_c p p1 L:
  SimplExpr.transl_program p = OK p1 ->
  GS.forward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv C) (reserve_mmio (Clight.semantics1 p1)) L ->
  determinate L ->
  Closed.backward_simulation (Closed.atomic (strat_c lib p)) (whole_c p1 L).
Proof.
  intros TR FS DET. pose proof (whole_c_det p1 L DET) as D.
  apply Closed.forward_to_backward_simulation; [| apply Closed.atomic_receptive; apply strat_receptive | exact D].
  apply Closed.factor_forward_simulation; [| exact (Closed.sd_traces D)].
  eapply Closed.compose_forward_simulations; [apply clight_forward; exact TR|].
  unfold source_whole, whole_c. eapply close_forward; [exact FS | apply valid_self | apply chain_env | apply chain_start].
Qed.

Lemma c_only p G: Closed.backward_simulation (Closed.atomic (strat_c lib p)) G -> only_source_behaviors (source_c lib p) G.
Proof.
  intros BS.
  assert (I: forall beh, program_behaves G beh -> exists beh1, program_behaves (source_c lib p) beh1 /\ behavior_improves beh1 beh).
  { intros beh B. destruct (backward_simulation_behavior_improves BS B) as (b1 & B1 & I1).
    apply (atomic_behaviors_inv (Closed.ssr_well_behaved (strat_receptive lib p))) in B1.
    destruct (backward_simulation_behavior_improves (strat_backward lib p) B1) as (b0 & B0 & I0).
    exists b0. split; [exact B0 | eapply behavior_improves_trans; eauto]. }
  split; [exact I|]. intros NW beh B. destruct (I beh B) as (b1 & B1 & [E | (t & E & _)]); [subst; exact B1|].
  subst. destruct (NW _ B1).
Qed.

(** The assembly program next to the circuits, which are at reset. *)
Definition circuits_c base designs tick2 ans2 (asm: cpu_program C) (p1: Clight.program) (o: timing) : Closed.semantics :=
  closed (gopen_c C base designs tick2 ans2 asm o) (env_dev (run_env C W lib) gdev)
    (fun q => run_start C W (erased p1) (fst q) /\ fst (snd q) = (fun _ => vreset) /\ UrsaLayer3.kinit designs (snd (snd q)))
    (fun r i => run_finish C W (fst r) i) (Genv.symboltbl (erased p1)).

Lemma circuits_backward base designs tick2 ans2 asm p1 o src:
  (forall se, refines (eraseq_c C) (eraser_c C) (fun q => kdev_rel base designs (fst (snd q)) (snd (snd q)))
     (fun r => kdev_rel base designs (fst (snd r)) (snd (snd r)))
     (nbproduct_c C (units_of designs) tick2 ans2 (cpu_sem C asm) o) (gopen_c C base designs tick2 ans2 asm o)
     (erase_c C designs tick2 ans2 asm o) (inv_c C base designs asm) se) ->
  determinate (nbproduct_c C (units_of designs) tick2 ans2 (cpu_sem C asm) o) ->
  (forall k, UrsaLayer3.kinit designs k -> kdev_rel base designs (fun _ => vreset) k) ->
  Closed.backward_simulation src (whole_c p1 (nbproduct_c C (units_of designs) tick2 ans2 (cpu_sem C asm) o)) ->
  Closed.backward_simulation src (circuits_c base designs tick2 ans2 asm p1 o).
Proof.
  intros RF DET INI. unfold whole_c, circuits_c. eapply close_refines; [exact (RF _) | exact (DET _) | | | | |].
  - intros [q g] t [r g'] IQ X. inv X. split; [constructor; auto | exact IQ].
  - intros [q g] t r2 IQ X. inv X. eexists (_, g). split; [constructor; eauto | reflexivity].
  - intros [q [d k]] (A & B & K). cbn [fst snd] in *. subst d. split; [split; [exact A | reflexivity] | exact (INI k K)].
  - intros [q d] [A B]. cbn [fst snd] in *. subst d. exists (q, (fun _ => vreset, kdev0 designs)).
    split; [|reflexivity]. split; [exact A|]. split; [reflexivity | apply kdev0_init].
  - intros r i. reflexivity.
Qed.

End WHOLE.

(** ** The theorem *)

Theorem ursa_circuits_cpu (C: cpu) (W: cpu_run C) fast p asm designs:
  proved fast -> compile_with _ (cpu_back C) fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      only_source_behaviors (source_c lib p) (circuits_c C W lib base designs (spec_tick fast H) (spec_answer fast H) asm p1 o).
Proof.
  destruct fast as [opts|]; intros P T; cbn [proved compile_with] in P, T; cbn [spec_tick spec_answer].
  - destruct P as [NM NF]. destruct (ursa_fast_bus_forward_c C opts NM NF p asm designs (fun _ => O) T) as (p1 & P1 & _).
    exists p1. split; [exact P1|]. intros base lib o.
    destruct (ursa_fast_bus_forward_c C opts NM NF p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-.
    destruct (transf_c_program_hw_fast_inv_w _ (cpu_back C) opts NM _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p6' & p6u & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split_fast opts p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    destruct (ursa_split_fast_designs _ _ _ _ S) as [OKF WF].
    pose proof (bus_determinate_fast_c C opts NM p asm designs o T) as D.
    apply c_only. apply circuits_backward; [| exact D | intros; eapply init_ok_f; eauto | apply c_backward_c; auto].
    intros se. apply open_refines_c.
    + intros. eapply tick_ok_f; eauto.
    + intros. eapply tick_sim_f; eauto.
    + intros. eapply answer_sim_f; eauto.
    + intros. eapply ans_keeps_f; eauto.
  - destruct (ursa_bus_forward_c C p asm designs (fun _ => O) T) as (p1 & P1 & _).
    exists p1. split; [exact P1|]. intros base lib o.
    destruct (ursa_bus_forward_c C p asm designs o T) as (p1' & P1' & F). rewrite P1 in P1'. injection P1' as <-.
    destruct (transf_c_program_hw_inv_w _ (cpu_back C) _ _ _ T)
      as (? & p2 & p3 & p4 & p5 & p6 & p7 & p8 & p9 & p10 & p11 & p12 & p13 & p14 & tp & Y).
    assert (S: ursa_split p14 = OK (tp, designs)) by (decompose [and ex] Y; assumption).
    pose proof (ursa_split_designs_ok _ _ _ S) as OKD. pose proof (ursa_split_designs_wf _ _ _ S) as WF.
    pose proof (bus_determinate_c C p asm designs o T) as D.
    apply c_only. apply circuits_backward; [| exact D | intros; eapply init_ok_d; eauto | apply c_backward_c; auto].
    intros se. apply open_refines_c.
    + intros. eapply tick_ok_d; eauto.
    + intros. eapply tick_sim; eauto.
    + intros. eapply answer_sim; eauto.
    + intros. eapply ans_keeps_d; eauto.
Qed.

(** ** The CPU that CompCert is configured for *)

Definition configured_run : cpu_run configured.
Proof.
  refine (Build_cpu_run configured env_asm start_asm finish_asm ecompat_compcert _ gw_acce_incr _ _ _ _).
  - intros sk. apply icompat_compcert.
  - intros lib se q t r X. inv X. eapply external_call_trace_length; eassumption.
  - intros lib se q t1 r1 t2 r2 X Y.
    destruct (env_asm_determ lib se (q, fun _ => vreset) t1 (r1, fun _ => vreset) t2 (r2, fun _ => vreset)) as [M E];
      [constructor; exact X | constructor; exact Y |].
    split; [exact M|]. intros EQ. specialize (E EQ). congruence.
  - intros sk q1 q2 A1 A2. inv A1. inv A2.
    repeat match goal with A: ?x = Some _, B: ?x = Some _ |- _ => rewrite A in B; inv B end.
    match goal with A: Mem.alloc _ _ _ = _, B: Mem.alloc _ _ _ = _ |- _ => rewrite A in B; inv B end. reflexivity.
  - intros r i1 i2 [_ F1] [_ F2]. congruence.
Defined.

Corollary ursa_circuits_configured fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      only_source_behaviors (source_c lib p) (circuits_c configured configured_run lib base designs (spec_tick fast H) (spec_answer fast H) asm p1 o).
Proof. intros P T. rewrite <- compile_with_compile in T. exact (ursa_circuits_cpu configured configured_run fast p asm designs P T). Qed.
