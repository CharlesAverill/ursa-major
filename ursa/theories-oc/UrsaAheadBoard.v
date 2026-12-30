(** * Ursa Major: any processor, next to units that ask for their loads ahead

    [ursa_processor] is about units, their wrappers, and any memory bus that takes
    one read at a time.  Here some of the units ([asks]) also have the circuit of
    UrsaAhead between the wrapper and the bus, and the bus takes more reads
    before it has answered the first ([ah_step]).

    [ah_sim]: each step is one of the system of [ursa_processor], with
    the same events.  [ursa_processor_ahead]: so its conclusions hold here. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import Op Registers RTL.
Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef.
Require Import UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC.
Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode.
Require Asm Clight.
Require KoikaUnit.
Import KoikaUnit.
From Stdlib Require Import Classical.
Require Import UrsaBits UrsaReqs UrsaCoherence UrsaAdapterUnit UrsaNetlist UrsaWords UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts UrsaBoard.
Require Import UrsaAdapterLive UrsaBoardEndless.
Require Import UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard UrsaAnyStrategy UrsaAnyDeviceEndless.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaOneReq UrsaBoardNet UrsaBoardNetEndless UrsaProcessor.
Require Import UrsaAhead UrsaAheadFsm UrsaAheadNet UrsaAheadWires.
Import ListNotations.
Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

Section SYSTEM.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
(** The units that have the circuit. *)
Variable asks: kdesign -> bool.
Variable P: processor.
Variable R: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop.
Notation ndev := (ndev hold single).
Notation nupd := (nupd hold single).
Notation netdev kd := (netdev hold kd (single kd)).
Notation pr_state := (pr_state hold single P).
Notation adev kd := (aheaddev hold kd (single kd)).

(** ** One unit *)

Section UNIT.
Variable kd: kdesign.
(** What [ursa_processor] sees of it. *)
Definition seen (a: adev kd) : netdev kd := if asks kd then alone hold kd (single kd) a else fst (fst a).
Definition a_cycle (x: outside) (a: adev kd) (pm: Z -> Z) : adev kd * (Z -> Z) :=
  if asks kd then ahead_cycle_of hold kd (single kd) x a pm
  else let r := net_cycle hold kd (single kd) x (fst (fst a)) pm in ((fst r, snd (fst a), snd a), snd r).
Definition a_awready (x: outside) (a: adev kd) (pm: Z -> Z) : bool :=
  if asks kd then ahead_awready hold kd (single kd) x a pm else s_awready hold kd (single kd) x (fst (fst a)) pm.
Definition a_outside (x: outside) (a: adev kd) (pm: Z -> Z) : outside := if asks kd then outside_of hold kd (single kd) x a pm else x.
(** The registers that the CPU sees *)
Definition a_rvalid (a: adev kd) : bool := s_rvalid hold kd (single kd) (fst (fst a)).
Definition a_rdata (a: adev kd) : Z := s_rdata hold kd (single kd) (fst (fst a)).

Lemma seen_regs a: fst (seen a) = fst (fst (fst a)).
Proof. unfold seen. destruct (asks kd); [|reflexivity]. destruct a as [[[[u e] b] eh] q]. reflexivity. Qed.
Lemma seen_rvalid a: s_rvalid hold kd (single kd) (seen a) = a_rvalid a.
Proof. unfold a_rvalid, s_rvalid. rewrite seen_regs. reflexivity. Qed.
Lemma seen_rdata a: s_rdata hold kd (single kd) (seen a) = a_rdata a.
Proof. unfold a_rdata, s_rdata. rewrite seen_regs. reflexivity. Qed.

(** What is so in every state *)
Definition sound (a: adev kd) (pm: Z -> Z) : Prop :=
  if asks kd then exists S f h, s_m _ S = pm /\ together hold kd (single kd) a S f h
  else exists S f, s_m _ S = pm /\ stands hold kd (single kd) (fst (fst a)) S f.

Lemma sound_mem a pm pm': sound a pm -> bytes pm' -> sound a pm'.
Proof.
  unfold sound. intros SO B. destruct (asks kd) eqn:AS.
  - destruct SO as (S & f & h & _ & [T1 T2 T3 T4]). exists (mksys _ (s_u _ S) (s_r _ S) (s_c _ S) (s_b _ S) pm'), f, h. split; [reflexivity|].
    constructor; [exact (stands_mem hold kd (single kd) _ _ _ _ T1 B) | destruct T2; constructor; assumption | exact T3 | exact T4].
  - destruct SO as (S & f & _ & T). eexists _, f. split; [|exact (stands_mem hold kd (single kd) _ _ _ _ T B)]. reflexivity.
Qed.

Hypothesis OK: bus_ok kd = true.
Hypothesis ROK: reqs_ok kd = true.
Hypothesis NF: no_fpu kd = true.
Hypothesis WOK: wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true.
Hypothesis SOK: single kd = true -> single_ok kd = true.
Hypothesis AOK: asks kd = true -> ahead_ok (load_codes kd) = true.

Theorem a_cycle_ok x a pm: windows x -> sound a pm ->
  net_cycle hold kd (single kd) (a_outside x a pm) (seen a) pm = (seen (fst (a_cycle x a pm)), snd (a_cycle x a pm)) /\
  a_awready x a pm = s_awready hold kd (single kd) (a_outside x a pm) (seen a) pm /\
  sound (fst (a_cycle x a pm)) (snd (a_cycle x a pm)) /\ bytes (snd (a_cycle x a pm)).
Proof.
  intros WX SO. unfold sound, a_cycle, seen, a_awready, a_outside in *. destruct (asks kd) eqn:AS.
  - destruct SO as (S & f & h & <- & T).
    destruct (ahead_cycle_ok hold kd (single kd) OK ROK NF WOK SOK (AOK eq_refl) x a S f h WX T) as (E1 & E2 & E3 & f' & T').
    split; [exact E1|]. split; [exact E2|]. split; [eexists _, f', _; split; [symmetry; exact E3 | exact T']|].
    rewrite E3. destruct (held_krel hold kd (single kd) _ _ _ (sd_held _ _ _ _ _ _ (tg_stands _ _ _ _ _ _ _ T'))) as (st & _ & _ & _ & B). exact B.
  - destruct SO as (S & f & <- & T). destruct (net_cycle_ok hold kd (single kd) OK ROK NF WOK SOK x _ S f WX T) as [T' M]. cbn [fst snd].
    split; [apply surjective_pairing|]. split; [reflexivity|]. split; [eexists _, _; split; [symmetry; exact M | exact T']|].
    rewrite M. destruct (held_krel hold kd (single kd) _ _ _ (sd_held _ _ _ _ _ _ T')) as (st & _ & _ & _ & B). exact B.
Qed.

Definition a_reset (a: adev kd) : Prop := ahead_reset hold kd (single kd) a.
Lemma alone_empty u e eh: alone hold kd (single kd) (u, e, mkslave None None None, eh, nil) = (u, e, mkslave None None None).
Proof. unfold alone. destruct (opened _ _ _ e); reflexivity. Qed.
Lemma rest_ahead pm: ahead _ (uview_of kd) (mksys _ (kreset (bus_design kd)) regs0 cregs0 (mkslave None None None) pm) h0 nil.
Proof.
  generalize (kreset (bus_design kd)). intros u. constructor; cbn [s_r s_b s_u regs0 r_fsm r_arv r_done sl_rd h0 h_ak h_arv h_cnt].
  - split; [reflexivity|]. split; [reflexivity|]. exists 0%nat. apply agree_none.
  - exists nil. split; [reflexivity|]. split; [reflexivity|]. intros X. contradiction X. reflexivity.
  - intros X. contradiction X. reflexivity.
  - intros _. split; [reflexivity|]. split; [reflexivity|]. intros ? ? ? ? ?. reflexivity.
Qed.
Lemma reset_seen a pm: a_reset a -> bytes pm -> net_reset hold kd (single kd) (seen a) /\ sound a pm.
Proof.
  intros RS B. destruct a as [[w eh] q]. unfold a_reset, ahead_reset in RS. destruct RS as (E1 & E2 & E3). pose proof (reset_stands hold kd (single kd) w pm E1 B) as ST. unfold net_reset in *.
  unfold sound, seen. destruct (asks kd) eqn:AS; cbn [fst snd].
  - assert (E: alone hold kd (single kd) (w, eh, q) = w) by (rewrite E1, E3; apply alone_empty).
    split; [rewrite E; exact E1|]. exists (mksys _ (kreset (bus_design kd)) regs0 cregs0 (mkslave None None None) pm), front0, h0. split; [reflexivity|].
    constructor; cbn [fst snd].
    + rewrite E. exact ST.
    + rewrite E3. apply rest_ahead.
    + rewrite E2. apply UrsaAheadNet.ahead_reset.
    + intros X. contradiction X. reflexivity.
  - split; [exact E1|]. eexists _, _. split; [|exact ST]. reflexivity.
Qed.

End UNIT.

(** ** The system *)

Definition ahdev : Type := int -> { kd: kdesign & adev kd }.
Definition ahupd (W: ahdev) (u: int) (x: { kd: kdesign & adev kd }) : ahdev := fun v => if Int.eq_dec v u then x else W v.
Record ah_state : Type := mkah { ah_cpu: pstate P; ah_dev: ahdev; ah_pm: Z -> Z }.

(** As [pr_step], rule by rule, with [a_cycle] for a clock cycle. *)
Inductive ah_step : label -> ah_state -> trace -> ah_state -> Prop :=
  | ah_cpu_step p t p' W pm pm':
      p_done P p = None -> p_bus P p = None -> p_step P p t p' -> synced P p' pm' ->
      ah_step Cpu (mkah p W pm) t (mkah p' W pm')
  | ah_cycle p W pm u kd a x a' pm':
      is_unit designs u -> W u = existT _ kd a -> fits_bus x -> a_cycle kd x a pm = (a', pm') ->
      read_wires P p u x -> a_awready kd x a pm = false -> (a_rvalid kd a' = true -> a_rvalid kd a = true) ->
      ah_step (Clock u) (mkah p W pm) E0 (mkah p (ahupd W u (existT _ kd a')) pm')
  | ah_answer p p' W pm u kd a x a' pm' kk j:
      p_done P p = None -> p_bus P p = Some (BRead kk u j) -> is_unit designs u -> W u = existT _ kd a -> fits_bus x -> a_cycle kd x a pm = (a', pm') ->
      a_awready kd x a pm = false -> a_rvalid kd a = false -> a_rvalid kd a' = true ->
      p_read P p (a_rdata kd a') pm' p' ->
      ah_step (read_label u j (a_rdata kd a')) (mkah p W pm) E0 (mkah p' (ahupd W u (existT _ kd a')) pm')
  | ah_write p p' W pm u kd a x a' pm' kk j z:
      p_done P p = None -> p_bus P p = Some (BWrite kk u j z) -> is_unit designs u -> W u = existT _ kd a -> fits_bus x -> a_cycle kd x a pm = (a', pm') ->
      x_awidx x = Int.unsigned j -> x_wdata x = z -> x_arvalid x = false -> a_awready kd x a pm = true ->
      p_wrote P p p' ->
      ah_step Cpu (mkah p W pm) E0 (mkah p' (ahupd W u (existT _ kd a')) pm').

Definition ah_init (y: ah_state) : Prop :=
  (exists s q, R (ah_cpu y) s /\ start_asm (erased p1) q /\ Smallstep.initial_state (Asm.semantics asm (Genv.symboltbl (erased p1))) q s /\ layout base (c_mem asm s)) /\
  (forall u kd f, dunit_of designs u = Some (kd, f) -> exists a, ah_dev y u = existT _ kd a /\ a_reset kd a) /\
  synced P (ah_cpu y) (ah_pm y).

Definition ah_system : Closed.semantics :=
  {| Closed.state := ah_state;
     Closed.genvtype := unit;
     Closed.step _ y t y' := exists l, ah_step l y t y';
     Closed.initial_state := ah_init;
     Closed.final_state y i := p_done P (ah_cpu y) = Some i;
     Closed.globalenv := tt;
     Closed.symbolenv := Genv.symboltbl (erased p1) |}.

(** *** It is the system of [ursa_processor] *)

Definition see (W: ahdev) : ndev := fun u => existT _ (projT1 (W u)) (seen (projT1 (W u)) (projT2 (W u))).
Definition shown_as (y: ah_state) : pr_state := mkpr hold single P (ah_cpu y) (see (ah_dev y)) (ah_pm y).

Hypothesis CK: checked designs hold single.
Hypothesis CA: forall kd f, In (kd, f) designs -> asks kd = true -> ahead_ok (load_codes kd) = true.

Record all_sound (y: ah_state) : Prop := {
  as_bytes: bytes (ah_pm y);
  as_dev: forall u kd f, dunit_of designs u = Some (kd, f) -> exists a, ah_dev y u = existT _ kd a /\ sound kd a (ah_pm y)
}.

Lemma see_upd W u kd a: see (ahupd W u (existT _ kd a)) = nupd (see W) u (existT _ kd (seen kd a)).
Proof. apply Axioms.functional_extensionality. intros v. unfold see, ahupd, UrsaBoardNet.nupd. destruct (Int.eq_dec v u); reflexivity. Qed.
Lemma see_at W u kd a: W u = existT _ kd a -> see W u = existT _ kd (seen kd a).
Proof. unfold see. intros ->. reflexivity. Qed.

Lemma sound_at y u kd a: all_sound y -> is_unit designs u -> ah_dev y u = existT _ kd a -> (exists f, dunit_of designs u = Some (kd, f)) /\ sound kd a (ah_pm y).
Proof.
  intros A [[kd1 f] D] E. destruct (as_dev _ A u kd1 f D) as (a1 & E1 & S1). rewrite E in E1. pose proof (f_equal (@projT1 _ _) E1) as K. cbn [projT1] in K. subst kd1.
  apply Eqdep.EqdepTheory.inj_pair2 in E1. subst a1. eauto.
Qed.

(** One cycle of the unit [u] *)
Lemma cycle_sound y u kd a x a' pm': all_sound y -> is_unit designs u -> ah_dev y u = existT _ kd a -> fits_bus x -> a_cycle kd x a (ah_pm y) = (a', pm') ->
  net_cycle hold kd (single kd) (a_outside kd x a (ah_pm y)) (seen kd a) (ah_pm y) = (seen kd a', pm') /\
  a_awready kd x a (ah_pm y) = s_awready hold kd (single kd) (a_outside kd x a (ah_pm y)) (seen kd a) (ah_pm y) /\
  forall p, all_sound (mkah p (ahupd (ah_dev y) u (existT _ kd a')) pm').
Proof.
  intros A IU E FB C. destruct (sound_at y u kd a A IU E) as [[f D] SO]. pose proof (dunit_of_in _ _ _ _ D) as IN.
  destruct (CK _ _ IN) as ((O1 & O2 & O3) & O4 & O5).
  destruct (a_cycle_ok kd O1 O2 O3 O4 O5 (CA _ _ IN) x a (ah_pm y) (fits_windows x FB) SO) as (N & AW & SO' & B). rewrite C in N, SO', B. cbn [fst snd] in *.
  split; [exact N|]. split; [exact AW|]. intros p. constructor; cbn [ah_pm ah_dev]; [exact B|]. intros v kd1 f1 DV. unfold ahupd. destruct (Int.eq_dec v u) as [->|NE].
  - rewrite D in DV. injection DV as <- <-. eauto.
  - destruct (as_dev _ A v kd1 f1 DV) as (a1 & E1 & S1). exists a1. split; [exact E1 | exact (sound_mem kd1 a1 _ _ S1 B)].
Qed.

Lemma outside_same kd x a pm: x_awidx (a_outside kd x a pm) = x_awidx x /\ x_wdata (a_outside kd x a pm) = x_wdata x /\ x_arvalid (a_outside kd x a pm) = x_arvalid x /\ x_aridx (a_outside kd x a pm) = x_aridx x.
Proof. unfold a_outside. destruct (asks kd); repeat split; reflexivity. Qed.
Lemma outside_fits kd x a pm: fits_bus x -> fits_bus (a_outside kd x a pm).
Proof. destruct (outside_same kd x a pm) as (E1 & E2 & _ & E4). unfold fits_bus. rewrite E1, E2, E4. auto. Qed.

Theorem ah_sim l y t y': all_sound y -> ah_step l y t y' -> pr_step designs hold single P l (shown_as y) t (shown_as y') /\ all_sound y'.
Proof.
  intros A ST. inv ST; unfold shown_as; cbn [ah_cpu ah_dev ah_pm] in *.
  - split; [apply pr_cpu_step; assumption|]. destruct H2 as [B _]. constructor; cbn [ah_pm ah_dev]; [exact B|]. intros u kd f D. destruct (as_dev _ A u kd f D) as (a & E & S). exists a. split; [exact E | exact (sound_mem kd a _ _ S B)].
  - destruct (cycle_sound (mkah p W pm) u kd a x a' pm' A H H0 H1 H2) as (N & AW & SO). cbn [ah_pm] in *. split; [|apply SO]. rewrite see_upd.
    eapply pr_cycle with (x := a_outside kd x a pm); [exact H | exact (see_at _ _ _ _ H0) | exact (outside_fits _ _ _ _ H1) | exact N | | congruence | rewrite !seen_rvalid; exact H5].
    destruct (outside_same kd x a pm) as (_ & _ & E3 & E4). unfold read_wires. rewrite E3, E4. exact H3.
  - destruct (cycle_sound (mkah p W pm) u kd a x a' pm' A H1 H2 H3 H4) as (N & AW & SO). cbn [ah_pm] in *. split; [|apply SO]. rewrite see_upd, <- seen_rdata.
    eapply pr_answer with (x := a_outside kd x a pm); [exact H | exact H0 | exact H1 | exact (see_at _ _ _ _ H2) | exact (outside_fits _ _ _ _ H3) | exact N | congruence | rewrite seen_rvalid; exact H6 | rewrite seen_rvalid; exact H7 | rewrite seen_rdata; exact H8].
  - destruct (cycle_sound (mkah p W pm) u kd a x a' pm' A H1 H2 H3 H4) as (N & AW & SO). cbn [ah_pm] in *. split; [|apply SO]. rewrite see_upd.
    destruct (outside_same kd x a pm) as (E1 & E2 & E3 & _).
    eapply pr_write with (x := a_outside kd x a pm); [exact H | exact H0 | exact H1 | exact (see_at _ _ _ _ H2) | exact (outside_fits _ _ _ _ H3) | exact N | congruence | congruence | congruence | congruence | exact H9].
Qed.

Lemma ah_start y: ah_init y -> pr_init base designs asm p1 hold single P R (shown_as y) /\ all_sound y.
Proof.
  intros (A & B & C). split.
  - split; [exact A|]. split; [|exact C]. intros u kd f D. destruct (B u kd f D) as (a & E & RS). exists (seen kd a). split; [exact (see_at _ _ _ _ E)|].
    exact (proj1 (reset_seen kd (CA _ _ (dunit_of_in _ _ _ _ D)) a (ah_pm y) RS (proj1 C))).
  - constructor; [exact (proj1 C)|]. intros u kd f D. destruct (B u kd f D) as (a & E & RS). exists a. split; [exact E|]. exact (proj2 (reset_seen kd (CA _ _ (dunit_of_in _ _ _ _ D)) a (ah_pm y) RS (proj1 C))).
Qed.

(** ** Infinite runs *)

(** The word that the circuit of a unit asks the memory for: [m_araddr], if
    [m_arvalid].  Both depend on its registers only. *)
Definition asked_word kd (a: adev kd) : option Z :=
  let o := ahead_out (load_codes kd) (mkhpins false false 0 false false false 0 (v_reqs (uview_of kd (fst (fst (fst (fst a))))))) (snd (fst a)) in
  if on (o 1%nat) then Some (o 0%nat) else None.
Definition wants_of kd (a: adev kd) : option want := net_wants hold kd (single kd) (fst (fst a)).

Lemma seen_wants kd a: net_wants hold kd (single kd) (seen kd a) = wants_of kd a.
Proof. unfold wants_of, net_wants. rewrite seen_regs. reflexivity. Qed.

(** As [fair_pr]; for a unit that asks ahead, the last condition is about what
    its circuit asks for: the memory takes each word at some time, and the
    clock does not stop while the wrapper waits. *)
Record fair_ah (y: nat -> ah_state) (lb: nat -> label) : Prop := {
  fah_cpu: often (fun i => cpu_moves (lb i) \/ (p_done P (ah_cpu (y i)) = None /\ exists u, at_read designs hold single P (shown_as (y i)) u) \/
    p_done P (ah_cpu (y i)) = None /\ exists u, at_write designs hold single P (shown_as (y i)) u /\ s_bvalid _ _ _ (projT2 (pr_dev _ _ _ (shown_as (y i)) u)) = true /\ in_reach hold single P (shown_as (y i)));
  fah_response: forall u, often (fun i => at_write designs hold single P (shown_as (y i)) u -> s_bvalid _ _ _ (projT2 (pr_dev _ _ _ (shown_as (y i)) u)) = false);
  fah_ask: forall u, often (fun i => at_read designs hold single P (shown_as (y i)) u -> net_pending _ _ _ (projT2 (pr_dev _ _ _ (shown_as (y i)) u)));
  fah_clock: forall u, is_unit designs u -> often (fun i => net_pending _ _ _ (projT2 (pr_dev _ _ _ (shown_as (y i)) u)) -> lb i = Clock u \/ cpu_moves (lb i));
  fah_bus: forall u c, is_unit designs u -> often (fun i => let (kd, a) := ah_dev (y i) u in (asks kd = true -> c <> ReadTaken) -> wants_of kd a <> Some c);
  fah_words: forall u z, is_unit designs u -> often (fun i => let (kd, a) := ah_dev (y i) u in asks kd = true -> asked_word kd a <> Some z);
  fah_tick: forall u, is_unit designs u -> often (fun i => let (kd, a) := ah_dev (y i) u in asks kd = true -> wants_of kd a = Some ReadTaken -> lb i = Clock u)
}.

Section WAIT.
Variable kd: kdesign.
Variable f0: RTL.function.
Hypothesis IN: In (kd, f0) designs.
Hypothesis AS: asks kd = true.

Lemma asked_ok a S f h: together hold kd (single kd) a S f h -> asked_word kd a = if h_arv h then Some (hword h) else None.
Proof.
  intros T. destruct (CK _ _ IN) as ((O1 & O2 & O3) & _ & _). pose proof (CA _ _ IN AS) as AOK. unfold asked_word.
  pose proof (same_u hold kd (single kd) a S f h T) as SU. rewrite SU.
  assert (PF: forall aw, pins_fit (load_codes kd) (mkhpins false false 0 false false aw 0 (v_reqs (uview_of kd (s_u _ S))))) by (intros aw; apply (pins_fit_of kd O1 O2 O3 S); [reflexivity | cbn; lia | cbn; lia]).
  rewrite (net_out hold kd (single kd) O1 O2 O3 AOK a S f h T _ 1 (PF false)) by (try lia; discriminate). cbn [nth houts]. rewrite on_b2z.
  destruct (h_arv h) eqn:V; [|reflexivity]. rewrite (net_out hold kd (single kd) O1 O2 O3 AOK a S f h T _ 0 (PF false)) by (try lia; auto). reflexivity.
Qed.

Lemma wants_read r: wants r = Some ReadTaken -> r_fsm r = READ /\ r_arv r = true.
Proof. unfold wants. destruct (r_fsm r); try discriminate; [destruct (r_arv r); [auto | discriminate] | destruct (r_awv r), (r_wv r); discriminate]. Qed.

(** A cycle after which the wrapper still waits. *)
Lemma still_waits x a pm: windows x -> sound kd a pm -> wants_of kd a = Some ReadTaken -> wants_of kd (fst (a_cycle kd x a pm)) = Some ReadTaken ->
  exists z, asked_word kd (fst (a_cycle kd x a pm)) = Some z /\ forall z0, asked_word kd a = Some z0 -> z0 = z.
Proof.
  intros WX SO W W'. destruct (CK _ _ IN) as ((O1 & O2 & O3) & O4 & O5). pose proof (CA _ _ IN AS) as AOK. rewrite <- seen_wants in W, W'.
  unfold sound, a_cycle, seen in *. rewrite AS in *. destruct SO as (S & f & h & <- & T).
  destruct (ahead_cycle_ok hold kd (single kd) O1 O2 O3 O4 O5 AOK x a S f h WX T) as (_ & _ & _ & f' & T').
  rewrite (via_ok hold kd (single kd) O1 O2 O3 O4 O5 AOK x a S f h WX T) in T'.
  rewrite (proj2 (state_ok hold kd (single kd) _ _ _ (tg_stands _ _ _ _ _ _ _ T))) in W. rewrite (proj2 (state_ok hold kd (single kd) _ _ _ (tg_stands _ _ _ _ _ _ _ T'))) in W'.
  apply wants_read in W as [F V]. apply wants_read in W' as [_ V'].
  destruct (waits_cycle _ _ _ _ _ _ _ _ _ (tg_ahead _ _ _ _ _ _ _ T) (tg_dry _ _ _ _ _ _ _ T) F V V') as (H1 & _ & H3).
  rewrite (asked_ok _ _ _ _ T'), H1. eexists. split; [reflexivity|]. intros z0 E. rewrite (asked_ok _ _ _ _ T) in E.
  destruct (Nat.eq_dec (h_ak h) 0) as [K|K]; [destruct (ah_rest _ _ _ _ _ (tg_ahead _ _ _ _ _ _ _ T) K) as (N & _); rewrite N in E; discriminate|].
  destruct (H3 K) as [H4 H5]. rewrite H4 in E. injection E as <-. symmetry. exact H5.
Qed.
End WAIT.

(** What a step does to a unit *)
Lemma step_unit l y t y' u kd a: ah_step l y t y' -> ah_dev y u = existT _ kd a ->
  (ah_dev y' u = existT _ kd a /\ l <> Clock u) \/ exists x, windows x /\ ah_dev y' u = existT _ kd (fst (a_cycle kd x a (ah_pm y))).
Proof.
  intros ST E. inv ST; cbn [ah_dev ah_pm] in *.
  - left. split; [exact E | discriminate].
  - unfold ahupd. destruct (Int.eq_dec u u0) as [->|N]; [|left; split; [exact E | congruence]]. right. rewrite E in H0. pose proof (f_equal (@projT1 _ _) H0) as K. cbn [projT1] in K. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in H0. subst a0. exists x. rewrite H2. split; [exact (fits_windows x H1) | reflexivity].
  - unfold ahupd. destruct (Int.eq_dec u u0) as [->|N]; [|left; split; [exact E | unfold read_label; destruct (_ && _); discriminate]]. right. rewrite E in H2. pose proof (f_equal (@projT1 _ _) H2) as K. cbn [projT1] in K. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in H2. subst a0. exists x. rewrite H4. split; [exact (fits_windows x H3) | reflexivity].
  - unfold ahupd. destruct (Int.eq_dec u u0) as [->|N]; [|left; split; [exact E | discriminate]]. right. rewrite E in H2. pose proof (f_equal (@projT1 _ _) H2) as K. cbn [projT1] in K. subst kd0.
    apply Eqdep.EqdepTheory.inj_pair2 in H2. subst a0. exists x. rewrite H4. split; [exact (fits_windows x H3) | reflexivity].
Qed.

(** A wrapper does not wait for ever to ask. *)
Lemma asks_in_time y tr lb u kd f: all_sound (y O) -> (forall i, ah_step (lb i) (y i) (tr i) (y (S i))) -> fair_ah y lb ->
  dunit_of designs u = Some (kd, f) -> asks kd = true -> often (fun i => forall a, ah_dev (y i) u = existT _ kd a -> wants_of kd a <> Some ReadTaken).
Proof.
  intros A0 ST F D AS i0. pose proof (dunit_of_in _ _ _ _ D) as IN. assert (IU: is_unit designs u) by (eexists; exact D).
  assert (A: forall i, all_sound (y i)) by (induction i as [|i IH]; [exact A0 | exact (proj2 (ah_sim _ _ _ _ IH (ST i)))]).
  assert (AT: forall i, exists a, ah_dev (y i) u = existT _ kd a /\ sound kd a (ah_pm (y i))) by (intros i; exact (as_dev _ (A i) u kd f D)).
  apply NNPP. intros NO.
  assert (W: forall j a, (i0 <= j)%nat -> ah_dev (y j) u = existT _ kd a -> wants_of kd a = Some ReadTaken).
  { intros j a LE E. apply NNPP. intros N. apply NO. exists j. split; [exact LE|]. intros a1 E1. rewrite E in E1. apply Eqdep.EqdepTheory.inj_pair2 in E1. subst a1. exact N. }
  destruct (fah_tick _ _ F u IU i0) as (j & LE & T). destruct (AT j) as (a & E & SO). rewrite E in T. specialize (T AS (W j a LE E)).
  destruct (step_unit _ _ _ _ u kd a (ST j) E) as [[_ N]|(x & WX & E')]; [congruence|].
  destruct (still_waits kd f IN AS x a _ WX SO (W j a LE E) (W (S j) _ ltac:(lia) E')) as (z & Z & _).
  assert (ALL: forall k b, ah_dev (y (S j + k)%nat) u = existT _ kd b -> asked_word kd b = Some z).
  { induction k as [|k IH]; intros b B.
    - rewrite Nat.add_0_r, E' in B. apply Eqdep.EqdepTheory.inj_pair2 in B. subst b. exact Z.
    - destruct (AT (S j + k)%nat) as (c & C & SC). specialize (IH c C). replace (S j + S k)%nat with (S (S j + k)) in B by lia.
      destruct (step_unit _ _ _ _ u kd c (ST (S j + k)%nat) C) as [[C' _]|(x' & WX' & C')]; rewrite C' in B; apply Eqdep.EqdepTheory.inj_pair2 in B; subst b; [exact IH|].
      destruct (still_waits kd f IN AS x' c _ WX' SC (W (S j + k)%nat c ltac:(lia) C) (W (S (S j + k)) _ ltac:(lia) C')) as (z' & Z' & SAME). rewrite (SAME z IH). exact Z'. }
  destruct (fah_words _ _ F u z IU (S j)) as (k & LK & X). destruct (AT k) as (b & B & _). rewrite B in X. apply (X AS).
  apply (ALL (k - S j)%nat). replace (S j + (k - S j))%nat with k by lia. exact B.
Qed.

Lemma fair_shown y tr lb: all_sound (y O) -> (forall i, ah_step (lb i) (y i) (tr i) (y (S i))) -> fair_ah y lb -> fair_pr designs hold single P (fun i => shown_as (y i)) lb.
Proof.
  intros A0 ST F. constructor.
  - exact (fah_cpu _ _ F).
  - exact (fah_response _ _ F).
  - exact (fah_ask _ _ F).
  - exact (fah_clock _ _ F).
  - intros u c IU i0. destruct IU as [[kd f] D]. assert (IU: is_unit designs u) by (eexists; exact D).
    assert (A: forall i, all_sound (y i)) by (induction i as [|i IH]; [exact A0 | exact (proj2 (ah_sim _ _ _ _ IH (ST i)))]).
    assert (CS: (asks kd = true /\ c = ReadTaken) \/ (asks kd = true -> c <> ReadTaken)) by (destruct (asks kd), c; auto; right; intros; discriminate).
    destruct CS as [[AS ->]|N].
    + destruct (asks_in_time y tr lb u kd f A0 ST F D AS i0) as (j & LE & X). exists j. split; [exact LE|].
      destruct (as_dev _ (A j) u kd f D) as (a & E & _). cbn [shown_as pr_dev]. rewrite (see_at _ _ _ _ E). cbn [projT2]. rewrite seen_wants. exact (X a E).
    + destruct (fah_bus _ _ F u c IU i0) as (j & LE & X). exists j. split; [exact LE|].
      destruct (as_dev _ (A j) u kd f D) as (a & E & _). cbn [shown_as pr_dev]. rewrite E in X. rewrite (see_at _ _ _ _ E). cbn [projT2]. rewrite seen_wants. exact (X N).
Qed.

(** ** Finite runs *)

Section RUNS.
Variable lib: ident -> option (String.string * signature).
Notation se := (Genv.symboltbl (erased p1)).
Variable fine: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop.
Hypothesis IMP: implements base asm lib p1 P fine R.
Variable src: Closed.semantics.
Variable pi0: bstrategy asm.
Notation B := (board base designs asm lib p1 hold pi0).
Hypothesis FIN: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h ->
  faithful_board src base designs asm lib p1 hold pi0 t h /\ backed base designs asm lib p1 pi0 h.
Notation nnow := (nnow asm hold single).
Notation n_dev := (n_dev asm hold single).
Notation n_cpu := (n_cpu asm hold single).
Notation n_pm := (n_pm asm hold single).
Notation gets := (gets_to base designs asm lib p1 hold single pi0).
Notation prel := (prel asm hold single P R).
Notation full y := (stops base designs asm lib p1 hold single P R fine (shown_as y)).
Notation S1 := (Closed.step ah_system).

(** The good run of the system of [ursa_processor] goes along. *)
Theorem ah_goes y t y': star S1 tt y t y' -> all_sound y -> forall t1 h, gets t1 h -> prel (shown_as y) h ->
  all_sound y' /\
  ((exists t2 h', gets (t1 ** t2) h' /\ prel (shown_as y') h' /\ same_trace base se t2 t) \/
  exists ta z tb t2 h', star S1 tt y ta z /\ star S1 tt z tb y' /\ t = ta ** tb /\ full z /\ gets (t1 ** t2) h' /\ prel (shown_as z) h' /\ same_trace base se t2 ta).
Proof.
  induction 1 as [y|y ta y1 tb y2 t ST1 ST2 IH ->]; intros A t1 h G PR; [split; [exact A|]; left; exists E0, h; rewrite E0_right; split; [exact G|]; split; [exact PR | apply same_trace_refl]|].
  destruct ST1 as (l & ST1). destruct (ah_sim _ _ _ _ A ST1) as [PS A1].
  destruct (pr_follows base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ _ _ G PR PS) as [NR|(t' & b & NS & PL & T & PR')].
  { split.
    - clear - A1 ST2 CK CA. revert A1. induction ST2 as [y|y t1 y1 t2 y2 t (l & S) _ IH _]; intros A; [exact A | exact (IH (proj2 (ah_sim _ _ _ _ A S)))].
    - right. exists E0, y, (ta ** tb), E0, h. split; [apply star_refl|]. split; [eapply star_step; [exists l; exact ST1 | exact ST2 | reflexivity]|]. rewrite E0_right. split; [reflexivity|]. split; [exact NR|]. split; [exact G|]. split; [exact PR | apply same_trace_refl]. }
  destruct (IH A1 _ _ (gets_next base designs asm lib p1 hold single pi0 _ _ _ _ _ G NS PL) PR') as [A2 [(t2 & h' & G' & PR2 & T2)|(tc & z & td & t2 & h' & X & Y & -> & NR & G' & PR2 & T2)]]; rewrite Eapp_assoc in G'; (split; [exact A2|]).
  - left. exists (t' ** t2), h'. split; [exact G'|]. split; [exact PR2 | exact (same_trace_app _ _ _ _ _ _ T T2)].
  - right. exists (ta ** tc), z, td, (t' ** t2), h'. split; [eapply star_step; [exists l; exact ST1 | exact X | reflexivity]|]. split; [exact Y|]. rewrite Eapp_assoc. split; [reflexivity|]. split; [exact NR|]. split; [exact G'|]. split; [exact PR2 | exact (same_trace_app _ _ _ _ _ _ T T2)].
Qed.

(** An answer comes only to a CPU that is at a read; and it can take it. *)
Lemma answer_taken t1 h p W pm u kd x w w' pm': gets t1 h -> prel (mkpr hold single P p W pm) h -> fine p (n_cpu (nnow h)) -> is_unit designs u -> W u = existT _ kd w -> fits_bus x ->
  net_cycle hold kd (single kd) x w pm = (w', pm') -> s_awready hold kd (single kd) x w pm = false -> s_rvalid hold kd (single kd) w = false -> s_rvalid hold kd (single kd) w' = true ->
  exists kk j p', p_bus P p = Some (BRead kk u j) /\ p_read P p (s_rdata hold kd (single kd) w') pm' p'.
Proof.
  intros G PR FI IU WU FB NC AW R0 R1. pose proof PR as [RP ED BY EP]. cbn [pr_cpu pr_dev pr_pm] in *. rewrite <- ED in WU.
  assert (E: pm = n_pm (nnow h)).
  { destruct (p_bus P p) as [bo|] eqn:BU; [apply EP; discriminate|]. exfalso.
    destruct (at_rest base designs asm lib p1 hold single CK src pi0 FIN _ _ _ _ _ G IU WU) as [(rs & m & kk & b & j & X)|E]; [pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI X); congruence|].
    destruct (cycle_apart hold single kd x w (n_pm (nnow h)) pm E) as [C1 C2]. rewrite NC in C1. cbn [fst] in C1.
    destruct (answer_good base designs asm lib p1 hold single CK src pi0 FIN _ _ u kd x w w' _ G IU WU FB C1 ltac:(congruence) R0 R1) as (rs & m & kk & b & j & a & m' & s' & X & _).
    pose proof (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI X). congruence. }
  subst pm. destruct (answer_good base designs asm lib p1 hold single CK src pi0 FIN _ _ u kd x w w' _ G IU WU FB NC AW R0 R1) as (rs & m & kk & b & j & a & m' & s' & X & _ & _ & SS & LA & IM & BY' & Z & _).
  destruct (im_read_go _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ _ _ _ RP FI X Z BY' SS LA IM) as (p' & PRD).
  exists kk, j, p'. split; [exact (im_reads _ _ _ _ _ _ _ IMP _ _ _ _ _ _ _ _ RP FI X) | exact PRD].
Qed.

(** Each unit can have its next clock cycle, whatever the memory's bus does. *)
Definition can_clock (y: ah_state) : Prop :=
  forall u kd a x, is_unit designs u -> ah_dev y u = existT _ kd a -> fits_bus x -> p_done P (ah_cpu y) = None -> read_wires P (ah_cpu y) u x -> a_awready kd x a (ah_pm y) = false ->
    let r := a_cycle kd x a (ah_pm y) in
    exists l y', ah_step l y E0 y' /\ ah_dev y' u = existT _ kd (fst r) /\ ah_pm y' = snd r.

Lemma ah_clocks t1 h y: all_sound y -> gets t1 h -> prel (shown_as y) h -> can_clock y \/ unfit asm hold single P R fine (shown_as y).
Proof.
  intros A G PR. destruct (fit asm hold single P R fine _ _ PR) as [FI|NF]; [left | right; exact NF]. intros u kd a x IU WU FB ND RD AW r. destruct y as [p W pm]. cbn [ah_cpu ah_dev ah_pm] in *. destruct (a_cycle kd x a pm) as [a' pm'] eqn:NC. subst r. cbn [fst snd].
  assert (UP: forall z, ahupd W u z u = z) by (intros z; unfold ahupd; destruct (Int.eq_dec u u); congruence).
  destruct (a_rvalid kd a' && negb (a_rvalid kd a)) eqn:RI.
  - apply andb_prop in RI as [R1 R0]. apply negb_true_iff in R0. destruct (cycle_sound (mkah p W pm) u kd a x a' pm' A IU WU FB NC) as (N & AE & _). cbn [ah_dev ah_pm] in *.
    destruct (answer_taken t1 h p (see W) pm u kd _ _ _ _ G PR FI IU (see_at _ _ _ _ WU) (outside_fits kd x a pm FB) N ltac:(congruence) ltac:(rewrite seen_rvalid; exact R0) ltac:(rewrite seen_rvalid; exact R1)) as (kk & j & p' & BU & RDD).
    rewrite seen_rdata in RDD. eexists _, _. split; [eapply ah_answer; eassumption|]. cbn [ah_dev ah_pm]. rewrite UP. auto.
  - eexists _, _. split; [eapply ah_cycle; try eassumption | cbn [ah_dev ah_pm]; rewrite UP; auto].
    intros R1. rewrite R1 in RI. cbn [andb] in RI. apply negb_false_iff in RI. exact RI.
Qed.
End RUNS.

End SYSTEM.

(** ** The theorem *)

(** [ursa_processor], with units that ask for their loads ahead.  [shown_as]
    leaves the CPU, the memory, and the registers of units and wrappers as
    they are. *)
Theorem ursa_processor_ahead opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single asks, let src := source_c lib p in let se := Genv.symboltbl (erased p1) in
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall kd f, In (kd, f) designs -> asks kd = true -> ahead_ok (load_codes kd) = true) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      forall (P: processor) (R: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop) (fine: pstate P -> Smallstep.state (Asm.semantics asm) -> Prop), implements base asm lib p1 P fine R ->
        let S := ah_system base designs asm p1 hold single asks P R in
        let good t y := pr_faithful base designs asm lib p1 hold single P R fine src t (shown_as hold single asks P y) /\ (can_clock designs hold single asks P y \/ unfit asm hold single P R fine (shown_as hold single asks P y)) in
        (forall y0 t y, Closed.initial_state S y0 -> star (Closed.step S) (Closed.globalenv S) y0 t y ->
           good t y \/ exists t1 y1 t2, star (Closed.step S) (Closed.globalenv S) y0 t1 y1 /\ star (Closed.step S) (Closed.globalenv S) y1 t2 y /\ t = t1 ** t2 /\
             good t1 y1 /\ stops base designs asm lib p1 hold single P R fine (shown_as hold single asks P y1)) /\
        (forall (y: nat -> ah_state hold single P) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state S (y O) ->
           (forall i, ah_step designs hold single asks P (lb i) (y i) (tr i) (y (Datatypes.S i))) ->
           (forall i, ~ stops base designs asm lib p1 hold single P R fine (shown_as hold single asks P (y i))) -> fair_ah designs hold single asks P y lb ->
           exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh').
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single asks src se WOK AOK SAFE HOLD P R fine IMP. destruct (X base lib hold SAFE HOLD) as (pi0 & FIN & INF & _). cbv zeta in FIN, INF.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  split.
  - intros y0 t y I ST. destruct (ah_start base designs asm p1 hold single asks P R AOK y0 I) as [I' A0]. destruct (pr_start base designs asm lib p1 hold single P R fine IMP pi0 _ I') as (h & I0 & PR).
    assert (G: gets_to base designs asm lib p1 hold single pi0 E0 h) by (exists h; split; [exact I0 | apply star_refl]).
    destruct (ah_goes base designs asm p1 hold single asks P R CK AOK lib fine IMP src pi0 FIN y0 t y ST A0 E0 h G PR) as [A [(t2 & h' & G' & PR' & T2)|(ta & z & tb & t2 & h' & U & V & E & NR & G' & PR' & T2)]].
    + left. split; [exact (pr_good base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ G' PR' T2)|].
      exact (ah_clocks base designs asm p1 hold single asks P R CK AOK lib fine IMP src pi0 FIN _ _ y A G' PR').
    + right. exists ta, z, tb. split; [exact U|]. split; [exact V|]. split; [exact E|]. split; [|exact NR].
      destruct (ah_goes base designs asm p1 hold single asks P R CK AOK lib fine IMP src pi0 FIN y0 ta z U A0 E0 h G PR) as [Az _].
      split; [exact (pr_good base designs asm lib p1 hold single P R fine IMP CK src pi0 FIN _ _ _ _ G' PR' T2)|].
      exact (ah_clocks base designs asm p1 hold single asks P R CK AOK lib fine IMP src pi0 FIN _ _ z Az G' PR').
  - intros y tr lb I ST ROOM FAIR. destruct (ah_start base designs asm p1 hold single asks P R AOK _ I) as [I' A0].
    destruct (ursa_processor opts p asm designs PV T OKS) as (p2 & P2 & Y). rewrite P1 in P2. injection P2 as <-.
    destruct (Y base lib hold single WOK SAFE HOLD P R fine IMP) as [_ INF']. cbv zeta in INF'.
    apply (INF' (fun i => shown_as hold single asks P (y i)) tr lb I'); [|exact ROOM | exact (fair_shown designs hold single asks P CK AOK y tr lb A0 ST FAIR)].
    assert (A: forall i, all_sound designs hold single asks P (y i)) by (induction i as [|i IH]; [exact A0 | exact (proj2 (ah_sim designs hold single asks P CK AOK _ _ _ _ IH (ST i)))]).
    intros i. exact (proj1 (ah_sim designs hold single asks P CK AOK _ _ _ _ (A i) (ST i))).
Qed.

End ORDER.
