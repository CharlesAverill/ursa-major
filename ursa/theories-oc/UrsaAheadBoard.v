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

End SYSTEM.
End ORDER.
