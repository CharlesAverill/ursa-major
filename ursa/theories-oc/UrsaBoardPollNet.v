(** * Ursa Major: units that run while the CPU polls, as netlists

    [UrsaBoardPoll.polling] is the board of ursa-hwgen -poll with state
    machines for the wrapper and the poller.  Here each unit has three
    netlists, all printed by Kôika's printer: the unit's, the wrapper's
    ([UrsaWrapper.wrap]) and the poller's ([UrsaPoller.poller_design]), with the wires
    of board.ml between them ([poll_net_cycle]).

    [poll_net_follows]: each step of this board is one of [polling].
    [ursa_board_polling_net]: the theorem [ursa_board_polling], for this board.

    The poller's netlist keeps a read of the status on the bus for some cycles
    ([grace]).  A read is over with the cycle that raises [s_rvalid].  If that is
    a read of the status and the answer is BUSY, the CPU reads again: this is the
    loop in the MMIO function (docs/polling.md), and a rule of the board. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CKLR Inject Extends Ext Eventsrel.
Require Import Op Registers RTL.
Require Import KIR KIRwf HWStub UrsaCompiler UrsaDevice UrsaSplitproof UrsaLayer2 UrsaLayer3.
Require Import RTLtoKIR RTLtoKIRproof UrsaCircuit UrsaUnit UrsaAdapter UrsaAdapterRef.
Require UrsaXtick.
Require Import UrsaKAsm UrsaKAsmProof UrsaBus UrsaBusAsm UrsaBusWhole UrsaLayout.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC.
Require Import UrsaCircuitsWhole UrsaBusPort UrsaBusNet UrsaPorts UrsaRuns UrsaClock UrsaTheorem UrsaMain UrsaDecode.
Require Import UrsaFrontOC UrsaBackOC UrsaSplitFastproof UrsaFastEnd.
Require Asm Asmrel Clight RTLtyping UrsaStubspecPro.
Require KoikaUnit.
Import KoikaUnit.
From Stdlib Require Import Classical ClassicalEpsilon.
Require Import UrsaNetlist UrsaWords.
Require Import UrsaBits UrsaFlat UrsaReqs UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaBoardFacts.
Require Import UrsaBoard UrsaBoardPoll UrsaOneReq UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaPoller UrsaBoardNet.
Import ListNotations.
Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

(** ** One unit *)

Section UNIT.

Variable hold: Z.
Variable kd: kdesign.
Variable single: bool.
Notation netdev := (netdev hold kd single).
Notation rvalid := (s_rvalid hold kd single).
Notation rdata := (s_rdata hold kd single).

(** The unit and its wrapper, and the poller. *)
Definition polldev : Type := (netdev * kenv poller_design)%type.

(** The wrapper's [s_arready], output 11. *)
Definition w_arready (x: outside) (w: netdev) (pm: Z -> Z) : bool :=
  let '(u, e, b) := w in on (out hold kd single (inputs_of kd x u b pm) e 11%nat).
(** The inputs of the poller. *)
Definition poll_pins (x: outside) (w: netdev) (pm: Z -> Z) : pins_in :=
  mkpins_in (x_arvalid x) (x_aridx x) (x_rready x) (rvalid w) (rdata w) (w_arready x w pm).
(** What the wrapper gets in place of the CPU's reads: outputs 0 to 2. *)
Definition via (o: nat -> Z) (x: outside) : outside :=
  mkout (x_arready x) (x_rgo x) (x_awready x) (x_wready x) (x_bgo x) (x_awvalid x) (x_wvalid x) (x_awidx x) (x_wdata x) (x_bready x)
    (on (o 0%nat)) (o 1%nat) (on (o 2%nat)).
Definition wrapper_gets (x: outside) (w: polldev) (pm: Z -> Z) : outside := via (poll_out (poll_pins x (fst w) pm) (snd w)) x.

(** A clock cycle of the three netlists. *)
Definition poll_net_cycle (x: outside) (w: polldev) (pm: Z -> Z) : polldev * (Z -> Z) :=
  let r := net_cycle hold kd single (wrapper_gets x w pm) (fst w) pm in
  ((fst r, poll_cycle (poll_pins x (fst w) pm) (snd w)), snd r).

(** The CPU's side: [s_arready], [s_rvalid], [s_rdata] are outputs 3 to 5.  The
    last two do not depend on the CPU's signals ([poll_shown]). *)
Definition c_accepts (x: outside) (w: polldev) (pm: Z -> Z) : bool := on (poll_out (poll_pins x (fst w) pm) (snd w) 3%nat).
Definition no_pins (w: polldev) : pins_in := mkpins_in false 0 false (rvalid (fst w)) (rdata (fst w)) false.
Definition c_valid (w: polldev) : bool := on (poll_out (no_pins w) (snd w) 4%nat).
Definition c_data (w: polldev) : Z := poll_out (no_pins w) (snd w) 5%nat.
(** A read of the status is taken in this cycle. *)
Definition status_read (x: outside) (w: polldev) (pm: Z -> Z) : bool := x_arvalid x && Z.eqb (x_aridx x) 1 && c_accepts x w pm.
Definition c_awready (x: outside) (w: polldev) (pm: Z -> Z) : bool := s_awready hold kd single (wrapper_gets x w pm) (fst w) pm.

Definition poll_net_reset (w: polldev) : Prop := net_reset hold kd single (fst w) /\ snd w = kreset poller_design.

(** *** The poller of [UrsaBoardPoll] in it *)

(** The poller's answer is in the wrapper's response registers. *)
Record poller_is (w: polldev) (p: poller) (g: pregs) (S: wsys kd) : Prop := {
  pi_holds: poll_holds g (snd w);
  pi_on: p_on p = g_on g;
  pi_link: p_on p = true -> p_full p = rvalid (fst w) /\ (p_full p = true -> p_val p = rdata (fst w));
  pi_free: g_on g = false -> c_waiting (s_c _ S) || c_reading (s_c _ S) = true -> g_av g = false
}.

(** The inputs in the terms of [UrsaBoardPoll]: the CPU's read counts if
    [g_reads]. *)
Definition poll_in_of (x: outside) (reads: bool) (f: front) : inputs :=
  mkinputs (x_arready x) (x_rgo x) (x_awready x) (x_wready x) (x_bgo x)
    (x_awvalid x && x_wvalid x && negb (f_bvalid f)) (x_awidx x) (x_wdata x) reads (x_aridx x).
End UNIT.

(** A read that no cycle takes is none. *)
Definition unread (i: inputs) : inputs :=
  mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) (i_wr i) (i_widx i) (i_wdata i) false (i_aridx i).
Lemma unread_step U uc vw stores hold reread i S: c_reading (s_c U S) = true -> step U uc vw stores hold reread (unread i) S = step U uc vw stores hold reread i S.
Proof. intros R. unfold step. f_equal. unfold cregs_next, accept. rewrite R. cbn [negb]. rewrite !andb_false_r. reflexivity. Qed.

(** ** A cycle is one of [UrsaBoardPoll] *)

Section CYCLE.

Variable hold: Z.
Variable kd: kdesign.
Variable single: bool.
Hypothesis OK: bus_ok kd = true.
Hypothesis ROK: reqs_ok kd = true.
Hypothesis NF: no_fpu kd = true.
Hypothesis WOK: wrap_ok (load_codes kd) (kd_stores kd) hold true true single = true.
Hypothesis SOK: single = true -> single_ok kd = true.

Variable x: outside.
Variable w: polldev hold kd single.
Variable S: wsys kd.
Variable f: front.
Variable p: poller.
Variable g: pregs.
Hypothesis FB: fits_bus x.
Hypothesis ST: stands hold kd single (fst w) S f.
Hypothesis PI: poller_is hold kd single w p g S.

Notation pm := (s_m _ S).
Notation q := (poll_pins hold kd single x (fst w) pm).
Notation x' := (wrapper_gets hold kd single x w pm).
Notation i := (poll_in_of x (g_reads q g) f).
Notation S' := (wcycle hold kd (in_of x' f) S).
Notation w' := (fst (poll_net_cycle hold kd single x w pm)).
Notation f' := (front_next (wr _ (in_of x' f) S) (c_reading (s_c _ S)) (pins_of kd x' (fst (fst (fst w)))) f).

Let CC := s_c _ S.

Lemma q_wrapper: q_rvalid q = f_rvalid f /\ q_rdata q = f_rdata f /\
  q_arready q = negb (f_rvalid f) && negb (c_reading CC) && negb (c_waiting CC).
Proof.
  destruct (shown_ok hold kd single _ _ _ ST) as (_ & A & B & _). split; [exact A|]. split; [exact B|].
  cbn [poll_pins q_arready]. destruct w as [[[u e] b] pe]. cbn [fst] in *. unfold w_arready.
  destruct (outputs_ok hold kd single OK ROK NF WOK SOK x u e b pm S f (fits_windows x FB) ST eq_refl) as [O _]. rewrite (O 11%nat) by lia. apply on_b2z.
Qed.

Lemma rdata_u64 n S0 f0: stands hold kd single n S0 f0 -> 0 <= f_rdata f0 < 2 ^ 64.
Proof.
  intros SD. destruct (shown_ok hold kd single _ _ _ SD) as (_ & _ & <- & _). exact (reg_range _ _ (rg R_rdata)).
Qed.

Lemma q_fits: 0 <= q_aridx q < 2 ^ 64 /\ 0 <= q_rdata q < 2 ^ 64.
Proof. split; [destruct FB as (_ & B & _); cbn; unfold window in B; lia|]. rewrite (proj1 (proj2 q_wrapper)). exact (rdata_u64 _ _ _ ST). Qed.

(** What the wrapper gets. *)
Lemma gets_ok: x' = via (fun j => nth j (g_out q g) 0) x.
Proof.
  destruct (poller_ok q g (snd w) (proj1 q_fits) (proj2 q_fits) (pi_holds _ _ _ _ _ _ _ PI)) as [_ O].
  unfold wrapper_gets, via. rewrite !O by lia. reflexivity.
Qed.

Lemma gets_fits: fits_bus x'.
Proof. rewrite gets_ok. destruct FB as (A & B & C). split; [exact A|]. split; [|exact C]. cbn. unfold c_aridx. destruct (g_on g); [unfold window; lia | exact B]. Qed.

(** What the CPU sees: [s_rvalid] and [s_rdata] before the cycle, and after. *)
Lemma shows n e g0 S0 f0 (SD: stands hold kd single n S0 f0): poll_holds g0 e ->
  c_valid hold kd single (n, e) = g_av g0 || (negb (g_on g0) && f_rvalid f0) /\
  c_data hold kd single (n, e) = (if g_av g0 && g_abusy g0 then 1 else f_rdata f0).
Proof.
  intros H. destruct (shown_ok hold kd single _ _ _ SD) as (_ & A & B & _). pose proof (rdata_u64 _ _ _ SD) as R. rewrite <- B in R.
  destruct (poller_ok (no_pins hold kd single (n, e)) g0 e ltac:(cbn; lia) R H) as [_ O].
  unfold c_valid, c_data. cbn [snd]. rewrite !O by lia. cbn [nth g_out]. rewrite on_b2z. unfold c_srvalid, c_srdata. cbn [no_pins q_rvalid q_rdata fst]. rewrite A, B. auto.
Qed.

Lemma accepts: c_accepts hold kd single x w pm = c_sarready q g.
Proof.
  destruct (poller_ok q g (snd w) (proj1 q_fits) (proj2 q_fits) (pi_holds _ _ _ _ _ _ _ PI)) as [_ O]. unfold c_accepts. rewrite O by lia. apply on_b2z.
Qed.

Lemma ready_is: p_ready p = g_ready q g.
Proof.
  destruct (shown_ok hold kd single _ _ _ ST) as (_ & A & B & _). destruct PI as [_ ON LK _]. destruct q_wrapper as (RV & RD & _). unfold p_ready, g_ready, g_busy. rewrite ON, RV, RD in *.
  destruct (g_on g); [|reflexivity]. destruct (LK eq_refl) as [F V]. rewrite F, A. destruct (f_rvalid f); [|reflexivity]. rewrite V, B by (rewrite F; exact A). reflexivity.
Qed.
Lemma polled_is: polled i = g_polled q g. Proof. reflexivity. Qed.

Lemma inner_is: inner p i = in_of x' f.
Proof.
  rewrite gets_ok. destruct (shown_ok hold kd single _ _ _ ST) as (_ & A & _). destruct PI as [_ ON LK _]. destruct q_wrapper as (RV & _). unfold inner, in_of, via. rewrite polled_is.
  cbn [i_arready i_rgo i_awready i_wready i_bgo i_wr i_widx i_wdata i_ar i_aridx poll_in_of x_arready x_rgo x_awready x_wready x_bgo x_awvalid x_wvalid x_awidx x_wdata x_arvalid x_aridx nth g_out].
  rewrite on_b2z, ON. unfold c_arvalid, c_aridx. destruct (g_on g) eqn:G; [rewrite (proj1 (LK ON)), A; reflexivity|]. f_equal.
  unfold g_polled, g_reads. rewrite G, RV. cbn [orb]. destruct (q_arvalid q), (g_av g), (g_status q), (f_rvalid f), (g_go q g), (q_arready q); reflexivity.
Qed.

Hypothesis ST': stands hold kd single (fst w') S' f'.

Theorem poller_next: poller_is hold kd single w' (p_next (c_reading CC) (bus_rd kd (fst (fst (fst w)))) i p) (g_next q g) S'.
Proof.
  destruct (shown_ok hold kd single _ _ _ ST) as (_ & A & B & _). destruct (shown_ok hold kd single _ _ _ ST') as (_ & A' & B' & _). pose proof ready_is as RY.
  destruct PI as [H ON LK FR]. destruct q_wrapper as (RV & RD & AY). pose proof (sd_free _ _ _ _ _ _ ST) as SF. fold CC in SF, FR.
  assert (RR: x_rready x' = c_rready q g) by (rewrite gets_ok; cbn [via x_rready nth g_out]; apply on_b2z).
  assert (AR: i_ar (in_of x' f) = c_arvalid q g && negb (f_rvalid f)) by (rewrite gets_ok; cbn [i_ar in_of via x_arvalid nth g_out]; rewrite on_b2z; reflexivity).
  constructor.
  - exact (proj1 (poller_ok q g (snd w) (proj1 q_fits) (proj2 q_fits) H)).
  - unfold p_next. rewrite polled_is, RY, ON. cbn [g_next g_on]. destruct (g_on g); [reflexivity|]. destruct (g_polled q g); [reflexivity | exact ON].
  - rewrite A', B'. cbn [front_next f_rvalid f_rdata pins_of p_rready p_bus]. fold CC. rewrite RR. unfold p_next. rewrite polled_is, RY, ON. unfold c_rready, g_busy. rewrite RD.
    destruct (g_on g) eqn:G; cbn [p_on p_full p_val].
    + intros _. destruct (LK ON) as [F V]. rewrite A, B in *. rewrite F. destruct (c_reading CC); [auto|]. cbn [orb]. destruct (f_rvalid f); [|split; [reflexivity | discriminate]].
      rewrite V by exact F. split; [reflexivity | intros _; reflexivity].
    + destruct (g_polled q g) eqn:P; cbn [p_on p_full p_val]; [intros _ | intros P1; congruence]. unfold g_polled, g_reads in P. rewrite !andb_true_iff in P. destruct P as ((_ & _ & _ & P) & Q1). rewrite G, Q1, RV, AY in P.
      cbn [orb negb] in P. rewrite !andb_true_iff, !negb_true_iff in P. destruct P as (P1 & (_ & P2) & _). rewrite P1, P2. split; [reflexivity | discriminate].
  - cbn [step wcycle s_c cregs_next c_waiting c_reading]. unfold accept. rewrite AR. fold CC. intros G' W. cbn [g_next g_on g_av] in *. unfold latch in W. fold CC in W.
    destruct (g_on g) eqn:G.
    + apply negb_false_iff, andb_prop in G'. destruct G' as [R1 _]. unfold g_ready in R1. rewrite G, RV in R1. apply andb_prop in R1 as [_ R1]. apply andb_prop in R1 as [R1 _]. rewrite R1 in W. cbn [negb andb] in W. rewrite andb_false_r in W. cbn [andb] in W.
      destruct (c_waiting CC) eqn:WW; [specialize (SF eq_refl); congruence|]. cbn [andb] in W. discriminate W.
    + unfold g_taken. rewrite G, andb_false_r. cbn [orb]. destruct (g_av g) eqn:V; [|reflexivity]. exfalso.
      destruct (c_waiting CC) eqn:WW; [specialize (FR eq_refl eq_refl); congruence|]. cbn [andb orb] in W. rewrite orb_false_r in W.
      unfold c_arvalid in W. rewrite G, V in W. cbn [orb negb andb] in W. rewrite andb_false_r in W. discriminate W.
Qed.

Notation rises := (c_valid hold kd single w' = true /\ c_valid hold kd single w = false).
Notation reads_busy := (status_read hold kd single x w pm = true /\ c_data hold kd single w' = 1).

(** The CPU gets an answer: from the poller, or from the wrapper to a read of
    another register. *)
Theorem poll_answer: rises -> ~ reads_busy ->
  (polled i = true /\ x_arvalid x = true /\ p_ready p = true /\ c_data hold kd single w' = p_answer p) \/
  (p_on p = false /\ polled i = false /\ c_reading CC = true /\ c_data hold kd single w' = bus_rd kd (fst (fst (fst w)))).
Proof.
  intros [V' V] NB. pose proof poller_next as PN. rewrite polled_is. destruct (shown_ok hold kd single _ _ _ ST) as (_ & A & B & _).
  pose proof (shows _ _ _ _ _ ST (pi_holds _ _ _ _ _ _ _ PI)) as [C _]. rewrite <- surjective_pairing, V in C. symmetry in C.
  pose proof (shows _ _ _ _ _ ST' (pi_holds _ _ _ _ _ _ _ PN)) as [C' D']. rewrite <- surjective_pairing in C', D'. rewrite V' in C'. symmetry in C'.
  apply orb_false_elim in C as [C1 C2]. pose proof ready_is as RY. destruct PI as [H ON LK FR]. destruct q_wrapper as (RV & RD & AY). pose proof (sd_free _ _ _ _ _ _ ST) as SF. fold CC in SF, FR.
  unfold status_read in NB. rewrite accepts, D' in NB. rewrite D'. unfold p_answer. rewrite RY.
  cbn [front_next f_rvalid f_rdata pins_of p_bus] in *. fold CC in C', D', NB |- *. cbn [g_next g_on g_av g_abusy] in *. rewrite C1 in *. cbn [andb] in *. rewrite orb_false_r in *.
  destruct (g_taken q g) eqn:T.
  - left. pose proof T as T1. unfold g_taken in T1. apply andb_prop in T1 as [T1 T2]. rewrite T1. pose proof T1 as T3. unfold g_polled in T3. apply andb_prop in T3 as [T3 T4]. unfold g_reads in T3. apply andb_prop in T3 as [T3 _].
    split; [reflexivity|]. split; [exact T3|]. cbn [andb] in *. destruct (g_ready q g) eqn:R; cbn [negb] in *.
    + split; [reflexivity|]. unfold g_ready in R. rewrite T2, RV in R. cbn [andb] in R. apply andb_prop in R as [R _]. destruct (c_reading CC); [rewrite orb_true_r in SF; specialize (SF eq_refl); congruence|].
      rewrite T2 in ON. destruct (LK ON) as [F W]. rewrite W, B by (rewrite F, A; exact R). reflexivity.
    + exfalso. apply NB. split; [|reflexivity]. unfold g_status in T4. unfold c_sarready, g_status. cbn [poll_pins q_arvalid q_aridx] in T3, T4. rewrite T3. cbn [poll_pins q_aridx]. rewrite T4. exact T.
  - right. cbn [orb andb] in C'. apply andb_prop in C' as [C1' C2']. apply negb_true_iff in C1'. destruct (g_on g) eqn:G.
    + apply negb_false_iff, andb_prop in C1'. destruct C1' as [_ P]. unfold g_taken in T. rewrite P, G in T. discriminate T.
    + cbn [negb andb] in C2. rewrite C2 in C2'. cbn [andb] in C2'. rewrite orb_false_r in C2'. rewrite C2'. rewrite C1'. auto.
Qed.

(** It gets none, or BUSY. *)
Theorem poll_no_answer: (rises -> reads_busy) -> (c_reading CC = true -> p_on p = true) /\ (polled i = true -> p_ready p = false).
Proof.
  intros N. pose proof poller_next as PN. rewrite polled_is. destruct (shown_ok hold kd single _ _ _ ST) as (_ & A & B & _).
  pose proof (shows _ _ _ _ _ ST (pi_holds _ _ _ _ _ _ _ PI)) as [C _]. rewrite <- surjective_pairing in C.
  pose proof (shows _ _ _ _ _ ST' (pi_holds _ _ _ _ _ _ _ PN)) as [C' D']. rewrite <- surjective_pairing in C', D'.
  pose proof ready_is as RY. destruct PI as [H ON LK FR]. destruct q_wrapper as (RV & RD & AY). pose proof (sd_free _ _ _ _ _ _ ST) as SF. fold CC in SF, FR.
  unfold status_read in N. rewrite accepts, C, C', D' in N. rewrite RY, ON.
  cbn [front_next f_rvalid f_rdata pins_of p_bus] in *. fold CC in N |- *. cbn [g_next g_on g_av g_abusy] in *. split.
  - intros R. destruct (g_on g) eqn:G; [reflexivity|]. exfalso. rewrite R, orb_true_r in *. specialize (SF eq_refl). specialize (FR eq_refl eq_refl). rewrite SF, FR in *.
    assert (P: g_polled q g = false). { unfold g_polled. destruct (g_status q) eqn:Q1; [|apply andb_false_r]. unfold g_reads. rewrite G, Q1, RV, AY. cbn [negb andb orb]. rewrite !andb_false_r. reflexivity. }
    assert (T: g_taken q g = false) by (unfold g_taken; rewrite P; reflexivity). rewrite P, T in N. destruct (N (conj eq_refl eq_refl)) as [N1 _].
    unfold c_sarready in N1. rewrite T, G, FR, AY in N1. unfold g_status in N1. cbn in N1. destruct (x_arvalid x), (Z.eqb (x_aridx x) 1); discriminate N1.
  - intros P. destruct (g_ready q g) eqn:R; [|reflexivity]. exfalso. pose proof R as R1. unfold g_ready in R1. rewrite !andb_true_iff in R1. destruct R1 as (G & R1 & R2). rewrite RV in R1.
    assert (T: g_taken q g = true) by (unfold g_taken; rewrite P, G; reflexivity). pose proof P as P1. unfold g_polled in P1. apply andb_prop in P1 as [P1 _]. unfold g_reads in P1. rewrite !andb_true_iff in P1. destruct P1 as (_ & P1 & _). apply negb_true_iff in P1.
    rewrite T, P, G, P1 in N. cbn [negb andb orb] in N. destruct (N (conj eq_refl eq_refl)) as [_ N2]. destruct (c_reading CC); [rewrite orb_true_r in SF; specialize (SF eq_refl); congruence|].
    unfold g_busy in R2. rewrite RD, N2 in R2. discriminate R2.
Qed.

End CYCLE.

(** ** The system *)

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation access := (access p1).
Notation asks := (asks asm p1).
Notation polldev kd := (polldev hold kd (single kd)).
Notation cycle kd := (poll_net_cycle hold kd (single kd)).
Notation valid kd := (c_valid hold kd (single kd)).
Notation data kd := (c_data hold kd (single kd)).
Notation awready kd := (c_awready hold kd (single kd)).
Notation status_read kd := (status_read hold kd (single kd)).

Definition pndev : Type := int -> { kd: kdesign & polldev kd }.
Definition pnupd (W: pndev) (u: int) (x: { kd: kdesign & polldev kd }) : pndev := fun v => if Int.eq_dec v u then x else W v.
Record pbstate : Type := mkpn { pn_cpu: cpu; pn_dev: pndev; pn_pm: Z -> Z; pn_own: option (memory_chunk * Z * Z) }.

(** The rules of [UrsaBoardNet.net_step]; but if a read of the status gets BUSY,
    the CPU reads again. *)
Inductive poll_net_step (a: prov) : label -> pbstate -> trace -> pbstate -> Prop :=
  | pn_prog s t s' W pm pm' o:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> image base (asm_mem (snd s')) pm' -> bytes pm' ->
      poll_net_step a Cpu (mkpn s W pm o) t (mkpn s' W pm' o)
  | pn_lib s q t r s' W pm pm' o:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      image base (asm_mem (snd s')) pm' -> bytes pm' ->
      poll_net_step a Cpu (mkpn s W pm o) t (mkpn s' W pm' o)
  | pn_cycle s W pm o u kd w x w' pm':
      is_unit designs u -> W u = existT _ kd w -> fits_bus x -> cycle kd x w pm = (w', pm') ->
      reads_if_asked asm p1 s u x -> awready kd x w pm = false ->
      (valid kd w' = true /\ valid kd w = false -> status_read kd x w pm = true /\ data kd w' = 1) ->
      poll_net_step a (Clock u) (mkpn s W pm o) E0
        (mkpn s (pnupd W u (existT _ kd w')) pm' (match net_posting hold kd (single kd) (fst w) with Some p => Some p | None => o end))
  | pn_answer s rs m m' s' W pm o u kd w x w' pm' kk b j bits:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> cycle kd x w pm = (w', pm') ->
      reads_if_asked asm p1 s u x -> awready kd x w pm = false ->
      valid kd w' = true /\ valid kd w = false -> ~ (status_read kd x w pm = true /\ data kd w' = 1) ->
      bits = data kd w' -> cpu_sees base a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
      poll_net_step a Cpu (mkpn s W pm o) E0 (mkpn s' (pnupd W u (existT _ kd w')) pm' None)
  | pn_write s rs m s' W pm o u kd w x w' pm' kk b j v:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      fits_bus x -> cycle kd x w pm = (w', pm') -> x_awidx x = Int.unsigned j -> encodes (penc base) v (x_wdata x) ->
      x_arvalid x = false -> awready kd x w pm = true ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      poll_net_step a Cpu (mkpn s W pm o) E0 (mkpn s' (pnupd W u (existT _ kd w')) pm' o).

(** The start: the CPU at [main], and all netlists after a reset. *)
Definition poll_net_init (b: pbstate) : Prop :=
  (exists q, start_asm (erased p1) q /\ Smallstep.initial_state L q (pn_cpu b)) /\ layout base (asm_mem (snd (pn_cpu b))) /\
  (forall u kd f, dunit_of designs u = Some (kd, f) -> exists w, pn_dev b u = existT _ kd w /\ poll_net_reset hold kd (single kd) w) /\
  image base (asm_mem (snd (pn_cpu b))) (pn_pm b) /\ bytes (pn_pm b) /\ pn_own b = None.
Definition poll_net_final (b: pbstate) (i: int) : Prop := exists r, finish_asm r i /\ Smallstep.final_state L (pn_cpu b) r.
Definition poll_net_placed (b b': pbstate) : Prop := placed base (asm_mem (snd (pn_cpu b))) (asm_mem (snd (pn_cpu b'))).

(** ** It is the board of [UrsaBoardPoll] *)

Hypothesis CK: checked designs hold single.
Notation cstate := (cstate asm).

(** The board without the pollers' netlists. *)
Definition strip (W: pndev) : ndev hold single := fun u => existT _ (projT1 (W u)) (fst (projT2 (W u))).
Lemma strip_upd W u kd w: strip (pnupd W u (existT _ kd w)) = nupd hold single (strip W) u (existT _ kd (fst w)).
Proof. apply FunctionalExtensionality.functional_extensionality. intros v. unfold strip, pnupd, nupd. destruct (Int.eq_dec v u); reflexivity. Qed.

Definition pollers (W: pndev) (Wb: bdev) (P: int -> poller) : Prop :=
  forall u kd g w wb, dunit_of designs u = Some (kd, g) -> W u = existT _ kd w -> Wb u = existT _ kd wb ->
    exists pg, poller_is hold kd (single kd) w (P u) pg (with_mem kd wb (fun _ => 0)).

Record prel (b: pbstate) (c: cstate) : Prop := {
  pr_cpu: c_cpu asm c = pn_cpu b; pr_pm: c_pm asm c = pn_pm b; pr_own: c_own asm c = pn_own b;
  pr_bytes: bytes (pn_pm b); pr_dev: same_dev designs hold single (strip (pn_dev b)) (c_dev asm c) (pn_pm b);
  pr_poll: pollers (pn_dev b) (c_dev asm c) (c_poll asm c)
}.

(** A cycle of the netlists of [u], in the terms of [UrsaBoardPoll]: with the
    inputs [i]. *)
Lemma poll_one W Wb P pm u kd w x w' pm': same_dev designs hold single (strip W) Wb pm -> pollers W Wb P -> is_unit designs u -> W u = existT _ kd w ->
  fits_bus x -> cycle kd x w pm = (w', pm') ->
  exists wb i, Wb u = existT _ kd wb /\ let S := with_mem kd wb pm in let p := P u in let S' := wcycle hold kd (inner p i) S in
    let rd := c_reading (snd (fst wb)) in
    (window (i_widx i) /\ window (i_aridx i) /\ i_widx i = x_awidx x /\ i_wdata i = x_wdata x /\ i_aridx i = x_aridx x /\ (i_ar i = true -> x_arvalid x = true)) /\
    (s_m _ S' = pm' /\ bytes pm' /\ same_dev designs hold single (strip (pnupd W u (existT _ kd w'))) (bupd Wb u (existT _ kd (parts_of kd S'))) pm' /\
     pollers (pnupd W u (existT _ kd w')) (bupd Wb u (existT _ kd (parts_of kd S'))) (qupd P u (p_next rd (shown kd wb) i p))) /\
    net_posting hold kd (single kd) (fst w) = posting kd S /\ awready kd x w pm = wr _ (inner p i) S /\
    ((s_bvalid hold kd (single kd) (fst w) = false -> i_wr i = x_awvalid x && x_wvalid x) /\
     s_bvalid hold kd (single kd) (fst w') = awready kd x w pm || (s_bvalid hold kd (single kd) (fst w) && negb (x_bready x))) /\ plat (existT _ kd (fst (fst (fst wb)))) = Some (shown kd wb) /\
    (valid kd w' = true /\ valid kd w = false -> ~ (status_read kd x w pm = true /\ data kd w' = 1) ->
       (polled i = true /\ x_arvalid x = true /\ p_ready p = true /\ data kd w' = p_answer p) \/
       (p_on p = false /\ polled i = false /\ rd = true /\ data kd w' = shown kd wb)) /\
    ((valid kd w' = true /\ valid kd w = false -> status_read kd x w pm = true /\ data kd w' = 1) ->
       (rd = true -> p_on p = true) /\ (polled i = true -> p_ready p = false)).
Proof.
  intros D PO IU WU FB NC. assert (SU: strip W u = existT _ kd (fst w)) by (unfold strip; rewrite WU; reflexivity). pose proof (f_equal fst NC) as N1. pose proof (f_equal snd NC) as N2. cbn [fst snd] in N1, N2.
  destruct (dev_of designs hold single _ _ _ _ _ _ D IU SU) as ((g0 & IN) & wb & f & EB & ST). destruct (CK _ _ IN) as ((OK & RQ & NF) & WK & SK).
  destruct IU as [[kd1 g1] DU]. assert (kd1 = kd) as ->. { destruct (D u kd1 g1 DU) as (w1 & _ & _ & A & _). rewrite SU in A. pose proof (f_equal (@projT1 _ _) A) as K. symmetry. exact K. }
  destruct (PO u kd g1 w wb DU WU EB) as (g & PI0). set (S := with_mem kd wb pm) in *.
  assert (PI: poller_is hold kd (single kd) w (P u) g S) by (destruct PI0; constructor; assumption). clear PI0.
  set (x' := wrapper_gets hold kd (single kd) x w pm).
  destruct (net_cycle hold kd (single kd) x' (fst w) pm) as [n' pm2] eqn:NC2.
  assert (E2: fst w' = n' /\ pm' = pm2) by (rewrite <- N1, <- N2; unfold poll_net_cycle; fold x'; rewrite NC2; auto). destruct E2 as [E2 ->].
  pose proof (gets_fits hold kd (single kd) OK RQ NF WK SK x w S f (P u) g FB ST PI) as FB'. change (s_m _ S) with pm in FB'. fold x' in FB'.
  destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D (ex_intro _ _ DU) SU FB' NC2) as (wb1 & f1 & EB1 & M & BY & D' & PG & AW & _ & BV & _ & BV1 & _ & US & ST1 & ST').
  rewrite EB in EB1. apply Eqdep.EqdepTheory.inj_pair2 in EB1. subst wb1. fold S in M, D', PG, AW, US, ST1, ST', BV1. rewrite <- E2 in ST', D', BV1. rewrite <- N1 in ST'.
  pose proof (inner_is hold kd (single kd) OK RQ NF WK SK x w S f1 (P u) g FB ST1 PI) as II. change (s_m _ S) with pm in II. fold x' in II.
  pose proof (poller_next hold kd (single kd) OK RQ NF WK SK x w S f1 (P u) g FB ST1 PI ST') as PN.
  pose proof (poll_answer hold kd (single kd) OK RQ NF WK SK x w S f1 (P u) g FB ST1 PI ST') as PA.
  pose proof (poll_no_answer hold kd (single kd) OK RQ NF WK SK x w S f1 (P u) g FB ST1 PI ST') as PNA.
  change (s_m _ S) with pm in PN, PA, PNA. rewrite N1 in PN, PA, PNA. fold x' in PN.
  assert (PL: plat (existT _ kd (fst (fst (fst wb)))) = Some (bus_rd kd (fst (fst (fst w))))) by (change (fst (fst (fst wb))) with (s_u _ S); rewrite US; apply rd_plat).
  assert (SH: shown kd wb = bus_rd kd (fst (fst (fst w)))) by (unfold shown; rewrite PL; reflexivity).
  exists wb, (poll_in_of x (g_reads (poll_pins hold kd (single kd) x (fst w) pm) g) f1). split; [exact EB|]. cbv zeta. fold S. rewrite II, SH.
  split; [destruct FB as (A & B & _); repeat split; try apply A; try apply B; try reflexivity; unfold g_reads; intros R; exact (proj1 (andb_prop _ _ R))|].
  split; [split; [exact M|]; split; [exact BY|]; split; [rewrite strip_upd; exact D'|]|].
  { intros v kd2 g2 w2 wb2 DV E3 E4. unfold pnupd, bupd, qupd in *. destruct (Int.eq_dec v u) as [->|N]; [|exact (PO v kd2 g2 w2 wb2 DV E3 E4)].
    rewrite DU in DV. injection DV as <- <-. apply Eqdep.EqdepTheory.inj_pair2 in E3, E4. subst w2 wb2. eexists. destruct PN as [A B C E]. constructor; [exact A | exact B | exact C | exact E]. }
  split; [exact PG|]. split; [exact AW|]. split; [split; [intros B; cbn [i_wr poll_in_of]; rewrite <- BV, B; apply andb_true_r | rewrite BV1, <- BV, <- AW; reflexivity]|]. split; [exact PL|]. split; [exact PA | exact PNA].
Qed.

Theorem poll_net_follows a l b t b' c: prel b c -> poll_net_step a l b t b' ->
  exists c', cstep base designs asm lib p1 hold a l c t c' /\ prel b' c'.
Proof.
  intros [EC EP EO BY D PO] ST. destruct c as [cs Wb P cpm co]. cbn [c_cpu c_dev c_pm c_own c_poll] in *. subst cs cpm co.
  inversion ST as [s t0 s' W pm pm' o S1 IM BY'|s q t0 r s' W pm pm' o A N E F IM BY'|s W pm o u kd w x w' pm' IU WU FB NC RA AW NA|s rs m m' s' W pm o u kd w x w' pm' kk bb j bits ASK IU WU FB NC RA AW RI NB EB SE AF|s rs m s' W pm o u kd w x w' pm' kk bb j v AT FS PC ARG IU WU FB NC XI EN XA AW AF]; subst; cbn [pn_cpu pn_dev pn_pm pn_own] in *.
  - eexists. split; [apply c_prog; eassumption|]. constructor; try reflexivity; [exact BY' | exact (same_mem designs hold single _ _ _ _ D BY') | exact PO].
  - eexists. split; [eapply c_lib; eassumption|]. constructor; try reflexivity; [exact BY' | exact (same_mem designs hold single _ _ _ _ D BY') | exact PO].
  - destruct (poll_one _ _ _ _ _ _ _ _ _ _ D PO IU WU FB NC) as (wb & i & EB & (I1 & I2 & I3 & I4 & I5 & I6) & (M & BY' & D' & PO') & PG & W0 & _ & _ & _ & CY). cbv zeta in *.
    destruct (CY NA) as [C1 C2]. rewrite AW in W0. symmetry in W0.
    assert (BC: by_cpu asm p1 s u (unwrite i)) by (intros A; cbn [i_aridx unwrite]; rewrite I5; apply RA, I6, A).
    pose proof (c_cycle base designs asm lib p1 hold a s Wb P pm o u kd wb (unwrite i) IU EB (conj I1 (conj I2 eq_refl)) BC C1 C2) as B.
    cbv zeta in B. change (inner (P u) (unwrite i)) with (unwrite (inner (P u) i)) in B. rewrite (unwrite_cycle hold kd _ _ W0), M, <- PG in B.
    eexists. split; [exact B|]. constructor; try reflexivity; assumption.
  - destruct (poll_one _ _ _ _ _ _ _ _ _ _ D PO IU WU FB NC) as (wb & i & EB & (I1 & I2 & I3 & I4 & I5 & I6) & (M & BY' & D' & PO') & PG & W0 & _ & PL & TK & _). cbv zeta in *.
    rewrite AW in W0. symmetry in W0. destruct (TK RI NB) as [(PI & XA & RY & DT)|(OF & PI & RD & DT)]; rewrite DT in *.
    + destruct (RA XA) as (rs1 & m1 & kk1 & bb1 & j1 & ASK1 & _ & XJ). destruct (asks_same asm p1 _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK1) as (_ & _ & _ & ->).
      pose proof (c_take base designs asm lib p1 hold a s rs m m' s' Wb P pm o u kd wb (unwrite i) kk bb j ASK IU EB (conj I1 (conj I2 eq_refl)) PI (eq_trans I5 XJ) RY SE AF) as B.
      cbv zeta in B. change (inner (P u) (unwrite i)) with (unwrite (inner (P u) i)) in B. rewrite (unwrite_cycle hold kd _ _ W0), M in B.
      eexists. split; [exact B|]. constructor; try reflexivity; assumption.
    + pose proof (c_answer base designs asm lib p1 hold a s rs m m' s' Wb P pm o u kd wb (unread (unwrite i)) kk bb j _ ASK IU EB (conj I1 (conj I2 eq_refl)) eq_refl OF RD PL SE AF) as B.
      cbv zeta in B. assert (IE: inner (P u) (unread (unwrite i)) = unread (unwrite (inner (P u) i))) by (unfold inner; rewrite OF; reflexivity). rewrite IE in B. unfold wcycle in B. rewrite (unread_step _ _ _ _ _ _ _ (with_mem kd wb pm) RD) in B.
      fold (wcycle hold kd (unwrite (inner (P u) i)) (with_mem kd wb pm)) in B. rewrite (unwrite_cycle hold kd _ _ W0), M in B. rewrite RD in PO'.
      rewrite (next_off true (shown kd wb) (unread (unwrite i)) (P u) OF eq_refl) in B. rewrite (next_off true (shown kd wb) i (P u) OF PI) in PO'.
      eexists. split; [exact B|]. constructor; try reflexivity; assumption.
  - destruct (poll_one _ _ _ _ _ _ _ _ _ _ D PO IU WU FB NC) as (wb & i & EB & (I1 & I2 & I3 & I4 & I5 & I6) & (M & BY' & D' & PO') & PG & W0 & _). cbv zeta in *.
    rewrite AW in W0. symmetry in W0. unfold wr in W0. apply andb_prop in W0 as [W1 W2]. apply isst_iff in W2.
    assert (IA: i_ar i = false) by (destruct (i_ar i); [rewrite (I6 eq_refl) in XA; discriminate | reflexivity]). rewrite <- I4 in EN. rewrite I3, XI in I1.
    pose proof (c_write base designs asm lib p1 hold a s rs m s' Wb P pm o u kd wb i kk bb j v AT FS PC ARG IU EB I1 I2 W1 (eq_trans I3 XI) IA W2 EN AF) as B.
    cbv zeta in B. rewrite M in B. eexists. split; [exact B|]. constructor; try reflexivity; assumption.
Qed.

Lemma poll_init_rel b: poll_net_init b -> exists c, cinit base designs asm p1 c /\ prel b c.
Proof.
  intros (Q & LA & D & IM & BY & OW).
  destruct (init_rel base designs asm p1 hold single (mkn asm hold single (pn_cpu b) (strip (pn_dev b)) (pn_pm b) (pn_own b))) as (c & IC & [E1 E2 E3 E4 E5]).
  { split; [exact Q|]. split; [exact LA|]. split; [|auto]. intros u kd f DU. destruct (D u kd f DU) as (w & E & R & _). exists (fst w). split; [cbn [n_dev]; unfold strip; rewrite E; reflexivity | exact R]. }
  destruct c as [cs Wb cpm co]. cbn [b_cpu b_dev b_pm b_own n_cpu n_dev n_pm n_own] in *. subst cs cpm co.
  exists (mkc asm (pn_cpu b) Wb (fun _ => mkp false false 0) (pn_pm b) (pn_own b)). split; [split; [exact IC | reflexivity]|].
  constructor; try reflexivity; try assumption. cbn [c_poll c_dev]. intros u kd g w wb DU E EB. destruct (D u kd g DU) as (w1 & E1' & _ & R2). rewrite E in E1'. apply Eqdep.EqdepTheory.inj_pair2 in E1'. subst w1.
  exists pregs0. constructor; [rewrite R2; exact poll_reset | reflexivity | discriminate | reflexivity].
Qed.

(** Every start of [board] is one of this board. *)
Theorem poll_net_starts c: binit base designs asm p1 c -> exists b, poll_net_init b /\ pn_cpu b = b_cpu asm c /\ pn_pm b = b_pm asm c.
Proof.
  intros I. destruct (net_starts base designs asm p1 hold single c I) as (b & (Q & LA & D & IM & BY & OW) & E1 & E2).
  exists (mkpn (n_cpu _ _ _ b) (fun u => existT _ (projT1 (n_dev _ _ _ b u)) (projT2 (n_dev _ _ _ b u), kreset poller_design)) (n_pm _ _ _ b) None).
  split; [|auto]. split; [exact Q|]. split; [exact LA|]. split; [|auto]. intros u kd g DU. destruct (D u kd g DU) as (w & E & R). exists (w, kreset poller_design). cbn [pn_dev]. rewrite E. split; [reflexivity | split; [exact R | reflexivity]].
Qed.

(** *** Its runs *)

Inductive pnhist : Type :=
  | PStart (b: pbstate)
  | PThen (h: pnhist) (l: label) (t: trace) (b: pbstate).
Definition pnow (h: pnhist) : pbstate := match h with PStart b => b | PThen _ _ _ b => b end.

(* its induction scheme is not needed, and Rocq takes minutes to make it *)
Unset Elimination Schemes.
Inductive pnhstep (pi: pnhist -> prov) : pnhist -> trace -> pnhist -> Prop :=
  | pnhstep_intro h l t b: poll_net_step (pi h) l (pnow h) t b -> poll_net_placed (pnow h) b -> pnhstep pi h t (PThen h l t b).
Set Elimination Schemes.

Definition poll_net_board (pi: pnhist -> prov) : Closed.semantics :=
  {| Closed.state := pnhist;
     Closed.genvtype := unit;
     Closed.step _ := pnhstep pi;
     Closed.initial_state h := exists b, h = PStart b /\ poll_net_init b;
     Closed.final_state h i := poll_net_final (pnow h) i;
     Closed.globalenv := tt;
     Closed.symbolenv := Genv.symboltbl (erased p1) |}.

Section SHADOW.
Variable pi: cstrategy asm.
Notation B := (polling base designs asm lib p1 hold pi).

(** The same step, with its label. *)
Definition next_poll (l: label) (t: trace) (w w': chist asm) : Prop :=
  exists c, cstep base designs asm lib p1 hold (pi w) l (cnow asm w) t c /\ cplaced base asm (cnow asm w) c /\ w' = CThen asm w l t c.

Fixpoint poll_behind (h: pnhist) : option (chist asm) :=
  match h with
  | PStart b => choose (fun w => Closed.initial_state B w /\ prel b (cnow asm w))
  | PThen h l t b => match poll_behind h with
      | Some w => choose (fun w' => next_poll l t w w' /\ prel b (cnow asm w'))
      | None => None
      end
  end.
Definition on_poll_nets : pnhist -> prov := fun h => match poll_behind h with Some w => pi w | None => None end.

Lemma poll_behind_start b: poll_net_init b -> exists w, poll_behind (PStart b) = Some w /\ Closed.initial_state B w /\ prel b (cnow asm w).
Proof. intros I. destruct (poll_init_rel b I) as (c & IC & RC). apply choose_some. exists (CStart asm c). split; [exists c; auto | exact RC]. Qed.

Lemma poll_behind_next h w l t b: poll_behind h = Some w -> prel (pnow h) (cnow asm w) -> poll_net_step (on_poll_nets h) l (pnow h) t b -> poll_net_placed (pnow h) b ->
  exists w', poll_behind (PThen h l t b) = Some w' /\ next_poll l t w w' /\ prel b (cnow asm w').
Proof.
  intros BH R S PL. unfold on_poll_nets in S. rewrite BH in S. destruct (poll_net_follows _ _ _ _ _ _ R S) as (c & BS & R').
  cbn [poll_behind]. rewrite BH. apply choose_some. exists (CThen asm w l t c). split; [|exact R']. exists c. split; [exact BS|]. split; [|reflexivity].
  unfold cplaced, c_mem. rewrite (pr_cpu _ _ R), (pr_cpu _ _ R'). exact PL.
Qed.

Lemma next_poll_step l t w w': next_poll l t w w' -> Closed.step B tt w t w'.
Proof. intros (c & A & P & ->). constructor; assumption. Qed.

Theorem poll_net_run h0 t h: Closed.initial_state (poll_net_board on_poll_nets) h0 -> star (Closed.step (poll_net_board on_poll_nets)) tt h0 t h ->
  exists w0 w, Closed.initial_state B w0 /\ star (Closed.step B) tt w0 t w /\ poll_behind h = Some w /\ prel (pnow h) (cnow asm w).
Proof.
  intros (b & -> & I) ST. destruct (poll_behind_start b I) as (w0 & C0 & I0 & R). exists w0.
  cut (exists w, star (Closed.step B) tt w0 t w /\ poll_behind h = Some w /\ prel (pnow h) (cnow asm w)); [intros (w & X); exists w; auto|].
  change b with (pnow (PStart b)) in R. clear I0 I. revert ST C0 R. generalize (PStart b). intros h1 ST. revert w0.
  induction ST as [h2|h2 t1 h3 t2 h4 t3 S1 _ IH ->]; intros w0 C0 R; [exists w0; split; [apply star_refl | auto]|].
  cbn in S1. inversion S1 as [h' l t' b' S2 PL]; subst. destruct (poll_behind_next _ _ _ _ _ C0 R S2 PL) as (w1 & C1 & S3 & R1).
  destruct (IH w1 C1 R1) as (w & S4 & X4). exists w. split; [eapply star_step; [exact (next_poll_step _ _ _ _ S3) | exact S4 | reflexivity] | exact X4].
Qed.
End SHADOW.

(** *** Nothing holds it up *)

Lemma poll_net_clocks_label a n b c u kd w x: facts base designs asm lib p1 a n -> UrsaBoardPoll.crel base designs asm p1 n c -> prel b c ->
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  is_unit designs u -> pn_dev b u = existT _ kd w -> fits_bus x -> reads_if_asked asm p1 (pn_cpu b) u x -> awready kd x w (pn_pm b) = false ->
  exists l b', poll_net_step a l b E0 b' /\ pn_dev b' u = existT _ kd (fst (cycle kd x w (pn_pm b))) /\ pn_pm b' = snd (cycle kd x w (pn_pm b)) /\
    poll_net_placed b b' /\
    (l = Clock u /\ pn_cpu b' = pn_cpu b \/ l = Cpu /\ exists rs m kk bb j, asks (pn_cpu b) rs m kk bb u j).
Proof.
  intros FA CR [EC EP EO BY D PO] RW IU WU FB RA AW. destruct b as [s W pm o]. cbn [pn_cpu pn_dev pn_pm pn_own] in *. destruct (cycle kd x w pm) as [w' pm'] eqn:NC. cbn [fst snd].
  destruct (poll_one _ _ _ _ _ _ _ _ _ _ D PO IU WU FB NC) as (wb & i & EB & _ & _ & _ & _ & _ & PL & TK & _). cbv zeta in *.
  assert (UP: forall y, pnupd W u y u = y) by (intros y; unfold pnupd; destruct (Int.eq_dec u u); congruence).
  assert (SP: forall rs m m' q s', Smallstep.at_external L s (rs, m) -> cpu_sees base a o m m' -> Smallstep.after_external L s (q, m') s' -> placed base (asm_mem (snd s)) (asm_mem (snd s'))).
  { intros rs m m' q s' AT SE AF. destruct (ext_mem asm p1 _ _ _ _ AT AF) as [E1 E2]. cbn [asm_mem snd] in *. rewrite E1, E2. exact (sees_placed base _ _ _ _ SE). }
  destruct (classic (valid kd w' = true /\ valid kd w = false -> status_read kd x w pm = true /\ data kd w' = 1)) as [NA|A].
  - eexists _, _. split; [eapply pn_cycle; eauto|]. cbn [pn_dev pn_pm pn_cpu]. rewrite UP. split; [reflexivity|]. split; [reflexivity|]. split; [apply placed_refl | auto].
  - apply imply_to_and in A as [RI NB]. destruct (TK RI NB) as [(_ & _ & RY & DT)|(OF & _ & RD & DT)].
    + destruct (poll_takes base designs asm lib p1 RW a n c u kd wb FA CR IU EB RY) as (rs & m & kk & bb & j & m' & s' & ASK & _ & SE & AF). rewrite EC, EO in *. rewrite <- DT in AF.
      eexists _, _. split; [eapply pn_answer; eauto|]. cbn [pn_dev pn_pm pn_cpu]. rewrite UP. split; [reflexivity|]. split; [reflexivity|]. split; [exact (SP _ _ _ _ _ (proj1 ASK) SE AF) | right; eauto 8].
    + destruct (poll_answers base designs asm lib p1 RW a n c u kd wb FA CR IU EB OF RD) as (rs & m & kk & bb & j & bits & m' & s' & ASK & PL1 & SE & AF). rewrite EC, EO in *. rewrite PL in PL1. injection PL1 as <-. rewrite <- DT in AF.
      eexists _, _. split; [eapply pn_answer; eauto|]. cbn [pn_dev pn_pm pn_cpu]. rewrite UP. split; [reflexivity|]. split; [reflexivity|]. split; [exact (SP _ _ _ _ _ (proj1 ASK) SE AF) | right; eauto 8].
Qed.

Lemma poll_net_clocks a n b c u kd w x: facts base designs asm lib p1 a n -> UrsaBoardPoll.crel base designs asm p1 n c -> prel b c ->
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  is_unit designs u -> pn_dev b u = existT _ kd w -> fits_bus x -> reads_if_asked asm p1 (pn_cpu b) u x -> awready kd x w (pn_pm b) = false ->
  exists l b', poll_net_step a l b E0 b' /\ pn_dev b' u = existT _ kd (fst (cycle kd x w (pn_pm b))) /\ pn_pm b' = snd (cycle kd x w (pn_pm b)).
Proof.
  intros FA CR R RW IU WU FB RA AW. destruct (poll_net_clocks_label a n b c u kd w x FA CR R RW IU WU FB RA AW) as (l & b' & A & B & C & _). eauto.
Qed.

(** The CPU can take its next step, or waits. *)
Lemma poll_net_cpu a n b c: facts base designs asm lib p1 a n -> UrsaBoardPoll.crel base designs asm p1 n c -> prel b c ->
  (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  (forall q u j v, Smallstep.at_external L (pn_cpu b) q -> access q u j (Some v) -> window (Int.unsigned j)) ->
  (exists i, poll_net_final b i) \/ (exists t b', poll_net_step a Cpu b t b' /\ poll_net_placed b b') \/
  (exists rs m kk bb u j, asks (pn_cpu b) rs m kk bb u j /\ is_unit designs u) \/
  (exists q u j v kd w, Smallstep.at_external L (pn_cpu b) q /\ access q u j (Some v) /\ is_unit designs u /\
     pn_dev b u = existT _ kd w /\ s_bvalid hold kd (single kd) (fst w) = true) \/
  no_space base designs false asm lib p1 a n.
Proof.
  intros FA CR [EC EP EO BY D PO] RW WIN. destruct b as [s W pm o], c as [cs Wb P cpm co]. cbn [pn_cpu pn_dev pn_pm pn_own c_cpu c_dev c_pm c_own c_poll] in *. subst cs cpm co.
  destruct (poll_cpu base designs asm lib p1 hold RW a n _ FA CR WIN) as [F|[(t & c' & ST & PL)|[A|N]]]; [left; exact F | | right; right; left; exact A | auto 6].
  right. unfold poll_net_placed. unfold cplaced, c_mem in PL. cbn [c_cpu pn_cpu] in *.
  inversion ST as [s1 t0 s' W1 P1 pm1 pm' o1 S1 IM BY'|s1 q t0 r s' W1 P1 pm1 pm' o1 A N E F IM BY'| |s1 rs m m' s' W1 P1 pm1 o1 u kd wb i kk bb j ASK IU|s1 rs m m' s' W1 P1 pm1 o1 u kd wb i kk bb j bits ASK IU|s1 rs m s' W1 P1 pm1 o1 u kd wb i kk bb j v AT FS PC ARG IU WU WN WX IW IX IA FI EN AF]; subst; cbn [c_cpu] in PL.
  - left. eexists _, _. split; [apply pn_prog; eassumption | exact PL].
  - left. eexists _, _. split; [eapply pn_lib; eassumption | exact PL].
  - right. left. exists rs, m, kk, bb, u, j. auto.
  - right. left. exists rs, m, kk, bb, u, j. auto.
  - pose proof IU as [[kd1 g] DU]. destruct (D u kd1 g DU) as (n1 & wb1 & f & EW & EB & SD). rewrite WU in EB. pose proof (f_equal (@projT1 _ _) EB) as K. cbn [projT1] in K. subst kd1.
    destruct (W u) as [kd2 w] eqn:EW2. unfold strip in EW. rewrite EW2 in EW. cbn [projT1 projT2] in EW. pose proof (f_equal (@projT1 _ _) EW) as K. cbn [projT1] in K. subst kd2.
    destruct (s_bvalid hold kd (single kd) (fst w)) eqn:BV.
    + right. right. left. exists (rs, m), u, j, v, kd, w. split; [exact AT|]. split; [|auto]. exact (access_write p1 _ _ _ _ _ _ _ FS PC ARG).
    + left. set (x := mkout false false false false false true true (Int.unsigned j) (mask 64 (i_wdata i)) false false 0 false).
      assert (FB: fits_bus x). { split; [exact WN|]. split; [split; reflexivity || lia|]. exact (mask_fit 64 _). }
      destruct (cycle kd x w pm) as [w' pm'] eqn:NC. destruct (poll_one _ _ _ _ _ _ _ _ _ _ D PO IU EW2 FB NC) as (wb2 & i2 & EB2 & _ & _ & _ & AW & (IW2 & _) & _). cbv zeta in AW.
      rewrite WU in EB2. apply Eqdep.EqdepTheory.inj_pair2 in EB2. subst wb2.
      eexists _, _. split; [eapply pn_write with (x := x); try eassumption; try reflexivity|exact PL].
      * apply enc_mask. exact EN.
      * rewrite AW. unfold wr. change (i_wr (inner (P u) i2)) with (i_wr i2). rewrite (IW2 BV). cbn [andb x_awvalid x_wvalid x]. apply isst_iff. exact FI.
Qed.
End BOARD.

(** ** The theorem *)

(** What one can say of a run, after events [t], at [h]: [faithful_net], for
    this board. *)
Record faithful_poll_net (src: Closed.semantics) base designs asm lib p1 hold (single: kdesign -> bool) (pi: pnhist asm hold single -> prov) (t: trace) (h: pnhist asm hold single) : Prop := {
  (** the events so far are the source's *)
  gn_events: exists beh, program_behaves src beh /\ behavior_prefix t beh;
  (** if the program has ended, the source ends so *)
  gn_end: forall r, poll_net_final asm p1 hold single (pnow _ _ _ h) r -> program_behaves src (Terminates t r);
  (** if not, the CPU can go on; or is at a read of a unit's register; or
      waits for a wrapper to take back [s_bvalid], from its last write; or needs
      a block of memory for which there is no room *)
  gn_cpu: (forall q u j v, Smallstep.at_external (Asm.semantics asm (Genv.symboltbl (erased p1))) (pn_cpu _ _ _ (pnow _ _ _ h)) q ->
             access p1 q u j (Some v) -> window (Int.unsigned j)) ->
    (exists i, poll_net_final asm p1 hold single (pnow _ _ _ h) i) \/
    (exists t' b', poll_net_step base designs asm lib p1 hold single (pi h) Cpu (pnow _ _ _ h) t' b' /\ poll_net_placed base asm hold single (pnow _ _ _ h) b') \/
    (exists rs m kk bb u j, asks asm p1 (pn_cpu _ _ _ (pnow _ _ _ h)) rs m kk bb u j /\ is_unit designs u) \/
    (exists q u j v kd w, Smallstep.at_external (Asm.semantics asm (Genv.symboltbl (erased p1))) (pn_cpu _ _ _ (pnow _ _ _ h)) q /\
       access p1 q u j (Some v) /\ is_unit designs u /\ pn_dev _ _ _ (pnow _ _ _ h) u = existT _ kd w /\ s_bvalid hold kd (single kd) (fst w) = true) \/
    exists a n, fst n = pn_cpu _ _ _ (pnow _ _ _ h) /\ no_space base designs false asm lib p1 a n;
  (** each unit can always have its next clock cycle, whatever the memory's bus
      does, and whether the CPU reads or not: the one that the netlists compute *)
  gn_clock: forall u kd w x, is_unit designs u -> pn_dev _ _ _ (pnow _ _ _ h) u = existT _ kd w -> fits_bus x ->
    reads_if_asked asm p1 (pn_cpu _ _ _ (pnow _ _ _ h)) u x -> c_awready hold kd (single kd) x w (pn_pm _ _ _ (pnow _ _ _ h)) = false ->
    let r := poll_net_cycle hold kd (single kd) x w (pn_pm _ _ _ (pnow _ _ _ h)) in
    exists l b', poll_net_step base designs asm lib p1 hold single (pi h) l (pnow _ _ _ h) E0 b' /\ pn_dev _ _ _ b' u = existT _ kd (fst r) /\ pn_pm _ _ _ b' = snd r;
  (** [s_bvalid] goes down when the CPU takes the response *)
  gn_response: forall u kd w x, is_unit designs u -> pn_dev _ _ _ (pnow _ _ _ h) u = existT _ kd w -> fits_bus x ->
    c_awready hold kd (single kd) x w (pn_pm _ _ _ (pnow _ _ _ h)) = false -> x_bready x = true ->
    s_bvalid hold kd (single kd) (fst (fst (poll_net_cycle hold kd (single kd) x w (pn_pm _ _ _ (pnow _ _ _ h))))) = false;
  (** when no store of a unit is on its way, the flat memory holds the CPU's *)
  gn_memory: pn_own _ _ _ (pnow _ _ _ h) = None -> image base (asm_mem (snd (pn_cpu _ _ _ (pnow _ _ _ h)))) (pn_pm _ _ _ (pnow _ _ _ h))
}.

(** If each finite run of [polling] is so, each run of the netlists is. *)
Lemma poll_net_faithful src base designs asm lib p1 hold (single: kdesign -> bool) (pi: cstrategy asm): checked designs hold single ->
  (forall h0 t h, Closed.initial_state (polling base designs asm lib p1 hold pi) h0 -> star (Closed.step (polling base designs asm lib p1 hold pi)) tt h0 t h ->
     faithful_polling src base designs asm lib p1 hold pi t h /\ polling_backed base designs asm lib p1 pi h) ->
  let pn := on_poll_nets base designs asm lib p1 hold single pi in
  forall h0 t h, Closed.initial_state (poll_net_board base designs asm lib p1 hold single pn) h0 -> star (Closed.step (poll_net_board base designs asm lib p1 hold single pn)) tt h0 t h ->
    faithful_poll_net src base designs asm lib p1 hold single pn t h.
Proof.
  intros CK Y pn h0 t h I ST. subst pn.
  destruct (poll_net_run base designs asm lib p1 hold single CK pi h0 t h I ST) as (w0 & w & I0 & S0 & BH & NR).
  destruct (Y w0 t w I0 S0) as [[E F _ _ M] (RW & n & FA & CR)].
  assert (PI: on_poll_nets base designs asm lib p1 hold single pi h = pi w) by (unfold on_poll_nets; rewrite BH; reflexivity).
  assert (EF: fst n = c_cpu asm (cnow asm w)) by (destruct CR as [? BR|? ? ? ? ? ? ? ? ? ? ? ? BR|]; [exact (proj1 BR) | exact (proj1 BR) | assumption]).
  pose proof NR as [EC EP EO BY D PO]. constructor.
  - exact E.
  - intros r (rr & F1 & F2). apply F. exists rr. cbn [under b_cpu]. rewrite EC. auto.
  - intros WIN. rewrite PI. destruct (poll_net_cpu base designs asm lib p1 hold single CK (pi w) n _ _ FA CR NR RW WIN) as [C|[C|[C|[C|C]]]]; auto 6.
    right. right. right. right. exists (pi w), n. split; [rewrite <- EC; exact EF | exact C].
  - intros u kd ww x IU WU FB RA AW r. rewrite PI. exact (poll_net_clocks base designs asm lib p1 hold single CK (pi w) n _ _ u kd ww x FA CR NR RW IU WU FB RA AW).
  - intros u kd ww x IU WU FB AW BRD. destruct (poll_net_cycle hold kd (single kd) x ww _) as [w' pm'] eqn:NC.
    destruct (poll_one designs hold single CK _ _ _ _ _ _ _ _ _ _ D PO IU WU FB NC) as (wb & i & _ & _ & _ & _ & _ & (_ & A) & _). cbn [fst]. rewrite A, AW, BRD. apply andb_false_r.
  - intros O. rewrite <- EP. unfold c_mem in M. rewrite <- EC. apply M. rewrite EO. exact O.
Qed.

(** The program next to the netlists of its units, their wrappers and pollers. *)
Theorem ursa_board_polling_net opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (* and these, before it prints the wrapper; with -poll, [single] is false *)
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: pnhist asm hold single -> prov, let B := poll_net_board base designs asm lib p1 hold single pi in
        forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
          faithful_poll_net src base designs asm lib p1 hold single pi t h.
Proof.
  intros PV T OKS. destruct (ursa_board_polling_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK SAFE. destruct (X base lib hold SAFE) as (pi & Y). exists (on_poll_nets base designs asm lib p1 hold single pi). intros B.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  exact (poll_net_faithful src base designs asm lib p1 hold single pi CK Y).
Qed.

End ORDER.
