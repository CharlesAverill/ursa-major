(** * Ursa Major: units that run while the CPU polls

    In [UrsaBoard] a unit has its clock only while the wrapper holds a read of
    the status by the CPU: the CPU is stopped in one bus read for as long as
    the unit runs.  Here every read of the status is answered in the cycle in
    which it comes ([p_answer]), and the unit runs between the reads.  See
    docs/polling.md.

    Two parts are new:
    - the *poller* ([poller], [p_next]), a few registers between the CPU's
      bus and the wrapper of [UrsaBoard], which is unchanged.  From the CPU's
      first read of the status on, the poller has its own read of the status at
      the wrapper, and keeps the answer.  To the CPU it says BUSY until it has
      one that is not BUSY;
    - the loop.  The compiled program calls [__ursa_mmio_read_i64] for the
      status.  That function (ursa/board/ursa_mmio.c, URSA_POLL) reads again
      while it gets BUSY.  So for CompCert's semantics the CPU is at this
      call, an external one, the whole time: its registers and its memory are
      those of the call.  On the processor these are many short reads with
      instructions between them.

    So the compiled code runs no instruction while a unit runs, and nothing
    has to be known about its loop.  In particular the program's memory
    doesn't change but by the unit.

    [ursa_board_polling]: the theorem of [ursa_board], for this system.

    What is not said: what an interrupt handler does.  If it leaves the
    program's memory and registers and the units alone, then for the units
    it is time that passes between two reads ([c_cycle] without a read). *)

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
Import ListNotations.
Require Import UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaReqs UrsaBoardFacts UrsaBoard.

Local Open Scope Z_scope.

(** ** The poller *)

(** [p_on]: the CPU has read the status, and has not got its answer; the
    poller reads it from the wrapper.  [p_full], [p_val]: the wrapper has
    answered, and with what.  These two are the wrapper's own response
    registers (UrsaPollNet), so the poller adds [p_on] only. *)
Record poller : Type := mkp { p_on: bool; p_full: bool; p_val: Z }.

(** The CPU reads the status in this cycle. *)
Definition polled (i: inputs) : bool := i_ar i && Z.eqb (i_aridx i) (kreg_index KRstatus).

(** What the CPU gets for it, in the same cycle: the answer that is not BUSY,
    if there is one. *)
Definition p_ready (p: poller) : bool := p_on p && p_full p && negb (Z.eqb (p_val p) st_busy).
Definition p_answer (p: poller) : Z := if p_ready p then p_val p else st_busy.

(** What the wrapper gets as the CPU's inputs: the poller's read of the
    status, or the CPU's read of another register. *)
Definition inner (p: poller) (i: inputs) : inputs :=
  mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) (i_wr i) (i_widx i) (i_wdata i)
    (if p_on p then negb (p_full p) else i_ar i && negb (polled i))
    (if p_on p then kreg_index KRstatus else i_aridx i).

(** The registers at the end of a cycle.  [rd]: the wrapper has an answer in
    this cycle; [w]: the word that the unit's port shows.  A BUSY from the
    wrapper is dropped, and the poller reads again. *)
Definition p_next (rd: bool) (w: Z) (i: inputs) (p: poller) : poller :=
  if p_on p then
    mkp (negb (p_ready p && polled i)) (rd || p_full p && negb (Z.eqb (p_val p) st_busy || polled i)) (if rd then w else p_val p)
  else if polled i then mkp true false (p_val p) else p.

Definition shown (kd: kdesign) (w: parts kd) : Z := match plat (existT _ kd (fst (fst (fst w)))) with Some z => z | None => 0 end.

Lemma inner_calm p i: calm i -> calm (inner p i).
Proof. intros (A & B & C). repeat split; try apply A; try exact C; cbn; destruct (p_on p); try apply B; cbn; lia. Qed.

Lemma inner_off p i: p_on p = false -> i_ar i = false -> inner p i = i.
Proof. intros P A. unfold inner. rewrite P, A. destruct i; cbn in *. subst. reflexivity. Qed.

Lemma ready_on p: p_ready p = true -> p_on p = true /\ p_full p = true /\ Z.eqb (p_val p) st_busy = false.
Proof. unfold p_ready. intros H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply negb_true_iff in H3. auto. Qed.

Lemma next_off rd w i p: p_on p = false -> polled i = false -> p_next rd w i p = p.
Proof. intros A B. unfold p_next. rewrite A, B. reflexivity. Qed.

(** The poller waits, and hears nothing. *)
Lemma next_on w i p: p_on p = true -> p_ready p = false -> p_on (p_next false w i p) = true /\ p_ready (p_next false w i p) = false.
Proof.
  intros A B. unfold p_next. rewrite A, B. split; [reflexivity|]. unfold p_ready in *. rewrite A in B. cbn [p_on p_full p_val andb orb negb] in *.
  destruct (p_full p), (Z.eqb (p_val p) st_busy); cbn in *; try reflexivity; discriminate.
Qed.

(** It hears. *)
Lemma next_hears w i p: p_on p = true -> p_ready p = false -> p_next true w i p = mkp true true w.
Proof. intros A B. unfold p_next. rewrite A, B. reflexivity. Qed.

(** It keeps the answer. *)
Lemma next_keeps w i p: p_ready p = true -> polled i = false -> p_next false w i p = p.
Proof. intros R B. destruct (ready_on p R) as (A & F & V). unfold p_next. rewrite A, B, F, V, andb_false_r. destruct p; cbn in *; subst; reflexivity. Qed.

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation cpu := (Smallstep.state (Asm.semantics asm)).
Notation access := (access p1).
Notation asks := (asks asm p1).
Notation wcycle := (wcycle hold).
Notation cpu_sees := (cpu_sees base).

(** ** The system *)

Record cstate : Type := mkc { c_cpu: cpu; c_dev: bdev; c_poll: int -> poller; c_pm: Z -> Z; c_own: option (memory_chunk * Z * Z) }.
Definition c_mem (c: cstate) : mem := asm_mem (snd (c_cpu c)).

Definition qupd (P: int -> poller) (u: int) (p: poller) : int -> poller := fun v => if Int.eq_dec v u then p else P v.

(** The CPU's side of a cycle asks for a read only if the CPU is at one. *)
Definition by_cpu (s: cpu) (u: int) (i: inputs) : Prop :=
  i_ar i = true -> exists rs m kk b j, asks s rs m kk b u j /\ window (Int.unsigned j) /\ i_aridx i = Int.unsigned j.

Inductive cstep (a: prov) : label -> cstate -> trace -> cstate -> Prop :=
  (* the CPU, as in [bstep] *)
  | c_prog s t s' W P pm pm' o:
      Smallstep.step L (Smallstep.globalenv L) s t s' -> image base (asm_mem (snd s')) pm' -> bytes pm' ->
      cstep a Cpu (mkc s W P pm o) t (mkc s' W P pm' o)
  | c_lib s q t r s' W P pm pm' o:
      Smallstep.at_external L s q -> ~ mmio_asm se q -> env_asm lib se q t r -> Smallstep.after_external L s r s' ->
      image base (asm_mem (snd s')) pm' -> bytes pm' ->
      cstep a Cpu (mkc s W P pm o) t (mkc s' W P pm' o)
  (* a clock cycle of a wrapper and its poller, whether the CPU reads or not.
     If it reads the status here, it gets BUSY, and will read again. *)
  | c_cycle s W P pm o u kd w i:
      is_unit designs u -> W u = existT _ kd w -> calm i -> by_cpu s u i ->
      (c_reading (snd (fst w)) = true -> p_on (P u) = true) ->
      (polled i = true -> p_ready (P u) = false) ->
      cstep a (Clock u) (mkc s W P pm o) E0
        (let S := with_mem kd w pm in let S' := wcycle kd (inner (P u) i) S in
         mkc s (bupd W u (existT _ kd (parts_of kd S'))) (qupd P u (p_next (c_reading (snd (fst w))) (shown kd w) i (P u))) (s_m _ S')
             (match posting kd S with Some x => Some x | None => o end))
  (* the cycle in which it reads the status and gets another answer *)
  | c_take s rs m m' s' W P pm o u kd w i kk b j:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> polled i = true -> i_aridx i = Int.unsigned j ->
      p_ready (P u) = true -> cpu_sees a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) (p_answer (P u))) rs, m') s' ->
      cstep a Cpu (mkc s W P pm o) E0
        (let S' := wcycle kd (inner (P u) i) (with_mem kd w pm) in
         mkc s' (bupd W u (existT _ kd (parts_of kd S'))) (qupd P u (p_next (c_reading (snd (fst w))) (shown kd w) i (P u))) (s_m _ S') None)
  (* a read of another register: the poller lets it through *)
  | c_answer s rs m m' s' W P pm o u kd w i kk b j bits:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> i_ar i = false ->
      p_on (P u) = false -> c_reading (snd (fst w)) = true ->
      plat (existT _ kd (fst (fst (fst w)))) = Some bits -> cpu_sees a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s' ->
      cstep a Cpu (mkc s W P pm o) E0
        (let S' := wcycle kd (inner (P u) i) (with_mem kd w pm) in
         mkc s' (bupd W u (existT _ kd (parts_of kd S'))) (qupd P u (p_next true (shown kd w) i (P u))) (s_m _ S') None)
  | c_write s rs m s' W P pm o u kd w i kk b j v:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      window (Int.unsigned j) -> window (i_aridx i) -> i_wr i = true -> i_widx i = Int.unsigned j -> i_ar i = false ->
      r_fsm (snd (fst (fst w))) = IDLE -> encodes (penc base) v (i_wdata i) ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      cstep a Cpu (mkc s W P pm o) E0
        (let S' := wcycle kd (inner (P u) i) (with_mem kd w pm) in
         mkc s' (bupd W u (existT _ kd (parts_of kd S'))) (qupd P u (p_next (c_reading (snd (fst w))) (shown kd w) i (P u))) (s_m _ S') o).

Definition cplaced (c c': cstate) : Prop := placed base (c_mem c) (c_mem c').

(** The board of [UrsaBoard], without the pollers. *)
Definition under (c: cstate) : bstate asm := mkb asm (c_cpu c) (c_dev c) (c_pm c) (c_own c).

(** The start: as there, and the pollers are off. *)
Definition cinit (c: cstate) : Prop := binit base designs asm p1 (under c) /\ forall u, p_on (c_poll c u) = false.
Definition cfinal (c: cstate) (i: int) : Prop := bfinal asm p1 (under c) i.

(** ** What is true of its states *)

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

Notation nstate := (nstate asm).
Notation nstep := (nstep base designs false asm lib p1).
Notation facts := (facts base designs asm lib p1).
Notation brel := (brel base designs asm p1).
Notation all_quiet := (all_quiet designs).
Let DT := Asm.semantics_determinate asm se.

(** The poller has the answer [v] of the unit [e], and the CPU has not got it
    yet: the status of a unit that has stopped, or 0 after a store, which is
    made, and which the CPU will see with the answer. *)
Inductive kept (kd: kdesign) (e: kenv kd) (S: wsys kd) (m: mem) (v: Z) : option (memory_chunk * Z * Z) -> Prop :=
  | k_stopped: image base m (s_m _ S) -> bytes (s_m _ S) -> quiet kd e S ->
      (forall e2 z xt, port_rel kd e2 e -> latched kd (ncyc (bus_design kd) (UrsaBusNet.words (w_idle 1) z xt) e2) = Some v) ->
      kept kd e S m v None
  | k_stored ch src nx za zd pm0: image base m pm0 -> bytes pm0 -> s_m _ S = flat_write pm0 za (size_chunk ch) zd ->
      storing kd e ch src nx za zd -> quiet kd (resumed_at kd e nx) S -> v = st_idle ->
      kept kd e S m v (Some (ch, za, zd)).

Definition others_off (P: int -> poller) (u: int) : Prop := forall v, is_unit designs v -> v <> u -> p_on (P v) = false.

(** With no poller at work, or one that has no answer yet, the state below is
    one of [UrsaBoard]. *)
Inductive crel (n: nstate) (c: cstate) : Prop :=
  | cr_off: (forall u, is_unit designs u -> p_on (c_poll c u) = false) -> brel n (under c) -> crel n c
  | cr_on u rs m kk b j: is_unit designs u -> asks (c_cpu c) rs m kk b u j -> Int.unsigned j = 1 ->
      p_on (c_poll c u) = true -> p_ready (c_poll c u) = false -> others_off (c_poll c) u -> brel n (under c) -> crel n c
  | cr_full u rs m kk b j kd f w e2 e: dunit_of designs u = Some (kd, f) -> asks (c_cpu c) rs m kk b u j -> Int.unsigned j = 1 ->
      p_ready (c_poll c u) = true -> others_off (c_poll c) u ->
      fst n = c_cpu c -> c_dev c u = existT _ kd w -> snd n u = existT _ kd e2 -> port_rel kd e2 e ->
      all_quiet (fun v => v <> u) (snd n) (c_dev c) ->
      kept kd e (with_mem kd w (c_pm c)) m (p_val (c_poll c u)) (c_own c) -> crel n c.

Lemma qupd_same P u p: qupd P u p u = p.
Proof. unfold qupd. destruct (Int.eq_dec u u); [reflexivity | congruence]. Qed.
Lemma qupd_other P u p v: v <> u -> qupd P u p v = P v.
Proof. intros N. unfold qupd. destruct (Int.eq_dec v u); [contradiction | reflexivity]. Qed.

Lemma others_qupd P u p: others_off P u -> others_off (qupd P u p) u.
Proof. intros H v D N. rewrite qupd_other by exact N. auto. Qed.

(** The CPU is at one read of one register. *)
Lemma asks_same s rs m kk b u j rs2 m2 kk2 b2 u2 j2:
  asks s rs m kk b u j -> asks s rs2 m2 kk2 b2 u2 j2 -> rs2 = rs /\ m2 = m /\ u2 = u /\ j2 = j.
Proof.
  intros A B. pose proof (asks_access _ _ _ _ _ _ _ _ _ A) as AA. pose proof (asks_access _ _ _ _ _ _ _ _ _ B) as AB. destruct A as (A & _), B as (B & _).
  pose proof (sd_at_external_determ DT _ _ _ A B) as E. injection E as <- <-. split; [reflexivity|]. split; [reflexivity|].
  pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AB) (access_arg p1 _ _ _ _ AA)). subst u2. split; [reflexivity|]. exact (access_idx p1 _ _ _ _ _ _ AB AA).
Qed.

(** *** The wrapper's answer comes to the poller *)

(** A unit that the CPU waits for, in the cycle in which the wrapper has the
    answer: if it is BUSY, it is as before the poller's read; if not, the
    poller keeps it. *)
Lemma heard kd f e S o m i: In (kd, f) designs -> phase base kd e S o m 1 -> c_reading (s_c _ S) = true -> calm i ->
  let S' := wcycle kd i S in
  posting kd S = None /\ exists w, latched kd (s_u _ S) = Some w /\
    (w = st_busy -> o = None /\ image base m (s_m _ S') /\ bytes (s_m _ S') /\ quiet kd e S') /\ kept kd e S' m w o.
Proof.
  intros INN PH RD CA S'.
  inversion PH as [s1 O IM BY R0 P1 M0 LI PS WA RE|O IM BY R P1 WA RE|s1 ch src nx za zd O IM BY P1 ST SI RE|O IM BY R PO WA _ X PS JW SH|ch src nx za zd pm0 O IM BY MS ST R PO WA _ X J BF PS LT]; try congruence.
  - destruct (quiet_cycle designs hold BOK kd f INN S e i R PO WA X PS CA) as (R' & P' & M' & RR & PR' & C2 & C1 & C3 & PG). fold S' in R', P', M', RR, PR', C1, C2, C3. rewrite RD, andb_false_r in C1, C3.
    assert (Q: quiet kd e S') by (constructor; auto; [rewrite C3; exact X | rewrite RR; exact JW]).
    split; [exact PG|]. destruct (port_shows kd (s_u _ S) e PS) as (w & LW). exists w. split; [exact LW|].
    split; [intros _; rewrite M'; auto|]. rewrite O. constructor; try (rewrite M'; assumption); [exact Q|].
    intros e3 z xt P3. rewrite <- (SH e3 z xt P3). exact LW.
  - destruct (quiet_cycle designs hold BOK kd f INN S _ i R PO WA X PS CA) as (R' & P' & M' & RR & PR' & C2 & C1 & C3 & PG). fold S' in R', P', M', RR, PR', C1, C2, C3. rewrite RD, andb_false_r in C1, C3.
    split; [exact PG|]. exists st_idle. split; [exact LT|]. split; [discriminate|]. rewrite O. eapply k_stored; eauto; [rewrite M'; exact MS|].
    pose proof ST as (RDY & KPO & _). constructor; auto; [rewrite C3; exact X|]. rewrite RR, BF. apply jw_resumed.
    unfold kposted, kgetu in KPO. cbn [projT1 projT2] in KPO. destruct (kget kd e (kreg_index KRstatus)) as [z|]; [|discriminate].
    destruct (kget kd e (kreg_index KRpc)); [|discriminate]. destruct (Z.eqb_spec z st_idle) as [->|]; [reflexivity | discriminate].
Qed.

(** A quiet wrapper stays so if nobody reads. *)
Lemma quiet_stays kd f e S i: In (kd, f) designs -> quiet kd e S -> calm i -> i_ar i = false ->
  let S' := wcycle kd i S in quiet kd e S' /\ s_m _ S' = s_m _ S /\ posting kd S = None.
Proof.
  intros INN [R P W RD X PS JW] CA AR S'.
  destruct (quiet_cycle designs hold BOK kd f INN S e i R P W X PS CA) as (R' & P' & M' & RR & PR' & C2 & C1 & C3 & PG). fold S' in R', P', M', RR, PR', C1, C2, C3.
  rewrite AR in C1, C3. cbn [andb] in C1, C3. split; [|auto]. constructor; auto; [rewrite C3; exact X | rewrite RR; exact JW].
Qed.

Lemma kept_stays kd f e S i m v o: In (kd, f) designs -> kept kd e S m v o -> calm i -> i_ar i = false ->
  let S' := wcycle kd i S in kept kd e S' m v o /\ s_m _ S' = s_m _ S /\ posting kd S = None.
Proof.
  intros INN K CA AR S'. destruct K as [IM BY Q SH|ch src nx za zd pm0 IM BY MS ST Q V].
  - destruct (quiet_stays kd f _ S i INN Q CA AR) as (Q' & M' & PG). fold S' in Q', M'. split; [|auto]. constructor; try (rewrite M'; assumption); assumption.
  - destruct (quiet_stays kd f _ S i INN Q CA AR) as (Q' & M' & PG). fold S' in Q', M'. split; [|auto]. eapply k_stored; eauto. rewrite M'. exact MS.
Qed.

Lemma kept_reads kd e S m v o: kept kd e S m v o -> c_reading (s_c _ S) = false.
Proof. intros [IM BY Q SH|ch src nx za zd pm0 IM BY MS ST Q V]; exact (qu_read _ _ _ Q). Qed.

(** One of the others has a cycle. *)
Lemma other_stays p W pm u v kd w i: all_quiet (fun v => v <> u) p W -> v <> u -> is_unit designs v -> W v = existT _ kd w -> calm i -> i_ar i = false ->
  let S := with_mem kd w pm in let S' := wcycle kd i S in
  s_m _ S' = pm /\ posting kd S = None /\ c_reading (snd (fst w)) = false /\ all_quiet (fun v => v <> u) p (bupd W v (existT _ kd (parts_of kd S'))).
Proof.
  intros Q N [[kd0 f] D] WV CA AR S S'. destruct (Q v kd0 f N D) as (w0 & e3 & e4 & A & B & C & QQ). rewrite WV in A.
  pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0. apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0.
  destruct (quiet_stays kd f e4 S i (in_designs _ _ _ _ D) (QQ pm) CA AR) as (Q' & M' & PG). split; [exact M'|]. split; [exact PG|].
  split; [exact (qu_read _ _ _ (QQ pm))|]. intros v2 kd' f' N2 D2. destruct (Int.eq_dec v2 v) as [->|N3].
  - rewrite D in D2. injection D2 as <- <-. exists (parts_of kd S'), e3, e4. rewrite bupd_same. split; [reflexivity|]. split; [exact B|]. split; [exact C|].
    intros pm2. apply quiet_any. exact Q'.
  - rewrite bupd_other by exact N3. exact (Q v2 kd' f' N2 D2).
Qed.

(** ** The board follows [words] *)

Lemma polled_j i j: polled i = true -> i_aridx i = Int.unsigned j -> Int.unsigned j = 1.
Proof. unfold polled. intros A B. apply andb_prop in A as [_ A]. apply Z.eqb_eq in A. rewrite <- B. exact A. Qed.

Theorem cycle_poll a n s W P pm o u kd w i:
  facts a n -> crel n (mkc s W P pm o) ->
  is_unit designs u -> W u = existT _ kd w -> calm i -> by_cpu s u i ->
  (c_reading (snd (fst w)) = true -> p_on (P u) = true) ->
  (polled i = true -> p_ready (P u) = false) ->
  let S := with_mem kd w pm in let S' := wcycle kd (inner (P u) i) S in
  let c' := mkc s (bupd W u (existT _ kd (parts_of kd S'))) (qupd P u (p_next (c_reading (snd (fst w))) (shown kd w) i (P u))) (s_m _ S')
             (match posting kd S with Some x => Some x | None => o end) in
  crel n c' \/ exists n', nstep a (Clock u) n E0 n' /\ fst n' = fst n /\ crel n' c'.
Proof.
  intros FA CR IU WU CA BC RP NP S S' c'. pose proof (inner_calm (P u) i CA) as CA'. pose proof (some_design designs) as SD.
  (* the wrapper as in [UrsaBoard] *)
  assert (OLD: brel n (mkb asm s W pm o) -> c_reading (snd (fst w)) = false ->
            (i_ar (inner (P u) i) = true -> exists rs m kk b j, asks s rs m kk b u j /\ window (Int.unsigned j) /\ i_aridx (inner (P u) i) = Int.unsigned j) ->
            brel n (under c') \/ exists n', nstep a (Clock u) n E0 n' /\ fst n' = fst n /\ brel n' (under c')).
  { intros BR NRD AR. exact (cycle_follows base designs asm lib p1 hold BOK ROK NOF NREP RW a n s W pm o u kd w _ FA BR IU WU CA' NRD AR). }
  assert (KEEP: forall X: nstate -> Prop, (forall n', X n' -> fst n' = fst n -> crel n' c') -> (X n \/ exists n', nstep a (Clock u) n E0 n' /\ fst n' = fst n /\ X n') ->
            crel n c' \/ exists n', nstep a (Clock u) n E0 n' /\ fst n' = fst n /\ crel n' c').
  { intros X H [A|(n' & A & B & C)]; [left; auto | right; exists n'; auto]. }
  destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK J ON NF OFF BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY OFF EC WU0 PU PR OT K]; cbn [c_cpu c_dev c_poll c_pm c_own under] in *.
  - (* no poller is at work *)
    pose proof (OFF u IU) as PO. assert (RD: c_reading (snd (fst w)) = false) by (destruct (c_reading _); [rewrite (RP eq_refl) in PO; discriminate | reflexivity]).
    apply (KEEP (fun n' => brel n' (under c'))).
    2: { apply OLD; auto. unfold inner. rewrite PO. cbn [i_ar i_aridx]. intros H. apply andb_prop in H as [H _]. exact (BC H). }
    intros n' BR' _. destruct (polled i) eqn:PI.
    + (* the CPU's first read *)
      pose proof PI as PI2. apply andb_prop in PI2 as [AR _]. destruct (BC AR) as (rs & m & kk & b & j & ASK & _ & IX).
      apply (cr_on n' c' u rs m kk b j IU ASK (polled_j _ _ PI IX)); auto; unfold c'; cbn [c_poll]; try (rewrite qupd_same; unfold p_next; rewrite PO, PI; reflexivity).
      apply others_qupd. intros v D _. exact (OFF v D).
    + apply cr_off; [|exact BR']. unfold c'. cbn [c_poll]. intros v D. destruct (Int.eq_dec v u) as [->|N]; [|rewrite qupd_other by exact N; auto].
      rewrite qupd_same, next_off; auto.
  - (* the poller waits for the wrapper *)
    destruct (Int.eq_dec u u0) as [->|NE].
    + assert (ARI: i_aridx (inner (P u0) i) = 1) by (unfold inner; rewrite ON; reflexivity).
      destruct (c_reading (snd (fst w))) eqn:RD.
      * (* its answer *)
        pose proof BR as [EC MODE]. unfold under in EC, MODE. cbn [b_cpu b_dev b_pm b_own c_cpu c_dev c_pm c_own] in EC, MODE.
        destruct MODE as [(O & IM & BY & Q)|(u1 & kd1 & f1 & w1 & e2 & e & rs1 & m1 & j1 & D0 & W0 & P0 & PR & AT1 & AC & WIN & OT & PH)].
        { exfalso. destruct IU as [[kd0 f0] DU]. destruct (Q u0 kd0 f0 I DU) as (w0 & e2 & e & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
          apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. pose proof (qu_read _ _ _ (QQ pm)) as X. change (c_reading (snd (fst w)) = false) in X. congruence. }
        pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC0. pose proof ASK as (AT0 & _). pose proof (sd_at_external_determ DT _ _ _ AT0 AT1) as EQ. injection EQ as <- <-.
        pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC0) (access_arg p1 _ _ _ _ AC)). subst u1. pose proof (access_idx p1 _ _ _ _ _ _ AC0 AC). subst j1.
        rewrite WU in W0. pose proof (f_equal (@projT1 _ _) W0) as EK. cbn [projT1] in EK. subst kd1. apply Eqdep.EqdepTheory.inj_pair2 in W0. subst w1.
        rewrite J in PH. destruct (heard kd f1 e S o m (inner (P u0) i) (in_designs _ _ _ _ D0) PH RD CA') as (PG & v & LV & BUSY & KE). fold S' in BUSY, KE.
        assert (SH: shown kd w = v) by (unfold shown, plat; cbn [projT1 projT2]; change (fst (fst (fst w))) with (s_u _ S); rewrite LV; reflexivity).
        left. destruct (Z.eq_dec v st_busy) as [VB|VN].
        -- destruct (BUSY VB) as (O & IM & BY & Q). apply (cr_on n c' u0 rs m kk b j IU ASK J); unfold c'; cbn [c_poll]; try (rewrite qupd_same, next_hears by assumption; try reflexivity; unfold p_ready; cbn [p_on p_full p_val]; rewrite SH, VB; reflexivity).
           ++ apply others_qupd. exact OFF.
           ++ split; [exact EC|]. left. unfold under, b_mem. cbn [b_cpu b_dev b_pm b_own c_cpu c_dev c_pm c_own]. rewrite PG, O. split; [reflexivity|].
              assert (EM: asm_mem (snd s) = m) by exact (at_mem asm _ _ _ AT0). rewrite EM. split; [exact IM|]. split; [exact BY|].
              eapply all_again; eauto.
        -- assert (PN: p_next true (shown kd w) i (P u0) = mkp true true v).
           { rewrite next_hears, SH by assumption. reflexivity. }
           eapply (cr_full n c' u0 rs m kk b j kd f1 (parts_of kd S') e2 e D0 ASK J); unfold c'; cbn [c_poll c_cpu c_dev c_pm c_own]; try (rewrite qupd_same, PN; unfold p_ready; cbn [p_on p_full p_val]; destruct (Z.eqb_spec v st_busy); [contradiction | reflexivity]); auto.
           ++ apply others_qupd. exact OFF.
           ++ apply bupd_same.
           ++ apply others_bupd. exact OT.
           ++ rewrite with_parts, qupd_same, PN, PG. exact KE.
      * apply (KEEP (fun n' => brel n' (under c'))).
        2: { apply OLD; auto. intros _. exists rs, m, kk, b, j. split; [exact ASK|]. rewrite ARI, J. split; [unfold window; lia | reflexivity]. }
        intros n' BR' _. apply (cr_on n' c' u0 rs m kk b j IU ASK J); unfold c'; cbn [c_poll]; try (rewrite qupd_same; apply next_on; assumption); [|exact BR'].
        apply others_qupd. exact OFF.
    + (* another one *)
      pose proof (OFF u IU NE) as PO. assert (RD: c_reading (snd (fst w)) = false) by (destruct (c_reading _); [rewrite (RP eq_refl) in PO; discriminate | reflexivity]).
      assert (AR: i_ar i = false).
      { destruct (i_ar i) eqn:AR; [|reflexivity]. exfalso. destruct (BC AR) as (rs2 & m2 & kk2 & b2 & j2 & ASK2 & _). destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK2) as (_ & _ & E & _). exact (NE E). }
      apply (KEEP (fun n' => brel n' (under c'))).
      2: { apply OLD; auto. unfold inner. rewrite PO, AR. discriminate. }
      intros n' BR' _. assert (NE': u0 <> u) by congruence.
      apply (cr_on n' c' u0 rs m kk b j IU0 ASK J); unfold c'; cbn [c_poll]; try (rewrite qupd_other by exact NE'; assumption); [|exact BR'].
      intros v D N. destruct (Int.eq_dec v u) as [->|N2]; [|rewrite qupd_other by exact N2; auto].
      rewrite qupd_same, next_off; auto. unfold polled. rewrite AR. reflexivity.
  - (* the poller has the answer *)
    left. destruct (Int.eq_dec u u0) as [->|NE].
    + rewrite WU in WU0. pose proof (f_equal (@projT1 _ _) WU0) as EK. cbn [projT1] in EK. subst kd0. apply Eqdep.EqdepTheory.inj_pair2 in WU0. subst w0.
      assert (PI: polled i = false) by (destruct (polled i); [rewrite (NP eq_refl) in RY; discriminate | reflexivity]).
      destruct (ready_on _ RY) as (ON & FU & _). assert (AR: i_ar (inner (P u0) i) = false) by (unfold inner; rewrite ON, FU; reflexivity).
      destruct (kept_stays kd f e S _ m _ _ (in_designs _ _ _ _ DU) K CA' AR) as (K' & M' & PG). fold S' in K', M'.
      assert (PN: p_next (c_reading (snd (fst w))) (shown kd w) i (P u0) = P u0) by (rewrite (kept_reads _ _ _ _ _ _ K : c_reading (snd (fst w)) = false); apply next_keeps; assumption).
      eapply (cr_full n c' u0 rs m kk b j kd f (parts_of kd S') e2 e DU ASK J); unfold c'; cbn [c_poll c_cpu c_dev c_pm c_own]; try (rewrite qupd_same, PN; assumption); auto.
      * apply others_qupd. exact OFF.
      * apply bupd_same.
      * apply others_bupd. exact OT.
      * rewrite with_parts, qupd_same, PN, PG. exact K'.
    + pose proof (OFF u IU NE) as PO.
      assert (AR: i_ar i = false).
      { destruct (i_ar i) eqn:AR; [|reflexivity]. exfalso. destruct (BC AR) as (rs2 & m2 & kk2 & b2 & j2 & ASK2 & _). destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK2) as (_ & _ & E & _). exact (NE E). }
      assert (AR': i_ar (inner (P u) i) = false) by (unfold inner; rewrite PO, AR; reflexivity).
      destruct (other_stays _ W pm u0 u kd w _ OT NE IU WU CA' AR') as (M' & PG & RD & OT'). assert (NE': u0 <> u) by congruence.
      eapply (cr_full n c' u0 rs m kk b j kd0 f w0 e2 e DU ASK J); unfold c'; cbn [c_poll c_cpu c_dev c_pm c_own]; try (rewrite qupd_other by exact NE'; assumption); auto.
      * intros v D N. destruct (Int.eq_dec v u) as [->|N2]; [|rewrite qupd_other by exact N2; auto].
        rewrite qupd_same, next_off; auto. unfold polled. rewrite AR. reflexivity.
      * rewrite bupd_other by exact NE'. exact WU0.
      * rewrite qupd_other by exact NE'. unfold S', S. rewrite M', PG. exact K.
Qed.

(** *** The CPU gets the answer *)

Theorem take_poll_label a n s rs m m' s' W P pm o u kd w i kk b j:
  facts a n -> crel n (mkc s W P pm o) ->
  asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> polled i = true ->
  p_ready (P u) = true -> cpu_sees a o m m' ->
  Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) (p_answer (P u))) rs, m') s' ->
  let S' := wcycle kd (inner (P u) i) (with_mem kd w pm) in
  let c' := mkc s' (bupd W u (existT _ kd (parts_of kd S'))) (qupd P u (p_next (c_reading (snd (fst w))) (shown kd w) i (P u))) (s_m _ S') None in
  exists l n', (forall v, l <> Busy v) /\ nstep a l n E0 n' /\ fst n' = s' /\ crel n' c'.
Proof.
  intros FA CR ASK IU WU CA PI RY SEES AF S' c'. destruct (ready_on _ RY) as (ON & FU & VN). pose proof (inner_calm (P u) i CA) as CA'.
  destruct CR as [OFF BR | u0 rs0 m0 kk0 b0 j0 IU0 ASK0 J ON0 NF OFF BR | u0 rs0 m0 kk0 b0 j0 kd0 f w0 e2 e DU ASK0 J _ OFF EC WU0 PU PR OT K]; cbn [c_cpu c_dev c_poll c_pm c_own under] in *.
  { rewrite (OFF u IU) in ON. discriminate. }
  { destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK0) as (_ & _ & -> & _). congruence. }
  destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK0) as (-> & -> & -> & ->).
  rewrite WU in WU0. pose proof (f_equal (@projT1 _ _) WU0) as EK. cbn [projT1] in EK. subst kd0. apply Eqdep.EqdepTheory.inj_pair2 in WU0. subst w0.
  pose proof (in_designs _ _ _ _ DU) as INN. set (S := with_mem kd w pm) in *.
  pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC. destruct ASK as (AT & FS & PC & ARG).
  assert (AR: i_ar (inner (P u) i) = false) by (unfold inner; rewrite ON, FU; reflexivity).
  destruct n as [s0 p]. cbn [fst snd] in *. subst s0.
  assert (REAL: realizes base m).
  { pose proof (real_of _ _ _ _ _ _ _ FA) as X. unfold n_mem in X. cbn [fst] in X. rewrite (at_mem asm _ _ _ AT) in X. exact X. }
  assert (EM: asm_mem (snd s') = m') by exact (proj2 (ext_mem asm p1 _ _ _ _ AT AF)).
  assert (IX: Int.unsigned j = kreg_index KRstatus) by exact J.
  assert (WJ: wire j = 1) by (rewrite <- J; apply wire_small; lia).
  assert (OFF': forall v, is_unit designs v -> p_on (c_poll c' v) = false).
  { intros v D. unfold c'. cbn [c_poll]. destruct (Int.eq_dec v u) as [->|N]; [|rewrite qupd_other by exact N; auto].
    rewrite qupd_same. unfold p_next. rewrite ON, RY, PI. reflexivity. }
  unfold p_answer in AF. rewrite RY in AF.
  remember (p_val (P u)) as val eqn:EV. inversion K as [IM BY Q SH EO|ch src nx za zd pm0 IM BY MS ST Q V EO]; subst o.
  - (* the unit has stopped *)
    cbn [UrsaBoard.cpu_sees] in SEES. subst m'. destruct (quiet_stays kd f _ S _ INN Q CA' AR) as (Q' & M' & PG). fold S' in Q', M'.
    eexists (read_label u j val), (s', pupd p u (pcyc (w_idle (wire j)) 0 (fun _ _ _ => 0) (p u))). split; [intros v0; unfold read_label; rewrite VN, andb_false_r; discriminate|]. split; [|split; [reflexivity|]].
    + eapply n_read; eauto.
      * destruct Q as [R PO WA RE X PS JW]. exact (not_at_store base designs asm lib p1 RW a (s, p) rs m u j kd f e2 e S FA AT AC DU PU PR PS PO JW).
      * rewrite PU, WJ. unfold plat, pcyc. cbn [projT1 projT2]. exact (SH e2 0 (fun _ _ _ => 0) PR).
    + apply cr_off; [exact OFF'|]. split; [reflexivity|]. left. unfold c', under, b_mem. cbn [b_cpu b_dev b_pm b_own c_cpu c_dev c_pm c_own snd]. rewrite EM, M'.
      split; [reflexivity|]. split; [exact IM|]. split; [exact BY|].
      eapply all_again; [exact DU | apply others_pupd; exact OT | rewrite pupd_same, PU; reflexivity | | exact Q'].
      exact (proj1 (port_idle kd (BOK _ _ INN) (fun _ _ _ => 0) (wire j) 0 e2 e (wire_ix j) PR)).
  - (* it has stored *)
    destruct SEES as (bl & ofs & PE & V0 & MST). rewrite V in AF. unfold prov_at in AF. rewrite (status_no_data j IX) in AF.
    destruct (quiet_stays kd f _ S _ INN Q CA' AR) as (Q' & M' & PG). fold S' in Q', M'. pose proof ST as (RDY & KPO & RT & SR & _).
    assert (X1: ix 1) by (unfold ix; lia).
    assert (OX: forall k, 0 <= k < 16 -> idx_on kd k) by (intros k K0 r _ E; destruct r; try reflexivity; cbn [kreg_index] in E; lia).
    eexists Cpu, (s', _). split; [discriminate|]. split; [|split; [reflexivity|]].
    + eapply n_store with (w1 := 1) (w2 := 1) (xt1 := fun _ _ _ => 0) (xt2 := fun _ _ _ => 0); try eassumption.
      * rewrite PU. apply (whole_ready _ _ _ PR). exact RDY.
      * rewrite PU, (whole_posted _ _ _ PR). exact KPO.
      * rewrite PU. exact (whole_get _ _ _ _ _ PR RT).
      * rewrite PU. exact (whole_get _ _ _ _ _ PR SR).
    + apply cr_off; [exact OFF'|]. split; [reflexivity|]. left. unfold c', under, b_mem. cbn [b_cpu b_dev b_pm b_own c_cpu c_dev c_pm c_own snd]. rewrite EM, M', MS.
      split; [reflexivity|]. split; [exact (store_image base ch m bl ofs a zd m' pm0 za REAL IM PE V0 MST)|].
      split. { intros z. unfold flat_write. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply BY]. }
      eapply all_again; [exact DU | apply others_pupd; exact OT | rewrite pupd_same, PU; reflexivity | | exact Q'].
      unfold pcyc. cbn [projT1 projT2].
      apply (port_write kd (BOK _ _ INN)); [unfold ix; cbn; lia | exact X1 | apply (OX 0); lia |].
      apply (port_write kd (BOK _ _ INN)); [unfold ix; cbn; lia | exact X1 | apply (OX 2); lia | exact PR].
Qed.

Theorem take_poll a n s rs m m' s' W P pm o u kd w i kk b j:
  facts a n -> crel n (mkc s W P pm o) ->
  asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> calm i -> polled i = true ->
  p_ready (P u) = true -> cpu_sees a o m m' ->
  Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) (p_answer (P u))) rs, m') s' ->
  let S' := wcycle kd (inner (P u) i) (with_mem kd w pm) in
  let c' := mkc s' (bupd W u (existT _ kd (parts_of kd S'))) (qupd P u (p_next (c_reading (snd (fst w))) (shown kd w) i (P u))) (s_m _ S') None in
  exists l n', nstep a l n E0 n' /\ fst n' = s' /\ crel n' c'.
Proof.
  intros FA CR ASK IU WU CA PI RY SEES AF S' c'. destruct (take_poll_label a n s rs m m' s' W P pm o u kd w i kk b j FA CR ASK IU WU CA PI RY SEES AF) as (l & n' & _ & X). exists l, n'. exact X.
Qed.

(** *** Every step *)

Lemma off_same P u rd w i: (forall v, is_unit designs v -> p_on (P v) = false) -> i_ar i = false ->
  forall v, is_unit designs v -> p_on (qupd P u (p_next rd w i (P u)) v) = false.
Proof.
  intros OFF AR v D. destruct (Int.eq_dec v u) as [->|N]; [|rewrite qupd_other by exact N; auto].
  rewrite qupd_same, next_off; auto. unfold polled. rewrite AR. reflexivity.
Qed.

(** What the CPU does without a poller, [UrsaBoard] says. *)
Lemma cpu_poll a n c l b':
  facts a n -> brel n (under c) -> forall t, bstep base designs asm lib p1 hold a l (under c) t b' -> placed base (c_mem c) (b_mem asm b') ->
  forall c', under c' = b' -> (forall u, is_unit designs u -> p_on (c_poll c' u) = false) ->
  (t = E0 /\ crel n c') \/ exists l' n', nstep a l' n t n' /\ nplaced base asm n n' /\ crel n' c'.
Proof.
  intros FA BR t ST PL c' E OFF. subst b'. destruct (board_follows base designs asm lib p1 hold BOK ROK NOF NREP RW a n l _ t _ FA BR ST PL) as [(T & _ & X)|(l' & n' & X & Y & Z)].
  - left. split; [exact T | apply cr_off; assumption].
  - right. exists l', n'. split; [exact X|]. split; [exact Y | apply cr_off; assumption].
Qed.

Theorem poll_follows a n l c t c':
  facts a n -> crel n c -> cstep a l c t c' -> cplaced c c' ->
  (t = E0 /\ crel n c') \/ exists l' n', nstep a l' n t n' /\ nplaced base asm n n' /\ crel n' c'.
Proof.
  intros FA CR ST PL. assert (EC: fst n = c_cpu c) by (destruct CR as [? BR|? ? ? ? ? ? ? ? ? ? ? ? BR|]; [exact (proj1 BR) | exact (proj1 BR) | assumption]).
  assert (PLN: forall n', fst n' = c_cpu c' -> nplaced base asm n n').
  { intros n' E. unfold nplaced, n_mem. rewrite EC, E. exact PL. }
  (* a step of the CPU: no poller is at work *)
  assert (AWAY: (forall u, is_unit designs u -> p_on (c_poll c u) = false) \/ exists rs m kk b u j, is_unit designs u /\ asks (c_cpu c) rs m kk b u j /\ p_on (c_poll c u) = true).
  { destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK J ON NF OFF BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY OFF]; [left; exact OFF | right | right];
      exists rs, m, kk, b, u0, j; [auto|]. split; [exists (kd0, f); exact DU|]. split; [exact ASK | exact (proj1 (ready_on _ RY))]. }
  assert (BRO: (forall u, is_unit designs u -> p_on (c_poll c u) = false) -> brel n (under c)).
  { intros OFF. destruct CR as [_ BR | u0 rs m kk b j IU0 ASK J ON NF _ BR | u0 rs m kk b j kd0 f w0 e2 e DU ASK J RY]; [exact BR | exact BR |]. destruct (ready_on _ RY) as [ON _].
    rewrite (OFF u0) in ON by (exists (kd0, f); exact DU). discriminate. }
  inv ST; cbn [c_cpu c_dev c_poll c_pm c_own] in *.
  - destruct AWAY as [OFF|(rs & m & kk & b & u & j & _ & (AT & _) & _)]; [|exfalso; eapply (sd_at_external_nostep DT); eauto].
    eapply cpu_poll; [exact FA | exact (BRO OFF) | eapply b_prog; eassumption | exact PL | reflexivity | exact OFF].
  - destruct AWAY as [OFF|(rs & m & kk & b & u & j & _ & ASK & _)].
    2: { exfalso. pose proof (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ ASK)) as MM. destruct ASK as (AT & _).
         match goal with A: Smallstep.at_external _ _ q, N: ~ mmio_asm _ q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N MM) end. }
    eapply cpu_poll; [exact FA | exact (BRO OFF) | eapply b_lib; eassumption | exact PL | reflexivity | exact OFF].
  - edestruct cycle_poll as [X|(n' & X1 & X2 & X3)]; try eassumption; [left; auto | right].
    exists (Clock u), n'. split; [exact X1|]. split; [apply PLN; cbn [c_cpu]; congruence | exact X3].
  - right. edestruct take_poll as (l' & n' & X1 & X2 & X3); try eassumption. exists l', n'. split; [exact X1|]. split; [apply PLN; exact X2 | exact X3].
  - assert (OFF: forall v, is_unit designs v -> p_on (P v) = false).
    { destruct AWAY as [OFF|(rs0 & m0 & kk0 & b0 & u0 & j0 & _ & ASK & ON)]; [exact OFF|]. exfalso.
      match goal with A: UrsaBoard.asks _ _ s rs m kk b u j |- _ => destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ A ASK) as (_ & _ & -> & _) end. congruence. }
    eapply cpu_poll; [exact FA | exact (BRO OFF) | eapply b_answer with (i := inner (P u) i); try eassumption; apply inner_calm; assumption | exact PL | reflexivity |].
    apply off_same; assumption.
  - assert (OFF: forall v, is_unit designs v -> p_on (P v) = false).
    { destruct AWAY as [OFF|(rs0 & m0 & kk0 & b0 & u0 & j0 & _ & ASK & ON)]; [exact OFF|]. exfalso.
      pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC. destruct ASK as (AT & _).
      match goal with A: Smallstep.at_external _ _ (rs, m), F: Genv.find_symbol _ (mmio_write_ident ?k) = _, Q: rs Asm.PC = _, G: asm_args (mmio_write_sig ?k) rs m = _, U: is_unit _ u |- _ =>
        pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as <- <-; pose proof (access_write p1 _ _ _ _ _ _ _ F Q G) as AC2; destruct U as [x D];
        exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design _ _ _ D) AC2 AC) end. }
    match goal with U: is_unit _ u |- _ => pose proof (OFF u U) as PO end.
    rewrite (inner_off (P u) i PO) in * by assumption.
    eapply cpu_poll; [exact FA | exact (BRO OFF) | eapply b_write; eassumption | exact PL | reflexivity | apply off_same; assumption].
Qed.

(** *** Nothing holds it up *)

Lemma sees_placed a o m m': cpu_sees a o m m' -> placed base m m'.
Proof.
  destruct o as [[[ch za] zd]|]; cbn [UrsaBoard.cpu_sees]; [intros (bl & ofs & _ & _ & ST) | intros ->; apply placed_refl].
  constructor.
  - intros b o NV LV. destruct NV. apply (Mem.store_valid_block_2 _ _ _ _ _ _ ST). exact (Mem.perm_valid_block _ _ _ _ _ LV).
  - intros b1 o1 b2 o2 NV _ LV _. destruct NV. apply (Mem.store_valid_block_2 _ _ _ _ _ _ ST). exact (Mem.perm_valid_block _ _ _ _ _ LV).
Qed.

(** The CPU can take the answer that the poller keeps. *)
Lemma can_take a n u rs m kk b j kd f w e2 e s W P pm o:
  facts a n -> dunit_of designs u = Some (kd, f) -> asks s rs m kk b u j -> Int.unsigned j = 1 -> fst n = s ->
  snd n u = existT _ kd e2 -> port_rel kd e2 e -> kept kd e (with_mem kd w pm) m (p_val (P u)) o -> W u = existT _ kd w ->
  exists rs1 m1 kk1 b1 j1 m' s', asks s rs1 m1 kk1 b1 u j1 /\ Int.unsigned j1 = 1 /\ cpu_sees a o m1 m' /\ placed base (asm_mem (snd s)) (asm_mem (snd s')) /\
    Smallstep.after_external L s (asm_ret (mmio_read_sig kk1) (decode base kk1 (prov_at j1 a) (p_answer (P u))) rs1, m') s'.
Proof.
  intros FA DU ASK J EC PU PR K WU. pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC. pose proof ASK as (AT & _).
  assert (ATN: Smallstep.at_external L (fst n) (rs, m)) by (rewrite EC; exact AT).
  assert (GO: forall kk1 b1 m' s1 v, asks s rs m kk1 b1 u j -> cpu_sees a o m m' -> Smallstep.after_external L s (asm_ret (mmio_read_sig kk1) v rs, m') s1 ->
             exists rs1 m1 kk1 b1 j1 m' s', asks s rs1 m1 kk1 b1 u j1 /\ Int.unsigned j1 = 1 /\ cpu_sees a o m1 m' /\ placed base (asm_mem (snd s)) (asm_mem (snd s')) /\
               Smallstep.after_external L s (asm_ret (mmio_read_sig kk1) (decode base kk1 (prov_at j1 a) (p_answer (P u))) rs1, m') s').
  { intros kk1 b1 m' s1 v ASK1 SE AF. destruct (after_any asm p1 _ _ _ (decode base kk1 (prov_at j a) (p_answer (P u))) _ _ _ AF) as (s2 & AF2).
    exists rs, m, kk1, b1, j, m', s2. split; [exact ASK1|]. split; [exact J|]. split; [exact SE|]. split; [|exact AF2].
    destruct (ext_mem asm p1 _ _ _ _ AT AF2) as [E1 E2]. cbn [asm_mem snd] in E1, E2. rewrite E1, E2. exact (sees_placed _ _ _ _ SE). }
  inversion K as [IM BY Q SH EO|ch src nx za zd pm0 IM BY MS ST Q V EO]; subst o.
  - pose proof Q as [R PO WA RE X PS JW].
    pose proof (not_at_store base designs asm lib p1 RW a n rs m u j kd f e2 e _ FA ATN AC DU PU PR PS PO JW) as NS.
    destruct (fc_step _ _ _ _ _ _ _ FA) as [(x & r & _ & F)|(l & t & n' & NC & STP)]; [exfalso; exact (sd_final_noext DT _ _ _ F ATN)|].
    destruct n as [s0 p]. cbn [fst snd] in *. subst s0. inv STP.
    + exfalso. eapply (sd_at_external_nostep DT); eauto.
    + exfalso. match goal with A: Smallstep.at_external _ _ ?q, N: ~ mmio_asm _ ?q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N (access_mmio _ _ _ _ _ AC)) end.
    + destruct (NC u0 eq_refl).
    + destruct (NC u0 eq_refl).
    + match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
      match goal with F: Genv.find_symbol _ (mmio_read_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_read_sig ?k) rs m = _ |- _ => pose proof (access_read p1 _ _ _ _ _ _ F P A) as AC2 end.
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u0. pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst i.
      eapply GO with (m' := m); [repeat split; eassumption | reflexivity | eassumption].
    + exfalso. match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
      match goal with F: Genv.find_symbol _ (mmio_write_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_write_sig ?k) rs m = _ |- _ => pose proof (access_write p1 _ _ _ _ _ _ _ F P A) as AC2 end.
      exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design _ _ _ DU) AC2 AC).
    + exfalso. match goal with A: Smallstep.at_external _ _ ?q |- _ => pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ; injection EQ as -> -> end.
      match goal with F: Genv.find_symbol _ (mmio_read_ident ?k) = _, P: rs Asm.PC = _, A: asm_args (mmio_read_sig ?k) rs m = _ |- _ => pose proof (access_read p1 _ _ _ _ _ _ F P A) as AC2 end.
      pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u0. pose proof (access_idx p1 _ _ _ _ _ _ AC2 AC). subst i.
      apply NS. split; [assumption|]. split; [assumption | congruence].
  - pose proof ST as (RDY & KPO & RT & SR & _).
    destruct (words_store base designs asm lib p1 RW a n rs m u j kd f e2 e ch src nx FA ATN AC J DU PU PR RDY KPO) as (kk1 & b1 & za1 & zd1 & bl & ofs & m' & s1 & F & PC & AR1 & (_ & _ & RT1 & SR1 & _) & PE & V0 & MST & AF).
    assert (za1 = za) by congruence. assert (zd1 = zd) by congruence. subst za1 zd1. rewrite EC in AF.
    eapply GO; [exact (conj AT (conj F (conj PC AR1))) | exists bl, ofs; split; [exact PE | split; [exact V0 | exact MST]] | exact AF].
Qed.

(** Every wrapper can have its next cycle, with any inputs that the CPU and
    the memory's bus can give.  So a read of the status can come in any cycle,
    and is answered in it. *)
Theorem poll_clocks_label a n c u kd w i:
  facts a n -> crel n c -> is_unit designs u -> c_dev c u = existT _ kd w -> calm i -> by_cpu (c_cpu c) u i ->
  (* the CPU makes one read at a time *)
  (p_on (c_poll c u) = false -> c_reading (snd (fst w)) = true -> i_ar i = false) ->
  let S' := wcycle kd (inner (c_poll c u) i) (with_mem kd w (c_pm c)) in
  exists l c', (l = Clock u \/ l = Cpu) /\ cstep a l c E0 c' /\ cplaced c c' /\
    c_dev c' u = existT _ kd (parts_of kd S') /\ c_poll c' u = p_next (c_reading (snd (fst w))) (shown kd w) i (c_poll c u) /\ c_pm c' = s_m _ S'.
Proof.
  intros FA CR IU WU CA BC ONE S'. destruct c as [s W P pm o]. cbn [c_cpu c_dev c_poll c_pm c_own] in *.
  destruct (p_ready (P u) && polled i) eqn:TAKE.
  - (* the CPU gets its answer *)
    apply andb_prop in TAKE as [RY PI]. destruct (ready_on _ RY) as (ON & FU & _). pose proof PI as PI2. apply andb_prop in PI2 as [AR _].
    destruct (BC AR) as (rs & m & kk & b & j & ASK & _ & IX).
    destruct CR as [OFF BR | u0 rs0 m0 kk0 b0 j0 IU0 ASK0 J ON0 NF OFF BR | u0 rs0 m0 kk0 b0 j0 kd0 f w0 e2 e DU ASK0 J _ OFF EC WU0 PU PR OT K]; cbn [c_cpu c_dev c_poll c_pm c_own under] in *.
    { rewrite (OFF u IU) in ON. discriminate. }
    { destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK0) as (_ & _ & -> & _). congruence. }
    destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK0) as (-> & -> & -> & ->).
    rewrite WU in WU0. pose proof (f_equal (@projT1 _ _) WU0) as EK. cbn [projT1] in EK. subst kd0. apply Eqdep.EqdepTheory.inj_pair2 in WU0. subst w0.
    destruct (can_take a n u rs m kk b j kd f w e2 e s W P pm o FA DU ASK J EC PU PR K WU) as (rs1 & m1 & kk1 & b1 & j1 & m' & s' & ASK1 & J1 & SE & PL & AF).
    destruct (asks_same _ _ _ _ _ _ _ _ _ _ _ _ _ ASK ASK1) as (-> & -> & _ & ->).
    exists Cpu. eexists. split; [right; reflexivity|]. split; [eapply c_take; try eassumption|]. cbn [c_dev c_poll c_pm]. split; [exact PL|]. rewrite bupd_same, qupd_same. auto.
  - destruct (c_reading (snd (fst w)) && negb (p_on (P u))) eqn:DIR.
    + (* another register *)
      apply andb_prop in DIR as [RD PO]. apply negb_true_iff in PO. pose proof (ONE PO RD) as AR.
      assert (BR: brel n (under (mkc s W P pm o))).
      { destruct CR as [OFF BR | u0 rs0 m0 kk0 b0 j0 IU0 ASK0 J ON0 NF OFF BR | u0 rs0 m0 kk0 b0 j0 kd0 f w0 e2 e DU ASK0 J RY0 OFF EC WU0 PU PR OT K]; [exact BR | exact BR |]. exfalso.
        cbn [c_cpu c_dev c_poll c_pm c_own] in *. assert (NE: u <> u0) by (intros ->; destruct (ready_on _ RY0) as [X _]; congruence). destruct (other_stays _ W pm u0 u kd w (inner (P u) i) OT NE IU WU (inner_calm _ _ CA) ltac:(unfold inner; rewrite PO, AR; reflexivity)) as (_ & _ & X & _). congruence. }
      destruct (board_clocks base designs asm lib p1 hold RW a n _ u kd w (inner (P u) i) FA BR IU WU (inner_calm _ _ CA)) as (l & b' & ST & LAB & _).
      { unfold inner. rewrite PO, AR. discriminate. }
      unfold under in ST, BR. cbn [c_cpu c_dev c_pm c_own] in ST, BR.
      (* the CPU is at this read *)
      assert (AT: exists rs m j, Smallstep.at_external L s (rs, m) /\ access (rs, m) u j None).
      { destruct BR as [_ [(_ & _ & _ & Q)|(u1 & kd1 & f1 & w1 & e2 & e & rs & m & j & _ & _ & _ & _ & AT & AC & _ & OT & _)]]; cbn [b_cpu b_dev] in *.
        - exfalso. pose proof IU as [[kd0 f0] DU]. destruct (Q u kd0 f0 I DU) as (w0 & e2 & e & A & _ & _ & QQ). rewrite WU in A. pose proof (f_equal (@projT1 _ _) A) as EK. cbn [projT1] in EK. subst kd0.
          apply Eqdep.EqdepTheory.inj_pair2 in A. subst w0. pose proof (qu_read _ _ _ (QQ pm)) as X. change (c_reading (snd (fst w)) = false) in X. congruence.
        - destruct (Int.eq_dec u u1) as [->|NE]; [eauto|]. exfalso.
          destruct (other_stays _ W pm u1 u kd w (inner (P u) i) OT NE IU WU (inner_calm _ _ CA) ltac:(unfold inner; rewrite PO, AR; reflexivity)) as (_ & _ & X & _). congruence. }
      destruct AT as (rs0 & m0 & j0 & AT & AC).
      assert (X: exists rs m kk b j bits m' s', asks s rs m kk b u j /\ plat (existT _ kd (fst (fst (fst w)))) = Some bits /\ cpu_sees a o m m' /\
                   Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) bits) rs, m') s').
      { inv ST.
        - exfalso. eapply (sd_at_external_nostep DT); eauto.
        - exfalso. match goal with A: Smallstep.at_external _ _ q, N: ~ mmio_asm _ q |- _ => rewrite (sd_at_external_determ DT _ _ _ A AT) in N; exact (N (access_mmio _ _ _ _ _ AC)) end.
        - exfalso. assert (u0 = u) by (destruct LAB as [LAB|(j1 & bits & LAB)]; [injection LAB as LAB; exact LAB | unfold read_label in LAB; destruct (Z.eqb (Int.unsigned j1) (kreg_index KRstatus) && Z.eqb bits st_busy); discriminate LAB]). subst u0.
          match goal with A: W u = existT _ kd0 w0, C: c_reading (snd (fst w0)) = false |- _ => rewrite WU in A; pose proof (f_equal (@projT1 _ _) A) as EK; cbn [projT1] in EK; subst kd0;
            apply Eqdep.EqdepTheory.inj_pair2 in A; subst w0; congruence end.
        - match goal with A: UrsaBoard.asks _ _ s _ _ _ _ _ _ |- _ => pose proof A as ASK end. pose proof (asks_access _ _ _ _ _ _ _ _ _ ASK) as AC2. pose proof ASK as (AT2 & _).
          pose proof (sd_at_external_determ DT _ _ _ AT AT2) as EQ. injection EQ as <- <-. pose proof (names_same _ _ _ (access_arg p1 _ _ _ _ AC2) (access_arg p1 _ _ _ _ AC)). subst u0.
          match goal with A: W u = existT _ kd0 w0 |- _ => rewrite WU in A; pose proof (f_equal (@projT1 _ _) A) as EK; cbn [projT1] in EK; subst kd0; apply Eqdep.EqdepTheory.inj_pair2 in A; subst w0 end.
          do 8 eexists. eauto.
        - exfalso. match goal with A: Smallstep.at_external _ _ (?rs1, ?m1), F: Genv.find_symbol _ (mmio_write_ident ?k) = _, Q: ?rs1 Asm.PC = _, G: asm_args (mmio_write_sig ?k) ?rs1 ?m1 = _ |- _ =>
            pose proof (access_write p1 _ _ _ _ _ _ _ F Q G) as AC2; pose proof (sd_at_external_determ DT _ _ _ A AT) as EQ end. injection EQ as -> ->.
          destruct IU as [x D]. exact (read_or_write designs p1 RW _ _ _ _ _ _ (some_design _ _ _ D) AC2 AC). }
      clear AT AC. destruct X as (rs & m & kk & b & j & bits & m' & s' & ASK & BT & SE & AF).
      exists Cpu. eexists. split; [right; reflexivity|]. split; [eapply c_answer; try eassumption|]. cbn [c_dev c_poll c_pm]. rewrite bupd_same, qupd_same, RD. split; [|auto].
      destruct ASK as (AT & _). destruct (ext_mem asm p1 _ _ _ _ AT AF) as [E1 E2]. unfold cplaced, c_mem. cbn [c_cpu asm_mem snd] in *. rewrite E1, E2. exact (sees_placed _ _ _ _ SE).
    + exists (Clock u). eexists. split; [left; reflexivity|]. split; [eapply c_cycle; try eassumption|].
      * intros RD. rewrite RD in DIR. cbn [andb] in DIR. apply negb_false_iff in DIR. exact DIR.
      * intros PI. rewrite PI, andb_true_r in TAKE. exact TAKE.
      * cbn [c_dev c_poll c_pm]. rewrite bupd_same, qupd_same. split; [apply placed_refl | auto].
Qed.

Theorem poll_clocks a n c u kd w i:
  facts a n -> crel n c -> is_unit designs u -> c_dev c u = existT _ kd w -> calm i -> by_cpu (c_cpu c) u i ->
  (* the CPU makes one read at a time *)
  (p_on (c_poll c u) = false -> c_reading (snd (fst w)) = true -> i_ar i = false) ->
  let S' := wcycle kd (inner (c_poll c u) i) (with_mem kd w (c_pm c)) in
  exists l c', cstep a l c E0 c' /\ cplaced c c' /\
    c_dev c' u = existT _ kd (parts_of kd S') /\ c_poll c' u = p_next (c_reading (snd (fst w))) (shown kd w) i (c_poll c u) /\ c_pm c' = s_m _ S'.
Proof.
  intros FA CR IU WU CA BC ONE S'. destruct (poll_clocks_label a n c u kd w i FA CR IU WU CA BC ONE) as (l & c' & _ & X). exists l, c'. exact X.
Qed.

(** The CPU is at the end, or can go on, or reads a register of a unit. *)
Theorem poll_cpu a n c: facts a n -> crel n c ->
  (forall q u j v, Smallstep.at_external L (c_cpu c) q -> access q u j (Some v) -> window (Int.unsigned j)) ->
  (exists i, cfinal c i) \/ (exists t c', cstep a Cpu c t c' /\ cplaced c c') \/
  (exists rs m kk b u j, asks (c_cpu c) rs m kk b u j /\ is_unit designs u) \/ no_space base designs false asm lib p1 a n.
Proof.
  intros FA CR WIN. destruct CR as [OFF BR | u0 rs m kk b j IU0 ASK | u0 rs m kk b j kd0 f w0 e2 e DU ASK].
  2: { right. right. left. exists rs, m, kk, b, u0, j. auto. }
  2: { right. right. left. exists rs, m, kk, b, u0, j. split; [exact ASK | exists (kd0, f); exact DU]. }
  destruct (board_cpu base designs asm lib p1 hold RW a n (under c) FA BR WIN) as [X|[(t & b' & ST & PL)|[X|X]]]; auto. destruct c as [s W P pm o]. unfold under in ST, PL. cbn [c_cpu c_dev c_poll c_pm c_own] in *.
  inv ST.
  - right. left. eexists t, _. split; [eapply c_prog; eassumption | exact PL].
  - right. left. eexists t, _. split; [eapply c_lib; eassumption | exact PL].
  - right. right. left. do 6 eexists. split; eassumption.
  - right. left. match goal with U: is_unit _ u |- _ => pose proof (OFF u U) as PO end.
    eexists E0, _. split; [eapply c_write; try eassumption | exact PL].
Qed.

End BOARD.

(** ** Runs *)

Section RUNS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.

(** What has happened, and which words are addresses, as in [UrsaBoard]. *)
Inductive chist : Type :=
  | CStart (c: cstate asm)
  | CThen (h: chist) (l: label) (t: trace) (c: cstate asm).
Definition cnow (h: chist) : cstate asm := match h with CStart c => c | CThen _ _ _ c => c end.
Definition cstrategy : Type := chist -> prov.

Inductive chstep (pi: cstrategy) : chist -> trace -> chist -> Prop :=
  | chstep_intro h l t c: cstep base designs asm lib p1 hold (pi h) l (cnow h) t c -> cplaced base asm (cnow h) c -> chstep pi h t (CThen h l t c).

(** The program next to units that run while it polls. *)
Definition polling (pi: cstrategy) : Closed.semantics :=
  {| Closed.state := chist;
     Closed.genvtype := unit;
     Closed.step _ := chstep pi;
     Closed.initial_state h := exists c, h = CStart c /\ cinit base designs asm p1 c;
     Closed.final_state h i := cfinal asm p1 (cnow h) i;
     Closed.globalenv := tt;
     Closed.symbolenv := Genv.symboltbl (erased p1) |}.

Hypothesis BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true.
Hypothesis ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true.
Hypothesis NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true.
Hypothesis NREP: forall kd f, In (kd, f) designs -> list_norepet (kd_regs kd).
Hypothesis RW: designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2.

Variable pw: strategy asm.
Notation WS := (words base designs false asm lib p1 pw).
Notation crel := (crel base designs asm p1).
Notation facts := (facts base designs asm lib p1).
Hypothesis PORTS: forall h0, Closed.initial_state WS h0 -> forall u kd f e', dunit_of designs u = Some (kd, f) -> snd (now asm h0) u = existT _ kd e' -> exists e, port_rel kd e' e.
Hypothesis FACTS: forall h0 t h, Closed.initial_state WS h0 -> star (Closed.step WS) tt h0 t h -> facts (pw h) (now asm h).

(** The run of [words] that a run stands for. *)
Fixpoint beside (h: chist) : option (hist asm) :=
  match h with
  | CStart c => choose (fun w => Closed.initial_state WS w /\ crel (now asm w) c)
  | CThen h l t c =>
      match beside h with
      | Some w => choose (fun w' => ((w' = w /\ t = E0) \/ Closed.step WS tt w t w') /\ crel (now asm w') c)
      | None => None
      end
  end.

Definition on_polling : cstrategy := fun h => match beside h with Some w => pw w | None => None end.

Lemma beside_init h: Closed.initial_state (polling on_polling) h -> exists w, beside h = Some w /\ Closed.initial_state WS w /\ crel (now asm w) (cnow h).
Proof.
  intros (c & -> & I & OFF). cbn [beside cnow].
  destruct (shadow_init base designs asm lib p1 hold pw PORTS (BStart asm (under asm c))) as (w & _ & IW & BR); [exists (under asm c); auto|].
  destruct (choose_some (fun w => Closed.initial_state WS w /\ crel (now asm w) c)) as (w' & C & X); [|exists w'; auto].
  exists w. split; [exact IW|]. apply cr_off; [auto | exact BR].
Qed.

Lemma beside_step h t h' w: beside h = Some w -> crel (now asm w) (cnow h) -> facts (pw w) (now asm w) -> Closed.step (polling on_polling) tt h t h' ->
  exists w', beside h' = Some w' /\ ((w' = w /\ t = E0) \/ Closed.step WS tt w t w') /\ crel (now asm w') (cnow h').
Proof.
  intros SH CR FA ST. cbn in ST. inv ST. cbn [cnow beside]. rewrite SH.
  match goal with X: cstep _ _ _ _ _ _ _ _ _ _ _, PL: cplaced _ _ _ _ |- _ => unfold on_polling in X; rewrite SH in X;
    pose proof (poll_follows base designs asm lib p1 hold BOK ROK NOF NREP RW _ _ _ _ _ _ FA CR X PL) as F end.
  apply choose_some. destruct F as [(-> & B)|(l' & n' & X & PL & B)].
  - exists w. auto.
  - exists (Then asm w l' t n'). split; [right; exists l'; constructor; assumption | exact B].
Qed.

Theorem beside_run h0 t h: star (Closed.step (polling on_polling)) tt h0 t h -> forall w0 wi t0, beside h0 = Some w0 -> crel (now asm w0) (cnow h0) ->
  Closed.initial_state WS wi -> star (Closed.step WS) tt wi t0 w0 ->
  exists w, beside h = Some w /\ star (Closed.step WS) tt wi (t0 ** t) w /\ crel (now asm w) (cnow h).
Proof.
  induction 1 as [h|h1 t1 h2 t2 h3 t ST _ IH E]; intros w0 wi t0 SH CR IW RW0; [exists w0; rewrite E0_right; auto|].
  destruct (beside_step _ _ _ _ SH CR (FACTS _ _ _ IW RW0) ST) as (w1 & S1 & X & B1). subst t.
  destruct X as [(-> & ->)|X].
  - destruct (IH w0 wi t0 S1 B1 IW RW0) as (w & A & B & C). exists w. auto.
  - destruct (IH w1 wi (t0 ** t1) S1 B1 IW) as (w & A & B & C); [eapply star_right; eauto|]. exists w. rewrite <- Eapp_assoc. auto.
Qed.

End RUNS.

(** What one can say of a run, after events [t], at [h]. *)
Record faithful_polling (src: Closed.semantics) base designs asm lib p1 hold (pi: cstrategy asm) (t: trace) (h: chist asm) : Prop := {
  (** the events so far are the source's *)
  fp_events: exists beh, program_behaves src beh /\ behavior_prefix t beh;
  (** if the program has ended, the source ends so *)
  fp_end: forall r, cfinal asm p1 (cnow asm h) r -> program_behaves src (Terminates t r);
  (** if not, the CPU can go on, or is at a read of a unit's register, or
      needs a block of memory for which there is no room *)
  fp_cpu: (forall q u j v, Smallstep.at_external (Asm.semantics asm (Genv.symboltbl (erased p1))) (c_cpu asm (cnow asm h)) q ->
             access p1 q u j (Some v) -> window (Int.unsigned j)) ->
    (exists i, cfinal asm p1 (cnow asm h) i) \/
    (exists t' c', cstep base designs asm lib p1 hold (pi h) Cpu (cnow asm h) t' c' /\ cplaced base asm (cnow asm h) c') \/
    (exists rs m kk b u j, asks asm p1 (c_cpu asm (cnow asm h)) rs m kk b u j /\ is_unit designs u) \/
    exists a n, fst n = c_cpu asm (cnow asm h) /\ no_space base designs false asm lib p1 a n;
  (** each wrapper can always have its next clock cycle, whether the CPU reads
      in it or not, and whatever the memory's bus does.  So a read of the
      status can come in any cycle, and has its answer in that cycle:
      [p_answer] *)
  fp_clock: forall u kd w i, is_unit designs u -> c_dev asm (cnow asm h) u = existT _ kd w -> calm i -> by_cpu asm p1 (c_cpu asm (cnow asm h)) u i ->
    let p := c_poll asm (cnow asm h) u in
    (p_on p = false -> c_reading (snd (fst w)) = true -> i_ar i = false) ->
    let S' := wcycle hold kd (inner p i) (with_mem kd w (c_pm asm (cnow asm h))) in
    exists l c', cstep base designs asm lib p1 hold (pi h) l (cnow asm h) E0 c' /\ cplaced base asm (cnow asm h) c' /\
      c_dev asm c' u = existT _ kd (parts_of kd S') /\ c_poll asm c' u = p_next (c_reading (snd (fst w))) (shown kd w) i p /\ c_pm asm c' = s_m _ S';
  (** when no store of a unit is on its way, the flat memory holds the
      CPU's *)
  fp_memory: c_own asm (cnow asm h) = None -> image base (c_mem asm (cnow asm h)) (c_pm asm (cnow asm h))
}.

Theorem ursa_board_polling opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold, let src := source_c lib p in
      (forall beh, program_behaves src beh -> not_wrong beh) ->
      exists pi: cstrategy asm, let B := polling base designs asm lib p1 hold pi in
        forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
          faithful_polling src base designs asm lib p1 hold pi t h.
Proof.
  intros PV T OKS.
  assert (BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true) by (intros kd f IN; exact (proj1 (OKS _ _ IN))).
  assert (ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true) by (intros kd f IN; exact (proj1 (proj2 (OKS _ _ IN)))).
  assert (NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true) by (intros kd f IN; exact (proj2 (proj2 (OKS _ _ IN)))).
  destruct (words_facts opts p asm designs PV T BOK) as (p1 & P1 & X). exists p1. split; [exact P1|]. intros base lib hold src SAFE.
  destruct (X base lib SAFE) as (NREP & RW & pw & PORTS & FA). cbv zeta in PORTS, FA.
  exists (on_polling base designs asm lib p1 pw). intros B h0 t h I ST.
  assert (FC: forall w0 t0 w, Closed.initial_state (words base designs false asm lib p1 pw) w0 -> star (Closed.step (words base designs false asm lib p1 pw)) tt w0 t0 w ->
            facts base designs asm lib p1 (pw w) (now asm w)) by (intros w0 t0 w I0 S0; exact (proj2 (FA _ _ _ I0 S0))).
  destruct (beside_init base designs asm lib p1 hold pw PORTS h0 I) as (w0 & S0 & IW & B0).
  destruct (beside_run base designs asm lib p1 hold BOK ROK NOF NREP RW pw FC h0 t h ST w0 w0 E0 S0 B0 IW (star_refl _ _ _)) as (w & SH & RW1 & CR).
  destruct (FA _ _ _ IW RW1) as [[A E _ _ _] FW]. change (E0 ** t) with t in *.
  assert (PI: on_polling base designs asm lib p1 pw h = pw w) by (unfold on_polling; rewrite SH; reflexivity).
  assert (EC: fst (now asm w) = c_cpu asm (cnow asm h)) by (destruct CR as [? BR|? ? ? ? ? ? ? ? ? ? ? ? BR|]; [exact (proj1 BR) | exact (proj1 BR) | assumption]).
  constructor.
  - exact A.
  - intros r (rr & F1 & F2). apply E. exists rr. split; [exact F1|]. rewrite EC. exact F2.
  - intros WIN. rewrite PI. destruct (poll_cpu base designs asm lib p1 hold RW (pw w) _ _ FW CR WIN) as [C|[C|[C|C]]]; auto.
    right. right. right. exists (pw w), (now asm w). split; [exact EC | exact C].
  - intros u kd ww i IU WU CA BC q ONE S'. rewrite PI. exact (poll_clocks base designs asm lib p1 hold BOK RW (pw w) _ _ u kd ww i FW CR IU WU CA BC ONE).
  - intros O.
    assert (OLD: brel base designs asm p1 (now asm w) (under asm (cnow asm h)) -> image base (c_mem asm (cnow asm h)) (c_pm asm (cnow asm h))).
    { intros [_ [(_ & IM & _)|(u & kd & f & ww & e2 & e & rs & m & j & _ & _ & _ & _ & AT & _ & _ & _ & PH)]]; [exact IM|].
      unfold c_mem. change (c_cpu asm (cnow asm h)) with (b_cpu asm (under asm (cnow asm h))). rewrite (at_mem asm _ _ _ AT). inversion PH; try (unfold under in *; cbn [b_own] in *; congruence); assumption. }
    destruct CR as [_ BR|u0 rs m kk b j _ _ _ _ _ _ BR|u0 rs m kk b j kd f ww e2 e _ (AT & _) _ _ _ _ _ _ _ _ K]; [exact (OLD BR) | exact (OLD BR) |].
    unfold c_mem. rewrite (at_mem asm _ _ _ AT). rewrite O in K. inversion K; assumption.
Qed.
