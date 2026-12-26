(** * Ursa Major: the board of netlists does not wait for ever

    [UrsaBoardNet.ursa_board_net] is about finite runs.  Here are the
    infinite ones ([ursa_board_net_runs]): if they are fair ([fair_net]), what
    they do is a behavior of the source.  Each run of this board is one of
    [UrsaBoard.board] with the same labels, and that is fair then
    ([fair_same]); so [ursa_board_runs_backed] says it.

    Fair is as in [UrsaBoardEndless.fair_board], in terms of the registers
    of the wrapper's netlist, and one more thing: a write of the CPU does not
    wait for ever for [s_bvalid] of the last one, which goes down when the CPU's
    side of the bus takes the response.  [net_run_exists]: if the program does
    not end, there is such a run. *)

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
Require Import UrsaBoard UrsaOneReq UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires.
Import ListNotations.
Local Open Scope Z_scope.
Require Import UrsaBoardCT UrsaAdapterLive UrsaBoardEndless UrsaBoardNet.

Section ORDER.
Context {ORD: load_order}.

(** ** What a wrapper's registers say *)

Section WRAPPER.

Variable hold: Z.
Variable kd: kdesign.
Variable single: bool.
Notation D := (wrap (load_codes kd) (kd_stores kd) hold true true single).
Notation reg w r := (reg_of D (snd (fst (w: netdev hold kd single))) r).

(** It has accepted a read of the CPU, and not answered it. *)
Definition net_pending (w: netdev hold kd single) : Prop := on (reg w (rg R_waiting)) = true \/ on (reg w (rg R_reading)) = true.

(** What it wants from the memory's bus: [wants]. *)
Definition net_wants (w: netdev hold kd single) : option want :=
  if Z.eqb (reg w KRpc) (fcode READ) then Some (if on (reg w (rg R_arv)) then ReadTaken else ReadAnswer)
  else if Z.eqb (reg w KRpc) (fcode WRITE) then Some (if on (reg w (rg R_awv)) then AddrTaken else if on (reg w (rg R_wv)) then DataTaken else WriteAnswer)
  else None.

Lemma state_ok w S f: stands hold kd single w S f ->
  (net_pending w <-> c_waiting (s_c _ S) = true \/ c_reading (s_c _ S) = true) /\ net_wants w = wants (s_r _ S).
Proof.
  intros [_ _ H _ _]. destruct (held_krel hold kd single _ _ _ H) as (st & K & MR & CR & _). unfold net_pending, net_wants, wants.
  rewrite !(reg_krel _ st) by (exact K || reflexivity || (apply mapped_rg; rewrite !in_app_iff; cbn [In]; tauto)).
  rewrite (cr_waiting _ _ _ CR), (cr_reading _ _ _ CR), (mr_fsm _ _ _ MR), (mr_arv _ _ _ MR), (mr_awv _ _ _ MR), (mr_wv _ _ _ MR), !on_b2z.
  split; [reflexivity|]. destruct (r_fsm (s_r _ S)); reflexivity.
Qed.

End WRAPPER.

(** ** Fair runs *)

(** A step of a run ([nhstep]), with its label. *)
Inductive net_run_step base designs asm lib p1 hold single (pi: nhist asm hold single -> prov) (l: label) : nhist asm hold single -> trace -> nhist asm hold single -> Prop :=
  | net_run_step_intro h t b: net_step base designs asm lib p1 hold single (pi h) l (nnow _ _ _ h) t b -> net_placed base asm hold single (nnow _ _ _ h) b ->
      net_run_step base designs asm lib p1 hold single pi l h t (NThen _ _ _ h l t b).

Section FAIR.

Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Notation nbstate := (nbstate asm hold single).
Notation L := (Asm.semantics asm (Genv.symboltbl (erased p1))).

Definition dev_pending (b: nbstate) (u: int) : Prop := net_pending _ _ _ (projT2 (n_dev _ _ _ b u)).
Definition dev_wants (b: nbstate) (u: int) : option want := net_wants _ _ _ (projT2 (n_dev _ _ _ b u)).
Definition dev_bvalid (b: nbstate) (u: int) : bool := s_bvalid _ _ _ (projT2 (n_dev _ _ _ b u)).
(** The CPU is at a read of a register of unit [u]; at a write. *)
Definition net_asks (b: nbstate) (u: int) : Prop := is_unit designs u /\ exists rs m kk bb j, asks asm p1 (n_cpu _ _ _ b) rs m kk bb u j.
Definition net_writes (b: nbstate) (u: int) : Prop := is_unit designs u /\ exists q j v, Smallstep.at_external L (n_cpu _ _ _ b) q /\ access p1 q u j (Some v).

(** A run: the states [y], and the label of the step from each one.  Again and
    again:
    - the CPU has a step, if it is not at a read of a unit, or at a write that
      waits for the response to the last one to be taken;
    - it is not at such a write;
    - a read is accepted by the wrapper, if there is one;
    - the wrapper has a clock cycle, if it has accepted one;
    - the memory's bus has done what the wrapper wants, if it wants something. *)
Record fair_net (y: nat -> nhist asm hold single) (lb: nat -> label) : Prop := {
  net_fair_cpu: often (fun i => let b := nnow _ _ _ (y i) in cpu_moves (lb i) \/ (exists u, net_asks b u) \/ exists u, net_writes b u /\ dev_bvalid b u = true);
  net_fair_response: forall u, often (fun i => let b := nnow _ _ _ (y i) in net_writes b u -> dev_bvalid b u = false);
  net_fair_ask: forall u, often (fun i => let b := nnow _ _ _ (y i) in net_asks b u -> dev_pending b u);
  net_fair_clock: forall u, is_unit designs u -> often (fun i => dev_pending (nnow _ _ _ (y i)) u -> lb i = Clock u \/ cpu_moves (lb i));
  net_fair_bus: forall u c, is_unit designs u -> often (fun i => dev_wants (nnow _ _ _ (y i)) u <> Some c)
}.

End FAIR.

End ORDER.

Section ORDERED.
Context {ORD: load_order}.

Section BOARD.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Hypothesis CK: checked designs hold single.
Notation L := (Asm.semantics asm (Genv.symboltbl (erased p1))).
Notation nnow := (nnow asm hold single).
Notation nrel := (nrel designs asm hold single).
Notation bnow := (bnow asm).
Notation net_step := (net_step base designs asm lib p1 hold single).
Notation net_asks := (net_asks designs asm p1 hold single).
Notation net_writes := (net_writes designs asm p1 hold single).
Notation dev_pending := (dev_pending asm hold single).
Notation dev_wants := (dev_wants asm hold single).
Notation dev_bvalid := (dev_bvalid asm hold single).

(** ** It is the same as for [board] *)

Lemma asks_same b c u: nrel b c -> net_asks b u <-> cpu_asks designs asm p1 c u.
Proof. intros R. unfold UrsaBoardNetEndless.net_asks, cpu_asks. rewrite (nr_cpu _ _ _ _ _ _ R). reflexivity. Qed.

Lemma dev_same b c u: nrel b c -> is_unit designs u -> (dev_pending b u <-> pending asm c u) /\ dev_wants b u = wants (fsm_of asm c u).
Proof.
  intros R [[kd g] DU]. destruct (nr_dev _ _ _ _ _ _ R u kd g DU) as (w & wb & f & A & B & ST).
  unfold UrsaBoardNetEndless.dev_pending, UrsaBoardNetEndless.dev_wants, pending, side_of, fsm_of. rewrite A, B. cbn [projT2].
  exact (state_ok _ _ _ _ _ _ ST).
Qed.

Section RUNS.

Variable pi: bstrategy asm.
Notation B := (board base designs asm lib p1 hold pi).
Notation pn := (on_nets base designs asm lib p1 hold single pi).
Notation N := (net_board base designs asm lib p1 hold single pn).
Notation run_step := (run_step base designs asm lib p1 hold pi).
Notation net_run_step := (net_run_step base designs asm lib p1 hold single pn).
Notation behind := (behind base designs asm lib p1 hold single pi).

Lemma run_inv l h t h': net_run_step l h t h' -> exists b, h' = NThen _ _ _ h l t b /\ net_step (pn h) l (nnow h) t b /\ net_placed base asm hold single (nnow h) b.
Proof. intros S1. inversion S1; subst. eauto. Qed.

(** The runs of [board] behind an infinite run. *)
Theorem behind_run (y: nat -> nhist asm hold single) tr lb: Closed.initial_state N (y O) -> (forall i, net_run_step (lb i) (y i) (tr i) (y (S i))) ->
  exists w: nat -> bhist asm, Closed.initial_state B (w O) /\ (forall i, run_step (lb i) (w i) (tr i) (w (S i))) /\ forall i, nrel (nnow (y i)) (bnow (w i)).
Proof.
  intros (b & Y0 & I) ST. destruct (behind_start base designs asm lib p1 hold single pi b I) as (w0 & C0 & I0 & R0).
  set (w := fun i => match behind (y i) with Some x => x | None => w0 end). exists w.
  assert (NX: forall i x, behind (y i) = Some x -> nrel (nnow (y i)) (bnow x) -> exists x', behind (y (S i)) = Some x' /\ run_step (lb i) x (tr i) x' /\ nrel (nnow (y (S i))) (bnow x')).
  { intros i x BH R. destruct (run_inv _ _ _ _ (ST i)) as (b' & E3 & S2 & PL).
    destruct (behind_next base designs asm lib p1 hold single CK pi _ _ _ _ _ BH R S2 PL) as (x' & BH' & (c & BS & BP & ->) & R'). rewrite E3. eexists. split; [exact BH'|]. split; [constructor; assumption | exact R']. }
  assert (ALL: forall i, behind (y i) = Some (w i) /\ nrel (nnow (y i)) (bnow (w i))).
  { induction i as [|i [BH R]]; unfold w; [rewrite Y0, C0; auto|]. destruct (NX i _ BH R) as (x' & BH' & _ & R'). rewrite BH'. auto. }
  split; [unfold w; rewrite Y0, C0; exact I0|]. split; [|intros i; apply ALL]. intros i. destruct (ALL i) as [BH R]. destruct (NX i _ BH R) as (x' & BH' & S1 & _).
  destruct (ALL (S i)) as [BH2 _]. rewrite BH' in BH2. injection BH2 as <-. exact S1.
Qed.

(** *** A write does not wait for ever *)

(** A clock cycle of a wrapper that takes no write does not raise
    [s_bvalid]. *)
Lemma bvalid_stays a u b t b' c v: nrel b c -> net_step a (Clock u) b t b' -> is_unit designs v -> dev_bvalid b v = false -> n_cpu _ _ _ b' = n_cpu _ _ _ b /\ dev_bvalid b' v = false.
Proof.
  intros R ST IV BV. inversion ST as [| |s W pm o u0 kd w x w' pm' IU WU FB NC RA AW NA| |]; subst.
  - cbn [n_cpu]. split; [reflexivity|]. unfold UrsaBoardNetEndless.dev_bvalid in *. cbn [n_dev] in *. unfold nupd. destruct (Int.eq_dec v u) as [->|NE]; [|exact BV]. rewrite WU in BV. cbn [projT1 projT2] in *.
    destruct R as [EC EP EO BY D]. cbn [n_cpu n_dev n_pm n_own] in *. destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & _ & _ & _ & _ & _ & A1 & _ & A0 & _ & A2 & _). cbv zeta in *.
    rewrite A2, <- A1, AW, <- A0, BV. reflexivity.
  - match goal with E: read_label _ _ _ = Clock _ |- _ => destruct (label_moves _ _ _ _ E) end.
Qed.

Lemma clock_cpu a u b t b': net_step a (Clock u) b t b' -> n_cpu _ _ _ b' = n_cpu _ _ _ b.
Proof. intros ST. inversion ST; subst; try reflexivity. match goal with E: read_label _ _ _ = Clock _ |- _ => destruct (label_moves _ _ _ _ E) end. Qed.

Lemma cpu_goes_on (y: nat -> nhist asm hold single) tr lb (w: nat -> bhist asm): (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  (forall i u, lb i = Clock u -> exists a, net_step a (lb i) (nnow (y i)) (tr i) (nnow (y (S i)))) -> (forall i, nrel (nnow (y i)) (bnow (w i))) -> fair_net designs asm p1 hold single y lb ->
  often (fun i => cpu_moves (lb i) \/ exists u, cpu_asks designs asm p1 (bnow (w i)) u).
Proof.
  intros RW ST R [F1 F2 _ _ _] i0. apply NNPP. intros NO.
  assert (NO1: forall j, (i0 <= j)%nat -> ~ cpu_moves (lb j) /\ forall u, ~ net_asks (nnow (y j)) u).
  { intros j LE. split; [intros X; apply NO; exists j; auto|]. intros u X. apply NO. exists j. split; [exact LE|]. right. exists u. apply (asks_same _ _ u (R j)). exact X. }
  assert (CL: forall j, (i0 <= j)%nat -> exists u, lb j = Clock u).
  { intros j LE. destruct (NO1 j LE) as [X _]. apply NNPP. intros Y. apply X. intros u E. apply Y. eauto. }
  destruct (F1 i0) as (i1 & L1 & X). destruct (NO1 i1 L1) as [M1 A1]. destruct X as [X|[(u & X)|(u & WR & _)]]; [destruct (M1 X) | destruct (A1 u X)|]. pose proof (proj1 WR) as IU.
  assert (STAY: forall v, is_unit designs v -> forall d, (dev_bvalid (nnow (y i1)) v = false -> dev_bvalid (nnow (y (d + i1)%nat)) v = false) /\ n_cpu _ _ _ (nnow (y (d + i1)%nat)) = n_cpu _ _ _ (nnow (y i1))).
  { intros v IV d. assert (G: n_cpu _ _ _ (nnow (y (d + i1)%nat)) = n_cpu _ _ _ (nnow (y i1))).
    { induction d as [|d IH]; [reflexivity|]. rewrite <- IH. destruct (CL (d + i1)%nat ltac:(lia)) as (u' & LB). destruct (ST (d + i1)%nat _ LB) as (a & S2). rewrite LB in S2. cbn [Nat.add]. exact (clock_cpu _ _ _ _ _ S2). }
    split; [|exact G]. induction d as [|d IH]; [auto|]. intros BV. specialize (IH). assert (BV': dev_bvalid (nnow (y (d + i1)%nat)) v = false).
    { apply IH; [|exact BV]. clear - CL ST L1. induction d as [|d IH2]; [reflexivity|]. rewrite <- IH2. destruct (CL (d + i1)%nat ltac:(lia)) as (u' & LB). destruct (ST (d + i1)%nat _ LB) as (a & S2). rewrite LB in S2. cbn [Nat.add]. exact (clock_cpu _ _ _ _ _ S2). }
    destruct (CL (d + i1)%nat ltac:(lia)) as (u' & LB). destruct (ST (d + i1)%nat _ LB) as (a & S2). rewrite LB in S2. cbn [Nat.add].
    exact (proj2 (bvalid_stays _ _ _ _ _ _ v (R (d + i1)%nat) S2 IV BV')). }
  assert (WS: forall j v, (i1 <= j)%nat -> net_writes (nnow (y j)) v -> v = u).
  { intros j v LE (_ & q & r & x & AT & AC). destruct WR as (_ & q' & r' & x' & AT' & AC'). replace j with ((j - i1) + i1)%nat in AT by lia. rewrite (proj2 (STAY u IU (j - i1)%nat)) in AT.
    pose proof (sd_at_external_determ (Asm.semantics_determinate asm (Genv.symboltbl (erased p1))) _ _ _ AT AT') as <-. exact (names_same _ _ _ (access_arg p1 _ _ _ _ AC) (access_arg p1 _ _ _ _ AC')). }
  assert (WAT: forall j, (i1 <= j)%nat -> net_writes (nnow (y j)) u).
  { intros j LE. destruct WR as (_ & q & r & x & AT & AC). split; [exact IU|]. exists q, r, x. replace j with ((j - i1) + i1)%nat by lia. rewrite (proj2 (STAY u IU (j - i1)%nat)). auto. }
  (* the response is taken at [i2], and stays so *)
  destruct (F2 u i1) as (i2 & L2 & X2). pose proof (X2 (WAT i2 L2)) as BV2.
  assert (DOWN: forall d, dev_bvalid (nnow (y (d + i2)%nat)) u = false).
  { induction d as [|d IH]; [exact BV2|]. destruct (CL (d + i2)%nat ltac:(lia)) as (u' & LB). destruct (ST (d + i2)%nat _ LB) as (a & S2). rewrite LB in S2. cbn [Nat.add].
    exact (proj2 (bvalid_stays _ _ _ _ _ _ u (R (d + i2)%nat) S2 IU IH)). }
  destruct (F1 i2) as (i3 & L3 & X3). destruct (NO1 i3 ltac:(lia)) as [M3 A3]. destruct X3 as [X|[(v & X)|(v & WR3 & BV3)]]; [exact (M3 X) | exact (A3 v X)|].
  rewrite (WS i3 v ltac:(lia) WR3) in BV3. replace i3 with ((i3 - i2) + i2)%nat in BV3 by lia. rewrite DOWN in BV3. discriminate.
Qed.

(** A fair run is one of [board] that is fair. *)
Theorem fair_same (y: nat -> nhist asm hold single) tr lb (w: nat -> bhist asm): (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  (forall i u, lb i = Clock u -> exists a, net_step a (lb i) (nnow (y i)) (tr i) (nnow (y (S i)))) -> (forall i, nrel (nnow (y i)) (bnow (w i))) -> fair_net designs asm p1 hold single y lb -> fair_board designs asm p1 w lb.
Proof.
  intros RW ST R F. pose proof F as [_ _ F3 F4 F5]. constructor.
  - exact (cpu_goes_on y tr lb w RW ST R F).
  - intros u i. destruct (F3 u i) as (j & LE & X). exists j. split; [exact LE|]. intros A. apply (dev_same _ _ u (R j) (proj1 A)), X, (asks_same _ _ u (R j)), A.
  - intros u IU i. destruct (F4 u IU i) as (j & LE & X). exists j. split; [exact LE|]. intros P. apply X, (dev_same _ _ u (R j) IU), P.
  - intros u c IU i. destruct (F5 u c IU i) as (j & LE & X). exists j. split; [exact LE|]. rewrite <- (proj2 (dev_same _ _ u (R j) IU)). exact X.
Qed.

(** ** There are fair runs *)

Hypothesis BACKED: forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) tt h0 t h -> backed base designs asm lib p1 pi h.

(** The registers that the program uses are in the wrappers' window. *)
Definition net_in_window (h: nhist asm hold single) : Prop :=
  forall q u j o, Smallstep.at_external L (n_cpu _ _ _ (nnow h)) q -> access p1 q u j o -> window (Int.unsigned j).

(** The run can end here ([UrsaBoardEndless.stops]). *)
Definition net_stops (h: nhist asm hold single) : Prop :=
  (exists i, net_final asm p1 hold single (nnow h) i) \/ exists a n, fst n = n_cpu _ _ _ (nnow h) /\ no_space base designs false asm lib p1 a n.

Definition dev_rvalid (b: nbstate asm hold single) (u: int) : bool := s_rvalid _ _ _ (projT2 (n_dev _ _ _ b u)).

(** A step in which nothing has to wait. *)
Definition net_eager (b: nbstate asm hold single) (l: label) (b': nbstate asm hold single) : Prop :=
  (cpu_moves l \/ (exists u, net_asks b u) \/ exists u, net_writes b u /\ dev_bvalid b u = true) /\
  forall u, is_unit designs u ->
    (net_writes b u -> dev_bvalid b u = true -> dev_bvalid b' u = false) /\
    (net_asks b u -> ~ dev_pending b u -> dev_pending b' u \/ dev_rvalid b u = true /\ dev_rvalid b' u = false) /\
    (dev_pending b u -> l = Clock u \/ cpu_moves l) /\
    (forall c, dev_wants b u = Some c -> dev_wants b' u <> Some c).

(** Such steps make a fair run. *)
Lemma net_eager_fair (y: nat -> nhist asm hold single) (lb: nat -> label): (forall i, net_eager (nnow (y i)) (lb i) (nnow (y (S i)))) -> fair_net designs asm p1 hold single y lb.
Proof.
  intros ALL. constructor.
  - intros i. exists i. split; [lia|]. exact (proj1 (ALL i)).
  - intros u i. destruct (classic (net_writes (nnow (y i)) u -> dev_bvalid (nnow (y i)) u = false)) as [X|X]; [exists i; split; [lia | exact X]|].
    apply imply_to_and in X as [A NP]. exists (S i). split; [lia|]. cbv zeta. intros _. apply (proj2 (ALL i) u (proj1 A)); [exact A|]. destruct (dev_bvalid _ u); congruence.
  - intros u i. destruct (classic (net_asks (nnow (y i)) u -> dev_pending (nnow (y i)) u)) as [X|X]; [exists i; split; [lia | exact X]|].
    apply imply_to_and in X as [A NP]. destruct (proj1 (proj2 (proj2 (ALL i) u (proj1 A))) A NP) as [P|[_ R0]]; [exists (S i); split; [lia | auto]|].
    destruct (classic (net_asks (nnow (y (S i))) u -> dev_pending (nnow (y (S i))) u)) as [X|X]; [exists (S i); split; [lia | exact X]|].
    apply imply_to_and in X as [A' NP']. exists (S (S i)). split; [lia|]. cbv zeta. intros _.
    destruct (proj1 (proj2 (proj2 (ALL (S i)) u (proj1 A))) A' NP') as [P|[R1 _]]; [exact P | congruence].
  - intros u IU i. exists i. split; [lia|]. exact (proj1 (proj2 (proj2 (proj2 (ALL i) u IU)))).
  - intros u c IU i. destruct (classic (dev_wants (nnow (y i)) u = Some c)) as [X|X]; [|exists i; split; [lia | exact X]].
    exists (S i). split; [lia|]. exact (proj2 (proj2 (proj2 (proj2 (ALL i) u IU))) c X).
Qed.

Lemma net_eager_step h0 t h: Closed.initial_state N h0 -> star (Closed.step N) tt h0 t h -> net_in_window h -> ~ net_stops h ->
  exists l t' h', net_run_step l h t' h' /\ net_eager (nnow h) l (nnow h').
Proof.
  intros I ST WIN NS. destruct (net_run base designs asm lib p1 hold single CK pi h0 t h I ST) as (w0 & w & I0 & S0 & BH & NR).
  destruct (BACKED _ _ _ I0 S0) as (RW & n & FA & BR). assert (PI: pn h = pi w) by (unfold on_nets; rewrite BH; reflexivity).
  assert (BOK: forall kd f, In (kd, f) designs -> bus_ok kd = true) by (intros kd f IN; exact (proj1 (proj1 (CK _ _ IN)))).
  assert (ROK: forall kd f, In (kd, f) designs -> reqs_ok kd = true) by (intros kd f IN; exact (proj1 (proj2 (proj1 (CK _ _ IN))))).
  assert (NOF: forall kd f, In (kd, f) designs -> no_fpu kd = true) by (intros kd f IN; exact (proj2 (proj2 (proj1 (CK _ _ IN))))).
  set (b := nnow h) in *. set (c := bnow w) in *.
  assert (ON: forall v, is_unit designs v -> dev_pending b v \/ (exists q, dev_wants b v = Some q) -> net_asks b v).
  { intros v IV X. pose proof (dev_same _ _ v NR IV) as [P1 W1]. pose proof IV as [[kd g] DU]. destruct (nr_dev _ _ _ _ _ _ NR v kd g DU) as (wn & wb & f & _ & WU & _).
    destruct (unit_state base designs asm p1 BOK ROK NOF _ _ _ _ _ _ BR DU WU) as (_ & _ & _ & _ & [Y|(W0 & R0 & F0)]); [apply (asks_same _ _ v NR); exact (proj2 Y) | exfalso].
    destruct X as [X|(q & X)].
    - apply P1 in X. unfold pending, side_of in X. rewrite WU in X. destruct X as [X|X]; [exact (diff_true_false (eq_trans (eq_sym X) W0)) | exact (diff_true_false (eq_trans (eq_sym X) R0))].
    - rewrite W1 in X. unfold fsm_of in X. rewrite WU in X. exact (wants_busy _ _ X F0). }
  destruct (classic (exists u, net_asks b u)) as [(u & ASK)|NA].
  - (* the CPU is at a read: a clock cycle in which the buses do all that is wanted *)
    pose proof ASK as (IU & rs & m & kk & bb & j & AS). pose proof IU as [[kd g] DU]. destruct (nr_dev _ _ _ _ _ _ NR u kd g DU) as (wn & wb & f & WN & WU & SD).
    assert (WJ: window (Int.unsigned j)) by (eapply WIN; [exact (proj1 AS) | exact (asks_access _ _ _ _ _ _ _ _ _ AS)]).
    set (x := mkout true true true true true false false 0 0 true true (Int.unsigned j) true).
    assert (FB: fits_bus x) by (split; [split; reflexivity || lia|]; split; [exact WJ | cbn; lia]).
    destruct (net_cycle hold kd (single kd) x wn (n_pm _ _ _ b)) as [w' pm'] eqn:NC.
    destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WN FB NC) as (wb1 & f1 & EB & M & BY' & D' & PG & W0 & R0 & _ & R1 & _ & _ & _ & ST0 & ST').
    rewrite WU in EB. apply Eqdep.EqdepTheory.inj_pair2 in EB. subst wb1. cbv zeta in *. set (S0' := with_mem kd wb (n_pm _ _ _ b)) in *. set (i := in_of x f1) in *.
    assert (AW: s_awready hold kd (single kd) x wn (n_pm _ _ _ b) = false) by (rewrite W0; reflexivity).
    assert (RA: reads_if_asked asm p1 (n_cpu _ _ _ b) u x) by (intros _; exists rs, m, kk, bb, j; auto).
    destruct (net_clocks base designs asm lib p1 hold single CK (pi w) n b c u kd wn x FA BR NR RW IU WN FB RA AW) as (l & b' & S1 & N' & _ & LB). rewrite NC in N'. cbn [fst] in N'.
    destruct (net_follows base designs asm lib p1 hold single CK _ _ _ _ _ _ NR S1) as (c' & BS & NR').
    assert (PL: net_placed base asm hold single b b').
    { pose proof (nr_cpu _ _ _ _ _ _ NR) as E1. pose proof (nr_cpu _ _ _ _ _ _ NR') as E2. unfold net_placed. rewrite <- E1, <- E2.
      eapply (asked_placed base designs asm lib p1 hold); [exact (some_design _ _ _ DU) | exact RW | exact BS | rewrite E1; exact AS]. }
    exists l, E0, (NThen _ _ _ h l E0 b'). split; [constructor; [rewrite PI; exact S1 | exact PL]|]. cbn [UrsaBoardNet.nnow]. fold b. split; [right; left; exists u; exact ASK|].
    assert (ONE: forall v, net_asks b v -> v = u) by (intros v (_ & rs' & m' & kk' & bb' & j' & AS'); exact (asks_one asm p1 _ _ _ _ _ _ _ _ _ _ _ _ _ AS' AS)).
    destruct (unit_state base designs asm p1 BOK ROK NOF _ _ _ _ _ _ BR DU WU) as (WI & _). rewrite (nr_pm _ _ _ _ _ _ NR) in WI. fold S0' in WI.
    pose proof (state_ok _ _ _ _ _ _ ST0) as [P0 Q0]. pose proof (state_ok _ _ _ _ _ _ ST') as [P' Q'].
    intros v IV. split; [|split; [|split]].
    + intros (_ & q & r & z & AT & AC) _. exfalso.
      pose proof (sd_at_external_determ (Asm.semantics_determinate asm (Genv.symboltbl (erased p1))) _ _ _ AT (proj1 AS)) as ->.
      exact (read_or_write _ _ RW _ _ _ _ _ _ (some_design _ _ _ DU) AC (asks_access _ _ _ _ _ _ _ _ _ AS)).
    + intros AV NP. rewrite (ONE v AV) in *. unfold UrsaBoardNetEndless.dev_pending, dev_rvalid in *. rewrite N'. rewrite WN in *. cbn [projT1 projT2] in *.
      destruct (c_waiting (s_c _ S0')) eqn:C1; [destruct NP; apply P0; auto|]. destruct (c_reading (s_c _ S0')) eqn:C2; [destruct NP; apply P0; auto|].
      destruct (f_rvalid f1) eqn:C3; [right; rewrite R0, R1; auto|]. left. apply P'. left.
      apply (taken _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold i S0'); [unfold i, in_of; cbn [i_ar x_arvalid x]; rewrite C3; reflexivity | exact C1 | exact C2].
    + intros PV. rewrite (ONE v (ON v IV (or_introl PV))). destruct LB as [LB|(j' & bits & LB)]; [left; exact LB | right; rewrite LB; apply label_moves].
    + intros q WC. pose proof (ONE v (ON v IV (or_intror (ex_intro _ q WC)))) as ->. unfold UrsaBoardNetEndless.dev_wants in *. rewrite N'. rewrite WN in WC. cbn [projT1 projT2] in *. rewrite Q0 in WC. rewrite Q'.
      exact (served _ (ucyc_of kd) (uview_of kd) (kd_stores kd) hold i S0' q WI WC ltac:(destruct q; reflexivity)).
  - assert (QU: forall v, is_unit designs v -> ~ dev_pending b v /\ forall q, dev_wants b v <> Some q).
    { intros v IV. split; [intros X; apply NA; exists v; apply (ON v IV); auto | intros q X; apply NA; exists v; apply (ON v IV); eauto]. }
    destruct (classic (exists u, net_writes b u /\ dev_bvalid b u = true)) as [(u & WR & BV)|NB].
    + (* a write waits for the response to the last one: the CPU's side takes it *)
      pose proof (proj1 WR) as IU. pose proof IU as [[kd g] DU]. destruct (nr_dev _ _ _ _ _ _ NR u kd g DU) as (wn & wb & f & WN & WU & SD).
      set (x := mkout false false false false false false false 0 0 true false 0 false).
      assert (FB: fits_bus x) by (split; [split; reflexivity || lia|]; split; [split; reflexivity || lia | cbn; lia]).
      destruct (net_cycle hold kd (single kd) x wn (n_pm _ _ _ b)) as [w' pm'] eqn:NC.
      destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ (nr_dev _ _ _ _ _ _ NR) IU WN FB NC) as (wb1 & f1 & _ & _ & _ & _ & _ & W0 & R0 & _ & R1 & B1 & _ & _ & ST0 & _). cbv zeta in *.
      assert (AW: s_awready hold kd (single kd) x wn (n_pm _ _ _ b) = false) by (rewrite W0; reflexivity).
      pose proof (QU u IU) as [NP _]. unfold UrsaBoardNetEndless.dev_pending in NP. rewrite WN in NP. cbn [projT1 projT2] in NP.
      assert (RD: s_rvalid hold kd (single kd) w' = true -> s_rvalid hold kd (single kd) wn = true).
      { rewrite R1, R0. destruct (c_reading _) eqn:C2; [destruct NP; apply (state_ok _ _ _ _ _ _ ST0); auto|]. cbn [orb]. intros E. exact (proj1 (andb_prop _ _ E)). }
      destruct b as [s W pm o] eqn:EB. cbn [n_cpu n_dev n_pm n_own] in *.
      assert (S1: net_step (pi w) (Clock u) (mkn _ _ _ s W pm o) E0 (mkn _ _ _ s (nupd _ _ W u (existT _ kd w')) pm' (match net_posting hold kd (single kd) wn with Some p => Some p | None => o end))).
      { eapply n_cycle; eauto. intros E. discriminate E. }
      eexists (Clock u), E0, _. split; [constructor; [rewrite PI; fold b; rewrite EB; exact S1 | fold b; rewrite EB; apply placed_refl]|]. cbn [UrsaBoardNet.nnow].
      split; [right; right; exists u; auto|]. intros v IV. destruct (QU v IV) as [Q1 Q2]. split; [|split; [|split]].
      * intros WR' _. assert (v = u) as ->.
        { destruct WR as (_ & q & r & z & AT & AC), WR' as (_ & q' & r' & z' & AT' & AC'). pose proof (sd_at_external_determ (Asm.semantics_determinate asm (Genv.symboltbl (erased p1))) _ _ _ AT AT') as <-.
          exact (names_same _ _ _ (access_arg p1 _ _ _ _ AC') (access_arg p1 _ _ _ _ AC)). }
        unfold UrsaBoardNetEndless.dev_bvalid. cbn [n_dev]. unfold nupd. destruct (Int.eq_dec u u); [|congruence]. cbn [projT1 projT2]. rewrite B1, <- W0, AW. apply andb_false_r.
      * intros A. destruct NA. eauto.
      * intros A. destruct (Q1 A).
      * intros q A. destruct (Q2 q A).
    + (* the CPU goes on *)
      destruct (net_cpu base designs asm lib p1 hold single CK (pi w) n b c FA BR NR RW) as [F|[(t' & b' & S1 & PL)|[(rs & m & kk & bb & u & j & AS & IU)|[(q & u & j & z & kd & wn & AT & AC & IU & WN & BV)|N1]]]].
      * intros q u j z AT AC. eapply WIN; eauto.
      * destruct NS. left. exact F.
      * exists Cpu, t', (NThen _ _ _ h Cpu t' b'). split; [constructor; [rewrite PI; exact S1 | exact PL]|]. cbn [UrsaBoardNet.nnow]. fold b. split; [left; intros v; discriminate|].
        intros v IV. destruct (QU v IV) as [Q1 Q2]. split; [|split; [|split]].
        -- intros A X. destruct NB. eauto.
        -- intros A. destruct NA. eauto.
        -- intros A. destruct (Q1 A).
        -- intros q A. destruct (Q2 q A).
      * destruct NA. exists u. split; [exact IU | eauto 8].
      * destruct NB. exists u. split; [split; [exact IU | exists q, j, z; auto]|]. unfold UrsaBoardNetEndless.dev_bvalid. rewrite WN. exact BV.
      * destruct NS. right. exists (pi w), n. split; [|exact N1]. fold b. rewrite <- (nr_cpu _ _ _ _ _ _ NR). exact (proj1 BR).
Qed.

(** From any state of a run, there is a run to where it can end, or an
    infinite one that is fair. *)
Theorem net_run_exists h0 t0 h1: Closed.initial_state N h0 -> star (Closed.step N) tt h0 t0 h1 ->
  (forall t h, star (Closed.step N) tt h1 t h -> net_in_window h) ->
  (exists t h, star (Closed.step N) tt h1 t h /\ net_stops h) \/
  exists (y: nat -> nhist asm hold single) (tr: nat -> trace) (lb: nat -> label),
    y O = h1 /\ (forall i, net_run_step (lb i) (y i) (tr i) (y (S i))) /\ fair_net designs asm p1 hold single y lb.
Proof.
  intros I R0 WIN. destruct (classic (exists t h, star (Closed.step N) tt h1 t h /\ net_stops h)) as [X|NO]; [left; exact X | right].
  set (Q := fun h => exists t, star (Closed.step N) tt h1 t h).
  assert (NEXT: forall h, Q h -> exists x: label * trace * nhist asm hold single, let (lt, h') := x in net_run_step (fst lt) h (snd lt) h' /\ net_eager (nnow h) (fst lt) (nnow h') /\ Q h').
  { intros h (t & R). destruct (net_eager_step h0 (t0 ** t) h I (star_trans R0 R eq_refl) (WIN _ _ R)) as (l & t' & h' & S1 & E); [intros X; apply NO; eauto|].
    exists (l, t', h'). split; [exact S1|]. split; [exact E|]. exists (t ** t'). eapply star_right; [exact R | | reflexivity]. inv S1. econstructor; eassumption. }
  set (nx := fun s: {h | Q h} => constructive_indefinite_description _ (NEXT (proj1_sig s) (proj2_sig s))).
  assert (NQ: forall s, Q (snd (proj1_sig (nx s)))) by (intros s; destruct (nx s) as [[[l t] h'] (A & B0 & C)]; exact C).
  set (ys := fix f i := match i with O => exist Q h1 (ex_intro _ E0 (star_refl _ _ _)) | S i => exist Q _ (NQ (f i)) end).
  exists (fun i => proj1_sig (ys i)), (fun i => snd (fst (proj1_sig (nx (ys i))))), (fun i => fst (fst (proj1_sig (nx (ys i))))).
  assert (ALL: forall i, let l := fst (fst (proj1_sig (nx (ys i)))) in net_run_step l (proj1_sig (ys i)) (snd (fst (proj1_sig (nx (ys i))))) (proj1_sig (ys (S i))) /\ net_eager (nnow (proj1_sig (ys i))) l (nnow (proj1_sig (ys (S i))))).
  { intros i. change (proj1_sig (ys (S i))) with (snd (proj1_sig (nx (ys i)))). destruct (nx (ys i)) as [[[l t] h'] (A & B0 & C)]. exact (conj A B0). }
  split; [reflexivity|]. split; [intros i; exact (proj1 (ALL i))|]. exact (net_eager_fair _ _ (fun i => proj2 (ALL i))).
Qed.

(** What the fair infinite runs of [board] do, those of the netlists do. *)
Theorem net_endless src: (designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2) ->
  (forall (y: nat -> bhist asm) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
     (forall i, run_step (lb i) (y i) (tr i) (y (S i))) -> fair_board designs asm p1 y lb -> exists beh, program_behaves src beh /\ is_run tr beh) ->
  forall (y: nat -> nhist asm hold single) tr lb, Closed.initial_state N (y O) -> (forall i, net_run_step (lb i) (y i) (tr i) (y (S i))) ->
    fair_net designs asm p1 hold single y lb -> exists beh, program_behaves src beh /\ is_run tr beh.
Proof.
  intros RW INF y tr lb I ST FAIR. destruct (behind_run y tr lb I ST) as (w & I0 & S0 & R).
  refine (INF w tr lb I0 S0 (fair_same y tr lb w RW _ R FAIR)). intros i u _. destruct (run_inv _ _ _ _ (ST i)) as (b & -> & S1 & _). eauto.
Qed.

End RUNS.

End BOARD.

(** ** The theorems *)

(** The program next to the netlists of its units and their wrappers, with one
    strategy for all: its finite runs ([ursa_board_net]); its infinite runs, if
    they are fair, do what the source does; and there are such runs, if the
    program does not end. *)
Theorem ursa_board_net_runs opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (* and these, before it prints the wrapper *)
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      exists pi: nhist asm hold single -> prov, let B := net_board base designs asm lib p1 hold single pi in
        (forall h0 t h, Closed.initial_state B h0 -> star (Closed.step B) (Closed.globalenv B) h0 t h ->
           faithful_net src base designs asm lib p1 hold single pi t h) /\
        (forall (y: nat -> nhist asm hold single) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) -> fair_net designs asm p1 hold single y lb ->
           exists beh, program_behaves src beh /\ is_run tr beh) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> net_in_window asm p1 hold single h) ->
           (exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ net_stops base designs asm lib p1 hold single h) \/
           exists (y: nat -> nhist asm hold single) (tr: nat -> trace) (lb: nat -> label),
             y O = h0 /\ (forall i, net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) /\ fair_net designs asm p1 hold single y lb).
Proof.
  intros PV T OKS. destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK SAFE HOLD. destruct (X base lib hold SAFE HOLD) as (pi & FIN & INF & _). exists (on_nets base designs asm lib p1 hold single pi). intros B.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  split; [exact (net_faithful src base designs asm lib p1 hold single pi CK FIN)|]. split.
  - intros y tr lb I ST FAIR. destruct (behind_run base designs asm lib p1 hold single CK pi y tr lb I ST) as (w & I0 & _).
    exact (net_endless base designs asm lib p1 hold single CK pi src (proj1 (proj2 (FIN _ _ _ I0 (star_refl _ _ _)))) INF y tr lb I ST FAIR).
  - intros h0 I WIN. exact (net_run_exists base designs asm lib p1 hold single CK pi (fun h1 t h I1 S1 => proj2 (FIN h1 t h I1 S1)) h0 E0 h0 I (star_refl _ _ _) WIN).
Qed.

(** So if the source always ends, the circuits do not make it hang. *)
Corollary ursa_board_net_ends opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> exists t r, beh = Terminates t r) -> 0 < hold ->
      exists pi: nhist asm hold single -> prov, let B := net_board base designs asm lib p1 hold single pi in
        (forall (y: nat -> nhist asm hold single) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (y O) ->
           (forall i, net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_net designs asm p1 hold single y lb) /\
        (forall h0, Closed.initial_state B h0 -> (forall t h, star (Closed.step B) (Closed.globalenv B) h0 t h -> net_in_window asm p1 hold single h) ->
           exists t h, star (Closed.step B) (Closed.globalenv B) h0 t h /\ net_stops base designs asm lib p1 hold single h).
Proof.
  intros PV T OKS. destruct (ursa_board_net_runs opts p asm designs PV T OKS) as (p1 & P1 & X). exists p1. split; [exact P1|].
  intros base lib hold single src WOK ENDS HOLD. destruct (X base lib hold single WOK) as (pi & _ & Y & Z); [intros beh BE; destruct (ENDS beh BE) as (t & r & ->); exact I | exact HOLD|].
  exists pi. intros B.
  assert (NO: forall (y: nat -> nhist asm hold single) tr lb, Closed.initial_state B (y O) -> (forall i, net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) -> ~ fair_net designs asm p1 hold single y lb).
  { intros y tr lb IY ST FAIR. destruct (Y y tr lb IY ST FAIR) as (beh & BE & RU). destruct (ENDS beh BE) as (t & r & ->). exact RU. }
  split; [exact NO|]. intros h0 IH WIN. destruct (Z h0 IH WIN) as [E|(y & tr & lb & Y0 & ST & FAIR)]; [exact E | exfalso]. subst h0. exact (NO y tr lb IH ST FAIR).
Qed.

End ORDERED.
