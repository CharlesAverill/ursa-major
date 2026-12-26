(** * Ursa Major: the netlists, every strategy, finite and infinite runs

    [ursa_main]: the theorem about the board of netlists
    ([UrsaBoardNet.net_board]) for _every_ strategy, that is, for every way to
    read the words that come from the units as numbers or addresses, and for
    finite and infinite runs at once.  It puts together
    [UrsaBoardNetEndless.ursa_board_net_runs] and
    [UrsaAnyStrategyEndless.ursa_any_strategy_endless].

    As there, the CPU's registers hold bits next to their values
    ([net_xstep], as [UrsaBitsBoard.xstep]).  A step of this board is one of
    that board ([net_xfollows]).  A strategy here may look at the netlists, and one
    there can't, so there is not one strategy there for one here.  But there is
    one for each run ([behind_finite], [behind_endless]): in a run, the length
    of the history says which state it is. *)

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
From Stdlib Require Import Classical ClassicalEpsilon.
Require Import UrsaBits UrsaReqs UrsaCoherence UrsaAdapterUnit UrsaNetlist UrsaWords UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaBoardFacts UrsaBoard.
Require Import UrsaAdapterLive UrsaBoardEndless.
Require Import Conventions Conventions2 PregClass UrsaReadings UrsaReadStep UrsaReadCpu UrsaAnyDevice UrsaBitsBoard UrsaAnyStrategy UrsaAnyDeviceEndless.
Import ListNotations.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaOneReq UrsaBoardNet UrsaBoardNetEndless UrsaAnyStrategyEndless.

Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

(** ** A register has 64 bits *)

(** Of the word that the CPU writes, a unit gets the low 64 bits. *)
Lemma mask_mask z: mask 64 (mask 64 z) = mask 64 z.
Proof. unfold mask. apply Z.mod_mod. rewrite two_power_nat_equiv. apply Z.pow_nonzero; lia. Qed.

Lemma ucyc_mask kd c z xt e: ucyc_of kd c (mask 64 z) xt e = ucyc_of kd c z xt e.
Proof.
  unfold ucyc_of. rewrite <- !kcyc_ncyc. unfold kcyc.
  assert (E: forall f a b, mask 64 (UrsaBusNet.words c (mask 64 z) xt f a b) = mask 64 (UrsaBusNet.words c z xt f a b)).
  { intros f a b. unfold UrsaBusNet.words. destruct (Z.eqb f bus_ctl); [reflexivity|]. destruct (Z.eqb f bus_dat); [apply mask_mask | reflexivity]. }
  assert (S: KIRtoKoika.sigma (UrsaBusNet.words c (mask 64 z) xt) = KIRtoKoika.sigma (UrsaBusNet.words c z xt)).
  { apply FunctionalExtensionality.functional_extensionality_dep. intros f. apply FunctionalExtensionality.functional_extensionality. intros v.
    unfold KIRtoKoika.sigma. rewrite E. reflexivity. }
  destruct (krule (bus_design kd)); [|reflexivity]. rewrite S. reflexivity.
Qed.

Definition with_wdata (i: inputs) (z: Z) : inputs :=
  mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) (i_wr i) (i_widx i) z (i_ar i) (i_aridx i).
Lemma wdata_mask hold kd i z S: wcycle hold kd (with_wdata i (mask 64 z)) S = wcycle hold kd (with_wdata i z) S.
Proof.
  unfold wcycle, step. f_equal. unfold w_dat. destruct (r_fsm (s_r _ S)); try reflexivity; cbn [with_wdata i_wdata]; apply ucyc_mask.
Qed.

(** ** The board *)

Section BITS.

Variable base: Values.block -> Z.
Variable designs: list (kdesign * RTL.function).
Variable asm: Asm.program.
Variable lib: ident -> option (String.string * signature).
Variable p1: Clight.program.
Variable hold: Z.
Variable single: kdesign -> bool.
Let se := Genv.symboltbl (erased p1).
Notation L := (Asm.semantics asm se).
Notation ge := (Genv.globalenv se asm).
Notation asks := (asks asm p1).
Notation shows := (shows base).
Notation cregs := (c_regs asm).
Notation cmem := (c_mem asm).
Notation move := (move asm lib se).
Notation nbstate := (nbstate asm hold single).
Notation nhist := (nhist asm hold single).
Notation nnow := (nnow asm hold single).
Notation n_cpu := (n_cpu asm hold single).
Notation net_step := (net_step base designs asm lib p1 hold single).
Notation net_placed := (net_placed base asm hold single).
Notation nrel := (nrel designs asm hold single).
Notation bstep := (bstep base designs asm lib p1 hold).
Notation xstep := (xstep base designs asm lib p1 hold).
Notation bnow := (bnow asm).
Notation bplaced := (bplaced base asm).
Notation netdev kd := (netdev hold kd (single kd)).
Notation net_cycle kd := (net_cycle hold kd (single kd)).
Notation rvalid kd := (s_rvalid hold kd (single kd)).
Notation awready kd := (s_awready hold kd (single kd)).

(** A step of the board of netlists, with the bits in the CPU's registers
    before and after: the rules of [net_step], with what [xstep] adds. *)
Inductive net_xstep (a: prov) : label -> nbstate -> bits -> trace -> nbstate -> bits -> Prop :=
  | nx_cpu s t s' W pm pm' o r r':
      move s t s' -> shows (cregs s') r' -> image base (cmem s') pm' -> bytes pm' ->
      agreed base asm lib se r pm s t r' pm' ->
      net_xstep a Cpu (mkn _ _ _ s W pm o) r t (mkn _ _ _ s' W pm' o) r'
  | nx_cycle u b b' r: net_step a (Clock u) b E0 b' -> net_xstep a (Clock u) b r E0 b' r
  | nx_answer s rs m m' s' W pm o u kd (w: netdev kd) x w' pm' kk b j z r:
      asks s rs m kk b u j -> is_unit designs u -> W u = existT _ kd w -> fits_bus x -> net_cycle kd x w pm = (w', pm') ->
      awready kd x w pm = false -> rvalid kd w = false -> rvalid kd w' = true ->
      z = s_rdata hold kd (single kd) w' -> cpu_sees base a o m m' ->
      Smallstep.after_external L s (asm_ret (mmio_read_sig kk) (decode base kk (prov_at j a) z) rs, m') s' ->
      net_xstep a (read_label u j z) (mkn _ _ _ s W pm o) r E0 (mkn _ _ _ s' (nupd _ _ W u (existT _ kd w')) pm' None)
        (returned (mmio_read_sig kk) (low_word kk z) r)
  (* the unit gets the word in the register *)
  | nx_write s rs m s' W pm o u kd (w: netdev kd) x w' pm' kk b j v r z:
      Smallstep.at_external L s (rs, m) -> Genv.find_symbol se (mmio_write_ident kk) = Some b -> rs Asm.PC = Vptr b Ptrofs.zero ->
      asm_args (mmio_write_sig kk) rs m = Vint u :: Vint j :: v :: nil -> is_unit designs u -> W u = existT _ kd w ->
      fits_bus x -> net_cycle kd x w pm = (w', pm') -> x_awidx x = Int.unsigned j -> x_wdata x = mask 64 (r (data_reg kk)) ->
      x_arvalid x = false -> awready kd x w pm = true ->
      Smallstep.after_external L s (asm_ret (mmio_write_sig kk) Vundef rs, m) s' ->
      net_xstep a Cpu (mkn _ _ _ s W pm o) r E0 (mkn _ _ _ s' (nupd _ _ W u (existT _ kd w')) pm' o) (returned (mmio_write_sig kk) z r).

Hypothesis CK: checked designs hold single.

(** Each step is one of the board of [UrsaBitsBoard]. *)
Theorem net_xfollows a l b r t b' r' c: nrel b c -> net_xstep a l b r t b' r' -> exists c', xstep a l c r t c' r' /\ nrel b' c'.
Proof.
  intros R ST. inversion ST as [s t0 s' W pm pm' o r0 r1 M SH IM BY' AG|u b0 b1 r0 S1|s rs m m' s' W pm o u kd w x w' pm' kk bb j z r0 ASK IU WU FB NC AW RV RV' EB SE AF|s rs m s' W pm o u kd w x w' pm' kk bb j v r0 z AT FS PC ARG IU WU FB NC XI XD XA AW AF]; subst.
  - destruct R as [EC EP EO BY D], c as [cs Wb cpm co]. cbn [b_cpu b_dev b_pm b_own UrsaBoardNet.n_cpu n_dev n_pm n_own] in *. subst cs cpm co.
    eexists. split; [apply x_cpu; eassumption|]. constructor; try reflexivity; [exact BY' | exact (same_mem designs hold single _ _ _ _ D BY')].
  - destruct (net_follows base designs asm lib p1 hold single CK _ _ _ _ _ _ R S1) as (c' & BS & R'). exists c'. split; [apply x_cycle; exact BS | exact R'].
  - destruct R as [EC EP EO BY D], c as [cs Wb cpm co]. cbn [b_cpu b_dev b_pm b_own UrsaBoardNet.n_cpu n_dev n_pm n_own] in *. subst cs cpm co.
    destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & EB & M & BY' & D' & PG & W0 & R0 & _ & R1 & _ & RR & SU & _). rewrite AW in W0. symmetry in W0.
    assert (RD: c_reading (snd (fst wb)) = true) by (rewrite R0 in RV; rewrite RV' in R1; rewrite RV in R1; symmetry in R1; rewrite andb_false_l, orb_false_r in R1; exact R1).
    destruct (RR RD) as (_ & _ & DT). rewrite DT in *.
    assert (PL: plat (existT _ kd (fst (fst (fst wb)))) = Some (bus_rd kd (fst (fst w)))) by (change (fst (fst (fst wb))) with (s_u _ (with_mem kd wb pm)); rewrite SU; apply rd_plat).
    pose proof (x_answer base designs asm lib p1 hold a s rs m m' s' Wb pm o u kd wb (unwrite (in_of x f)) kk bb j _ r ASK IU EB (in_calm x f FB) RD PL SE AF) as B.
    cbv zeta in B, M, D', W0. rewrite (unwrite_cycle hold kd _ _ W0), M in B. eexists. split; [exact B|]. constructor; try reflexivity; assumption.
  - destruct R as [EC EP EO BY D], c as [cs Wb cpm co]. cbn [b_cpu b_dev b_pm b_own UrsaBoardNet.n_cpu n_dev n_pm n_own] in *. subst cs cpm co.
    destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb & f & EB & M & BY' & D' & PG & W0 & R0 & _ & R1 & _ & RR & _). rewrite AW in W0. symmetry in W0. unfold wr in W0. apply andb_prop in W0 as [W1 W2]. apply isst_iff in W2.
    pose proof FB as (F1 & F2 & _). assert (IA: i_ar (in_of x f) = false) by (cbn [i_ar in_of]; rewrite XA; reflexivity). rewrite XI in F1.
    pose proof (x_write base designs asm lib p1 hold a s rs m s' Wb pm o u kd wb (with_wdata (in_of x f) (r (data_reg kk))) kk bb j v r z AT FS PC ARG IU EB F1 F2 W1 XI IA W2 eq_refl AF) as B.
    cbv zeta in B, M, D'. rewrite <- wdata_mask, <- XD in B. change (with_wdata (in_of x f) (x_wdata x)) with (in_of x f) in B. rewrite M in B.
    eexists. split; [exact B|]. constructor; try reflexivity; assumption.
Qed.

(** A run under the strategy [pi], and the registers' bits. *)
Definition net_bits_run (pi: nhist -> prov) (l: label) (x: nhist * bits) (t: trace) (x': nhist * bits) : Prop :=
  exists b, net_xstep (pi (fst x)) l (nnow (fst x)) (snd x) t b (snd x') /\ net_placed (nnow (fst x)) b /\ fst x' = NThen _ _ _ (fst x) l t b.
Definition net_bits_board (pi: nhist -> prov) : Closed.semantics :=
  {| Closed.state := (nhist * bits)%type;
     Closed.genvtype := unit;
     Closed.step _ x t x' := exists l, net_bits_run pi l x t x';
     Closed.initial_state x := exists b, fst x = NStart _ _ _ b /\ net_init base designs asm p1 hold single b /\ shows (cregs (n_cpu b)) (snd x);
     Closed.final_state x i := net_final asm p1 hold single (nnow (fst x)) i;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

(** ** The run behind it *)

Notation bits_board := (bits_board base designs asm lib p1 hold).
Notation bits_run := (bits_run base designs asm lib p1 hold).

Fixpoint blen (h: bhist asm) : nat := match h with BStart _ _ => O | BThen _ h _ _ _ => S (blen h) end.

Lemma step_len pi x t x': Closed.step (bits_board pi) tt x t x' -> blen (fst x') = S (blen (fst x)).
Proof. intros (l & b & _ & _ & ->). reflexivity. Qed.
Lemma star_len pi x t x': star (Closed.step (bits_board pi)) tt x t x' -> (blen (fst x) <= blen (fst x'))%nat.
Proof. induction 1 as [|x t1 x1 t2 x2 t S1 _ IH _]; [lia|]. rewrite (step_len _ _ _ _ S1) in IH. lia. Qed.

(** Only what a strategy says of the shorter histories matters. *)
Lemma star_agrees pi pi' x t x': star (Closed.step (bits_board pi)) tt x t x' -> (forall v, (blen v < blen (fst x'))%nat -> pi v = pi' v) -> star (Closed.step (bits_board pi')) tt x t x'.
Proof.
  induction 1 as [x|x t1 x1 t2 x2 t S1 S2 IH ->]; intros A; [apply star_refl|]. eapply star_step; [|exact (IH A) | reflexivity].
  pose proof (step_len _ _ _ _ S1) as E. pose proof (star_len _ _ _ _ S2) as LE. destruct S1 as (l & b & X & P & F). exists l, b. rewrite <- A by lia. auto.
Qed.

Lemma run_behind pi pi' l x t x' w: pi' w = pi (fst x) -> nrel (nnow (fst x)) (bnow w) -> net_bits_run pi l x t x' ->
  exists w', bits_run pi' l (w, snd x) t (w', snd x') /\ nrel (nnow (fst x')) (bnow w') /\ blen w' = S (blen w).
Proof.
  intros P R (b & X & PL & E). destruct (net_xfollows _ _ _ _ _ _ _ _ R X) as (c & Y & R'). exists (BThen asm w l t c). split; [|split; [rewrite E; exact R' | reflexivity]].
  exists c. cbn [fst snd]. rewrite P. split; [exact Y|]. split; [|reflexivity]. unfold UrsaBoard.bplaced, b_mem. rewrite (nr_cpu _ _ _ _ _ _ R), (nr_cpu _ _ _ _ _ _ R'). exact PL.
Qed.

Lemma start_behind pi x: Closed.initial_state (net_bits_board pi) x -> exists c, nrel (nnow (fst x)) c /\ forall pi', Closed.initial_state (bits_board pi') (BStart asm c, snd x).
Proof.
  intros (b & E & I & SH). destruct (init_rel base designs asm p1 hold single b I) as (c & IC & R). exists c. rewrite E. split; [exact R|].
  intros pi'. exists c. split; [reflexivity|]. split; [exact IC|]. cbn [snd]. rewrite (nr_cpu _ _ _ _ _ _ R). exact SH.
Qed.

Theorem behind_finite pi x0 t x: Closed.initial_state (net_bits_board pi) x0 -> star (Closed.step (net_bits_board pi)) tt x0 t x ->
  exists pi' w0 w, Closed.initial_state (bits_board pi') (w0, snd x0) /\ star (Closed.step (bits_board pi')) tt (w0, snd x0) t (w, snd x) /\ nrel (nnow (fst x)) (bnow w) /\ pi' w = pi (fst x).
Proof.
  intros I ST. destruct (start_behind pi x0 I) as (c & R & IB).
  cut (forall pi' w t0, star (Closed.step (bits_board pi')) tt (BStart asm c, snd x0) t0 (w, snd x0) -> nrel (nnow (fst x0)) (bnow w) -> pi' w = pi (fst x0) ->
         exists pi1 w1, star (Closed.step (bits_board pi1)) tt (BStart asm c, snd x0) (t0 ** t) (w1, snd x) /\ nrel (nnow (fst x)) (bnow w1) /\ pi1 w1 = pi (fst x)).
  { intros X. destruct (X (fun _ => pi (fst x0)) (BStart asm c) E0 (star_refl _ _ _) R eq_refl) as (pi1 & w1 & A & B & C). exists pi1, (BStart asm c), w1. auto. }
  clear I IB R. generalize (BStart asm c, snd x0) as v0. intros v0. induction ST as [x|x t1 x1 t2 x2 t S1 _ IH ->]; intros pi' w t0 ACC R P; [exists pi', w; rewrite E0_right; auto|].
  destruct S1 as (l & S1). destruct (run_behind pi pi' l x t1 x1 w P R S1) as (w1 & S2 & R1 & LN).
  set (pi1 := fun v => if Nat.ltb (blen v) (blen w1) then pi' v else pi (fst x1)).
  assert (AG: forall v, (blen v < blen w1)%nat -> pi' v = pi1 v) by (intros v LT; unfold pi1; rewrite (proj2 (Nat.ltb_lt _ _) LT); reflexivity).
  destruct (IH pi1 w1 (t0 ** t1)) as (pi2 & w2 & A & B & C); [| exact R1 | unfold pi1; rewrite Nat.ltb_irrefl; reflexivity|].
  { eapply star_right; [| | reflexivity].
    - apply (star_agrees pi'); [exact ACC|]. cbn [fst]. intros v LT. apply AG. lia.
    - destruct S2 as (b & X & Y). exists l, b. cbn [fst snd] in *. rewrite <- AG by lia. split; [exact X | exact Y]. }
  exists pi2, w2. rewrite Eapp_assoc in A. auto.
Qed.

Theorem behind_endless pi (x: nat -> nhist * bits) tr lb: Closed.initial_state (net_bits_board pi) (x O) -> (forall i, net_bits_run pi (lb i) (x i) (tr i) (x (S i))) ->
  exists pi' (w: nat -> bhist asm), Closed.initial_state (bits_board pi') (w O, snd (x O)) /\ (forall i, bits_run pi' (lb i) (w i, snd (x i)) (tr i) (w (S i), snd (x (S i)))) /\
    forall i, nrel (nnow (fst (x i))) (bnow (w i)).
Proof.
  intros I ST. destruct (start_behind pi (x O) I) as (c & R & IB). set (pi' := fun v => pi (fst (x (blen v)))).
  set (Q := fun i w => nrel (nnow (fst (x i))) (bnow w) /\ blen w = i).
  assert (NEXT: forall i w, Q i w -> exists w', bits_run pi' (lb i) (w, snd (x i)) (tr i) (w', snd (x (S i))) /\ Q (S i) w').
  { intros i w (R1 & LN). destruct (run_behind pi pi' (lb i) (x i) (tr i) (x (S i)) w) as (w' & S1 & R2 & LN'); [unfold pi'; rewrite LN; reflexivity | exact R1 | apply ST|].
    exists w'. split; [exact S1|]. split; [exact R2 | congruence]. }
  set (ws := fix f i : {w | Q i w} := match i with O => exist (Q O) (BStart asm c) (conj R eq_refl)
             | S i => let (w, H) := f i in let (w', H') := constructive_indefinite_description _ (NEXT i w H) in exist _ w' (proj2 H') end).
  exists pi', (fun i => proj1_sig (ws i)). split; [apply IB|]. split.
  - intros i. cbn [ws]. destruct (ws i) as [w H]. destruct (constructive_indefinite_description _ _) as [w' H']. exact (proj1 H').
  - intros i. exact (proj1 (proj2_sig (ws i))).
Qed.

(** ** What a run does *)

(** After the events [t], at [x]: [UrsaAnyStrategy.as_source], for the netlists. *)
Record net_as_source (src: Closed.semantics) (pi: nhist -> prov) (t: trace) (x: nhist * bits) : Prop := {
  (** the events so far are the source's *)
  ns_events: exists beh t1, program_behaves src beh /\ behavior_prefix t1 beh /\ same_trace base se t1 t;
  (** if the program has ended, the source ends so *)
  ns_end: forall i, net_final asm p1 hold single (nnow (fst x)) i -> exists t1, program_behaves src (Terminates t1 i) /\ same_trace base se t1 t;
  (** and each step that the board has under this strategy, it has here *)
  ns_steps: forall l t' b, net_step (pi (fst x)) l (nnow (fst x)) t' b -> net_placed (nnow (fst x)) b ->
    exists b' x', net_bits_run pi l x t' x' /\ nnow (fst x') = b' /\ n_cpu b' = n_cpu b
}.

Lemma net_source src pi pi' t x w: as_source base designs asm lib p1 hold src pi' t (w, snd x) -> nrel (nnow (fst x)) (bnow w) -> pi' w = pi (fst x) -> net_as_source src pi t x.
Proof.
  intros [EV EN SP] R P. cbn [fst snd] in *. constructor; [exact EV | |].
  - intros i (rr & F1 & F2). apply EN. exists rr. rewrite (nr_cpu _ _ _ _ _ _ R). auto.
  - intros l t' b S1 PL. rewrite P in SP.
    assert (DONE: forall b' r', net_xstep (pi (fst x)) l (nnow (fst x)) (snd x) t' b' r' -> n_cpu b' = n_cpu b -> exists b' x', net_bits_run pi l x t' x' /\ nnow (fst x') = b' /\ n_cpu b' = n_cpu b).
    { intros b' r' X E. exists b', (NThen _ _ _ (fst x) l t' b', r'). split; [exists b'; split; [exact X|]; split; [unfold UrsaBoardNet.net_placed in *; rewrite E; exact PL | reflexivity] | auto]. }
    destruct (net_follows base designs asm lib p1 hold single CK _ _ _ _ _ _ R S1) as (c' & BS & R').
    assert (PL': bplaced (bnow w) c') by (unfold UrsaBoard.bplaced, b_mem; rewrite (nr_cpu _ _ _ _ _ _ R), (nr_cpu _ _ _ _ _ _ R'); exact PL).
    pose proof (nr_cpu _ _ _ _ _ _ R) as EC. pose proof (nr_cpu _ _ _ _ _ _ R') as EC'. pose proof (nr_pm _ _ _ _ _ _ R) as EP.
    assert (CPU: l = Cpu -> move (n_cpu (nnow (fst x))) t' (n_cpu b) -> exists r' pm', shows (cregs (n_cpu b)) r' /\ image base (cmem (n_cpu b)) pm' /\ bytes pm' /\ agreed base asm lib se (snd x) (n_pm _ _ _ (nnow (fst x))) (n_cpu (nnow (fst x))) t' r' pm').
    { intros -> M. clear EN. set (c := bnow w) in *. clearbody c. destruct (SP _ _ _ BS PL') as (b2 & r2 & X & _ & E2). rewrite EC' in E2. rewrite <- EC, <- EP. rewrite <- E2.
      assert (NX: forall q, Smallstep.at_external L (b_cpu asm c) q -> mmio_asm se q -> False).
      { intros q AT MM. rewrite EC in AT. pose proof (Asm.semantics_determinate asm se) as DT. destruct M as [S2|q2 r3 A2 N2 _ _]; [eapply (sd_at_external_nostep DT); [exact AT | exact S2]|].
        rewrite (sd_at_external_determ DT _ _ _ A2 AT) in N2. exact (N2 MM). }
      inversion X as [s t0 s' W pm pm' o r0 r1 M2 SH IM BY' AG| |s rs m m' s' W pm o u kd w0 i kk bb j z r0 ASK| s rs m s' W pm o u kd w0 i kk bb j v r0 z AT FS PC ARG]; subst.
      - cbn [UrsaBoard.b_cpu UrsaBoard.b_pm] in *. exists r2, pm'. auto.
      - exfalso. exact (NX _ (proj1 ASK) (access_mmio _ _ _ _ _ (asks_access _ _ _ _ _ _ _ _ _ ASK))).
      - exfalso. exact (NX _ AT (access_mmio _ _ _ _ _ (access_write p1 _ _ _ _ _ _ _ FS PC ARG))). }
    pose proof (nr_dev _ _ _ _ _ _ R) as D. clear SP BS PL' R R' EC EC' EP EV EN P. destruct x as [h r]. cbn [fst snd] in *. set (a := pi h) in *. clearbody a. set (b0 := nnow h) in *. clearbody b0. revert D. generalize (b_dev asm (bnow w)). intros Wb D.
    inversion S1 as [s t0 s' W pm pm' o S2 IM BY'|s q t0 r0 s' W pm pm' o A N E F IM BY'|s W pm o u kd w0 x w' pm' IU WU FB NC RA AW NA|s rs m m' s' W pm o u kd w0 x w' pm' kk bb j z ASK IU WU FB NC AW RV RV' EB SE AF|s rs m s' W pm o u kd w0 x w' pm' kk bb j v AT FS PC ARG IU WU FB NC XI EN XA AW AF]; subst; cbn [UrsaBoardNet.n_cpu n_pm n_dev] in *.
    + destruct (CPU eq_refl) as (r' & pm1 & SH & IM1 & BY1 & AG); [apply move_prog; exact S2|]. eapply DONE; [apply nx_cpu; [apply move_prog; exact S2 | exact SH | exact IM1 | exact BY1 | exact AG] | reflexivity].
    + destruct (CPU eq_refl) as (r' & pm1 & SH & IM1 & BY1 & AG); [eapply move_lib; eassumption|]. eapply DONE; [apply nx_cpu; [eapply move_lib; eassumption | exact SH | exact IM1 | exact BY1 | exact AG] | reflexivity].
    + eapply DONE; [apply nx_cycle; exact S1 | reflexivity].
    + eapply DONE; [eapply nx_answer; try eassumption; reflexivity | reflexivity].
    + (* the same cycle, with the register's word *)
      set (y := mkout (x_arready x) (x_rgo x) (x_awready x) (x_wready x) (x_bgo x) (x_awvalid x) (x_wvalid x) (x_awidx x) (mask 64 (r (data_reg kk))) (x_bready x) (x_arvalid x) (x_aridx x) (x_rready x)).
      assert (FY: fits_bus y) by (destruct FB as (B1 & B2 & _); split; [exact B1|]; split; [exact B2 | exact (mask_fit 64 _)]).
      destruct (net_cycle kd y w0 pm) as [w2 pm2] eqn:NY.
      assert (AY: awready kd y w0 pm = true).
      { destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU WU FB NC) as (wb1 & f1 & EB1 & _ & _ & _ & _ & W1 & R1 & V1 & _).
        destruct (net_one designs hold single CK _ _ _ _ _ _ _ _ _ D IU WU FY NY) as (wb2 & f2 & EB2 & _ & _ & _ & _ & W2 & R2 & V2 & _). cbv zeta in W1, W2.
        rewrite EB1 in EB2. apply Eqdep.EqdepTheory.inj_pair2 in EB2. subst wb2. rewrite W2, <- AW, W1. unfold wr, in_of. cbn [i_wr]. rewrite <- V1, <- V2. reflexivity. }
      eapply DONE; [eapply nx_write with (x := y) (z := 0); try eassumption; reflexivity | reflexivity].
Qed.

(** ** The bits are those of a run of [net_board] *)

Lemma net_xstep_net a l b r t b' r': net_xstep a l b r t b' r' -> shows (cregs (n_cpu b)) r -> net_step a l b t b' /\ shows (cregs (n_cpu b')) r'.
Proof.
  intros X SH. inversion X as [s t0 s' W pm pm' o r0 r1 M SH' IM BY' AG|u b0 b1 r0 S1|s rs m m' s' W pm o u kd w x w' pm' kk bb j z r0 ASK IU WU FB NC AW RV RV' EB SE AF|s rs m s' W pm o u kd w x w' pm' kk bb j v r0 z AT FS PC ARG IU WU FB NC XI XD XA AW AF]; subst; cbn [UrsaBoardNet.n_cpu] in *.
  - split; [|exact SH']. destruct M; [apply n_prog; assumption | eapply n_lib; eassumption].
  - split; [exact S1|]. inversion S1; subst; cbn [UrsaBoardNet.n_cpu] in *; try exact SH. match goal with E: read_label _ _ _ = Clock _ |- _ => destruct (label_moves _ _ _ _ E) end.
  - split; [eapply n_answer; try eassumption; reflexivity|]. destruct (cpu_state asm p1 _ _ _ (proj1 ASK)) as [ER _].
    rewrite (proj1 (after_cpu _ _ _ _ _ _ AF)). apply shows_returned; [rewrite ER; exact SH|]. apply enc_low.
    exact (reg_range (wrap (load_codes kd) (kd_stores kd) hold true true (single kd)) (snd (fst w')) (rg R_rdata)).
  - split.
    + eapply n_write; try eassumption. rewrite XD, (write_data _ _ _ _ _ _ ARG). apply enc_mask. destruct (cpu_state asm p1 _ _ _ AT) as [ER _]. rewrite ER. apply SH.
    + rewrite (proj1 (after_cpu _ _ _ _ _ _ AF)). apply shows_returned; [|exact I]. destruct (cpu_state asm p1 _ _ _ AT) as [ER _]. rewrite ER. exact SH.
Qed.

Lemma bits_net pi x0 t x: Closed.initial_state (net_bits_board pi) x0 -> star (Closed.step (net_bits_board pi)) tt x0 t x ->
  let N := net_board base designs asm lib p1 hold single pi in Closed.initial_state N (fst x0) /\ star (Closed.step N) tt (fst x0) t (fst x).
Proof.
  intros (b & E & I & SH) ST N. split; [exists b; auto|]. assert (SH0: shows (cregs (n_cpu (nnow (fst x0)))) (snd x0)) by (rewrite E; exact SH). clear b E I SH.
  induction ST as [x|x t1 x1 t2 x2 t S1 _ IH ->]; [apply star_refl|]. destruct S1 as (l & b & X & PL & E). destruct (net_xstep_net _ _ _ _ _ _ _ X SH0) as [S2 SH1].
  eapply star_step; [|apply IH; rewrite E; exact SH1 | reflexivity]. rewrite E. constructor; assumption.
Qed.

(** A step of the CPU is one in both. *)
Lemma bits_clock pi l x t x' u: net_bits_run pi l x t x' -> l = Clock u -> exists a, net_step a l (nnow (fst x)) t (nnow (fst x')).
Proof.
  intros (b & X & _ & E) ->. exists (pi (fst x)). rewrite E. cbn [UrsaBoardNet.nnow]. inversion X; subst; [assumption|].
  match goal with E: read_label _ _ _ = Clock _ |- _ => destruct (label_moves _ _ _ _ E) end.
Qed.

End BITS.

(** ** The theorem *)

(** The program next to the netlists of its units and of their wrappers.  For
    every strategy: after each finite run, the events are the source's
    ([net_as_source]); in a fair infinite run the CPU goes on for ever, and
    the events are those of a behavior of the source.  And there is a strategy
    with which the CPU can always go on, until the program ends or there is no
    room for a block ([faithful_net]), and with which there are fair runs if it
    does not end. *)
Theorem ursa_main opts p asm designs:
  proved (Some opts) -> compile (Some opts) p = OK (asm, designs) ->
  (* ursa-hwgen checks these; units with floating point are left out *)
  (forall kd f, In (kd, f) designs -> bus_ok kd = true /\ reqs_ok kd = true /\ no_fpu kd = true) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib hold single, let src := source_c lib p in let se := Genv.symboltbl (erased p1) in let ge := Genv.globalenv se asm in
      (* and these, before it prints the wrapper *)
      (forall kd f, In (kd, f) designs -> wrap_ok (load_codes kd) (kd_stores kd) hold true true (single kd) = true /\ (single kd = true -> single_ok kd = true)) ->
      (forall beh, program_behaves src beh -> not_wrong beh) -> 0 < hold ->
      (* instructions and functions have different addresses, and not 0; and the
         built-in functions and the library go by the bits *)
      code_apart base ge ->
      (forall ef, used ge ef -> respects base se ef) ->
      (forall id n sg, lib id = Some (n, sg) -> respects base se (EF_runtime n sg)) ->
      (forall pi: nhist asm hold single -> prov, let B := net_bits_board base designs asm lib p1 hold single pi in
        (forall x0 t x, Closed.initial_state B x0 -> star (Closed.step B) (Closed.globalenv B) x0 t x ->
           net_as_source base designs asm lib p1 hold single src pi t x) /\
        (forall (x: nat -> nhist asm hold single * bits) (tr: nat -> trace) (lb: nat -> label), Closed.initial_state B (x O) ->
           (forall i, net_bits_run base designs asm lib p1 hold single pi (lb i) (x i) (tr i) (x (S i))) ->
           fair_net designs asm p1 hold single (fun i => fst (x i)) lb ->
           (exists beh beh', program_behaves src beh /\ is_run tr beh' /\ same_behavior base se beh beh') /\ often (fun i => cpu_moves (lb i)))) /\
      exists pi: nhist asm hold single -> prov, let B := net_bits_board base designs asm lib p1 hold single pi in let N := net_board base designs asm lib p1 hold single pi in
        (forall x0 t x, Closed.initial_state B x0 -> star (Closed.step B) (Closed.globalenv B) x0 t x -> faithful_net src base designs asm lib p1 hold single pi t (fst x)) /\
        (forall h0, Closed.initial_state N h0 -> (forall t h, star (Closed.step N) (Closed.globalenv N) h0 t h -> net_in_window asm p1 hold single h) ->
           (exists t h, star (Closed.step N) (Closed.globalenv N) h0 t h /\ net_stops base designs asm lib p1 hold single h) \/
           exists (y: nat -> nhist asm hold single) (tr: nat -> trace) (lb: nat -> label),
             y O = h0 /\ (forall i, net_run_step base designs asm lib p1 hold single pi (lb i) (y i) (tr i) (y (S i))) /\ fair_net designs asm p1 hold single y lb).
Proof.
  intros PV T OKS. destruct (ursa_board_net_runs opts p asm designs PV T OKS) as (p1 & P1 & X0). destruct (ursa_board_runs_backed opts p asm designs PV T OKS) as (p1' & P1' & X1).
  assert (p1' = p1) as -> by congruence. exists p1. split; [exact P1|].
  intros base lib hold single src se ge WOK SAFE HOLD APART RESP RLIB.
  assert (CK: checked designs hold single) by (intros kd f IN; split; [exact (OKS _ _ IN) | exact (WOK _ _ IN)]).
  destruct (X1 base lib hold SAFE HOLD) as (pi0 & FIN & INF & _). cbv zeta in FIN, INF.
  assert (RW: forall c, binit base designs asm p1 c -> designs <> nil -> forall k1 k2, mmio_read_ident k1 <> mmio_write_ident k2).
  { intros c I. exact (proj1 (proj2 (FIN (BStart asm c) E0 (BStart asm c) ltac:(exists c; auto) (star_refl _ _ _)))). }
  split.
  - intros pi B. split.
    + intros x0 t x I ST. destruct (behind_finite base designs asm lib p1 hold single CK pi x0 t x I ST) as (pi' & w0 & w & I0 & S0 & R & P). pose proof I0 as (c & _ & IC & _).
      exact (net_source base designs asm lib p1 hold single CK src pi pi' t x w (every_strategy base designs asm lib p1 hold (RW _ IC) APART RESP RLIB src pi0 FIN pi' _ _ _ I0 S0) R P).
    + intros x tr lb I ST FAIR. destruct (behind_endless base designs asm lib p1 hold single CK pi x tr lb I ST) as (pi' & w & I0 & S0 & R). pose proof I0 as (c & _ & IC & _).
      apply (every_strategy_endless base designs asm lib p1 hold (RW _ IC) APART RESP RLIB src pi0 FIN INF
        (fun kd f IN => proj1 (OKS kd f IN)) (fun kd f IN => proj1 (proj2 (OKS kd f IN))) (fun kd f IN => proj2 (proj2 (OKS kd f IN))) HOLD pi' (fun i => (w i, snd (x i))) tr lb I0 S0).
      apply (UrsaBoardNetEndless.fair_same base designs asm lib p1 hold single CK (fun i => fst (x i)) tr lb w (RW _ IC)); [|exact R | exact FAIR].
      intros i u L. exact (bits_clock base designs asm lib p1 hold single pi _ _ _ _ u (ST i) L).
  - destruct (X0 base lib hold single WOK SAFE HOLD) as (pi & A & _ & C). exists pi. split; [|exact C].
    intros x0 t x I ST. destruct (bits_net base designs asm lib p1 hold single pi x0 t x I ST) as [I1 S1]. exact (A _ _ _ I1 S1).
Qed.

End ORDER.
