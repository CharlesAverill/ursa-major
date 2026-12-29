(** * Ursa Major: a unit, its wrapper, and the circuit that asks ahead

    The netlists of all three, with the wires of board.ml between them
    ([ahead_cycle_of]).  The memory's bus has a queue of reads here: it takes more of
    them before it has answered the first.

    [ahead_cycle_ok]: a clock cycle of them is one of the unit and the wrapper
    alone ([UrsaWrapperWires.net_cycle]), with some other behaviour of the
    memory's bus.  What is proved of these, for every bus, then holds here. *)

From Koika Require Import Environments.
Require Import Coqlib Axioms AST.
Require Import KIR KIRwf KIRtoKoika KoikaUnit UrsaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs UrsaCircuit UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaOneReq UrsaOneAnswer.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaAhead UrsaAheadFsm UrsaAheadNet.
Import ListNotations.
Local Open Scope Z_scope.

Section UNIT.

Context {ORD: load_order}.
Variable hold: Z.
Variable kd: kdesign.
Variable single: bool.

Notation codes := (load_codes kd).
Notation stores := (kd_stores kd).
Notation U := (kenv (bus_design kd)).
Notation D := (wrap codes stores hold true true single).
Notation uc := (ucyc_of kd).
Notation vw := (uview_of kd).
Notation wsys := (sys U).
Notation step := (step U uc vw stores hold true).
Notation netdev := (netdev hold kd single).
Notation out := (out hold kd single).
Notation AD := (ahead_design codes).

(** The unit and its wrapper; the circuit that asks; the memory's queue.  The
    place for a read in [slave] is not used. *)
Definition aheaddev : Type := (netdev * kenv AD * list Z)%type.

(** The wrapper waits for the answer to a read. *)
Definition opened (e: kenv D) : bool := Z.eqb (reg_of D e KRpc) 2 && negb (on (reg_of D e (rg R_arv))).
(** What the wrapper has asked for, for the wrapper: the first of the queue. *)
Definition alone (a: aheaddev) : netdev :=
  let '(u, e, b, _, q) := a in (u, e, mkslave (if opened e then hd_error q else None) (sl_aw b) (sl_w b)).

Definition q_valid (x: outside) (q: list Z) : bool := x_rgo x && match q with nil => false | _ => true end.
Definition q_data (pm: Z -> Z) (q: list Z) : Z := match q with w :: _ => rd_word pm w | nil => 0 end.

(** *** The wires, in an order in which each depends only on those before it *)

(** Whether the CPU's write goes to the wrapper: this depends on registers only. *)
Definition gate_pins (x: outside) (u: U) : hpins := mkhpins false false 0 false false (x_awvalid x) 0 (v_reqs (vw u)).
Definition with_bus (x: outside) (arready rgo awvalid: bool) : outside :=
  mkout arready rgo (x_awready x) (x_wready x) (x_bgo x) awvalid (x_wvalid x) (x_awidx x) (x_wdata x) (x_bready x) (x_arvalid x) (x_aridx x) (x_rready x).
Definition no_read (b: slave) : slave := mkslave None (sl_aw b) (sl_w b).
(** The outputs of the wrapper that the circuit needs do not depend on the bus. *)
Definition first_outs (x: outside) (a: aheaddev) (pm: Z -> Z) : nat -> Z :=
  let '(u, e, b, eh, _) := a in
  out (inputs_of kd (with_bus x false false (on (ahead_out codes (gate_pins x u) eh 5%nat))) u (no_read b) pm) e.
Definition ask_pins (x: outside) (a: aheaddev) (pm: Z -> Z) : hpins :=
  let o := first_outs x a pm in let '(u, _, _, _, q) := a in
  mkhpins (on (o 7%nat)) (on (o 5%nat)) (o 0%nat) (x_arready x) (q_valid x q) (x_awvalid x) (q_data pm q) (v_reqs (vw u)).
Definition ask_outs (x: outside) (a: aheaddev) (pm: Z -> Z) : nat -> Z := ahead_out codes (ask_pins x a pm) (snd (fst a)).
(** The inputs of the wrapper: four of them come from the circuit. *)
Definition wrapper_in (x: outside) (a: aheaddev) (pm: Z -> Z) (c: Z) : Z :=
  let h := ask_outs x a pm in let '(u, _, b, _, _) := a in
  if Z.eqb c I_arready then h 3%nat else if Z.eqb c I_rvalid then h 4%nat else if Z.eqb c I_awvalid then h 5%nat else if Z.eqb c I_rdata then h 6%nat
  else inputs_of kd x u (no_read b) pm c.

(** A clock cycle. *)
Definition ahead_cycle_of (x: outside) (a: aheaddev) (pm: Z -> Z) : aheaddev * (Z -> Z) :=
  let i := wrapper_in x a pm in let h := ask_outs x a pm in
  let '(u, e, b, eh, q) := a in
  let o := out i e in
  ((ncyc (bus_design kd) (UrsaBusNet.words (o 0%nat) (o 1%nat) (answers kd u (lat hold kd single i e))) u, wcyc D (driven i) e, no_read (bus_next o x (no_read b)),
    ahead_cycle codes (ask_pins x a pm) eh,
    (if on (h 2%nat) && q_valid x q then tl q else q) ++ (if on (h 1%nat) && x_arready x then [h 0%nat] else nil)),
   bus_mem o x (no_read b) pm).

(** [s_awready] *)
Definition ahead_awready (x: outside) (a: aheaddev) (pm: Z -> Z) : bool := on (out (wrapper_in x a pm) (snd (fst (fst (fst a)))) 10%nat).
Definition ahead_reset (a: aheaddev) : Prop := let '(w, eh, q) := a in net_reset hold kd single w /\ eh = kreset AD /\ q = nil.

(** What the outside looks like to the unit and the wrapper alone. *)
Definition outside_of (x: outside) (a: aheaddev) (pm: Z -> Z) : outside :=
  let h := ask_outs x a pm in with_bus x (on (h 3%nat)) (x_rgo x && opened (snd (fst (fst (fst a))))) (on (h 5%nat)).

(** ** What is so in every state *)

Hypothesis OK: bus_ok kd = true.
Hypothesis ROK: reqs_ok kd = true.
Hypothesis NF: no_fpu kd = true.
Hypothesis WOK: wrap_ok codes stores hold true true single = true.
Hypothesis SOK: single = true -> single_ok kd = true.
Hypothesis AOK: ahead_ok codes = true.

Record together (a: aheaddev) (S: wsys) (f: front) (h: hregs) : Prop := {
  tg_stands: stands hold kd single (alone a) S f;
  tg_ahead: ahead U vw S h (snd a);
  tg_holds: ah_holds codes h (snd (fst a));
  tg_dry: dry U vw S h
}.

(** The queue is short. *)
Lemma words_length (Q: nat -> bool) l: forall k, (length (words Q k l) <= 2 * length l)%nat.
Proof.
  induction l as [|[c y] l IH]; intros k; [cbn; lia|]. cbn [words length]. rewrite length_app. specialize (IH (S k)).
  destruct (_ && _); [unfold wordsof, second; destruct (w_two _ _)|]; cbn [length]; lia.
Qed.
Lemma count_small S h q: ahead U vw S h q -> Z.of_nat (h_cnt h) < 2 ^ 31.
Proof.
  intros A. destruct (Nat.eq_dec (h_ak h) 0) as [E|E]; [destruct (ah_rest _ _ _ _ _ A E) as (_ & -> & _); cbn; lia|].
  destruct (ah_queue _ _ _ _ _ A) as (q' & _ & L & EQ). specialize (EQ E). apply (f_equal (@length Z)) in EQ. rewrite length_app, L in EQ.
  set (l := v_reqs (vw (s_u U S))) in *. assert (LL: length l = length codes).
  { pose proof (unit_view_ok kd (s_u U S) OK ROK NF) as VO. rewrite <- (vo_codes _ _ _ VO), length_map. reflexivity. }
  destruct (ok_fits codes AOK) as (_ & NQ & _). enough (length (wants_words l (s_r U S)) <= 2 * length l + 2)%nat by lia.
  unfold wants_words. destruct (r_fsm (s_r U S)); cbn [length]; try lia.
  - pose proof (words_length (r_done (s_r U S)) l 0). lia.
  - rewrite !length_app. pose proof (words_length (before (Datatypes.S (r_cur (s_r U S)))) l 0). assert (SL: (length (second (r_size (s_r U S)) (r_addr (s_r U S))) <= 1)%nat) by (unfold second; destruct (w_two _ _); cbn; lia).
    destruct (r_arv _), (r_second _); cbn [length]; lia.
Qed.

Lemma opened_ok w S f: stands hold kd single w S f -> opened (snd (fst w)) = h_open U S.
Proof.
  intros [_ _ HD _ _]. destruct (held_krel _ _ _ _ _ _ HD) as (st & K & MR & _). unfold opened, h_open.
  rewrite !(reg_krel _ st) by (exact K || reflexivity || (apply mapped_rg; rewrite !in_app_iff; cbn [In]; tauto)).
  rewrite (mr_fsm _ _ _ MR), (mr_arv _ _ _ MR), on_b2z. destruct (r_fsm (s_r U S)); reflexivity.
Qed.

(** *** Inputs of the wrapper *)

Lemma at_arready y u b m: inputs_of kd y u b m I_arready = b2z (x_arready y). Proof. reflexivity. Qed.
Lemma at_rvalid y u b m: inputs_of kd y u b m I_rvalid = b2z (x_rgo y && isS (sl_rd b)). Proof. reflexivity. Qed.
Lemma at_rdata y u b m: inputs_of kd y u b m I_rdata = match sl_rd b with Some w => rd_word m w | None => 0 end. Proof. reflexivity. Qed.
Lemma at_awvalid y u b m: inputs_of kd y u b m I_awvalid = b2z (x_awvalid y). Proof. reflexivity. Qed.
Lemma at_others y u b r m g1 g2 g3 c: c <> I_arready -> c <> I_rvalid -> c <> I_awvalid -> c <> I_rdata ->
  inputs_of kd (with_bus y g1 g2 g3) u (mkslave r (sl_aw b) (sl_w b)) m c = inputs_of kd y u (no_read b) m c.
Proof.
  intros N1 N2 N3 N4. unfold inputs_of. destruct (Z.ltb_spec c 100064); [|reflexivity]. cbv zeta. generalize (vw u) (bus_rd kd u). intros v z.
  assert (E: Z.to_nat (c - 100000) <> 4%nat /\ Z.to_nat (c - 100000) <> 5%nat /\ Z.to_nat (c - 100000) <> 6%nat /\ Z.to_nat (c - 100000) <> 12%nat) by lia.
  destruct E as (E1 & E2 & E3 & E4). generalize dependent (Z.to_nat (c - 100000)). intros n E1 E2 E3 E4.
  do 4 (destruct n as [|n]; [reflexivity|]). do 3 (destruct n as [|n]; [congruence|]). do 5 (destruct n as [|n]; [reflexivity|]). destruct n as [|n]; [congruence|]. reflexivity.
Qed.

(** *** The wires *)

Section WIRES.
Variable x: outside.
Variable a: aheaddev.
Variable S: wsys.
Variable f: front.
Variable h: hregs.
Notation pm := (s_m U S).
Hypothesis WX: windows x.
Hypothesis TG: together a S f h.

Let i0 := in_of x f.

Lemma same_u: fst (fst (fst (fst a))) = s_u U S.
Proof. pose proof (sd_u _ _ _ _ _ _ (tg_stands _ _ _ _ TG)) as E. destruct a as [[[[u e] b] eh] q]. symmetry. exact E. Qed.
Lemma pins_fit_of p: n_reqs p = v_reqs (vw (s_u U S)) -> 0 <= n_ctl p < 2 ^ 64 -> 0 <= n_rdata p < 2 ^ 64 -> pins_fit codes p.
Proof.
  intros E C R. pose proof (unit_view_ok kd (s_u U S) OK ROK NF) as VO. constructor; [exact C | exact R | |]; rewrite E; apply VO.
Qed.

Lemma net_out p j: pins_fit codes p -> (j < 7)%nat -> (j = 0%nat -> h_arv h = true) -> ahead_out codes p (snd (fst a)) j = nth j (houts p h) 0.
Proof. intros PF. apply (ahead_net_ok codes AOK p h (snd (fst a)) PF (count_small _ _ _ (tg_ahead _ _ _ _ TG)) (tg_holds _ _ _ _ TG)). Qed.

(** The bus is not in the netlists. *)
Lemma stands_bus w T g b: stands hold kd single w T g -> stands hold kd single (fst w, b) (mksys U (s_u U T) (s_r U T) (s_c U T) b (s_m U T)) g.
Proof.
  destruct w as [[u e] b0]. cbn [fst snd]. intros [A B HD F O]. constructor; try assumption; [reflexivity|]. cbn [fst snd] in *. clear WOK SOK. destruct single; cbn [held] in *.
  - destruct HD as (s1 & <- & [X I] & st & K & [M1 M2 M3 M4 M5]). exists (mksys1 U (s1_u U s1) (s1_r U s1) (s1_c U s1) b (s1_m U s1)).
    split; [reflexivity|]. split; [constructor; [exact X | exact I]|]. exists st. split; [exact K|]. constructor; assumption.
  - destruct HD as (st & K & [M1 M2 M3 M4 M5]). exists st. split; [exact K|]. constructor; assumption.
Qed.

Definition gate : bool := x_awvalid x && Nat.eqb (h_ak h) 0.
Lemma gate_ok: on (ahead_out codes (gate_pins x (s_u U S)) (snd (fst a)) 5%nat) = gate.
Proof. rewrite net_out; [apply on_b2z | | lia | discriminate]. apply pins_fit_of; [reflexivity | cbn; lia | cbn; lia]. Qed.

Let ig := in_of (with_bus x false false gate) f.
Lemma first_ok: first_outs x a pm 0%nat = w_ctl U vw true ig S /\ first_outs x a pm 5%nat = b2z (isst (r_fsm (s_r U S)) READ) /\ first_outs x a pm 7%nat = b2z (r_arv (s_r U S)).
Proof.
  pose proof same_u as SU. pose proof gate_ok as G. pose proof (tg_stands _ _ _ _ TG) as ST. unfold first_outs. destruct a as [[[[u e] b] eh] q]. cbn [fst snd] in *. subst u. rewrite G.
  pose proof (stands_bus _ S f (no_read b) ST) as ST'. cbn [alone fst] in ST'.
  assert (WX': windows (with_bus x false false gate)) by exact WX.
  destruct (outputs_ok hold kd single OK ROK NF WOK SOK _ _ _ _ pm _ f WX' ST' eq_refl) as [O _]. rewrite !O by lia. repeat split; reflexivity.
Qed.

Lemma ctl_u64: 0 <= w_ctl U vw true ig S < 2 ^ 64.
Proof. rewrite <- (proj1 first_ok). unfold first_outs. destruct a as [[[[u e] b] eh] q]. unfold UrsaWrapperWires.out. exact (reg_range D _ (rg (R_out 0))). Qed.
Lemma data_u64 q: 0 <= q_data pm q < 2 ^ 64.
Proof.
  destruct (held_krel _ _ _ _ _ _ (sd_held _ _ _ _ _ _ (tg_stands _ _ _ _ TG))) as (st & _ & _ & _ & B). destruct q as [|w q]; [cbn; lia|]. cbn [q_data]. unfold rd_word. exact (flat_range _ 8 B _).
Qed.

(** The wires of the circuit are the machine's. *)
Definition the_pins : hpins := mkhpins (r_arv (s_r U S)) (isst (r_fsm (s_r U S)) READ) (w_ctl U vw true ig S) (x_arready x) (q_valid x (snd a)) (x_awvalid x) (q_data pm (snd a)) (v_reqs (vw (s_u U S))).
Lemma pins_ok: ask_pins x a pm = the_pins.
Proof.
  destruct first_ok as (E0 & E5 & E7). pose proof same_u as SU. unfold ask_pins. rewrite E0, E5, E7, !on_b2z. unfold the_pins. destruct a as [[[[u e] b] eh] q]. cbn [fst snd] in *. subst u. reflexivity.
Qed.
Lemma pins_fit_ok: pins_fit codes the_pins.
Proof. apply pins_fit_of; [reflexivity | exact ctl_u64 | apply data_u64]. Qed.

Lemma outs_ok j: (j < 7)%nat -> (j = 0%nat -> h_arv h = true) -> ask_outs x a pm j = nth j (houts the_pins h) 0.
Proof. intros J A. unfold ask_outs. rewrite pins_ok. apply net_out; [apply pins_fit_ok | exact J | exact A]. Qed.

Lemma open_same: o_open the_pins = h_open U S. Proof. reflexivity. Qed.
Lemma take_same: o_take the_pins h = h_take i0 h. Proof. reflexivity. Qed.
Lemma ready_same: o_ready the_pins h = h_ready i0 h. Proof. reflexivity. Qed.

Lemma tick_same: h_ak h <> 0%nat -> on (n_ctl the_pins) = ce U vw true S.
Proof.
  intros AK. cbn [the_pins n_ctl]. assert (G: gate = false) by (unfold gate; destruct (Nat.eqb_spec (h_ak h) 0); [contradiction | apply andb_false_r]).
  destruct (ah_busy _ _ _ _ _ (tg_ahead _ _ _ _ TG) AK) as [F _].
  assert (W: we U ig S = false).
  { unfold we, wr, ig, in_of, with_bus. cbn [i_wr x_awvalid x_wvalid]. rewrite G. cbn [andb]. destruct F as [->| ->]; reflexivity. }
  unfold w_ctl. rewrite W. rewrite andb_true_r. cbn [b2z]. unfold on. rewrite !Z.odd_add, !Z.odd_mul. rewrite Z.odd_pow by lia. cbn [Z.odd andb xorb]. destruct (ce U vw true S); reflexivity.
Qed.

Lemma hstep_hnext: hstep the_pins h = hnext U vw i0 S h.
Proof.
  destruct (Nat.eq_dec (h_ak h) 0) as [E|E]; [|unfold hstep; rewrite (tick_same E); reflexivity].
  unfold hstep, hnext. change (o_load the_pins h) with (h_load U i0 S h). destruct (h_load U i0 S h); [reflexivity|]. rewrite E. destruct (on _), (ce U vw true S); reflexivity.
Qed.

(** What the unit and its wrapper see is some other bus. *)
Lemma outside_ok: outside_of x a pm = with_bus x (h_ready i0 h) (x_rgo x && h_open U S) gate.
Proof.
  unfold outside_of. rewrite !outs_ok by lia. cbn [nth houts]. rewrite !on_b2z. pose proof (opened_ok _ _ _ (tg_stands _ _ _ _ TG)) as O. destruct a as [[[[u e] b] eh] q]. cbn [alone fst snd] in O |- *. rewrite O. reflexivity.
Qed.
Lemma via_ok: in_of (outside_of x a pm) f = via U i0 S h.
Proof.
  rewrite outside_ok. unfold in_of, via, with_bus, i0, gate. cbn. f_equal. destruct (x_awvalid x), (x_wvalid x), (f_bvalid f), (Nat.eqb (h_ak h) 0); reflexivity.
Qed.

Lemma inputs_same c: wrapper_in x a pm c = inputs_of kd (outside_of x a pm) (s_u U S) (snd (alone a)) pm c.
Proof.
  rewrite outside_ok. unfold wrapper_in. pose proof same_u as SU. pose proof (opened_ok _ _ _ (tg_stands _ _ _ _ TG)) as O.
  rewrite (outs_ok 3), (outs_ok 4), (outs_ok 5), (outs_ok 6) by lia. cbn [nth houts].
  destruct a as [[[[u e] b] eh] q] eqn:EA. cbn [alone fst snd] in *. subst u. rewrite O. cbn [the_pins n_rvalid n_awvalid n_rdata snd]. rewrite EA. cbn [snd]. change (o_open the_pins) with (h_open U S).
  destruct (Z.eqb_spec c I_arready) as [->|N1]; [rewrite at_arready; reflexivity|]. destruct (Z.eqb_spec c I_rvalid) as [->|N2].
  { rewrite at_rvalid. f_equal. cbn [with_bus x_rgo sl_rd]. unfold q_valid. destruct (x_rgo x), (h_open U S), q; reflexivity. }
  destruct (Z.eqb_spec c I_awvalid) as [->|N3]; [rewrite at_awvalid; reflexivity|]. destruct (Z.eqb_spec c I_rdata) as [->|N4].
  { rewrite at_rdata. cbn [sl_rd]. unfold q_data. destruct (h_open U S), q; reflexivity. }
  symmetry. apply at_others; assumption.
Qed.

End WIRES.

(** ** The theorem *)

Theorem ahead_cycle_ok x a S f h: windows x -> together a S f h ->
  let r := ahead_cycle_of x a (s_m U S) in let y := outside_of x a (s_m U S) in
  net_cycle hold kd single y (alone a) (s_m U S) = (alone (fst r), snd r) /\
  ahead_awready x a (s_m U S) = s_awready hold kd single y (alone a) (s_m U S) /\
  snd r = s_m U (step (in_of y f) S) /\
  exists f', together (fst r) (step (in_of y f) S) f' (hnext U vw (in_of x f) S h).
Proof.
  intros WX TG r y. assert (WY: windows y) by exact WX.
  pose proof (net_cycle_ok hold kd single OK ROK NF WOK SOK y (alone a) S f WY (tg_stands _ _ _ _ TG)) as [ST' M'].
  assert (IN: wrapper_in x a (s_m U S) = inputs_of kd y (s_u U S) (snd (alone a)) (s_m U S)) by (apply functional_extensionality; intros c; exact (inputs_same x a S f h WX TG c)).
  pose proof (same_u a S f h TG) as SU. set (i0 := in_of x f). set (T := step (in_of y f) S) in *.
  assert (AH: ahead U vw T (hnext U vw i0 S h) (qnext U i0 S h (snd a))).
  { unfold T, y. rewrite (via_ok x a S f h WX TG). destruct (held_krel _ _ _ _ _ _ (sd_held _ _ _ _ _ _ (tg_stands _ _ _ _ TG))) as (st & _ & _ & CR & _).
    apply (ahead_step U uc vw stores hold (fun w z v u => idle_uview kd OK ROK NF w z v u)); [exact (tg_ahead _ _ _ _ TG) | split; apply WX | exact (proj2 (cr_idx _ _ _ CR))]. }
  assert (DY: dry U vw T (hnext U vw i0 S h)).
  { unfold T, y. rewrite (via_ok x a S f h WX TG). destruct (held_krel _ _ _ _ _ _ (sd_held _ _ _ _ _ _ (tg_stands _ _ _ _ TG))) as (st & _ & _ & CR & _).
    apply (dry_step U uc vw stores hold (fun w z v u => idle_uview kd OK ROK NF w z v u) i0 S h (snd a)); [exact (tg_ahead _ _ _ _ TG) | exact (tg_dry _ _ _ _ TG) | split; apply WX | exact (proj2 (cr_idx _ _ _ CR))]. }
  assert (HO: ah_holds codes (hnext U vw i0 S h) (snd (fst (fst r)))).
  { pose proof (hstep_hnext x a S f h TG) as HH. fold i0 in HH. rewrite <- HH. clear HH. pose proof (pins_ok x a S f h WX TG) as P. pose proof (proj1 (ahead_net_ok codes AOK (the_pins x a S f h) h (snd (fst a)) (pins_fit_ok x a S f h WX TG) (count_small _ _ _ (tg_ahead _ _ _ _ TG)) (tg_holds _ _ _ _ TG))) as HS.
    unfold r, ahead_cycle_of. rewrite P. destruct a as [[[[u e] b] eh] q]. exact HS. }
  assert (QN: snd (fst r) = qnext U i0 S h (snd a)).
  { unfold r, ahead_cycle_of, qnext. pose proof (outs_ok x a S f h WX TG) as OS.
    assert (E1: ask_outs x a (s_m U S) 1%nat = b2z (h_arv h)) by (rewrite OS by lia; reflexivity).
    assert (E2: ask_outs x a (s_m U S) 2%nat = b2z (h_open U S)) by (rewrite OS by lia; reflexivity).
    assert (E0: h_arv h = true -> ask_outs x a (s_m U S) 0%nat = hword h) by (intros V; rewrite OS by (auto; lia); reflexivity).
    destruct a as [[[[u e] b] eh] q]. cbn [fst snd]. rewrite E1, E2, !on_b2z. unfold h_take. change (i_arready i0) with (x_arready x). change (i_rgo i0) with (x_rgo x). f_equal.
    - unfold q_valid. destruct (h_open U S), (x_rgo x), q; reflexivity.
    - destruct (h_arv h); [rewrite E0 by reflexivity; reflexivity | reflexivity]. }
  assert (NC: net_cycle hold kd single y (alone a) (s_m U S) = (alone (fst r), snd r)).
  { pose proof (sd_b _ _ _ _ _ _ ST') as B'. pose proof (opened_ok _ _ _ ST') as O'.
    assert (RD: sl_rd (s_b U T) = if h_open U T then hd_error (snd (fst r)) else None).
    { rewrite QN. destruct (h_open U T) eqn:HP; [destruct (ahead_head U vw _ _ _ AH HP) as (w & q' & E1 & ->); exact E1 | exact (ahead_closed U vw _ _ _ AH HP)]. }
    unfold r, ahead_cycle_of in RD |- *. unfold net_cycle in *. rewrite IN in RD |- *. destruct a as [[[[u e] b] eh] q]. cbn [alone fst snd] in *. subst u.
    rewrite O', <- RD, B'. reflexivity. }
  split; [exact NC|]. split; [|split].
  - unfold ahead_awready, s_awready. rewrite IN. destruct a as [[[[u e] b] eh] q]. cbn [alone fst snd] in *. subst u. reflexivity.
  - rewrite NC in M'. exact M'.
  - rewrite NC in ST'. cbn [fst] in ST'. exists (front_next (wr U (in_of y f) S) (c_reading (s_c U S)) (pins_of kd y (fst (fst (alone a)))) f). constructor; [exact ST' | rewrite QN; exact AH | exact HO | exact DY].
Qed.

End UNIT.
