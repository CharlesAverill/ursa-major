(** * Ursa Major: the netlists of a unit and of its wrapper, connected

    [NAME_top] (ursa/hwgen/board.ml) has two circuits, the unit with its bus
    port and the wrapper, and wires between them.  Here is a clock cycle of the
    two netlists with these wires, next to the model of the memory's bus
    ([net_cycle]), and the proof that it is a cycle of the machine of
    [UrsaBoard] ([net_cycle_ok]): of [UrsaAdapterFsm.step], and for a wrapper
    that keeps one answer, of [UrsaOneAnswer.step1].

    The premises of [UrsaWrapperNet.wrapper_step] ([wired], [view_ok]) are not
    premises here.

    An output of the wrapper is the operand of a request ([UrsaWrapper]).  To
    say what it is, without looking into the netlist: it is what the register
    for its answer holds after the cycle if it is answered with itself ([out],
    [lat]).  In the cycle itself it is answered with 0, as board.ml does. *)

From Koika Require Import Environments.
Require Import Coqlib Axioms AST.
From Stdlib Require Import List Permutation.
Require Import KIR KIRwf KIRtoKoika KoikaUnit UrsaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs UrsaCircuit UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaOneReq UrsaOneAnswer.
Require UrsaBits.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet.
Import ListNotations.
Local Open Scope Z_scope.

(** A register of a netlist, as a number. *)
Definition reg_of (d: kdesign) (e: kenv d) (r: kreg) : Z :=
  match kmap d r with Some i => UrsaBits.bz (getenv (REnv (kn d)) e i) | None => 0 end.

Lemma reg_krel d st e r: krel d st e -> kd_mapped d r = true -> reg_of d e r = st r.
Proof. intros R M. unfold reg_of. destruct (kmap d r) as [i|] eqn:K; [exact (R _ _ K) | destruct (kmap_mapped _ _ M K)]. Qed.

Lemma reg_range d e r: 0 <= reg_of d e r < 2 ^ Z.of_nat (kreg_width d r).
Proof.
  unfold reg_of. destruct (kmap d r) as [i|] eqn:K; [rewrite <- (kmap_rw _ _ _ K); apply UrsaBits.bz_range|].
  split; [lia | apply Z.pow_pos_nonneg; lia].
Qed.

(** A wire of one bit: [w[0]] in board.ml. *)
Definition on (z: Z) : bool := Z.odd z.
Lemma on_b2z b: on (b2z b) = b.
Proof. destruct b; reflexivity. Qed.

(** What the outside of the chip does in a cycle.  The memory's bus: it
    accepts the address of a read, or answers one; accepts the address or the
    data of a write; or has done one.  The CPU's side: the signals of
    AXI4-Lite, with the index of a register in place of its address. *)
Record outside : Type := mkout {
  x_arready: bool; x_rgo: bool; x_awready: bool; x_wready: bool; x_bgo: bool;
  x_awvalid: bool; x_wvalid: bool; x_awidx: Z; x_wdata: Z; x_bready: bool;
  x_arvalid: bool; x_aridx: Z; x_rready: bool
}.

(** The codes of the wrapper's outputs. *)
Definition out_code (c: Z) : bool :=
  if Z.ltb c 100064 then Z.leb 100032 c else Z.eqb ((c - 100064) mod 3) 2.
(** The answers to the wrapper's requests, for the inputs [x]: an output is
    answered with 0, or, to see it, with itself. *)
Definition driven (x: Z -> Z) : Z -> Z -> Z -> Z := fun c _ _ => if out_code c then 0 else x c.
Definition probed (x: Z -> Z) : Z -> Z -> Z -> Z := fun c a _ => if out_code c then a else x c.

Section UNIT.

Context {ORD: load_order}.
Variable hold: Z.
Variable kd: kdesign.
(** The wrapper keeps one answer. *)
Variable single: bool.

Notation codes := (load_codes kd).
Notation stores := (kd_stores kd).
Notation U := (kenv (bus_design kd)).
Notation D := (wrap codes stores hold true true single).
Notation uc := (ucyc_of kd).
Notation vw := (uview_of kd).
Notation wsys := (sys U).
Notation step := (step U uc vw stores hold true).

(** ** The wires *)

(** The unit, the wrapper, and what the memory's bus has accepted. *)
Definition netdev : Type := (U * kenv D * slave)%type.

(** The word that the unit's port shows: [bus_rd]. *)
Definition bus_rd (u: U) : Z := reg_of (bus_design kd) u (KRpseudo (rdreg kd)).

(** The inputs of the wrapper: the connections of its [i_N] in board.ml.  The
    memory has no errors (7, 11). *)
Definition inputs_of (x: outside) (u: U) (b: slave) (pm: Z -> Z) (c: Z) : Z :=
  let v := vw u in
  if Z.ltb c 100064 then
    nth (Z.to_nat (c - 100000))
      [v_cmd v; v_status v; v_pc v; v_ret v;
       b2z (x_arready x); b2z (x_rgo x && isS (sl_rd b)); match sl_rd b with Some w => rd_word pm w | None => 0 end; 0;
       b2z (x_awready x); b2z (x_wready x); b2z (x_bgo x && isS (sl_aw b) && isS (sl_w b)); 0;
       b2z (x_awvalid x); b2z (x_wvalid x); x_awidx x; x_wdata x; b2z (x_bready x);
       b2z (x_arvalid x); x_aridx x; b2z (x_rready x); bus_rd u] 0
  else if Z.eqb ((c - 100064) mod 3) 0 then snd (nth (Z.to_nat ((c - 100064) / 3)) (v_reqs v) (0, 0))
  else v_x v (Z.to_pos ((c - 100065) / 3)).

(** Its outputs [o_N], and its answers to the loads. *)
Definition out (x: Z -> Z) (e: kenv D) (j: nat) : Z := reg_of D (wcyc D (probed x) e) (rg (R_out j)).
Definition lat (x: Z -> Z) (e: kenv D) (k: nat) : Z := reg_of D (wcyc D (probed x) e) (rg (R_olat k)).

(** What the unit's requests get: request [k] gets [lat k]. *)
Definition answers (u: U) (l: nat -> Z) : Z -> Z -> Z -> Z := fun code a _ => given_at l 0 (v_reqs (vw u)) code a.

(** The other side of the memory's bus, a model, at the wrapper's outputs:
    word (2), wdata, strb (3, 4), rready, bready (5, 6), arvalid, awvalid,
    wvalid (7 to 9). *)
Definition bus_next (o: nat -> Z) (x: outside) (b: slave) : slave :=
  let rdone := x_rgo x && isS (sl_rd b) && on (o 5%nat) in
  let bdone := x_bgo x && isS (sl_aw b) && isS (sl_w b) && on (o 6%nat) in
  {| sl_rd := if on (o 7%nat) && x_arready x then Some (o 2%nat) else if rdone then None else sl_rd b;
     sl_aw := if on (o 8%nat) && x_awready x then Some (o 2%nat) else if bdone then None else sl_aw b;
     sl_w := if on (o 9%nat) && x_wready x then Some (o 3%nat, o 4%nat) else if bdone then None else sl_w b |}.
Definition bus_mem (o: nat -> Z) (x: outside) (b: slave) (pm: Z -> Z) : Z -> Z :=
  if x_bgo x && isS (sl_aw b) && isS (sl_w b) && on (o 6%nat)
  then match sl_aw b, sl_w b with Some w, Some (z, st) => wr_word pm w z st | _, _ => pm end else pm.

(** A clock cycle of the two netlists, and of the bus.  The first two outputs
    are the words of the unit's port. *)
Definition net_cycle (x: outside) (w: netdev) (pm: Z -> Z) : netdev * (Z -> Z) :=
  let '(u, e, b) := w in
  let i := inputs_of x u b pm in
  let o := out i e in
  ((ncyc (bus_design kd) (UrsaBusNet.words (o 0%nat) (o 1%nat) (answers u (lat i e))) u, wcyc D (driven i) e, bus_next o x b), bus_mem o x b pm).

(** After a reset. *)
Definition net_reset (w: netdev) : Prop := w = (kreset (bus_design kd), kreset D, mkslave None None None).

(** What the CPU sees: [s_bvalid], [s_rvalid], [s_rdata] are registers of the
    wrapper ([shown_ok]); [s_awready] is an output that depends on its inputs. *)
Definition s_bvalid (w: netdev) : bool := on (reg_of D (snd (fst w)) (rg R_bvalid)).
Definition s_rvalid (w: netdev) : bool := on (reg_of D (snd (fst w)) (rg R_rvalid)).
Definition s_rdata (w: netdev) : Z := reg_of D (snd (fst w)) (rg R_rdata).
Definition s_awready (x: outside) (w: netdev) (pm: Z -> Z) : bool := let '(u, e, b) := w in on (out (inputs_of x u b pm) e 10%nat).

(** The wrapper begins a store in this cycle ([UrsaBoard.posting]). *)
Definition net_posting (w: netdev) : option (memory_chunk * Z * Z) :=
  let '(u, e, _) := w in let v := vw u in
  if on (reg_of D e (rg R_busy)) && Z.eqb (v_status v) 0 && Z.eqb (reg_of D e KRpc) 1 then
    match List.find (fun p => Z.eqb (Zpos (fst p)) (v_pc v)) stores with
    | Some (_, (ch, src, _)) => Some (ch, v_ret v, v_x v src)
    | None => None
    end
  else None.

(** ** They are a state of the machine *)

Hypothesis OK: bus_ok kd = true.
Hypothesis ROK: reqs_ok kd = true.
Hypothesis NF: no_fpu kd = true.
Hypothesis WOK: wrap_ok codes stores hold true true single = true.
Hypothesis SOK: single = true -> single_ok kd = true.

(** The inputs in the terms of the machine, when the response registers of
    the wrapper are [f]. *)
Definition in_of (x: outside) (f: front) : inputs :=
  mkinputs (x_arready x) (x_rgo x) (x_awready x) (x_wready x) (x_bgo x)
    (x_awvalid x && x_wvalid x && negb (f_bvalid f)) (x_awidx x) (x_wdata x) (x_arvalid x && negb (f_rvalid f)) (x_aridx x).
Definition pins_of (x: outside) (u: U) : pins :=
  mkpins (x_awvalid x) (x_wvalid x) (x_bready x) (x_arvalid x) (x_rready x) (bus_rd u).

(** The registers of the wrapper hold the state [S]. *)
Definition held (sg: bool) : wsys -> front -> kenv (wrap codes stores hold true true sg) -> Prop :=
  match sg with
  | false => fun S f e => holds codes stores hold true U S f e
  | true => fun S f e => exists s1, full U vw s1 = S /\ inv1 U vw s1 /\ holds1 codes stores hold true U vw s1 f e
  end.

Record stands (w: netdev) (S: wsys) (f: front) : Prop := {
  sd_u: s_u U S = fst (fst w);
  sd_b: s_b U S = snd w;
  sd_held: held single S f (snd (fst w));
  sd_free: c_waiting (s_c U S) || c_reading (s_c U S) = true -> f_rvalid f = false;
  sd_one: c_waiting (s_c U S) && c_reading (s_c U S) = false
}.

Lemma made_perm l1 l2: Permutation l1 l2 -> made l1 = made l2.
Proof.
  unfold made. induction 1 as [|q l1 l2 _ IH|q1 q2 l|l1 l2 l3 _ IH1 _ IH2]; cbn [filter]; [reflexivity | | | congruence].
  - destruct (negb _); cbn [length]; congruence.
  - destruct (negb (Z.eqb (snd q1) 0)), (negb (Z.eqb (snd q2) 0)); reflexivity.
Qed.

(** The loads on the ports are some of those in [gates]. *)
Lemma one_made: single_ok kd = true -> forall u, (made (v_reqs (vw u)) <= 1)%nat.
Proof.
  intros S u. pose proof (single_sound kd S (stB kd u)) as M. destruct (loads_some kd) as (rest & P).
  cbn [uview_of v_reqs]. unfold args. etransitivity; [|exact M].
  assert (G: madeq (kreg_width kd) (stB kd u) (gates kd) = made (asks_of kd (filter is_load (gates kd)) u)) by reflexivity.
  assert (Q: Permutation (asks_of kd (loads_of kd) u ++ asks_of kd rest u) (asks_of kd (filter is_load (gates kd)) u)) by (unfold asks_of; rewrite <- map_app; apply Permutation_map, P).
  rewrite G. rewrite <- (made_perm _ _ Q). unfold made. rewrite filter_app, length_app. lia.
Qed.

(** *** Inputs *)

Lemma in_wired x S f b pm: s_b U S = b -> s_m U S = pm ->
  wired stores U vw (in_of x f) (pins_of x (s_u U S)) S f (inputs_of x (s_u U S) b pm).
Proof.
  intros <- <-. constructor; try reflexivity; try (split; reflexivity).
  - intros n ch src nx _. unfold inputs_of, I_x. destruct (Z.ltb_spec (100065 + 3 * Zpos src) 100064); [lia|].
    replace (100065 + 3 * Zpos src - 100064) with (1 + Zpos src * 3) by lia. rewrite Z.mod_add by lia. cbn [Z.eqb Z.modulo Z.div_eucl].
    replace (100065 + 3 * Zpos src - 100065) with (Zpos src * 3) by lia. rewrite Z.div_mul by lia. reflexivity.
  - intros k c a N. unfold inputs_of, I_req. destruct (Z.ltb_spec (100064 + 3 * Z.of_nat k) 100064); [lia|].
    replace (100064 + 3 * Z.of_nat k - 100064) with (Z.of_nat k * 3) by lia. rewrite Z.mod_mul, Z.div_mul, Nat2Z.id by lia. rewrite (nth_error_nth _ _ (0, 0) N). reflexivity.
Qed.

(** The outputs do not take the place of an input. *)
Lemma wired_same i p S f x y: (forall c, out_code c = false -> y c = x c) -> wired stores U vw i p S f x -> wired stores U vw i p S f y.
Proof.
  intros E []. constructor; try assumption; try (rewrite E by reflexivity; assumption).
  - intros n ch src nx I. rewrite E; [eauto|]. unfold out_code, I_x. destruct (Z.ltb_spec (100065 + 3 * Zpos src) 100064); [lia|].
    replace (100065 + 3 * Zpos src - 100064) with (1 + Zpos src * 3) by lia. rewrite Z.mod_add by lia. reflexivity.
  - intros k c a N. rewrite E; [eauto|]. unfold out_code, I_req. destruct (Z.ltb_spec (100064 + 3 * Z.of_nat k) 100064); [lia|].
    replace (100064 + 3 * Z.of_nat k - 100064) with (Z.of_nat k * 3) by lia. rewrite Z.mod_mul by lia. reflexivity.
  - rewrite !E by reflexivity. assumption.
Qed.

(** *** A cycle of the wrapper *)

Definition windows (x: outside) : Prop := ix (x_awidx x) /\ ix (x_aridx x) /\ 0 <= x_wdata x < 2 ^ 64.

Lemma bus_rd_range u: 0 <= bus_rd u < 2 ^ 64.
Proof. exact (reg_range (bus_design kd) u (KRpseudo (rdreg kd))). Qed.

Lemma in_fits x f u: windows x -> inputs_ok (in_of x f) (pins_of x u).
Proof. intros (A & B & C). split; [split; assumption|]. split; [exact C | apply bus_rd_range]. Qed.

(** What one says of both wrappers. *)
Lemma held_step sg i p S f xt e: wrap_ok codes stores hold true true sg = true -> (sg = true -> single_ok kd = true) ->
  inputs_ok i p -> wired stores U vw i p S f (fun c => xt c 0 0) -> held sg S f e ->
  let e' := wcyc (wrap codes stores hold true true sg) xt e in
  held sg (step i S) (front_next (wr U i S) (c_reading (s_c U S)) p f) e' /\ gave codes stores hold true U vw sg i S f xt e' /\
  (forall j, u64 (nth j (out_wires stores true U vw i S f) 0)) /\ (forall k, (k < nq codes)%nat -> u64 (r_lat (s_r U S) k)).
Proof.
  intros WK SK IO WI H e'. pose proof (unit_view_ok kd (s_u U S) OK ROK NF) as VO. destruct sg; cbn [held] in *.
  - destruct H as (s1 & <- & I1 & H).
    destruct (wrapper_step1 codes stores hold true U uc vw i p s1 f xt e WK VO IO WI H) as [H' G].
    destruct (one_step U uc vw stores hold true (one_made (SK eq_refl)) (args_ok kd ROK NF) (fun w z y u => idle_uview kd OK ROK NF w z y u) i s1 I1 (proj1 IO)) as [E I1'].
    split; [exists (step1 U uc vw stores hold true i s1); auto|]. split; [exact G|].
    destruct H as (st & K & R). eapply design_range1 with (st := with_ext xt st) (single := true); [exact (ok_fits codes stores hold true U uc _ WK) | reflexivity | exact VO | exact IO | exact WI | exact (rel1_ext codes U vw _ _ _ xt R)].
  - destruct (wrapper_step codes stores hold true U uc vw i p S f xt e WK VO IO WI H) as [H' G]. split; [exact H'|]. split; [exact G|].
    destruct H as (st & K & R). eapply design_range with (st := with_ext xt st); [exact (ok_fits codes stores hold true U uc _ WK) | exact VO | exact IO | exact WI | exact (rel_ext codes U _ _ _ xt R)].
Qed.

Lemma held_krel sg S f e: held sg S f e -> exists st, krel (wrap codes stores hold true true sg) st e /\
  mrel codes (s_r U S) st /\ crel (s_c U S) f st /\ bytes (s_m U S).
Proof. destruct sg; cbn [held]; [intros (s1 & <- & _ & st & K & []) | intros (st & K & [])]; exists st; auto. Qed.

(** The outputs are those of the machine. *)
Theorem outputs_ok x u e b pm S f: windows x -> stands (u, e, b) S f -> s_m U S = pm ->
  let i := inputs_of x u b pm in
  (forall j, (j < 16)%nat -> out i e j = nth j (out_wires stores true U vw (in_of x f) S f) 0) /\
  (forall k, (k < nq codes)%nat -> lat i e k = r_lat (s_r U S) k).
Proof.
  intros WX [SU SB H _ _] SM i. cbn [fst snd] in *. subst u.
  assert (WI: wired stores U vw (in_of x f) (pins_of x (s_u U S)) S f (fun c => probed i c 0 0)).
  { apply (wired_same _ _ _ _ i); [|exact (in_wired x S f b pm SB SM)]. intros c C. unfold probed. rewrite C. reflexivity. }
  destruct (held_step single _ _ _ _ (probed i) e WOK SOK (in_fits x f (s_u U S) WX) WI H) as (H' & G & R1 & R2).
  destruct (held_krel _ _ _ _ H') as (st & K & _). destruct (G st K) as [A B].
  assert (M64: forall z, u64 z -> mask 64 z = z) by (intros z Z; unfold mask; rewrite two_power_nat_equiv; apply Z.mod_small; exact Z).
  split.
  - intros j J. unfold out. rewrite (reg_krel _ st); [|exact K | apply mapped_rg; rewrite !in_app_iff; do 3 right; left; apply in_map, in_seq; cbn [length outs]; lia].
    rewrite (A j J). unfold probed. replace (out_code (O_ j)) with true; [apply M64, R1|]. symmetry. unfold out_code, O_. destruct (Z.ltb_spec (100032 + Z.of_nat j) 100064); [apply Z.leb_le; lia | lia].
  - intros k L. unfold lat. rewrite (reg_krel _ st); [|exact K | apply mapped_rg; rewrite !in_app_iff; do 5 right; apply in_map, in_seq; lia].
    rewrite (B k L). unfold probed. replace (out_code (O_lat k)) with true; [apply M64, R2, L|]. symmetry. unfold out_code, O_lat. destruct (Z.ltb_spec (100066 + 3 * Z.of_nat k) 100064); [lia|].
    replace (100066 + 3 * Z.of_nat k - 100064) with (2 + Z.of_nat k * 3) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma given_same l1 l2 l code a: forall k, (forall j, (j < length l)%nat -> l1 (k + j)%nat = l2 (k + j)%nat) -> given_at l1 k l code a = given_at l2 k l code a.
Proof.
  induction l as [|[c y] l IH]; intros k E; [reflexivity|]. cbn [given_at]. destruct (_ && _).
  - specialize (E O). cbn [length] in E. rewrite Nat.add_0_r in E. apply E. lia.
  - apply IH. intros j J. rewrite Nat.add_succ_comm. apply E. cbn [length]. lia.
Qed.

(** ** The theorem *)

(** A cycle of the two netlists, connected, is one of the machine. *)
Theorem net_cycle_ok x w S f: windows x -> stands w S f ->
  let i := in_of x f in let S' := step i S in
  let f' := front_next (wr U i S) (c_reading (s_c U S)) (pins_of x (fst (fst w))) f in
  let w' := net_cycle x w (s_m U S) in
  stands (fst w') S' f' /\ snd w' = s_m U S'.
Proof.
  intros WX ST i S' f' w'. destruct w as [[u e] b]. pose proof (outputs_ok x u e b _ S f WX ST eq_refl) as [O L].
  destruct ST as [SU SB H FR ON]. cbn [fst snd] in *. subst u b. set (y := inputs_of x (s_u U S) (s_b U S) (s_m U S)) in *.
  assert (WI: wired stores U vw i (pins_of x (s_u U S)) S f (fun c => driven y c 0 0)).
  { apply (wired_same _ _ _ _ y); [|exact (in_wired x S f _ _ eq_refl eq_refl)]. intros c C. unfold driven. rewrite C. reflexivity. }
  destruct (held_step single _ _ _ _ (driven y) e WOK SOK (in_fits x f (s_u U S) WX) WI H) as (H' & _).
  unfold w', net_cycle. fold y. cbn [fst snd].
  assert (O': forall j, (j < 16)%nat -> out y e j = nth j (out_wires stores true U vw i S f) 0) by exact O.
  split; [constructor|]; cbn [fst snd].
  - unfold S'. cbn [UrsaAdapterFsm.step s_u]. unfold ucyc_of. rewrite !O' by lia. cbn [nth out_wires]. do 2 f_equal.
    apply functional_extensionality. intros code. apply functional_extensionality. intros a. apply functional_extensionality. intros b0.
    unfold given, answers. symmetry. apply given_same. intros k K. cbn [Nat.add]. apply L.
    unfold nq, load_codes. rewrite length_map. cbn [uview_of v_reqs] in K. unfold args, asks_of in K. rewrite length_map in K. exact K.
  - unfold S'. cbn [UrsaAdapterFsm.step s_b]. unfold slave_next, bus_next. rewrite !O' by lia. cbn [nth out_wires]. rewrite !on_b2z. reflexivity.
  - exact H'.
  - unfold S', f'. cbn [UrsaAdapterFsm.step s_c cregs_next c_waiting c_reading front_next f_rvalid]. unfold accept.
    destruct (c_waiting (s_c U S)) eqn:W, (c_reading (s_c U S)) eqn:R; cbn [orb andb negb] in *; rewrite ?andb_false_r, ?andb_true_r; try discriminate.
    + intros _. rewrite FR by reflexivity. reflexivity.
    + unfold latch. rewrite W. discriminate.
    + unfold latch. rewrite W. cbn [andb]. rewrite orb_false_r. intros A. unfold i, in_of in A. cbn [i_ar] in A. destruct (f_rvalid f); [|reflexivity]. cbn [negb] in A. rewrite andb_false_r in A. discriminate A.
  - unfold S'. cbn [UrsaAdapterFsm.step s_c cregs_next c_waiting c_reading]. unfold accept, latch. destruct (c_waiting (s_c U S)); cbn [negb andb]; rewrite ?andb_false_r; [|reflexivity].
    match goal with |- (if ?q then _ else _) && _ = _ => destruct q; reflexivity end.
  - unfold bus_mem, S'. cbn [UrsaAdapterFsm.step s_m]. unfold mem_next. rewrite !O' by lia. cbn [nth out_wires]. rewrite on_b2z. reflexivity.
Qed.
(** *** What one sees *)

Lemma shown_ok w S f: stands w S f -> s_bvalid w = f_bvalid f /\ s_rvalid w = f_rvalid f /\ s_rdata w = f_rdata f /\
  on (reg_of D (snd (fst w)) (rg R_busy)) = r_busy (s_r U S) /\ Z.eqb (reg_of D (snd (fst w)) KRpc) 1 = isst (r_fsm (s_r U S)) IDLE /\ bytes (s_m U S).
Proof.
  intros [_ _ H _ _]. destruct (held_krel _ _ _ _ H) as (st & K & MR & CR & B). unfold s_bvalid, s_rvalid, s_rdata.
  rewrite !(reg_krel _ st) by (exact K || reflexivity || (apply mapped_rg; rewrite !in_app_iff; cbn [In]; tauto)).
  rewrite (cr_bvalid _ _ _ CR), (cr_rvalid _ _ _ CR), (cr_rdata _ _ _ CR), (mr_busy _ _ _ MR), (mr_fsm _ _ _ MR), !on_b2z.
  repeat (split; [reflexivity|]). split; [destruct (r_fsm (s_r U S)); reflexivity | exact B].
Qed.

Lemma awready_ok x w S f: windows x -> stands w S f -> s_awready x w (s_m U S) = wr U (in_of x f) S.
Proof.
  intros WX ST. destruct w as [[u e] b]. destruct (outputs_ok x u e b _ S f WX ST eq_refl) as [O _]. unfold s_awready.
  rewrite (O 10%nat) by lia. apply on_b2z.
Qed.

(** After a reset. *)
Lemma reset_stands w pm: net_reset w -> bytes pm -> stands w (mksys U (kreset (bus_design kd)) regs0 cregs0 (mkslave None None None) pm) front0.
Proof.
  intros -> B. constructor; try reflexivity. cbn [snd fst]. clear WOK SOK. destruct single; cbn [held].
  - exists (mksys1 U (kreset (bus_design kd)) regs10 cregs0 (mkslave None None None) pm).
    assert (E: full U vw (mksys1 U (kreset (bus_design kd)) regs10 cregs0 (mkslave None None None) pm) = mksys U (kreset (bus_design kd)) regs0 cregs0 (mkslave None None None) pm).
    { unfold full. cbn [s1_u s1_r s1_c s1_b s1_m]. unfold regs_of1. rewrite lat_none by reflexivity. reflexivity. }
    split; [exact E|]. split; [|exact (reset_holds1 codes stores hold true U uc vw (fun _ => in_of (mkout false false false false false false false 0 0 false false 0 false) front0) (fun _ _ _ _ => 0) _ _ pm B)].
    apply inv1_rest; [|unfold ix; cbn; lia]. rewrite E. constructor; reflexivity.
  - exact (reset_holds codes stores hold true U uc vw (fun _ => in_of (mkout false false false false false false false 0 0 false false 0 false) front0) (fun _ _ _ _ => 0) _ _ pm B).
Qed.

(** The memory is not in the netlists. *)
Lemma stands_mem w S f pm: stands w S f -> bytes pm -> stands w (mksys U (s_u U S) (s_r U S) (s_c U S) (s_b U S) pm) f.
Proof.
  destruct w as [[u e] b]. cbn [fst snd]. intros [A B H F O] BY. constructor; try assumption. cbn [fst snd] in *. clear WOK SOK. destruct single; cbn [held] in *.
  - destruct H as (s1 & <- & [X I] & st & K & [M1 M2 M3 M4 _]). exists (mksys1 U (s1_u U s1) (s1_r U s1) (s1_c U s1) (s1_b U s1) pm).
    split; [reflexivity|]. split; [constructor; [exact X | exact I]|]. exists st. split; [exact K|]. constructor; assumption.
  - destruct H as (st & K & [M1 M2 M3 M4 _]). exists st. split; [exact K|]. constructor; assumption.
Qed.

End UNIT.
