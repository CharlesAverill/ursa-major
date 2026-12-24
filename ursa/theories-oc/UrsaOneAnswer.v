(** * Ursa Major: the wrapper with one register for the answers

    If no clock cycle of a unit makes two loads (UrsaOneReq.single_ok),
    ursa-hwgen prints a wrapper that has one register [answer] in place of
    the registers [lat] (board.ml, [single]).  Here is that machine,
    [step1], next to [UrsaAdapterFsm.step].  The answers [lat] are wires:
    [lat[k]] is the low bytes of [answer] if [done[k]], and else 0.

    [one_step]: read as a state of [step] ([full]: the wires in place of
    the registers), [step1] does what [step] does, in every cycle.  So the
    unit, the clock enable, the memory's bus and the CPU's side are the
    same ([one_same]). *)

Require Import Coqlib Axioms AST.
Require Import KIR UrsaBusNet UrsaAdapterData UrsaAdapterFsm UrsaOneReq.
Import ListNotations.
Local Open Scope Z_scope.

Record regs1 : Type := mkregs1 {
  o_fsm: state;
  o_done: nat -> bool; o_answer: Z;
  o_busy: bool;
  o_cur: nat; o_addr: Z; o_wdat: Z; o_size: Z; o_second: bool; o_low: Z;
  o_arv: bool; o_awv: bool; o_wv: bool
}.

(** [done[k] ? answer[8n-1:0] : 0], for a load of [n] bytes *)
Definition lat_wire (reqs: list (Z * Z)) (r: regs1) (k: nat) : Z :=
  if o_done r k then match nth_error reqs k with Some (c, _) => o_answer r mod 2 ^ (8 * (c - 256)) | None => 0 end else 0.

Definition regs_of1 (reqs: list (Z * Z)) (r: regs1) : regs :=
  mkregs (o_fsm r) (o_done r) (lat_wire reqs r) (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) (o_arv r) (o_awv r) (o_wv r).

(** [need[0] | need[1] ..] and the like: at most one is not 0. *)
Definition need (done: nat -> bool) (reqs: list (Z * Z)) (k: nat) : bool :=
  match nth_error reqs k with Some (_, a) => negb (Z.eqb a 0) && negb (done k) | None => false end.
Fixpoint any (f: nat -> Z * Z -> Z) (k: nat) (l: list (Z * Z)) : Z :=
  match l with nil => 0 | q :: l => Z.lor (f k q) (any f (S k) l) end.

Section MACHINE.

Variable U: Type.
Variable ucyc: Z -> Z -> (Z -> Z -> Z -> Z) -> U -> U.
Variable view: U -> uview.
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.
Variable reread: bool.

Notation sys := (sys U).
Notation step := (step U ucyc view stores hold reread).
Notation steps := (steps U ucyc view stores hold reread).
Notation rest := (rest U).
Notation posted := (posted U view).
Notation again := (again U).
Notation rvalid := (rvalid U).
Notation bvalid := (bvalid U).
Notation rdata := (rdata U).
Notation ce := (ce U view reread).
Notation run := (run U view reread).
Notation wr := (wr U).
Notation we := (we U).

Record sys1 : Type := mksys1 { s1_u: U; s1_r: regs1; s1_c: cregs; s1_b: slave; s1_m: Z -> Z }.

(** The machine with its wires [lat]. *)
Definition full (s: sys1) : sys :=
  mksys U (s1_u s) (regs_of1 (v_reqs (view (s1_u s))) (s1_r s)) (s1_c s) (s1_b s) (s1_m s).

Section CYCLE.

Variable i: inputs.
Variable s1: sys1.
Let s := full s1.
Let v := view (s1_u s1).
Let r := s1_r s1.
Let nd := need (o_done r) (v_reqs v).

Definition regs1_next : regs1 :=
  match o_fsm r with
  | IDLE =>
      if wr i s then mkregs1 IDLE none 0 (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) (o_arv r) (o_awv r) (o_wv r)
      else if posted s then
        mkregs1 WRITE (o_done r) (o_answer r) (o_busy r) (o_cur r) (v_ret v) (fst (fst (st_case stores v))) (snd (fst (st_case stores v))) false (o_low r) (o_arv r) true true
      else if run s then
        if existsb nd (seq 0 (length (v_reqs v)))
        then mkregs1 READ (o_done r) (o_answer r) (o_busy r)
               (Z.to_nat (any (fun k _ => if nd k then Z.of_nat k else 0) 0 (v_reqs v)))
               (any (fun _ q => snd q) 0 (v_reqs v)) (o_wdat r)
               (any (fun k q => if nd k then fst q - 256 else 0) 0 (v_reqs v)) false (o_low r) true (o_awv r) (o_wv r)
        else mkregs1 IDLE none 0 (Z.eqb (v_status v) 1) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) (o_arv r) (o_awv r) (o_wv r)
      else r
  | READ =>
      let arv := if i_arready i then false else o_arv r in
      if rvalid i s then
        if again s
        then mkregs1 READ (o_done r) (o_answer r) (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) true (rdata s) true (o_awv r) (o_wv r)
        else mkregs1 IDLE (fun k => o_done r k || nd k) (w_loaded (o_addr r) (o_size r) (rdata s) (o_low r) (o_second r))
               (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) arv (o_awv r) (o_wv r)
      else mkregs1 READ (o_done r) (o_answer r) (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) arv (o_awv r) (o_wv r)
  | WRITE =>
      let awv := if i_awready i then false else o_awv r in
      let wv := if i_wready i then false else o_wv r in
      if bvalid i s then
        if again s
        then mkregs1 WRITE (o_done r) (o_answer r) (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) true (o_low r) (o_arv r) true true
        else mkregs1 NEXT (o_done r) (o_answer r) (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) (o_arv r) awv wv
      else mkregs1 WRITE (o_done r) (o_answer r) (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) (o_arv r) awv wv
  | NEXT => mkregs1 RESUME (o_done r) (o_answer r) (o_busy r) (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) (o_arv r) (o_awv r) (o_wv r)
  | RESUME => mkregs1 IDLE none 0 false (o_cur r) (o_addr r) (o_wdat r) (o_size r) (o_second r) (o_low r) (o_arv r) (o_awv r) (o_wv r)
  end.

(** The rest of the wrapper is printed as for [step], and is a function of
    the wires: the words of the unit's port, the answers that the circuit
    gets, the CPU's side, the bus. *)
Definition step1 : sys1 :=
  mksys1 (ucyc (w_ctl U view reread i s) (w_dat U view stores i s) (given U view s) (s1_u s1))
    regs1_next (cregs_next U view hold reread i s) (slave_next U i s) (mem_next U i s).

End CYCLE.

Fixpoint steps1 (inp: nat -> inputs) (s: sys1) (n: nat) : sys1 :=
  match n with O => s | S n => step1 (inp n) (steps1 inp s n) end.

(** ** They do the same *)

(** No cycle makes two loads; their sizes are 1, 2, 4 or 8. *)
Hypothesis ONE: forall u, (made (v_reqs (view u)) <= 1)%nat.
Hypothesis LOADS: forall u, loads_ok (view u).
Hypothesis idle_view: forall w z xt u, c_ce w = 0 -> c_we w = 0 -> view (ucyc w z xt u) = view u.

(** Load [k] of the cycle is the one that the unit makes. *)
Definition the_load (s: sys1) (k: nat) (c a: Z) : Prop := nth_error (v_reqs (view (s1_u s))) k = Some (c, a) /\ a <> 0.

(** What is true of the states of [step1]. *)
Record inv1 (s: sys1) : Prop := {
  i1_ix: ix (c_idx (s1_c s));
  i1_fsm: match o_fsm (s1_r s) with
    | IDLE => o_done (s1_r s) = none \/
              posted (full s) = false /\ exists k c a, the_load s k c a /\ o_done (s1_r s) = upd none k true
    | READ => o_done (s1_r s) = none /\ posted (full s) = false /\ the_load s (o_cur (s1_r s)) (o_size (s1_r s) + 256) (o_addr (s1_r s))
    | _ => o_done (s1_r s) = none
    end
}.

Lemma loaded_range addr n rdata low second: size_ok n -> 0 <= w_loaded addr n rdata low second < 2 ^ (8 * n).
Proof.
  intros S. unfold w_loaded. set (x := Z.shiftr _ _). assert (M: 0 <= mask 64 x < 2 ^ 64) by (unfold mask; change (two_power_nat 64) with (2 ^ 64); apply Z.mod_pos_bound; lia).
  destruct (Z.eqb_spec n 8) as [->|N]; [exact M|].
  assert (E: mask 64 (mask 64 (Z.shiftl 1 (8 * n)) - 1) = Z.ones (8 * n)) by (destruct S as [->|[->|[->| ->]]]; [reflexivity..|congruence]).
  rewrite E, Z.land_ones by (unfold size_ok in S; lia). apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; unfold size_ok in S; lia.
Qed.

Lemma lat_none reqs r: o_done r = none -> lat_wire reqs r = cleared.
Proof. intros D. apply functional_extensionality. intros k. unfold lat_wire. rewrite D. reflexivity. Qed.

Lemma lat_clear reqs f x bu cu ad wd si se lo a1 a2 a3: lat_wire reqs (mkregs1 f none x bu cu ad wd si se lo a1 a2 a3) = cleared.
Proof. apply lat_none. reflexivity. Qed.

(** The multiplexers with at most one input. *)
Lemma any_zero f l: forall k, (forall j q, nth_error l j = Some q -> f (k + j)%nat q = 0) -> any f k l = 0.
Proof.
  induction l as [|q l IH]; intros k H; [reflexivity|]. cbn [any]. rewrite <- (Nat.add_0_r k) at 1. rewrite (H O q eq_refl).
  apply IH. intros j x N. rewrite Nat.add_succ_comm. exact (H (S j) x N).
Qed.

Lemma any_one f l: forall k n q, nth_error l n = Some q -> (forall j x, nth_error l j = Some x -> j <> n -> f (k + j)%nat x = 0) -> any f k l = f (k + n)%nat q.
Proof.
  induction l as [|q0 l IH]; intros k n q N H; [destruct n; discriminate|]. cbn [any]. destruct n as [|n].
  - inv N. rewrite any_zero; [rewrite Z.lor_0_r, Nat.add_0_r; reflexivity|]. intros j x N. rewrite Nat.add_succ_comm. apply (H (S j) x N). discriminate.
  - rewrite <- (Nat.add_0_r k) at 1. rewrite (H O q0 eq_refl) by discriminate. rewrite Z.lor_0_l, (IH (S k) n q N); [f_equal; lia|].
    intros j x N' NE. rewrite Nat.add_succ_comm. apply (H (S j) x N'). congruence.
Qed.

(** [first_need] is the request of [need]. *)
Lemma needed_none D l: first_need D 0 l = None -> forall k, need D l k = false.
Proof.
  intros F k. unfold need. destruct (nth_error l k) as [[c a]|] eqn:N; [|reflexivity]. destruct (Z.eqb_spec a 0) as [|NZ]; [reflexivity|].
  pose proof (first_need_none D l 0 F k c a N NZ) as X. cbn [Nat.add] in X. rewrite X. reflexivity.
Qed.

Lemma needed_some D l k n a: first_need D 0 l = Some (k, n, a) -> nth_error l k = Some (n + 256, a) /\ a <> 0 /\ need D l k = true.
Proof.
  intros F. destruct (first_need_some D l 0 k n a F) as (j & c & K & N & -> & NZ & DK). cbn in K. subst j.
  replace (c - 256 + 256) with c by lia. split; [exact N|]. split; [exact NZ|]. unfold need. rewrite N, DK. apply Z.eqb_neq in NZ. rewrite NZ. reflexivity.
Qed.

Lemma need_seq D l k: need D l k = true -> existsb (need D l) (seq 0 (length l)) = true.
Proof.
  intros N. apply existsb_exists. exists k. split; [|exact N]. apply in_seq. split; [lia|]. apply nth_error_Some. unfold need in N. destruct (nth_error l k); [discriminate | discriminate].
Qed.

Theorem one_step i s: inv1 s -> in_ok i -> full (step1 i s) = step i (full s) /\ inv1 (step1 i s).
Proof.
  intros [X I] IO. pose proof (ONE (s1_u s)) as O1. pose proof (made_one _ O1) as UNI. pose proof (LOADS (s1_u s)) as LO.
  pose proof (idx_next U ucyc view stores hold reread i (full s) IO X) as X'.
  (* the unit, when it has neither a clock cycle nor a write *)
  assert (SAME: ce (full s) = false -> we i (full s) = false -> view (s1_u (step1 i s)) = view (s1_u s)).
  { intros C W. destruct (w_ctl_fields U view reread i (full s) IO X) as (F1 & F2 & _). rewrite C, W in *. apply idle_view; assumption. }
  assert (GO: forall r', regs1_next i s = r' -> regs_of1 (v_reqs (view (s1_u (step1 i s)))) r' = regs_next U view stores reread i (full s) -> full (step1 i s) = step i (full s)).
  { intros r' E1 E2. unfold full at 1. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E1, E2. reflexivity. }
  assert (CEI: o_fsm (s1_r s) <> IDLE -> ce (full s) = false) by (intros N; apply ce_not_idle; exact N).
  destruct (o_fsm (s1_r s)) eqn:F.
  - (* IDLE *)
    destruct (wr i (full s)) eqn:WR.
    { assert (E: regs1_next i s = mkregs1 IDLE none 0 (o_busy (s1_r s)) (o_cur (s1_r s)) (o_addr (s1_r s)) (o_wdat (s1_r s)) (o_size (s1_r s)) (o_second (s1_r s)) (o_low (s1_r s)) (o_arv (s1_r s)) (o_awv (s1_r s)) (o_wv (s1_r s)))
        by (unfold regs1_next; rewrite F, WR; reflexivity).
      split.
      - apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. fold (full s). rewrite WR. unfold regs_of1. rewrite lat_clear. reflexivity.
      - constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E. left. reflexivity. }
    assert (WE: we i (full s) = false) by (unfold we; rewrite WR; cbn [full s_r regs_of1 r_fsm]; rewrite F; reflexivity).
    destruct (posted (full s)) eqn:P.
    { destruct I as [D|[P' _]]; [|congruence].
      assert (C: ce (full s) = false) by (unfold ce; rewrite P, andb_false_r; reflexivity).
      eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F, WR, P; reflexivity).
      split.
      - apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. fold (full s). rewrite WR, P.
        unfold regs_of1. rewrite !lat_none by exact D. reflexivity.
      - constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E. exact D. }
    destruct (run (full s)) eqn:R.
    2: { assert (C: ce (full s) = false) by (unfold ce; rewrite R, andb_false_r; reflexivity).
      assert (E: regs1_next i s = s1_r s) by (unfold regs1_next; rewrite F, WR, P, R; reflexivity). pose proof (SAME C WE) as V.
      split.
      - apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. fold (full s). rewrite WR, P, R, V. reflexivity.
      - constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E, F. destruct I as [D|[_ (k & c & a & [N NZ] & D)]]; [left; exact D|]. right. split.
        + unfold posted in *. cbn [full s_r s_u regs_of1 r_busy] in *. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E, V. exact P.
        + exists k, c, a. unfold the_load. rewrite V. auto. }
    destruct (first_need (o_done (s1_r s)) 0 (v_reqs (view (s1_u s)))) as [[[k n] a]|] eqn:ND.
    + (* the load *)
      destruct (needed_some _ _ _ _ _ ND) as (N & NZ & NK).
      assert (C: ce (full s) = false) by (unfold ce, needed; cbn [full s_r s_u regs_of1 r_fsm r_done]; rewrite ND, andb_false_r; reflexivity).
      pose proof (SAME C WE) as V.
      assert (OTH: forall j q, nth_error (v_reqs (view (s1_u s))) j = Some q -> j <> k -> snd q = 0 /\ need (o_done (s1_r s)) (v_reqs (view (s1_u s))) j = false).
      { intros j [c' a'] N' NE. cbn [snd]. unfold need. rewrite N'. destruct (Z.eqb_spec a' 0) as [->|NZ']; [auto|]. destruct (NE (UNI _ _ _ _ _ _ N' N NZ' NZ)). }
      assert (E: regs1_next i s = mkregs1 READ (o_done (s1_r s)) (o_answer (s1_r s)) (o_busy (s1_r s)) k a (o_wdat (s1_r s)) n false (o_low (s1_r s)) true (o_awv (s1_r s)) (o_wv (s1_r s))).
      { unfold regs1_next. rewrite F, WR, P, R, (need_seq _ _ _ NK).
        rewrite (any_one (fun j _ => if need _ _ j then Z.of_nat j else 0) _ 0 k _ N) by (intros j q N' NE; cbn [Nat.add]; rewrite (proj2 (OTH _ _ N' NE)); reflexivity).
        rewrite (any_one (fun _ q => snd q) _ 0 k _ N) by (intros j q N' NE; exact (proj1 (OTH _ _ N' NE))).
        rewrite (any_one (fun j q => if need _ _ j then fst q - 256 else 0) _ 0 k _ N) by (intros j q N' NE; cbn [Nat.add]; rewrite (proj2 (OTH _ _ N' NE)); reflexivity).
        cbn [Nat.add]. rewrite NK. cbn [fst snd]. rewrite Nat2Z.id. f_equal. lia. }
      assert (D: o_done (s1_r s) = none).
      { destruct I as [D|[_ (k' & c & a' & [N' NZ'] & D)]]; [exact D|]. exfalso. pose proof (UNI _ _ _ _ _ _ N' N NZ' NZ) as ->.
        unfold need in NK. rewrite N, D in NK. unfold upd in NK. rewrite Nat.eqb_refl, andb_false_r in NK. discriminate. }
      split.
      * apply (GO _ E). unfold regs_next, needed. cbn [full s_r s_u regs_of1 r_fsm r_done]. rewrite F. fold (full s). rewrite WR, P, R, ND.
        unfold regs_of1. rewrite !lat_none by exact D. reflexivity.
      * constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E. cbn [o_fsm o_done o_cur o_size o_addr]. split; [exact D|]. split.
        -- unfold posted in *. cbn [full s_r s_u regs_of1 r_busy] in *. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E, V. exact P.
        -- unfold the_load. rewrite V. auto.
    + (* a clock cycle of the unit *)
      assert (NN: existsb (need (o_done (s1_r s)) (v_reqs (view (s1_u s)))) (seq 0 (length (v_reqs (view (s1_u s))))) = false).
      { apply not_true_is_false. intros T. apply existsb_exists in T. destruct T as (k & _ & T). rewrite (needed_none _ _ ND k) in T. discriminate. }
      eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F, WR, P, R, NN; reflexivity).
      split.
      * apply (GO _ E). unfold regs_next, needed. cbn [full s_r s_u regs_of1 r_fsm r_done]. rewrite F. fold (full s). rewrite WR, P, R, ND. unfold regs_of1. rewrite lat_clear. reflexivity.
      * constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E. left. reflexivity.
  - (* READ *)
    destruct I as (D & P & [N NZ]). pose proof (CEI ltac:(discriminate)) as C.
    assert (WE: we i (full s) = false) by (unfold we, wr; cbn [full s_r regs_of1 r_fsm]; rewrite F, andb_false_r; reflexivity). pose proof (SAME C WE) as V.
    assert (PP: o_busy (regs1_next i s) = o_busy (s1_r s) -> posted (full (step1 i s)) = false).
    { intros B. unfold posted in *. cbn [full s_r s_u regs_of1 r_busy] in *. change (s1_r (step1 i s)) with (regs1_next i s). rewrite B, V. exact P. }
    destruct (rvalid i (full s)) eqn:RV; [destruct (again (full s)) eqn:G|].
    + eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F, RV, G; reflexivity). split.
      * apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. fold (full s). rewrite RV, G. unfold regs_of1. rewrite !lat_none by exact D. reflexivity.
      * constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). specialize (PP ltac:(rewrite E; reflexivity)). rewrite E. cbn [o_fsm o_done o_cur o_size o_addr].
        split; [exact D|]. split; [exact PP|]. unfold the_load. rewrite V. auto.
    + eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F, RV, G; reflexivity).
      assert (DN: (fun k => o_done (s1_r s) k || need (o_done (s1_r s)) (v_reqs (view (s1_u s))) k) = upd none (o_cur (s1_r s)) true).
      { apply functional_extensionality. intros k. rewrite D. unfold none at 1, upd, need. cbn [orb]. destruct (Nat.eqb_spec k (o_cur (s1_r s))) as [->|NE].
        - rewrite N. apply Z.eqb_neq in NZ. rewrite NZ. reflexivity.
        - destruct (nth_error _ k) as [[c' a']|] eqn:N'; [|reflexivity]. destruct (Z.eqb_spec a' 0) as [|NZ']; [reflexivity|]. destruct (NE (UNI _ _ _ _ _ _ N' N NZ' NZ)). }
      rewrite DN in E. split.
      * apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. fold (full s). rewrite RV, G. rewrite V.
        unfold regs_of1. cbn [o_fsm o_done o_answer o_busy o_cur o_addr o_wdat o_size o_second o_low o_arv o_awv o_wv r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv].
        rewrite (lat_none _ (s1_r s) D), D. f_equal. apply functional_extensionality. intros k. unfold lat_wire, upd. cbn [o_done o_answer].
        destruct (Nat.eqb_spec k (o_cur (s1_r s))) as [->|]; [|reflexivity]. rewrite N. destruct (LO _ _ _ N) as [SZ _].
        replace (o_size (s1_r s) + 256 - 256) with (o_size (s1_r s)) in * by lia. apply Z.mod_small. apply loaded_range. exact SZ.
      * constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). specialize (PP ltac:(rewrite E; reflexivity)). rewrite E. cbn [o_fsm o_done].
        right. split; [exact PP|]. exists (o_cur (s1_r s)), (o_size (s1_r s) + 256), (o_addr (s1_r s)). split; [|reflexivity]. unfold the_load. rewrite V. auto.
    + eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F, RV; reflexivity). split.
      * apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. fold (full s). rewrite RV. unfold regs_of1. rewrite !lat_none by exact D. reflexivity.
      * constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). specialize (PP ltac:(rewrite E; reflexivity)). rewrite E. cbn [o_fsm o_done o_cur o_size o_addr].
        split; [exact D|]. split; [exact PP|]. unfold the_load. rewrite V. auto.
  - (* WRITE *)
    destruct (bvalid i (full s)) eqn:BV; [destruct (again (full s)) eqn:G|];
      (eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F, BV, ?G; reflexivity); split;
       [ apply (GO _ E); unfold regs_next; cbn [full s_r regs_of1 r_fsm]; rewrite F; fold (full s); rewrite BV, ?G; unfold regs_of1; rewrite !lat_none by exact I; reflexivity
       | constructor; [exact X'|]; change (s1_r (step1 i s)) with (regs1_next i s); rewrite E; exact I ]).
  - (* NEXT *)
    eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F; reflexivity). split.
    + apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. unfold regs_of1. rewrite !lat_none by exact I. reflexivity.
    + constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E. exact I.
  - (* RESUME *)
    eassert (E: regs1_next i s = _) by (unfold regs1_next; rewrite F; reflexivity). split.
    + apply (GO _ E). unfold regs_next. cbn [full s_r regs_of1 r_fsm]. rewrite F. unfold regs_of1. rewrite lat_clear. reflexivity.
    + constructor; [exact X'|]. change (s1_r (step1 i s)) with (regs1_next i s). rewrite E. left. reflexivity.
Qed.

(** *** Every run from the reset *)

Lemma inv1_rest s: rest (full s) -> ix (c_idx (s1_c s)) -> inv1 s.
Proof. intros [F _ _ _ _ D _] X. constructor; [exact X|]. cbn [full s_r regs_of1 r_fsm r_done] in F, D. rewrite F. left. exact D. Qed.

Theorem one_same inp s0: rest (full s0) -> ix (c_idx (s1_c s0)) -> (forall t, in_ok (inp t)) ->
  forall n, full (steps1 inp s0 n) = steps inp (full s0) n /\ s1_u (steps1 inp s0 n) = s_u U (steps inp (full s0) n).
Proof.
  intros R X I n. assert (H: full (steps1 inp s0 n) = steps inp (full s0) n /\ inv1 (steps1 inp s0 n)).
  { induction n as [|n [E V]]; [split; [reflexivity | exact (inv1_rest _ R X)]|]. cbn [steps1 UrsaAdapterFsm.steps].
    destruct (one_step (inp n) _ V (I n)) as [E' V']. rewrite <- E. auto. }
  destruct H as [H _]. split; [exact H|]. rewrite <- H. reflexivity.
Qed.

End MACHINE.
