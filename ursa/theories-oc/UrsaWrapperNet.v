(** * Ursa Major: the netlist of the board wrapper

    ursa-hwgen prints the netlist of [UrsaWrapper.wrap] as Verilog, with
    Kôika's printer.  [wrapper_step]: a clock cycle of that netlist is a
    step of [UrsaAdapterFsm.step], the machine that the theorems about
    boards have; [wrapper_step1] is the same for [UrsaOneAnswer.step1].
    [wrapper_run], [wrapper_run1]: so is every run from the reset.
    [unit_view_ok]: the theorems' units show what the wrapper needs.

    Of the memory's bus, [slave_next] and [mem_next] in [step] are the
    model of the other side: [wired] says that its answers are on the
    netlist's inputs. *)

From Koika Require Import Environments.
Require Import Coqlib Axioms AST Memdata.
From Stdlib Require Import List.
Require Import KIR KIRwf KoikaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs UrsaCircuit UrsaAdapterFsm UrsaAdapterUnit UrsaOneAnswer.
Require UrsaUnit UrsaBits.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof.
Import ListNotations.
Local Open Scope Z_scope.

Section NET.

Variable codes: list Z.
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.
Variable reread: bool.
Variable U: Type.
Variable ucyc: Z -> Z -> (Z -> Z -> Z -> Z) -> U -> U.
Variable view: U -> uview.

(** The wrapper with a register for each answer, or ([true]) with one. *)
Notation D single := (wrap codes stores hold reread true single).
Notation ok single := (wrap_ok codes stores hold reread true single = true).
Notation step := (step U ucyc view stores hold reread).
Notation step1 := (step1 U ucyc view stores hold reread).
Notation full := (full U view).
Notation wired := (wired stores U view).
Notation view_ok := (view_ok codes stores).
Notation out_wires := (out_wires stores reread U view).

(** The registers of the netlist hold a state of the machine. *)
Definition holds (s: sys U) (f: front) (e: kenv (D false)) : Prop := exists st, krel (D false) st e /\ rel codes U s f st.
Definition holds1 (s: sys1 U) (f: front) (e: kenv (D true)) : Prop := exists st, krel (D true) st e /\ rel1 codes U view s f st.

(** In the cycle that led to [e] the netlist's outputs were these: each has
    asked with its value, and got an answer ([x]) that is in a register. *)
Definition gave (single: bool) (i: inputs) (s: sys U) (f: front) (x: Z -> Z -> Z -> Z) (e: kenv (D single)) : Prop :=
  forall st, krel (D single) st e -> asked codes stores reread U view i s f x st.

Lemma mapped_rg (single: bool) n: In n ([R_busy; R_cur; R_addr; R_wdat; R_size; R_second; R_low; R_arv; R_awv; R_wv]
        ++ (if single then [R_answer] else map R_lat (seq 0 (nq codes)))
        ++ [R_waiting; R_reading; R_idx; R_held; R_fault; R_bvalid; R_rvalid; R_rdata]
        ++ map R_out (seq 0 (length (outs codes stores reread true))) ++ map R_done (seq 0 (nq codes)) ++ map R_olat (seq 0 (nq codes))) ->
  kd_mapped (D single) (rg n) = true.
Proof. intros I. apply existsb_exists. exists (Pos.of_succ_nat n). split; [apply in_map_iff; eauto | apply Pos.eqb_refl]. Qed.

(** A cycle of the netlist is the rule's. *)
Lemma net_cycle (single: bool) st e xt: ok single -> krel (D single) st e ->
  krel (D single) (after ww (with_ext xt st) (with_ext xt st) (kd_rule (D single))) (wcyc (D single) xt e).
Proof.
  intros OK R. unfold wrap_ok in OK. rewrite !andb_true_iff in OK. destruct OK as [[WF O] _].
  destruct (once (kd_rule (D single))) as [l|] eqn:OE; [|discriminate].
  destruct (once_after ww (with_ext xt st) _ l nil (with_ext xt st) OE (fun _ _ => @in_nil _ _)) as (w & E & _).
  apply wcyc_krel with (st := with_ext xt st); [exact WF | | reflexivity |].
  - unfold kcycle. change (kreg_width (D single)) with ww. rewrite E. reflexivity.
  - intros r i M. rewrite (R r i M). destruct r; try reflexivity. rewrite kmap_ext in M. discriminate.
Qed.

Lemma ok_fits (single: bool): ok single -> fits codes stores hold = true.
Proof. unfold wrap_ok. rewrite !andb_true_iff. tauto. Qed.

Lemma krel_same (single: bool) st st' e n: krel (D single) st e -> krel (D single) st' e -> kd_mapped (D single) (rg n) = true -> st' (rg n) = st (rg n).
Proof. intros A B M. destruct (kmap (D single) (rg n)) as [i|] eqn:K; [rewrite <- (A _ _ K), <- (B _ _ K); reflexivity | destruct (kmap_mapped _ _ M K)]. Qed.

Lemma asked_gave (single: bool) i s f x st e: krel (D single) st e -> asked codes stores reread U view i s f x st -> gave single i s f x e.
Proof.
  intros K [A B] st' K'. split.
  - intros j J. rewrite <- (A j J). apply (krel_same single st st' e); auto. apply mapped_rg. rewrite !in_app_iff. do 3 right. left. apply in_map, in_seq. cbn [length outs]. lia.
  - intros k L. rewrite <- (B k L). apply (krel_same single st st' e); auto. apply mapped_rg. rewrite !in_app_iff. do 5 right. apply in_map, in_seq. lia.
Qed.

(** The answers in the state are what the environment gives. *)
Lemma rel_ext s f st xt: rel codes U s f st -> rel codes U s f (with_ext xt st).
Proof. intros [[] L [] R B]. constructor; [constructor | | constructor | |]; assumption. Qed.
Lemma rel1_ext s f st xt: rel1 codes U view s f st -> rel1 codes U view s f (with_ext xt st).
Proof. intros [[] L [] R B]. constructor; [constructor | | constructor | |]; assumption. Qed.

Theorem wrapper_step i p s f xt e: ok false ->
  view_ok (view (s_u U s)) -> inputs_ok i p -> wired i p s f (fun c => xt c 0 0) -> holds s f e ->
  let e' := wcyc (D false) xt e in
  holds (step i s) (front_next (wr U i s) (c_reading (s_c U s)) p f) e' /\ gave false i s f xt e'.
Proof.
  intros OK VO IO WI (st & K & R) e'. pose proof (net_cycle false st e xt OK K) as K'.
  destruct (design_step codes stores hold reread false (ok_fits _ OK) U ucyc view i p s f (with_ext xt st) eq_refl VO IO WI (rel_ext _ _ _ xt R)) as [R' A].
  split; [exists (after ww (with_ext xt st) (with_ext xt st) (kd_rule (D false))); auto|]. exact (asked_gave _ _ _ _ _ _ _ K' A).
Qed.

Theorem wrapper_step1 i p s f xt e: ok true ->
  view_ok (view (s1_u U s)) -> inputs_ok i p -> wired i p (full s) f (fun c => xt c 0 0) -> holds1 s f e ->
  let e' := wcyc (D true) xt e in
  holds1 (step1 i s) (front_next (wr U i (full s)) (c_reading (s1_c U s)) p f) e' /\ gave true i (full s) f xt e'.
Proof.
  intros OK VO IO WI (st & K & R) e'. pose proof (net_cycle true st e xt OK K) as K'.
  destruct (design_step1 codes stores hold reread true (ok_fits _ OK) U ucyc view i p s f (with_ext xt st) eq_refl VO IO WI (rel1_ext _ _ _ xt R)) as [R' A].
  split; [exists (after ww (with_ext xt st) (with_ext xt st) (kd_rule (D true))); auto|]. exact (asked_gave _ _ _ _ _ _ _ K' A).
Qed.

(** What [wired] asks for exists, for any inputs. *)
Definition wire (i: inputs) (p: pins) (s: sys U) (c: Z) : Z :=
  let v := view (s_u U s) in
  if Z.ltb c 100064 then
    nth (Z.to_nat (c - 100000))
      [v_cmd v; v_status v; v_pc v; v_ret v; b2z (i_arready i); b2z (rvalid U i s); rdata U s; 0;
       b2z (i_awready i); b2z (i_wready i); b2z (bvalid U i s); 0; b2z (p_awvalid p); b2z (p_wvalid p); i_widx i; i_wdata i;
       b2z (p_bready p); b2z (p_arvalid p); i_aridx i; b2z (p_rready p); p_bus p] 0
  else if Z.eqb ((c - 100064) mod 3) 0 then snd (nth (Z.to_nat ((c - 100064) / 3)) (v_reqs v) (0, 0))
  else v_x v (Z.to_pos ((c - 100065) / 3)).

Lemma wired_exists i p s f: i_wr i = p_awvalid p && p_wvalid p && negb (f_bvalid f) -> i_ar i = p_arvalid p && negb (f_rvalid f) ->
  wired i p s f (wire i p s).
Proof.
  intros IW IA. constructor; try reflexivity; try assumption; try (split; reflexivity).
  - intros n ch src nx _. unfold wire, I_x. destruct (Z.ltb_spec (100065 + 3 * Zpos src) 100064); [lia|].
    replace (100065 + 3 * Zpos src - 100064) with (1 + Zpos src * 3) by lia. rewrite Z.mod_add by lia. cbn [Z.eqb Z.modulo Z.div_eucl].
    replace (100065 + 3 * Zpos src - 100065) with (Zpos src * 3) by lia. rewrite Z.div_mul by lia. reflexivity.
  - intros k c a N. unfold wire, I_req. destruct (Z.ltb_spec (100064 + 3 * Z.of_nat k) 100064); [lia|].
    replace (100064 + 3 * Z.of_nat k - 100064) with (Z.of_nat k * 3) by lia. rewrite Z.mod_mul, Z.div_mul, Nat2Z.id by lia. rewrite (nth_error_nth _ _ (0, 0) N). reflexivity.
Qed.

(** ** Every run *)

Section RUNS.

Variable inp: nat -> inputs.
Variable pin: nat -> pins.
Variable xt: nat -> Z -> Z -> Z -> Z.

Fixpoint nets (single: bool) (n: nat) : kenv (D single) :=
  match n with O => kreset (D single) | S n => wcyc (D single) (xt n) (nets single n) end.

Section FROM.
Variables (u: U) (b: slave) (pm: Z -> Z).
Hypothesis BYTES: UrsaAdapterData.bytes pm.

Notation run n := (steps U ucyc view stores hold reread inp (mksys U u regs0 cregs0 b pm) n).
Notation run1 n := (steps1 U ucyc view stores hold reread inp (mksys1 U u regs10 cregs0 b pm) n).

Fixpoint fronts (n: nat) : front :=
  match n with O => front0 | S n => front_next (wr U (inp n) (run n)) (c_reading (s_c U (run n))) (pin n) (fronts n) end.
Fixpoint fronts1 (n: nat) : front :=
  match n with O => front0 | S n => front_next (wr U (inp n) (full (run1 n))) (c_reading (s1_c U (run1 n))) (pin n) (fronts1 n) end.

Lemma reset_holds: holds (run 0) front0 (nets false 0).
Proof.
  exists UrsaUnit.kinit. split; [apply krel_reset; cbn; lia|].
  constructor; [constructor | | constructor | |]; try reflexivity; try exact BYTES; try (split; [reflexivity|]; unfold ix; cbn; lia); try (intros k; reflexivity).
Qed.
Lemma reset_holds1: holds1 (run1 0) front0 (nets true 0).
Proof.
  exists UrsaUnit.kinit. split; [apply krel_reset; cbn; lia|].
  constructor; [constructor | | constructor | |]; try reflexivity; try exact BYTES; try (split; [reflexivity|]; unfold ix; cbn; lia); try (intros k; reflexivity).
Qed.

Theorem wrapper_run: ok false ->
  (forall n, view_ok (view (s_u U (run n))) /\ inputs_ok (inp n) (pin n) /\ wired (inp n) (pin n) (run n) (fronts n) (fun c => xt n c 0 0)) ->
  forall n, holds (run n) (fronts n) (nets false n) /\ gave false (inp n) (run n) (fronts n) (xt n) (nets false (S n)).
Proof.
  intros OK H. assert (R: forall n, holds (run n) (fronts n) (nets false n)).
  { induction n as [|n IH]; [exact reset_holds|]. destruct (H n) as (V & I & W). exact (proj1 (wrapper_step _ _ _ _ _ _ OK V I W IH)). }
  intros n. split; [apply R|]. destruct (H n) as (V & I & W). exact (proj2 (wrapper_step _ _ _ _ _ _ OK V I W (R n))).
Qed.

Theorem wrapper_run1: ok true ->
  (forall n, view_ok (view (s1_u U (run1 n))) /\ inputs_ok (inp n) (pin n) /\ wired (inp n) (pin n) (full (run1 n)) (fronts1 n) (fun c => xt n c 0 0)) ->
  forall n, holds1 (run1 n) (fronts1 n) (nets true n) /\ gave true (inp n) (full (run1 n)) (fronts1 n) (xt n) (nets true (S n)).
Proof.
  intros OK H. assert (R: forall n, holds1 (run1 n) (fronts1 n) (nets true n)).
  { induction n as [|n IH]; [exact reset_holds1|]. destruct (H n) as (V & I & W). exact (proj1 (wrapper_step1 _ _ _ _ _ _ OK V I W IH)). }
  intros n. split; [apply R|]. destruct (H n) as (V & I & W). exact (proj2 (wrapper_step1 _ _ _ _ _ _ OK V I W (R n))).
Qed.

End FROM.
End RUNS.
End NET.

(** ** The units of the theorems *)

(** The codes of a design's loads, in the order of the ports. *)
Definition load_codes {ORD: load_order} (d: kdesign) : list Z := map (fun q => fst (fst q)) (loads_of d).

Theorem unit_view_ok {ORD: load_order} d e: bus_ok d = true -> reqs_ok d = true -> no_fpu d = true ->
  UrsaWrapperProof.view_ok (load_codes d) (kd_stores d) (uview_of d e).
Proof.
  intros OK ROK NF. assert (P: (kd_pc_width d <= 64)%nat) by (unfold bus_ok in OK; rewrite !andb_true_iff in OK; apply Nat.leb_le, OK).
  assert (RNG: forall r, kd_mapped d r = true -> 0 <= stB d e r < 2 ^ Z.of_nat (kreg_width d r)) by (intros r M; apply stB_range, mapped_mono; exact M).
  constructor; cbn [uview_of v_cmd v_status v_pc v_ret v_x v_reqs].
  - exact (RNG KRcmd eq_refl).
  - exact (RNG KRstatus eq_refl).
  - pose proof (RNG KRpc eq_refl) as R. cbn [kreg_width] in R. assert (2 ^ Z.of_nat (kd_pc_width d) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). lia.
  - exact (RNG KRret eq_refl).
  - intros n ch src nx _. destruct (kd_mapped d (KRpseudo src)) eqn:M; [exact (RNG _ M) | lia].
  - unfold args, asks_of, load_codes. rewrite map_map. reflexivity.
  - intros k c a N. exact (proj2 (args_ok d ROK NF e k c a N)).
Qed.
