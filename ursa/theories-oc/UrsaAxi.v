(** * Ursa Major: the wrapper keeps the rules of AXI4-Lite

    The theorems about boards say that the right data arrives.  Here is what
    the wrapper owes the two buses, for the netlists of [UrsaWrapperWires]
    and every run of them from the reset.  All signals from outside are free
    in every cycle, and the memory's bytes, too; the memory answers only
    what it has taken ([bus_next]).

    [ursa_axi]:
    - a request that is not taken stays, with the same address and data;
    - so does an answer to the CPU;
    - addresses are multiples of 8;
    - at most one transfer is open on the memory's bus, a read or a write;
    - the CPU gets as many answers as it has made requests, but for one that
      is open, and none before its request;
    - no request and no answer comes out of the reset.
    [ursa_axi_valid]: a request does not depend on READY.

    ursa/tests/axi.sh checks the same rules on the printed Verilog. *)

Require Import Coqlib Axioms AST Memdata.
From Stdlib Require Import List.
Require Import KIR KIRwf KoikaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs UrsaCircuit UrsaFlat UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaOneReq UrsaOneAnswer.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires.
Import ListNotations.
Local Open Scope Z_scope.

Definition b2n (b: bool) : nat := if b then 1%nat else 0%nat.

(** ** The machine *)

Section MACHINE.

Variable U: Type.
Variable ucyc: Z -> Z -> (Z -> Z -> Z -> Z) -> U -> U.
Variable view: U -> uview.
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.
Notation step := (step U ucyc view stores hold true).

(** A request is on its wires, or the bus has it. *)
Definition either {A} (v: bool) (o: option A) : Prop := v = true /\ o = None \/ v = false /\ isS o = true.
Definition neither {A} (v: bool) (o: option A) : Prop := v = false /\ o = None.

Definition open_ok (r: regs) (b: slave) : Prop :=
  match r_fsm r with
  | READ => either (r_arv r) (sl_rd b) /\ neither (r_awv r) (sl_aw b) /\ neither (r_wv r) (sl_w b)
  | WRITE => neither (r_arv r) (sl_rd b) /\ either (r_awv r) (sl_aw b) /\ either (r_wv r) (sl_w b)
  | _ => neither (r_arv r) (sl_rd b) /\ neither (r_awv r) (sl_aw b) /\ neither (r_wv r) (sl_w b)
  end.

Lemma open_step i s: open_ok (s_r U s) (s_b U s) -> open_ok (s_r U (step i s)) (s_b U (step i s)).
Proof.
  unfold open_ok. cbn [UrsaAdapterFsm.step s_r s_b]. unfold regs_next, slave_next, rdone, bdone, rvalid, bvalid.
  destruct (s_b U s) as [rd aw w]. destruct (s_r U s) as [fs dn la bu cu ad wd sz sc lo ar av wv]. cbn [r_fsm r_arv r_awv r_wv sl_rd sl_aw sl_w r_second r_addr r_size r_done r_lat r_busy r_cur r_wdat r_low].
  unfold either, neither. destruct fs; cbn [isst].
  - (* IDLE *) intros ((-> & ->) & (-> & ->) & (-> & ->)). cbn [isS]. rewrite ?andb_false_r. cbn [andb].
    destruct (wr U i s); [cbn; auto 10|]. destruct (posted U view s); [cbn; auto 10|]. destruct (run U view true s); [|cbn; auto 10].
    destruct (needed U view s) as [[[k n] a]|]; cbn; auto 10.
  - (* READ *) intros (E & (-> & ->) & (-> & ->)). cbn [isS]. rewrite ?andb_false_r. cbn [andb].
    destruct E as [[-> ->]|[-> E]]; [cbn [isS]; rewrite ?andb_false_r; destruct (i_arready i); cbn; auto 10|].
    rewrite E. destruct (i_rgo i); cbn [andb]; [destruct (again U s), (i_arready i); cbn; auto 10 | destruct (i_arready i); cbn; auto 10].
  - (* WRITE *) intros ((-> & ->) & E1 & E2). cbn [isS]. rewrite ?andb_false_r. cbn [andb].
    destruct E1 as [[-> ->]|[-> E1]], E2 as [[-> ->]|[-> E2]]; cbn [isS]; rewrite ?E1, ?E2, ?andb_false_r; cbn [andb];
      destruct (i_awready i), (i_wready i); try (cbn; auto 10); destruct (i_bgo i); cbn [andb]; try (destruct (again U s)); cbn; auto 10.
  - intros ((-> & ->) & (-> & ->) & (-> & ->)). cbn. rewrite ?andb_false_r. auto 10.
  - intros ((-> & ->) & (-> & ->) & (-> & ->)). cbn. rewrite ?andb_false_r. auto 10.
Qed.

(** What the requests are made of does not change before they are taken. *)
Definition same_words (r r': regs) : Prop := r_addr r' = r_addr r /\ r_wdat r' = r_wdat r /\ r_size r' = r_size r /\ r_second r' = r_second r.

Lemma read_stays i s: open_ok (s_r U s) (s_b U s) -> r_arv (s_r U s) = true -> i_arready i = false ->
  r_arv (s_r U (step i s)) = true /\ same_words (s_r U s) (s_r U (step i s)).
Proof.
  unfold open_ok, either, neither. intros O V N. destruct (r_fsm (s_r U s)) eqn:F; try (destruct O as ((X & _) & _); congruence).
  destruct O as ([[_ B]|[X _]] & _); [|congruence]. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next, rvalid. rewrite F, B, andb_false_r, N. cbn. repeat split; auto.
Qed.
Lemma addr_stays i s: open_ok (s_r U s) (s_b U s) -> r_awv (s_r U s) = true -> i_awready i = false ->
  r_awv (s_r U (step i s)) = true /\ same_words (s_r U s) (s_r U (step i s)).
Proof.
  unfold open_ok, either, neither. intros O V N. destruct (r_fsm (s_r U s)) eqn:F; try (destruct O as (_ & (X & _) & _); congruence).
  destruct O as (_ & [[_ B]|[X _]] & _); [|congruence]. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next, bvalid. rewrite F, B, N. cbn [isS]. rewrite andb_false_r. cbn. repeat split; auto.
Qed.
Lemma data_stays i s: open_ok (s_r U s) (s_b U s) -> r_wv (s_r U s) = true -> i_wready i = false ->
  r_wv (s_r U (step i s)) = true /\ same_words (s_r U s) (s_r U (step i s)).
Proof.
  unfold open_ok, either, neither. intros O V N. destruct (r_fsm (s_r U s)) eqn:F; try (destruct O as (_ & _ & X & _); congruence).
  destruct O as (_ & _ & [[_ B]|[X _]]); [|congruence]. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next, bvalid. rewrite F, B, N. cbn [isS]. rewrite andb_false_r. cbn. repeat split; auto.
Qed.

End MACHINE.

Lemma word_aligned a second: w_word a second mod 8 = 0.
Proof.
  unfold w_word, mask. rewrite two_power_nat_equiv. rewrite Z.shiftl_mul_pow2 by lia.
  change (2 ^ Z.of_nat 64) with (8 * 2 ^ 61). rewrite <- Znumtheory.Zmod_div_mod; [|lia|lia|exists (2 ^ 61); ring].
  destruct second; [replace (Z.shiftr a 3 * 2 ^ 3 + 8) with ((Z.shiftr a 3 + 1) * 8) by ring | replace (Z.shiftr a 3 * 2 ^ 3 + 0) with (Z.shiftr a 3 * 8) by ring]; apply Z.mod_mul; lia.
Qed.

(** ** The two netlists *)

Section NETS.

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
Notation step := (step U uc vw stores hold true).
Notation netdev := (netdev hold kd single).
Notation net_cycle := (net_cycle hold kd single).
Notation stands := (stands hold kd single).

Hypothesis OK: bus_ok kd = true.
Hypothesis ROK: reqs_ok kd = true.
Hypothesis NF: no_fpu kd = true.
Hypothesis WOK: wrap_ok codes stores hold true true single = true.
Hypothesis SOK: single = true -> single_ok kd = true.

(** The signals from outside in each cycle, and the bytes of the memory
    then: the CPU may have changed any. *)
Variable x: nat -> outside.
Variable pm: nat -> Z -> Z.
Hypothesis WX: forall n, windows (x n).
Hypothesis BY: forall n, bytes (pm n).

(** The netlists in cycle [n]. *)
Fixpoint nets (n: nat) : netdev :=
  match n with O => (kreset (bus_design kd), kreset D, mkslave None None None) | S n => fst (net_cycle (x n) (nets n) (pm n)) end.

(** The wrapper's output [j] in cycle [n], and what the memory's bus has taken and not answered. *)
Definition port (n j: nat) : Z := let '(u, e, b) := nets n in out hold kd single (inputs_of kd (x n) u b (pm n)) e j.
Definition taken (n: nat) : slave := snd (nets n).
Definition m_araddr n := port n 2.  Definition m_awaddr n := port n 2.
Definition m_wdata n := port n 3.   Definition m_wstrb n := port n 4.
Definition m_arvalid n := on (port n 7).  Definition m_awvalid n := on (port n 8).  Definition m_wvalid n := on (port n 9).
Definition s_wready n := on (port n 10).                 (* also s_awready: both are taken together *)
Definition s_arready n := on (port n 11).
Definition s_bvalid n := UrsaWrapperWires.s_bvalid hold kd single (nets n).
Definition s_rvalid n := UrsaWrapperWires.s_rvalid hold kd single (nets n).
Definition s_rdata n := UrsaWrapperWires.s_rdata hold kd single (nets n).

(** How often something has happened before cycle [n]. *)
Fixpoint count (P: nat -> bool) (n: nat) : nat := match n with O => O | S n => (count P n + b2n (P n))%nat end.
Definition writes_taken := count s_wready.
Definition writes_answered := count (fun n => s_bvalid n && x_bready (x n)).
Definition reads_taken := count (fun n => x_arvalid (x n) && s_arready n).
Definition reads_answered := count (fun n => s_rvalid n && x_rready (x n)).

(** *** The state of the machine that they are *)

Record at_ (n: nat) (S: sys U) (f: front) : Prop := {
  at_mem: s_m U S = pm n; at_nets: stands (nets n) S f; at_open: open_ok (s_r U S) (s_b U S)
}.

Lemma at_next n S f: at_ n S f -> let i := in_of (x n) f in
  exists S', at_ (Datatypes.S n) S' (front_next (wr U i S) (c_reading (s_c U S)) (pins_of kd (x n) (fst (fst (nets n)))) f) /\
    s_r U S' = s_r U (step i S) /\ s_c U S' = s_c U (step i S).
Proof.
  intros [M N O] i. destruct (net_cycle_ok hold kd single OK ROK NF WOK SOK (x n) (nets n) S f (WX n) N) as [N' _]. rewrite M in N'. fold i in N'.
  exists (mksys U (s_u U (step i S)) (s_r U (step i S)) (s_c U (step i S)) (s_b U (step i S)) (pm (Datatypes.S n))).
  split; [constructor; [reflexivity | | exact (open_step U uc vw stores hold i S O)] | split; reflexivity].
  cbn [nets]. exact (stands_mem hold kd single _ _ _ _ N' (BY _)).
Qed.

Lemma at_ever n: exists S f, at_ n S f.
Proof.
  induction n as [|n (S & f & A)].
  - eexists _, front0. constructor; [| exact (reset_stands hold kd single _ (pm O) eq_refl (BY O)) |]; [reflexivity|]. cbn. unfold neither. auto 10.
  - destruct (at_next n S f A) as (S' & A' & _). eauto.
Qed.

Lemma ports n S f: at_ n S f ->
  m_araddr n = word U S /\ m_wdata n = w_wdata (r_addr (s_r U S)) (r_wdat (s_r U S)) (r_second (s_r U S)) /\
  m_wstrb n = w_wstrb (r_addr (s_r U S)) (r_size (s_r U S)) (r_second (s_r U S)) /\
  m_arvalid n = r_arv (s_r U S) /\ m_awvalid n = r_awv (s_r U S) /\ m_wvalid n = r_wv (s_r U S) /\
  s_wready n = wr U (in_of (x n) f) S /\ s_arready n = negb (f_rvalid f) && negb (c_reading (s_c U S)) && negb (c_waiting (s_c U S)) /\
  s_bvalid n = f_bvalid f /\ s_rvalid n = f_rvalid f /\ s_rdata n = f_rdata f /\ taken n = s_b U S.
Proof.
  intros [M N _]. destruct (shown_ok hold kd single (nets n) S f N) as (B & R & RD & _). destruct (nets n) as [[u e] b] eqn:E.
  destruct (outputs_ok hold kd single OK ROK NF WOK SOK (x n) u e b (pm n) S f (WX n) N M) as [P _].
  unfold m_araddr, m_wdata, m_wstrb, m_arvalid, m_awvalid, m_wvalid, s_wready, s_arready, s_bvalid, s_rvalid, s_rdata, taken, port. rewrite E, !P by lia. cbn [nth out_wires]. rewrite !on_b2z.
  repeat (split; [first [reflexivity | assumption]|]). symmetry. exact (sd_b _ _ _ _ _ _ N).
Qed.

(** *** The answers to the CPU *)

Lemma wr_free n f S: wr U (in_of (x n) f) S = true -> f_bvalid f = false.
Proof. unfold wr, in_of. cbn [i_wr]. destruct (f_bvalid f); [rewrite andb_false_r; discriminate | reflexivity]. Qed.

Lemma writes_even n: writes_taken n = (writes_answered n + b2n (s_bvalid n))%nat.
Proof.
  unfold writes_taken, writes_answered. induction n as [|n IH].
  - destruct (at_ever O) as (S & f & A). pose proof (reset_stands hold kd single _ (pm O) eq_refl (BY O)) as R.
    destruct (shown_ok hold kd single _ _ _ R) as (B & _). unfold s_bvalid. cbn [nets count]. rewrite B. reflexivity.
  - cbn [count]. rewrite IH. destruct (at_ever n) as (S & f & A). destruct (at_next n S f A) as (S' & A' & _).
    destruct (ports _ _ _ A) as (_ & _ & _ & _ & _ & _ & W & _ & B & _). destruct (ports _ _ _ A') as (_ & _ & _ & _ & _ & _ & _ & _ & B' & _).
    rewrite B', W, B. cbn [front_next f_bvalid]. change (p_bready (pins_of kd (x n) (fst (fst (nets n))))) with (x_bready (x n)).
    pose proof (wr_free n f S) as FR. destruct (wr U _ S); [rewrite FR by reflexivity; cbn; lia|]. destruct (f_bvalid f), (x_bready (x n)); cbn; lia.
Qed.

(** A read is open: it waits, is latched, or is answered. *)
Definition reads (S: sys U) (f: front) : bool := c_waiting (s_c U S) || c_reading (s_c U S) || f_rvalid f.

Lemma reads_even n: exists S f, at_ n S f /\ reads_taken n = (reads_answered n + b2n (reads S f))%nat.
Proof.
  unfold reads_taken, reads_answered. induction n as [|n (S & f & A & IH)].
  - eexists _, front0. split; [constructor; [| exact (reset_stands hold kd single _ (pm O) eq_refl (BY O)) |]; [reflexivity|]; cbn; unfold neither; auto 10 | reflexivity].
  - destruct (at_next n S f A) as (S' & A' & _ & CC). eexists S', _. split; [exact A'|]. cbn [count]. rewrite IH.
    destruct (ports _ _ _ A) as (_ & _ & _ & _ & _ & _ & _ & AR & _ & R & _). rewrite AR, R. unfold reads. rewrite CC.
    destruct A as [_ [_ _ _ FR ON] _]. cbn [UrsaAdapterFsm.step s_c cregs_next c_waiting c_reading front_next f_rvalid].
    change (p_rready (pins_of kd (x n) (fst (fst (nets n))))) with (x_rready (x n)). unfold accept, in_of. cbn [i_ar].
    unfold latch. destruct (c_waiting (s_c U S)), (c_reading (s_c U S)); cbn [andb orb negb] in *; try discriminate; rewrite ?andb_false_r, ?andb_true_r.
    + rewrite FR by reflexivity. cbn [andb orb negb]. match goal with |- context [if ?q then false else true] => destruct q end; cbn; lia.
    + rewrite FR by reflexivity. cbn. lia.
    + destruct (f_rvalid f), (x_arvalid (x n)), (x_rready (x n)); cbn; lia.
Qed.

(** *** The rules *)

Theorem ursa_axi n:
  (* requests to the memory stay as they are until they are taken *)
  (m_arvalid n = true -> x_arready (x n) = false -> m_arvalid (S n) = true /\ m_araddr (S n) = m_araddr n) /\
  (m_awvalid n = true -> x_awready (x n) = false -> m_awvalid (S n) = true /\ m_awaddr (S n) = m_awaddr n) /\
  (m_wvalid n = true -> x_wready (x n) = false -> m_wvalid (S n) = true /\ m_wdata (S n) = m_wdata n /\ m_wstrb (S n) = m_wstrb n) /\
  (* answers to the CPU, too *)
  (s_bvalid n = true -> x_bready (x n) = false -> s_bvalid (S n) = true) /\
  (s_rvalid n = true -> x_rready (x n) = false -> s_rvalid (S n) = true /\ s_rdata (S n) = s_rdata n) /\
  (* addresses are aligned *)
  m_araddr n mod 8 = 0 /\ m_awaddr n mod 8 = 0 /\
  (* one transfer at a time: a request is made when nothing is open in its channel, and no read and write together *)
  (m_arvalid n = true -> taken n = mkslave None None None /\ m_awvalid n = false /\ m_wvalid n = false) /\
  (m_awvalid n = true -> sl_rd (taken n) = None /\ sl_aw (taken n) = None) /\
  (m_wvalid n = true -> sl_rd (taken n) = None /\ sl_w (taken n) = None) /\
  (sl_rd (taken n) <> None -> sl_aw (taken n) = None /\ sl_w (taken n) = None /\ m_awvalid n = false /\ m_wvalid n = false) /\
  (* as many answers as requests, but for the one that is open *)
  writes_taken n = (writes_answered n + b2n (s_bvalid n))%nat /\
  (exists o: bool, reads_taken n = (reads_answered n + b2n o)%nat /\ (s_rvalid n = true -> o = true)) /\
  (* nothing comes out of the reset *)
  (n = O -> m_arvalid n = false /\ m_awvalid n = false /\ m_wvalid n = false /\ s_bvalid n = false /\ s_rvalid n = false).
Proof.
  destruct (at_ever n) as (S & f & A). destruct (at_next n S f A) as (S' & A' & RR & CC).
  destruct (ports _ _ _ A) as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12).
  destruct (ports _ _ _ A') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _ & _ & Q9 & Q10 & Q11 & _).
  pose proof (at_open _ _ _ A) as O. change (m_awaddr n) with (m_araddr n). change (m_awaddr (Datatypes.S n)) with (m_araddr (Datatypes.S n)).
  unfold word in P1, Q1. rewrite P1, P2, P3, P4, P5, P6, P9, P10, P11, P12, Q1, Q2, Q3, Q4, Q5, Q6, Q9, Q10, Q11, RR.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]]].
  - intros V N. destruct (read_stays U uc vw stores hold (in_of (x n) f) S O V N) as [V' (-> & _ & _ & ->)]. auto.
  - intros V N. destruct (addr_stays U uc vw stores hold (in_of (x n) f) S O V N) as [V' (-> & _ & _ & ->)]. auto.
  - intros V N. destruct (data_stays U uc vw stores hold (in_of (x n) f) S O V N) as [V' (-> & -> & -> & ->)]. auto.
  - intros V N. cbn [front_next f_bvalid]. change (p_bready (pins_of kd (x n) (fst (fst (nets n))))) with (x_bready (x n)). rewrite V, N. apply orb_true_r.
  - intros V N. cbn [front_next f_rvalid f_rdata]. change (p_rready (pins_of kd (x n) (fst (fst (nets n))))) with (x_rready (x n)). rewrite V, N.
    pose proof (sd_free _ _ _ _ _ _ (at_nets _ _ _ A)) as FR. destruct (c_reading (s_c U S)); [rewrite FR in V by apply orb_true_r; discriminate | auto].
  - apply word_aligned.
  - apply word_aligned.
  - intros V. unfold open_ok, either, neither in O. destruct (s_b U S) as [rd aw w]. cbn [sl_rd sl_aw sl_w] in O.
    destruct (r_fsm (s_r U S)); try (destruct O as ((X & _) & _); congruence). destruct O as ([[_ ->]|[X _]] & (-> & ->) & (-> & ->)); [auto | congruence].
  - intros V. unfold open_ok, either, neither in O. destruct (r_fsm (s_r U S)); try (destruct O as (_ & (X & _) & _); congruence).
    destruct O as ((_ & ->) & [[_ ->]|[X _]] & _); [auto | congruence].
  - intros V. unfold open_ok, either, neither in O. destruct (r_fsm (s_r U S)); try (destruct O as (_ & _ & (X & _)); congruence).
    destruct O as ((_ & ->) & _ & [[_ ->]|[X _]]); [auto | congruence].
  - intros V. unfold open_ok, either, neither in O. destruct (r_fsm (s_r U S)); try (destruct O as ((_ & X) & _); congruence).
    destruct O as (_ & (-> & ->) & (-> & ->)). auto.
  - rewrite <- P9. apply writes_even.
  - destruct (reads_even n) as (S1 & f1 & A1 & E). exists (reads S1 f1). split; [exact E|]. intros V.
    destruct (ports _ _ _ A1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R & _). unfold reads. rewrite <- R, P10, V. apply orb_true_r.
  - intros ->. rewrite <- P4, <- P5, <- P6, <- P9, <- P10. assert (A0: at_ Datatypes.O (mksys U (kreset (bus_design kd)) regs0 cregs0 (mkslave None None None) (pm Datatypes.O)) front0).
    { constructor; [reflexivity | exact (reset_stands hold kd single _ (pm Datatypes.O) eq_refl (BY Datatypes.O)) |]. cbn. unfold neither. auto 10. }
    destruct (ports _ _ _ A0) as (_ & _ & _ & -> & -> & -> & _ & _ & -> & -> & _). cbn. auto 10.
Qed.

(** A request does not wait for READY: with any other signals [y] from
    outside in cycle [n], the wrapper's requests are the same. *)
Theorem ursa_axi_valid n y j: windows y -> In j [2; 3; 4; 7; 8; 9]%nat ->
  (let '(u, e, b) := nets n in out hold kd single (inputs_of kd y u b (pm n)) e j) = port n j.
Proof.
  intros WY J. destruct (at_ever n) as (S & f & [M N _]). unfold port. destruct (nets n) as [[u e] b] eqn:E.
  destruct (outputs_ok hold kd single OK ROK NF WOK SOK y u e b (pm n) S f WY N M) as [P _].
  destruct (outputs_ok hold kd single OK ROK NF WOK SOK (x n) u e b (pm n) S f (WX n) N M) as [Q _].
  cbn [In] in J. destruct J as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; rewrite P, Q by lia; reflexivity.
Qed.

End NETS.
