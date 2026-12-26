(** * Ursa Major: the poller, as a design

    ursa-hwgen -poll puts a poller between the CPU's bus and the wrapper of a
    unit (docs/polling.md).  Here it is as a KIR design, [poller_design], in the way of
    UrsaWrapper: its Verilog comes out of Kôika's compiler and printer, and
    board.ml connects it.  [poller_ok]: a clock cycle of its netlist is one
    of the machine [g_next], and its outputs are the gates [g_out].
    UrsaBoardPollNet has the theorem about the board.

    A read of the status that finds [on] off turns it on, and is taken from the
    bus later: when there is an answer ([g_ready]), or with BUSY after [grace]
    cycles ([g_count]). *)

From Koika Require Import Environments.
Require Import Coqlib AST.
Require Import KIR KIRwf KIRtoKoika KoikaUnit KoikaPackage UrsaUnit UrsaNetlist UrsaBusPort UrsaAdapterFsm.
Require UrsaBits.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires.
Import ListNotations.
Local Open Scope Z_scope.

(** The longest that a read of the status waits, in clock cycles.  A unit that
    stops or stores sooner needs one read, not two. *)
Definition grace : Z := 32.

(** ** The machine *)

(** [g_on]: the CPU has read the status, and has not got its answer; the poller
    reads it from the wrapper.  [g_av]: the CPU has not taken its last answer to
    a read of the status, which is BUSY ([g_abusy]) or in the wrapper's
    register. *)
Record pregs : Type := mkpregs { g_on: bool; g_av: bool; g_abusy: bool; g_count: Z }.

(** The CPU's signals, and the wrapper's. *)
Record pins_in : Type := mkpins_in { q_arvalid: bool; q_aridx: Z; q_rready: bool; q_rvalid: bool; q_rdata: Z; q_arready: bool }.

Section GATES.
Variable q: pins_in.
Variable g: pregs.
Definition g_status : bool := Z.eqb (q_aridx q) 1.
Definition g_busy : bool := Z.eqb (q_rdata q) 1.
Definition g_ready : bool := g_on g && (q_rvalid q && negb g_busy).
Definition g_go : bool := negb (g_on g) || (g_ready || Z.eqb (g_count g) grace).
(** The CPU's read counts in this cycle; and it is one of the status. *)
Definition g_reads : bool :=
  q_arvalid q && (negb (g_av g) && ((negb g_status || g_go) && (g_on g || (negb (q_rvalid q) && (negb g_status || q_arready q))))).
Definition g_polled : bool := g_reads && g_status.
Definition g_taken : bool := g_polled && g_on g.

(** To the wrapper: arvalid, the index, rready; to the CPU: s_arready,
    s_rvalid, s_rdata. *)
Definition c_arvalid : bool := g_on g || (q_arvalid q && (negb (g_av g) && negb g_status)).
Definition c_aridx : Z := if g_on g then 1 else q_aridx q.
Definition c_rready : bool := if g_on g then g_busy || g_polled else q_rready q.
Definition c_sarready : bool := if g_status then g_taken else negb (g_on g) && (negb (g_av g) && q_arready q).
Definition c_srvalid : bool := g_av g || (negb (g_on g) && q_rvalid q).
Definition c_srdata : Z := if g_av g && g_abusy g then 1 else q_rdata q.
Definition g_out : list Z := [b2z c_arvalid; c_aridx; b2z c_rready; b2z c_sarready; b2z c_srvalid; c_srdata].

Definition g_next : pregs :=
  {| g_on := if g_on g then negb (g_ready && g_polled) else g_polled;
     g_av := g_taken || (g_av g && negb (q_rready q));
     g_abusy := if g_taken then negb g_ready else g_abusy g;
     g_count := if g_taken then 0 else if g_on g && (q_arvalid q && (negb (g_av g) && negb (Z.eqb (g_count g) grace))) then g_count g + 1 else g_count g |}.
End GATES.

(** ** The design *)

Notation G_on := 0%nat.  Notation G_av := 1%nat.  Notation G_abusy := 2%nat.  Notation G_count := 3%nat.
Notation Q_arvalid := 100000.  Notation Q_aridx := 100001.  Notation Q_rready := 100002.
Notation Q_rvalid := 100003.   Notation Q_rdata := 100004.  Notation Q_arready := 100005.

Definition onE : kexpr := rdb G_on.
Definition avE : kexpr := rdb G_av.
Definition statusE : kexpr := isE 64 (inp Q_aridx) 1.
Definition busyE : kexpr := isE 64 (inp Q_rdata) 1.
Definition readyE : kexpr := andE onE (andE (inb Q_rvalid) (notE busyE)).
Definition countE : kexpr := isE 64 (rd G_count) grace.
Definition goE : kexpr := orE (notE onE) (orE readyE countE).
Definition readsE : kexpr :=
  andE (inb Q_arvalid) (andE (notE avE) (andE (orE (notE statusE) goE) (orE onE (andE (notE (inb Q_rvalid)) (orE (notE statusE) (inb Q_arready)))))).
Definition polledE : kexpr := andE readsE statusE.
Definition takenE : kexpr := andE polledE onE.

Definition poll_outs : list kexpr := [
  zx (orE onE (andE (inb Q_arvalid) (andE (notE avE) (notE statusE))));       (* 0: arvalid of the wrapper *)
  KEmux onE (cst 64 1) (inp Q_aridx);                                        (* 1: the register that it reads *)
  zx (KEmux onE (orE busyE polledE) (inb Q_rready));                         (* 2: rready of the wrapper *)
  zx (KEmux statusE takenE (andE (notE onE) (andE (notE avE) (inb Q_arready))));   (* 3: s_arready *)
  zx (orE avE (andE (notE onE) (inb Q_rvalid)));                             (* 4: s_rvalid *)
  KEmux (andE avE (rdb G_abusy)) (cst 64 1) (inp Q_rdata) ].                 (* 5: s_rdata *)

Definition poll_regs : kaction := acts [
  set G_on (KEmux onE (notE (andE readyE polledE)) polledE);
  set G_av (orE takenE (andE avE (notE (inb Q_rready))));
  set G_abusy (KEmux takenE (notE readyE) (rdb G_abusy));
  wr1 G_count (zx (cut 0 6 (KEmux takenE (cst 64 0)                          (* 6 bits: synthesis removes the others *)
    (KEmux (andE onE (andE (inb Q_arvalid) (andE (notE avE) (notE countE)))) (KEbinop KPlus (rd G_count) (cst 64 1)) (rd G_count))))) ].

Definition poller_design : kdesign :=
  {| kd_name := xH; kd_pc_width := 1; kd_entry := xH;
     kd_regs := map (fun n => Pos.of_succ_nat n) ([G_on; G_av; G_abusy; G_count] ++ map R_out (seq 0 6));
     kd_rule := KAseq poll_regs (loads (fun j => outA (R_out j) (O_ j) (nth j poll_outs (cst 64 0))) 6);
     kd_upcalls := nil; kd_stores := nil; kd_port := nil |}.

Lemma poller_wf: kd_wf poller_design = true.
Proof. vm_compute. reflexivity. Qed.
Lemma poller_once: exists l, once (kd_rule poller_design) = Some l.
Proof. eexists. vm_compute. reflexivity. Qed.

Definition poller_package (name: String.string) := match wrule poller_design with Some b => Some (kpackage_of name poller_design b) | None => None end.

(** ** Its netlist *)

(** Its inputs, and its outputs, as for the wrapper ([UrsaWrapperWires.out]). *)
Definition poll_in (q: pins_in) (c: Z) : Z :=
  nth (Z.to_nat (c - 100000)) [b2z (q_arvalid q); q_aridx q; b2z (q_rready q); b2z (q_rvalid q); q_rdata q; b2z (q_arready q)] 0.
Definition poll_cycle (q: pins_in) (e: kenv poller_design) : kenv poller_design := wcyc poller_design (driven (poll_in q)) e.
Definition poll_out (q: pins_in) (e: kenv poller_design) (j: nat) : Z := reg_of poller_design (wcyc poller_design (probed (poll_in q)) e) (rg (R_out j)).

(** The registers hold the state [g]. *)
Definition poll_holds (g: pregs) (e: kenv poller_design) : Prop := exists st, krel poller_design st e /\
  st (rg G_on) = b2z (g_on g) /\ st (rg G_av) = b2z (g_av g) /\ st (rg G_abusy) = b2z (g_abusy g) /\ st (rg G_count) = g_count g /\ 0 <= g_count g <= grace.

Lemma poll_after xt st e: krel poller_design st e ->
  krel poller_design (after (kreg_width poller_design) (with_ext xt st) (with_ext xt st) (kd_rule poller_design)) (wcyc poller_design xt e).
Proof.
  intros R. destruct poller_once as (l & OE).
  destruct (once_after (kreg_width poller_design) (with_ext xt st) _ l nil (with_ext xt st) OE (fun _ _ => @in_nil _ _)) as (w & E & _).
  apply wcyc_krel with (st := with_ext xt st); [exact poller_wf | | reflexivity |].
  - unfold kcycle. rewrite E. reflexivity.
  - intros r i M. rewrite (R r i M). destruct r; try reflexivity. rewrite kmap_ext in M. discriminate.
Qed.

Section CYCLE.

Variable q: pins_in.
Variable g: pregs.
Variable st: kstate.
Notation W := (kreg_width poller_design).
Notation ev := (eval_kexpr W st).
Notation evb := (evb W st).
Hypothesis IN: forall c, out_code c = false -> st (KRext c 0 0) = poll_in q c.
Hypothesis IX: 0 <= q_aridx q < 2 ^ 64.
Hypothesis DA: 0 <= q_rdata q < 2 ^ 64.
Hypothesis ON: st (rg G_on) = b2z (g_on g).
Hypothesis AV: st (rg G_av) = b2z (g_av g).
Hypothesis AB: st (rg G_abusy) = b2z (g_abusy g).
Hypothesis CN: st (rg G_count) = g_count g.
Hypothesis CR: 0 <= g_count g <= grace.

Lemma w64 n: W (rg n) = 64%nat. Proof. reflexivity. Qed.
Lemma ev_g_status: evb statusE (g_status q).
Proof. apply (evb_is W st 64); [apply ev_inp; [apply (IN Q_aridx); reflexivity | exact IX] | lia]. Qed.
Lemma ev_g_busy: evb busyE (g_busy q).
Proof. apply (evb_is W st 64); [apply ev_inp; [apply (IN Q_rdata); reflexivity | exact DA] | lia]. Qed.
Lemma ev_g_count: evb countE (Z.eqb (g_count g) grace).
Proof. apply (evb_is W st 64); [rewrite <- CN; exact (ev_rd W st G_count w64) | unfold grace; lia]. Qed.
Lemma ev_g_on: evb onE (g_on g). Proof. exact (evb_rdb W st _ _ w64 ON). Qed.
Lemma ev_g_av: evb avE (g_av g). Proof. exact (evb_rdb W st _ _ w64 AV). Qed.
Lemma ev_g_abusy: evb (rdb G_abusy) (g_abusy g). Proof. exact (evb_rdb W st _ _ w64 AB). Qed.
Lemma ev_g_arvalid: evb (inb Q_arvalid) (q_arvalid q). Proof. apply evb_inb. apply (IN Q_arvalid). reflexivity. Qed.
Lemma ev_g_rready: evb (inb Q_rready) (q_rready q). Proof. apply evb_inb. apply (IN Q_rready). reflexivity. Qed.
Lemma ev_g_rvalid: evb (inb Q_rvalid) (q_rvalid q). Proof. apply evb_inb. apply (IN Q_rvalid). reflexivity. Qed.
Lemma ev_g_arready: evb (inb Q_arready) (q_arready q). Proof. apply evb_inb. apply (IN Q_arready). reflexivity. Qed.

Lemma evb_mux c a b x y z: evb c x -> evb a y -> evb b z -> evb (KEmux c a b) (if x then y else z).
Proof. intros C A B. unfold UrsaWrapperProof.evb. rewrite (ev_mux _ _ _ _ _ _ C). destruct x; assumption. Qed.

Hint Resolve ev_g_status ev_g_busy ev_g_count ev_g_on ev_g_av ev_g_abusy ev_g_arvalid ev_g_rready ev_g_rvalid ev_g_arready evb_and evb_or evb_not evb_mux : poll.

Lemma ev_g_ready: evb readyE (g_ready q g). Proof. unfold readyE, g_ready. auto 6 with poll. Qed.
Hint Resolve ev_g_ready : poll.
Lemma ev_g_reads: evb readsE (g_reads q g). Proof. unfold readsE, goE, g_reads, g_go. auto 12 with poll. Qed.
Hint Resolve ev_g_reads : poll.
Lemma ev_g_polled: evb polledE (g_polled q g). Proof. unfold polledE, g_polled. auto with poll. Qed.
Hint Resolve ev_g_polled : poll.
Lemma ev_g_taken: evb takenE (g_taken q g). Proof. unfold takenE, g_taken. auto with poll. Qed.
Hint Resolve ev_g_taken : poll.

Lemma poll_outs_at j: (j < 6)%nat -> ev (nth j poll_outs (cst 64 0)) = (64%nat, nth j (g_out q g) 0) /\ u64 (nth j (g_out q g) 0).
Proof.
  assert (B: forall e b, evb e b -> ev (zx e) = (64%nat, b2z b) /\ u64 (b2z b)) by (intros e b E; split; [exact (ev_zxb _ _ _ _ E) | apply b2z_u64]).
  assert (ONE: ev (cst 64 1) = (64%nat, 1)) by reflexivity.
  intros L. destruct j as [|[|[|[|[|[|j]]]]]]; [ | | | | | |lia]; cbn [nth poll_outs g_out].
  - apply B. unfold c_arvalid. auto 8 with poll.
  - rewrite (ev_mux _ _ _ _ _ _ ev_g_on). unfold c_aridx. destruct (g_on g); [split; [exact ONE | unfold u64; lia]|]. split; [apply ev_inp; [apply (IN Q_aridx); reflexivity|]|]; exact IX.
  - apply B. unfold c_rready. auto 8 with poll.
  - apply B. unfold c_sarready. auto 8 with poll.
  - apply B. unfold c_srvalid. auto 8 with poll.
  - rewrite (ev_mux _ _ _ _ _ _ (evb_and _ _ _ _ _ _ ev_g_av ev_g_abusy)). unfold c_srdata. destruct (_ && _); [split; [exact ONE | unfold u64; lia]|]. split; [apply ev_inp; [apply (IN Q_rdata); reflexivity|]|]; exact DA.
Qed.

Notation st' := (after W st st (kd_rule poller_design)).

Lemma poll_out_after j: (j < 6)%nat -> st' (rg (R_out j)) = mask 64 (st (KRext (O_ j) (nth j (g_out q g) 0) 0)).
Proof.
  intros L. cbn [kd_rule poller_design]. change (after W st st (KAseq ?a ?b)) with (after W st (after W st st a) b).
  destruct (after_loads W st (rg (R_out j)) (fun j => outA (R_out j) (O_ j) (nth j poll_outs (cst 64 0))) 6 j (after W st st poll_regs) L) as (s' & _ & E); [intros; nwt|].
  rewrite E. unfold outA. erewrite (after_wr1 W st s'); [|exact w64 | cbn [eval_kexpr]; rewrite (proj1 (poll_outs_at j L)); reflexivity | apply mask_u64]. rewrite rg_if, Nat.eqb_refl. reflexivity.
Qed.

Lemma poll_regs_after:
  st' (rg G_on) = b2z (g_on (g_next q g)) /\ st' (rg G_av) = b2z (g_av (g_next q g)) /\ st' (rg G_abusy) = b2z (g_abusy (g_next q g)) /\
  st' (rg G_count) = g_count (g_next q g) /\ 0 <= g_count (g_next q g) <= grace.
Proof.
  assert (CO: ev (KEmux takenE (cst 64 0) (KEmux (andE onE (andE (inb Q_arvalid) (andE (notE avE) (notE countE)))) (KEbinop KPlus (rd G_count) (cst 64 1)) (rd G_count))) = (64%nat, g_count (g_next q g)) /\ 0 <= g_count (g_next q g) <= grace).
  { rewrite (ev_mux _ _ _ _ _ _ ev_g_taken). cbn [g_next g_count]. destruct (g_taken q g); [split; [reflexivity | unfold grace; lia]|].
    assert (T: evb (andE onE (andE (inb Q_arvalid) (andE (notE avE) (notE countE)))) (g_on g && (q_arvalid q && (negb (g_av g) && negb (Z.eqb (g_count g) grace))))) by auto 8 with poll.
    rewrite (ev_mux _ _ _ _ _ _ T). pose proof (ev_rd W st G_count w64) as RC. rewrite CN in RC. destruct (g_on g && _) eqn:C; [|split; [exact RC | exact CR]].
    rewrite !andb_true_iff in C. destruct C as (_ & _ & _ & C). apply negb_true_iff, Z.eqb_neq in C. cbn [eval_kexpr] in RC |- *. fold (rd G_count) in *. change (eval_kexpr W st (rd G_count)) with (64%nat, st (rg G_count)).
    rewrite CN. cbn [cst eval_kexpr eval_binop]. change (mask 64 1) with 1. rewrite (mask_in 64) by (change (Z.of_nat 64) with 64; unfold grace in *; lia). split; [reflexivity | lia]. }
  destruct CO as [CO0 CB]. assert (CO: forall e, ev e = (64%nat, g_count (g_next q g)) -> ev (zx (cut 0 6 e)) = (64%nat, g_count (g_next q g))).
  { intros e E. apply (ev_zx _ _ _ 6%nat); [apply (ev_cut0 _ _ _ _ 64%nat _ E); change (Z.of_nat 6) with 6 | unfold u64]; unfold grace in CB; lia. }
  apply CO in CO0. clear CO. rename CO0 into CO.
  assert (N: forall n, (n < 32)%nat -> st' (rg n) = after W st st poll_regs (rg n)).
  { intros n L. cbn [kd_rule poller_design]. change (after W st st (KAseq ?a ?b)) with (after W st (after W st st a) b). apply nw_after, nw_loads. intros; nwt. }
  rewrite !N by lia. unfold poll_regs. cbn [acts fold_right]. repeat change (after W st ?s0 (KAseq ?a ?b)) with (after W st (after W st s0 a) b). change (after W st ?s0 KAskip) with s0.
  rewrite !(after_wr1 W st _ G_count _ _ _ w64 CO) by (unfold u64, grace in *; lia).
  rewrite !(after_set W st _ G_abusy _ (g_abusy (g_next q g)) _ w64), !(after_set W st _ G_av _ (g_av (g_next q g)) _ w64), !(after_set W st _ G_on _ (g_on (g_next q g)) _ w64) by (cbn [g_next g_on g_av g_abusy]; auto 8 with poll).
  rewrite !rg_if. cbn [Nat.eqb]. auto.
Qed.

End CYCLE.

(** A clock cycle of the netlist, and its outputs. *)
Theorem poller_ok q g e: 0 <= q_aridx q < 2 ^ 64 -> 0 <= q_rdata q < 2 ^ 64 -> poll_holds g e ->
  poll_holds (g_next q g) (poll_cycle q e) /\ forall j, (j < 6)%nat -> poll_out q e j = nth j (g_out q g) 0.
Proof.
  intros IX DA (st & K & A & B & C & D & R).
  split.
  - assert (IN: forall c, out_code c = false -> with_ext (driven (poll_in q)) st (KRext c 0 0) = poll_in q c) by (intros c O; cbn [with_ext]; unfold driven; rewrite O; reflexivity).
    eexists. split; [exact (poll_after (driven (poll_in q)) st e K)|]. apply (poll_regs_after q g _ IN); assumption.
  - intros j J. unfold poll_out. rewrite (reg_krel _ _ _ _ (poll_after (probed (poll_in q)) st e K)).
    2: { destruct j as [|[|[|[|[|[|j]]]]]]; [reflexivity..|lia]. }
    assert (IN: forall c, out_code c = false -> with_ext (probed (poll_in q)) st (KRext c 0 0) = poll_in q c) by (intros c O; cbn [with_ext]; unfold probed; rewrite O; reflexivity).
    rewrite (poll_out_after q g _ IN) by assumption. cbn [with_ext]. unfold probed. replace (out_code (O_ j)) with true by (destruct j as [|[|[|[|[|[|j]]]]]]; [reflexivity..|lia]).
    apply mask64. apply (poll_outs_at q g _ IN); assumption.
Qed.

Definition pregs0 : pregs := mkpregs false false false 0.
Lemma poll_reset: poll_holds pregs0 (kreset poller_design).
Proof. exists kinit. split; [apply krel_reset; cbn; lia|]. repeat split; try reflexivity; unfold grace; cbn; lia. Qed.
