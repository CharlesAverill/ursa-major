(** * Ursa Major: the poller on the wrapper's netlist

    [UrsaBoardPoll] puts a poller between the CPU's bus and the wrapper.  Here
    is how it is made of the netlist that ursa-hwgen prints for the wrapper
    ([UrsaWrapper.wrap]), which is the same as without it.  The answer that
    the poller keeps is the one in the wrapper's response registers
    ([front]), which it does not take from there until the CPU gets it.  So
    one register is new, [p_on], and some gates ([to_wrapper]).

    [polling_step]: with these gates a cycle of the wrapper's netlist, and of
    [p_on], is a cycle of [UrsaBoardPoll.c_cycle].

    The gates, [p_on] and the CPU's response register are printed by
    ursa/hwgen/board.ml, in Verilog: that they are [to_wrapper], [cpu_reads]
    and [p_next] is trusted. *)

From Koika Require Import Environments.
Require Import Coqlib AST.
Require Import KIR KIRwf KoikaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs UrsaCircuit UrsaAdapterFsm UrsaAdapterUnit.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaBoardPoll.
Local Open Scope Z_scope.

(** The CPU's pins [q] ([p_arvalid], [p_rready]: s_arvalid, s_rready), the
    register that it wants ([idx]), and whether its last answer still waits
    ([av]).

    Its read counts in this cycle if it has no answer that waits, and the
    wrapper is not at a read for it.  A read of the status counts only if
    [go]: any signal will do.  With BUSY the CPU goes on as if it had not
    read ([c_cycle]), so the hardware may as well keep the read for some
    cycles, and answer when it has more to say.  board.ml does so, for a
    number of cycles that is fixed ([grace]): a unit that stops soon needs one
    read and not two. *)
Definition cpu_reads (go: bool) (q: pins) (idx: Z) (av: bool) (c: cregs) (f: front) (p: poller) : bool :=
  p_arvalid q && negb av && (negb (Z.eqb idx 1) || go) && (p_on p || negb (f_rvalid f) && (negb (Z.eqb idx 1) || negb (c_reading c) && negb (c_waiting c))).

(** What the wrapper has on its pins. *)
Definition to_wrapper (q: pins) (idx: Z) (av: bool) (i: inputs) (p: poller) : pins :=
  mkpins (p_awvalid q) (p_wvalid q) (p_bready q)
    (if p_on p then true else p_arvalid q && negb av && negb (Z.eqb idx 1))
    (if p_on p then Z.eqb (p_val p) st_busy || polled i else p_rready q) (p_bus q).

(** The poller's answer is in the wrapper's response registers. *)
Definition linked (p: poller) (f: front) : Prop := p_on p = true -> p_full p = f_rvalid f /\ (p_full p = true -> p_val p = f_rdata f).

Theorem poller_front go q av i c f p w: linked p f -> i_ar i = cpu_reads go q (i_aridx i) av c f p ->
  let q' := to_wrapper q (i_aridx i) av i p in
  i_ar (inner p i) = p_arvalid q' && negb (f_rvalid f) /\
  linked (p_next (c_reading c) (p_bus q) i p) (front_next w (c_reading c) q' f).
Proof.
  intros K AR q'. unfold linked in *. subst q'. unfold inner, p_next, to_wrapper, front_next, polled in *. change (kreg_index KRstatus) with 1 in *.
  rewrite AR. unfold cpu_reads. cbn [i_ar p_arvalid p_rready p_bus f_rvalid f_rdata]. destruct (p_on p) eqn:ON.
  - destruct (K eq_refl) as [E V]. rewrite E in *. split; [reflexivity|]. cbn [p_on p_full p_val]. intros _. split; [reflexivity|].
    destruct (c_reading c); [reflexivity|]. cbn [orb]. intros H. apply andb_prop in H as [H _]. exact (V H).
  - cbn [orb]. split.
    + destruct (p_arvalid q), av, go, (Z.eqb (i_aridx i) 1), (f_rvalid f), (c_reading c), (c_waiting c); reflexivity.
    + match goal with |- context [if ?b then mkp true _ _ else _] => destruct b eqn:PO end; cbn [p_on]; [|congruence]. intros _.
      rewrite !andb_true_iff in PO. destruct PO as (((_ & _) & N & R) & I1). apply negb_true_iff in N. rewrite I1 in *. cbn [negb orb] in R. apply andb_prop in R as [R _]. apply negb_true_iff in R.
      cbn [p_full p_val]. rewrite N, R. split; [reflexivity | discriminate].
Qed.

(** The wrapper's netlist with these gates: a cycle of it and of [p_on] is one
    of [UrsaAdapterFsm.step] with the inputs that [UrsaBoardPoll] gives it, and
    [p_next].  [q], [i]: the CPU's side; [p_bus q]: the word on the port of
    the unit ([UrsaBoardPoll.shown]). *)
Theorem polling_step codes stores hold reread U ucyc view i go q av s f p xt e:
  let D := wrap codes stores hold reread true false in
  let q' := to_wrapper q (i_aridx i) av i p in
  wrap_ok codes stores hold reread true false = true ->
  UrsaWrapperProof.view_ok codes stores (view (s_u U s)) -> inputs_ok i q -> i_ar i = cpu_reads go q (i_aridx i) av (s_c U s) f p ->
  wired stores U view (inner p i) q' s f (fun c => xt c 0 0) ->
  holds codes stores hold reread U s f e -> linked p f ->
  let e' := wcyc D xt e in
  let f' := front_next (wr U (inner p i) s) (c_reading (s_c U s)) q' f in
  holds codes stores hold reread U (step U ucyc view stores hold reread (inner p i) s) f' e' /\
  linked (p_next (c_reading (s_c U s)) (p_bus q) i p) f' /\
  gave codes stores hold reread U view false (inner p i) s f xt e'.
Proof.
  intros D q' OK VO ((IA & IB) & IC & ID) AR WI HO LK e' f'.
  assert (IO: inputs_ok (inner p i) q').
  { split; [split; [exact IA | cbn; destruct (p_on p); [unfold ix; cbn; lia | exact IB]] | split; [exact IC | exact ID]]. }
  destruct (wrapper_step codes stores hold reread U ucyc view (inner p i) q' s f xt e OK VO IO WI HO) as [H1 H2].
  split; [exact H1|]. split; [exact (proj2 (poller_front go q av i (s_c U s) f p _ LK AR)) | exact H2].
Qed.

(** What [wired] asks of the CPU's side is so. *)
Lemma polling_ar go q av i c f p: linked p f -> i_ar i = cpu_reads go q (i_aridx i) av c f p ->
  i_ar (inner p i) = p_arvalid (to_wrapper q (i_aridx i) av i p) && negb (f_rvalid f).
Proof. intros K AR. exact (proj1 (poller_front go q av i c f p false K AR)). Qed.
