(** * Ursa Major: the adapter's state machine

    [NAME_top] (ursa/hwgen/board.ml) stands between a unit, the CPU's bus
    and the memory's bus.  In a cycle where the unit makes loads, it holds
    the unit's clock enable off, makes the loads one after the other, and
    latches the answers.  When the unit has stopped at a store, it makes
    the store, and then writes the next node to [pc] and RESUME to [cmd].

    Here is this machine as a function from the registers of a cycle to
    those of the next, next to
    - a unit [U] that is clocked with the two words of its port
      (UrsaBusPort) and the answers;
    - a memory bus that accepts and answers a transfer in any cycle it
      likes: which ones, the inputs say.  The channels of AXI4-Lite are
      separate, as in the Verilog: the address of a read, its data; the
      address of a write, its data, its response.

    From a cycle in which the machine is at rest ([rest]):
    - [load_sound]: when the clock enable comes on, each load that the unit
      makes has its answer: the bytes at its address, as [flat_adapter]
      reads them.  Before, the unit has not been clocked, and the memory
      is as it was;
    - [store_sound]: a store ends with the memory [flat_write], and then
      the unit's port has had the two writes of [UrsaMain.h_store];
    - [load_done], [store_done]: both happen, if the bus answers. *)

Require Import Coqlib Axioms AST Integers Values Memory.
Require Import KIR RTLtoKIRproof UrsaCircuit UrsaBusNet UrsaAdapter UrsaFlat UrsaAdapterData.
Require HWFast.

Local Open Scope Z_scope.

(** ** The unit, as the wrapper sees it *)

Record uview : Type := mkview {
  v_cmd: Z; v_status: Z; v_pc: Z; v_ret: Z;      (**r o_cmd, o_status, o_pc, o_ret *)
  v_x: positive -> Z;                            (**r o_xN *)
  v_reqs: list (Z * Z)                           (**r qN_arg of the loads: the code, the address *)
}.

(** ** The registers *)

Inductive state : Type := IDLE | READ | WRITE | NEXT | RESUME.

Definition state_eq (x y: state) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition isst (x y: state) : bool := if state_eq x y then true else false.

Record regs : Type := mkregs {
  r_fsm: state;
  r_done: nat -> bool; r_lat: nat -> Z;
  r_busy: bool;                                  (**r was_busy *)
  r_cur: nat; r_addr: Z; r_wdat: Z; r_size: Z; r_second: bool; r_low: Z;
  r_arv: bool; r_awv: bool; r_wv: bool           (**r m_arvalid, m_awvalid, m_wvalid *)
}.

(** The side of the CPU: the read that waits. *)
Record cregs : Type := mkcregs { c_waiting: bool; c_reading: bool; c_idx: Z; c_held: Z }.

(** What the memory's bus has accepted, and not answered. *)
Record slave : Type := mkslave { sl_rd: option Z; sl_aw: option Z; sl_w: option (Z * Z) }.

(** The inputs of a cycle. *)
Record inputs : Type := mkinputs {
  i_arready: bool; i_rgo: bool;                  (**r the bus accepts a read; it answers one *)
  i_awready: bool; i_wready: bool; i_bgo: bool;  (**r it accepts the address, the data of a write; it has done one *)
  i_wr: bool; i_widx: Z; i_wdata: Z;             (**r the CPU writes (s_awvalid && s_wvalid && !s_bvalid) *)
  i_ar: bool; i_aridx: Z                         (**r the CPU reads (s_arvalid && !s_rvalid) *)
}.

Section MACHINE.

Variable U: Type.
(** A clock cycle of the circuit: the words on its port, and the answers. *)
Variable ucyc: Z -> Z -> (Z -> Z -> Z -> Z) -> U -> U.
Variable view: U -> uview.
(** The stores of the design ([kd_stores]). *)
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.
(** Whether the status that the CPU waits for is answered after each store
    of the unit ([UrsaMain.h_store]; board.ml, [~reread]), or the unit goes
    on under the same read. *)
Variable reread: bool.

Record sys : Type := mksys { s_u: U; s_r: regs; s_c: cregs; s_b: slave; s_m: Z -> Z }.

(** ** The wires *)

(** The first bit of [need]: [q[127:64] != 0 && !done]. *)
Fixpoint first_need (done: nat -> bool) (k: nat) (l: list (Z * Z)) : option (nat * Z * Z) :=
  match l with
  | nil => None
  | (c, a) :: l => if negb (Z.eqb a 0) && negb (done k) then Some (k, c - 256, a) else first_need done (S k) l
  end.

(** [case (pc)] : st_data, st_size, st_next *)
Definition st_case (v: uview) : Z * Z * Z :=
  match List.find (fun p => Z.eqb (Zpos (fst p)) (v_pc v)) stores with
  | Some (_, (ch, src, n)) => (v_x v src, size_chunk ch, Zpos n)
  | None => (0, 0, v_pc v)
  end.

Definition b2z (b: bool) : Z := if b then 1 else 0.

Section CYCLE.

Variable i: inputs.
Variable s: sys.
Let v := view (s_u s).
Let r := s_r s.
Let c := s_c s.
Let b := s_b s.

Definition wr : bool := i_wr i && isst (r_fsm r) IDLE.
Definition posted : bool := r_busy r && Z.eqb (v_status v) 0.
Definition needed : option (nat * Z * Z) := first_need (r_done r) 0 (v_reqs v).
Definition stopped : bool := Z.eqb (v_cmd v) 0 && negb (Z.eqb (v_status v) 1) && negb posted && isst (r_fsm r) IDLE.
(** Some loads of this cycle are answered. *)
Definition partial : bool := existsb (r_done r) (seq 0 (length (v_reqs v))).
Definition latch : bool :=
  c_waiting c && (negb (Z.eqb (c_idx c) 1) || stopped || isst (r_fsm r) IDLE && (Z.eqb (c_held c) 0 && negb posted && negb partial)
                  || reread && isst (r_fsm r) RESUME).
Definition run : bool := c_waiting c && Z.eqb (c_idx c) 1 && negb latch.
(** The clock enable. *)
Definition ce : bool := isst (r_fsm r) IDLE && match needed with None => true | _ => false end && negb posted && run.

(** The words of the port: [{15'b0, ridx, widx, we, ce && !we}]. *)
Definition we : bool := wr || isst (r_fsm r) NEXT || isst (r_fsm r) RESUME.
Definition widx : Z := match r_fsm r with NEXT => kreg_index KRpc | RESUME => 0 | _ => if wr then i_widx i else 0 end.   (* RESUME: cmd *)
Definition w_ctl : Z := b2z (ce && negb we) + 2 * b2z we + 4 * widx + 2 ^ 33 * c_idx c.
Definition w_dat : Z := match r_fsm r with NEXT => snd (st_case v) | RESUME => cmd_resume | _ => i_wdata i end.

(** The answers that the circuit gets: instance [k] of the request has
    [lat[k]].  (Two instances with the same operands have the same answer,
    if the load is made.) *)
Fixpoint given_at (lat: nat -> Z) (k: nat) (l: list (Z * Z)) (code a: Z) : Z :=
  match l with
  | nil => 0
  | (c, x) :: l => if Z.eqb code c && Z.eqb a x then lat k else given_at lat (S k) l code a
  end.
Definition given : Z -> Z -> Z -> Z := fun code a _ => given_at (r_lat r) 0 (v_reqs v) code a.

(** *** The bus *)

Definition isS {A} (o: option A) : bool := match o with Some _ => true | None => false end.
Definition rvalid : bool := i_rgo i && isS (sl_rd b).
Definition rdata : Z := match sl_rd b with Some w => rd_word (s_m s) w | None => 0 end.
Definition bvalid : bool := i_bgo i && isS (sl_aw b) && isS (sl_w b).
Definition rdone : bool := rvalid && isst (r_fsm r) READ.        (* m_rready *)
Definition bdone : bool := bvalid && isst (r_fsm r) WRITE.       (* m_bready *)
Definition word : Z := w_word (r_addr r) (r_second r).

Definition slave_next : slave :=
  {| sl_rd := if r_arv r && i_arready i then Some word else if rdone then None else sl_rd b;
     sl_aw := if r_awv r && i_awready i then Some word else if bdone then None else sl_aw b;
     sl_w := if r_wv r && i_wready i then Some (w_wdata (r_addr r) (r_wdat r) (r_second r), w_wstrb (r_addr r) (r_size r) (r_second r))
             else if bdone then None else sl_w b |}.

(** The write is done when it is answered. *)
Definition mem_next : Z -> Z :=
  if bdone then match sl_aw b, sl_w b with Some w, Some (x, st) => wr_word (s_m s) w x st | _, _ => s_m s end else s_m s.

(** *** The registers, at the end of the cycle *)

Definition none : nat -> bool := fun _ => false.
Definition cleared : nat -> Z := fun _ => 0.
Definition upd {A} (f: nat -> A) (k: nat) (x: A) : nat -> A := fun k' => if Nat.eqb k' k then x else f k'.
Definition again : bool := w_two (r_addr r) (r_size r) && negb (r_second r).    (* twoword && !second *)

Definition regs_next : regs :=
  match r_fsm r with
  | IDLE =>
      if wr then mkregs IDLE none cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
      else if posted then
        mkregs WRITE (r_done r) (r_lat r) (r_busy r) (r_cur r) (v_ret v) (fst (fst (st_case v))) (snd (fst (st_case v))) false (r_low r) (r_arv r) true true
      else if run then
        match needed with
        | Some (k, n, a) => mkregs READ (r_done r) (r_lat r) (r_busy r) k a (r_wdat r) n false (r_low r) true (r_awv r) (r_wv r)
        | None => mkregs IDLE none cleared (Z.eqb (v_status v) 1) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
        end
      else r
  | READ =>
      let arv := if i_arready i then false else r_arv r in
      if rvalid then
        if again
        then mkregs READ (r_done r) (r_lat r) (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) true rdata true (r_awv r) (r_wv r)
        else mkregs IDLE (upd (r_done r) (r_cur r) true) (upd (r_lat r) (r_cur r) (w_loaded (r_addr r) (r_size r) rdata (r_low r) (r_second r)))
               (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) arv (r_awv r) (r_wv r)
      else mkregs READ (r_done r) (r_lat r) (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) arv (r_awv r) (r_wv r)
  | WRITE =>
      let awv := if i_awready i then false else r_awv r in
      let wv := if i_wready i then false else r_wv r in
      if bvalid then
        if again
        then mkregs WRITE (r_done r) (r_lat r) (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) true (r_low r) (r_arv r) true true
        else mkregs NEXT (r_done r) (r_lat r) (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) awv wv
      else mkregs WRITE (r_done r) (r_lat r) (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) awv wv
  | NEXT => mkregs RESUME (r_done r) (r_lat r) (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
  | RESUME => mkregs IDLE none cleared false (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
  end.

Definition accept : bool := i_ar i && negb (c_reading c) && negb (c_waiting c).

Definition cregs_next : cregs :=
  {| c_waiting := if accept then true else if latch then false else c_waiting c;
     c_reading := latch;
     c_idx := if accept then i_aridx i else c_idx c;
     c_held := if accept then hold else if latch then c_held c else if Z.eqb (c_held c) 0 then c_held c else c_held c - 1 |}.

Definition step : sys :=
  {| s_u := ucyc w_ctl w_dat given (s_u s); s_r := regs_next; s_c := cregs_next; s_b := slave_next; s_m := mem_next |}.

End CYCLE.

(** ** Runs *)

Fixpoint steps (inp: nat -> inputs) (s: sys) (n: nat) : sys :=
  match n with O => s | S n => step (inp n) (steps inp s n) end.

(** The machine is at rest: nothing on the bus, no answer yet.  It is after
    a reset, after a clock cycle of the unit ([linv_tick]), after a store
    ([store_sound]), and after a write of the CPU ([rest_write]). *)
Record rest (s: sys) : Prop := {
  re_fsm: r_fsm (s_r s) = IDLE;
  re_arv: r_arv (s_r s) = false; re_awv: r_awv (s_r s) = false; re_wv: r_wv (s_r s) = false;
  re_bus: s_b s = mkslave None None None;
  re_done: r_done (s_r s) = none;
  re_lat: forall k, r_lat (s_r s) k = 0
}.

(** In a cycle where the unit is neither clocked nor written, nothing
    changes in it ([UrsaBusNet.port_idle]). *)
Hypothesis idle_view: forall w z xt u, c_ce w = 0 -> c_we w = 0 -> view (ucyc w z xt u) = view u.

(** The indices on the port have 31 bits (16 in the Verilog). *)
Definition in_ok (i: inputs) : Prop := ix (i_widx i) /\ ix (i_aridx i).

(** [u'] is [u] after cycles in which it was neither clocked nor written. *)
Inductive idles (u: U) : U -> Prop :=
  | idles_0: idles u u
  | idles_S u' w z xt: idles u u' -> c_ce w = 0 -> c_we w = 0 -> idles u (ucyc w z xt u').

Lemma idles_view u u': idles u u' -> view u' = view u.
Proof. induction 1; [reflexivity|]. rewrite idle_view; auto. Qed.

(** *** The control word *)

Lemma ctl_fields e w j x: ix j -> ix x -> (e = 0 \/ e = 1) -> (w = 0 \/ w = 1) ->
  let c := e + 2 * w + 4 * j + 2 ^ 33 * x in c_ce c = e /\ c_we c = w /\ c_widx c = j /\ c_ridx c = x.
Proof.
  intros J X E W c. subst c. unfold ix in *. repeat split.
  - apply (bit e 0 0 (w + 2 * j + 2 ^ 32 * x)); lia.
  - apply (bit w 1 e (j + 2 ^ 31 * x)); lia.
  - apply (field j 2 (e + 2 * w) x); lia.
  - apply (field x 33 (e + 2 * w + 4 * j) 0); lia.
Qed.

Lemma b2z_01 b: b2z b = 0 \/ b2z b = 1.
Proof. destruct b; auto. Qed.

Lemma widx_ix i s: in_ok i -> ix (widx i s).
Proof. intros [W _]. unfold widx. destruct (r_fsm (s_r s)), (wr i s); auto; unfold ix; cbn; lia. Qed.

Lemma w_ctl_fields i s: in_ok i -> ix (c_idx (s_c s)) ->
  c_ce (w_ctl i s) = b2z (ce s && negb (we i s)) /\ c_we (w_ctl i s) = b2z (we i s) /\
  c_widx (w_ctl i s) = widx i s /\ c_ridx (w_ctl i s) = c_idx (s_c s).
Proof. intros I X. apply ctl_fields; auto using b2z_01, widx_ix. Qed.

Lemma idx_next i s: in_ok i -> ix (c_idx (s_c s)) -> ix (c_idx (s_c (step i s))).
Proof. intros [_ A] X. cbn. destruct (accept _ _); auto. Qed.

Lemma tick_word i s: ce s = true -> we i s = false -> w_ctl i s = w_tick (c_idx (s_c s)).
Proof.
  intros C W. unfold w_ctl, w_tick, widx. rewrite C, W. unfold we in W. apply orb_false_elim in W as [W W2]. apply orb_false_elim in W as [W W1].
  rewrite W. destruct (r_fsm (s_r s)); try discriminate; cbn [negb andb b2z]; ring.
Qed.

Lemma idle_word i s: ce s = false -> we i s = false -> w_ctl i s = w_idle (c_idx (s_c s)).
Proof.
  intros C W. unfold w_ctl, w_idle, widx. rewrite C, W. unfold we in W. apply orb_false_elim in W as [W W2]. apply orb_false_elim in W as [W W1].
  rewrite W. destruct (r_fsm (s_r s)); try discriminate; cbn [negb andb b2z]; ring.
Qed.

(** The unit in such a cycle. *)
Lemma idle_step i s u0: in_ok i -> ix (c_idx (s_c s)) -> ce s = false -> we i s = false ->
  idles u0 (s_u s) -> idles u0 (s_u (step i s)).
Proof.
  intros I X C W D. cbn. destruct (w_ctl_fields i s I X) as (F1 & F2 & _). rewrite C, W in *.
  apply idles_S; auto.
Qed.

Lemma steps_ix inp s: (forall j, in_ok (inp j)) -> ix (c_idx (s_c s)) -> forall n, ix (c_idx (s_c (steps inp s n))).
Proof. intros I X. induction n as [|n IH]; [exact X|]. apply idx_next; auto. Qed.

Lemma first_need_some done l: forall k0 k n a, first_need done k0 l = Some (k, n, a) ->
  exists j c, k = (k0 + j)%nat /\ nth_error l j = Some (c, a) /\ n = c - 256 /\ a <> 0 /\ done k = false.
Proof.
  induction l as [|[c x] l IH]; intros k0 k n a F; [discriminate|]. cbn [first_need] in F.
  destruct (Z.eqb_spec x 0) as [Z|NZ]; [|destruct (done k0) eqn:D]; cbn [negb andb] in F.
  - destruct (IH _ _ _ _ F) as (j & c' & K & N & E). exists (S j), c'. split; [lia|]. split; [exact N | exact E].
  - destruct (IH _ _ _ _ F) as (j & c' & K & N & E). exists (S j), c'. split; [lia|]. split; [exact N | exact E].
  - inv F. exists O, c. rewrite Nat.add_0_r. auto.
Qed.

Lemma first_need_none done l: forall k0, first_need done k0 l = None ->
  forall j c a, nth_error l j = Some (c, a) -> a <> 0 -> done (k0 + j)%nat = true.
Proof.
  induction l as [|[c x] l IH]; intros k0 F j c' a N NZ; [destruct j; discriminate|]. cbn [first_need] in F.
  destruct (negb (Z.eqb x 0) && negb (done k0)) eqn:E; [discriminate|]. destruct j as [|j].
  - inv N. rewrite Nat.add_0_r. destruct (Z.eqb_spec a 0); [contradiction|]. destruct (done k0); [auto | discriminate].
  - replace (k0 + S j)%nat with (S k0 + j)%nat by lia. exact (IH _ F j c' a N NZ).
Qed.

(** *** At rest *)

(** A write of the CPU: the unit's port gets it, in one cycle.  If some loads
    were already answered (a CPU that waits does not write, so this does not
    happen: [linv], [li_wait]), they are made again. *)
Theorem idle_write i s: r_fsm (s_r s) = IDLE ->
  r_arv (s_r s) = false -> r_awv (s_r s) = false -> r_wv (s_r s) = false -> s_b s = mkslave None None None ->
  i_wr i = true ->
  rest (step i s) /\ s_m (step i s) = s_m s /\
  s_u (step i s) = ucyc (w_write (i_widx i) (c_idx (s_c s))) (i_wdata i) (given s) (s_u s).
Proof.
  intros F A1 A2 A3 SB WR.
  assert (W: wr i s = true) by (unfold wr; rewrite WR, F; reflexivity).
  assert (WE: we i s = true) by (unfold we; rewrite W; reflexivity).
  assert (BD: bdone i s = false) by (unfold bdone; rewrite F, andb_false_r; reflexivity).
  assert (RD: rdone i s = false) by (unfold rdone; rewrite F, andb_false_r; reflexivity).
  assert (RN: regs_next i s = mkregs IDLE none cleared (r_busy (s_r s)) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) (r_second (s_r s)) (r_low (s_r s)) (r_arv (s_r s)) (r_awv (s_r s)) (r_wv (s_r s)))
    by (unfold regs_next; rewrite F, W; reflexivity).
  split; [|split].
  - constructor; cbn [step s_r]; try rewrite RN; auto.
    + cbn. unfold slave_next. rewrite A1, A2, A3, BD, RD, SB. reflexivity.
  - cbn. unfold mem_next. rewrite BD. reflexivity.
  - cbn [step s_u]. f_equal; [|unfold w_dat; rewrite F; reflexivity].
    unfold w_ctl, w_write. rewrite WE, andb_false_r. unfold widx. rewrite F, W. cbn [b2z]. ring.
Qed.

Theorem rest_write i s: rest s -> i_wr i = true ->
  rest (step i s) /\ s_m (step i s) = s_m s /\
  s_u (step i s) = ucyc (w_write (i_widx i) (c_idx (s_c s))) (i_wdata i) (given s) (s_u s).
Proof. intros [F A1 A2 A3 SB _ _]. apply idle_write; auto. Qed.

(** A cycle in which the unit may not run and has no store: a register is
    read, or the CPU does something else. *)
Theorem rest_idle i s: rest s -> in_ok i -> i_wr i = false -> ix (c_idx (s_c s)) -> posted s = false -> run s = false ->
  rest (step i s) /\ s_m (step i s) = s_m s /\ s_r (step i s) = s_r s /\ idles (s_u s) (s_u (step i s)).
Proof.
  intros R I WR X P RU. pose proof R as [F A1 A2 A3 SB D L].
  assert (W: wr i s = false) by (unfold wr; rewrite WR; reflexivity).
  assert (WE: we i s = false) by (unfold we; rewrite W, F; reflexivity).
  assert (C: ce s = false) by (unfold ce; rewrite RU, andb_false_r; reflexivity).
  assert (BD: bdone i s = false) by (unfold bdone; rewrite F, andb_false_r; reflexivity).
  assert (RD: rdone i s = false) by (unfold rdone; rewrite F, andb_false_r; reflexivity).
  assert (RN: regs_next i s = s_r s) by (unfold regs_next; rewrite F, W, P, RU; reflexivity).
  split; [|split; [|split]].
  - constructor; cbn [step s_r]; try rewrite RN; auto. cbn. unfold slave_next. rewrite A1, A2, A3, BD, RD, SB. reflexivity.
  - cbn. unfold mem_next. rewrite BD. reflexivity.
  - exact RN.
  - apply idle_step; auto. apply idles_0.
Qed.

(** *** Waiting for the bus *)

(** [f] happens again and again. *)
Definition often (f: nat -> Prop) : Prop := forall t, exists t', (t <= t')%nat /\ f t'.

(** If [P] lasts until an input [f], and then [Q] holds: it will. *)
Lemma until inp s0 (f: inputs -> bool) (J P Q: sys -> Prop):
  often (fun t => f (inp t) = true) ->
  (forall s, J s -> P s -> ce s = false) ->
  (forall t s, J s -> P s -> J (step (inp t) s) /\ (if f (inp t) then Q (step (inp t) s) else P (step (inp t) s))) ->
  forall t, J (steps inp s0 t) -> P (steps inp s0 t) ->
  exists t', (t < t')%nat /\ J (steps inp s0 t') /\ Q (steps inp s0 t') /\ (forall j, (t <= j < t')%nat -> ce (steps inp s0 j) = false).
Proof.
  intros OF NC ST t JT PT. destruct (OF t) as (t1 & LE & FT). remember (t1 - t)%nat as d eqn:D. revert t LE D JT PT.
  induction d as [|d IH]; intros t LE D JT PT; destruct (ST t _ JT PT) as [J' N].
  - assert (t1 = t) by lia. subst t1. rewrite FT in N. exists (S t). repeat (split; [solve [auto | lia]|]).
    intros j B. replace j with t by lia. auto.
  - destruct (f (inp t)).
    + exists (S t). repeat (split; [solve [auto | lia]|]). intros j B. replace j with t by lia. auto.
    + destruct (IH (S t) ltac:(lia) ltac:(lia) J' N) as (t' & L' & J2 & Q2 & C2). exists t'. repeat (split; [solve [auto | lia]|]).
      intros j B. destruct (Nat.eq_dec j t) as [->|]; [auto | apply C2; lia].
Qed.

(** A read that waits and is not answered goes on waiting. *)
Lemma waits_on i s: c_waiting (s_c s) = true -> latch s = false ->
  c_waiting (s_c (step i s)) = true /\ c_reading (s_c (step i s)) = false /\ c_idx (s_c (step i s)) = c_idx (s_c s).
Proof.
  intros W LA. cbn [step s_c cregs_next c_waiting c_reading c_idx]. unfold accept. rewrite W, andb_false_r, LA. auto.
Qed.

Lemma run_waits s: run s = true -> c_waiting (s_c s) = true /\ c_idx (s_c s) = 1 /\ latch s = false.
Proof. unfold run. rewrite !andb_true_iff, Z.eqb_eq, negb_true_iff. tauto. Qed.

(** The unit has nothing to do: no command, and it is not busy. *)
Definition at_rest (v: uview) : bool := Z.eqb (v_cmd v) 0 && negb (Z.eqb (v_status v) 1).

Lemma works s: c_waiting (s_c s) = true -> latch s = false -> posted s = false -> r_fsm (s_r s) = IDLE -> at_rest (view (s_u s)) = false.
Proof.
  intros W LA P F. unfold latch, stopped in LA. rewrite W, P, F in LA. cbn in LA. rewrite !andb_true_r in LA.
  apply orb_false_elim in LA as [LA _]. apply orb_false_elim in LA as [LA _]. apply orb_false_elim in LA as [_ LA]. exact LA.
Qed.

(** ** Loads *)

(** The requests: loads of 1, 2, 4 or 8 bytes at 64-bit addresses. *)
Definition loads_ok (v: uview) : Prop :=
  forall k c a, nth_error (v_reqs v) k = Some (c, a) -> size_ok (c - 256) /\ 0 <= a < 2 ^ 64.

Section LOAD.

Variable s0: sys.
Let v0 := view (s_u s0).
Let m0 := s_m s0.
Hypothesis REST: rest s0.
Hypothesis NOSTORE: posted s0 = false.
Hypothesis BYTES: bytes m0.
Hypothesis LOADS: loads_ok v0.

(** Some loads are answered, or one is on the bus. *)
Definition loading (s: sys) : Prop := r_fsm (s_r s) = READ \/ exists k, r_done (s_r s) k = true.

Record linv (s: sys) : Prop := {
  li_u: idles (s_u s0) (s_u s);
  li_busy: r_busy (s_r s) = r_busy (s_r s0);
  li_m: s_m s = m0;
  li_ix: ix (c_idx (s_c s));
  li_w: r_awv (s_r s) = false /\ r_wv (s_r s) = false /\ sl_aw (s_b s) = None /\ sl_w (s_b s) = None;
  li_done: forall k, r_done (s_r s) k = true ->
    exists c a, nth_error (v_reqs v0) k = Some (c, a) /\ a <> 0 /\ r_lat (s_r s) k = flat (wrap m0) a (Z.to_nat (c - 256));
  li_clr: forall k, r_done (s_r s) k = false -> r_lat (s_r s) k = 0;
  (** the CPU then waits for the status, all the time *)
  li_wait: loading s -> c_waiting (s_c s) = true /\ c_idx (s_c s) = 1 /\ at_rest v0 = false;
  li_fsm:
    match r_fsm (s_r s) with
    | IDLE => r_arv (s_r s) = false /\ sl_rd (s_b s) = None
    | READ =>
        nth_error (v_reqs v0) (r_cur (s_r s)) = Some (r_size (s_r s) + 256, r_addr (s_r s)) /\
        r_addr (s_r s) <> 0 /\
        (r_arv (s_r s) = true /\ sl_rd (s_b s) = None \/
         r_arv (s_r s) = false /\ sl_rd (s_b s) = Some (w_word (r_addr (s_r s)) (r_second (s_r s)))) /\
        (r_second (s_r s) = true -> w_two (r_addr (s_r s)) (r_size (s_r s)) = true /\
                                    r_low (s_r s) = rd_word m0 (w_word (r_addr (s_r s)) false))
    | _ => False
    end
}.

Lemma linv_start: ix (c_idx (s_c s0)) -> linv s0.
Proof.
  intros X. destruct REST. constructor; auto; try (rewrite re_bus0; auto).
  - apply idles_0.
  - rewrite re_done0. discriminate.
  - intros [E|[k E]]; [congruence | rewrite re_done0 in E; discriminate].
  - rewrite re_fsm0. auto.
Qed.

Lemma linv_view s: linv s -> view (s_u s) = v0.
Proof. intros L. apply idles_view. apply li_u. exact L. Qed.

Lemma linv_posted s: linv s -> posted s = false.
Proof. intros L. unfold posted. rewrite (linv_view s L), (li_busy s L). exact NOSTORE. Qed.

(** When the CPU does not wait, the machine is at rest. *)
Lemma linv_rest s: linv s -> c_waiting (s_c s) = false -> rest s.
Proof.
  intros L W. assert (NL: ~ loading s) by (intros LO; destruct (li_wait s L LO) as [W' _]; congruence).
  destruct (li_w s L) as (W1 & W2 & W3 & W4). pose proof (li_fsm s L) as LF.
  destruct (r_fsm (s_r s)) eqn:F; try contradiction; [|destruct NL; left; exact F]. destruct LF as [A R].
  assert (D: forall k, r_done (s_r s) k = false).
  { intros k. destruct (r_done (s_r s) k) eqn:E; [|reflexivity]. destruct NL. right. eauto. }
  constructor; auto.
  - destruct (s_b s) as [x y z]. cbn in *. congruence.
  - apply functional_extensionality. exact D.
  - intros k. exact (li_clr s L k (D k)).
Qed.

(** So all the loads of a cycle are within one read of the CPU. *)
Lemma loading_latch s: linv s -> loading s -> latch s = false.
Proof.
  intros L LO. destruct (li_wait s L LO) as (W & X & NS). unfold latch, stopped. rewrite (linv_view s L), W, X.
  change (Z.eqb (v_cmd v0) 0 && negb (Z.eqb (v_status v0) 1)) with (at_rest v0). rewrite NS.
  pose proof (li_fsm s L) as LF. destruct (r_fsm (s_r s)) eqn:F; try contradiction; cbn; rewrite ?andb_false_r; [|reflexivity].
  destruct LO as [E|[k E]]; [congruence|]. destruct (li_done s L k E) as (c & a & N & _).
  assert (P: partial s = true).
  { unfold partial. apply existsb_exists. exists k. split; [|exact E]. apply in_seq. rewrite (linv_view s L).
    split; [lia|]. apply nth_error_Some. congruence. }
  rewrite P, !andb_false_r. reflexivity.
Qed.

Lemma linv_step i s: linv s -> in_ok i -> i_wr i = false -> ce s = false -> linv (step i s).
Proof.
  intros L I NW C. pose proof (linv_view s L) as V. pose proof (linv_posted s L) as P. pose proof (loading_latch s L) as LL. destruct L as [LU LB LM LX (W1 & W2 & W3 & W4) LD LC LW LF].
  assert (WE: we i s = false).
  { unfold we, wr. rewrite NW. destruct (r_fsm (s_r s)); try contradiction; reflexivity. }
  pose proof (idle_step i s _ I LX C WE LU) as U'. pose proof (idx_next i s I LX) as X'.
  assert (GO: loading s -> c_waiting (s_c (step i s)) = true /\ c_idx (s_c (step i s)) = 1 /\ at_rest v0 = false).
  { intros LO. destruct (LW LO) as (Y1 & Y2 & Y3). destruct (waits_on i s Y1 (LL LO)) as (Z1 & _ & Z2). rewrite Z1, Z2. auto. }
  assert (BV: bvalid i s = false) by (unfold bvalid; rewrite W3, andb_false_r; reflexivity).
  assert (BD: bdone i s = false) by (unfold bdone; rewrite BV; reflexivity).
  assert (M': s_m (step i s) = m0) by (cbn; unfold mem_next; rewrite BD; exact LM).
  assert (W': sl_aw (s_b (step i s)) = None /\ sl_w (s_b (step i s)) = None).
  { cbn. rewrite BD, W1, W2, W3, W4. auto. }
  destruct (r_fsm (s_r s)) eqn:F; try contradiction.
  - (* IDLE *)
    destruct LF as [A R].
    assert (NR: r_arv (s_r s) && i_arready i = false) by (rewrite A; reflexivity).
    assert (SR: sl_rd (s_b (step i s)) = None).
    { cbn. rewrite NR. unfold rdone. rewrite F, andb_false_r. exact R. }
    assert (RN: regs_next i s = s_r s \/ exists k n a, needed s = Some (k, n, a) /\
              regs_next i s = mkregs READ (r_done (s_r s)) (r_lat (s_r s)) (r_busy (s_r s)) k a (r_wdat (s_r s)) n false (r_low (s_r s)) true (r_awv (s_r s)) (r_wv (s_r s))).
    { unfold regs_next, wr. rewrite F, NW, P. cbn [andb]. unfold ce in C. rewrite F, P in C. destruct (run s); [|auto].
      destruct (needed s) as [[[k n] a]|]; [right; eauto 6 | discriminate]. }
    destruct RN as [RN|(k & n & a & ND & RN)].
    + assert (LO: loading (step i s) -> loading s) by (unfold loading; cbn [step s_r]; rewrite RN; auto).
      constructor; auto; cbn [step s_r]; rewrite RN; auto. rewrite F. auto.
    + assert (RU: run s = true) by (destruct (run s) eqn:RU; [reflexivity|]; unfold regs_next, wr in RN; rewrite F, NW, P, RU in RN; cbn [andb] in RN; rewrite RN in F; discriminate).
      destruct (run_waits s RU) as (Y1 & Y2 & Y3). destruct (waits_on i s Y1 Y3) as (Z1 & _ & Z2).
      assert (NS: at_rest v0 = false).
      { unfold latch, stopped in Y3. rewrite Y1, Y2, V, P, F in Y3. cbn in Y3. rewrite !andb_true_r in Y3.
        apply orb_false_elim in Y3 as [Y3 _]. apply orb_false_elim in Y3 as [Y3 _]. exact Y3. }
      unfold needed in ND. apply first_need_some in ND. destruct ND as (j & c & K & N & -> & NZ & D). cbn in K. subst j.
      rewrite V in N.
      assert (GO': c_waiting (s_c (step i s)) = true /\ c_idx (s_c (step i s)) = 1 /\ at_rest v0 = false) by (rewrite Z1, Z2; auto).
      constructor; auto; try exact (fun _ => GO'); cbn [step s_r]; rewrite RN; cbn; auto.
      split; [rewrite N; do 2 f_equal; lia|]. split; [exact NZ|]. split; [left; auto | discriminate].
  - (* READ *)
    pose proof (GO (or_introl F)) as GO'.
    destruct LF as (N & NZ & AR & SE). destruct (LOADS _ _ _ N) as [SZ AO]. replace (r_size (s_r s) + 256 - 256) with (r_size (s_r s)) in SZ by lia.
    destruct (rvalid i s) eqn:RV.
    + (* an answer *)
      assert (exists w, sl_rd (s_b s) = Some w) as [w RD].
      { unfold rvalid in RV. destruct (sl_rd (s_b s)); [eauto|]. rewrite andb_false_r in RV. discriminate. }
      destruct AR as [[_ X]|[A X]]; [congruence|].
      assert (DT: rdata s = rd_word m0 (w_word (r_addr (s_r s)) (r_second (s_r s)))) by (unfold rdata; rewrite X, LM; reflexivity).
      assert (SR: sl_rd (s_b (step i s)) = None).
      { cbn. rewrite A. cbn [andb]. unfold rdone. rewrite RV, F. reflexivity. }
      destruct (again s) eqn:G.
      * assert (RN: regs_next i s = mkregs READ (r_done (s_r s)) (r_lat (s_r s)) (r_busy (s_r s)) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) true (rdata s) true (r_awv (s_r s)) (r_wv (s_r s))).
        { unfold regs_next. rewrite F, RV, G. reflexivity. }
        apply andb_prop in G. destruct G as [G1 G2]. apply negb_true_iff in G2. rewrite G2 in DT.
        constructor; auto; try exact (fun _ => GO'); cbn [step s_r]; rewrite RN; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; auto 10.
      * assert (RN: regs_next i s = mkregs IDLE (upd (r_done (s_r s)) (r_cur (s_r s)) true)
                      (upd (r_lat (s_r s)) (r_cur (s_r s)) (w_loaded (r_addr (s_r s)) (r_size (s_r s)) (rdata s) (r_low (s_r s)) (r_second (s_r s))))
                      (r_busy (s_r s)) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) (r_second (s_r s)) (r_low (s_r s))
                      (if i_arready i then false else r_arv (s_r s)) (r_awv (s_r s)) (r_wv (s_r s))).
        { unfold regs_next. rewrite F, RV, G. reflexivity. }
        assert (VAL: w_loaded (r_addr (s_r s)) (r_size (s_r s)) (rdata s) (r_low (s_r s)) (r_second (s_r s)) =
                     flat (wrap m0) (r_addr (s_r s)) (Z.to_nat (r_size (s_r s)))).
        { rewrite DT. destruct (r_second (s_r s)) eqn:SD.
          - destruct (SE eq_refl) as [T LO]. rewrite LO. apply loaded_second; auto.
          - unfold again in G. rewrite SD, andb_true_r in G. apply loaded_first; auto. }
        constructor; auto; try exact (fun _ => GO'); cbn [step s_r]; rewrite RN; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; auto 10.
        -- intros k. unfold upd. destruct (Nat.eqb_spec k (r_cur (s_r s))) as [->|]; [|apply LD].
           intros _. exists (r_size (s_r s) + 256), (r_addr (s_r s)). split; [exact N|]. split; [exact NZ|]. rewrite VAL. do 2 f_equal. lia.
        -- intros k. unfold upd. destruct (Nat.eqb k (r_cur (s_r s))); [discriminate | apply LC].
        -- rewrite A. destruct (i_arready i); auto.
    + assert (RN: regs_next i s = mkregs READ (r_done (s_r s)) (r_lat (s_r s)) (r_busy (s_r s)) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) (r_second (s_r s)) (r_low (s_r s))
                    (if i_arready i then false else r_arv (s_r s)) (r_awv (s_r s)) (r_wv (s_r s))).
      { unfold regs_next. rewrite F, RV. reflexivity. }
      constructor; auto; try exact (fun _ => GO'); cbn [step s_r]; rewrite RN; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; auto 10.
      split; [exact N|]. split; [exact NZ|]. split; [|exact SE]. cbn [step s_b slave_next sl_rd]. unfold rdone. rewrite RV. cbn [andb]. unfold word.
      destruct AR as [[A X]|[A X]]; rewrite A, X; destruct (i_arready i); cbn [andb]; auto.
Qed.

(** What the circuit gets when it is clocked: each load that it makes has
    its answer. *)
Definition answered (s: sys) : Prop :=
  forall k c a, nth_error (v_reqs v0) k = Some (c, a) ->
    (a <> 0 -> r_lat (s_r s) k = flat (wrap m0) a (Z.to_nat (c - 256))) /\
    (a = 0 -> r_lat (s_r s) k = 0).

Lemma linv_answered s: linv s -> ce s = true -> answered s.
Proof.
  intros L C k c a N. unfold ce in C. rewrite !andb_true_iff in C. destruct C as [[[_ ND] _] _].
  unfold needed in ND. rewrite (linv_view s L) in ND. destruct (first_need _ _ _) eqn:F; [discriminate|].
  pose proof (first_need_none _ _ _ F k c a N) as D. cbn in D. split.
  - intros NZ. destruct (li_done s L k (D NZ)) as (c' & a' & N' & _ & E). rewrite N in N'. inv N'. exact E.
  - intros ->. destruct (r_done (s_r s) k) eqn:DK; [|exact (li_clr s L k DK)].
    destruct (li_done s L k DK) as (c' & a' & N' & NZ & _). rewrite N in N'. inv N'. congruence.
Qed.

(** The answer to a request is that of its first instance. *)
Lemma given_at_nth lat l code a: forall k, In (code, a) l ->
  exists j, nth_error l j = Some (code, a) /\ given_at lat k l code a = lat (k + j)%nat.
Proof.
  induction l as [|[c x] l IH]; intros k IN; [contradiction|]. cbn [given_at].
  destruct (Z.eqb_spec code c) as [->|NC]; [destruct (Z.eqb_spec a x) as [->|NX]|]; cbn [andb].
  - exists O. rewrite Nat.add_0_r. auto.
  - destruct IN as [E|IN]; [congruence|]. destruct (IH (S k) IN) as (j & N & E). exists (S j). split; [exact N|]. rewrite E. f_equal. lia.
  - destruct IN as [E|IN]; [congruence|]. destruct (IH (S k) IN) as (j & N & E). exists (S j). split; [exact N|]. rewrite E. f_equal. lia.
Qed.

Lemma answered_given s: linv s -> answered s -> forall c a b, In (c, a) (v_reqs v0) ->
  (a <> 0 -> given s c a b = flat (wrap m0) a (Z.to_nat (c - 256))) /\ (a = 0 -> given s c a b = 0).
Proof.
  intros L A c a b IN. unfold given. rewrite (linv_view s L).
  destruct (given_at_nth (r_lat (s_r s)) (v_reqs v0) c a 0 IN) as (j & N & ->). exact (A j c a N).
Qed.

(** The clock cycle of the unit. *)
Lemma linv_tick i s: linv s -> in_ok i -> i_wr i = false -> ce s = true ->
  s_u (step i s) = ucyc (w_ctl i s) (w_dat i s) (given s) (s_u s) /\
  c_ce (w_ctl i s) = 1 /\ c_we (w_ctl i s) = 0 /\ c_ridx (w_ctl i s) = c_idx (s_c s) /\
  s_m (step i s) = m0 /\ rest (step i s) /\ r_busy (s_r (step i s)) = Z.eqb (v_status v0) 1.
Proof.
  intros L I NW C. pose proof C as C'. unfold ce in C'. rewrite !andb_true_iff in C'. destruct C' as [[[F ND] NP] R].
  assert (F': r_fsm (s_r s) = IDLE) by (unfold isst in F; destruct (state_eq _ _); [auto | discriminate]).
  destruct (needed s) eqn:NE; [discriminate|]. apply negb_true_iff in NP.
  assert (WE: we i s = false) by (unfold we, wr; rewrite NW, F'; reflexivity).
  destruct (w_ctl_fields i s I (li_ix s L)) as (F1 & F2 & _ & F4). rewrite C, WE in *. cbn in F1, F2.
  destruct (li_w s L) as (W1 & W2 & W3 & W4). pose proof (li_fsm s L) as LF. rewrite F' in LF. destruct LF as [A RD].
  assert (BD: bdone i s = false) by (unfold bdone; rewrite F', andb_false_r; reflexivity).
  assert (RN: regs_next i s = mkregs IDLE none cleared (Z.eqb (v_status v0) 1) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) (r_second (s_r s)) (r_low (s_r s)) (r_arv (s_r s)) (r_awv (s_r s)) (r_wv (s_r s))).
  { unfold regs_next, wr. rewrite F', NW, NP, R, NE, (linv_view s L). reflexivity. }
  repeat (split; [solve [auto]|]). split; [cbn; unfold mem_next; rewrite BD; apply (li_m s L)|].
  split; [|cbn [step s_r]; rewrite RN; reflexivity].
  constructor; cbn [step s_r]; try rewrite RN; auto.
  - cbn. unfold slave_next. rewrite A, W1, W2, W3, W4, RD, BD. unfold rdone. rewrite F', andb_false_r. reflexivity.
Qed.

(** *** Every run up to the first clock cycle of the unit *)

Theorem load_sound inp n:
  (forall j, in_ok (inp j)) -> (forall j, (j < n)%nat -> i_wr (inp j) = false) -> ix (c_idx (s_c s0)) ->
  (forall j, (j < n)%nat -> ce (steps inp s0 j) = false) -> linv (steps inp s0 n).
Proof.
  intros I NW X. induction n as [|n IH]; intros C; [apply linv_start; exact X|].
  cbn [steps]. apply linv_step; auto.
Qed.

(** *** It gets there *)

(** The number of requests to serve. *)
Fixpoint todo (done: nat -> bool) (k: nat) (l: list (Z * Z)) : nat :=
  match l with
  | nil => O
  | (c, a) :: l => ((if negb (Z.eqb a 0) && negb (done k) then 1 else 0) + todo done (S k) l)%nat
  end.

Lemma todo_le D k l: forall k0, (todo (upd D k true) k0 l <= todo D k0 l)%nat.
Proof.
  induction l as [|[c a] l IH]; intros k0; [auto|]. cbn [todo]. specialize (IH (S k0)). unfold upd at 1.
  destruct (Nat.eqb k0 k), (Z.eqb a 0), (D k0); cbn [negb andb]; lia.
Qed.

Lemma todo_lt D l: forall k0 k n a, first_need D k0 l = Some (k, n, a) -> (todo (upd D k true) k0 l < todo D k0 l)%nat.
Proof.
  induction l as [|[c x] l IH]; intros k0 k n a F; [discriminate|]. cbn [first_need todo] in *.
  destruct (negb (Z.eqb x 0) && negb (D k0)) eqn:E.
  - inv F. pose proof (todo_le D k l (S k)). unfold upd at 1. rewrite Nat.eqb_refl, andb_false_r. lia.
  - specialize (IH _ _ _ _ F). unfold upd at 1. destruct (Nat.eqb k0 k); [rewrite andb_false_r | rewrite E]; lia.
Qed.

Lemma isst_iff x y: isst x y = true <-> x = y.
Proof. unfold isst. destruct (state_eq x y); split; congruence. Qed.

Lemma ce_not_idle s: r_fsm (s_r s) <> IDLE -> ce s = false.
Proof. intros N. unfold ce. destruct (isst (r_fsm (s_r s)) IDLE) eqn:E; [apply isst_iff in E; contradiction | reflexivity]. Qed.

(** The read of request [k]: which word, and whether the bus has it. *)
Definition reading_ (k: nat) (D: nat -> bool) (sc av: bool) (s: sys) : Prop :=
  r_fsm (s_r s) = READ /\ r_cur (s_r s) = k /\ r_done (s_r s) = D /\ r_second (s_r s) = sc /\ r_arv (s_r s) = av.
Definition idle_ (D: nat -> bool) (s: sys) : Prop := r_fsm (s_r s) = IDLE /\ r_done (s_r s) = D.

Section PROGRESS.

Variable inp: nat -> inputs.
Notation st := (steps inp s0).
Hypothesis OKS: forall t, in_ok (inp t).
Hypothesis NW: forall t, i_wr (inp t) = false.
Hypothesis X0: ix (c_idx (s_c s0)).
(** The bus accepts, and answers. *)
Hypothesis ACC: often (fun t => i_arready (inp t) = true).
Hypothesis ANS: often (fun t => i_rgo (inp t) = true).

Lemma read_word k D sc t: linv (st t) -> reading_ k D sc true (st t) ->
  exists t', (t < t')%nat /\ linv (st t') /\ reading_ k D sc false (st t') /\ (forall j, (t <= j < t')%nat -> ce (st j) = false).
Proof.
  apply (until inp s0 i_arready linv).
  - exact ACC.
  - intros s _ (F & _). apply ce_not_idle. congruence.
  - intros t0 s L (F & K & DD & SC & AV). split; [apply linv_step; auto; apply ce_not_idle; congruence|].
    pose proof (li_fsm s L) as LF. rewrite F in LF. destruct LF as (_ & _ & [[_ X]|[X _]] & _); [|congruence].
    assert (RV: rvalid (inp t0) s = false) by (unfold rvalid; rewrite X, andb_false_r; reflexivity).
    unfold reading_. cbn [step s_r]. unfold regs_next. rewrite F, RV. destruct (i_arready (inp t0)); auto.
Qed.

Lemma read_answer k D sc t: linv (st t) -> reading_ k D sc false (st t) ->
  exists t', (t < t')%nat /\ linv (st t') /\
    (sc = false /\ reading_ k D true true (st t') \/ idle_ (upd D k true) (st t')) /\ (forall j, (t <= j < t')%nat -> ce (st j) = false).
Proof.
  apply (until inp s0 i_rgo linv (reading_ k D sc false) (fun s => sc = false /\ reading_ k D true true s \/ idle_ (upd D k true) s)).
  - exact ANS.
  - intros s _ (F & _). apply ce_not_idle. congruence.
  - intros t0 s L (F & K & DD & SC & AV). split; [apply linv_step; auto; apply ce_not_idle; congruence|].
    pose proof (li_fsm s L) as LF. rewrite F in LF. destruct LF as (_ & _ & [[X _]|[_ X]] & _); [congruence|].
    assert (RV: rvalid (inp t0) s = i_rgo (inp t0)) by (unfold rvalid; rewrite X, andb_true_r; reflexivity).
    unfold reading_, idle_. cbn [step s_r]. unfold regs_next. rewrite F, RV. destruct (i_rgo (inp t0)).
    + destruct (again s) eqn:G; cbn; [left | right; rewrite K, DD; auto].
      unfold again in G. rewrite SC in G. destruct sc; [rewrite andb_false_r in G; discriminate | auto 6].
    + cbn. rewrite AV. destruct (i_arready (inp t0)); auto.
Qed.

Lemma glue a b c: (forall j, (a <= j < b)%nat -> ce (st j) = false) -> (forall j, (b <= j < c)%nat -> ce (st j) = false) ->
  forall j, (a <= j < c)%nat -> ce (st j) = false.
Proof. intros H1 H2 j B. destruct (Nat.lt_ge_cases j b); [apply H1 | apply H2]; lia. Qed.

Lemma read_done k D t: linv (st t) -> reading_ k D false true (st t) ->
  exists t', (t < t')%nat /\ linv (st t') /\ idle_ (upd D k true) (st t') /\ (forall j, (t <= j < t')%nat -> ce (st j) = false).
Proof.
  intros L R. destruct (read_word _ _ _ _ L R) as (t1 & T1 & L1 & R1 & C1).
  destruct (read_answer _ _ _ _ L1 R1) as (t2 & T2 & L2 & [[_ R2]|R2] & C2).
  - destruct (read_word _ _ _ _ L2 R2) as (t3 & T3 & L3 & R3 & C3).
    destruct (read_answer _ _ _ _ L3 R3) as (t4 & T4 & L4 & [[X _]|R4] & C4); [discriminate|].
    exists t4. split; [lia|]. split; [auto|]. split; [auto|]. eauto using glue.
  - exists t2. split; [lia|]. split; [auto|]. split; [auto|]. eauto using glue.
Qed.

(** The CPU reads the status, again and again: the unit runs only then. *)
Hypothesis HOLD: 0 < hold.
Hypothesis STATUS: forall t, i_ar (inp t) = true -> i_aridx (inp t) = kreg_index KRstatus.
Hypothesis STATUS0: c_waiting (s_c s0) = true -> c_idx (s_c s0) = kreg_index KRstatus.
Hypothesis POLLS: often (fun t => c_waiting (s_c (st t)) = true).
(** The unit has a command, or is busy. *)
Hypothesis RUNS: Z.eqb (v_cmd v0) 0 && negb (Z.eqb (v_status v0) 1) = false.

Lemma waits_status t: c_waiting (s_c (st t)) = true -> c_idx (s_c (st t)) = 1.
Proof.
  induction t as [|t IH]; [exact STATUS0|]. cbn [steps step s_c cregs_next c_waiting c_idx].
  destruct (accept (inp t) (st t)) eqn:A.
  - intros _. unfold accept in A. rewrite !andb_true_iff in A. apply STATUS. tauto.
  - destruct (latch (st t)); [discriminate | exact IH].
Qed.

Lemma runs_now s: linv s -> r_fsm (s_r s) = IDLE -> c_waiting (s_c s) = true -> c_idx (s_c s) = 1 -> c_held (s_c s) <> 0 -> run s = true.
Proof.
  intros L F W X H. unfold run, latch, stopped. rewrite (linv_view s L), RUNS, W, X, F. apply Z.eqb_neq in H. rewrite H. cbn. rewrite andb_false_r. reflexivity.
Qed.

Lemma not_run D i s: linv s -> in_ok i -> i_wr i = false -> idle_ D s -> run s = false -> linv (step i s) /\ idle_ D (step i s) /\ ce s = false.
Proof.
  intros L I N [F E] R. assert (C: ce s = false) by (unfold ce; rewrite R, andb_false_r; reflexivity).
  split; [apply linv_step; auto|]. split; [|exact C].
  assert (RN: regs_next i s = s_r s) by (unfold regs_next, wr; rewrite F, N, (linv_posted s L), R; reflexivity).
  unfold idle_. cbn [step s_r]. rewrite RN. auto.
Qed.

Lemma next_poll D: forall d t, linv (st t) -> idle_ D (st t) -> c_waiting (s_c (st t)) = false -> c_waiting (s_c (st (t + d))) = true ->
  exists t', (t <= t')%nat /\ linv (st t') /\ idle_ D (st t') /\ run (st t') = true /\ (forall j, (t <= j < t')%nat -> ce (st j) = false).
Proof.
  induction d as [|d IH]; intros t L ID W W'; [rewrite Nat.add_0_r in W'; congruence|].
  assert (R: run (st t) = false) by (unfold run; rewrite W; reflexivity).
  destruct (not_run D (inp t) _ L (OKS t) (NW t) ID R) as (L1 & ID1 & C).
  destruct (c_waiting (s_c (st (S t)))) eqn:W1.
  - exists (S t). split; [lia|]. split; [exact L1|]. split; [exact ID1|]. split.
    + apply runs_now; [exact L1 | apply ID1 | exact W1 | apply waits_status; exact W1 |].
      cbn [steps step s_c cregs_next c_waiting c_held] in *. destruct (accept (inp t) (st t)); [lia|].
      rewrite W in W1. destruct (latch (st t)); discriminate.
    + intros j B. replace j with t by lia. exact C.
  - replace (t + S d)%nat with (S t + d)%nat in W' by lia.
    destruct (IH (S t) L1 ID1 W1 W') as (t' & LE & L' & ID' & R' & C'). exists t'. split; [lia|]. repeat (split; [auto|]).
    intros j B. destruct (Nat.eq_dec j t) as [->|]; [exact C | apply C'; lia].
Qed.

Lemma next_run D t: linv (st t) -> idle_ D (st t) ->
  exists t', (t <= t')%nat /\ linv (st t') /\ idle_ D (st t') /\ run (st t') = true /\ (forall j, (t <= j < t')%nat -> ce (st j) = false).
Proof.
  intros L ID. destruct (run (st t)) eqn:R; [exists t; repeat (split; [auto|]); intros; lia|].
  destruct (c_waiting (s_c (st t))) eqn:W.
  - (* held for too long: BUSY *)
    destruct (not_run D (inp t) _ L (OKS t) (NW t) ID R) as (L1 & ID1 & C).
    assert (W1: c_waiting (s_c (st (S t))) = false).
    { cbn [steps step s_c cregs_next c_waiting]. unfold accept. rewrite W, andb_false_r.
      unfold run in R. rewrite W, (waits_status t W) in R. cbn in R. apply negb_false_iff in R. rewrite R. reflexivity. }
    destruct (POLLS (S t)) as (t1 & LE & W2). replace t1 with (S t + (t1 - S t))%nat in W2 by lia.
    destruct (next_poll D _ (S t) L1 ID1 W1 W2) as (t' & LE' & L' & ID' & R' & C'). exists t'. split; [lia|]. repeat (split; [auto|]).
    intros j B. destruct (Nat.eq_dec j t) as [->|]; [exact C | apply C'; lia].
  - destruct (POLLS t) as (t1 & LE & W2). replace t1 with (t + (t1 - t))%nat in W2 by lia. exact (next_poll D _ t L ID W W2).
Qed.

Lemma serve_all: forall m D t, (todo D 0 (v_reqs v0) < m)%nat -> linv (st t) -> idle_ D (st t) ->
  exists t', (t <= t')%nat /\ linv (st t') /\ ce (st t') = true /\ (forall j, (t <= j < t')%nat -> ce (st j) = false).
Proof.
  induction m as [|m IH]; intros D t M L ID; [lia|].
  destruct (next_run D t L ID) as (t1 & T1 & L1 & [F1 D1] & R1 & C1).
  pose proof (linv_view _ L1) as V. pose proof (linv_posted _ L1) as P.
  destruct (needed (st t1)) as [[[k n] a]|] eqn:ND.
  - assert (C: ce (st t1) = false) by (unfold ce; rewrite ND, !andb_false_r; reflexivity).
    assert (L2: linv (st (S t1))) by (apply linv_step; auto).
    assert (R2: reading_ k D false true (st (S t1))).
    { unfold reading_. cbn [steps step s_r]. unfold regs_next, wr. rewrite F1, NW, P, R1, ND. cbn. auto. }
    destruct (read_done k D (S t1) L2 R2) as (t3 & T3 & L3 & I3 & C3).
    unfold needed in ND. rewrite V, D1 in ND. pose proof (todo_lt _ _ _ _ _ _ ND) as LT.
    destruct (IH (upd D k true) t3 ltac:(lia) L3 I3) as (t4 & T4 & L4 & E4 & C4).
    exists t4. split; [lia|]. split; [auto|]. split; [auto|].
    apply (glue t t1 t4 C1). apply (glue t1 (S t1) t4); [intros j B; replace j with t1 by lia; exact C|].
    apply (glue (S t1) t3 t4); auto.
  - exists t1. split; [exact T1|]. split; [exact L1|]. split; [|exact C1]. unfold ce. rewrite F1, ND, P, R1. reflexivity.
Qed.

Theorem load_done: exists n, ce (st n) = true /\ (forall j, (j < n)%nat -> ce (st j) = false) /\ linv (st n).
Proof.
  destruct (serve_all (S (todo none 0 (v_reqs v0))) none 0 ltac:(lia)) as (n & _ & L & C & N).
  - apply linv_start. exact X0.
  - split; [apply (re_fsm _ REST) | apply (re_done _ REST)].
  - exists n. split; [exact C|]. split; [|exact L]. intros j B. apply N. lia.
Qed.

End PROGRESS.
End LOAD.

(** ** A store *)

Section STORE.

Variable s0: sys.
Let v0 := view (s_u s0).
Let m0 := s_m s0.
Hypothesis REST: rest s0.
Hypothesis STORE: posted s0 = true.
(** The unit has stopped at a store: its chunk, source, and next node. *)
Variable node: positive.
Variables (ch: memory_chunk) (src next: positive).
Hypothesis AT: List.find (fun p => Z.eqb (Zpos (fst p)) (v_pc v0)) stores = Some (node, (ch, src, next)).
Let a := v_ret v0.
Let x := v_x v0 src.
Let n := size_chunk ch.
Hypothesis ADDR: 0 <= a.
Hypothesis ROOM: a + n <= 2 ^ 64.
(** The CPU waits for the status. *)
Hypothesis WAIT0: c_waiting (s_c s0) = true.
Hypothesis IDX0: c_idx (s_c s0) = 1.

(** The unit after the first write of its port, of the next node to [pc]. *)
Definition pc_written (u: U) : Prop :=
  exists u1 r xt, idles (s_u s0) u1 /\ r = 1 /\ u = ucyc (w_write (kreg_index KRpc) r) (Zpos next) xt u1.
(** And after the second, of RESUME to [cmd]. *)
Definition resumed (u: U) : Prop :=
  exists u2 r xt, pc_written u2 /\ r = 1 /\ u = ucyc (w_write (kreg_index KRcmd) r) cmd_resume xt u2.

Definition first_half : Z -> Z := wr_word m0 (w_word a false) (w_wdata a x false) (w_wstrb a n false).

Record sinv (s: sys) : Prop := {
  si_u: r_fsm (s_r s) <> RESUME -> idles (s_u s0) (s_u s);
  si_busy: r_fsm (s_r s) <> RESUME -> r_busy (s_r s) = r_busy (s_r s0);
  si_ix: ix (c_idx (s_c s));
  si_lat: forall k, r_lat (s_r s) k = 0;
  si_wait: c_waiting (s_c s) = true /\ c_idx (s_c s) = 1;
  si_r: r_arv (s_r s) = false /\ sl_rd (s_b s) = None;
  si_fsm:
    match r_fsm (s_r s) with
    | IDLE => r_done (s_r s) = none /\ r_awv (s_r s) = false /\ r_wv (s_r s) = false /\ sl_aw (s_b s) = None /\ sl_w (s_b s) = None /\ s_m s = m0
    | READ => False
    | WRITE =>
        r_addr (s_r s) = a /\ r_wdat (s_r s) = x /\ r_size (s_r s) = n /\
        (r_awv (s_r s) = true /\ sl_aw (s_b s) = None \/
         r_awv (s_r s) = false /\ sl_aw (s_b s) = Some (w_word a (r_second (s_r s)))) /\
        (r_wv (s_r s) = true /\ sl_w (s_b s) = None \/
         r_wv (s_r s) = false /\ sl_w (s_b s) = Some (w_wdata a x (r_second (s_r s)), w_wstrb a n (r_second (s_r s)))) /\
        s_m s = (if r_second (s_r s) then first_half else m0) /\ (r_second (s_r s) = true -> w_two a n = true)
    | NEXT => r_awv (s_r s) = false /\ r_wv (s_r s) = false /\ sl_aw (s_b s) = None /\ sl_w (s_b s) = None /\ s_m s = flat_write m0 a n x
    | RESUME => r_awv (s_r s) = false /\ r_wv (s_r s) = false /\ sl_aw (s_b s) = None /\ sl_w (s_b s) = None /\ s_m s = flat_write m0 a n x /\
                pc_written (s_u s)
    end
}.

(** The store has been made, and the unit resumed. *)
Definition stored (s: sys) : Prop :=
  rest s /\ posted s = false /\ s_m s = flat_write m0 a n x /\ resumed (s_u s) /\
  c_waiting (s_c s) = negb reread /\ c_reading (s_c s) = reread /\ c_idx (s_c s) = 1.

Lemma sinv_start: ix (c_idx (s_c s0)) -> sinv s0.
Proof.
  intros X. destruct REST. constructor; auto.
  - intros _. apply idles_0.
  - rewrite re_bus0. auto.
  - rewrite re_fsm0, re_bus0. auto 10.
Qed.

Lemma sinv_view s: sinv s -> r_fsm (s_r s) <> RESUME -> view (s_u s) = v0 /\ posted s = true.
Proof.
  intros L F. assert (V: view (s_u s) = v0) by (apply idles_view; apply si_u; auto). split; [exact V|].
  unfold posted. rewrite V, (si_busy s L F). exact STORE.
Qed.

(** The clock enable is off all the time. *)
Lemma sinv_ce s: sinv s -> ce s = false.
Proof.
  intros L. destruct (state_eq (r_fsm (s_r s)) IDLE) as [F|F]; [|apply ce_not_idle; exact F].
  destruct (sinv_view s L) as [_ P]; [congruence|]. unfold ce. rewrite P, andb_false_r. reflexivity.
Qed.

(** Nor is the CPU answered. *)
Lemma sinv_latch s: sinv s -> latch s = reread && isst (r_fsm (s_r s)) RESUME.
Proof.
  intros L. destruct (si_wait s L) as [W X]. unfold latch, stopped. rewrite W, X. cbn [Z.eqb Pos.eqb negb orb andb].
  destruct (state_eq (r_fsm (s_r s)) IDLE) as [F|F].
  - destruct (sinv_view s L) as [_ P]; [congruence|]. rewrite P, F. cbn. rewrite !andb_false_r. reflexivity.
  - assert (E: isst (r_fsm (s_r s)) IDLE = false) by (unfold isst; destruct (state_eq _ _); congruence).
    rewrite E, !andb_false_r. reflexivity.
Qed.

Lemma size_chunk_ok: size_ok n.
Proof. unfold n, size_ok. destruct ch; cbn; auto. Qed.

Lemma port_word i s: ix (c_idx (s_c s)) -> ce s = false -> we i s = true -> w_ctl i s = w_write (widx i s) (c_idx (s_c s)).
Proof. intros X C W. unfold w_ctl, w_write. rewrite C, W. cbn [andb b2z]. ring. Qed.

Lemma sinv_step i s: sinv s -> in_ok i -> i_wr i = false -> r_fsm (s_r s) <> RESUME -> sinv (step i s).
Proof.
  intros L I NW NR. destruct (sinv_view s L NR) as [V P]. pose proof (sinv_ce s L) as C.
  pose proof (sinv_latch s L) as LA.
  destruct L as [LU LB LX LL [Y1 Y2] [R1 R2] LF]. specialize (LU NR). specialize (LB NR).
  pose proof (idx_next i s I LX) as X'.
  assert (LA': latch s = false).
  { rewrite LA. destruct (isst (r_fsm (s_r s)) RESUME) eqn:E; [|apply andb_false_r]. unfold isst in E. destruct (state_eq _ _); [contradiction | discriminate]. }
  assert (WT: c_waiting (s_c (step i s)) = true /\ c_idx (s_c (step i s)) = 1).
  { destruct (waits_on i s Y1 LA') as (Z1 & _ & Z2). rewrite Z1, Z2. auto. }
  assert (RV: rvalid i s = false) by (unfold rvalid; rewrite R2, andb_false_r; reflexivity).
  assert (R': sl_rd (s_b (step i s)) = None) by (cbn; unfold rdone; rewrite R1, RV; exact R2).
  assert (SC: st_case (view (s_u s)) = (x, n, Zpos next)) by (unfold st_case; rewrite V, AT; reflexivity).
  destruct (r_fsm (s_r s)) eqn:F; try contradiction; try congruence.
  - (* IDLE *)
    destruct LF as (D & W1 & W2 & W3 & W4 & M).
    assert (WE: we i s = false) by (unfold we, wr; rewrite NW, F; reflexivity).
    pose proof (idle_step i s _ I LX C WE LU) as U'.
    assert (BD: bdone i s = false) by (unfold bdone; rewrite F, andb_false_r; reflexivity).
    assert (RN: regs_next i s = mkregs WRITE (r_done (s_r s)) (r_lat (s_r s)) (r_busy (s_r s)) (r_cur (s_r s)) a x n false (r_low (s_r s)) (r_arv (s_r s)) true true).
    { unfold regs_next, wr. rewrite F, NW, P, SC, V. reflexivity. }
    constructor; auto; cbn [step s_r]; rewrite RN; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; auto.
    cbn. rewrite W1, W2, W3, W4, BD. unfold mem_next. rewrite BD. repeat (split; [solve [auto]|]). discriminate.
  - (* WRITE *)
    destruct LF as (A & D & SZ & AW & DW & M & TW).
    assert (WE: we i s = false) by (unfold we, wr; rewrite NW, F; reflexivity).
    pose proof (idle_step i s _ I LX C WE LU) as U'.
    assert (BD: bdone i s = bvalid i s) by (unfold bdone; rewrite F, andb_true_r; reflexivity).
    destruct (bvalid i s) eqn:BV.
    + (* the bus has done it *)
      unfold bvalid in BV. rewrite !andb_true_iff in BV. destruct BV as [[BG B1] B2].
      destruct AW as [[_ E]|[AV AW]]; [rewrite E in B1; discriminate|].
      destruct DW as [[_ E]|[DV DW]]; [rewrite E in B2; discriminate|].
      assert (B': sl_aw (s_b (step i s)) = None /\ sl_w (s_b (step i s)) = None) by (cbn; rewrite AV, DV, BD; auto).
      assert (M': s_m (step i s) = wr_word (s_m s) (w_word a (r_second (s_r s))) (w_wdata a x (r_second (s_r s))) (w_wstrb a n (r_second (s_r s)))).
      { cbn. unfold mem_next. rewrite BD, AW, DW. reflexivity. }
      assert (BV: bvalid i s = true) by (unfold bvalid; rewrite BG, AW, DW; reflexivity).
      destruct B' as [B3 B4]. destruct (again s) eqn:G.
      * assert (RN: regs_next i s = mkregs WRITE (r_done (s_r s)) (r_lat (s_r s)) (r_busy (s_r s)) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) true (r_low (s_r s)) (r_arv (s_r s)) true true).
        { unfold regs_next. rewrite F, BV, G. reflexivity. }
        unfold again in G. apply andb_prop in G. destruct G as [G1 G2]. apply negb_true_iff in G2. rewrite A, SZ in G1. rewrite G2 in *.
        constructor; auto; cbn [step s_r]; rewrite RN; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; auto.
        repeat (split; [solve [auto]|]). split; [|auto]. change (mem_next i s) with (s_m (step i s)). rewrite M', M. reflexivity.
      * assert (RN: regs_next i s = mkregs NEXT (r_done (s_r s)) (r_lat (s_r s)) (r_busy (s_r s)) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) (r_second (s_r s)) (r_low (s_r s)) (r_arv (s_r s))
                      (if i_awready i then false else r_awv (s_r s)) (if i_wready i then false else r_wv (s_r s))).
        { unfold regs_next. rewrite F, BV, G. reflexivity. }
        assert (M2: s_m (step i s) = flat_write m0 a n x).
        { rewrite M', M. destruct (r_second (s_r s)) eqn:SD.
          - apply stored_two; auto. apply size_chunk_ok.
          - unfold again in G. rewrite SD, A, SZ, andb_true_r in G. apply stored_one; auto. apply size_chunk_ok. }
        constructor; auto; cbn [step s_r]; rewrite RN; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; auto.
        rewrite AV, DV. destruct (i_awready i), (i_wready i); auto.
    + assert (RN: regs_next i s = mkregs WRITE (r_done (s_r s)) (r_lat (s_r s)) (r_busy (s_r s)) (r_cur (s_r s)) (r_addr (s_r s)) (r_wdat (s_r s)) (r_size (s_r s)) (r_second (s_r s)) (r_low (s_r s)) (r_arv (s_r s))
                    (if i_awready i then false else r_awv (s_r s)) (if i_wready i then false else r_wv (s_r s))).
      { unfold regs_next. rewrite F, BV. reflexivity. }
      constructor; auto; cbn [step s_r]; rewrite RN; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; auto.
      split; [exact A|]. split; [exact D|]. split; [exact SZ|]. cbn [step s_b slave_next sl_aw sl_w s_m]. unfold mem_next, word. rewrite BD, A, D, SZ.
      split; [|split; [|split; [exact M | exact TW]]].
      * destruct AW as [[E1 E2]|[E1 E2]]; rewrite E1, E2; destruct (i_awready i); cbn [andb]; auto.
      * destruct DW as [[E1 E2]|[E1 E2]]; rewrite E1, E2; destruct (i_wready i); cbn [andb]; auto.
  - (* NEXT *)
    destruct LF as (W1 & W2 & W3 & W4 & M).
    assert (WE: we i s = true) by (unfold we; rewrite F; cbn; rewrite orb_true_r; reflexivity).
    assert (BD: bdone i s = false) by (unfold bdone; rewrite F, andb_false_r; reflexivity).
    constructor; auto; cbn [step s_r]; unfold regs_next; rewrite F; cbn; auto; try congruence.
    rewrite W1, W2, W3, W4, BD. unfold mem_next. rewrite BD. repeat (split; [solve [auto]|]).
    exists (s_u s), (c_idx (s_c s)), (given s). split; [exact LU|]. split; [exact Y2|].
    rewrite (port_word i s LX C WE). unfold widx, w_dat. rewrite F, SC. reflexivity.
Qed.

Lemma sinv_last i s: sinv s -> in_ok i -> i_wr i = false -> r_fsm (s_r s) = RESUME -> stored (step i s).
Proof.
  intros L I NW F. pose proof (sinv_ce s L) as C. pose proof (sinv_latch s L) as LA. destruct L as [_ _ LX LL [Y1 Y2] [R1 R2] LF]. rewrite F in LF, LA. cbn in LA. rewrite andb_true_r in LA.
  destruct LF as (W1 & W2 & W3 & W4 & M & PC).
  assert (WE: we i s = true) by (unfold we; rewrite F; cbn; rewrite !orb_true_r; reflexivity).
  assert (BD: bdone i s = false) by (unfold bdone; rewrite F, andb_false_r; reflexivity).
  assert (RD: rdone i s = false) by (unfold rdone; rewrite F, andb_false_r; reflexivity).
  split; [|split; [|split; [|split]]].
  - constructor; cbn [step s_r]; unfold regs_next; try rewrite F; auto.
    + cbn. unfold slave_next. rewrite R1, R2, W1, W2, W3, W4, BD, RD. reflexivity.
  - unfold posted. cbn [step s_r]. unfold regs_next. rewrite F. reflexivity.
  - cbn. unfold mem_next. rewrite BD. exact M.
  - exists (s_u s), (c_idx (s_c s)), (given s). split; [exact PC|]. split; [exact Y2|]. cbn [step s_u].
    rewrite (port_word i s LX C WE). unfold widx, w_dat. rewrite F. reflexivity.
  - cbn [step s_c cregs_next c_waiting c_reading c_idx]. unfold accept. rewrite Y1, LA, andb_false_r. destruct reread; auto.
Qed.

(** *** Every run up to the end of the store *)

Theorem store_sound inp t:
  (forall j, in_ok (inp j)) -> (forall j, i_wr (inp j) = false) -> ix (c_idx (s_c s0)) ->
  sinv (steps inp s0 t) \/ exists t', (t' <= t)%nat /\ stored (steps inp s0 t') /\ (forall j, (j < t')%nat -> ce (steps inp s0 j) = false).
Proof.
  intros I NW X.
  assert (G: (forall j, (j <= t)%nat -> sinv (steps inp s0 j)) \/ exists t', (t' <= t)%nat /\ stored (steps inp s0 t') /\ (forall j, (j < t')%nat -> ce (steps inp s0 j) = false)).
  { induction t as [|t [IH|(t' & LE & Q)]].
    - left. intros j J. replace j with O by lia. apply sinv_start. exact X.
    - destruct (state_eq (r_fsm (s_r (steps inp s0 t))) RESUME) as [F|F].
      + right. exists (S t). split; [lia|]. split; [apply sinv_last; auto|]. intros j J. apply sinv_ce. apply IH. lia.
      + left. intros j J. destruct (Nat.eq_dec j (S t)) as [->|]; [|apply IH; lia]. apply sinv_step; auto.
    - right. exists t'. split; [lia | exact Q]. }
  destruct G as [G|G]; [left; apply G; lia | right; exact G].
Qed.

(** *** It gets there *)

Section PROGRESS.

Variable inp: nat -> inputs.
Notation st := (steps inp s0).
Hypothesis OKS: forall t, in_ok (inp t).
Hypothesis NW: forall t, i_wr (inp t) = false.
Hypothesis X0: ix (c_idx (s_c s0)).
(** The bus accepts the address and the data, and answers. *)
Hypothesis ACA: often (fun t => i_awready (inp t) = true).
Hypothesis ACD: often (fun t => i_wready (inp t) = true).
Hypothesis ANS: often (fun t => i_bgo (inp t) = true).

Definition writing (sc: bool) (s: sys) : Prop := r_fsm (s_r s) = WRITE /\ r_second (s_r s) = sc.

Ltac noce := let s := fresh in intros s ? _; apply sinv_ce; assumption.

Lemma write_addr sc t: sinv (st t) -> writing sc (st t) ->
  exists t', (t <= t')%nat /\ sinv (st t') /\ writing sc (st t') /\ r_awv (s_r (st t')) = false.
Proof.
  intros L W. destruct (r_awv (s_r (st t))) eqn:AV; [|exists t; auto].
  destruct (until inp s0 i_awready sinv (fun s => writing sc s /\ r_awv (s_r s) = true) (fun s => writing sc s /\ r_awv (s_r s) = false) ACA) with (t := t)
    as (t' & T & L' & [W' AV'] & _); auto.
  - noce.
  - clear t L W AV. intros t s L [[F SC] AV]. split; [apply sinv_step; auto; congruence|].
    pose proof (si_fsm s L) as LF. rewrite F in LF. destruct LF as (_ & _ & _ & [[_ E]|[E _]] & _); [|congruence].
    assert (BV: bvalid (inp t) s = false) by (unfold bvalid; rewrite E, andb_false_r; reflexivity).
    unfold writing. cbn [step s_r]. unfold regs_next. rewrite F, BV. destruct (i_awready (inp t)); auto.
  - exists t'. split; [lia | auto].
Qed.

Lemma write_data sc t: sinv (st t) -> writing sc (st t) -> r_awv (s_r (st t)) = false ->
  exists t', (t <= t')%nat /\ sinv (st t') /\ writing sc (st t') /\ r_awv (s_r (st t')) = false /\ r_wv (s_r (st t')) = false.
Proof.
  intros L W AV. destruct (r_wv (s_r (st t))) eqn:DV; [|exists t; auto].
  destruct (until inp s0 i_wready sinv (fun s => writing sc s /\ r_awv (s_r s) = false /\ r_wv (s_r s) = true)
              (fun s => writing sc s /\ r_awv (s_r s) = false /\ r_wv (s_r s) = false) ACD) with (t := t)
    as (t' & T & L' & Q & _); auto.
  - noce.
  - clear t L W AV DV. intros t s L ([F SC] & AV & DV). split; [apply sinv_step; auto; congruence|].
    pose proof (si_fsm s L) as LF. rewrite F in LF. destruct LF as (_ & _ & _ & _ & [[_ E]|[E _]] & _); [|congruence].
    assert (BV: bvalid (inp t) s = false) by (unfold bvalid; rewrite E, andb_false_r; reflexivity).
    unfold writing. cbn [step s_r]. unfold regs_next. rewrite F, BV. cbn [r_fsm r_second r_awv r_wv]. rewrite AV.
    destruct (i_wready (inp t)), (i_awready (inp t)); auto.
  - exists t'. split; [lia | tauto].
Qed.

Lemma write_answer sc t: sinv (st t) -> writing sc (st t) ->
  exists t', (t <= t')%nat /\ sinv (st t') /\ (sc = false /\ writing true (st t') \/ r_fsm (s_r (st t')) = NEXT).
Proof.
  intros L W. destruct (write_addr sc t L W) as (t1 & T1 & L1 & W1 & A1). destruct (write_data sc t1 L1 W1 A1) as (t2 & T2 & L2 & W2 & A2 & D2).
  destruct (until inp s0 i_bgo sinv (fun s => writing sc s /\ r_awv (s_r s) = false /\ r_wv (s_r s) = false)
              (fun s => sc = false /\ writing true s \/ r_fsm (s_r s) = NEXT) ANS) with (t := t2)
    as (t' & T & L' & Q & _); auto.
  - noce.
  - clear - OKS NW AT ADDR ROOM STORE idle_view. intros t s L ([F SC] & AV & DV). split; [apply sinv_step; auto; congruence|].
    pose proof (si_fsm s L) as LF. rewrite F in LF. destruct LF as (_ & _ & _ & [[E _]|[_ E]] & [[E' _]|[_ E']] & _); try congruence.
    assert (BV: bvalid (inp t) s = i_bgo (inp t)) by (unfold bvalid; rewrite E, E', !andb_true_r; reflexivity).
    unfold writing. cbn [step s_r]. unfold regs_next. rewrite F, BV. destruct (i_bgo (inp t)).
    + destruct (again s) eqn:G; [left | right; reflexivity]. unfold again in G. rewrite SC in G.
      destruct sc; [rewrite andb_false_r in G; discriminate | auto].
    + cbn. rewrite AV, DV. destruct (i_wready (inp t)), (i_awready (inp t)); auto.
  - exists t'. split; [lia | auto].
Qed.

Theorem store_done: exists t, stored (st t) /\ (forall j, (j < t)%nat -> ce (st j) = false).
Proof.
  assert (N: exists t, sinv (st t) /\ r_fsm (s_r (st t)) = NEXT).
  { pose proof (sinv_start X0) as L0. pose proof (re_fsm _ REST) as F0.
    assert (L1: sinv (st 1)) by (apply (sinv_step (inp 0) (st 0)); auto; cbn; congruence).
    assert (W1: writing false (st 1)).
    { unfold writing. cbn [steps step s_r]. unfold regs_next, wr. rewrite F0, NW, STORE. auto. }
    destruct (write_answer false 1 L1 W1) as (t1 & T1 & L2 & [[_ W2]|F2]); [|eauto].
    destruct (write_answer true t1 L2 W2) as (t2 & T2 & L3 & [[X _]|F3]); [discriminate | eauto]. }
  destruct N as (t & L & F).
  assert (L1: sinv (st (S t))) by (apply (sinv_step (inp t) (st t)); auto; congruence).
  assert (F1: r_fsm (s_r (st (S t))) = RESUME) by (cbn [steps step s_r]; unfold regs_next; rewrite F; reflexivity).
  assert (Q: stored (st (S (S t)))) by exact (sinv_last (inp (S t)) _ L1 (OKS _) (NW _) F1).
  destruct (store_sound inp (S (S t)) OKS NW X0) as [L2|(t' & _ & Q' & C)]; [|eauto].
  (* [sinv] and [stored] exclude each other: the unit has no store any more *)
  exfalso. destruct Q as ([F2 _ _ _ _ _ _] & P & _). destruct (sinv_view _ L2) as [_ P']; [rewrite F2; discriminate | congruence].
Qed.

End PROGRESS.
End STORE.

End MACHINE.
