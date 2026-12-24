(** * Ursa Major: the adapter's state machine does not wait for ever

    [UrsaAdapterFsm.load_done] and [store_done] are about one clock cycle of
    the unit and one store, from a state at rest.  Here is what a proof
    about whole runs needs: a number that goes down in every cycle of a
    wrapper whose read of the status waits ([cycle_down]), but for those in
    which it wants something of the memory's bus and does not get it.  First
    goes [held], the cycles that the read may still wait; then [rank], what
    is left to do of the loads of this cycle or of the store.

    [fresh_cycle]: a read of the status is not answered with BUSY before the
    unit has had a clock cycle. *)

Require Import Coqlib Axioms AST Integers Values Memory.
Require Import KIR RTLtoKIRproof UrsaCircuit UrsaBusNet UrsaAdapter UrsaFlat UrsaAdapterData UrsaAdapterFsm.

Local Open Scope Z_scope.

(** ** What a wrapper wants of the memory's bus *)

Inductive want : Type :=
  | ReadTaken | ReadAnswer                      (**r that it accepts a read; that it answers it *)
  | AddrTaken | DataTaken | WriteAnswer.        (**r that it accepts the address, the data of a write; that it has done it *)

Definition wants (r: regs) : option want :=
  match r_fsm r with
  | READ => Some (if r_arv r then ReadTaken else ReadAnswer)
  | WRITE => Some (if r_awv r then AddrTaken else if r_wv r then DataTaken else WriteAnswer)
  | _ => None
  end.

Lemma wants_busy r c: wants r = Some c -> r_fsm r <> IDLE.
Proof. unfold wants. destruct (r_fsm r); discriminate. Qed.

(** The bus does it in this cycle. *)
Definition gives (c: want) (i: inputs) : bool :=
  match c with
  | ReadTaken => i_arready i | ReadAnswer => i_rgo i
  | AddrTaken => i_awready i | DataTaken => i_wready i | WriteAnswer => i_bgo i
  end.

Definition lt2 (x y: nat * nat) : Prop := (fst x < fst y)%nat \/ (fst x = fst y /\ (snd x < snd y)%nat).

Lemma lt2_ind (P: nat * nat -> Prop): (forall x, (forall y, lt2 y x -> P y) -> P x) -> forall x, P x.
Proof.
  intros H [a b]. revert b. induction a as [a IA] using lt_wf_ind. intros b. induction b as [b IB] using lt_wf_ind.
  apply H. intros [c d] [L|[E L]]; cbn [fst snd] in *; [exact (IA _ L d) | subst c; exact (IB _ L)].
Qed.

Section LIVE.

Variable U: Type.
Variable ucyc: Z -> Z -> (Z -> Z -> Z -> Z) -> U -> U.
Variable view: U -> uview.
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.
Hypothesis idle_view: forall w z xt u, c_ce w = 0 -> c_we w = 0 -> view (ucyc w z xt u) = view u.
Notation sys := (sys U).
Notation step := (step U ucyc view stores hold true).
Notation ce := (ce U view true).
Notation latch := (latch U view true).
Notation posted := (posted U view).
Notation partial := (partial U view).

(** The channels of the bus have what the machine's registers say. *)
Definition wired (s: sys) : Prop :=
  match r_fsm (s_r _ s) with
  | READ => r_arv (s_r _ s) = true /\ sl_rd (s_b _ s) = None \/ r_arv (s_r _ s) = false /\ isS (sl_rd (s_b _ s)) = true
  | WRITE => (r_awv (s_r _ s) = true /\ sl_aw (s_b _ s) = None \/ r_awv (s_r _ s) = false /\ isS (sl_aw (s_b _ s)) = true) /\
             (r_wv (s_r _ s) = true /\ sl_w (s_b _ s) = None \/ r_wv (s_r _ s) = false /\ isS (sl_w (s_b _ s)) = true)
  | _ => True
  end.

Definition b2n (b: bool) : nat := if b then 1%nat else 0%nat.

(** What is left to do until the CPU can be answered, once it has waited
    long enough. *)
Definition rank (s: sys) : nat :=
  let r := s_r _ s in let l := v_reqs (view (s_u _ s)) in
  match r_fsm r with
  | RESUME => 0
  | NEXT => 1
  | WRITE => (if r_second r then 2 else 5) + b2n (r_awv r) + b2n (r_wv r)
  | IDLE => if posted s then 8 else if partial s then 10 + 6 * todo (r_done r) 0 l else 9
  | READ => 10 + 6 * todo (upd (r_done r) (r_cur r) true) 0 l + (if r_second r then 0 else 2) + (if r_arv r then 2 else 1)
  end%nat.
Definition measure (s: sys) : nat * nat := (Z.to_nat (c_held (s_c _ s)), rank s).

Lemma view_same i s: in_ok i -> ix (c_idx (s_c _ s)) -> ce s = false -> we U i s = false -> view (s_u _ (step i s)) = view (s_u _ s).
Proof.
  intros I X C W. cbn [UrsaAdapterFsm.step s_u]. destruct (w_ctl_fields U view true i s I X) as (F1 & F2 & _). rewrite W in F2. rewrite C in F1.
  apply idle_view; assumption.
Qed.

(** Where the status waits and is not answered, the unit works, and some
    loads of its cycle are answered, or the read has not waited for long. *)
Lemma not_latched s: latch s = false -> c_waiting (s_c _ s) = true -> r_fsm (s_r _ s) = IDLE -> posted s = false ->
  run U view true s = true /\ (c_held (s_c _ s) = 0 -> partial s = true).
Proof.
  intros LA W F P. unfold run. rewrite W, LA. unfold UrsaAdapterFsm.latch in LA. rewrite W, F, P in LA. cbn [negb andb isst state_eq] in LA. rewrite ?andb_true_r in LA.
  apply orb_false_elim in LA as [LA _]. apply orb_false_elim in LA as [LA H]. apply orb_false_elim in LA as [X _]. apply negb_false_iff in X. rewrite X. split; [reflexivity|].
  intros H0. rewrite H0 in H. cbn in H. apply negb_false_iff in H. exact H.
Qed.

(** The unit has stopped at a store: no answer in this cycle. *)
Lemma posted_cycle i s: c_waiting (s_c _ s) = true -> c_idx (s_c _ s) = 1 -> r_fsm (s_r _ s) = IDLE -> posted s = true -> i_wr i = false ->
  c_reading (s_c _ (step i s)) = false /\ r_fsm (s_r _ (step i s)) = WRITE.
Proof.
  intros W X F P NW. cbn [UrsaAdapterFsm.step s_c s_r cregs_next c_reading]. split.
  - unfold UrsaAdapterFsm.latch, stopped. rewrite W, X, F, P. cbn. rewrite !andb_false_r. reflexivity.
  - unfold regs_next, wr. rewrite F, NW, P. reflexivity.
Qed.

(** While it is made, the machine is at rest again only when the CPU has its
    answer. *)
Lemma store_cycle_busy i s0 s ch src nx: posted s0 = true -> sinv U ucyc view s0 ch src nx s -> r_fsm (s_r _ s) <> IDLE ->
  c_waiting (s_c _ (step i s)) = true -> r_fsm (s_r _ (step i s)) <> IDLE.
Proof.
  intros P SI NI W' F'. pose proof (sinv_latch U ucyc view true idle_view s0 P ch src nx s SI) as LA. pose proof (si_fsm _ _ _ _ _ _ _ _ SI) as LF. pose proof (proj1 (si_wait _ _ _ _ _ _ _ _ SI)) as WA.
  cbn [UrsaAdapterFsm.step s_c s_r cregs_next c_waiting] in *. unfold regs_next in F'. unfold accept in W'. rewrite WA, andb_false_r, LA in W'.
  destruct (r_fsm (s_r _ s)) eqn:F; try contradiction; [destruct (bvalid _ i s), (again _ s); discriminate | discriminate | discriminate].
Qed.

Lemma held_next i s: 0 < hold -> (c_waiting (s_c _ s) = true -> 0 <= c_held (s_c _ s)) -> c_waiting (s_c _ (step i s)) = true -> 0 <= c_held (s_c _ (step i s)).
Proof.
  intros H W. cbn [UrsaAdapterFsm.step s_c cregs_next c_waiting c_held]. destruct (accept _ _ _); [lia|]. destruct (latch s); [discriminate|]. intros W0. specialize (W W0).
  destruct (Z.eqb_spec (c_held (s_c _ s)) 0); lia.
Qed.

(** A read of the CPU is accepted at once. *)
Lemma taken i s: i_ar i = true -> c_waiting (s_c _ s) = false -> c_reading (s_c _ s) = false -> c_waiting (s_c _ (step i s)) = true.
Proof. intros A W R. cbn [UrsaAdapterFsm.step s_c cregs_next c_waiting]. unfold accept. rewrite A, W, R. reflexivity. Qed.

Lemma no_partial u r c b m: r_done r = none -> UrsaAdapterFsm.partial U view (mksys U u r c b m) = false.
Proof.
  intros D. unfold UrsaAdapterFsm.partial. cbn [s_r s_u]. rewrite D. unfold none.
  induction (seq 0 (length (v_reqs (view u)))) as [|x l IH]; [reflexivity | exact IH].
Qed.

Lemma rank_rest s: r_fsm (s_r _ s) = IDLE -> partial s = false -> (rank s <= 9)%nat.
Proof. intros F P. unfold rank. rewrite F, P. destruct (posted s); lia. Qed.

Lemma rank_idle s: r_fsm (s_r _ s) = IDLE -> (rank s <= 10 + 6 * todo (r_done (s_r _ s)) 0 (v_reqs (view (s_u _ s))))%nat.
Proof. intros F. unfold rank. rewrite F. destruct (posted s), (partial s); lia. Qed.

Lemma rank_cycle i s: wired s -> in_ok i -> ix (c_idx (s_c _ s)) -> i_wr i = false ->
  c_waiting (s_c _ s) = true -> latch s = false -> c_held (s_c _ s) = 0 ->
  (rank (step i s) < rank s)%nat \/
  (rank (step i s) = rank s /\ exists c, wants (s_r _ s) = Some c /\ wants (s_r _ (step i s)) = Some c /\ gives c i = false).
Proof.
  intros WI I X NW W LA H0. unfold wired in WI.
  destruct (r_fsm (s_r _ s)) eqn:F.
  - (* IDLE *)
    left. assert (WR: wr U i s = false) by (unfold wr; rewrite NW; reflexivity).
    destruct (posted s) eqn:P.
    + unfold rank at 2. rewrite F, P. unfold rank. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, WR, P. cbn. lia.
    + destruct (not_latched s LA W F P) as [RU PA]. specialize (PA H0).
      unfold rank at 2. rewrite F, P, PA.
      destruct (needed U view s) as [[[k n] a]|] eqn:ND.
      * assert (C: ce s = false) by (unfold UrsaAdapterFsm.ce; rewrite ND, !andb_false_r; reflexivity).
        assert (WE: we U i s = false) by (unfold we; rewrite WR, F; reflexivity).
        unfold rank. rewrite (view_same i s I X C WE). cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, WR, P, RU, ND. cbn [r_fsm r_done r_cur r_second r_arv].
        unfold needed in ND. pose proof (todo_lt _ _ _ _ _ _ ND). lia.
      * assert (RN: regs_next U view stores true i s = mkregs IDLE none cleared (Z.eqb (v_status (view (s_u _ s))) 1) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) (r_arv (s_r _ s)) (r_awv (s_r _ s)) (r_wv (s_r _ s)))
          by (unfold regs_next; rewrite F, WR, P, RU, ND; reflexivity).
        assert (PN: partial (step i s) = false) by (apply no_partial; rewrite RN; reflexivity).
        pose proof (rank_rest (step i s) ltac:(cbn [UrsaAdapterFsm.step s_r]; rewrite RN; reflexivity) PN). lia.
  - (* READ *)
    assert (C: ce s = false) by (apply ce_not_idle; congruence).
    assert (WE: we U i s = false) by (unfold we, wr; rewrite F, NW; reflexivity).
    pose proof (view_same i s I X C WE) as V.
    assert (IDL: forall r', r_fsm r' = IDLE -> regs_next U view stores true i s = r' -> r_done r' = upd (r_done (s_r _ s)) (r_cur (s_r _ s)) true ->
              (rank (step i s) <= 10 + 6 * todo (upd (r_done (s_r _ s)) (r_cur (s_r _ s)) true) 0 (v_reqs (view (s_u _ s))))%nat).
    { intros r' F' RN D. pose proof (rank_idle (step i s)) as R. change (s_r _ (step i s)) with (regs_next U view stores true i s) in R. rewrite V, RN, D in R. exact (R F'). }
    assert (RV: rvalid U i s = i_rgo i && isS (sl_rd (s_b _ s))) by reflexivity.
    unfold rank at 2 4. rewrite F. destruct WI as [[A B]|[A B]]; rewrite A; rewrite B in RV; cbn [isS] in RV; rewrite ?andb_false_r, ?andb_true_r in RV.
    + unfold wants at 1. rewrite F, A. unfold rank, wants. rewrite V. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV, A. cbn [r_fsm r_done r_cur r_second r_arv].
      destruct (i_arready i) eqn:G; [left; destruct (r_second _); lia | right; split; [reflexivity | exists ReadTaken; auto]].
    + destruct (i_rgo i) eqn:G.
      * left. destruct (again U s) eqn:AG.
        -- assert (SC: r_second (s_r _ s) = false) by (unfold again in AG; apply andb_prop in AG as [_ SC]; apply negb_true_iff in SC; exact SC).
           unfold rank. rewrite V. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV, AG, SC. cbn [r_fsm r_done r_cur r_second r_arv]. lia.
        -- eapply Nat.le_lt_trans; [eapply IDL; [| unfold regs_next; rewrite F, RV, AG; reflexivity |]; reflexivity | destruct (r_second _); lia].
      * right. unfold wants at 1. rewrite F, A. unfold rank, wants. rewrite V. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV, A. cbn [r_fsm r_done r_cur r_second r_arv].
        replace (if i_arready i then false else false) with false by (destruct (i_arready i); reflexivity). split; [reflexivity | exists ReadAnswer; auto].
  - (* WRITE *)
    assert (BV: bvalid U i s = i_bgo i && isS (sl_aw (s_b _ s)) && isS (sl_w (s_b _ s))) by reflexivity.
    unfold rank, wants. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F.
    destruct WI as [[[A1 A2]|[A1 A2]] [[B1 B2]|[B1 B2]]]; rewrite A2, B2 in BV; cbn [isS] in BV; rewrite ?andb_false_r, ?andb_true_r in BV; rewrite BV, A1, B1; cbn [r_fsm r_second r_awv r_wv b2n].
    + destruct (i_awready i) eqn:G1, (i_wready i) eqn:G2; cbn [b2n]; try (left; destruct (r_second _); lia). right. split; [reflexivity | exists AddrTaken; auto].
    + destruct (i_awready i) eqn:G1; replace (if i_wready i then false else false) with false by (destruct (i_wready i); reflexivity); cbn [b2n]; [left; destruct (r_second _); lia|].
      right. split; [reflexivity | exists AddrTaken; auto].
    + destruct (i_wready i) eqn:G2; replace (if i_awready i then false else false) with false by (destruct (i_awready i); reflexivity); cbn [b2n]; [left; destruct (r_second _); lia|].
      right. split; [reflexivity | exists DataTaken; auto].
    + destruct (i_bgo i) eqn:G.
      * left. unfold again. destruct (r_second (s_r _ s)); cbn [negb]; [rewrite andb_false_r; cbn; lia|]. destruct (w_two _ _ && true); cbn; lia.
      * right. cbn [r_fsm r_second r_awv r_wv]. replace (if i_awready i then false else false) with false by (destruct (i_awready i); reflexivity).
        replace (if i_wready i then false else false) with false by (destruct (i_wready i); reflexivity). split; [reflexivity | exists WriteAnswer; auto].
  - left. unfold rank. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F. cbn. lia.
  - exfalso. unfold UrsaAdapterFsm.latch in LA. rewrite W, F in LA. cbn in LA. rewrite orb_true_r in LA. discriminate.
Qed.

(** A cycle in which a read goes on waiting. *)
Theorem cycle_down i s: wired s -> in_ok i -> ix (c_idx (s_c _ s)) -> i_wr i = false ->
  c_waiting (s_c _ s) = true -> latch s = false -> 0 <= c_held (s_c _ s) ->
  0 <= c_held (s_c _ (step i s)) /\
  (lt2 (measure (step i s)) (measure s) \/
   measure (step i s) = measure s /\ exists c, wants (s_r _ s) = Some c /\ wants (s_r _ (step i s)) = Some c /\ gives c i = false).
Proof.
  intros WI I X NW W LA HP.
  assert (H: c_held (s_c _ (step i s)) = if Z.eqb (c_held (s_c _ s)) 0 then c_held (s_c _ s) else c_held (s_c _ s) - 1).
  { cbn [UrsaAdapterFsm.step s_c cregs_next c_held]. unfold accept. rewrite W, andb_false_r, LA. reflexivity. }
  destruct (Z.eqb_spec (c_held (s_c _ s)) 0) as [H0|H0].
  - split; [lia|]. destruct (rank_cycle i s WI I X NW W LA H0) as [L|[E Y]]; [left; right | right]; unfold measure; rewrite H; cbn [fst snd]; [auto|].
    rewrite E. auto.
  - split; [lia|]. left. left. unfold measure. cbn [fst]. rewrite H. lia.
Qed.

(** If the bus gives what is wanted, something else is wanted then. *)
Theorem served i s c: wired s -> wants (s_r _ s) = Some c -> gives c i = true -> wants (s_r _ (step i s)) <> Some c.
Proof.
  intros WI WA G. unfold wants in WA. unfold wired in WI. cbn [UrsaAdapterFsm.step s_r]. unfold regs_next, wants.
  destruct (r_fsm (s_r _ s)) eqn:F; try discriminate.
  - assert (RV: rvalid U i s = i_rgo i && isS (sl_rd (s_b _ s))) by reflexivity.
    destruct WI as [[A B]|[A B]]; rewrite A in WA; injection WA as <-; cbn [gives] in G; rewrite B in RV; cbn [isS] in RV; rewrite ?andb_false_r, ?andb_true_r in RV; rewrite RV, G.
    + cbn. discriminate.
    + destruct (again U s); cbn; discriminate.
  - assert (BV: bvalid U i s = i_bgo i && isS (sl_aw (s_b _ s)) && isS (sl_w (s_b _ s))) by reflexivity.
    destruct WI as [[[A1 A2]|[A1 A2]] [[B1 B2]|[B1 B2]]]; rewrite A1, ?B1 in WA; injection WA as <-; cbn [gives] in G; rewrite A2, B2 in BV; cbn [isS] in BV;
      rewrite ?andb_false_r, ?andb_true_r in BV; rewrite BV, ?G, ?A1, ?B1; cbn [r_fsm r_awv r_wv].
    + destruct (i_wready i); discriminate.
    + destruct (i_wready i); discriminate.
    + destruct (i_awready i); discriminate.
    + destruct (again U s); cbn; discriminate.
Qed.

(** ** BUSY comes after a clock cycle *)

(** The read of the status can't be answered with BUSY yet: it has not
    waited, or loads are made. *)
Definition fresh (s: sys) : Prop :=
  c_idx (s_c _ s) = 1 -> at_rest (view (s_u _ s)) = false -> c_waiting (s_c _ s) = true -> r_fsm (s_r _ s) = IDLE ->
  c_held (s_c _ s) <> 0 \/ partial s = true.

(** [cur] is one of the requests. *)
Definition in_reqs (s: sys) : Prop := r_fsm (s_r _ s) = READ -> (r_cur (s_r _ s) < length (v_reqs (view (s_u _ s))))%nat.

Theorem fresh_cycle i s: in_reqs s -> in_ok i -> ix (c_idx (s_c _ s)) -> i_wr i = false -> c_waiting (s_c _ s) = true ->
  r_fsm (s_r _ s) = IDLE \/ r_fsm (s_r _ s) = READ -> posted s = false ->
  ce s = false -> fresh s ->
  fresh (step i s) /\ view (s_u _ (step i s)) = view (s_u _ s) /\ (c_idx (s_c _ s) = 1 -> at_rest (view (s_u _ s)) = false -> latch s = false).
Proof.
  intros IR I X NW W FS P C FR.
  assert (WE: we U i s = false) by (unfold we, wr; destruct FS as [->| ->]; rewrite NW; reflexivity).
  pose proof (view_same i s I X C WE) as V.
  assert (LA: c_idx (s_c _ s) = 1 -> at_rest (view (s_u _ s)) = false -> latch s = false).
  { intros IX AR. specialize (FR IX AR W). unfold UrsaAdapterFsm.latch, stopped. unfold at_rest in AR. rewrite W, IX, AR.
    destruct FS as [F|F]; rewrite F; cbn; rewrite ?andb_false_r; [|reflexivity]. rewrite orb_false_r.
    destruct (FR F) as [H|H]; [apply Z.eqb_neq in H; rewrite H; reflexivity | rewrite H; cbn; rewrite !andb_false_r; reflexivity]. }
  split; [|split; [exact V | exact LA]]. unfold fresh. rewrite V. intros X1 AR _ F'.
  assert (IX: c_idx (s_c _ s) = 1).
  { cbn [UrsaAdapterFsm.step s_c cregs_next c_idx] in X1. unfold accept in X1. rewrite W, andb_false_r in X1. exact X1. }
  specialize (LA IX AR). destruct FS as [F|F].
  - exfalso. destruct (not_latched s LA W F P) as [RU _]. unfold UrsaAdapterFsm.ce in C. rewrite F, P, RU in C. cbn in C. rewrite ?andb_true_r in C.
    cbn [UrsaAdapterFsm.step s_r] in F'. unfold regs_next, wr in F'. rewrite F, NW, P, RU in F'. cbn [andb] in F'. destruct (needed U view s) as [[[k n] a]|]; [cbn in F'; discriminate | discriminate].
  - right. unfold UrsaAdapterFsm.partial. rewrite V. apply existsb_exists. exists (r_cur (s_r _ s)). split; [apply in_seq; split; [lia | exact (IR F)]|].
    cbn [UrsaAdapterFsm.step s_r] in *. unfold regs_next in *. rewrite F in *. destruct (rvalid U i s); [|discriminate]. destruct (again U s); [discriminate|].
    cbn. unfold upd. rewrite Nat.eqb_refl. reflexivity.
Qed.

(** The read is accepted. *)
Lemma fresh_accept i s: hold <> 0 -> c_waiting (s_c _ s) = false -> fresh (step i s).
Proof.
  intros H W _ _ W' _. left. cbn [UrsaAdapterFsm.step s_c cregs_next c_waiting c_held] in *. unfold UrsaAdapterFsm.latch in *. rewrite W in *. cbn [andb] in *.
  destruct (accept U i s); [exact H | discriminate].
Qed.

End LIVE.
