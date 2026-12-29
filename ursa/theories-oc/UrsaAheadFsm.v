(** * Ursa Major: asking for the loads ahead

    The wrapper ([UrsaAdapterFsm.step]) makes the loads of a clock cycle one
    after another.  [hnext] is a machine between it and the memory's bus: it asks
    for all of them, in the same order, while the memory still works on the
    first, and gives the wrapper one answer at a time.  The memory's bus
    then has a queue of reads.

    [ahead_step]: for the wrapper this is a memory's bus like any other ([via]).
    What holds between them is one equation ([ah_words]): the words that the
    memory has taken for later, and those still to be asked for, are those that
    the wrapper is still to ask for. *)

Require Import Coqlib Axioms AST.
Require Import KIR UrsaBusNet UrsaAdapterData UrsaAdapterFsm.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The words of the loads *)

Definition before (d: nat) : nat -> bool := fun k => Nat.ltb k d.
Definition second (n a: Z) : list Z := if w_two a n then [w_word a true] else [].
Definition wordsof (n a: Z) : list Z := w_word a false :: second n a.
Fixpoint words (D: nat -> bool) (k: nat) (l: list (Z * Z)) : list Z :=
  match l with nil => nil | (c, a) :: l => (if negb (Z.eqb a 0) && negb (D k) then wordsof (c - 256) a else nil) ++ words D (S k) l end.

(** The same loads are made. *)
Definition agree (l: list (Z * Z)) (k0: nat) (D D': nat -> bool) : Prop :=
  forall k c a, nth_error l k = Some (c, a) -> a <> 0 -> D (k0 + k)%nat = D' (k0 + k)%nat.

Lemma agree_tl q l k0 D D': agree (q :: l) k0 D D' -> agree l (S k0) D D'.
Proof. intros H k c a N Z. replace (S k0 + k)%nat with (k0 + S k)%nat by lia. exact (H (S k) c a N Z). Qed.
Lemma agree_hd c a l k0 D D': agree ((c, a) :: l) k0 D D' -> negb (Z.eqb a 0) && negb (D k0) = negb (Z.eqb a 0) && negb (D' k0).
Proof. intros H. destruct (Z.eqb_spec a 0) as [|Z]; [reflexivity|]. specialize (H O c a eq_refl Z). rewrite Nat.add_0_r in H. rewrite H. reflexivity. Qed.

Lemma words_agree l: forall k0 D D', agree l k0 D D' -> words D k0 l = words D' k0 l.
Proof. induction l as [|[c a] l IH]; intros k0 D D' H; [reflexivity|]. cbn [words]. rewrite (agree_hd _ _ _ _ _ _ H), (IH _ _ _ (agree_tl _ _ _ _ _ H)). reflexivity. Qed.
Lemma first_agree l: forall k0 D D', agree l k0 D D' -> first_need D k0 l = first_need D' k0 l.
Proof. induction l as [|[c a] l IH]; intros k0 D D' H; [reflexivity|]. cbn [first_need]. rewrite (agree_hd _ _ _ _ _ _ H), (IH _ _ _ (agree_tl _ _ _ _ _ H)). reflexivity. Qed.

Lemma words_past l: forall k0 d, (d <= k0)%nat -> words (before d) k0 l = words none k0 l.
Proof. intros k0 d H. apply words_agree. intros k c a _ _. unfold before, none. apply Nat.ltb_ge. lia. Qed.

Lemma words_first l: forall k0 d k n a, first_need (before d) k0 l = Some (k, n, a) ->
  words (before d) k0 l = wordsof n a ++ words (before (S k)) k0 l /\ (d <= k)%nat /\ (k0 <= k)%nat.
Proof.
  induction l as [|[c x] l IH]; intros k0 d k n a F; [discriminate|]. cbn [first_need words] in *.
  destruct (negb (Z.eqb x 0) && negb (before d k0)) eqn:E.
  - inv F. apply andb_prop in E as [_ E]. apply negb_true_iff, Nat.ltb_ge in E. replace (before (S k) k) with true by (symmetry; apply Nat.ltb_lt; lia).
    cbn [negb]. rewrite andb_false_r. cbn [app]. rewrite (words_past l (S k) d), (words_past l (S k) (S k)) by lia. repeat split; lia.
  - destruct (IH _ _ _ _ _ F) as (W & L1 & L2). rewrite W. replace (before (S k) k0) with true by (symmetry; apply Nat.ltb_lt; lia).
    cbn [negb]. rewrite andb_false_r. repeat split; lia.
Qed.

Lemma words_none l: forall k0 D, first_need D k0 l = None -> words D k0 l = nil.
Proof. induction l as [|[c a] l IH]; intros k0 D F; [reflexivity|]. cbn [first_need words] in *. destruct (_ && _); [discriminate | exact (IH _ _ F)]. Qed.

Lemma words_all l d: (length l <= d)%nat -> words (before d) 0 l = nil.
Proof.
  intros H. enough (E: forall k0, (k0 + length l <= d)%nat -> words (before d) k0 l = nil) by (apply E; lia). clear H.
  induction l as [|[c a] l IH]; intros k0 H; [reflexivity|]. cbn [length words] in *. replace (before d k0) with true by (symmetry; apply Nat.ltb_lt; lia).
  cbn [negb]. rewrite andb_false_r. apply IH. lia.
Qed.

(** The loads before the first that is made are not made. *)
Lemma first_skip l: forall k0 d k n a, first_need (before d) k0 l = Some (k, n, a) ->
  first_need (before k) k0 l = Some (k, n, a) /\ agree l k0 (before d) (before k).
Proof.
  induction l as [|[c x] l IH]; intros k0 d k n a F; [discriminate|]. pose proof (words_first _ _ _ _ _ _ F) as (_ & L1 & L2). cbn [first_need] in *.
  destruct (negb (Z.eqb x 0) && negb (before d k0)) eqn:E.
  - inv F. apply andb_prop in E as [E0 E]. apply negb_true_iff, Nat.ltb_ge in E. unfold before at 1. rewrite (proj2 (Nat.ltb_ge k k)) by lia. rewrite E0. split; [reflexivity|].
    intros j c' a' _ _. unfold before. rewrite !(proj2 (Nat.ltb_ge _ _)) by lia. reflexivity.
  - destruct (IH _ _ _ _ _ F) as [F' A]. pose proof (words_first _ _ _ _ _ _ F) as (_ & _ & L3).
    assert (X: before k k0 = true) by (apply Nat.ltb_lt; lia). rewrite X. cbn [negb]. rewrite andb_false_r. split; [exact F'|].
    intros [|j] c' a' N Z; cbn in N.
    + inv N. rewrite Nat.add_0_r, X. apply Z.eqb_neq in Z. rewrite Z in E. apply negb_false_iff in E. exact E.
    + replace (k0 + S j)%nat with (S k0 + j)%nat by lia. exact (A j c' a' N Z).
Qed.

Lemma agree_sym l k0 D D': agree l k0 D D' -> agree l k0 D' D.
Proof. intros H k c a N Z. symmetry. exact (H k c a N Z). Qed.
Lemma agree_trans l k0 D1 D2 D3: agree l k0 D1 D2 -> agree l k0 D2 D3 -> agree l k0 D1 D3.
Proof. intros H1 H2 k c a N Z. rewrite (H1 k c a N Z). exact (H2 k c a N Z). Qed.
Lemma agree_upd l D k: agree l 0 D (before k) -> agree l 0 (upd D k true) (before (S k)).
Proof.
  intros H j c a N Z. specialize (H j c a N Z). cbn [Nat.add] in *. unfold upd. destruct (Nat.eqb_spec j k) as [->|NE].
  - symmetry. apply Nat.ltb_lt. lia.
  - rewrite H. unfold before. destruct (Nat.ltb_spec j k), (Nat.ltb_spec j (S k)); auto; lia.
Qed.
Lemma agree_none l: agree l 0 none (before 0).
Proof. intros k c a _ _. reflexivity. Qed.

(** ** The machine *)

Record hregs : Type := mkh {
  h_arv: bool; h_addr: Z; h_size: Z; h_sec: bool;    (**r what it asks for *)
  h_ak: nat;                                         (**r the loads before this one are asked for; 0: it has nothing to do *)
  h_cnt: nat                                         (**r the words taken by the memory, and not asked for by the wrapper *)
}.
Definition h0 : hregs := mkh false 0 0 false 0 0.

Section MACHINE.

Variable U: Type.
Variable ucyc: Z -> Z -> (Z -> Z -> Z -> Z) -> U -> U.
Variable view: U -> uview.
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.
Hypothesis idle_view: forall w z xt u, c_ce w = 0 -> c_we w = 0 -> view (ucyc w z xt u) = view u.
Notation sys := (sys U).
Notation step := (step U ucyc view stores hold true).
Notation ce := (ce U view true).
Notation we := (we U).
Notation posted := (posted U view).
Notation needed := (needed U view).
Notation run := (run U view true).

Section CYCLE.
Variable i: inputs.          (**r the memory's bus and the CPU *)
Variable s: sys.
Variable h: hregs.
Let l := v_reqs (view (s_u _ s)).
Let r := s_r _ s.

Definition h_take : bool := h_arv h && i_arready i.
Definition h_ready : bool := negb (Nat.eqb (h_cnt h) 0) || h_take.
Definition h_given : bool := r_arv r && h_ready.
Definition h_more : bool := h_take && (w_two (h_addr h) (h_size h) && negb (h_sec h)).
Definition h_load : bool := h_take && negb h_more || isst (r_fsm r) READ && (Nat.eqb (h_ak h) 0 && negb (h_arv h)).
Definition hword : Z := w_word (h_addr h) (h_sec h).
(** The wrapper takes an answer. *)
Definition h_open : bool := isst (r_fsm r) READ && negb (r_arv r).

(** Its bus, and the CPU's writes, which wait until the loads are done. *)
Definition via : inputs :=
  {| i_arready := h_ready; i_rgo := i_rgo i && h_open; i_awready := i_awready i; i_wready := i_wready i; i_bgo := i_bgo i;
     i_wr := i_wr i && Nat.eqb (h_ak h) 0; i_widx := i_widx i; i_wdata := i_wdata i; i_ar := i_ar i; i_aridx := i_aridx i |}.

Definition hnext : hregs :=
  let c := (h_cnt h + (if h_take then 1 else 0) - (if h_given then 1 else 0))%nat in
  if h_load then
    match first_need (before (h_ak h)) 0 l with
    | Some (k, n, a) => mkh true a n false (S k) c
    | None => mkh false (h_addr h) (h_size h) false (S (pred (length l))) c
    end
  else mkh (h_arv h) (h_addr h) (h_size h) (h_sec h || h_more) (if ce s then 0 else h_ak h) c.

(** The memory's queue. *)
Definition qnext (q: list Z) : list Z :=
  (if i_rgo i && h_open then tl q else q) ++ (if h_take then [hword] else nil).
End CYCLE.

(** ** What holds between them *)

(** What it is still to ask for. *)
Definition asks (l: list (Z * Z)) (h: hregs) : list Z :=
  (if h_arv h then (if h_sec h then [w_word (h_addr h) true] else wordsof (h_size h) (h_addr h)) else nil) ++ words (before (h_ak h)) 0 l.
(** What the wrapper is still to ask for. *)
Definition wants_words (l: list (Z * Z)) (r: regs) : list Z :=
  match r_fsm r with
  | READ => (if r_arv r then [w_word (r_addr r) (r_second r)] else nil) ++ (if r_second r then nil else second (r_size r) (r_addr r)) ++ words (before (S (r_cur r))) 0 l
  | IDLE => words (r_done r) 0 l
  | _ => nil
  end.

Definition opt (o: option Z) : list Z := match o with Some w => [w] | None => nil end.

Record ahead (s: sys) (h: hregs) (q: list Z) : Prop := {
  (** the wrapper's part *)
  ah_fsm: match r_fsm (s_r _ s) with
    | READ => first_need (before (r_cur (s_r _ s))) 0 (v_reqs (view (s_u _ s))) = Some (r_cur (s_r _ s), r_size (s_r _ s), r_addr (s_r _ s)) /\
              agree (v_reqs (view (s_u _ s))) 0 (r_done (s_r _ s)) (before (r_cur (s_r _ s))) /\
              (r_arv (s_r _ s) = true /\ sl_rd (s_b _ s) = None \/ r_arv (s_r _ s) = false /\ exists w, sl_rd (s_b _ s) = Some w) /\ posted s = false
    | IDLE => r_arv (s_r _ s) = false /\ sl_rd (s_b _ s) = None /\ (exists d, agree (v_reqs (view (s_u _ s))) 0 (r_done (s_r _ s)) (before d))
    | _ => r_arv (s_r _ s) = false /\ sl_rd (s_b _ s) = None
    end;
  (** the queue: what the wrapper waits for, then [h_cnt] others *)
  ah_queue: exists q', q = opt (sl_rd (s_b _ s)) ++ q' /\ length q' = h_cnt h /\
    (h_ak h <> 0%nat -> q' ++ asks (v_reqs (view (s_u _ s))) h = wants_words (v_reqs (view (s_u _ s))) (s_r _ s));
  ah_busy: h_ak h <> 0%nat -> (r_fsm (s_r _ s) = IDLE \/ r_fsm (s_r _ s) = READ) /\ posted s = false;
  (** it has not begun *)
  ah_rest: h_ak h = 0%nat -> h_arv h = false /\ h_cnt h = 0%nat /\
    match r_fsm (s_r _ s) with
    | IDLE => agree (v_reqs (view (s_u _ s))) 0 (r_done (s_r _ s)) none
    | READ => r_arv (s_r _ s) = true /\ r_second (s_r _ s) = false /\ agree (v_reqs (view (s_u _ s))) 0 (before (r_cur (s_r _ s))) none
    | _ => True
    end
}.

(** What the queue gives is what the wrapper's bus gives. *)
Lemma ahead_head s h q: ahead s h q -> h_open s = true -> exists w q', sl_rd (s_b _ s) = Some w /\ q = w :: q'.
Proof.
  intros A O. unfold h_open in O. apply andb_prop in O as [F N]. apply negb_true_iff in N. pose proof (ah_fsm _ _ _ A) as AF.
  destruct (r_fsm (s_r _ s)); try discriminate. destruct AF as (_ & _ & [[X _]|[_ [w X]]] & _); [congruence|].
  destruct (ah_queue _ _ _ A) as (q' & -> & _). exists w, q'. rewrite X. auto.
Qed.
Lemma ahead_closed s h q: ahead s h q -> h_open s = false -> sl_rd (s_b _ s) = None.
Proof.
  intros A O. pose proof (ah_fsm _ _ _ A) as AF. unfold h_open in O. destruct (r_fsm (s_r _ s)); try tauto.
  destruct AF as (_ & _ & [[_ X]|[X _]] & _); [exact X | rewrite X in O; discriminate].
Qed.

(** One clock cycle of [hnext], seen from the queue: what it asks for goes
    from [asks] to the queue. *)
Lemma asks_next i s h: h_ak h <> 0%nat -> ce s = false ->
  (if h_take i h then [hword h] else nil) ++ asks (v_reqs (view (s_u _ s))) (hnext i s h) = asks (v_reqs (view (s_u _ s))) h.
Proof.
  intros AK C. set (l := v_reqs _). unfold hnext, h_load, h_more, h_take. fold l. rewrite C.
  apply Nat.eqb_neq in AK. rewrite AK. cbn [andb]. rewrite andb_false_r, orb_false_r.
  unfold asks at 2. destruct (h_arv h) eqn:V; cbn [andb negb].
  - destruct (i_arready i); cbn [andb negb app].
    + destruct (h_sec h) eqn:SC; cbn [negb]; rewrite ?andb_false_r, ?andb_true_r; cbn [negb].
      * unfold hword. rewrite SC. cbn [app]. f_equal. destruct (first_need _ 0 l) as [[[k n] a]|] eqn:F; unfold asks; cbn [h_arv h_sec h_addr h_size h_ak].
        -- symmetry. exact (proj1 (words_first _ _ _ _ _ _ F)).
        -- rewrite (words_none _ _ _ F). apply words_all. lia.
      * unfold hword. rewrite SC. unfold wordsof, second. cbn [app]. f_equal. destruct (w_two (h_addr h) (h_size h)) eqn:T; cbn [negb app].
        -- unfold asks. cbn [h_arv h_sec h_addr h_size h_ak orb]. reflexivity.
        -- destruct (first_need _ 0 l) as [[[k n] a]|] eqn:F; unfold asks; cbn [h_arv h_sec h_addr h_size h_ak].
           ++ symmetry. exact (proj1 (words_first _ _ _ _ _ _ F)).
           ++ rewrite (words_none _ _ _ F). apply words_all. lia.
    + unfold asks. cbn [h_arv h_sec h_addr h_size h_ak]. rewrite orb_false_r. reflexivity.
  - unfold asks. cbn [h_arv h_sec h_addr h_size h_ak]. reflexivity.
Qed.

(** [hnext] when it has nothing to do *)
Lemma hnext_rest i s h: h_ak h = 0%nat -> h_arv h = false -> h_cnt h = 0%nat -> r_fsm (s_r _ s) <> READ ->
  h_take i h = false /\ h_ready i h = false /\ h_ak (hnext i s h) = 0%nat /\ h_arv (hnext i s h) = false /\ h_cnt (hnext i s h) = 0%nat.
Proof.
  intros AK V C F. assert (T: h_take i h = false) by (unfold h_take; rewrite V; reflexivity).
  assert (R: h_ready i h = false) by (unfold h_ready; rewrite C, T; reflexivity).
  assert (L: h_load i s h = false) by (unfold h_load; rewrite T; unfold isst; destruct (state_eq _ _); [contradiction | reflexivity]).
  unfold hnext. rewrite L, T. unfold h_given. rewrite R, andb_false_r, C, V. cbn. destruct (ce s); auto.
Qed.

Lemma in_ok_via i s h: in_ok i -> in_ok (via i s h).
Proof. intros H. exact H. Qed.

Lemma view_kept i s: in_ok i -> ix (c_idx (s_c _ s)) -> ce s = false -> we i s = false -> view (s_u _ (step i s)) = view (s_u _ s).
Proof.
  intros I X C W. cbn [UrsaAdapterFsm.step s_u]. destruct (w_ctl_fields U view true i s I X) as (F1 & F2 & _). rewrite W in F2. rewrite C in F1.
  apply idle_view; assumption.
Qed.

(** The queue, when the wrapper is not in a read. *)
Lemma q_shut i s h q: h_open s = false -> h_take i h = false -> qnext i s h q = q.
Proof. intros O T. unfold qnext. rewrite O, T, andb_false_r. apply app_nil_r. Qed.

(** While the wrapper stores, there is nothing to do. *)
Lemma ahead_other i s h q: ahead s h q -> r_fsm (s_r _ s) <> IDLE -> r_fsm (s_r _ s) <> READ -> ahead (step (via i s h) s) (hnext i s h) (qnext i s h q).
Proof.
  intros A N1 N2. set (i' := via i s h) in *.
  assert (AK: h_ak h = 0%nat) by (destruct (Nat.eq_dec (h_ak h) 0) as [E|E]; [exact E | destruct (ah_busy _ _ _ A E) as [[?|?] _]; contradiction]).
  destruct (ah_rest _ _ _ A AK) as (HV & HC & _). destruct (hnext_rest i s h AK HV HC N2) as (T & _ & K1 & K2 & K3).
  pose proof (ah_fsm _ _ _ A) as AF. destruct (ah_queue _ _ _ A) as (q' & Q & LQ & _).
  assert (VS: r_arv (s_r _ s) = false /\ sl_rd (s_b _ s) = None) by (destruct (r_fsm (s_r _ s)); tauto). destruct VS as [V SR].
  assert (O: h_open s = false) by (unfold h_open, isst; destruct (state_eq _ _); [contradiction | reflexivity]).
  assert (SR': sl_rd (s_b _ (step i' s)) = None).
  { cbn [UrsaAdapterFsm.step s_b]. unfold slave_next. cbn [sl_rd]. rewrite V, SR. cbn [andb]. destruct (rdone _ _ _); reflexivity. }
  assert (RN: r_arv (s_r _ (step i' s)) = false /\ (r_fsm (s_r _ (step i' s)) = IDLE /\ r_done (s_r _ (step i' s)) = none \/
              r_fsm (s_r _ (step i' s)) <> IDLE /\ r_fsm (s_r _ (step i' s)) <> READ)).
  { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. destruct (r_fsm (s_r _ s)); try contradiction;
      [destruct (bvalid _ _ _); [destruct (again _ _)|]; cbn; rewrite ?V; (split; [reflexivity | right; split; discriminate]) | cbn; rewrite V; split; [reflexivity | right; split; discriminate] | cbn; rewrite V; auto]. }
  destruct RN as [RV RF]. constructor; rewrite ?SR', ?K1, ?K2, ?K3; try congruence.
  - rewrite RV. destruct RF as [[E D]|[E1 E2]]; [rewrite E, D | destruct (r_fsm (s_r _ (step i' s))); try contradiction; auto].
    repeat split; auto. exists 0%nat. apply agree_none.
  - exists q'. rewrite q_shut by assumption. rewrite Q, SR, LQ, HC. split; [reflexivity|]. split; [reflexivity|]. intros Y; contradiction Y; reflexivity.
  - intros _. repeat split; auto. destruct RF as [[E D]|[E1 E2]]; [rewrite E, D; intros ? ? ? ? ?; reflexivity | destruct (r_fsm (s_r _ (step i' s))); try contradiction; auto].
Qed.

Theorem ahead_step i s h q: ahead s h q -> in_ok i -> ix (c_idx (s_c _ s)) ->
  ahead (step (via i s h) s) (hnext i s h) (qnext i s h q).
Proof.
  intros A I X. pose proof (in_ok_via i s h I) as I'. set (i' := via i s h) in *.
  pose proof (ah_fsm _ _ _ A) as AF. destruct (ah_queue _ _ _ A) as (q' & Q & LQ & EQ). pose proof (ah_busy _ _ _ A) as AB. pose proof (ah_rest _ _ _ A) as AR.
  destruct (r_fsm (s_r _ s)) eqn:F.
  - (* IDLE *)
    destruct AF as (V & SR & d & AG). assert (O: h_open s = false) by (unfold h_open; rewrite F; reflexivity).
    assert (NG: h_given i s h = false) by (unfold h_given; rewrite V; reflexivity).
    assert (SR': sl_rd (s_b _ (step i' s)) = None).
    { cbn [UrsaAdapterFsm.step s_b slave_next sl_rd]. unfold slave_next. cbn [sl_rd]. rewrite V. cbn [andb]. rewrite SR. destruct (rdone _ _ _); reflexivity. }
    destruct (wr U i' s) eqn:W.
    + (* the CPU writes *)
      assert (AK: h_ak h = 0%nat).
      { unfold wr in W. apply andb_prop in W as [W _]. cbn [i' via i_wr] in W. apply andb_prop in W as [_ W]. apply Nat.eqb_eq in W. exact W. }
      destruct (AR AK) as (HV & HC & _). destruct (hnext_rest i s h AK HV HC ltac:(congruence)) as (T & _ & K1 & K2 & K3).
      assert (RN: s_r _ (step i' s) = mkregs IDLE none cleared (r_busy (s_r _ s)) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) (r_arv (s_r _ s)) (r_awv (s_r _ s)) (r_wv (s_r _ s))).
      { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, W. reflexivity. }
      constructor; rewrite ?RN, ?SR', ?K1, ?K2, ?K3; cbn [r_fsm r_arv r_done].
      * rewrite V. repeat split; auto. exists 0%nat. apply agree_none.
      * exists q'. rewrite q_shut by assumption. rewrite Q, SR, LQ, HC. split; [reflexivity|]. split; [reflexivity|]. intros Y; contradiction Y; reflexivity.
      * congruence.
      * intros _. repeat split; auto; try (intros ? ? ? ? ?; reflexivity).
    + destruct (posted s) eqn:P.
      * (* a store *)
        assert (AK: h_ak h = 0%nat) by (destruct (Nat.eq_dec (h_ak h) 0) as [E|E]; [exact E | destruct (AB E); congruence]).
        destruct (AR AK) as (HV & HC & _). destruct (hnext_rest i s h AK HV HC ltac:(congruence)) as (T & _ & K1 & K2 & K3).
        assert (RN: r_fsm (s_r _ (step i' s)) = WRITE /\ r_arv (s_r _ (step i' s)) = false).
        { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, W, P. cbn. auto. }
        destruct RN as [R1 R2]. constructor; rewrite ?R1, ?R2, ?SR', ?K1, ?K2, ?K3; auto; try congruence.
        exists q'. rewrite q_shut by assumption. rewrite Q, SR, LQ, HC. split; [reflexivity|]. split; [reflexivity|]. intros Y; contradiction Y; reflexivity.
      * assert (WE: we i' s = false) by (unfold UrsaAdapterFsm.we; rewrite W, F; reflexivity).
        destruct (ce s) eqn:C.
        -- (* the unit's clock cycle: all is done *)
           pose proof C as C'. unfold UrsaAdapterFsm.ce in C'. rewrite !andb_true_iff in C'. destruct C' as [[[_ ND] _] RU].
           destruct (needed s) eqn:NE; [discriminate|]. unfold UrsaAdapterFsm.needed in NE.
           assert (RN: s_r _ (step i' s) = mkregs IDLE none cleared (Z.eqb (v_status (view (s_u _ s))) 1) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) (r_arv (s_r _ s)) (r_awv (s_r _ s)) (r_wv (s_r _ s))).
           { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. unfold UrsaAdapterFsm.needed. rewrite F, W, P, RU, NE. reflexivity. }
           assert (HV: h_arv h = false /\ q' = nil).
           { destruct (Nat.eq_dec (h_ak h) 0) as [E|E]; [destruct (AR E) as (E1 & E2 & _); split; [exact E1 | destruct q'; [reflexivity | cbn in LQ; congruence]]|].
             specialize (EQ E). unfold wants_words in EQ. rewrite F, (words_none _ _ _ NE) in EQ. apply app_eq_nil in EQ as [E1 E2]. split; [|exact E1].
             unfold asks in E2. destruct (h_arv h); [destruct (h_sec h); discriminate | reflexivity]. }
           destruct HV as [HV ->]. cbn in LQ. assert (T: h_take i h = false) by (unfold h_take; rewrite HV; reflexivity).
           assert (HL: h_load i s h = false) by (unfold h_load; rewrite T, F; reflexivity).
           assert (HN: hnext i s h = mkh false (h_addr h) (h_size h) (h_sec h || h_more i h) 0 0) by (unfold hnext; rewrite HL, T, NG, C, HV, <- LQ; reflexivity).
           rewrite HN. constructor; rewrite ?RN, ?SR'; cbn [r_fsm r_arv r_done h_ak h_arv h_cnt]; try congruence.
           ++ rewrite V. repeat split; auto. exists 0%nat. apply agree_none.
           ++ exists nil. rewrite q_shut by assumption. rewrite Q, SR. split; [reflexivity|]. split; [reflexivity|]. intros Y; contradiction Y; reflexivity.
           ++ intros _. repeat split; auto; try (intros ? ? ? ? ?; reflexivity).
        -- pose proof (view_kept i' s I' X C WE) as VK.
           assert (P': r_busy (s_r _ (step i' s)) = r_busy (s_r _ s) -> posted (step i' s) = false).
           { intros B. unfold UrsaAdapterFsm.posted. rewrite VK, B. exact P. }
           (* the queue *)
           assert (QN: exists q'', qnext i s h q = opt None ++ q'' /\ length q'' = h_cnt (hnext i s h) /\ (h_ak h <> 0%nat -> q'' ++ asks (v_reqs (view (s_u _ s))) (hnext i s h) = wants_words (v_reqs (view (s_u _ s))) (s_r _ s))).
           { exists (q' ++ if h_take i h then [hword h] else nil). split; [unfold qnext; rewrite O, andb_false_r, Q, SR; reflexivity|]. split.
             - rewrite length_app, LQ. unfold hnext. rewrite NG. destruct (h_load i s h); [destruct (first_need _ _ _) as [[[? ?] ?]|]|]; cbn [h_cnt]; destruct (h_take i h); cbn; lia.
             - intros E. rewrite <- app_assoc, (asks_next i s h E C). exact (EQ E). }
           destruct QN as (q'' & QN & LN & EN).
           assert (AK': h_ak h <> 0%nat -> h_ak (hnext i s h) <> 0%nat).
           { intros E. unfold hnext. rewrite C. destruct (h_load i s h); [|exact E]. destruct (first_need _ _ _) as [[[k n] a]|]; cbn [h_ak]; lia. }
           assert (AK0: h_ak h = 0%nat -> h_arv (hnext i s h) = false /\ h_cnt (hnext i s h) = 0%nat /\ h_ak (hnext i s h) = 0%nat).
           { intros E. destruct (AR E) as (E1 & E2 & _). destruct (hnext_rest i s h E E1 E2 ltac:(congruence)) as (_ & _ & K1 & K2 & K3). auto. }
           assert (AKB: h_ak (hnext i s h) = 0%nat -> h_ak h = 0%nat) by (intros E; destruct (Nat.eq_dec (h_ak h) 0) as [|N]; [assumption | destruct (AK' N E)]).
           destruct (run s) eqn:RU; [destruct (needed s) as [[[k n] a]|] eqn:NE|].
           ++ (* a load begins *)
              assert (RN: s_r _ (step i' s) = mkregs READ (r_done (s_r _ s)) (r_lat (s_r _ s)) (r_busy (s_r _ s)) k a (r_wdat (s_r _ s)) n false (r_low (s_r _ s)) true (r_awv (s_r _ s)) (r_wv (s_r _ s))).
              { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, W, P, RU, NE. reflexivity. }
              unfold UrsaAdapterFsm.needed in NE. pose proof (first_agree _ _ _ _ AG) as FA. rewrite NE in FA. symmetry in FA.
              destruct (first_skip _ _ _ _ _ _ FA) as [FK SK]. pose proof (agree_trans _ _ _ _ _ AG SK) as DK.
              assert (WW: wants_words (v_reqs (view (s_u _ s))) (s_r _ (step i' s)) = wants_words (v_reqs (view (s_u _ s))) (s_r _ s)).
              { unfold wants_words. rewrite RN, F. cbn [r_fsm r_arv r_addr r_second r_size r_cur]. rewrite (words_agree _ _ _ _ AG), (proj1 (words_first _ _ _ _ _ _ FA)). reflexivity. }
              constructor; rewrite ?VK, ?SR'.
              ** rewrite RN. cbn [r_fsm r_cur r_size r_addr r_done r_arv]. split; [exact FK|]. split; [exact DK|]. split; [left; auto|]. apply P'. rewrite RN. reflexivity.
              ** exists q''. split; [exact QN|]. split; [exact LN|]. intros E. rewrite WW. apply EN. intros E0. destruct (AK0 E0) as (_ & _ & E1). contradiction.
              ** intros _. split; [right; rewrite RN; reflexivity|]. apply P'. rewrite RN. reflexivity.
              ** intros E. destruct (AK0 (AKB E)) as (E1 & E2 & _). split; [exact E1|]. split; [exact E2|]. rewrite RN. cbn [r_fsm r_cur r_arv r_second].
                 split; [reflexivity|]. split; [reflexivity|]. destruct (AR (AKB E)) as (_ & _ & G). exact (agree_trans _ _ _ _ _ (agree_sym _ _ _ _ DK) G).
           ++ exfalso. unfold UrsaAdapterFsm.ce in C. rewrite F, NE, P, RU in C. discriminate.
           ++ assert (RN: s_r _ (step i' s) = s_r _ s) by (cbn [UrsaAdapterFsm.step s_r]; unfold regs_next; rewrite F, W, P, RU; reflexivity).
              constructor; rewrite ?VK, ?SR', ?RN, ?F.
              ** split; [exact V|]. split; [reflexivity|]. exists d. exact AG.
              ** exists q''. split; [exact QN|]. split; [exact LN|]. intros E. apply EN. intros E0. destruct (AK0 E0) as (_ & _ & E1). contradiction.
              ** intros _. split; [left; reflexivity|]. apply P'. rewrite RN. reflexivity.
              ** intros E. destruct (AK0 (AKB E)) as (E1 & E2 & _). split; [exact E1|]. split; [exact E2|]. exact (proj2 (proj2 (AR (AKB E)))).
  - (* READ *)
    destruct AF as (FC & DC & AV & P).
    assert (C: ce s = false) by (apply ce_not_idle; congruence).
    assert (WE: we i' s = false) by (unfold UrsaAdapterFsm.we, wr; rewrite F; destruct (i_wr i'); reflexivity).
    pose proof (view_kept i' s I' X C WE) as VK.
    assert (P': r_busy (s_r _ (step i' s)) = r_busy (s_r _ s) -> posted (step i' s) = false).
    { intros B. unfold UrsaAdapterFsm.posted. rewrite VK, B. exact P. }
    set (l := v_reqs (view (s_u _ s))) in *.
    destruct (Nat.eq_dec (h_ak h) 0) as [AK|AK].
    + (* the first load of the cycle: it begins *)
      destruct (AR AK) as (HV & HC & V & SC & G). destruct AV as [[_ SR]|[V' _]]; [|congruence].
      assert (T: h_take i h = false) by (unfold h_take; rewrite HV; reflexivity).
      assert (RD: h_ready i h = false) by (unfold h_ready; rewrite HC, T; reflexivity).
      assert (O: h_open s = false) by (unfold h_open; rewrite V, andb_false_r; reflexivity).
      assert (HN: hnext i s h = mkh true (r_addr (s_r _ s)) (r_size (s_r _ s)) false (S (r_cur (s_r _ s))) 0).
      { unfold hnext, h_load. rewrite T, F, AK, HV, HC. unfold h_given. rewrite RD, andb_false_r. cbn [isst state_eq andb orb negb Nat.eqb Nat.add Nat.sub]. fold l.
        change (if isst READ READ then true else false) with true. rewrite <- (first_agree l 0 (before (r_cur (s_r _ s))) (before 0)) by exact G. rewrite FC. reflexivity. }
      assert (RV: rvalid U i' s = false) by (unfold rvalid; rewrite SR, andb_false_r; reflexivity).
      assert (RN: s_r _ (step i' s) = mkregs READ (r_done (s_r _ s)) (r_lat (s_r _ s)) (r_busy (s_r _ s)) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) (r_arv (s_r _ s)) (r_awv (s_r _ s)) (r_wv (s_r _ s))).
      { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV. cbn [i' via i_arready]. rewrite RD. reflexivity. }
      assert (SR': sl_rd (s_b _ (step i' s)) = None).
      { cbn [UrsaAdapterFsm.step s_b]. unfold slave_next. cbn [sl_rd i' via i_arready]. rewrite RD, andb_false_r, SR. destruct (rdone _ _ _); reflexivity. }
      rewrite HN. constructor; rewrite ?VK, ?SR', ?RN; cbn [r_fsm r_cur r_size r_addr r_done r_arv h_ak]; fold l; try (intros; discriminate).
      * split; [exact FC|]. split; [exact DC|]. split; [left; auto|]. apply P'. rewrite RN. reflexivity.
      * exists nil. rewrite q_shut by assumption. rewrite Q, SR. rewrite HC in LQ. destruct q'; [|discriminate]. split; [reflexivity|]. split; [reflexivity|]. intros _.
        unfold asks, wants_words. cbn [h_arv h_sec h_size h_addr h_ak r_fsm r_arv r_addr r_second r_size r_cur app]. rewrite V, SC. reflexivity.
      * intros _. split; [auto|]. apply P'. rewrite RN. reflexivity.
    + specialize (EQ AK). unfold wants_words in EQ. rewrite F in EQ. fold l in EQ.
      pose proof (asks_next i s h AK C) as AN. fold l in AN.
      assert (AK': h_ak (hnext i s h) <> 0%nat).
      { unfold hnext. rewrite C. destruct (h_load i s h); [|exact AK]. fold l. destruct (first_need (before (h_ak h)) 0 l) as [[[? ?] ?]|]; discriminate. }
      set (q'' := q' ++ if h_take i h then [hword h] else nil).
      assert (EN: q'' ++ asks l (hnext i s h) = q' ++ asks l h) by (unfold q''; rewrite <- app_assoc, AN; reflexivity).
      assert (LN: length q'' = (h_cnt h + if h_take i h then 1 else 0)%nat) by (unfold q''; rewrite length_app, LQ; destruct (h_take i h); reflexivity).
      assert (CN: h_cnt (hnext i s h) = (h_cnt h + (if h_take i h then 1 else 0) - (if h_given i s h then 1 else 0))%nat).
      { unfold hnext. fold l. destruct (h_load i s h); [destruct (first_need (before (h_ak h)) 0 l) as [[[? ?] ?]|]|]; reflexivity. }
      destruct AV as [[V SR]|[V [w SR]]].
      * (* the wrapper asks *)
        assert (O: h_open s = false) by (unfold h_open; rewrite V, andb_false_r; reflexivity).
        assert (RV: rvalid U i' s = false) by (unfold rvalid; rewrite SR, andb_false_r; reflexivity).
        assert (QN: qnext i s h q = q'') by (unfold qnext; rewrite O, andb_false_r, Q, SR; reflexivity).
        assert (RN: s_r _ (step i' s) = mkregs READ (r_done (s_r _ s)) (r_lat (s_r _ s)) (r_busy (s_r _ s)) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) (if h_ready i h then false else true) (r_awv (s_r _ s)) (r_wv (s_r _ s))).
        { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV, V. reflexivity. }
        assert (SR': sl_rd (s_b _ (step i' s)) = if h_ready i h then Some (w_word (r_addr (s_r _ s)) (r_second (s_r _ s))) else None).
        { cbn [UrsaAdapterFsm.step s_b]. unfold slave_next. cbn [sl_rd i' via i_arready]. rewrite V, SR. cbn [andb]. destruct (h_ready i h); [reflexivity | destruct (rdone _ _ _); reflexivity]. }
        rewrite V in EQ. cbn [app] in EQ. rewrite EQ in EN. unfold h_given in CN. rewrite V in CN. cbn [andb] in CN.
        rewrite QN. constructor; rewrite ?VK, ?RN; cbn [r_fsm r_cur r_size r_addr r_done r_arv]; fold l; try contradiction.
        -- split; [exact FC|]. split; [exact DC|]. split; [rewrite SR'; destruct (h_ready i h); [right; eauto | left; auto]|]. apply P'. rewrite RN. reflexivity.
        -- rewrite SR', CN. unfold wants_words. cbn [r_fsm r_arv r_addr r_second r_size r_cur].
           destruct (h_ready i h) eqn:RD.
           ++ destruct q'' as [|x q3]; [exfalso; cbn in LN; unfold h_ready in RD; destruct (h_cnt h), (h_take i h); cbn in *; try discriminate; lia|].
              cbn [app] in EN. injection EN as E1 E2. subst x. exists q3. split; [reflexivity|]. split; [cbn [length] in LN; destruct (h_take i h); lia|]. intros _. exact E2.
           ++ exists q''. split; [reflexivity|]. split; [rewrite LN; lia|]. intros _. cbn [app]. exact EN.
        -- intros _. split; [auto|]. apply P'. rewrite RN. reflexivity.
      * (* it waits for its answer *)
        assert (O: h_open s = true) by (unfold h_open; rewrite F, V; reflexivity).
        assert (RV: rvalid U i' s = i_rgo i) by (unfold rvalid; cbn [i' via i_rgo]; rewrite SR, O, !andb_true_r; reflexivity).
        rewrite V in EQ. cbn [app] in EQ. rewrite EQ in EN. unfold h_given in CN. rewrite V in CN. cbn [andb] in CN. rewrite Nat.sub_0_r in CN.
        assert (QN: qnext i s h q = opt (if i_rgo i then None else Some w) ++ q'').
        { unfold qnext. rewrite O, andb_true_r, Q, SR. unfold q''. destruct (i_rgo i); reflexivity. }
        assert (SR': sl_rd (s_b _ (step i' s)) = if i_rgo i then None else Some w).
        { cbn [UrsaAdapterFsm.step s_b]. unfold slave_next. cbn [sl_rd]. rewrite V, SR. cbn [andb]. unfold rdone. rewrite RV, F. destruct (i_rgo i); reflexivity. }
        assert (NV: (if i_arready i' then false else false) = false) by (destruct (i_arready i'); reflexivity).
        destruct (i_rgo i) eqn:G; [destruct (again U s) eqn:AA|].
        -- assert (RN: s_r _ (step i' s) = mkregs READ (r_done (s_r _ s)) (r_lat (s_r _ s)) (r_busy (s_r _ s)) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) true (rdata U s) true (r_awv (s_r _ s)) (r_wv (s_r _ s))).
           { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV, AA. reflexivity. }
           unfold again in AA. apply andb_prop in AA as [A2 A1]. apply negb_true_iff in A1. rewrite A1 in EN. unfold second in EN. rewrite A2 in EN.
           constructor; rewrite ?VK, ?RN, ?SR', ?QN; cbn [r_fsm r_cur r_size r_addr r_done r_arv]; fold l; try contradiction.
           ++ split; [exact FC|]. split; [exact DC|]. split; [left; auto|]. apply P'. rewrite RN. reflexivity.
           ++ exists q''. split; [reflexivity|]. split; [congruence|]. intros _. exact EN.
           ++ intros _. split; [auto|]. apply P'. rewrite RN. reflexivity.
        -- assert (RN: s_r _ (step i' s) = mkregs IDLE (upd (r_done (s_r _ s)) (r_cur (s_r _ s)) true)
                      (upd (r_lat (s_r _ s)) (r_cur (s_r _ s)) (w_loaded (r_addr (s_r _ s)) (r_size (s_r _ s)) (rdata U s) (r_low (s_r _ s)) (r_second (s_r _ s))))
                      (r_busy (s_r _ s)) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) false (r_awv (s_r _ s)) (r_wv (s_r _ s))).
           { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV, AA, V, NV. reflexivity. }
           pose proof (agree_upd _ _ _ DC) as DU.
           assert (E0: (if r_second (s_r _ s) then nil else second (r_size (s_r _ s)) (r_addr (s_r _ s))) = nil).
           { unfold again in AA. unfold second. destruct (r_second (s_r _ s)); [reflexivity|]. rewrite andb_true_r in AA. rewrite AA. reflexivity. }
           rewrite E0 in EN. cbn [app] in EN.
           constructor; rewrite ?VK, ?RN, ?SR', ?QN; cbn [r_fsm r_cur r_size r_addr r_done r_arv]; fold l; try contradiction.
           ++ split; [reflexivity|]. split; [reflexivity|]. exists (S (r_cur (s_r _ s))). exact DU.
           ++ exists q''. split; [reflexivity|]. split; [congruence|]. intros _. unfold wants_words. cbn [r_fsm r_done]. rewrite (words_agree _ _ _ _ DU). exact EN.
           ++ intros _. split; [auto|]. apply P'. rewrite RN. reflexivity.
        -- assert (RN: s_r _ (step i' s) = mkregs READ (r_done (s_r _ s)) (r_lat (s_r _ s)) (r_busy (s_r _ s)) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) false (r_awv (s_r _ s)) (r_wv (s_r _ s))).
           { cbn [UrsaAdapterFsm.step s_r]. unfold regs_next. rewrite F, RV, V, NV. reflexivity. }
           constructor; rewrite ?VK, ?RN, ?SR', ?QN; cbn [r_fsm r_cur r_size r_addr r_done r_arv]; fold l; try contradiction.
           ++ split; [exact FC|]. split; [exact DC|]. split; [right; eauto|]. apply P'. rewrite RN. reflexivity.
           ++ exists q''. split; [reflexivity|]. split; [congruence|]. intros _. unfold wants_words. cbn [r_fsm r_arv r_addr r_second r_size r_cur app]. exact EN.
           ++ intros _. split; [auto|]. apply P'. rewrite RN. reflexivity.
  - apply (ahead_other i s h q A); congruence.
  - apply (ahead_other i s h q A); congruence.
  - apply (ahead_other i s h q A); congruence.
Qed.

(** It asks until there is nothing left to ask for. *)
Definition dry (s: sys) (h: hregs) : Prop := h_ak h <> 0%nat -> h_arv h = false -> words (before (h_ak h)) 0 (v_reqs (view (s_u _ s))) = nil.

Theorem dry_step i s h q: ahead s h q -> dry s h -> in_ok i -> ix (c_idx (s_c _ s)) -> dry (step (via i s h) s) (hnext i s h).
Proof.
  intros A DR I X AK' V'.
  assert (KEEP: ce s = false -> we (via i s h) s = false -> view (s_u _ (step (via i s h) s)) = view (s_u _ s)) by (intros C W; apply view_kept; [exact (in_ok_via i s h I) | exact X | exact C | exact W]).
  destruct (Nat.eq_dec (h_ak h) 0) as [E|E].
  - destruct (ah_rest _ _ _ A E) as (HV & HC & _). destruct (state_eq (r_fsm (s_r _ s)) READ) as [F|F].
    + assert (C: ce s = false) by (apply ce_not_idle; congruence).
      assert (W: we (via i s h) s = false) by (unfold UrsaAdapterFsm.we, wr; rewrite F; destruct (i_wr _); reflexivity).
      rewrite (KEEP C W). revert AK' V'. unfold hnext. destruct (h_load i s h); [|cbn [h_ak]; rewrite C, E; congruence].
      destruct (first_need _ _ _) as [[[k n] a]|]; cbn [h_ak h_arv]; [discriminate|]. intros _ _. apply words_all. lia.
    + destruct (hnext_rest i s h E HV HC F) as (_ & _ & K & _). congruence.
  - destruct (ah_busy _ _ _ A E) as [F P]. destruct (ce s) eqn:C.
    + (* nothing was left *)
      assert (HV: h_arv h = false).
      { destruct (ah_queue _ _ _ A) as (q' & _ & _ & EQ). specialize (EQ E). pose proof C as C'. unfold UrsaAdapterFsm.ce in C'. rewrite !andb_true_iff in C'. destruct C' as [[[F' ND] _] _].
        assert (F0: r_fsm (s_r _ s) = IDLE) by (unfold isst in F'; destruct (state_eq _ _); [assumption | discriminate]).
        unfold wants_words in EQ. rewrite F0 in EQ. unfold UrsaAdapterFsm.needed in ND. destruct (first_need _ _ _) eqn:FN; [discriminate|]. rewrite (words_none _ _ _ FN) in EQ.
        apply app_eq_nil in EQ as [_ EQ]. unfold asks in EQ. destruct (h_arv h); [destruct (h_sec h); discriminate | reflexivity]. }
      exfalso. apply AK'. unfold hnext. rewrite C. replace (h_load i s h) with false; [reflexivity|]. unfold h_load, h_take. rewrite HV. apply Nat.eqb_neq in E. rewrite E. cbn. rewrite andb_false_r. reflexivity.
    + assert (W: we (via i s h) s = false).
      { unfold UrsaAdapterFsm.we, wr. cbn [via i_wr]. apply Nat.eqb_neq in E. rewrite E, andb_false_r. destruct F as [->| ->]; reflexivity. }
      rewrite (KEEP eq_refl W). revert AK' V'. unfold hnext. destruct (h_load i s h) eqn:LD.
      * destruct (first_need _ _ _) as [[[k n] a]|]; cbn [h_ak h_arv]; [discriminate|]. intros _ _. apply words_all. lia.
      * cbn [h_ak h_arv]. rewrite C. exact DR.
Qed.

(** While the wrapper waits until it can ask, the circuit asks for a word; and
    keeps asking for it until the memory takes it. *)
Lemma waits_word s h q: ahead s h q -> dry s h -> r_fsm (s_r _ s) = READ -> r_arv (s_r _ s) = true -> h_ak h <> 0%nat -> h_cnt h = 0%nat -> h_arv h = true.
Proof.
  intros A DR F V E C. destruct (ah_queue _ _ _ A) as (q' & _ & L & EQ). specialize (EQ E). rewrite C in L. destruct q'; [|discriminate].
  destruct (h_arv h) eqn:HV; [reflexivity|]. exfalso. unfold asks, wants_words in EQ. rewrite HV, (DR E HV), F, V in EQ. discriminate.
Qed.

(** A cycle in which it waits and goes on waiting. *)
Lemma waits_cycle i s h q: ahead s h q -> dry s h -> r_fsm (s_r _ s) = READ -> r_arv (s_r _ s) = true -> r_arv (s_r _ (step (via i s h) s)) = true ->
  h_arv (hnext i s h) = true /\ h_ak (hnext i s h) <> 0%nat /\ (h_ak h <> 0%nat -> h_arv h = true /\ hword (hnext i s h) = hword h).
Proof.
  intros A DR F V V'. pose proof (ah_fsm _ _ _ A) as AF. rewrite F in AF. destruct AF as (FC & _ & [[_ SR]|[X _]] & _); [|congruence].
  assert (RD: h_ready i h = false).
  { cbn [UrsaAdapterFsm.step s_r] in V'. unfold regs_next in V'. rewrite F in V'. unfold rvalid in V'. rewrite SR, andb_false_r in V'. cbn [r_arv via i_arready] in V'. destruct (h_ready i h); [discriminate | reflexivity]. }
  unfold h_ready in RD. apply orb_false_elim in RD as [C T]. apply negb_false_iff, Nat.eqb_eq in C.
  assert (CE: ce s = false) by (apply ce_not_idle; congruence).
  destruct (Nat.eq_dec (h_ak h) 0) as [E|E].
  - destruct (ah_rest _ _ _ A E) as (HV & _ & G). rewrite F in G. destruct G as (_ & _ & G).
    unfold hnext, h_load. rewrite T, F, E, HV. cbn [andb orb negb Nat.eqb]. change (isst READ READ) with true. cbn [andb].
    rewrite <- (first_agree _ 0 (before (r_cur (s_r _ s))) (before 0)) by exact G. rewrite FC. cbn [h_arv h_ak]. split; [reflexivity|]. split; [discriminate | congruence].
  - pose proof (waits_word _ _ _ A DR F V E C) as HV. unfold hnext, h_load, h_more. rewrite T. apply Nat.eqb_neq in E. rewrite E. cbn [andb orb negb]. rewrite andb_false_r, CE.
    cbn [h_arv h_ak]. apply Nat.eqb_neq in E. rewrite orb_false_r. auto.
Qed.

End MACHINE.
