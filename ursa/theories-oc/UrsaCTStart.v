(** * Ursa Major: constant time from START, whatever was before

    [UrsaCTPort.ct_wrapper] asks that both wrappers have the same registers
    when the unit gets START, and that both units have the same [status] and
    [pc].  Two programs that did different things before START leave
    different ones.  Here nothing is asked of what is left ([starting]).

    The reason is the first clock cycle of a unit: it writes constants to
    [pc], [status] and [cmd], makes no request, and does not look at what
    was there.  This is checked of the design ([start_ok]).  Then the units
    are at the same point, and the rest is [UrsaCTPort.same].

    [ct_start]: with equal public registers, what can be seen from START on
    is the same in every clock cycle, if the bus has the same timing. *)

From Stdlib Require Import ZArith Lia List Bool.
From Koika Require Import Vect Environments TypedSemantics.
From compcert Require Import Coqlib Maps AST.
From compcert.ursa Require Import KIR KIRwf KIRopt UrsaUnit UrsaBits KIRtoKoika KoikaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs.
From compcert.ursa Require Import UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaCT UrsaCTNet UrsaCTPort.
Import ListNotations.
Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

(** ** A rule, if some registers are known *)

Section SPEC.

Variable W: kreg -> nat.
Variable K: kreg -> option Z.

Fixpoint cev (e: kexpr) : option kval :=
  match e with
  | KEconst w v => Some (w, mask w v)
  | KEread r => option_map (fun z => (W r, z)) (K r)
  | KEunop op e1 => option_map (eval_unop op) (cev e1)
  | KEbinop op e1 e2 => match cev e1, cev e2 with Some a, Some b => Some (eval_binop op a b) | _, _ => None end
  | KEmux c e1 e2 => match cev c with Some v => if Z.eqb (snd v) 0 then cev e2 else cev e1 | None => None end
  | KEext _ _ _ => None
  end.

(** Without the sides that are not taken. *)
Fixpoint spec (a: kaction) : kaction :=
  match a with
  | KAskip | KAwrite _ _ => a
  | KAseq a1 a2 => KAseq (spec a1) (spec a2)
  | KAif c a1 a2 =>
      match cev c with
      | Some v => if Z.eqb (snd v) 0 then spec a2 else spec a1
      | None => KAif c (spec a1) (spec a2)
      end
  end.

Variable st: kstate.
Hypothesis KS: forall r z, K r = Some z -> st r = z.

Lemma cev_ok e: forall v, cev e = Some v -> eval_kexpr W st e = v.
Proof.
  induction e as [w x|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [cev eval_kexpr]; intros v E.
  - congruence.
  - destruct (K r) as [z|] eqn:X; [|discriminate]. injection E as <-. rewrite (KS _ _ X). reflexivity.
  - destruct (cev e1); [|discriminate]. injection E as <-. rewrite (IH1 _ eq_refl). reflexivity.
  - destruct (cev e1); [|discriminate]. destruct (cev e2); [|discriminate]. injection E as <-. rewrite (IH1 _ eq_refl), (IH2 _ eq_refl). reflexivity.
  - destruct (cev c) as [x|]; [|discriminate]. rewrite (IHc _ eq_refl). destruct (Z.eqb (snd x) 0); auto.
  - discriminate.
Qed.

Lemma spec_exec a: forall w s, exec_kaction W st w s (spec a) = exec_kaction W st w s a.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; intros w s; cbn [spec exec_kaction]; auto.
  - rewrite IH1. destruct (exec_kaction W st w s a1) as [[w1 s1]|]; auto.
  - destruct (cev c) as [v|] eqn:E.
    + rewrite (cev_ok _ _ E). destruct (Z.eqb (snd v) 0); auto.
    + cbn [exec_kaction]. rewrite IH1, IH2. reflexivity.
Qed.

End SPEC.

Definition kaction_eq (x y: kaction) : {x = y} + {x <> y}.
Proof. decide equality; first [apply kexpr_eq | apply kreg_eq]. Defined.

(** ** The check *)

(** The CPU has written START, and the status is [s]. *)
Definition at_start (s: Z) : kreg -> option Z := fun r => match r with KRcmd => Some cmd_start | KRstatus => Some s | _ => None end.

Definition start_act (d: kdesign) : kaction :=
  KAseq (KAwrite KRpc (KEconst (kd_pc_width d) (Zpos (kd_entry d))))
        (KAseq (KAwrite KRstatus (KEconst ctl_width st_busy)) (KAwrite KRcmd (KEconst ctl_width cmd_none))).

(** The first cycle does [start_act], and all loads have the address 0. *)
Definition start_ok (d: kdesign) : bool :=
  forallb (fun s =>
      (if kaction_eq (spec (kreg_width d) (at_start s) (kd_rule d)) (start_act d) then true else false) &&
      forallb (fun q => match cev (kreg_width d) (at_start s) (snd (fst q)) with Some v => Z.eqb (snd v) 0 | None => false end)
              (filter is_load (gates d)))
    [st_idle; st_upcall; st_done].

(** ** The wrapper, from START *)

Section DESIGN.

Variable d: kdesign.
Variable y: policy.
Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d y c pub = true.
Hypothesis SO: start_ok d = true.
Hypothesis BO: bus_ok d = true.
Hypothesis RO: reqs_ok d = true.
Hypothesis NF: no_fpu d = true.
Variable hold: Z.
Variable reread: bool.

Notation U := (kenv (bus_design d)).
Notation V := (regs_of d).
Notation vw := (uview_of d).
Notation cy := (cy d hold reread).
Notation same := (same d y c).

(** The unit [e] has got START. *)
Definition fresh (e: kenv d) : Prop := V e KRcmd = cmd_start /\ V e KRstatus <> st_busy.

Lemma status_4 e: 0 <= V e KRstatus < 4.
Proof.
  unfold regs_of. destruct (ctl_mapped d KRstatus I) as [i M]. rewrite M. pose proof (bz_range (getenv (REnv (kn d)) e i)) as B.
  pose proof (kmap_rw _ _ _ M) as Wi. cbn in Wi. change (2 ^ Z.of_nat (krw d i)) with ((fun n => 2 ^ Z.of_nat n) (krw d i)) in B.
  assert (X: (fun n => 2 ^ Z.of_nat n) (krw d i) = 4) by (rewrite Wi; reflexivity). lia.
Qed.

Lemma fresh_in e: fresh e -> In (V e KRstatus) [st_idle; st_upcall; st_done].
Proof. intros [_ N]. pose proof (status_4 e). unfold st_idle, st_upcall, st_done, st_busy in *.
  assert (V e KRstatus = 0 \/ V e KRstatus = 2 \/ V e KRstatus = 3) as [->|[->| ->]] by lia; cbn; auto. Qed.

Lemma fresh_known e xt: fresh e -> forall r z, at_start (V e KRstatus) r = Some z -> with_ext xt (V e) r = z.
Proof. intros [K _] r z A. destruct r; try discriminate; cbn in A; injection A as <-; [exact K | reflexivity]. Qed.

(** What the first cycle writes. *)
Definition begun (e: kenv d) : kstate := fun r =>
  match r with
  | KRcmd => cmd_none | KRstatus => st_busy | KRpc => mask (kd_pc_width d) (Zpos (kd_entry d))
  | _ => V e r
  end.

Lemma start_exec st: exists w, exec_kaction (kreg_width d) st nil st (start_act d) =
  Some (w, fun r => if kreg_eq r KRcmd then cmd_none else if kreg_eq r KRstatus then st_busy else if kreg_eq r KRpc then mask (kd_pc_width d) (Zpos (kd_entry d)) else st r).
Proof.
  unfold start_act. cbn [exec_kaction eval_kexpr snd kreg_width].
  repeat (destruct (in_dec _ _ _) as [H|_]; [exfalso; cbn in H; intuition discriminate|]).
  eexists. do 2 f_equal. apply Axioms.functional_extensionality. intros r.
  rewrite (mask_mask (kd_pc_width d)). reflexivity.
Qed.

Lemma start_cycle e xt: fresh e -> exists s, kcycle (kreg_width d) (kd_rule d) (with_ext xt (V e)) = Some s /\
  forall r, match r with KRext _ _ _ => True | _ => s r = begun e r end.
Proof.
  intros F. unfold start_ok in SO. rewrite forallb_forall in SO. specialize (SO _ (fresh_in _ F)). apply andb_prop in SO. destruct SO as [S _].
  destruct (kaction_eq _ _) as [E|]; [|discriminate]. unfold kcycle.
  rewrite <- (spec_exec _ _ _ (fresh_known e xt F)), E. destruct (start_exec (with_ext xt (V e))) as (w & ->). eexists. split; [reflexivity|].
  intros r. destruct r; auto; cbn [begun with_ext];
    repeat match goal with |- context [kreg_eq ?a ?b] => destruct (kreg_eq a b); [try discriminate; try reflexivity | try congruence] end; reflexivity.
Qed.

Lemma start_after e xt: fresh e -> forall r, V (ncyc d xt e) r = match kmap d r with Some _ => begun e r | None => 0 end.
Proof.
  intros F r. destruct (start_cycle e xt F) as (s & K & S).
  assert (R: krel d s (ncyc d xt e)).
  { rewrite <- kcyc_ncyc. eapply krel_cycle; [exact (proj1 (ct_points _ _ _ _ OK)) | exact K | reflexivity|].
    intros r0 i M. unfold with_ext. destruct r0; try exact (krel_regs d e _ _ M). rewrite kmap_ext in M. discriminate. }
  rewrite (regs_krel d _ _ r R). destruct (kmap d r) as [i|] eqn:M; [|reflexivity]. specialize (S r). destruct r; auto. rewrite kmap_ext in M. discriminate.
Qed.

Definition same_pub (e1 e2: kenv d) : Prop := forall r, In r pub -> V e1 (KRpseudo r) = V e2 (KRpseudo r).

(** After it the units are at the same point, whatever they held. *)
Lemma start_together e1 e2 xt1 xt2: fresh e1 -> fresh e2 -> same_pub e1 e2 ->
  exists q, In q c /\ prel q (V (ncyc d xt1 e1)) (V (ncyc d xt2 e2)).
Proof.
  intros F1 F2 PB. destruct (ct_points _ _ _ _ OK) as [_ PT].
  set (t2 := fun r => match r with KRstatus => V e1 KRstatus | KRpc => V e1 KRpc | _ => with_ext xt2 (V e2) r end).
  set (p := mkpoint cmd_start (V e1 KRstatus) None false (fold_right (fun x t => PTree.set x tt t) (PTree.empty unit) pub)).
  assert (IP: In p (start_points pub)).
  { unfold start_points. apply (in_map (fun s => mkpoint cmd_start s None false _)). exact (fresh_in e1 F1). }
  assert (P: prel p (with_ext xt1 (V e1)) t2).
  { intros r. unfold rrel, p, at_point, t2. cbn [p_cmd p_status p_pc p_ret p_regs]. destruct r; cbn [with_ext]; auto.
    - split; [apply F1 | apply F2].
    - assert (X: forall l, (forall x, In x l -> V e1 (KRpseudo x) = V e2 (KRpseudo x)) ->
        match PTree.get r (fold_right (fun x t => PTree.set x tt t) (PTree.empty unit) l) with Some _ => V e1 (KRpseudo r) = V e2 (KRpseudo r) | None => True end).
      { induction l as [|x l IH]; intros H; cbn [fold_right]; [rewrite PTree.gempty; exact I|]. rewrite PTree.gsspec.
        destruct (peq r x) as [->|]; [apply H; left; auto | apply IH; intros; apply H; right; auto]. }
      specialize (X pub PB). destruct (PTree.get r _); auto. }
  destruct (point_cycle d y c p (PT p (or_introl IP)) _ _ P (fun f a b (H: said y p (KEext f a b) = true) => False_ind _ (Bool.diff_false_true H))) as (s1 & s2 & q & K1 & K2 & IN & Q & _). exists q. split; [exact IN|].
  (* the second one, with the status and [pc] of the first *)
  assert (S2: forall r, match r with KRext _ _ _ => True | _ => s2 r = begun e2 r end).
  { pose proof SO as S. unfold start_ok in S. rewrite forallb_forall in S. specialize (S _ (fresh_in _ F1)). apply andb_prop in S. destruct S as [S _].
    destruct (kaction_eq _ _) as [E|]; [|discriminate]. unfold kcycle in K2.
    rewrite <- (spec_exec _ (at_start (V e1 KRstatus)) t2) in K2.
    2: { intros r z A. destruct r; try discriminate; cbn in A; injection A as <-; [apply F2 | reflexivity]. }
    rewrite E in K2. destruct (start_exec t2) as (w & X). rewrite X in K2. injection K2 as <-.
    intros r. destruct r; auto; cbn [begun];
      repeat match goal with |- context [kreg_eq ?a ?b] => destruct (kreg_eq a b); [try discriminate; try reflexivity | try congruence] end; reflexivity. }
  destruct (start_cycle e1 xt1 F1) as (s1' & K1' & S1). rewrite K1 in K1'. injection K1' as <-.
  intros r. specialize (Q r). unfold rrel in *. rewrite (start_after e1 xt1 F1 r), (start_after e2 xt2 F2 r). specialize (S1 r). specialize (S2 r).
  destruct (kmap d r) as [i|] eqn:M.
  - destruct r; try (rewrite S1, S2 in Q; exact Q). exact I.
  - destruct r; cbn [at_point] in *; try exact I; try (destruct (ctl_mapped d KRcmd I); congruence); try (destruct (ctl_mapped d KRstatus I); congruence);
      try (destruct (ctl_mapped d KRpc I); congruence).
    + destruct (p_ret q); auto.
    + destruct (PTree.get r (p_regs q)); auto.
Qed.

(** *** The wrapper's view of such a unit *)

(** The wrapper is idle. *)
Record idle (s: sys U) : Prop := {
  id_fsm: r_fsm (s_r _ s) = IDLE; id_done: r_done (s_r _ s) = none;
  id_arv: r_arv (s_r _ s) = false; id_awv: r_awv (s_r _ s) = false; id_wv: r_wv (s_r _ s) = false;
  id_bus: s_b _ s = mkslave None None None
}.

(** It is, its unit [e] has got START, and the CPU reads nothing but the
    status. *)
Record at_begin (s: sys U) (e: kenv d) : Prop := {
  ab_idle: idle s;
  ab_port: port_rel d (s_u _ s) e;
  ab_fresh: fresh e;
  ab_post: r_busy (s_r _ s) = true -> V e KRstatus <> st_idle;
  ab_ix: ix (c_idx (s_c _ s));
  ab_wait: c_waiting (s_c _ s) = true \/ c_reading (s_c _ s) = true -> c_idx (s_c _ s) = kreg_index KRstatus;
  ab_says: c_reading (s_c _ s) = true -> latched d (s_u _ s) = Some st_busy
}.

Section ONE.

Variable s: sys U.
Variable e: kenv d.
Hypothesis AB: at_begin s e.

Lemma begin_view: v_cmd (vw (s_u _ s)) = cmd_start /\ v_status (vw (s_u _ s)) = V e KRstatus.
Proof.
  destruct AB as [_ PR [K _] _ _ _ _]. cbn [uview_of v_cmd v_status].
  rewrite (stB_regs d _ e KRcmd PR eq_refl), (stB_regs d _ e KRstatus PR eq_refl). auto.
Qed.

Lemma begin_needs: needed _ vw s = None.
Proof.
  destruct begin_view as [K S]. destruct AB as [_ PR F _ _ _ _]. unfold needed.
  assert (Z0: forall q, In q (v_reqs (vw (s_u _ s))) -> snd q = 0).
  { cbn [uview_of v_reqs]. unfold args. intros q IN. apply in_map_iff in IN. destruct IN as (q0 & <- & IN). apply load_in in IN. cbn [snd].
    unfold start_ok in SO. rewrite forallb_forall in SO. specialize (SO _ (fresh_in _ F)). apply andb_prop in SO. destruct SO as [_ X].
    rewrite forallb_forall in X. specialize (X _ IN). destruct (cev _ _ _) as [v|] eqn:E; [|discriminate]. apply Z.eqb_eq in X.
    erewrite cev_ok; [exact X | | exact E]. intros r z A. destruct r; try discriminate; cbn in A; injection A as <-; [exact K | exact S]. }
  revert Z0. generalize (v_reqs (vw (s_u _ s))). generalize O. intros k l. revert k. induction l as [|[a b] l IH]; intros k Z0; cbn [first_need]; [reflexivity|].
  pose proof (Z0 (a, b) (or_introl eq_refl)) as E. cbn in E. subst b. cbn [Z.eqb negb andb]. apply IH. intros q IN. apply Z0. right. exact IN.
Qed.

Lemma begin_posted: UrsaAdapterFsm.posted _ vw s = false.
Proof.
  unfold UrsaAdapterFsm.posted. rewrite (proj2 begin_view). destruct (r_busy (s_r _ s)) eqn:B; [|reflexivity].
  destruct (Z.eqb_spec (V e KRstatus) 0) as [E|]; [destruct (ab_post _ _ AB B E) | reflexivity].
Qed.

Lemma begin_latch: latch _ vw reread s = c_waiting (s_c _ s) && Z.eqb (c_held (s_c _ s)) 0.
Proof.
  unfold latch, stopped, partial. rewrite begin_posted, (proj1 begin_view), (id_fsm _ (ab_idle _ _ AB)), (id_done _ (ab_idle _ _ AB)).
  destruct (c_waiting (s_c _ s)) eqn:W; [|reflexivity]. rewrite (ab_wait _ _ AB (or_introl W)).
  assert (E: forall l, existsb none l = false) by (induction l; auto). rewrite E.
  cbn [kreg_index Z.eqb negb orb andb isst]. destruct (Z.eqb (c_held (s_c _ s)) 0); cbn; rewrite ?andb_false_r; reflexivity.
Qed.

Lemma begin_run: run _ vw reread s = c_waiting (s_c _ s) && negb (Z.eqb (c_held (s_c _ s)) 0).
Proof.
  unfold run. rewrite begin_latch. destruct (c_waiting (s_c _ s)) eqn:W; [|reflexivity]. rewrite (ab_wait _ _ AB (or_introl W)). reflexivity.
Qed.

Lemma begin_ce: ce _ vw reread s = run _ vw reread s.
Proof. unfold ce. rewrite begin_posted, begin_needs, (id_fsm _ (ab_idle _ _ AB)). reflexivity. Qed.

End ONE.

(** The CPU reads only the status. *)
Definition asks_status (i: inputs) (s: sys U) : Prop := accept _ i s = true -> i_aridx i = kreg_index KRstatus.

(** A cycle of a wrapper is the same if a read that is not accepted has
    another index. *)
Definition at_status (i: inputs) : inputs :=
  mkinputs (i_arready i) (i_rgo i) (i_awready i) (i_wready i) (i_bgo i) (i_wr i) (i_widx i) (i_wdata i) (i_ar i) (kreg_index KRstatus).

Lemma cy_status i s: asks_status i s -> cy i s = cy (at_status i) s.
Proof.
  unfold asks_status. intros A. unfold UrsaCTPort.cy, step. f_equal. unfold cregs_next.
  change (accept _ (at_status i) s) with (accept _ i s). destruct (accept _ i s); [rewrite (A eq_refl)|]; reflexivity.
Qed.

(** One clock cycle of it: the unit still waits, or has its first cycle. *)
Lemma begin_cycle i s e: at_begin s e -> i_wr i = false -> in_ok i -> asks_status i s ->
  let s' := cy i s in
  s_b _ s' = mkslave None None None /\
  if ce _ vw reread s
  then port_rel d (s_u _ s') (ncyc d (given _ vw s) e) /\ r_busy (s_r _ s') = false /\ idle s'
  else at_begin s' e.
Proof.
  intros AB NW IO AS s'. pose proof AB as [ID PR F PO X WA SA]. pose proof ID as [IF ID2 A1 A2 A3 BU].
  pose proof (begin_posted s e AB) as P0. pose proof (begin_needs s e AB) as N0. pose proof (begin_ce s e AB) as CE. pose proof (begin_view s e AB) as [VK VS].
  assert (W0: wr _ i s = false) by (unfold wr; rewrite NW; reflexivity).
  assert (B': s_b _ s' = mkslave None None None).
  { change (s_b _ s') with (slave_next _ i s). unfold slave_next, rdone, bdone. rewrite A1, A2, A3, BU, IF. cbn. rewrite !andb_false_r. reflexivity. }
  split; [exact B'|].
  assert (R': s_r _ s' = if run _ vw reread s then mkregs IDLE none cleared (Z.eqb (V e KRstatus) 1) (r_cur (s_r _ s)) (r_addr (s_r _ s)) (r_wdat (s_r _ s)) (r_size (s_r _ s)) (r_second (s_r _ s)) (r_low (s_r _ s)) (r_arv (s_r _ s)) (r_awv (s_r _ s)) (r_wv (s_r _ s)) else s_r _ s).
  { change (s_r _ s') with (regs_next _ vw (kd_stores d) reread i s). unfold regs_next. rewrite IF, W0, P0, N0, VS. reflexivity. }
  destruct (ce _ vw reread s) eqn:C.
  - rewrite <- CE in R'. split; [|rewrite R'; cbn; split; [apply Z.eqb_neq; exact (proj2 F) | constructor; rewrite ?R'; auto]].
    apply (one_ticks d BO hold reread i s e NW IO X PR C). destruct (start_cycle e (given _ vw s) F) as (x & K & _). rewrite K. discriminate.
  - rewrite <- CE in R'.
    assert (PR': port_rel d (s_u _ s') e) by (apply (one_waits d BO hold reread i s e); auto; rewrite IF; discriminate).
    constructor; auto.
    + constructor; rewrite ?R'; auto.
    + rewrite R'. exact PO.
    + exact (idx_next _ _ _ _ _ _ i s IO X).
    + intros H. change (s_c _ s') with (cregs_next _ vw hold reread i s) in *. unfold cregs_next in *. cbn [c_waiting c_reading c_idx] in *.
      destruct (accept _ i s) eqn:AC; [exact (AS AC)|]. apply WA. destruct (latch _ vw reread s) eqn:L; [|destruct H; [auto | discriminate]].
      left. unfold latch in L. apply andb_prop in L. exact (proj1 L).
    + intros RE. assert (L: latch _ vw reread s = true) by exact RE.
      assert (J: c_idx (s_c _ s) = kreg_index KRstatus) by (apply WA; left; unfold latch in L; apply andb_prop in L; exact (proj1 L)).
      etransitivity; [exact (one_latches d BO hold reread i s e NW IO X PR J (fun H => False_ind _ (diff_false_true (eq_trans (eq_sym C) H))))|]. unfold UrsaBusPort.rval. rewrite (proj1 F). reflexivity.
Qed.

(** ** Two runs *)

(** Both units have got START, with the same public registers.  Of the
    rest, only what the CPU does now has to be the same. *)
Record starting (s1 s2: sys U) : Prop := {
  sg_units: exists e1 e2, at_begin s1 e1 /\ at_begin s2 e2 /\ same_pub e1 e2;
  sg_wait: c_waiting (s_c _ s1) = c_waiting (s_c _ s2);
  sg_read: c_reading (s_c _ s1) = c_reading (s_c _ s2);
  sg_held: c_waiting (s_c _ s1) = true -> c_held (s_c _ s1) = c_held (s_c _ s2)
}.

(** The memory's bus has the same timing, and the CPU asks for the status
    in the same cycles. *)
Record same_bus (i1 i2: inputs) : Prop := {
  sb_ar: i_arready i1 = i_arready i2; sb_r: i_rgo i1 = i_rgo i2;
  sb_aw: i_awready i1 = i_awready i2; sb_w: i_wready i1 = i_wready i2; sb_b: i_bgo i1 = i_bgo i2;
  sb_rd: i_ar i1 = i_ar i2
}.

(** What the CPU does while the unit works. *)
Record polls (i: inputs) (s: sys U) : Prop := { po_wr: i_wr i = false; po_ok: in_ok i; po_idx: asks_status i s }.

Definition ongoing (s1 s2: sys U) : Prop := starting s1 s2 \/ same s1 s2.

Lemma starting_step i1 i2 s1 s2: starting s1 s2 -> same_bus i1 i2 -> polls i1 s1 -> polls i2 s2 -> ongoing (cy i1 s1) (cy i2 s2).
Proof.
  intros [(e1 & e2 & A1 & A2 & PB) WA RE HE] T [W1 I1 S1] [W2 I2 S2].
  pose proof (begin_latch s1 e1 A1) as L1. pose proof (begin_latch s2 e2 A2) as L2.
  assert (L: latch _ vw reread s1 = latch _ vw reread s2).
  { rewrite L1, L2, <- WA. destruct (c_waiting (s_c _ s1)); [rewrite (HE eq_refl)|]; reflexivity. }
  assert (R: run _ vw reread s1 = run _ vw reread s2).
  { rewrite (begin_run s1 e1 A1), (begin_run s2 e2 A2), <- WA. destruct (c_waiting (s_c _ s1)); [rewrite (HE eq_refl)|]; reflexivity. }
  assert (AC: accept _ i1 s1 = accept _ i2 s2) by (unfold accept; rewrite <- WA, <- RE, (sb_rd _ _ T); reflexivity).
  destruct (begin_cycle i1 s1 e1 A1 W1 I1 S1) as [B1 C1]. destruct (begin_cycle i2 s2 e2 A2 W2 I2 S2) as [B2 C2].
  assert (CE: ce _ vw reread s2 = ce _ vw reread s1) by (rewrite (begin_ce s1 e1 A1), (begin_ce s2 e2 A2); auto). rewrite CE in C2.
  assert (CC: c_waiting (s_c _ (cy i1 s1)) = c_waiting (s_c _ (cy i2 s2)) /\ c_reading (s_c _ (cy i1 s1)) = c_reading (s_c _ (cy i2 s2)) /\
              (c_waiting (s_c _ (cy i1 s1)) = true -> c_held (s_c _ (cy i1 s1)) = c_held (s_c _ (cy i2 s2)))).
  { cbn [UrsaCTPort.cy step s_c]. unfold cregs_next. cbn [c_waiting c_reading c_held]. rewrite <- AC, <- L, <- WA. split; [reflexivity|]. split; [reflexivity|].
    destruct (accept _ i1 s1); [reflexivity|]. destruct (latch _ vw reread s1); [discriminate|]. intros W. rewrite (HE W). reflexivity. }
  destruct CC as (CW & CR & CH).
  destruct (ce _ vw reread s1) eqn:C.
  - right. destruct C1 as (P1 & Y1 & D1). destruct C2 as (P2 & Y2 & D2). destruct D1 as [F1 N1 V1 V2 V3 _], D2 as [F2 N2 V4 V5 V6 _].
    rewrite (begin_ce s1 e1 A1) in C. pose proof C as C'. rewrite (begin_run s1 e1 A1) in C'. apply andb_prop in C'. destruct C' as [W0 H0]. apply negb_true_iff in H0.
    assert (LA: latch _ vw reread s1 = false) by (rewrite L1, W0, H0; reflexivity).
    assert (AN: accept _ i1 s1 = false) by (unfold accept; rewrite W0, andb_false_r; reflexivity).
    assert (SC: s_c _ (cy i1 s1) = s_c _ (cy i2 s2)).
    { cbn [UrsaCTPort.cy step s_c]. unfold cregs_next. rewrite <- AC, <- L, <- WA, AN, LA, (HE W0), (ab_wait _ _ A1 (or_introl W0)), (ab_wait _ _ A2) by (left; congruence). reflexivity. }
    destruct (start_together e1 e2 (given _ vw s1) (given _ vw s2) (ab_fresh _ _ A1) (ab_fresh _ _ A2) PB) as (q & IN & Q).
    constructor.
    + rewrite F1. exists q, (ncyc d (given _ vw s1) e1), (ncyc d (given _ vw s2) e2).
      split; [apply (proj2 (ct_points _ _ _ _ OK)); auto|]. split; [exact Q|]. split; [rewrite Y1; discriminate | auto].
    + constructor; try congruence. unfold live. rewrite F1, V1, V2, V3. discriminate.
    + exact SC.
    + rewrite B1, B2. repeat split.
    + apply idx_next; [exact I1 | exact (ab_ix _ _ A1)].
    + intros X. exfalso. change (c_reading (s_c _ (cy i1 s1))) with (latch _ vw reread s1) in X. congruence.
  - left. constructor; auto. exists e1, e2. auto.
Qed.

Lemma same_timing_of i1 i2 s1 s2: same_bus i1 i2 -> polls i1 s1 -> polls i2 s2 -> same_timing (at_status i1) (at_status i2).
Proof.
  intros [T1 T2 T3 T4 T5 T6] [W1 [I1 _] _] [W2 [I2 _] _]. constructor; auto; split; auto; unfold ix; cbn; lia.
Qed.

Theorem ongoing_step i1 i2 s1 s2: ongoing s1 s2 -> same_bus i1 i2 -> polls i1 s1 -> polls i2 s2 -> same_data d y reread s1 s2 -> ongoing (cy i1 s1) (cy i2 s2).
Proof.
  intros [S|S] T P1 P2 SD; [apply starting_step; auto|]. right. rewrite (cy_status i1 s1 (po_idx _ _ P1)), (cy_status i2 s2 (po_idx _ _ P2)).
  apply (same_step d y c pub OK BO RO NF hold reread); [exact S | exact (same_timing_of _ _ _ _ T P1 P2) | exact SD].
Qed.

Theorem ongoing_seen s1 s2: ongoing s1 s2 -> seen d s1 reread = seen d s2 reread.
Proof.
  intros [S|S]; [|exact (same_seen d y c RO NF reread s1 s2 S)].
  destruct S as [(e1 & e2 & A1 & A2 & _) WA RE HE]. unfold seen.
  rewrite (begin_ce s1 e1 A1), (begin_ce s2 e2 A2), (begin_run s1 e1 A1), (begin_run s2 e2 A2), <- WA, <- RE.
  pose proof (ab_idle _ _ A1) as [F1 _ V1 V2 V3 _]. pose proof (ab_idle _ _ A2) as [F2 _ V4 V5 V6 _]. rewrite F1, F2, V1, V2, V3, V4, V5, V6. f_equal.
  - destruct (c_waiting (s_c _ s1)); [rewrite (HE eq_refl)|]; reflexivity.
  - destruct (c_reading (s_c _ s1)) eqn:R; [|reflexivity]. rewrite (ab_wait _ _ A1 (or_intror R)), (ab_wait _ _ A2) by (right; congruence).
    rewrite (ab_says _ _ A1 R), (ab_says _ _ A2) by congruence. reflexivity.
Qed.

(** From START on: whatever the calls before have left in the unit and in
    its wrapper.  ([same_data]: of the loads that the user declares public;
    nothing if there are none.) *)
Theorem ct_start s1 s2 inp1 inp2: starting s1 s2 ->
  let st1 := steps U (ucyc_of d) vw (kd_stores d) hold reread inp1 s1 in
  let st2 := steps U (ucyc_of d) vw (kd_stores d) hold reread inp2 s2 in
  (forall n, same_bus (inp1 n) (inp2 n) /\ polls (inp1 n) (st1 n) /\ polls (inp2 n) (st2 n) /\ same_data d y reread (st1 n) (st2 n)) ->
  forall n, seen d (st1 n) reread = seen d (st2 n) reread.
Proof.
  intros SG st1 st2 T n. apply ongoing_seen. induction n as [|n IH]; [left; exact SG|]. destruct (T n) as (T1 & T2 & T3 & T4). exact (ongoing_step _ _ _ _ IH T1 T2 T3 T4).
Qed.

End DESIGN.

End ORDER.
