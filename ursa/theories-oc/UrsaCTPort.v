(** * Ursa Major: constant time, with the bus

    The unit of [UrsaCTNet], with its bus port, next to the state machine
    of its wrapper ([UrsaAdapterFsm.step]), which stops the unit's clock
    while loads are made, and makes the posted stores.

    [ct_wrapper]: two such systems start with units that have just got
    START, or RESUME after an upcall ([stage]); their memories differ in any
    way.  So it covers the clock cycles from there to the next stop for the
    CPU.  If the bus is
    ready and answers in the same clock cycles in both ([same_timing]: its
    timing does not depend on data), and the CPU only reads the status,
    then in every clock cycle the wires of the bus but for the data, the
    unit's clock enable, and the cycle in which the CPU gets an answer are
    the same, and so is the status that it reads ([seen]). *)

From Stdlib Require Import ZArith Lia List Bool.
From Koika Require Import Vect Environments TypedSemantics.
From compcert Require Import Coqlib Maps AST.
From compcert.ursa Require Import KIR KIRwf KIRopt UrsaUnit UrsaBits KIRtoKoika KoikaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs.
From compcert.ursa Require Import UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaCT UrsaCTNet.
Import ListNotations.
Local Open Scope Z_scope.

Section ORDER.
Context {ORD: load_order}.

(** ** The loads of the circuit with the port are those of the unit *)

Section CODES.

Variable W: kreg -> nat.

Definition bus_code (q: Z * kexpr * kexpr) : Prop := free_code (fst (fst q)) = false.
Definition bus_e (e: kexpr) : Prop := forall q, In q (exts_e e) -> bus_code q.
Definition bus_a (a: kaction) : Prop := forall q, In q (exts_a a) -> bus_code q.

Lemma noext_exts g: hasext g = false -> exts_e g = nil.
Proof.
  induction g; cbn; intros H; auto;
    repeat match goal with X: _ || _ = false |- _ => apply orb_false_elim in X; destruct X end; try discriminate;
    repeat match goal with IH: hasext ?x = false -> _, X: hasext ?x = false |- _ => rewrite (IH X) end; reflexivity.
Qed.

Lemma bus_app l1 l2: (forall q, In q (l1 ++ l2) -> bus_code q) <-> (forall q, In q l1 -> bus_code q) /\ (forall q, In q l2 -> bus_code q).
Proof. split; [intros H; split; intros q I; apply H, in_or_app; auto | intros [H1 H2] q I; apply in_app_or in I; destruct I; auto]. Qed.

Lemma omul_bus e: bus_e e -> bus_e (omul W e).
Proof.
  unfold bus_e. induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [omul exts_e]; intros H; auto.
  - rewrite bus_app in H. destruct H as [H1 H2].
    assert (G: forall q, In q (exts_e (omul W e1) ++ exts_e (omul W e2)) -> bus_code q) by (rewrite bus_app; auto).
    destruct op; try exact G. destruct (Nat.eqb _ 64); [|exact G].
    cbn [mul64 lo32 hi32 exts_e]. rewrite ?app_nil_r. rewrite !bus_app. auto 10.
  - rewrite !bus_app in *. intuition.
  - intros q [<-|I]; [exact (H _ (or_introl eq_refl))|]. revert q I. rewrite bus_app.
    assert (H': forall q, In q (exts_e e1 ++ exts_e e2) -> bus_code q) by (intros; apply H; right; auto). rewrite bus_app in H'. intuition.
Qed.

Lemma gand_noext g c b: hasext g = false -> hasext (gand W g c b) = false.
Proof. intros G. unfold gand. destruct (hasext c) eqn:C; [exact G|]. cbn [hasext]. rewrite G. destruct b; cbn; rewrite C; reflexivity. Qed.

Lemma gexp_bus e: forall g, hasext g = false -> bus_e e -> bus_e (gexp W g e).
Proof.
  unfold bus_e. induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [gexp exts_e]; intros g G H; auto.
  - eapply IH1; eauto.
  - rewrite bus_app in *. destruct H. split; eauto.
  - rewrite !bus_app in *. destruct H as (? & ? & ?). split; [eauto|]. split; [eapply IH1 | eapply IH2]; eauto using gand_noext.
  - intros q [<-|I]; [exact (H (f, e1, e2) (or_introl eq_refl))|]. revert q I. unfold gop. cbn [exts_e]. rewrite (noext_exts g G). cbn [app]. rewrite !app_nil_r, bus_app.
    assert (H': forall q, In q (exts_e e1 ++ exts_e e2) -> bus_code q) by (intros; apply H; right; auto). rewrite bus_app in H'. destruct H'. split; [eapply IH1 | eapply IH2]; eauto.
Qed.

Lemma act_bus a: forall g, hasext g = false -> bus_a a -> bus_a (gact W g (oact W a)).
Proof.
  unfold bus_a. induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [oact gact exts_a]; intros g G H; auto.
  - apply (gexp_bus _ g G), omul_bus. exact H.
  - rewrite bus_app in *. destruct H. split; [eapply IH1 | eapply IH2]; eauto.
  - rewrite !bus_app in *. destruct H as (Hc & H1 & H2).
    split; [apply (gexp_bus _ g G), omul_bus; exact Hc|]. split; [eapply IH1 | eapply IH2]; eauto using gand_noext.
Qed.

End CODES.

Lemma ctlE_bus: forall q, In q (exts_e ctlE) -> bus_code q.
Proof. intros q [<-|[]]. reflexivity. Qed.

Lemma wport_bus l: bus_a (wport l).
Proof.
  unfold bus_a. induction l as [|r l IH]; cbn [wport fold_right exts_a]; [intros q []|]. rewrite bus_app. split; [|exact IH].
  intros q [<-|[<-|[]]]; reflexivity.
Qed.

Lemma rtree_bus n: forall k l, bus_e (rtree n k l).
Proof.
  assert (V: forall r, bus_e (rvalE r)) by (intros r q I; destruct r; destruct I).
  unfold bus_e in *. induction n as [|n IH]; intros k l; destruct l as [|r l]; cbn [rtree]; try (intros q []); destruct l as [|r' l]; try exact (V r).
  destruct (filter (idx_bit k) (r :: r' :: l)); [apply IH|]. destruct (filter (fun r0 => negb (idx_bit k r0)) (r :: r' :: l)); [apply IH|].
  cbn [exts_e]. rewrite !bus_app. split; [exact ctlE_bus | split; apply IH].
Qed.

Lemma port_exts W P a x R q: bus_a P -> bus_e R -> is_load q = true ->
  In q (exts_a (orule W (KAseq (KAif weE P (KAif ceE a KAskip)) (KAwrite x R)))) -> In q (exts_a (orule W a)).
Proof.
  intros BP BR L I. assert (N: bus_code q -> False) by (unfold bus_code, is_load in *; congruence).
  assert (G: hasext (KEconst 1 1) = false) by reflexivity.
  assert (B1: bus_e weE) by exact ctlE_bus. assert (B2: bus_e ceE) by exact ctlE_bus.
  assert (H1: forall b, gand W (KEconst 1 1) (omul W weE) b = KEconst 1 1) by reflexivity.
  assert (H2: forall b, gand W (KEconst 1 1) (omul W ceE) b = KEconst 1 1) by reflexivity.
  unfold orule in *. remember (KEconst 1 1) as g eqn:Hg. clear Hg. remember weE as we eqn:Hw. clear Hw. remember ceE as ce eqn:Hc. clear Hc.
  cbn [oact gact exts_a] in I. rewrite !H1, !H2 in I. rewrite !in_app_iff in I. destruct I as [[I|[I|[I|[I|[]]]]]|I]; [| | |exact I|]; exfalso; apply N.
  - exact (gexp_bus W _ g G (omul_bus W _ B1) q I).
  - exact (act_bus W _ g G BP q I).
  - exact (gexp_bus W _ g G (omul_bus W _ B2) q I).
  - exact (gexp_bus W _ g G (omul_bus W _ BR) q I).
Qed.

Lemma load_wire d q: In q (gates d) -> is_load q = true -> In q (wires d).
Proof.
  unfold gates, wires. replace (kd_rule (bus_design d)) with (bus_rule d) by reflexivity. unfold bus_rule. intros I L.
  apply (port_exts (kreg_width d) (wport (wregs d)) (kd_rule d) (KRpseudo (rdreg d)) (rport (rregs d)) q (wport_bus (wregs d))); [|exact L | exact I].
  unfold rport. apply rtree_bus.
Qed.

(** ** What can be seen on the bus *)

(** The wires in a clock cycle.  Not among them: the data of a read and of
    a write, and what the CPU reads from other registers than [status]. *)
Record bus_wires : Type := mkwires {
  w_enable: bool;                          (**r the unit's clock enable *)
  w_araddr: option Z;                      (**r the address of a read, if valid *)
  w_awaddr: option Z;                      (**r of a write *)
  w_strobe: option Z;                      (**r the bytes that are written *)
  w_rready: bool; w_bready: bool;
  w_answer: bool;                          (**r the CPU's read gets its answer *)
  w_state: option Z                        (**r the answer, if it is a read of [status] *)
}.

Definition seen (d: kdesign) (s: sys (kenv (bus_design d))) (reread: bool) : bus_wires :=
  let r := s_r _ s in
  {| w_enable := ce _ (uview_of d) reread s;
     w_araddr := if r_arv r then Some (word _ s) else None;
     w_awaddr := if r_awv r then Some (word _ s) else None;
     w_strobe := if r_wv r then Some (w_wstrb (r_addr r) (r_size r) (r_second r)) else None;
     w_rready := isst (r_fsm r) READ; w_bready := isst (r_fsm r) WRITE;
     w_answer := c_reading (s_c _ s);
     w_state := if c_reading (s_c _ s) && Z.eqb (c_idx (s_c _ s)) (kreg_index KRstatus) then latched d (s_u _ s) else None |}.

(** The same in both: everything that is no data. *)
Record same_timing (i1 i2: inputs) : Prop := {
  st_ar: i_arready i1 = i_arready i2; st_r: i_rgo i1 = i_rgo i2;
  st_aw: i_awready i1 = i_awready i2; st_w: i_wready i1 = i_wready i2; st_b: i_bgo i1 = i_bgo i2;
  st_wr1: i_wr i1 = false; st_wr2: i_wr i2 = false;       (**r the CPU does not write *)
  st_rd: i_ar i1 = i_ar i2; st_idx: i_aridx i1 = i_aridx i2;
  st_ix1: in_ok i1; st_ix2: in_ok i2
}.

(** The registers of the wrapper: equal, but for the data in transit, and
    for what is left of an earlier transfer. *)
Definition live (r: regs) : bool := negb (isst (r_fsm r) IDLE) || r_arv r || r_awv r || r_wv r.
Record same_regs (r1 r2: regs) : Prop := {
  sr_fsm: r_fsm r1 = r_fsm r2; sr_done: r_done r1 = r_done r2; sr_busy: r_busy r1 = r_busy r2;
  sr_cur: r_fsm r1 = READ -> r_cur r1 = r_cur r2;
  sr_addr: live r1 = true -> r_addr r1 = r_addr r2 /\ r_size r1 = r_size r2 /\ r_second r1 = r_second r2;
  sr_arv: r_arv r1 = r_arv r2; sr_awv: r_awv r1 = r_awv r2; sr_wv: r_wv r1 = r_wv r2
}.

(** What the bus has accepted: equal, but for the data of a write. *)
Definition same_slave (b1 b2: slave) : Prop :=
  sl_rd b1 = sl_rd b2 /\ sl_aw b1 = sl_aw b2 /\ option_map snd (sl_w b1) = option_map snd (sl_w b2).

Section DESIGN.

Variable d: kdesign.
Variable y: policy.
Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d y c pub = true.
Hypothesis BO: bus_ok d = true.
Hypothesis RO: reqs_ok d = true.
Hypothesis NF: no_fpu d = true.
Variable hold: Z.
Variable reread: bool.

Notation U := (kenv (bus_design d)).
Notation V := (regs_of d).
Notation vw := (uview_of d).
Definition cy (i: inputs) (s: sys U) : sys U := step U (ucyc_of d) vw (kd_stores d) hold reread i s.

Definition stored (e: kenv d) : option (Z * positive) := posted d (V e KRcmd) (V e KRstatus) (V e KRpc).

(** The units are at the same point; if the machine makes a store, it is one
    with a posted store, and in [RESUME] the next node is written. *)
Definition units (f: state) (busy: bool) (u1 u2: U) : Prop :=
  exists p e1 e2, bad_point d y c (wires d) p = nil /\ prel p (V e1) (V e2) /\
    (busy = true -> p_status p = st_idle -> p_cmd p = cmd_none) /\
    match f with
    | IDLE | READ => port_rel d u1 e1 /\ port_rel d u2 e2
    | WRITE | NEXT => port_rel d u1 e1 /\ port_rel d u2 e2 /\ exists x, stored e1 = Some x
    | RESUME => exists x, stored e1 = Some x /\
        port_rel d u1 (kput d e1 (kreg_index KRpc) (Zpos (snd x))) /\ port_rel d u2 (kput d e2 (kreg_index KRpc) (Zpos (snd x)))
    end.

Record same (s1 s2: sys U) : Prop := {
  sm_units: units (r_fsm (s_r _ s1)) (r_busy (s_r _ s1)) (s_u _ s1) (s_u _ s2);
  sm_regs: same_regs (s_r _ s1) (s_r _ s2);
  sm_cpu: s_c _ s1 = s_c _ s2;
  sm_bus: same_slave (s_b _ s1) (s_b _ s2);
  sm_ix: ix (c_idx (s_c _ s1));
  sm_status: c_reading (s_c _ s1) = true -> c_idx (s_c _ s1) = kreg_index KRstatus -> latched d (s_u _ s1) = latched d (s_u _ s2)
}.

(** *** The wrapper's view *)

Lemma stB_regs u e r: port_rel d u e -> kd_mapped d r = true -> stB d u r = V e r.
Proof.
  intros (st & R1 & R2) M. rewrite (stB_eq d st u r R2 (mapped_mono d r M)), (regs_krel d st e r R1).
  destruct (kmap d r) eqn:K; [reflexivity | destruct (kmap_mapped d r M K)].
Qed.

(** With the same answers in both, no declaration is needed. *)
Lemma request_same p s1 s2 f a b: bad_point d y c (wires d) p = nil -> prel p s1 s2 -> In (f, a, b) (wires d) ->
  wf_kexpr (kreg_width d) (kd_mapped d) a = true -> hasext a = false ->
  eval_kexpr (kreg_width d) s1 a = eval_kexpr (kreg_width d) s2 a.
Proof.
  intros B P IN WF H. set (xt := fun _ _ _: Z => 0).
  assert (X: forall s, eval_kexpr (kreg_width d) (with_ext xt s) a = eval_kexpr (kreg_width d) s a).
  { intros s. apply (noext_eval (kreg_width d) (kd_mapped d)); [|exact WF | exact H]. intros r M. destruct r; try reflexivity. discriminate. }
  rewrite <- (X s1), <- (X s2). refine (proj1 (point_requests d y c p B _ _ (prel_ext p _ _ xt xt P) _ f a b IN)).
  intros g a0 b0 _ Ea Eb. cbn [eval_kexpr with_ext]. rewrite Ea, Eb. reflexivity.
Qed.

Lemma view_same p u1 u2 e1 e2: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) -> port_rel d u1 e1 -> port_rel d u2 e2 ->
  v_cmd (vw u1) = v_cmd (vw u2) /\ v_status (vw u1) = v_status (vw u2) /\ v_pc (vw u1) = v_pc (vw u2) /\ v_reqs (vw u1) = v_reqs (vw u2).
Proof.
  intros B P R1 R2. pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in *. cbn [at_point] in *.
  cbn [uview_of v_cmd v_status v_pc v_reqs]. rewrite !(stB_regs u1 e1), !(stB_regs u2 e2) by auto.
  split; [destruct Pk; congruence|]. split; [destruct Ps; congruence|]. split; [destruct (p_pc p); [destruct Pn; congruence | exact Pn]|].
  unfold args. apply map_ext_in. intros [[f a] b] IN. apply load_in, filter_In in IN. destruct IN as [IN L]. cbn [fst snd].
  destruct (gate_ok d RO NF _ _ _ IN L) as (_ & WF & H & _).
  rewrite (noext_eval (kreg_width d) _ (stB d u1) (V e1) a (fun r M => stB_regs u1 e1 r R1 M) WF H).
  rewrite (noext_eval (kreg_width d) _ (stB d u2) (V e2) a (fun r M => stB_regs u2 e2 r R2 M) WF H).
  rewrite (request_same p _ _ f a b B P (load_wire d _ IN L) WF H). reflexivity.
Qed.

(** The control signals. *)
Lemma ctl_same s1 s2: same s1 s2 ->
  latch _ vw reread s1 = latch _ vw reread s2 /\ run _ vw reread s1 = run _ vw reread s2 /\ ce _ vw reread s1 = ce _ vw reread s2 /\
  (r_fsm (s_r _ s1) = IDLE -> UrsaAdapterFsm.posted _ vw s1 = UrsaAdapterFsm.posted _ vw s2 /\ needed _ vw s1 = needed _ vw s2 /\
     v_status (vw (s_u _ s1)) = v_status (vw (s_u _ s2))).
Proof.
  intros [(p & e1 & e2 & B & P & _ & UN) [F D BY _ _ _ _ _] C _ _ _].
  assert (I: r_fsm (s_r _ s1) = IDLE -> v_cmd (vw (s_u _ s1)) = v_cmd (vw (s_u _ s2)) /\ v_status (vw (s_u _ s1)) = v_status (vw (s_u _ s2)) /\
             v_pc (vw (s_u _ s1)) = v_pc (vw (s_u _ s2)) /\ v_reqs (vw (s_u _ s1)) = v_reqs (vw (s_u _ s2))).
  { intros E. rewrite E in UN. destruct UN. eapply view_same; eauto. }
  unfold ce, run, latch, stopped, partial, needed, UrsaAdapterFsm.posted. rewrite <- F, <- D, <- BY, <- C.
  destruct (state_eq (r_fsm (s_r _ s1)) IDLE) as [E|E].
  - destruct (I E) as (-> & -> & _ & ->). repeat (split; [reflexivity|]); auto.
  - assert (X: isst (r_fsm (s_r _ s1)) IDLE = false) by (unfold isst; destruct (state_eq _ IDLE); [contradiction | reflexivity]).
    rewrite X, !andb_false_r. cbn [andb]. repeat (split; [reflexivity|]). contradiction.
Qed.

(** *** One clock cycle *)

Lemma point_run p xt s: bad_point d y c (wires d) p = nil -> prel p s s -> kcycle (kreg_width d) (kd_rule d) (with_ext xt s) <> None.
Proof.
  intros B P. destruct (point_cycle d y c p B _ _ (prel_ext p _ _ xt xt P) (fun f a b _ _ _ => eq_refl)) as (x1 & x2 & q & K1 & _). rewrite K1. discriminate.
Qed.

Lemma prel_self p s1 s2: prel p s1 s2 -> prel p s1 s1 /\ prel p s2 s2.
Proof. intros P. split; intros r; specialize (P r); unfold rrel in *; destruct (at_point p r); intuition auto. Qed.

Lemma point_runs p xt1 xt2 e1 e2: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) ->
  kcycle (kreg_width d) (kd_rule d) (with_ext xt1 (V e1)) <> None /\ kcycle (kreg_width d) (kd_rule d) (with_ext xt2 (V e2)) <> None.
Proof. intros B P. destruct (prel_self _ _ _ P). split; apply (point_run p); auto. Qed.

Lemma ctl_on r: r = KRpc \/ r = KRcmd -> idx_on d (kreg_index r).
Proof. intros R r0 M E. destruct r0; auto. exfalso. unfold kreg_index in E. destruct R; subst r; lia. Qed.

(** What the machine does to one unit. *)
Section ONE.

Variable i: inputs.
Variable s: sys U.
Variable e: kenv d.
Hypothesis NW: i_wr i = false.
Hypothesis IO: in_ok i.
Hypothesis IX: ix (c_idx (s_c _ s)).
Hypothesis PR: port_rel d (s_u _ s) e.

Definition u' : U := s_u _ (cy i s).
Lemma u'_eq: u' = ucyc_of d (w_ctl _ vw reread i s) (w_dat _ vw (kd_stores d) i s) (given _ vw s) (s_u _ s).
Proof. reflexivity. Qed.

Lemma no_wr: wr _ i s = false.
Proof. unfold wr. rewrite NW. reflexivity. Qed.
Lemma ce_idle: r_fsm (s_r _ s) <> IDLE -> ce _ vw reread s = false.
Proof. intros N. unfold ce, isst. destruct (state_eq _ IDLE); [contradiction | reflexivity]. Qed.

Lemma one_waits: r_fsm (s_r _ s) <> NEXT -> r_fsm (s_r _ s) <> RESUME -> ce _ vw reread s = false -> port_rel d u' e.
Proof.
  intros N1 N2 C. destruct (w_ctl_fields U vw reread i s IO IX) as (C1 & C2 & _).
  assert (WE: we _ i s = false) by (unfold we; rewrite no_wr; destruct (r_fsm (s_r _ s)); try contradiction; reflexivity).
  rewrite C, WE in *. rewrite u'_eq. apply port_idle_any; auto.
Qed.

Lemma one_ticks: ce _ vw reread s = true -> kcycle (kreg_width d) (kd_rule d) (with_ext (given _ vw s) (V e)) <> None ->
  port_rel d u' (ncyc d (given _ vw s) e).
Proof.
  intros C K. destruct (w_ctl_fields U vw reread i s IO IX) as (C1 & C2 & _).
  assert (F: r_fsm (s_r _ s) = IDLE) by (destruct (state_eq (r_fsm (s_r _ s)) IDLE); [auto | rewrite ce_idle in C by auto; discriminate]).
  assert (WE: we _ i s = false) by (unfold we; rewrite no_wr, F; reflexivity).
  rewrite C, WE in *. rewrite u'_eq. eapply port_tick_any; eauto using krel_regs.
Qed.

Lemma one_writes r: r = KRpc \/ r = KRcmd -> r_fsm (s_r _ s) = (match r with KRpc => NEXT | _ => RESUME end) ->
  port_rel d u' (kput d e (kreg_index r) (w_dat _ vw (kd_stores d) i s)).
Proof.
  intros R F.
  assert (WE: we _ i s = true) by (unfold we; rewrite no_wr, F; destruct R; subst; reflexivity).
  assert (C: ce _ vw reread s = false) by (apply ce_idle; rewrite F; destruct R; subst; discriminate).
  assert (WI: widx _ i s = kreg_index r) by (unfold widx; rewrite F; destruct R; subst; reflexivity).
  rewrite u'_eq, (port_word U vw reread i s IX C WE), WI. unfold ucyc_of.
  apply (port_write d BO); [destruct R; subst; unfold ix; cbn; lia | exact IX | | exact PR].
  apply ctl_on. exact R.
Qed.

(** If the CPU reads the status, this is what the port latches. *)
Lemma one_latches: c_idx (s_c _ s) = kreg_index KRstatus ->
  (ce _ vw reread s = true -> kcycle (kreg_width d) (kd_rule d) (with_ext (given _ vw s) (V e)) <> None) ->
  latched d u' = Some (UrsaBusPort.rval (V e) KRstatus).
Proof.
  intros J K. destruct (w_ctl_fields U vw reread i s IO IX) as (C1 & C2 & C3 & C4). destruct PR as (st & RD & RB).
  assert (E: forall r, kd_mapped d r = true -> st r = V e r).
  { intros r M. rewrite (regs_krel d st e r RD). destruct (kmap d r) eqn:X; [reflexivity | destruct (kmap_mapped d r M X)]. }
  destruct (cycle_state d BO (w_ctl _ vw reread i s) (w_dat _ vw (kd_stores d) i s) (given _ vw s) st (s_u _ s) RB) as (st' & R' & _ & S2).
  - intros _. rewrite C3. unfold widx. rewrite no_wr. destruct (r_fsm (s_r _ s)); try (apply (ctl_on KRcmd); auto). apply (ctl_on KRpc); auto.
  - rewrite C1. destruct (ce _ vw reread s) eqn:C; [|cbn; congruence]. intros _ _ N. specialize (K eq_refl).
    pose proof (vis_kcycle d (with_ext (given _ vw s) st) (with_ext (given _ vw s) (V e))) as KK. rewrite N in KK.
    destruct (kcycle _ _ (with_ext _ (V e))); [|congruence]. apply KK; [|exact (ok_wf d BO) | exact (ok_free d BO)].
    intros r M. unfold with_ext. destruct r; auto.
  - unfold u'. cbn [cy step s_u]. unfold ucyc_of. rewrite (rd_get d _ _ R'). f_equal.
    rewrite (S2 KRstatus eq_refl eq_refl); [|rewrite C4; exact J]. unfold UrsaBusPort.rval. rewrite !E by reflexivity. reflexivity.
Qed.

End ONE.

(** The loads that the user declares public have the same data: in a clock
    cycle of the units, the answers that the two wrappers give to them are
    the same.  Without such a declaration this says nothing ([no_data]). *)
Definition same_data (s1 s2: sys U) : Prop :=
  ce _ vw reread s1 = true -> forall e, port_rel d (s_u _ s1) e -> same_loads d y (given _ vw s1) (given _ vw s2) e.

Lemma no_data s1 s2: y_loads y = nil -> same_data s1 s2.
Proof. intros H _ e _ f a b IN. rewrite H in IN. destruct IN. Qed.

Lemma units_step i1 i2 s1 s2: same s1 s2 -> same_timing i1 i2 -> same_data s1 s2 -> units (r_fsm (s_r _ (cy i1 s1))) (r_busy (s_r _ (cy i1 s1))) (s_u _ (cy i1 s1)) (s_u _ (cy i2 s2)).
Proof.
  intros SM T SD. destruct (ctl_same s1 s2 SM) as (_ & RN & CE & ID). destruct SM as [(p & e1 & e2 & B & P & BC & UN) SR SC SB IX _].
  destruct T as [_ _ _ _ _ W1 W2 _ _ I1 I2]. pose proof (sr_fsm _ _ SR) as F.
  assert (IX2: ix (c_idx (s_c _ s2))) by (rewrite <- SC; exact IX).
  assert (OKP: forall q, In q c -> bad_point d y c (wires d) q = nil) by (intros q IN; apply (proj2 (ct_points _ _ _ _ OK)); auto).
  change (s_u _ (cy i1 s1)) with (u' i1 s1). change (s_u _ (cy i2 s2)) with (u' i2 s2).
  change (s_r _ (cy i1 s1)) with (regs_next _ vw (kd_stores d) reread i1 s1).
  unfold regs_next. rewrite (no_wr i1 s1 W1).
  destruct (r_fsm (s_r _ s1)) eqn:FS.
  - (* IDLE *)
    destruct UN as [R1 R2]. destruct (ID eq_refl) as (PO & NE & ST). clear ID.
    destruct (ce _ vw reread s1) eqn:C.
    + (* the unit has a clock cycle *)
      destruct (tick_together d y c pub OK p e1 e2 (given _ vw s1) (given _ vw s2) B P (SD C e1 R1)) as (q & IN & Q & Q0).
      destruct (point_runs p (given _ vw s1) (given _ vw s2) e1 e2 B P) as [K1 K2].
      assert (X: UrsaAdapterFsm.posted _ vw s1 = false /\ run _ vw reread s1 = true /\ needed _ vw s1 = None).
      { unfold ce in C. rewrite !andb_true_iff in C. destruct C as [[[_ C1] C2] C3]. apply negb_true_iff in C2.
        destruct (needed _ vw s1); [discriminate | auto]. }
      destruct X as (-> & -> & ->). cbn [r_fsm r_busy units].
      exists q, (ncyc d (given _ vw s1) e1), (ncyc d (given _ vw s2) e2).
      split; [auto|]. split; [exact Q|]. split; [auto|].
      split; [apply one_ticks | apply one_ticks]; auto.
    + (* it waits *)
      assert (R1': port_rel d (u' i1 s1) e1) by (apply one_waits; auto; rewrite FS; discriminate).
      assert (R2': port_rel d (u' i2 s2) e2) by (apply one_waits; auto; rewrite <- F; discriminate).
      destruct (UrsaAdapterFsm.posted _ vw s1) eqn:PS; cbn [r_fsm r_busy].
      * exists p, e1, e2. split; [exact B|]. split; [exact P|]. split; [exact BC|]. split; [exact R1'|]. split; [exact R2'|].
        unfold UrsaAdapterFsm.posted in PS. apply andb_prop in PS. destruct PS as [BY Z0]. apply Z.eqb_eq in Z0. cbn [uview_of v_status] in Z0.
        rewrite (stB_regs _ e1 KRstatus R1 eq_refl) in Z0. pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. unfold rrel in Pk, Ps. cbn [at_point] in Pk, Ps.
        assert (S0: p_status p = st_idle) by (rewrite <- (proj1 Ps); exact Z0). pose proof (BC BY S0) as K0.
        destruct (point_store d y c p B _ _ P K0 S0) as (n & sz & nx & Q & PP & _). exists (sz, nx). unfold stored.
        pose proof (P KRpc) as Pn. unfold rrel in Pn. cbn [at_point] in Pn. rewrite Q in Pn. rewrite (proj1 Pk), (proj1 Ps), (proj1 Pn), K0, S0. exact PP.
      * assert (ST': forall f, f = IDLE \/ f = READ -> units f (r_busy (s_r _ s1)) (u' i1 s1) (u' i2 s2)).
        { intros f [->| ->]; exists p, e1, e2; (split; [exact B|]); (split; [exact P|]); (split; [exact BC|]); auto. }
        destruct (run _ vw reread s1) eqn:RUN; [destruct (needed _ vw s1) as [[[k n] a]|] eqn:N|].
        -- apply ST'; auto.
        -- exfalso. unfold ce in C. rewrite FS, N, PS, RUN in C. discriminate.
        -- rewrite FS. apply ST'; auto.
  - (* READ *)
    destruct UN as [R1 R2].
    assert (R1': port_rel d (u' i1 s1) e1) by (apply one_waits; auto; [rewrite FS; discriminate | rewrite FS; discriminate | apply ce_idle; rewrite FS; discriminate]).
    assert (R2': port_rel d (u' i2 s2) e2) by (apply one_waits; auto; [rewrite <- F; discriminate | rewrite <- F; discriminate | apply ce_idle; rewrite <- F; discriminate]).
    destruct (rvalid _ i1 s1); [destruct (again _ s1)|]; exists p, e1, e2; cbn [r_fsm r_busy]; (split; [exact B|]); (split; [exact P|]); (split; [exact BC|]); auto.
  - (* WRITE *)
    destruct UN as (R1 & R2 & X0).
    assert (R1': port_rel d (u' i1 s1) e1) by (apply one_waits; auto; [rewrite FS; discriminate | rewrite FS; discriminate | apply ce_idle; rewrite FS; discriminate]).
    assert (R2': port_rel d (u' i2 s2) e2) by (apply one_waits; auto; [rewrite <- F; discriminate | rewrite <- F; discriminate | apply ce_idle; rewrite <- F; discriminate]).
    destruct (bvalid _ i1 s1); [destruct (again _ s1)|]; exists p, e1, e2; cbn [r_fsm r_busy]; (split; [exact B|]); (split; [exact P|]); (split; [exact BC|]); auto.
  - (* NEXT *)
    destruct UN as (R1 & R2 & [sz nx] & X0).
    destruct (view_same p _ _ _ _ B P R1 R2) as (_ & _ & VP & _).
    assert (SN: snd (st_case (kd_stores d) (vw (s_u _ s1))) = Zpos nx).
    { unfold st_case. unfold stored, posted in X0. cbn [uview_of v_pc]. rewrite (stB_regs _ e1 KRpc R1 eq_refl).
      destruct (_ && _); [|discriminate]. destruct (find _ (kd_stores d)) as [[? [[? ?] ?]]|]; [|discriminate]. injection X0 as _ <-. reflexivity. }
    assert (SN2: snd (st_case (kd_stores d) (vw (s_u _ s2))) = Zpos nx).
    { rewrite <- SN. unfold st_case. rewrite <- VP. destruct (find _ (kd_stores d)) as [[? [[? ?] ?]]|]; [reflexivity | congruence]. }
    exists p, e1, e2. split; [exact B|]. split; [exact P|]. split; [exact BC|]. exists (sz, nx). split; [exact X0|]. cbn [snd].
    pose proof (one_writes i1 s1 e1 W1 IX R1 KRpc (or_introl eq_refl) FS) as Y1.
    pose proof (one_writes i2 s2 e2 W2 IX2 R2 KRpc (or_introl eq_refl) (eq_sym F)) as Y2.
    unfold w_dat in Y1, Y2. rewrite FS, SN in Y1. rewrite <- F, SN2 in Y2. auto.
  - (* RESUME *)
    destruct UN as (x & X0 & R1 & R2).
    destruct (store_together d y c p e1 e2 x B P X0) as (_ & q & IN & Q).
    pose proof (one_writes i1 s1 _ W1 IX R1 KRcmd (or_intror eq_refl) FS) as Y1.
    pose proof (one_writes i2 s2 _ W2 IX2 R2 KRcmd (or_intror eq_refl) (eq_sym F)) as Y2.
    unfold w_dat in Y1, Y2. rewrite FS in Y1. rewrite <- F in Y2.
    exists q. eexists. eexists. split; [apply OKP, IN|]. split; [exact Q|]. split; [discriminate|]. cbn [r_fsm]. auto.
Qed.

Lemma posted_stored s1 p e1 e2: bad_point d y c (wires d) p = nil -> prel p (V e1) (V e2) ->
  (r_busy (s_r _ s1) = true -> p_status p = st_idle -> p_cmd p = cmd_none) ->
  port_rel d (s_u _ s1) e1 -> UrsaAdapterFsm.posted _ vw s1 = true -> exists x, stored e1 = Some x.
Proof.
  intros B P BC R1 PS.
  unfold UrsaAdapterFsm.posted in PS. apply andb_prop in PS. destruct PS as [BY Z0]. apply Z.eqb_eq in Z0. cbn [uview_of v_status] in Z0.
  rewrite (stB_regs _ e1 KRstatus R1 eq_refl) in Z0. pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. unfold rrel in Pk, Ps. cbn [at_point] in Pk, Ps.
  assert (S0: p_status p = st_idle) by (rewrite <- (proj1 Ps); exact Z0). pose proof (BC BY S0) as K0.
  destruct (point_store d y c p B _ _ P K0 S0) as (n & sz & nx & Q & PP & _). exists (sz, nx). unfold stored.
  pose proof (P KRpc) as Pn. unfold rrel in Pn. cbn [at_point] in Pn. rewrite Q in Pn. rewrite (proj1 Pk), (proj1 Ps), (proj1 Pn), K0, S0. exact PP.
Qed.

Ltac flds := cbn [r_fsm r_done r_busy r_cur r_addr r_size r_second r_arv r_awv r_wv].

Lemma regs_step i1 i2 s1 s2: same s1 s2 -> same_timing i1 i2 -> same_regs (s_r _ (cy i1 s1)) (s_r _ (cy i2 s2)).
Proof.
  intros SM T. destruct (ctl_same s1 s2 SM) as (_ & RN & _ & ID). destruct SM as [(p & e1 & e2 & B & P & BC & UN) SR SC SB _ _].
  destruct T as [T1 T2 T3 T4 T5 W1 W2 _ _ _ _]. destruct SB as (B1 & B2 & B3).
  assert (B3': isS (sl_w (s_b _ s1)) = isS (sl_w (s_b _ s2))) by (destruct (sl_w (s_b _ s1)), (sl_w (s_b _ s2)); auto; discriminate).
  assert (RV: rvalid _ i1 s1 = rvalid _ i2 s2) by (unfold rvalid; rewrite T2, B1; reflexivity).
  assert (BV: bvalid _ i1 s1 = bvalid _ i2 s2) by (unfold bvalid; rewrite T5, B2, B3'; reflexivity).
  assert (AG: r_fsm (s_r _ s1) <> IDLE -> again _ s1 = again _ s2).
  { intros N. destruct (sr_addr _ _ SR) as (E1 & E2 & E3); [|unfold again; rewrite E1, E2, E3; reflexivity].
    unfold live, isst. destruct (state_eq _ IDLE); [contradiction | reflexivity]. }
  cbn [cy step s_r]. unfold regs_next. rewrite (no_wr i1 s1 W1), (no_wr i2 s2 W2), <- RV, <- BV, <- RN, <- T1, <- T3, <- T4.
  destruct SR as [F D BY CU AD AR AW WV]. rewrite <- F.
  destruct (r_fsm (s_r _ s1)) eqn:FS.
  - destruct (ID eq_refl) as (<- & <- & <-). destruct (UrsaAdapterFsm.posted _ vw s1) eqn:PO.
    + destruct UN as [R1 R2]. destruct (view_same p _ _ _ _ B P R1 R2) as (_ & _ & VP & _).
      assert (SZ': snd (fst (st_case (kd_stores d) (vw (s_u _ s1)))) = snd (fst (st_case (kd_stores d) (vw (s_u _ s2))))).
      { unfold st_case. rewrite <- VP. destruct (find _ (kd_stores d)) as [[? [[? ?] ?]]|]; reflexivity. }
      assert (AD': v_ret (vw (s_u _ s1)) = v_ret (vw (s_u _ s2))).
      { cbn [uview_of v_ret]. rewrite (stB_regs _ e1 KRret R1 eq_refl), (stB_regs _ e2 KRret R2 eq_refl).
        assert (UD: exists x, stored e1 = Some x) by exact (posted_stored s1 p e1 e2 B P BC R1 PO).
        destruct UD as [x X]. exact (proj1 (store_together d y c p e1 e2 x B P X)). }
      rewrite AD', SZ'. constructor; flds; auto. discriminate.
    + destruct (run _ vw reread s1); [|constructor; auto; congruence].
      destruct (needed _ vw s1) as [[[k n] a]|]; constructor; flds; auto; try discriminate.
      unfold live. flds. intros LV. apply AD. unfold live. rewrite FS. exact LV.
  - rewrite <- (AG ltac:(discriminate)). destruct (AD ltac:(unfold live; rewrite FS; reflexivity)) as (A1 & A2 & A3). specialize (CU eq_refl).
    destruct (rvalid _ i1 s1); [destruct (again _ s1)|]; constructor; flds; auto; rewrite ?AR, ?D, ?CU; auto; discriminate.
  - rewrite <- (AG ltac:(discriminate)). destruct (AD ltac:(unfold live; rewrite FS; reflexivity)) as (A1 & A2 & A3).
    destruct (bvalid _ i1 s1); [destruct (again _ s1)|]; constructor; flds; auto; rewrite ?AW, ?WV; auto; discriminate.
  - destruct (AD ltac:(unfold live; rewrite FS; reflexivity)) as (A1 & A2 & A3). constructor; flds; auto; discriminate.
  - destruct (AD ltac:(unfold live; rewrite FS; reflexivity)) as (A1 & A2 & A3). constructor; flds; auto; discriminate.
Qed.

Lemma bus_step i1 i2 s1 s2: same s1 s2 -> same_timing i1 i2 -> same_slave (s_b _ (cy i1 s1)) (s_b _ (cy i2 s2)).
Proof.
  intros [_ SR _ (B1 & B2 & B3) _ _] [T1 T2 T3 T4 T5 _ _ _ _ _ _]. destruct SR as [F D BY CU AD AR AW WV].
  assert (B3': isS (sl_w (s_b _ s1)) = isS (sl_w (s_b _ s2))) by (destruct (sl_w (s_b _ s1)), (sl_w (s_b _ s2)); auto; discriminate).
  assert (RD: rdone _ i1 s1 = rdone _ i2 s2) by (unfold rdone, rvalid; rewrite T2, B1, F; reflexivity).
  assert (BD: bdone _ i1 s1 = bdone _ i2 s2) by (unfold bdone, bvalid; rewrite T5, B2, B3', F; reflexivity).
  unfold same_slave. cbn [cy step s_b]. unfold slave_next, word. rewrite RD, BD, T1, T3, T4, B1, B2. cbn [sl_rd sl_aw sl_w].
  assert (LV: r_arv (s_r _ s1) = true \/ r_awv (s_r _ s1) = true \/ r_wv (s_r _ s1) = true -> live (s_r _ s1) = true).
  { unfold live. intros [-> |[-> | ->]]; rewrite ?orb_true_r; reflexivity. }
  rewrite <- AR, <- AW, <- WV.
  split; [destruct (r_arv (s_r _ s1)); [destruct (AD (LV ltac:(auto))) as (-> & _ & ->)|]; reflexivity|].
  split; [destruct (r_awv (s_r _ s1)); [destruct (AD (LV ltac:(auto))) as (-> & _ & ->)|]; reflexivity|].
  destruct (r_wv (s_r _ s1)); cbn [andb]; [destruct (i_wready i2); [destruct (AD (LV ltac:(auto))) as (-> & -> & ->); reflexivity|]|];
    (destruct (bdone _ i2 s2); [reflexivity | exact B3]).
Qed.

Lemma cpu_step i1 i2 s1 s2: same s1 s2 -> same_timing i1 i2 -> s_c _ (cy i1 s1) = s_c _ (cy i2 s2).
Proof.
  intros SM T. destruct (ctl_same s1 s2 SM) as (L & _). pose proof (sm_cpu _ _ SM) as C. pose proof (st_rd _ _ T) as A1. pose proof (st_idx _ _ T) as A2.
  cbn [cy step s_c]. unfold cregs_next, accept. rewrite L, C, A1, A2. reflexivity.
Qed.

Lemma status_step i1 i2 s1 s2: same s1 s2 -> same_timing i1 i2 ->
  c_reading (s_c _ (cy i1 s1)) = true -> c_idx (s_c _ (cy i1 s1)) = kreg_index KRstatus -> latched d (s_u _ (cy i1 s1)) = latched d (s_u _ (cy i2 s2)).
Proof.
  intros SM T L J. destruct SM as [(p & e1 & e2 & B & P & _ & UN) SR SC _ IX _]. destruct T as [_ _ _ _ _ W1 W2 _ _ I1 I2].
  cbn [cy step s_c cregs_next c_reading] in L.
  assert (J': c_idx (s_c _ s1) = kreg_index KRstatus).
  { cbn [cy step s_c cregs_next c_idx] in J. unfold accept in J. unfold latch in L. apply andb_prop in L. destruct L as [L _].
    rewrite L in J. cbn [negb] in J. rewrite !andb_false_r in J. exact J. }
  assert (IX2: ix (c_idx (s_c _ s2))) by (rewrite <- SC; exact IX).
  assert (J2: c_idx (s_c _ s2) = kreg_index KRstatus) by (rewrite <- SC; exact J').
  destruct (point_runs p (given _ vw s1) (given _ vw s2) e1 e2 B P) as [K1 K2].
  assert (Pk: V e1 KRcmd = V e2 KRcmd) by (pose proof (P KRcmd) as X; destruct X; congruence).
  assert (Ps: V e1 KRstatus = V e2 KRstatus) by (pose proof (P KRstatus) as X; destruct X; congruence).
  assert (NC: r_fsm (s_r _ s1) = RESUME -> ce _ vw reread s1 = false /\ ce _ vw reread s2 = false).
  { intros F. split; apply ce_idle; [rewrite F; discriminate | rewrite <- (sr_fsm _ _ SR), F; discriminate]. }
  change (latched d (u' i1 s1) = latched d (u' i2 s2)).
  destruct (r_fsm (s_r _ s1)) eqn:F; [destruct UN as (R1 & R2) | destruct UN as (R1 & R2) | destruct UN as (R1 & R2 & _) | destruct UN as (R1 & R2 & _) | destruct UN as (x & _ & R1 & R2)];
    try (rewrite (one_latches i1 s1 e1), (one_latches i2 s2 e2) by auto; unfold UrsaBusPort.rval; rewrite Pk, Ps; reflexivity).
  destruct (NC eq_refl) as [N1 N2].
  rewrite (one_latches i1 s1 _ W1 I1 IX R1 J' ltac:(congruence)), (one_latches i2 s2 _ W2 I2 IX2 R2 J2 ltac:(congruence)).
  unfold UrsaBusPort.rval. rewrite !(regs_put d _ KRpc) by auto.
  repeat match goal with |- context [kreg_eq ?a ?b] => destruct (kreg_eq a b); [discriminate|] end. rewrite Pk, Ps. reflexivity.
Qed.

Lemma same_step i1 i2 s1 s2: same s1 s2 -> same_timing i1 i2 -> same_data s1 s2 -> same (cy i1 s1) (cy i2 s2).
Proof.
  intros SM T SD. constructor.
  - apply units_step; auto.
  - apply regs_step; auto.
  - apply cpu_step; auto.
  - apply bus_step; auto.
  - apply idx_next; [apply T | apply SM].
  - apply status_step; auto.
Qed.

(** ** The theorem *)

(** The units are at the same step of two runs of [UrsaCTNet.ct_run]: they
    have just got START, or RESUME after an upcall. *)
Definition stage (e1 e2: kenv d) : Prop :=
  exists xs1 xs2 f1 f2 N, started d pub (f1 O) (f2 O) /\ is_run d y xs1 f1 N /\ is_run d y xs2 f2 N /\ same_service d y xs1 xs2 f1 f2 N /\
    e1 = f1 N /\ e2 = f2 N.

(** So they are, and the machines make no transfer. *)
Record wrapped (s1 s2: sys U) : Prop := {
  wr_units: exists e1 e2, port_rel d (s_u _ s1) e1 /\ port_rel d (s_u _ s2) e2 /\ stage e1 e2 /\
              (r_busy (s_r _ s1) = true -> V e1 KRstatus <> st_idle);   (**r the last cycle was no store's *)
  wr_fsm: r_fsm (s_r _ s1) = IDLE;
  wr_regs: same_regs (s_r _ s1) (s_r _ s2);
  wr_cpu: s_c _ s1 = s_c _ s2;
  wr_reading: c_reading (s_c _ s1) = false;
  wr_bus: same_slave (s_b _ s1) (s_b _ s2);
  wr_ix: ix (c_idx (s_c _ s1))
}.

Lemma wrapped_same s1 s2: wrapped s1 s2 -> same s1 s2.
Proof.
  intros [(e1 & e2 & R1 & R2 & ST & BU) F SR SC RE SB IX]. constructor; auto; [|congruence]. rewrite F.
  destruct ST as (xs1 & xs2 & f1 & f2 & N & ST & Q1 & Q2 & SS & -> & ->).
  destruct (run_together d y c pub OK xs1 xs2 f1 f2 N ST Q1 Q2 SS N (le_n _)) as (p & IN & _ & P). exists p, (f1 N), (f2 N).
  split; [apply (proj2 (ct_points _ _ _ _ OK)); auto|]. split; [exact P|]. split; [|auto].
  intros BY S0. exfalso. apply (BU BY). rewrite (proj1 (P KRstatus)). exact S0.
Qed.

(** What can be seen of it. *)
Lemma same_seen s1 s2: same s1 s2 -> seen d s1 reread = seen d s2 reread.
Proof.
  intros SM. destruct (ctl_same _ _ SM) as (_ & _ & CE & _). pose proof (sm_status _ _ SM) as L. pose proof (sm_cpu _ _ SM) as C.
  destruct (sm_regs _ _ SM) as [F D BY CU AD AR AW WV].
  assert (LV: r_arv (s_r _ s1) = true \/ r_awv (s_r _ s1) = true \/ r_wv (s_r _ s1) = true -> live (s_r _ s1) = true).
  { unfold live. intros [-> |[-> | ->]]; rewrite ?orb_true_r; reflexivity. }
  unfold seen, word. rewrite CE, <- F, <- AR, <- AW, <- WV, <- C. f_equal.
  - destruct (r_arv (s_r _ s1)); [destruct (AD (LV ltac:(auto))) as (-> & _ & ->)|]; reflexivity.
  - destruct (r_awv (s_r _ s1)); [destruct (AD (LV ltac:(auto))) as (-> & _ & ->)|]; reflexivity.
  - destruct (r_wv (s_r _ s1)); [destruct (AD (LV ltac:(auto))) as (-> & -> & ->)|]; reflexivity.
  - destruct (c_reading (s_c _ s1)) eqn:RE; [|reflexivity]. destruct (Z.eqb_spec (c_idx (s_c _ s1)) (kreg_index KRstatus)) as [J|]; [|reflexivity].
    cbn [andb]. rewrite (L eq_refl J). reflexivity.
Qed.

(** Two runs of the wrapper, on any memories, whose bus has the same
    timing: what can be seen of a clock cycle is the same. *)
Theorem ct_wrapper s1 s2 inp1 inp2: wrapped s1 s2 -> (forall n, same_timing (inp1 n) (inp2 n)) ->
  let st1 := steps U (ucyc_of d) vw (kd_stores d) hold reread inp1 s1 in
  let st2 := steps U (ucyc_of d) vw (kd_stores d) hold reread inp2 s2 in
  forall n, (forall m, (m < n)%nat -> same_data (st1 m) (st2 m)) -> seen d (st1 n) reread = seen d (st2 n) reread.
Proof.
  intros WR T st1 st2 n SD. apply same_seen.
  induction n as [|n IH]; [exact (wrapped_same _ _ WR)|]. exact (same_step _ _ _ _ (IH (fun m L => SD m (Nat.lt_lt_succ_r _ _ L))) (T n) (SD n (Nat.lt_succ_diag_r n))).
Qed.

End DESIGN.

End ORDER.
