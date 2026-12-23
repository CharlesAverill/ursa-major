(** * Ursa Major: the bus port, in the netlist

    [UrsaBusPort] gives a unit a register port, as part of its design.
    Here: the netlist of that design does, in a clock cycle, what the
    theorems say of the unit and the CPU: a clock cycle of the unit
    ([port_tick]), the write of a register ([port_write]), or nothing
    ([port_idle]).  In each case it latches a register for the CPU to
    read, with its value before the cycle. *)

From Stdlib Require Import ZArith Lia List Bool.
From Koika Require Import Vect Environments TypedSemantics.
From compcert Require Import Coqlib.
From compcert.ursa Require Import KIR KIRwf UrsaUnit UrsaBits KIRtoKoika KoikaUnit UrsaNetlist UrsaBusPort.
Local Open Scope Z_scope.

(** ** Designs that can have a port *)

(** The rule does not use the codes of the bus words, and the registers
    have indices that fit.  ursa-hwgen checks this of every design. *)
Definition free_code (f: Z) : bool := negb (Z.eqb f bus_ctl) && negb (Z.eqb f bus_dat).

Fixpoint free_e (e: kexpr) : bool :=
  match e with
  | KEconst _ _ | KEread _ => true
  | KEunop _ e1 => free_e e1
  | KEbinop _ e1 e2 => free_e e1 && free_e e2
  | KEmux c e1 e2 => free_e c && free_e e1 && free_e e2
  | KEext f e1 e2 => free_code f && free_e e1 && free_e e2
  end.

Fixpoint free_a (a: kaction) : bool :=
  match a with
  | KAskip => true
  | KAwrite _ e => free_e e
  | KAseq a1 a2 => free_a a1 && free_a a2
  | KAif c a1 a2 => free_e c && free_a a1 && free_a a2
  end.

Definition bus_ok (d: kdesign) : bool :=
  kd_wf d && free_a (kd_rule d) && forallb (fun p => Z.ltb (16 + Zpos p) (2 ^ 31)) (kd_regs d)
  && Nat.leb (kd_pc_width d) 64.

Section DESIGN.

Variable d: kdesign.
Notation W := (kreg_width d).
Notation B := (bus_design d).

(** What the unit's own rule can see: its registers, and the answers of
    the adapter. *)
Definition vis (r: kreg) : bool := match r with KRext f _ _ => free_code f | _ => kd_mapped d r end.

Lemma mapped_vis r: kd_mapped d r = true -> vis r = true.
Proof. destruct r; auto. discriminate. Qed.

Lemma vis_eval st1 st2 e: (forall r, vis r = true -> st1 r = st2 r) ->
  wf_kexpr W (kd_mapped d) e = true -> free_e e = true -> eval_kexpr W st1 e = eval_kexpr W st2 e.
Proof.
  intros AG. induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2];
    cbn [free_e wf_kexpr eval_kexpr]; intros WF F;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X; destruct X end.
  - reflexivity.
  - rewrite AG; auto using mapped_vis.
  - rewrite IH1; auto.
  - rewrite IH1, IH2; auto.
  - rewrite IHc, IH1, IH2; auto.
  - rewrite IH1, IH2 by auto. rewrite AG; auto.
Qed.

(** The bus words do not affect it. *)
Lemma vis_exec st1 st2: (forall r, vis r = true -> st1 r = st2 r) ->
  forall a w s1 s2, wf_kaction W (kd_mapped d) a = true -> free_a a = true -> (forall r, vis r = true -> s1 r = s2 r) ->
  match exec_kaction W st1 w s1 a, exec_kaction W st2 w s2 a with
  | Some (w1, t1), Some (w2, t2) => w1 = w2 /\ (forall r, vis r = true -> t1 r = t2 r)
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros AG. induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; intros w s1 s2 WF F S; cbn [wf_kaction free_a exec_kaction] in *.
  - auto.
  - apply andb_prop in WF. destruct WF as [_ WF]. destruct (in_dec kreg_eq r w); [exact I|]. split; [reflexivity|].
    intros r0 V. rewrite (vis_eval st1 st2 e AG WF F). destruct (kreg_eq r0 r); auto.
  - apply andb_prop in WF. destruct WF as [W1 W2]. apply andb_prop in F. destruct F as [F1 F2].
    specialize (IH1 w s1 s2 W1 F1 S).
    destruct (exec_kaction W st1 w s1 a1) as [[w1 t1]|], (exec_kaction W st2 w s2 a1) as [[w2 t2]|]; try contradiction; [|exact I].
    destruct IH1 as [<- T]. apply IH2; auto.
  - apply andb_prop in WF. destruct WF as [WF W2]. apply andb_prop in WF. destruct WF as [Wc W1].
    apply andb_prop in F. destruct F as [F F2]. apply andb_prop in F. destruct F as [Fc F1].
    rewrite (vis_eval st1 st2 c AG Wc Fc). destruct (Z.eqb _ 0); [apply IH2 | apply IH1]; auto.
Qed.

Lemma vis_kcycle st1 st2: (forall r, vis r = true -> st1 r = st2 r) -> kd_wf d = true -> free_a (kd_rule d) = true ->
  match kcycle W (kd_rule d) st1, kcycle W (kd_rule d) st2 with
  | Some s1, Some s2 => forall r, vis r = true -> s1 r = s2 r | None, None => True | _, _ => False end.
Proof.
  intros AG WF F. pose proof (vis_exec _ _ AG (kd_rule d) nil st1 st2 WF F AG) as X. unfold kcycle.
  destruct (exec_kaction W st1 nil st1 (kd_rule d)) as [[w1 t1]|], (exec_kaction W st2 nil st2 (kd_rule d)) as [[w2 t2]|];
    try contradiction; [exact (proj2 X) | exact I].
Qed.

(** *** The registers of the two designs *)

Lemma kmap_is_mapped d0 r i: kmap d0 r = Some i -> kd_mapped d0 r = true.
Proof.
  intros M. destruct r; auto; [|rewrite kmap_ext in M; discriminate].
  pose proof (kmap_pos _ _ _ M) as P. pose proof (index_to_nat_bounded i) as L. rewrite P in L. cbn in L.
  destruct (pos_of r (kd_regs d0)) as [k|] eqn:E; [|lia]. apply pos_of_nth in E. apply nth_error_In in E.
  cbn. apply existsb_exists. exists r. split; [exact E | apply Pos.eqb_refl].
Qed.

Lemma mapped_bus r: kd_mapped B r = true -> kd_mapped d r = true \/ r = KRpseudo (rdreg d).
Proof.
  destruct r; auto. cbn. rewrite existsb_app. intros E. apply orb_prop in E. destruct E as [E|E]; auto.
  cbn in E. rewrite orb_false_r in E. apply Pos.eqb_eq in E. subst. auto.
Qed.

Lemma mapped_mono r: kd_mapped d r = true -> kd_mapped B r = true.
Proof. destruct r; auto. cbn. rewrite existsb_app. intros ->. reflexivity. Qed.

Lemma wf_e_mono (m1 m2: kreg -> bool) e: (forall r, m1 r = true -> m2 r = true) ->
  wf_kexpr W m1 e = true -> wf_kexpr W m2 e = true.
Proof.
  intros M. induction e as [w v|r0|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [wf_kexpr]; intros WF; auto;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X; destruct X end;
    repeat (apply andb_true_intro; split); auto.
Qed.

Lemma wf_a_mono (m1 m2: kreg -> bool) a: (forall r, m1 r = true -> m2 r = true) ->
  wf_kaction W m1 a = true -> wf_kaction W m2 a = true.
Proof.
  intros M. induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [wf_kaction]; intros WF; auto;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X; destruct X end;
    repeat (apply andb_true_intro; split); auto; eapply wf_e_mono; eauto.
Qed.

Hypothesis OK: bus_ok d = true.

Lemma ok_wf: kd_wf d = true.
Proof. unfold bus_ok in OK. rewrite !andb_true_iff in OK. tauto. Qed.
Lemma ok_free: free_a (kd_rule d) = true.
Proof. unfold bus_ok in OK. rewrite !andb_true_iff in OK. tauto. Qed.
Lemma ok_small p: In p (kd_regs d) -> small (KRpseudo p).
Proof.
  unfold bus_ok in OK. rewrite !andb_true_iff in OK. destruct OK as [[_ X] _]. rewrite forallb_forall in X. intros IN.
  specialize (X p IN). apply Z.ltb_lt in X. unfold small. rewrite two_power_nat_equiv. cbn [kreg_index]. change (Z.of_nat 31) with 31. lia.
Qed.

Lemma wport_wf l: (forall r, In r l -> kd_mapped B r = true) -> wf_kaction W (kd_mapped B) (wport l) = true.
Proof.
  induction l as [|r l IH]; intros M; [reflexivity|]. cbn [wport fold_right wf_kaction]. fold (wport l).
  rewrite IH by (intros; apply M; right; auto). rewrite (M r (or_introl eq_refl)). reflexivity.
Qed.

Lemma rval_wf r: kd_mapped B r = true -> wf_kexpr W (kd_mapped B) (rvalE r) = true /\ kwidth W (rvalE r) = 64%nat.
Proof. intros M. destruct r; cbn [rvalE wf_kexpr kwidth]; rewrite ?M; split; reflexivity. Qed.

Lemma rtree_wf n: forall k l, (forall r, In r l -> kd_mapped B r = true) ->
  wf_kexpr W (kd_mapped B) (rtree n k l) = true /\ kwidth W (rtree n k l) = 64%nat.
Proof.
  induction n as [|n IH]; intros k l M.
  - destruct l as [|r l]; [split; reflexivity|]. cbn [rtree]. destruct l; apply rval_wf; apply M; left; auto.
  - destruct l as [|r l]; [split; reflexivity|]. destruct l as [|r' l]; [apply rval_wf; apply M; left; auto|].
    set (l0 := r :: r' :: l) in *. cbn [rtree]. unfold l0 at 1 3. fold l0.
    assert (F: forall f, wf_kexpr W (kd_mapped B) (rtree n (S k) (filter f l0)) = true /\ kwidth W (rtree n (S k) (filter f l0)) = 64%nat).
    { intros f. apply IH. intros z IZ. apply filter_In in IZ. apply M. tauto. }
    destruct (F (idx_bit k)) as [A1 A2]. destruct (F (fun r => negb (idx_bit k r))) as [B1 B2].
    destruct (filter (idx_bit k) l0) as [|a la]; [split; [exact B1 | exact B2]|].
    destruct (filter (fun r => negb (idx_bit k r)) l0) as [|b lb]; [split; [exact A1 | exact A2]|].
    split; [|exact A2]. cbn [wf_kexpr kwidth ridxE ctlE zero64]. rewrite A1, B1, A2, B2. reflexivity.
Qed.

Lemma rport_wf l: (forall r, In r l -> kd_mapped B r = true) ->
  wf_kexpr W (kd_mapped B) (rport l) = true /\ kwidth W (rport l) = 64%nat.
Proof. apply rtree_wf. Qed.

Lemma pregs_mapped r: In r (pregs d) -> kd_mapped B r = true.
Proof.
  intros IN. apply pregs_in in IN. destruct IN as (p & -> & IP & _). apply mapped_mono. cbn. apply existsb_exists.
  exists p. split; [exact IP | apply Pos.eqb_refl].
Qed.

(** The design with the port is one that converts to Kôika. *)
Theorem bus_design_wf: kd_wf B = true.
Proof.
  unfold kd_wf. change (kreg_width B) with W. cbn [kd_rule bus_design]. unfold bus_rule. cbn [wf_kaction].
  rewrite wport_wf.
  2: { intros r [<-|[<-|IN]]; auto using pregs_mapped. }
  rewrite (wf_a_mono _ _ _ mapped_mono ok_wf).
  destruct (rport_wf (rregs d)) as [R1 _].
  { intros r [<-|[<-|[<-|[<-|IN]]]]; auto using pregs_mapped. }
  rewrite R1.
  assert (M: kd_mapped B (KRpseudo (rdreg d)) = true).
  { cbn. rewrite existsb_app. cbn. rewrite Pos.eqb_refl, orb_true_r. reflexivity. }
  rewrite M. reflexivity.
Qed.

(** *** A clock cycle of the netlist *)

(** The two units hold the same values. *)
Definition port_rel (e': kenv B) (e: kenv d) : Prop := exists st, krel d st e /\ krel B st e'.

(** The words from outside: the bus's, and the adapter's answers. *)
Definition words (c dt: Z) (xt: Z -> Z -> Z -> Z) : Z -> Z -> Z -> Z :=
  fun f a b => if Z.eqb f bus_ctl then c else if Z.eqb f bus_dat then dt else xt f a b.

(** The control words: a clock cycle of the unit, a write of [idx], or
    neither, and in each case a read of [r]. *)
Definition w_tick (r: Z) : Z := 1 + 2 ^ 33 * r.
Definition w_write (idx r: Z) : Z := 2 + 4 * idx + 2 ^ 33 * r.
Definition w_idle (r: Z) : Z := 2 ^ 33 * r.

(** The fields of a control word. *)
Definition c_ce (c: Z) : Z := mask 1 (Z.shiftr (mask 64 c) 0).
Definition c_we (c: Z) : Z := mask 1 (Z.shiftr (mask 64 c) 1).
Definition c_widx (c: Z) : Z := mask 31 (Z.shiftr (mask 64 c) 2).
Definition c_ridx (c: Z) : Z := mask 31 (Z.shiftr (mask 64 c) 33).

Lemma field x n lo hi c: c = lo + 2 ^ n * (x + 2 ^ 31 * hi) -> 0 <= n <= 33 -> 0 <= lo < 2 ^ n -> 0 <= x < 2 ^ 31 -> 0 <= c < 2 ^ 64 ->
  mask 31 (Z.shiftr (mask 64 c) n) = x.
Proof.
  intros E N L X C. unfold mask. rewrite !two_power_nat_equiv. change (Z.of_nat 64) with 64. change (Z.of_nat 31) with 31.
  rewrite (Z.mod_small c) by lia. rewrite Z.shiftr_div_pow2 by lia. assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  rewrite E, (Z.mul_comm (2 ^ n)), Z.div_add by lia. rewrite (Z.div_small lo) by lia. rewrite Z.add_0_l, (Z.mul_comm (2 ^ 31)), Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

Lemma bit x n lo hi c: c = lo + 2 ^ n * (x + 2 * hi) -> 0 <= n <= 33 -> 0 <= lo < 2 ^ n -> 0 <= x < 2 -> 0 <= c < 2 ^ 64 ->
  mask 1 (Z.shiftr (mask 64 c) n) = x.
Proof.
  intros E N L X C. unfold mask. rewrite !two_power_nat_equiv. change (Z.of_nat 64) with 64. change (Z.of_nat 1) with 1.
  rewrite (Z.mod_small c) by lia. rewrite Z.shiftr_div_pow2 by lia. assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  rewrite E, (Z.mul_comm (2 ^ n)), Z.div_add by lia. rewrite (Z.div_small lo) by lia. rewrite Z.add_0_l, (Z.mul_comm 2).
  change (2 ^ 1) with 2. rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Definition ix (r: Z) : Prop := 0 <= r < 2 ^ 31.

Lemma tick_fields r: ix r -> c_ce (w_tick r) = 1 /\ c_we (w_tick r) = 0 /\ c_ridx (w_tick r) = r.
Proof.
  unfold ix, w_tick, c_ce, c_we, c_ridx. intros R. repeat split.
  - apply (bit 1 0 0 (2 ^ 32 * r)); lia.
  - apply (bit 0 1 1 (2 ^ 31 * r)); lia.
  - apply (field r 33 1 0); lia.
Qed.

Lemma write_fields i r: ix i -> ix r ->
  c_ce (w_write i r) = 0 /\ c_we (w_write i r) = 1 /\ c_widx (w_write i r) = i /\ c_ridx (w_write i r) = r.
Proof.
  unfold ix, w_write, c_ce, c_we, c_widx, c_ridx. intros I R. repeat split.
  - apply (bit 0 0 0 (1 + 2 * i + 2 ^ 32 * r)); lia.
  - apply (bit 1 1 0 (i + 2 ^ 31 * r)); lia.
  - apply (field i 2 2 r); lia.
  - apply (field r 33 (2 + 4 * i) 0); lia.
Qed.

Lemma idle_fields r: ix r -> c_ce (w_idle r) = 0 /\ c_we (w_idle r) = 0 /\ c_ridx (w_idle r) = r.
Proof.
  unfold ix, w_idle, c_ce, c_we, c_ridx. intros R. repeat split.
  - apply (bit 0 0 0 (2 ^ 32 * r)); lia.
  - apply (bit 0 1 0 (2 ^ 31 * r)); lia.
  - apply (field r 33 0 0); lia.
Qed.

(** The register that the port has latched. *)
Definition latched (e': kenv B) : option Z := kget B e' (16 + Zpos (rdreg d)).

(** The register with index [i], if the unit has one, is on the port. *)
Definition idx_on (i: Z) : Prop := forall r, kd_mapped d r = true -> i = kreg_index r -> reach d r = true.

Lemma cycle_state c dt xt st e':
  krel B st e' ->
  (c_we c <> 0 -> idx_on (c_widx c)) ->
  (c_we c = 0 -> c_ce c <> 0 -> kcycle W (kd_rule d) (with_ext xt st) <> None) ->
  exists st', krel B st' (ncyc B (words c dt xt) e') /\
    (forall r, kd_mapped d r = true ->
       st' r = if Z.eqb (c_we c) 0
               then if Z.eqb (c_ce c) 0 then st r
                    else match kcycle W (kd_rule d) (with_ext xt st) with Some s => s r | None => st r end
               else kwrite W st (c_widx c) (mask 64 dt) r) /\
    (forall r, kd_mapped d r = true -> reach d r = true -> c_ridx c = kreg_index r ->
       st' (KRpseudo (rdreg d)) = rval st r).
Proof.
  intros REL WO K. set (stw := with_ext (words c dt xt) st) in *.
  change (c_we c) with (we stw) in *. change (c_ce c) with (ce stw) in *. change (c_widx c) with (widx stw) in *. change (c_ridx c) with (ridx stw) in *.
  assert (AG: forall r, vis r = true -> stw r = with_ext xt st r).
  { intros r V. unfold stw, with_ext, words. destruct r; auto. cbn in V. unfold free_code in V.
    destruct (Z.eqb f bus_ctl); [discriminate|]. destruct (Z.eqb f bus_dat); [discriminate | reflexivity]. }
  pose proof (vis_kcycle _ _ AG ok_wf ok_free) as KK.
  destruct (bus_cycle d stw ok_wf ok_small WO) as (st' & C & S1 & S2).
  { intros E1 E2 N. specialize (K E1 E2). rewrite N in KK. destruct (kcycle W (kd_rule d) (with_ext xt st)); [contradiction | auto]. }
  exists st'. split; [|split].
  - rewrite <- kcyc_ncyc. eapply krel_cycle; [apply bus_design_wf | exact C | reflexivity |].
    intros r i M. rewrite (REL r i M). unfold stw, with_ext. destruct r; auto. rewrite kmap_ext in M. discriminate.
  - intros r M. rewrite (S1 r M). destruct (Z.eqb (we stw) 0).
    + destruct (Z.eqb (ce stw) 0); [unfold stw, with_ext; destruct r; auto; discriminate|].
      destruct (kcycle W (kd_rule d) stw), (kcycle W (kd_rule d) (with_ext xt st)); try contradiction.
      * apply KK. apply mapped_vis; auto.
      * unfold stw, with_ext; destruct r; auto; discriminate.
    + change (dat stw) with (mask 64 dt). rewrite !kwrite_idx. destruct (kreg_of_widx (widx stw)); [unfold kset; destruct (kreg_eq r k); auto|];
        unfold stw, with_ext; destruct r; auto; discriminate.
  - intros r M A E. rewrite (S2 r M A E). unfold rval, stw, with_ext. destruct r; auto; discriminate.
Qed.

(** What the port latches for the CPU: a register, but for the status,
    BUSY as long as a command is waiting. *)
Definition seen (e: kenv d) (idx: Z) (v: Z) : Z :=
  if Z.eqb idx (kreg_index KRstatus)
  then match kget d e (kreg_index KRcmd) with Some c => if Z.eqb c 0 then v else st_busy | None => v end
  else v.

(** The cycle has latched register [r] of [e], as the CPU is to see it. *)
Definition reads_reg (e: kenv d) (r: Z) (after: kenv B) : Prop :=
  forall v, idx_on r -> kget d e r = Some v -> latched after = Some (seen e r v).

Lemma width_64 r: (W r <= 64)%nat.
Proof.
  unfold bus_ok in OK. rewrite !andb_true_iff in OK. destruct OK as [_ X]. apply Nat.leb_le in X.
  destruct r; cbn; unfold ctl_width, data_width; lia.
Qed.

Lemma mask_mask_64 r z: mask (W r) (mask 64 z) = mask (W r) z.
Proof. unfold mask. rewrite !two_power_nat_equiv. apply pow_le_mod. apply width_64. Qed.

Lemma small_mask r st e: krel d st e -> kd_mapped d r = true -> mask 64 (st r) = st r.
Proof.
  intros R M. destruct (kmap d r) as [i|] eqn:K; [|destruct (kmap_mapped d r M K)].
  rewrite <- (R r i K). pose proof (bz_range (getenv (REnv (kn d)) e i)) as B.
  unfold mask. rewrite two_power_nat_equiv. apply Z.mod_small.
  assert (L: (krw d i <= 64)%nat) by (rewrite (kmap_rw _ _ _ K); apply width_64).
  assert (2 ^ Z.of_nat (krw d i) <= 2 ^ Z.of_nat 64) by (apply Z.pow_le_mono_r; lia). split; [apply B|].
  eapply Z.lt_le_trans; [apply B | assumption].
Qed.

Lemma rd_get st e': krel B st e' -> latched e' = Some (st (KRpseudo (rdreg d))).
Proof.
  intros R. unfold latched. apply (kget_ctl B st e' (KRpseudo (rdreg d)) R).
  - cbn. rewrite existsb_app. cbn. rewrite Pos.eqb_refl, orb_true_r. reflexivity.
  - unfold kreg_of_idx. cbn [kreg_index].
    repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
    destruct (Z_lt_dec 16 (16 + Zpos (rdreg d))); [|lia]. do 2 f_equal. lia.
Qed.

Lemma latch_ok st e st' e1 idx:
  krel d st e -> krel B st' e1 ->
  (forall r, kd_mapped d r = true -> reach d r = true -> idx = kreg_index r -> st' (KRpseudo (rdreg d)) = rval st r) ->
  reads_reg e idx e1.
Proof.
  intros RD R' S2 v ON G. rewrite (rd_get _ _ R'). f_equal.
  pose proof (krel_get d st e idx v RD G) as V. rewrite kread_idx in V.
  unfold kget in G. destruct (kreg_of_idx idx) as [r|] eqn:KI; [|discriminate].
  destruct (kmap d r) as [i|] eqn:K; [|discriminate]. pose proof (kmap_is_mapped _ _ _ K) as M.
  assert (IX: idx = kreg_index r).
  { unfold kreg_of_idx in KI. repeat match type of KI with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end;
      try destruct (Z_lt_dec 16 idx); try discriminate; injection KI as <-; cbn [kreg_index]; auto; lia. }
  rewrite (S2 r M (ON r M IX) IX). unfold seen, rval. subst v. pose proof (small_mask r st e RD M) as SM.
  rewrite (kget_ctl d st e KRcmd RD eq_refl eq_refl).
  destruct r; try discriminate; rewrite SM, IX; try reflexivity.
  cbn [kreg_index]. destruct (Z.eqb_spec (16 + Zpos r) 1); [lia | reflexivity].
Qed.

(** A clock cycle of the unit. *)
Theorem port_tick xt st e' e r z: ix r ->
  krel d st e -> kcycle W (kd_rule d) (with_ext xt st) <> None -> port_rel e' e ->
  let after := ncyc B (words (w_tick r) z xt) e' in
  port_rel after (ncyc d xt e) /\ reads_reg e r after.
Proof.
  intros IX RD0 K0 (st1 & RD & RB) after.
  assert (K: kcycle W (kd_rule d) (with_ext xt st1) <> None).
  { assert (AG: forall r, vis r = true -> with_ext xt st r = with_ext xt st1 r).
    { intros r1 V. destruct r1; auto; unfold with_ext; match goal with |- st ?r0 = st1 ?r0 =>
        destruct (kmap d r0) as [i|] eqn:M; [rewrite <- (RD0 _ _ M), <- (RD _ _ M); reflexivity | destruct (kmap_mapped d r0 V M)] end. }
    pose proof (vis_kcycle _ _ AG ok_wf ok_free) as KK. intros N. rewrite N in KK.
    destruct (kcycle W (kd_rule d) (with_ext xt st)); [contradiction | auto]. }
  destruct (tick_fields r IX) as (F1 & F2 & F3).
  destruct (cycle_state (w_tick r) z xt st1 e' RB) as (st' & R' & S1 & S2); [rewrite F2; congruence | exact (fun _ _ => K) |].
  rewrite F1, F2 in S1. rewrite F3 in S2. cbn [Z.eqb] in S1. split; [|eapply latch_ok; eauto].
  exists st'. split; [|exact R'].
  destruct (kcycle W (kd_rule d) (with_ext xt st1)) as [s2|] eqn:C; [|congruence].
  rewrite <- kcyc_ncyc. intros r0 i M.
  assert (X: krel d s2 (kcyc d xt e)).
  { eapply krel_cycle; [apply ok_wf | exact C | reflexivity |]. intros r1 i0 M0. rewrite (RD r1 i0 M0).
    unfold with_ext. destruct r1; auto. rewrite kmap_ext in M0. discriminate. }
  rewrite (X r0 i M). symmetry. apply S1. eapply kmap_is_mapped; eauto.
Qed.

(** A write of the CPU.  The unit does not run. *)
Theorem port_write xt idx r z e' e: ix idx -> ix r -> idx_on idx -> port_rel e' e ->
  let after := ncyc B (words (w_write idx r) z xt) e' in
  port_rel after (kput d e idx z) /\ reads_reg e r after.
Proof.
  intros II IX ON (st & RD & RB) after. destruct (write_fields idx r II IX) as (F1 & F2 & F3 & F4).
  destruct (cycle_state (w_write idx r) z xt st e' RB) as (st' & R' & S1 & S2); [rewrite F3; intros _; exact ON | rewrite F2; discriminate |].
  rewrite F2, F3 in S1. rewrite F4 in S2. cbn [Z.eqb] in S1. split; [|eapply latch_ok; eauto].
  exists st'. split; [|exact R']. intros r0 i M.
  rewrite (krel_put d st e idx z RD r0 i M), (S1 r0 (kmap_is_mapped _ _ _ M)), !kwrite_idx.
  destruct (kreg_of_widx idx) as [r'|]; [|reflexivity]. unfold kset. destruct (kreg_eq r0 r'); [|reflexivity].
  symmetry. apply mask_mask_64.
Qed.

(** Neither: the unit waits. *)
Theorem port_idle xt r z e' e: ix r -> port_rel e' e ->
  let after := ncyc B (words (w_idle r) z xt) e' in
  port_rel after e /\ reads_reg e r after.
Proof.
  intros IX (st & RD & RB) after. destruct (idle_fields r IX) as (F1 & F2 & F3).
  destruct (cycle_state (w_idle r) z xt st e' RB) as (st' & R' & S1 & S2); [rewrite F2; congruence | rewrite F1; congruence |].
  rewrite F1, F2 in S1. rewrite F3 in S2. cbn [Z.eqb] in S1. split; [|eapply latch_ok; eauto].
  exists st'. split; [|exact R']. intros r0 i M. rewrite (RD r0 i M). symmetry. apply S1. eapply kmap_is_mapped; eauto.
Qed.

(** *** Runs *)

(** The netlist with the port, clocked with one pair of bus words and the
    adapter's answers per cycle. *)
Definition prun (l: list (Z -> Z -> Z -> Z)) (e': kenv B) : kenv B := fold_left (fun e w => ncyc B w e) l e'.

Lemma prun_app l1 l2 e': prun (l1 ++ l2) e' = prun l2 (prun l1 e').
Proof. apply fold_left_app. Qed.

Lemma port_reset: (1 <= kd_pc_width d)%nat -> port_rel (kreset B) (kreset d).
Proof. intros P. exists kinit. split; apply krel_reset; auto. Qed.

End DESIGN.
