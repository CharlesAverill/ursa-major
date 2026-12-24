(** * Ursa Major: nothing is left in a unit after a call

    With [HWFast.o_erase] (-fhw-erase) the last cycle of a call writes 0 to
    every pseudo-register.  The theorems about correctness hold with it and
    without: [UrsaXtick.xtick_return] does not say what the registers hold
    then.  That they hold 0 is checked of the design ([erase_ok]), since
    passes come after HWFast.

    [nothing_left]: when the CPU gets the answer DONE, all registers that
    the port can read, but for [ret], are the same in two runs with other
    secrets.  [ret] has the result, until the next call returns. *)

From Stdlib Require Import ZArith Lia List Bool.
From Koika Require Import Vect Environments TypedSemantics.
From compcert Require Import Coqlib Maps AST.
From compcert.ursa Require Import KIR KIRwf KIRopt UrsaUnit UrsaBits KIRtoKoika KoikaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs.
From compcert.ursa Require Import UrsaAdapterData UrsaAdapterFsm UrsaAdapterUnit UrsaCT UrsaCTNet UrsaCTPort UrsaCTStart.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The check *)

Section RULE.

Variable W: kreg -> nat.

(** If the rule runs, it writes the constant [z] to [r]. *)
Fixpoint sure (r: kreg) (z: Z) (a: kaction) : bool :=
  match a with
  | KAskip => false
  | KAwrite r' (KEconst w v) => (if kreg_eq r r' then true else false) && Z.eqb (mask (W r) (mask w v)) z
  | KAwrite _ _ => false
  | KAseq a1 a2 => sure r z a1 || sure r z a2
  | KAif _ a1 a2 => sure r z a1 && sure r z a2
  end.

(** It can write [z] to [r]. *)
Fixpoint may (r: kreg) (z: Z) (a: kaction) : bool :=
  match a with
  | KAskip => false
  | KAwrite r' e =>
      (if kreg_eq r r' then true else false) && match e with KEconst w v => Z.eqb (mask (W r) (mask w v)) z | _ => true end
  | KAseq a1 a2 | KAif _ a1 a2 => may r z a1 || may r z a2
  end.

(** On each path, it does not write DONE to [status], or 0 to all [regs]. *)
Fixpoint clears (regs: list positive) (a: kaction) : bool :=
  match a with
  | KAif _ a1 a2 => clears regs a1 && clears regs a2
  | _ => negb (may KRstatus st_done a) || forallb (fun x => sure (KRpseudo x) 0 a) regs
  end.

Variable st: kstate.

Lemma exec_kept a: forall w s w' s', exec_kaction W st w s a = Some (w', s') -> incl w w' /\ forall r, In r w -> s' r = s r.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [exec_kaction]; intros w s w' s' E.
  - injection E as <- <-. split; [apply incl_refl | auto].
  - destruct (in_dec kreg_eq r w) as [|N]; [discriminate|]. injection E as <- <-. split; [apply incl_tl, incl_refl|].
    intros r0 I. destruct (kreg_eq r0 r); [congruence | reflexivity].
  - destruct (exec_kaction W st w s a1) as [[w1 s1]|] eqn:E1; [|discriminate]. destruct (IH1 _ _ _ _ E1) as [I1 K1], (IH2 _ _ _ _ E) as [I2 K2].
    split; [eapply incl_tran; eauto|]. intros r I. rewrite K2, K1; auto.
  - destruct (Z.eqb _ 0); eauto.
Qed.

Lemma sure_ok r z a: forall w s w' s', sure r z a = true -> exec_kaction W st w s a = Some (w', s') -> In r w' /\ s' r = z.
Proof.
  induction a as [|r0 e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [exec_kaction sure]; intros w s w' s' S E.
  - discriminate.
  - destruct e; try discriminate. apply andb_prop in S. destruct S as [R V]. destruct (kreg_eq r r0) as [<-|]; [|discriminate]. apply Z.eqb_eq in V.
    destruct (in_dec kreg_eq r w); [discriminate|]. injection E as <- <-. split; [left; reflexivity|]. destruct (kreg_eq r r); [exact V | congruence].
  - destruct (exec_kaction W st w s a1) as [[w1 s1]|] eqn:E1; [|discriminate]. destruct (exec_kept _ _ _ _ _ E) as [I K]. apply orb_prop in S. destruct S as [S|S].
    + destruct (IH1 _ _ _ _ S E1) as [J V]. split; [auto | rewrite K; auto].
    + exact (IH2 _ _ _ _ S E).
  - apply andb_prop in S. destruct S. destruct (Z.eqb _ 0); eauto.
Qed.

Lemma may_ok r z a: forall w s w' s', may r z a = false -> exec_kaction W st w s a = Some (w', s') -> s' r = z -> s r = z.
Proof.
  induction a as [|r0 e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [exec_kaction may]; intros w s w' s' S E V.
  - injection E as <- <-. exact V.
  - destruct (in_dec kreg_eq r0 w); [discriminate|]. injection E as <- <-. destruct (kreg_eq r r0) as [<-|]; [|exact V]. exfalso.
    destruct e; try discriminate. cbn [andb eval_kexpr snd] in *. rewrite V, Z.eqb_refl in S. discriminate.
  - destruct (exec_kaction W st w s a1) as [[w1 s1]|] eqn:E1; [|discriminate]. apply orb_false_elim in S. destruct S. eauto.
  - apply orb_false_elim in S. destruct S. destruct (Z.eqb _ 0); eauto.
Qed.

Lemma clears_ok regs a: forall w s w' s', clears regs a = true -> exec_kaction W st w s a = Some (w', s') -> s' KRstatus = st_done ->
  s KRstatus = st_done \/ forall x, In x regs -> s' (KRpseudo x) = 0.
Proof.
  induction a as [|r0 e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; intros w s w' s' S E V.
  4: { cbn [clears exec_kaction] in *. apply andb_prop in S. destruct S. destruct (Z.eqb _ 0); eauto. }
  all: cbn [clears] in S; apply orb_prop in S; destruct S as [S|S]; [left; apply negb_true_iff in S; eapply may_ok; eauto | right; intros x IN; rewrite forallb_forall in S; exact (proj2 (sure_ok _ _ _ _ _ _ _ (S x IN) E))].
Qed.

End RULE.

(** A unit that is DONE, and has a command [k]. *)
Definition at_done (k: Z) : kreg -> option Z := fun r => match r with KRcmd => Some k | KRstatus => Some st_done | _ => None end.

(** The second part: such a unit gets BUSY, or keeps its command. *)
Definition erase_ok (d: kdesign) : bool :=
  let W := kreg_width d in
  clears W (kd_regs d) (kd_rule d) &&
  forallb (fun k => let a := spec W (at_done k) (kd_rule d) in sure W KRstatus st_busy a || negb (may W KRcmd 0 a)) [1; 2; 3].

Section DESIGN.

Variable d: kdesign.
Variable y: policy.
Variable c: list point.
Variable pub: list positive.
Hypothesis OK: ct_check d y c pub = true.
Hypothesis SO: start_ok d = true.
Hypothesis EO: erase_ok d = true.
Hypothesis BO: bus_ok d = true.
Hypothesis RO: reqs_ok d = true.
Hypothesis NF: no_fpu d = true.
Variable hold: Z.
Variable reread: bool.

Notation U := (kenv (bus_design d)).
Notation V := (regs_of d).
Notation vw := (uview_of d).
Notation cy := (cy d hold reread).

(** A cycle that ends DONE and without a command began so, or has cleared
    the registers. *)
Lemma erase_cycle st s: 0 <= st KRcmd < 4 -> kcycle (kreg_width d) (kd_rule d) st = Some s -> s KRstatus = st_done -> s KRcmd = cmd_none ->
  st KRstatus = st_done /\ st KRcmd = cmd_none \/ forall x, In x (kd_regs d) -> s (KRpseudo x) = 0.
Proof.
  intros R K S C. unfold erase_ok in EO. cbv zeta in EO. apply andb_prop in EO. destruct EO as [E1 E2].
  unfold kcycle in K. destruct (exec_kaction _ st nil st (kd_rule d)) as [[w s0]|] eqn:X; [|discriminate]. injection K as ->.
  destruct (clears_ok _ _ _ _ _ _ _ _ E1 X S) as [D|Z0]; [|auto]. left. split; [exact D|].
  destruct (Z.eq_dec (st KRcmd) 0) as [|N]; [assumption|]. exfalso. rewrite forallb_forall in E2.
  specialize (E2 (st KRcmd) ltac:(cbn; lia)). rewrite <- (spec_exec _ (at_done (st KRcmd)) st) in X.
  2: { intros r z A. destruct r; try discriminate; cbn in A; injection A as <-; auto. }
  apply orb_prop in E2. destruct E2 as [E2|E2].
  - destruct (sure_ok _ _ _ _ _ _ _ _ _ E2 X) as [_ B]. rewrite B in S. discriminate.
  - apply negb_true_iff in E2. exact (N (may_ok _ _ _ _ _ _ _ _ _ E2 X C)).
Qed.

(** If the unit [e] is DONE, its pseudo-registers are 0. *)
Definition clean_regs (e: kenv d) : Prop := V e KRstatus = st_done -> V e KRcmd = cmd_none -> forall x, V e (KRpseudo x) = 0.
Definition clean (s: sys U) : Prop := exists e, port_rel d (s_u _ s) e /\ clean_regs e.

Lemma cmd_4 e: 0 <= V e KRcmd < 4.
Proof.
  unfold regs_of. destruct (ctl_mapped d KRcmd I) as [i M]. rewrite M. pose proof (bz_range (getenv (REnv (kn d)) e i)) as B.
  pose proof (kmap_rw _ _ _ M) as Wi. cbn in Wi. change (2 ^ Z.of_nat (krw d i)) with ((fun n => 2 ^ Z.of_nat n) (krw d i)) in B.
  assert (X: (fun n => 2 ^ Z.of_nat n) (krw d i) = 4) by (rewrite Wi; reflexivity). lia.
Qed.

Lemma erase_tick e xt: kcycle (kreg_width d) (kd_rule d) (with_ext xt (V e)) <> None -> ~ (V e KRstatus = st_done /\ V e KRcmd = cmd_none) -> clean_regs (ncyc d xt e).
Proof.
  intros K N S C x. destruct (kcycle _ _ (with_ext xt (V e))) as [s|] eqn:E; [|congruence].
  assert (R: krel d s (ncyc d xt e)).
  { rewrite <- kcyc_ncyc. eapply krel_cycle; [exact (proj1 (ct_points _ _ _ _ OK)) | exact E | reflexivity|].
    intros r0 i M. unfold with_ext. destruct r0; try exact (krel_regs d e _ _ M). rewrite kmap_ext in M. discriminate. }
  rewrite (regs_krel d _ _ _ R) in S. rewrite (regs_krel d _ _ _ R) in C. rewrite (regs_krel d _ _ _ R). destruct (ctl_mapped d KRstatus I) as [i1 M1]. destruct (ctl_mapped d KRcmd I) as [i2 M2]. rewrite M1 in S. rewrite M2 in C.
  destruct (erase_cycle (with_ext xt (V e)) s (cmd_4 e) E S C) as [B|Z0]; [destruct (N B)|].
  destruct (kmap d (KRpseudo x)) as [i|] eqn:M; [|reflexivity]. apply Z0. pose proof (kmap_is_mapped _ _ _ M) as MM.
  cbn in MM. apply existsb_exists in MM. destruct MM as (z & IN & Q). apply Pos.eqb_eq in Q. subst z. exact IN.
Qed.

Theorem clean_step i s1 s2: ongoing d y c pub s1 s2 -> polls d i s1 -> clean s1 -> clean (cy i s1).
Proof.
  intros [S|S] [NW IO AS] (e0 & P0 & C0).
  - destruct S as [(e1 & _ & A1 & _) _ _ _]. destruct (begin_cycle d SO BO hold reread i s1 e1 A1 NW IO AS) as [_ X].
    destruct (ce _ vw reread s1).
    + destruct X as (P & _). eexists. split; [exact P|]. intros S. exfalso.
      rewrite (start_after d y c pub OK SO e1 _ (ab_fresh _ _ _ A1)) in S. destruct (ctl_mapped d KRstatus I) as [i1 M1]. rewrite M1 in S. discriminate.
    + exists e1. split; [exact (ab_port _ _ _ X)|]. intros _ C. rewrite (proj1 (ab_fresh _ _ _ X)) in C. discriminate.
  - pose proof (sm_ix _ _ _ _ _ S) as IX. destruct (sm_units _ _ _ _ _ S) as (p & e1 & e2 & B & P & _ & UN).
    assert (STAY: r_fsm (s_r _ s1) <> NEXT -> r_fsm (s_r _ s1) <> RESUME -> ce _ vw reread s1 = false -> clean (cy i s1)).
    { intros N1 N2 C. exists e0. split; [exact (one_waits d BO hold reread i s1 e0 NW IO IX P0 N1 N2 C) | exact C0]. }
    destruct (r_fsm (s_r _ s1)) eqn:F.
    + destruct (ce _ vw reread s1) eqn:C; [|apply STAY; congruence]. destruct UN as [R1 _].
      destruct (point_runs d y c p (given _ vw s1) (given _ vw s1) e1 e2 B P) as [K1 _].
      exists (ncyc d (given _ vw s1) e1). split; [exact (one_ticks d BO hold reread i s1 e1 NW IO IX R1 C K1)|]. apply erase_tick; [exact K1|].
      intros [D1 D2]. (* it is not clocked then *)
      unfold ce, run in C. rewrite !andb_true_iff in C. destruct C as [[_ PO] [[W J] LA]]. apply negb_true_iff in LA. apply negb_true_iff in PO.
      unfold latch, stopped in LA. cbn [uview_of v_cmd v_status] in LA. rewrite (stB_regs d _ e1 KRcmd R1 eq_refl), (stB_regs d _ e1 KRstatus R1 eq_refl), D1, D2, W, PO, F in LA.
      change (Z.eqb cmd_none 0) with true in LA. change (Z.eqb st_done 1) with false in LA. change (isst IDLE IDLE) with true in LA.
      cbn [negb andb] in LA. rewrite !orb_true_r in LA. discriminate.
    + apply STAY; try discriminate. apply ce_idle. rewrite F. discriminate.
    + apply STAY; try discriminate. apply ce_idle. rewrite F. discriminate.
    + destruct UN as (R1 & _ & (x & X)). eexists. split; [exact (one_writes d BO hold reread i s1 e1 NW IX R1 KRpc (or_introl eq_refl) F)|].
      intros S0. exfalso. rewrite (regs_put d _ KRpc) in S0 by auto. destruct (kreg_eq KRstatus KRpc); [discriminate|].
      unfold stored, posted in X. rewrite S0 in X. rewrite andb_false_r in X. discriminate.
    + destruct UN as (x & _ & R1 & _). eexists. split; [exact (one_writes d BO hold reread i s1 _ NW IX R1 KRcmd (or_intror eq_refl) F)|].
      intros _ C. exfalso. rewrite (regs_put d _ KRcmd) in C by auto. destruct (kreg_eq KRcmd KRcmd); [|congruence]. unfold w_dat in C. rewrite F in C. discriminate.
Qed.

(** The relation of two runs does not say which is the first. *)
Lemma prel_sym p t1 t2: prel p t1 t2 -> prel p t2 t1.
Proof. intros P r. specialize (P r). unfold rrel in *. destruct (at_point p r); [tauto | auto | auto]. Qed.

Lemma stored_same p e1 e2: prel p (V e1) (V e2) -> stored d e2 = stored d e1.
Proof.
  intros P. pose proof (P KRcmd) as Pk. pose proof (P KRstatus) as Ps. pose proof (P KRpc) as Pn. unfold rrel in *. cbn [at_point] in *.
  unfold stored. destruct Pk as [-> ->], Ps as [-> ->]. destruct (p_pc p); [destruct Pn as [-> ->] | rewrite Pn]; reflexivity.
Qed.

Lemma ongoing_sym s1 s2: ongoing d y c pub s1 s2 -> ongoing d y c pub s2 s1.
Proof.
  intros [[(e1 & e2 & A1 & A2 & PB) WA RE HE]|[(p & e1 & e2 & B & P & BC & UN) [F D BY CU AD AR AW WV] C (B1 & B2 & B3) IX LA]]; [left|right].
  - constructor; auto; [|intros W; symmetry; apply HE; congruence]. exists e2, e1. split; [exact A2|]. split; [exact A1|]. intros r I. symmetry. exact (PB r I).
  - constructor.
    + exists p, e2, e1. split; [exact B|]. split; [exact (prel_sym _ _ _ P)|]. rewrite <- BY, <- F. split; [exact BC|]. rewrite (stored_same p e1 e2 P).
      destruct (r_fsm (s_r _ s1)); try tauto. destruct UN as (x & X & R1 & R2). exists x. auto.
    + assert (LV: live (s_r _ s2) = live (s_r _ s1)) by (unfold live; rewrite F, AR, AW, WV; reflexivity).
      constructor; auto; [intros X; symmetry; apply CU; congruence|]. rewrite LV. intros X. destruct (AD X) as (-> & -> & ->). auto.
    + auto.
    + unfold same_slave. rewrite B1, B2, B3. auto.
    + rewrite <- C. exact IX.
    + rewrite <- C. intros X1 X2. symmetry. auto.
Qed.

(** Two units that are DONE: what the port can read of them but [ret]. *)
Theorem clean_same s1 s2: ongoing d y c pub s1 s2 -> r_fsm (s_r _ s1) = IDLE -> clean s1 -> clean s2 ->
  stB d (s_u _ s1) KRstatus = st_done -> stB d (s_u _ s1) KRcmd = cmd_none ->
  forall r, kd_mapped d r = true -> r <> KRret -> stB d (s_u _ s1) r = stB d (s_u _ s2) r.
Proof.
  intros [S|S] F (e1 & P1 & C1) (e2 & P2 & C2) S1 K1 r M N.
  { exfalso. destruct S as [(e & _ & A & _) _ _ _]. rewrite (stB_regs d _ e KRcmd (ab_port _ _ _ A) eq_refl), (proj1 (ab_fresh _ _ _ A)) in K1. discriminate. }
  destruct (sm_units _ _ _ _ _ S) as (p & e3 & e4 & B & P & _ & Q). rewrite F in Q. destruct Q as [R1 R2].
  destruct (view_same d y c RO NF p _ _ _ _ B P R1 R2) as (VK & VS & VP & _). cbn [uview_of v_cmd v_status v_pc] in VK, VS, VP.
  destruct r as [| | | |x|]; try assumption; [congruence | | discriminate].
  pose proof (stB_regs d _ e1 KRstatus P1 eq_refl). pose proof (stB_regs d _ e1 KRcmd P1 eq_refl).
  pose proof (stB_regs d _ e2 KRstatus P2 eq_refl). pose proof (stB_regs d _ e2 KRcmd P2 eq_refl).
  rewrite (stB_regs d _ e1 _ P1 M), (stB_regs d _ e2 _ P2 M), C1, C2 by congruence. reflexivity.
Qed.

End DESIGN.
