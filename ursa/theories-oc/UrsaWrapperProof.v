(** * Ursa Major: the wrapper's design does [step]

    One clock cycle of the KIR design [UrsaWrapper.wrap] is one step of
    the machine of the theorems: [wrap_step] for [UrsaAdapterFsm.step],
    [wrap_step1] for [UrsaOneAnswer.step1].  The relation [rel] says which
    register of the design holds which field of the machine; [wired] says
    what is on the design's inputs.  UrsaWrapperNet takes this down to the
    netlist. *)

Require Import Coqlib Axioms AST Memdata.
Require Import KIR KIRwf RTLtoKIRproof UrsaFlat UrsaBusNet UrsaAdapterData UrsaAdapterFsm UrsaOneAnswer UrsaWrapper.
Require UrsaCircuit KIRtoKoika.
From Stdlib Require Import Btauto.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Actions that write no register twice *)

Section AFTER.

Variable W: kreg -> nat.
Variable st: kstate.

(** The registers after an action, whatever was written before. *)
Fixpoint after (s: kstate) (a: kaction) : kstate :=
  match a with
  | KAskip => s
  | KAwrite r e => fun r' => if kreg_eq r' r then mask (W r) (snd (eval_kexpr W st e)) else s r'
  | KAseq a b => after (after s a) b
  | KAif c a b => if Z.eqb (snd (eval_kexpr W st c)) 0 then after s b else after s a
  end.

Lemma once_after a: forall l w s, once a = Some l -> (forall r, In r l -> ~ In r w) ->
  exists w', exec_kaction W st w s a = Some (w', after s a) /\ (forall r, In r w' -> In r w \/ In r l).
Proof.
  induction a as [|r e|a IHa b IHb|c a IHa b IHb]; intros l w s O D; cbn [once] in O; cbn [exec_kaction after].
  - exists w. auto.
  - inv O. destruct (in_dec kreg_eq r w) as [I|_]; [destruct (D r (or_introl eq_refl) I)|]. eexists. split; [reflexivity|]. cbn. tauto.
  - destruct (once a) as [l1|]; [|discriminate]. destruct (once b) as [l2|]; [|discriminate]. destruct (forallb _ l1) eqn:F; inv O.
    rewrite forallb_forall in F. destruct (IHa l1 w s eq_refl) as (w1 & E1 & I1). { intros r I. apply D, in_or_app. auto. }
    destruct (IHb l2 w1 (after s a) eq_refl) as (w2 & E2 & I2).
    { intros r I X. destruct (I1 r X) as [Y|Y]; [apply (D r); [apply in_or_app|]; auto|]. specialize (F r Y). destruct (in_dec kreg_eq r l2); [discriminate | auto]. }
    exists w2. rewrite E1, E2. split; [reflexivity|]. intros r I. rewrite in_app_iff. destruct (I2 r I) as [X|X]; [destruct (I1 r X)|]; auto.
  - destruct (once a) as [l1|]; [|discriminate]. destruct (once b) as [l2|]; [|discriminate]. inv O.
    destruct (Z.eqb _ 0).
    + destruct (IHb l2 w s eq_refl) as (w' & E & I). { intros r X. apply D, in_or_app. auto. }
      exists w'. split; [exact E|]. intros r X. rewrite in_app_iff. destruct (I r X); auto.
    + destruct (IHa l1 w s eq_refl) as (w' & E & I). { intros r X. apply D, in_or_app. auto. }
      exists w'. split; [exact E|]. intros r X. rewrite in_app_iff. destruct (I r X); auto.
Qed.

(** The action does not write [r]. *)
Fixpoint nw (r: kreg) (a: kaction) : Prop :=
  match a with KAskip => True | KAwrite r' _ => r <> r' | KAseq a b | KAif _ a b => nw r a /\ nw r b end.

Lemma nw_after r a: forall s, nw r a -> after s a r = s r.
Proof.
  induction a as [|r' e|a IHa b IHb|c a IHa b IHb]; intros s N; cbn [nw after] in *; auto.
  - destruct (kreg_eq r r'); [contradiction | reflexivity].
  - destruct N. rewrite IHb, IHa; auto.
  - destruct N. destruct (Z.eqb _ 0); auto.
Qed.

Lemma nw_acts r l: (forall a, In a l -> nw r a) -> nw r (acts l).
Proof. induction l as [|a l IH]; intros H; cbn; [exact I|]. split; [apply H; left; auto | apply IH; intros; apply H; right; auto]. Qed.

Lemma nw_loads r f n: (forall k, (k < n)%nat -> nw r (f k)) -> nw r (loads f n).
Proof. intros H. apply nw_acts. intros a I. apply in_map_iff in I. destruct I as (k & <- & I). apply in_seq in I. apply H. lia. Qed.

(** Of a list of actions, the one that writes [r]. *)
Lemma after_one r k l: forall m s, In k (seq m (length l)) -> (forall j, In j (seq m (length l)) -> j <> k -> nw r (nth (j - m) l KAskip)) ->
  exists s', s' r = s r /\ after s (acts l) r = after s' (nth (k - m) l KAskip) r.
Proof.
  induction l as [|a l IH]; intros m s I N; [destruct I|]. cbn [length seq] in I, N. cbn [acts fold_right after]. fold (acts l).
  destruct (Nat.eq_dec k m) as [->|NE].
  - rewrite Nat.sub_diag. exists s. split; [reflexivity|]. apply nw_after. apply nw_acts. intros b J. apply (In_nth _ _ KAskip) in J. destruct J as (j & L & <-).
    specialize (N (S (m + j)) ltac:(right; apply in_seq; lia) ltac:(lia)). replace (S (m + j) - m)%nat with (S j) in N by lia. exact N.
  - destruct I as [E|I]; [congruence|]. pose proof I as I'. apply in_seq in I'.
    destruct (IH (S m) (after s a) I) as (s' & E & A).
    { intros j J NJ. pose proof J as J'. apply in_seq in J'. specialize (N j (or_intror J) NJ). replace (j - m)%nat with (S (j - S m)) in N by lia. exact N. }
    exists s'. split.
    + rewrite E. apply nw_after. specialize (N m (or_introl eq_refl) ltac:(auto)). rewrite Nat.sub_diag in N. exact N.
    + rewrite A. replace (k - m)%nat with (S (k - S m)) by lia. reflexivity.
Qed.

Lemma nth_map_seq {A} (f: nat -> A) d n k: (k < n)%nat -> nth k (map f (seq 0 n)) d = f k.
Proof. intros L. rewrite nth_indep with (d' := f O) by (rewrite length_map, length_seq; exact L). rewrite map_nth, seq_nth by exact L. reflexivity. Qed.

Lemma after_loads r f n k s: (k < n)%nat -> (forall j, (j < n)%nat -> j <> k -> nw r (f j)) ->
  exists s', s' r = s r /\ after s (loads f n) r = after s' (f k) r.
Proof.
  intros L N. unfold loads. destruct (after_one r k (map f (seq 0 n)) 0 s) as (s' & E & A).
  - rewrite length_map, length_seq. apply in_seq. lia.
  - rewrite length_map, length_seq. intros j J NJ. apply in_seq in J. rewrite Nat.sub_0_r, nth_map_seq by lia. apply N; [lia | exact NJ].
  - exists s'. rewrite Nat.sub_0_r, nth_map_seq in A by exact L. auto.
Qed.

End AFTER.

(** ** The names of registers *)

Lemma rg_inj a b: rg a = rg b -> a = b.
Proof. unfold rg. intros E. inv E. apply SuccNat2Pos.inj. assumption. Qed.

Lemma rg_if {A} a b (x y: A): (if kreg_eq (rg a) (rg b) then x else y) = if Nat.eqb a b then x else y.
Proof.
  destruct (kreg_eq (rg a) (rg b)) as [E|N].
  - apply rg_inj in E. subst. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a b); [congruence | reflexivity].
Qed.
Lemma pc_if {A} b (x y: A): (if kreg_eq KRpc (rg b) then x else y) = y.
Proof. destruct (kreg_eq KRpc (rg b)); [discriminate | reflexivity]. Qed.
Lemma if_pc {A} b (x y: A): (if kreg_eq (rg b) KRpc then x else y) = y.
Proof. destruct (kreg_eq (rg b) KRpc); [discriminate | reflexivity]. Qed.

Ltac nwt := cbn [nw acts fold_right]; unfold taken, set, wr1, st_, outA; cbn [nw]; repeat split; try exact I; try discriminate;
  try (let E := fresh in intros E; apply rg_inj in E; unfold R_done, R_lat, R_olat, R_out in E; lia).

(** ** Expressions *)

Section EVAL.

Variable W: kreg -> nat.
Variable st: kstate.
Notation ev := (eval_kexpr W st).

(** A wire of one bit. *)
Definition evb (e: kexpr) (b: bool) : Prop := ev e = (1%nat, b2z b).

Definition u64 (z: Z) : Prop := 0 <= z < 2 ^ 64.

Lemma mask_pow w z: mask w z = z mod 2 ^ Z.of_nat w.
Proof. unfold mask. rewrite two_power_nat_equiv. reflexivity. Qed.
Lemma mask_in w z: 0 <= z < 2 ^ Z.of_nat w -> mask w z = z.
Proof. intros H. rewrite mask_pow. apply Z.mod_small. exact H. Qed.
Lemma mask64 z: u64 z -> mask 64 z = z.
Proof. apply (mask_in 64). Qed.
Lemma mask_u64 z: u64 (mask 64 z).
Proof. rewrite mask_pow. apply Z.mod_pos_bound. reflexivity. Qed.
Lemma b2z_u64 b: u64 (b2z b).
Proof. destruct b; unfold u64; cbn; lia. Qed.
Lemma mask_b2z w b: (0 < w)%nat -> mask w (b2z b) = b2z b.
Proof. intros L. apply mask_in. assert (2 ^ 1 <= 2 ^ Z.of_nat w) by (apply Z.pow_le_mono_r; lia). destruct b; cbn [b2z]; lia. Qed.

Lemma evb_eq e b b': evb e b -> b = b' -> evb e b'.
Proof. intros H <-. exact H. Qed.
Lemma evb_and a b x y: evb a x -> evb b y -> evb (andE a b) (x && y).
Proof. unfold evb, andE. cbn [eval_kexpr]. intros -> ->. destruct x, y; reflexivity. Qed.
Lemma evb_or a b x y: evb a x -> evb b y -> evb (orE a b) (x || y).
Proof. unfold evb, orE. cbn [eval_kexpr]. intros -> ->. destruct x, y; reflexivity. Qed.
Lemma evb_not a x: evb a x -> evb (notE a) (negb x).
Proof. unfold evb, notE. cbn [eval_kexpr]. intros ->. destruct x; reflexivity. Qed.
Lemma evb_on: evb (cst 1 1) true. Proof. reflexivity. Qed.
Lemma evb_off: evb (cst 1 0) false. Proof. reflexivity. Qed.
Lemma evb_is w e v c: ev e = (w, v) -> 0 <= c < 2 ^ Z.of_nat w -> evb (isE w e c) (Z.eqb v c).
Proof. unfold evb, isE, cst. cbn [eval_kexpr]. intros -> C. cbn [eval_binop]. rewrite mask_in by exact C. unfold bool_val, b2z. reflexivity. Qed.
Lemma ev_mux c b e1 e2: evb c b -> ev (KEmux c e1 e2) = if b then ev e1 else ev e2.
Proof. unfold evb. cbn [eval_kexpr]. intros ->. destruct b; reflexivity. Qed.
Lemma after_if s c b a1 a2: evb c b -> after W st s (KAif c a1 a2) = if b then after W st s a1 else after W st s a2.
Proof. unfold evb. cbn [after]. intros ->. destruct b; reflexivity. Qed.

Lemma ev_rd n (W64: forall n, W (rg n) = 64%nat) : ev (rd n) = (64%nat, st (rg n)).
Proof. unfold rd. cbn [eval_kexpr]. rewrite W64. reflexivity. Qed.
Lemma ev_inp c z: st (KRext c 0 0) = z -> u64 z -> ev (inp c) = (64%nat, z).
Proof. intros E R. change (ev (inp c)) with (64%nat, mask 64 (st (KRext c 0 0))). rewrite E, mask64 by exact R. reflexivity. Qed.
Lemma ev_cut o w e v z: ev e = (v, z) -> ev (cut o w e) = (w, mask w (Z.shiftr z (Z.of_nat o))).
Proof. unfold cut. cbn [eval_kexpr]. intros ->. reflexivity. Qed.
Lemma ev_cut0 w e v z: ev e = (v, z) -> 0 <= z < 2 ^ Z.of_nat w -> ev (cut 0 w e) = (w, z).
Proof. intros E R. rewrite (ev_cut _ _ _ _ _ E). change (Z.of_nat 0) with 0. rewrite Z.shiftr_0_r, mask_in by exact R. reflexivity. Qed.
Lemma evb_rdb n b (W64: forall n, W (rg n) = 64%nat) : st (rg n) = b2z b -> evb (rdb n) b.
Proof. intros E. unfold evb, rdb. eapply ev_cut0; [rewrite ev_rd, E by exact W64; reflexivity|]. destruct b; cbn; lia. Qed.
Lemma evb_inb c b: st (KRext c 0 0) = b2z b -> evb (inb c) b.
Proof. intros E. unfold evb, inb. eapply ev_cut0; [apply ev_inp; [exact E | apply b2z_u64]|]. destruct b; cbn; lia. Qed.
Lemma ev_zx e w z: ev e = (w, z) -> u64 z -> ev (zx e) = (64%nat, z).
Proof. unfold zx. cbn [eval_kexpr]. intros -> R. cbn [eval_unop]. rewrite mask64 by exact R. reflexivity. Qed.
Lemma ev_zxb e b: evb e b -> ev (zx e) = (64%nat, b2z b).
Proof. intros E. apply (ev_zx _ _ _ E), b2z_u64. Qed.
Lemma ev_cst w v: 0 <= v < 2 ^ Z.of_nat w -> ev (cst w v) = (w, v).
Proof. intros R. unfold cst. cbn [eval_kexpr]. rewrite mask_in by exact R. reflexivity. Qed.

Lemma lor_add x y n: 0 <= n -> 0 <= x -> 0 <= y < 2 ^ n -> Z.lor (Z.shiftl x n) y = x * 2 ^ n + y.
Proof.
  intros N X Y. rewrite Z.shiftl_mul_pow2 by lia. rewrite <- Z.add_lor_land.
  enough (L: Z.land (x * 2 ^ n) y = 0) by (rewrite L; lia). apply Z.bits_inj'. intros j J. rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_le_dec j n) as [L|L].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - rewrite <- (Z.mod_small y (2 ^ n)) by lia. rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r.
Qed.
Lemma ev_cat a b w1 w2 x y: ev a = (w1, x) -> ev b = (w2, y) -> 0 <= x -> 0 <= y < 2 ^ Z.of_nat w2 -> ev (cat a b) = ((w1 + w2)%nat, x * 2 ^ Z.of_nat w2 + y).
Proof. unfold cat. cbn [eval_kexpr]. intros -> -> X Y. cbn [eval_binop]. rewrite lor_add by lia. reflexivity. Qed.

(** A write. *)
Lemma after_wr1 s n e v r (W64: forall n, W (rg n) = 64%nat) : ev e = (64%nat, v) -> u64 v -> after W st s (wr1 n e) r = if kreg_eq r (rg n) then v else s r.
Proof. intros E R. unfold wr1. cbn [after]. rewrite E, W64. cbn [snd]. rewrite mask64 by exact R. reflexivity. Qed.
Lemma after_set s n e b r (W64: forall n, W (rg n) = 64%nat) : evb e b -> after W st s (set n e) r = if kreg_eq r (rg n) then b2z b else s r.
Proof. intros E. unfold set. apply after_wr1; [exact W64 | exact (ev_zxb _ _ E) | apply b2z_u64]. Qed.
Lemma after_st s f r (W3: W KRpc = 3%nat) : 0 <= f < 8 -> after W st s (st_ f) r = if kreg_eq r KRpc then f else s r.
Proof. intros F. unfold st_. cbn [after]. rewrite W3, ev_cst by exact F. cbn [snd]. rewrite mask_in by exact F. reflexivity. Qed.

Lemma evb_some (f: nat -> kexpr) (g: nat -> bool) l: (forall k, In k l -> evb (f k) (g k)) -> evb (fold_right (fun k e => orE (f k) e) (cst 1 0) l) (existsb g l).
Proof. induction l as [|k l IH]; intros H; [reflexivity|]. cbn [fold_right existsb]. apply evb_or; [apply H; left; auto | apply IH; intros; apply H; right; auto]. Qed.

End EVAL.

(** ** The machine and the design *)

(** The registers of the slave side's responses, which [step] leaves out:
    [s_bvalid], [s_rvalid], [s_rdata]. *)
Record front : Type := mkfront { f_bvalid: bool; f_rvalid: bool; f_rdata: Z }.

(** The CPU's signals in a cycle, and what the unit's port has latched. *)
Record pins : Type := mkpins { p_awvalid: bool; p_wvalid: bool; p_bready: bool; p_arvalid: bool; p_rready: bool; p_bus: Z }.

Definition front_next (wr reading: bool) (p: pins) (f: front) : front :=
  {| f_bvalid := wr || f_bvalid f && negb (p_bready p);
     f_rvalid := reading || f_rvalid f && negb (p_rready p);
     f_rdata := if reading then p_bus p else f_rdata f |}.

Definition fcode (f: state) : Z :=
  match f with IDLE => F_IDLE | READ => F_READ | WRITE => F_WRITE | NEXT => F_NEXT | RESUME => F_RESUME end.

(** The widths of the design's registers ([kreg_width]). *)
Definition ww (r: kreg) : nat := match r with KRcmd | KRstatus => ctl_width | KRpc => 3%nat | _ => data_width end.

Section STEP.

Variable codes: list Z.
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.
Variable reread single: bool.
Hypothesis FITS: fits codes stores hold = true.

Variable U: Type.
Variable ucyc: Z -> Z -> (Z -> Z -> Z -> Z) -> U -> U.
Variable view: U -> uview.

Notation sys := (sys U).
Notation step := (step U ucyc view stores hold reread).
Notation posted := (posted U view).
Notation needed := (needed U view).
Notation latch := (latch U view reread).
Notation run := (run U view reread).
Notation ce := (ce U view reread).
Notation nq := (nq codes).

(** What the unit shows fits its wires, and its loads are those of the
    design. *)
Record view_ok (v: uview) : Prop := {
  vo_cmd: 0 <= v_cmd v < 4; vo_status: 0 <= v_status v < 4;
  vo_pc: 0 <= v_pc v < 2 ^ 64; vo_ret: 0 <= v_ret v < 2 ^ 64;
  vo_x: forall n ch src nx, In (n, (ch, src, nx)) stores -> 0 <= v_x v src < 2 ^ 64;
  vo_codes: map fst (v_reqs v) = codes;
  vo_reqs: forall k c a, nth_error (v_reqs v) k = Some (c, a) -> 0 <= a < 2 ^ 64
}.

(** The inputs of a cycle fit theirs. *)
Definition inputs_ok (i: inputs) (p: pins) : Prop := in_ok i /\ 0 <= i_wdata i < 2 ^ 64 /\ 0 <= p_bus p < 2 ^ 64.

(** What is on the inputs of the design.  The memory's data and errors mean
    something when it answers; it has no errors. *)
Record wired (i: inputs) (p: pins) (s: sys) (f: front) (x: Z -> Z) : Prop := {
  wi_cmd: x I_cmd = v_cmd (view (s_u U s)); wi_status: x I_status = v_status (view (s_u U s));
  wi_pc: x I_pc = v_pc (view (s_u U s)); wi_ret: x I_ret = v_ret (view (s_u U s));
  wi_x: forall n ch src nx, In (n, (ch, src, nx)) stores -> x (I_x src) = v_x (view (s_u U s)) src;
  wi_req: forall k c a, nth_error (v_reqs (view (s_u U s))) k = Some (c, a) -> x (I_req k) = a;
  wi_arready: x I_arready = b2z (i_arready i);
  wi_rvalid: x I_rvalid = b2z (rvalid U i s);
  wi_rdata: rvalid U i s = true -> x I_rdata = rdata U s /\ x I_rerr = 0;
  wi_awready: x I_awready = b2z (i_awready i); wi_wready: x I_wready = b2z (i_wready i);
  wi_bvalid: x I_bvalid = b2z (bvalid U i s);
  wi_berr: bvalid U i s = true -> x I_berr = 0;
  wi_awvalid: x I_awvalid = b2z (p_awvalid p); wi_wvalid: x I_wvalid = b2z (p_wvalid p);
  wi_wr: i_wr i = p_awvalid p && p_wvalid p && negb (f_bvalid f);
  wi_awidx: x I_awidx = i_widx i; wi_wdata: x I_wdata = i_wdata i; wi_bready: x I_bready = b2z (p_bready p);
  wi_arvalid: x I_arvalid = b2z (p_arvalid p);
  wi_ar: i_ar i = p_arvalid p && negb (f_rvalid f);
  wi_aridx: x I_aridx = i_aridx i; wi_rready: x I_rready = b2z (p_rready p); wi_bus: x I_bus = p_bus p
}.

(** The registers of the machine, but for the answers [r_lat]. *)
Record mrel (r: regs) (st: kstate) : Prop := {
  mr_fsm: st KRpc = fcode (r_fsm r); mr_busy: st (rg R_busy) = b2z (r_busy r);
  mr_cur: st (rg R_cur) = Z.of_nat (r_cur r); mr_addr: st (rg R_addr) = r_addr r;
  mr_wdat: st (rg R_wdat) = r_wdat r; mr_size: st (rg R_size) = r_size r /\ 0 <= r_size r < 16;
  mr_second: st (rg R_second) = b2z (r_second r); mr_low: st (rg R_low) = r_low r;
  mr_arv: st (rg R_arv) = b2z (r_arv r); mr_awv: st (rg R_awv) = b2z (r_awv r); mr_wv: st (rg R_wv) = b2z (r_wv r);
  mr_done: forall k, (k < nq)%nat -> st (rg (R_done k)) = b2z (r_done r k)
}.

(** Those of the CPU's side. *)
Record crel (c: cregs) (f: front) (st: kstate) : Prop := {
  cr_waiting: st (rg R_waiting) = b2z (c_waiting c); cr_reading: st (rg R_reading) = b2z (c_reading c);
  cr_idx: st (rg R_idx) = c_idx c /\ ix (c_idx c); cr_held: st (rg R_held) = c_held c /\ 0 <= c_held c < 2 ^ 16;
  cr_fault: st (rg R_fault) = 0; cr_bvalid: st (rg R_bvalid) = b2z (f_bvalid f);
  cr_rvalid: st (rg R_rvalid) = b2z (f_rvalid f); cr_rdata: st (rg R_rdata) = f_rdata f
}.

Definition ranged (st: kstate) : Prop := forall n, u64 (st (rg n)).

Definition lrel (r: regs) (st: kstate) : Prop := forall k, (k < nq)%nat -> st (rg (R_lat k)) = r_lat r k.

Section CYCLE.

Variable i: inputs.
Variable p: pins.
Variable s: sys.
Variable f: front.
Variable st: kstate.
Notation x := (fun c => st (KRext c 0 0)).
Notation v := (view (s_u U s)).
Notation r := (s_r U s).
Notation c := (s_c U s).
Hypothesis VO: view_ok v.
Hypothesis IO: inputs_ok i p.
Hypothesis BYTES: bytes (s_m U s).
Hypothesis WI: wired i p s f x.
Hypothesis MR: mrel r st.
Hypothesis CR: crel c f st.
Hypothesis RG: ranged st.

Notation W := ww.
Notation ev := (eval_kexpr W st).
Notation evb := (evb W st).
Notation after := (after W st).

Lemma w64 n: W (rg n) = 64%nat. Proof. reflexivity. Qed.
Lemma w3: W KRpc = 3%nat. Proof. reflexivity. Qed.
Hint Resolve w64 w3 evb_and evb_or evb_not evb_on evb_off : wires.

(** *** One bit *)

Lemma e_fsm g: evb (fsmE (fcode g)) (isst (r_fsm r) g).
Proof.
  eapply evb_eq; [apply evb_is with (v := fcode (r_fsm r)); [cbn [eval_kexpr]; rewrite (mr_fsm _ _ MR); reflexivity | destruct g; cbn; lia]|].
  destruct (r_fsm r), g; reflexivity.
Qed.
Lemma e_idle: evb (fsmE F_IDLE) (isst (r_fsm r) IDLE). Proof. exact (e_fsm IDLE). Qed.
Lemma e_read: evb (fsmE F_READ) (isst (r_fsm r) READ). Proof. exact (e_fsm READ). Qed.
Lemma e_write: evb (fsmE F_WRITE) (isst (r_fsm r) WRITE). Proof. exact (e_fsm WRITE). Qed.
Lemma e_next: evb (fsmE F_NEXT) (isst (r_fsm r) NEXT). Proof. exact (e_fsm NEXT). Qed.
Lemma e_resume: evb (fsmE F_RESUME) (isst (r_fsm r) RESUME). Proof. exact (e_fsm RESUME). Qed.
Hint Resolve e_idle e_read e_write e_next e_resume : wires.

Lemma e_busy: evb (rdb R_busy) (r_busy r). Proof. apply evb_rdb; [auto with wires | apply MR]. Qed.
Lemma e_second: evb (rdb R_second) (r_second r). Proof. apply evb_rdb; [auto with wires | apply MR]. Qed.
Lemma e_arv: evb (rdb R_arv) (r_arv r). Proof. apply evb_rdb; [auto with wires | apply MR]. Qed.
Lemma e_awv: evb (rdb R_awv) (r_awv r). Proof. apply evb_rdb; [auto with wires | apply MR]. Qed.
Lemma e_wv: evb (rdb R_wv) (r_wv r). Proof. apply evb_rdb; [auto with wires | apply MR]. Qed.
Lemma e_waiting: evb (rdb R_waiting) (c_waiting c). Proof. apply evb_rdb; [auto with wires | apply CR]. Qed.
Lemma e_reading: evb (rdb R_reading) (c_reading c). Proof. apply evb_rdb; [auto with wires | apply CR]. Qed.
Lemma e_fault: evb (rdb R_fault) false. Proof. apply evb_rdb; [auto with wires | apply CR]. Qed.
Lemma e_bv: evb (rdb R_bvalid) (f_bvalid f). Proof. apply evb_rdb; [auto with wires | apply CR]. Qed.
Lemma e_rv: evb (rdb R_rvalid) (f_rvalid f). Proof. apply evb_rdb; [auto with wires | apply CR]. Qed.
Lemma e_done k: (k < nq)%nat -> evb (rdb (R_done k)) (r_done r k).
Proof. intros L. apply evb_rdb; [auto with wires | apply MR; exact L]. Qed.
Lemma i_arr: evb (inb I_arready) (i_arready i). Proof. apply evb_inb; apply WI. Qed.
Lemma i_rva: evb (inb I_rvalid) (rvalid U i s). Proof. apply evb_inb; apply WI. Qed.
Lemma i_awr: evb (inb I_awready) (i_awready i). Proof. apply evb_inb; apply WI. Qed.
Lemma i_wre: evb (inb I_wready) (i_wready i). Proof. apply evb_inb; apply WI. Qed.
Lemma i_bva: evb (inb I_bvalid) (bvalid U i s). Proof. apply evb_inb; apply WI. Qed.
Lemma i_awv: evb (inb I_awvalid) (p_awvalid p). Proof. apply evb_inb; apply WI. Qed.
Lemma i_wva: evb (inb I_wvalid) (p_wvalid p). Proof. apply evb_inb; apply WI. Qed.
Lemma i_bre: evb (inb I_bready) (p_bready p). Proof. apply evb_inb; apply WI. Qed.
Lemma i_arv: evb (inb I_arvalid) (p_arvalid p). Proof. apply evb_inb; apply WI. Qed.
Lemma i_rre: evb (inb I_rready) (p_rready p). Proof. apply evb_inb; apply WI. Qed.
Hint Resolve e_busy e_second e_arv e_awv e_wv e_waiting e_reading e_fault e_bv e_rv e_done
  i_arr i_rva i_awr i_wre i_bva i_awv i_wva i_bre i_arv i_rre : wires.

Ltac wires := eapply evb_eq; [solve [eauto 20 with wires]|].

Lemma e_wr: evb wrE (wr U i s).
Proof. unfold wrE. wires. unfold wr. rewrite (wi_wr _ _ _ _ _ WI). btauto. Qed.

Lemma e_stat n: 0 <= n < 4 -> evb (statE n) (Z.eqb (v_status v) n).
Proof.
  intros N. unfold statE. apply evb_is; [|exact N]. pose proof (vo_status _ VO) as R.
  eapply ev_cut0; [apply ev_inp; [apply WI|]; unfold u64; lia | exact R].
Qed.
Lemma e_cmd: evb (isE 2 (cut 0 2 (inp I_cmd)) 0) (Z.eqb (v_cmd v) 0).
Proof.
  apply evb_is; [|cbn; lia]. pose proof (vo_cmd _ VO) as R.
  eapply ev_cut0; [apply ev_inp; [apply WI|]; unfold u64; lia | exact R].
Qed.
Lemma e_stat0: evb (statE 0) (Z.eqb (v_status v) 0). Proof. apply e_stat. lia. Qed.
Lemma e_stat1: evb (statE 1) (Z.eqb (v_status v) 1). Proof. apply e_stat. lia. Qed.
Hint Resolve e_wr e_stat0 e_stat1 e_cmd : wires.

Lemma e_posted: evb postedE (posted s).
Proof. unfold postedE. wires. reflexivity. Qed.
Hint Resolve e_posted : wires.

Lemma nq_reqs: length (v_reqs v) = nq.
Proof. unfold UrsaWrapper.nq. rewrite <- (vo_codes _ VO), length_map. reflexivity. Qed.

Lemma req_at k: (k < nq)%nat -> exists a, nth_error (v_reqs v) k = Some (nth k codes 0, a) /\ u64 a /\ x (I_req k) = a.
Proof.
  intros L. rewrite <- nq_reqs in L. destruct (nth_error (v_reqs v) k) as [[c0 a]|] eqn:N; [|apply nth_error_None in N; lia].
  exists a. split; [|split; [exact (vo_reqs _ VO _ _ _ N) | exact (wi_req _ _ _ _ _ WI _ _ _ N)]].
  rewrite <- (vo_codes _ VO). rewrite (nth_error_nth (map fst (v_reqs v)) k 0 (x := c0)); [reflexivity|]. rewrite nth_error_map, N. reflexivity.
Qed.

Lemma ev_addr k a: x (I_req k) = a -> u64 a -> ev (inp (I_req k)) = (64%nat, a).
Proof. intros E R. apply ev_inp; assumption. Qed.

Notation nd := (need (r_done r) (v_reqs v)).

Lemma e_need k: (k < nq)%nat -> evb (needE k) (nd k).
Proof.
  intros L. destruct (req_at k L) as (a & N & R & X). unfold needE, need. rewrite N. apply evb_and; [|auto with wires].
  unfold UrsaWrapperProof.evb. cbn [eval_kexpr cst]. change (KEext (I_req k) (KEconst 64 0) (KEconst 64 0)) with (inp (I_req k)). rewrite (ev_addr k a X R). reflexivity.
Qed.

Lemma e_some g h: (forall k, (k < nq)%nat -> evb (g k) (h k)) -> evb (someE codes g) (existsb h (seq 0 nq)).
Proof. intros H. apply evb_some. intros k I. apply in_seq in I. apply H. lia. Qed.

Lemma needed_some: existsb nd (seq 0 nq) = match needed s with Some _ => true | None => false end.
Proof.
  unfold UrsaAdapterFsm.needed. destruct (first_need (r_done r) 0 (v_reqs v)) as [[[k n] a]|] eqn:F.
  - rewrite <- nq_reqs. apply (need_seq _ _ k). eapply UrsaOneAnswer.needed_some; eauto.
  - apply not_true_is_false. intros T. apply existsb_exists in T. destruct T as (k & _ & T). rewrite (needed_none _ _ F k) in T. discriminate.
Qed.

Lemma e_needed: evb (someE codes needE) (match needed s with Some _ => true | None => false end).
Proof. eapply evb_eq; [apply e_some, e_need | apply needed_some]. Qed.
Lemma e_partial: evb (partialE codes) (partial U view s).
Proof. unfold partialE, partial. rewrite nq_reqs. apply e_some. apply e_done. Qed.
Hint Resolve e_needed e_partial : wires.

Lemma e_stopped: evb stoppedE (stopped U view s).
Proof. unfold stoppedE. wires. unfold stopped. btauto. Qed.
Lemma e_held0: evb held0E (Z.eqb (c_held c) 0).
Proof. destruct (cr_held _ _ _ CR) as [H R]. apply evb_is; [|cbn; lia]. eapply ev_cut0; [rewrite ev_rd, H by auto with wires; reflexivity | exact R]. Qed.
Lemma e_idx1: evb (isE 64 (rd R_idx) 1) (Z.eqb (c_idx c) 1).
Proof. destruct (cr_idx _ _ _ CR) as [H R]. apply evb_is; [|cbn; lia]. rewrite ev_rd, H by auto with wires. reflexivity. Qed.
Hint Resolve e_stopped e_held0 e_idx1 : wires.

Lemma e_reread: evb (if reread then fsmE F_RESUME else cst 1 0) (reread && isst (r_fsm r) RESUME).
Proof. destruct reread; [apply e_resume | reflexivity]. Qed.
Hint Resolve e_reread : wires.

Lemma e_latch: evb (latchE codes reread) (latch s).
Proof. unfold latchE. wires. unfold UrsaAdapterFsm.latch. btauto. Qed.
Hint Resolve e_latch : wires.
Lemma e_run: evb (runE codes reread true) (run s).
Proof. unfold runE. wires. unfold UrsaAdapterFsm.run. btauto. Qed.
Hint Resolve e_run : wires.
Lemma e_ce: evb (ceE codes reread true) (ce s).
Proof. unfold ceE. wires. unfold UrsaAdapterFsm.ce. destruct (needed s); btauto. Qed.
Lemma e_we: evb weE (we U i s).
Proof. unfold weE. wires. unfold we. btauto. Qed.
Hint Resolve e_ce e_we : wires.

(** *** The words of the unit's port *)

Lemma e_widx: ev widxE = (31%nat, widx U i s) /\ 0 <= widx U i s < 2 ^ 31.
Proof.
  destruct IO as [IW _]. split; [|exact (widx_ix U i s IW)]. unfold widxE.
  rewrite (ev_mux _ _ _ _ _ _ e_next), (ev_mux _ _ _ _ _ _ e_wr).
  assert (A: ev (cut 0 31 (inp I_awidx)) = (31%nat, i_widx i)).
  { destruct IW as [IW _]. unfold ix in IW. eapply ev_cut0; [apply ev_inp; [apply WI | unfold u64; lia] | exact IW]. }
  rewrite A. unfold widx, wr. destruct (r_fsm r); cbn [isst state_eq]; rewrite ?andb_false_r; try reflexivity.
  destruct (i_wr i); reflexivity.
Qed.

Lemma e_ctl: ev (ctlE codes reread true) = (64%nat, w_ctl U view reread i s) /\ u64 (w_ctl U view reread i s).
Proof.
  destruct e_widx as [X XR]. destruct (cr_idx _ _ _ CR) as [H R]. unfold ix in R. unfold w_ctl.
  assert (A: evb (andE (ceE codes reread true) (notE weE)) (ce s && negb (we U i s))) by eauto 20 with wires.
  set (b1 := ce s && negb (we U i s)) in *. set (b2 := we U i s) in *.
  assert (B: ev (cat weE (andE (ceE codes reread true) (notE weE))) = (2%nat, b2z b2 * 2 + b2z b1)).
  { eapply ev_cat with (w1 := 1%nat) (w2 := 1%nat); [exact e_we | exact A | |]; destruct b1, b2; cbn; lia. }
  assert (C: ev (cat widxE (cat weE (andE (ceE codes reread true) (notE weE)))) = (33%nat, widx U i s * 2 ^ 2 + (b2z b2 * 2 + b2z b1))).
  { eapply ev_cat with (w1 := 31%nat) (w2 := 2%nat); [exact X | exact B | |]; destruct b1, b2; cbn; lia. }
  assert (D: ev (cut 0 31 (rd R_idx)) = (31%nat, c_idx c)) by (eapply ev_cut0; [rewrite ev_rd, H by auto with wires; reflexivity | exact R]).
  unfold ctlE. rewrite (ev_cat _ _ _ _ 31 33 _ _ D C); [| lia | destruct b1, b2; cbn [b2z]; change (Z.of_nat 33) with 33; lia].
  split; [f_equal; change (Z.of_nat 33) with 33|unfold u64]; destruct b1, b2; cbn [b2z]; lia.
Qed.

Lemma fits_stores n t: In (n, t) stores -> Zpos n < 2 ^ 64 /\ Zpos (snd t) < 2 ^ 64.
Proof.
  intros I. unfold fits in FITS. rewrite !andb_true_iff in FITS. destruct FITS as [_ F]. rewrite forallb_forall in F. specialize (F _ I).
  cbn [fst snd] in F. rewrite !andb_true_iff in F. destruct F as [[F1 F2] _]. split; apply Z.ltb_lt; assumption.
Qed.

Lemma e_case_l d g l: (forall n t, In (n, t) l -> Zpos n < 2 ^ 64) -> ev (caseE d g l) =
  match List.find (fun q => Z.eqb (Zpos (fst q)) (v_pc v)) l with Some (_, t) => ev (g t) | None => ev d end.
Proof.
  induction l as [|[n t] l IH]; intros F; [reflexivity|]. cbn [caseE List.find fst].
  assert (E: evb (isE 64 (inp I_pc) (Zpos n)) (Z.eqb (v_pc v) (Zpos n))).
  { apply evb_is; [apply ev_inp; [apply WI | apply VO]|]. specialize (F n t (or_introl eq_refl)). change (Z.of_nat 64) with 64. lia. }
  rewrite (ev_mux _ _ _ _ _ _ E), (Z.eqb_sym (v_pc v)). destruct (Z.eqb (Zpos n) (v_pc v)); [reflexivity|]. apply IH. intros n0 t0 I. apply (F n0 t0). right. exact I.
Qed.
Lemma e_case d g: ev (caseE d g stores) =
  match List.find (fun q => Z.eqb (Zpos (fst q)) (v_pc v)) stores with Some (_, t) => ev (g t) | None => ev d end.
Proof. apply e_case_l. intros n t I. apply (fits_stores n t I). Qed.

Lemma find_store: match List.find (fun q => Z.eqb (Zpos (fst q)) (v_pc v)) stores with Some (n, t) => In (n, t) stores | None => True end.
Proof. destruct (List.find _ stores) as [[n t]|] eqn:E; [|exact I]. apply List.find_some in E. apply E. Qed.

Lemma e_stdata: ev (stdataE stores) = (64%nat, fst (fst (st_case stores v))) /\ u64 (fst (fst (st_case stores v))).
Proof.
  unfold stdataE, st_case. rewrite e_case. pose proof find_store as I. destruct (List.find _ stores) as [[n [[ch src] nx]]|]; cbn [fst snd].
  - pose proof (vo_x _ VO _ _ _ _ I) as R. split; [|exact R]. apply ev_inp; [exact (wi_x _ _ _ _ _ WI _ _ _ _ I) | exact R].
  - split; [reflexivity | unfold u64; lia].
Qed.
Lemma e_stsize: ev (stsizeE stores) = (4%nat, snd (fst (st_case stores v))) /\ 0 <= snd (fst (st_case stores v)) < 16.
Proof.
  unfold stsizeE, st_case. rewrite e_case. destruct (List.find _ stores) as [[n [[ch src] nx]]|]; cbn [fst snd].
  - destruct ch; split; try reflexivity; cbn; lia.
  - split; [reflexivity | lia].
Qed.
Lemma e_stnext: ev (stnextE stores) = (64%nat, snd (st_case stores v)) /\ u64 (snd (st_case stores v)).
Proof.
  unfold stnextE, st_case. rewrite e_case. pose proof find_store as I. destruct (List.find _ stores) as [[n [[ch src] nx]]|]; cbn [fst snd].
  - destruct (fits_stores _ _ I) as [_ L]. cbn [snd] in L. assert (R: u64 (Zpos nx)) by (unfold u64; lia). split; [|exact R]. apply ev_cst. exact R.
  - split; [|apply VO]. apply ev_inp; [apply WI | apply VO].
Qed.

Lemma e_dat: ev (datE stores) = (64%nat, w_dat U view stores i s) /\ u64 (w_dat U view stores i s).
Proof.
  destruct IO as (_ & D & _). unfold datE. rewrite (ev_mux _ _ _ _ _ _ e_next), (ev_mux _ _ _ _ _ _ e_resume).
  assert (A: ev (inp I_wdata) = (64%nat, i_wdata i)) by (apply ev_inp; [apply WI | exact D]). rewrite A.
  unfold w_dat. destruct (r_fsm r); cbn [isst state_eq]; try (split; [reflexivity | exact D]); [exact e_stnext | split; [reflexivity | unfold u64, cmd_resume; lia]].
Qed.

(** *** The datapath *)

Lemma z3: ev (cst 3 0) = (3%nat, 0). Proof. reflexivity. Qed.
Lemma z1: ev (cst 1 0) = (1%nat, 0). Proof. reflexivity. Qed.
Lemma z64: ev (cst 64 0) = (64%nat, 0). Proof. reflexivity. Qed.

Lemma addr_u64: u64 (r_addr r). Proof. rewrite <- (mr_addr _ _ MR). apply RG. Qed.
Lemma low_u64: u64 (r_low r). Proof. rewrite <- (mr_low _ _ MR). apply RG. Qed.
Lemma wdat_u64: u64 (r_wdat r). Proof. rewrite <- (mr_wdat _ _ MR). apply RG. Qed.

Lemma ev_reg n z: st (rg n) = z -> ev (rd n) = (64%nat, z).
Proof. intros <-. apply ev_rd. exact w64. Qed.

Lemma e_off: ev offE = (3%nat, w_off (r_addr r)).
Proof. unfold offE. rewrite (ev_cut _ _ _ _ _ _ _ (ev_reg _ _ (mr_addr _ _ MR))). change (Z.of_nat 0) with 0. rewrite Z.shiftr_0_r. reflexivity. Qed.
Lemma e_size: ev sizeE = (4%nat, r_size r).
Proof. destruct (mr_size _ _ MR) as [H R]. eapply ev_cut0; [exact (ev_reg _ _ H) | exact R]. Qed.
Lemma e_sh: ev shE = (6%nat, 8 * w_off (r_addr r)).
Proof.
  pose proof (off_range (r_addr r)). unfold shE. rewrite (ev_cat _ _ _ _ 3 3 _ 0 e_off z3) by (cbn -[w_off Z.pow Z.shiftr]; lia).
  f_equal. change (2 ^ Z.of_nat 3) with 8. lia.
Qed.
Lemma e_again: evb againE (again U s).
Proof.
  unfold againE. apply evb_and; [|auto with wires]. unfold UrsaWrapperProof.evb, twoE. cbn [eval_kexpr].
  change (eval_kexpr W st sizeE) with (ev sizeE). rewrite e_size.
  change (eval_kexpr W st (cat (cst 1 0) offE)) with (ev (cat (cst 1 0) offE)). pose proof (off_range (r_addr r)).
  rewrite (ev_cat _ _ _ _ 1 3 0 _ z1 e_off) by (cbn -[w_off Z.pow Z.shiftr]; lia). reflexivity.
Qed.
Hint Resolve e_again : wires.

Lemma e_word: ev wordE = (64%nat, word U s) /\ u64 (word U s).
Proof.
  split; [|apply mask_u64]. pose proof addr_u64 as A. unfold u64 in A. unfold wordE. cbn [eval_kexpr].
  change (eval_kexpr W st (cat (cut 3 61 (rd R_addr)) (cst 3 0))) with (ev (cat (cut 3 61 (rd R_addr)) (cst 3 0))).
  assert (S: 0 <= Z.shiftr (r_addr r) 3 < 2 ^ 61).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  assert (E: ev (cut 3 61 (rd R_addr)) = (61%nat, Z.shiftr (r_addr r) 3)).
  { rewrite (ev_cut _ _ _ _ _ _ _ (ev_reg _ _ (mr_addr _ _ MR))). f_equal. apply mask_in. exact S. }
  rewrite (ev_cat _ _ _ _ 61 3 _ 0 E z3) by (cbn -[w_off Z.pow Z.shiftr]; lia).
  change (if Z.eqb (snd (ev (rdb R_second))) 0 then eval_kexpr W st (cst 64 0) else eval_kexpr W st (cst 64 8)) with (ev (KEmux (rdb R_second) (cst 64 8) (cst 64 0))).
  rewrite (ev_mux _ _ _ _ _ _ e_second). unfold word, w_word. rewrite Z.shiftl_mul_pow2 by lia.
  destruct (r_second r); cbn [eval_kexpr cst eval_binop]; (f_equal; f_equal; change (mask 64 8) with 8; change (mask 64 0) with 0; change (Z.of_nat 3) with 3; lia).
Qed.

Lemma e_half n e z: ev e = ((n + n)%nat, z) -> ev (halfE n e) = (n, mask n (if r_second r then Z.shiftr z (Z.of_nat n) else z)).
Proof.
  intros E. unfold halfE. rewrite (ev_mux _ _ _ _ _ _ e_second), !(ev_cut _ _ _ _ _ _ _ E). change (Z.of_nat 0) with 0.
  destruct (r_second r); [|rewrite Z.shiftr_0_r]; reflexivity.
Qed.

Lemma e_wdata: ev wdataE = (64%nat, w_wdata (r_addr r) (r_wdat r) (r_second r)) /\ u64 (w_wdata (r_addr r) (r_wdat r) (r_second r)).
Proof.
  split; [|apply mask_u64]. pose proof wdat_u64 as D. unfold wdataE. rewrite (e_half 64 _ (w_wshift (r_addr r) (r_wdat r))); [destruct (r_second r); reflexivity|].
  cbn [eval_kexpr]. change (eval_kexpr W st shE) with (ev shE). rewrite e_sh.
  change (eval_kexpr W st (cat (cst 64 0) (rd R_wdat))) with (ev (cat (cst 64 0) (rd R_wdat))).
  rewrite (ev_cat _ _ _ _ 64 64 0 _ z64 (ev_reg _ _ (mr_wdat _ _ MR))) by (exact D || lia). reflexivity.
Qed.

Lemma e_wstrb: ev wstrbE = (8%nat, w_wstrb (r_addr r) (r_size r) (r_second r)) /\ u64 (w_wstrb (r_addr r) (r_size r) (r_second r)).
Proof.
  split. 2: { unfold w_wstrb. rewrite mask_pow. assert (0 < 2 ^ Z.of_nat 8) by reflexivity. pose proof (Z.mod_pos_bound (if r_second r then Z.shiftr (w_strb (r_addr r) (r_size r)) 8 else w_strb (r_addr r) (r_size r)) _ H).
    unfold u64. change (2 ^ Z.of_nat 8) with 256 in *. lia. }
  unfold wstrbE. rewrite (e_half 8 _ (w_strb (r_addr r) (r_size r))); [destruct (r_second r); reflexivity|].
  cbn [eval_kexpr]. change (eval_kexpr W st sizeE) with (ev sizeE). change (eval_kexpr W st offE) with (ev offE). rewrite e_size, e_off. reflexivity.
Qed.

Lemma mask_land a b: mask 64 (Z.land (mask 64 a) b) = Z.land (mask 64 a) b.
Proof. rewrite !mask_pow, <- !Z.land_ones by lia. rewrite <- !Z.land_assoc. f_equal. rewrite (Z.land_comm b), Z.land_assoc, Z.land_diag. reflexivity. Qed.

Lemma e_loaded: rvalid U i s = true ->
  let z := w_loaded (r_addr r) (r_size r) (rdata U s) (r_low r) (r_second r) in ev loadedE = (64%nat, z) /\ u64 z.
Proof.
  intros V z. destruct (wi_rdata _ _ _ _ _ WI V) as [D _]. pose proof low_u64 as L.
  assert (DR: u64 (rdata U s)).
  { unfold rdata. destruct (sl_rd (s_b U s)); [|unfold u64; lia]. unfold rd_word. exact (flat_range _ 8 BYTES z0). }
  assert (S: ev shiftedE = (64%nat, mask 64 (Z.shiftr (w_both (rdata U s) (r_low r) (r_second r)) (8 * w_off (r_addr r))))).
  { assert (B: ev (KEmux (rdb R_second) (cat (inp I_rdata) (rd R_low)) (cat (cst 64 0) (inp I_rdata))) = (128%nat, w_both (rdata U s) (r_low r) (r_second r))).
    { rewrite (ev_mux _ _ _ _ _ _ e_second). pose proof (ev_inp W st _ _ D DR) as I. destruct (r_second r); unfold w_both.
      - rewrite (ev_cat _ _ _ _ 64 64 _ _ I (ev_reg _ _ (mr_low _ _ MR))) by (exact L || apply DR). reflexivity.
      - rewrite (ev_cat _ _ _ _ 64 64 0 _ z64 I) by (exact DR || lia). reflexivity. }
    unfold shiftedE. erewrite ev_cut.
    2: { cbn [eval_kexpr]. change (eval_kexpr W st shE) with (ev shE). rewrite e_sh.
      match goal with |- eval_binop _ ?e _ = _ => change e with (ev (KEmux (rdb R_second) (cat (inp I_rdata) (rd R_low)) (cat (cst 64 0) (inp I_rdata)))) end. rewrite B. reflexivity. }
    change (Z.of_nat 0) with 0. rewrite Z.shiftr_0_r. f_equal. rewrite !mask_pow. apply KIRtoKoika.pow_le_mod. lia. }
  assert (E8: evb (isE 4 sizeE 8) (Z.eqb (r_size r) 8)) by (apply evb_is; [exact e_size | cbn; lia]).
  unfold loadedE. rewrite (ev_mux _ _ _ _ _ _ E8), S. subst z. unfold w_loaded. cbv zeta. destruct (Z.eqb (r_size r) 8); [split; [reflexivity | apply mask_u64]|].
  split; [|rewrite <- mask_land; apply mask_u64].
  unfold andE. cbn [eval_kexpr]. change (eval_kexpr W st shiftedE) with (ev shiftedE). rewrite S.
  change (eval_kexpr W st (cat sizeE (cst 3 0))) with (ev (cat sizeE (cst 3 0))). destruct (mr_size _ _ MR) as [_ R].
  rewrite (ev_cat _ _ _ _ 4 3 _ 0 e_size z3) by (cbn -[w_off Z.pow Z.shiftr]; lia). cbn [eval_binop cst eval_kexpr].
  change (2 ^ Z.of_nat 3) with 8. replace (r_size r * 8 + 0) with (8 * r_size r) by lia. change (mask 64 1) with 1. rewrite mask_land. reflexivity.
Qed.

(** *** The request to serve *)

Lemma codes_size k: (k < nq)%nat -> 0 <= nth k codes 0 - 256 < 16.
Proof.
  intros L. unfold fits in FITS. rewrite !andb_true_iff in FITS. destruct FITS as [[_ F] _]. rewrite forallb_forall in F.
  specialize (F _ (nth_In codes 0 L)). cbn [existsb] in F. rewrite !orb_true_iff, !Z.eqb_eq in F. lia.
Qed.
Lemma nq_small: Z.of_nat nq < 2 ^ 16.
Proof. unfold fits in FITS. rewrite !andb_true_iff in FITS. destruct FITS as [[[[F _] _] _] _]. apply Z.ltb_lt. exact F. Qed.

(** The first request that needs it. *)
Lemma e_first g z: forall l k, (k + length l = nq)%nat -> (forall j, (j < length l)%nat -> nth j l 0 = nth (k + j) codes 0) ->
  forall ql, length ql = length l -> (forall j, nth_error ql j = nth_error (v_reqs v) (k + j)) ->
  forall k0 n a, first_need (r_done r) k ql = Some (k0, n, a) -> ev (g k0 (nth k0 codes 0)) = (64%nat, z) ->
  ev (firstE g k l) = (64%nat, z).
Proof.
  induction l as [|c0 l IH]; intros k LK NT ql LQ NQ k0 n a F E; destruct ql as [|[cq aq] ql]; try discriminate.
  assert (C0: c0 = nth k codes 0) by (specialize (NT O ltac:(cbn; lia)); rewrite Nat.add_0_r in NT; exact NT).
  assert (KL: (k < nq)%nat) by (cbn [length] in LK; lia).
  assert (ND: nd k = negb (Z.eqb aq 0) && negb (r_done r k)) by (specialize (NQ O); rewrite Nat.add_0_r in NQ; unfold need; rewrite <- NQ; reflexivity).
  cbn [first_need] in F. rewrite <- ND in F.
  assert (REST: nd k = false -> l <> nil -> ev (firstE g (S k) l) = (64%nat, z)).
  { intros N NN. rewrite N in F. eapply (IH (S k)) with (ql := ql); [cbn [length] in LK; lia | | | | exact F | exact E].
    - intros j J. specialize (NT (S j) ltac:(cbn; lia)). cbn [nth] in NT. rewrite NT. f_equal. lia.
    - cbn [length] in LQ. lia.
    - intros j. specialize (NQ (S j)). cbn [nth_error] in NQ. rewrite NQ. f_equal. lia. }
  destruct l as [|c1 l].
  - destruct ql; [|discriminate]. cbn [firstE]. destruct (nd k); [inv F; exact E | discriminate].
  - change (firstE g k (c0 :: c1 :: l)) with (KEmux (needE k) (g k c0) (firstE g (S k) (c1 :: l))).
    rewrite (ev_mux _ _ _ _ _ _ (e_need k KL)). destruct (nd k); [inv F; exact E | apply REST; congruence].
Qed.

Lemma lor_u64 a b: u64 a -> u64 b -> mask 64 (Z.lor a b) = Z.lor a b.
Proof.
  intros A B. unfold mask. rewrite two_power_nat_two_p. rewrite UrsaCircuit.mod_pow2_lor by lia. rewrite <- two_power_nat_two_p. fold (mask 64 a). fold (mask 64 b).
  rewrite !mask64; auto.
Qed.

(** All of them or-ed. *)
Lemma e_any g h: forall l k ql, map fst ql = l -> (k + length l = nq)%nat ->
  (forall j q, nth_error ql j = Some q -> ev (g (k + j)%nat (fst q)) = (64%nat, h (k + j)%nat q) /\ u64 (h (k + j)%nat q)) ->
  ev (anyE g k l) = (64%nat, any h k ql) /\ u64 (any h k ql).
Proof.
  induction l as [|c0 l IH]; intros k ql M L H; destruct ql as [|q ql]; try discriminate; [split; [reflexivity | unfold u64; cbn; lia]|].
  inv M. cbn [anyE any]. destruct (H O q eq_refl) as [E R]. rewrite Nat.add_0_r in E, R.
  destruct (IH (S k) ql eq_refl) as [E' R'].
  { cbn [length] in L. lia. }
  { intros j q' N. rewrite Nat.add_succ_comm. exact (H (S j) q' N). }
  unfold orE. cbn [eval_kexpr]. rewrite E, E'. cbn [eval_binop]. rewrite lor_u64 by assumption. split; [reflexivity|]. rewrite <- lor_u64 by assumption. apply mask_u64.
Qed.

(** *** What the actions leave in the registers *)

Notation clear := (clear codes single).
Notation answered := (answered codes single).

Lemma fixed_eqb k n: (n < 64)%nat -> Nat.eqb (R_done k) n = false.
Proof. intros L. apply Nat.eqb_neq. unfold R_done. lia. Qed.

Lemma e_ret: ev (inp I_ret) = (64%nat, v_ret v). Proof. apply ev_inp; [apply WI | apply VO]. Qed.
Lemma e_sizez: ev (zx (stsizeE stores)) = (64%nat, snd (fst (st_case stores v))) /\ u64 (snd (fst (st_case stores v))).
Proof. destruct e_stsize as [E R]. assert (u64 (snd (fst (st_case stores v)))) by (unfold u64; lia). split; [exact (ev_zx _ _ _ _ _ E H) | assumption]. Qed.

(** A register that is not one of the loads'. *)
Lemma clear_nw n: (n < 64)%nat -> n <> R_answer -> nw (rg n) clear.
Proof. intros L N. unfold UrsaWrapper.clear. split; [apply nw_loads; intros; nwt|]. destruct single; [|apply nw_loads; intros]; nwt. Qed.
Lemma clear_pc: nw KRpc clear.
Proof. unfold UrsaWrapper.clear. split; [apply nw_loads; intros; nwt|]. destruct single; [|apply nw_loads; intros]; nwt. Qed.
Lemma answered_nw n: (n < 64)%nat -> n <> R_answer -> nw (rg n) answered.
Proof. intros L N. unfold UrsaWrapper.answered. destruct single; [split; [nwt|]|]; apply nw_loads; intros; nwt. Qed.
Lemma answered_pc: nw KRpc answered.
Proof. unfold UrsaWrapper.answered. destruct single; [split; [nwt|]|]; apply nw_loads; intros; nwt. Qed.

Lemma clear_done s0 k: (k < nq)%nat -> after s0 clear (rg (R_done k)) = 0.
Proof.
  intros L. unfold UrsaWrapper.clear. change (after s0 (KAseq ?a ?b)) with (after (after s0 a) b).
  rewrite (nw_after _ _ _ (if single then _ else _)) by (destruct single; [|apply nw_loads; intros]; nwt).
  destruct (after_loads W st (rg (R_done k)) (fun k => set (R_done k) off) nq k s0 L) as (s' & _ & E); [intros; nwt|].
  rewrite E, (after_set _ _ _ _ _ false) by (exact w64 || reflexivity). rewrite rg_if, Nat.eqb_refl. reflexivity.
Qed.

Lemma e_cur k: (k < nq)%nat -> evb (isE 64 (rd R_cur) (Z.of_nat k)) (Nat.eqb k (r_cur r)).
Proof.
  intros L. pose proof nq_small. eapply evb_eq; [apply evb_is; [exact (ev_reg _ _ (mr_cur _ _ MR)) | change (Z.of_nat 64) with 64; lia]|].
  destruct (Nat.eqb_spec k (r_cur r)), (Z.eqb_spec (Z.of_nat (r_cur r)) (Z.of_nat k)); congruence || lia.
Qed.

(** *** The next state *)

(** [regs_next], for given values where the two machines differ. *)
Definition next_with (cu: nat) (ad sz: Z) (dn: nat -> bool) : regs :=
  match r_fsm r with
  | IDLE =>
      if wr U i s then mkregs IDLE none cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
      else if posted s then mkregs WRITE (r_done r) cleared (r_busy r) (r_cur r) (v_ret v) (fst (fst (st_case stores v))) (snd (fst (st_case stores v))) false (r_low r) (r_arv r) true true
      else if run s then
        match needed s with
        | Some _ => mkregs READ (r_done r) cleared (r_busy r) cu ad (r_wdat r) sz false (r_low r) true (r_awv r) (r_wv r)
        | None => mkregs IDLE none cleared (Z.eqb (v_status v) 1) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
        end
      else r
  | READ =>
      let arv := r_arv r && negb (i_arready i) in
      if rvalid U i s then
        if again U s then mkregs READ (r_done r) cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) true (rdata U s) true (r_awv r) (r_wv r)
        else mkregs IDLE dn cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) arv (r_awv r) (r_wv r)
      else mkregs READ (r_done r) cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) arv (r_awv r) (r_wv r)
  | WRITE =>
      let awv := r_awv r && negb (i_awready i) in let wv := r_wv r && negb (i_wready i) in
      if bvalid U i s then
        if again U s then mkregs WRITE (r_done r) cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) true (r_low r) (r_arv r) true true
        else mkregs NEXT (r_done r) cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) awv wv
      else mkregs WRITE (r_done r) cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) awv wv
  | NEXT => mkregs RESUME (r_done r) cleared (r_busy r) (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
  | RESUME => mkregs IDLE none cleared false (r_cur r) (r_addr r) (r_wdat r) (r_size r) (r_second r) (r_low r) (r_arv r) (r_awv r) (r_wv r)
  end.

Notation main := (mainA codes stores reread true single).

Lemma main_if s0: after s0 main =
  match r_fsm r with
  | IDLE => after s0 (idleA codes stores reread true single) | READ => after s0 (readA codes single)
  | WRITE => after s0 writeA | NEXT => after s0 (st_ F_RESUME) | RESUME => after s0 (resumeA codes single)
  end.
Proof.
  unfold mainA. rewrite (after_if _ _ _ _ _ _ _ e_idle), (after_if _ _ _ _ _ _ _ e_read), (after_if _ _ _ _ _ _ _ e_write),
    (after_if _ _ _ _ _ _ _ e_next), (after_if _ _ _ _ _ _ _ e_resume). destruct (r_fsm r); reflexivity.
Qed.

Lemma e_taken n b z j: evb (rdb n) b -> evb (inb j) z -> evb (andE (rdb n) (notE (inb j))) (b && negb z).
Proof. auto with wires. Qed.

(** Go through a list of writes, from the last. *)
Ltac wv := first [ eassumption | exact e_ret | exact (vo_ret _ VO) | exact (proj1 e_sizez) | exact (proj2 e_sizez) | exact (proj1 e_stdata) | exact (proj2 e_stdata) ].
Ltac w1 :=
  first
  [ rewrite (nw_after _ _ _ clear) by first [exact clear_pc | apply clear_nw; [lia | discriminate]]
  | rewrite clear_done by assumption
  | rewrite (nw_after _ _ _ answered) by first [exact answered_pc | apply answered_nw; [lia | discriminate]]
  | rewrite after_st by first [exact w3 | lia]
  | erewrite after_set; [|exact w64 | solve [eauto 20 with wires]]
  | progress change (set R_size (stsizeE stores)) with (wr1 R_size (zx (stsizeE stores)))
  | erewrite after_wr1; [|exact w64 | wv | wv] ];
  rewrite ?rg_if, ?pc_if, ?if_pc, ?fixed_eqb by lia; cbn [Nat.eqb]; try (destruct (kreg_eq KRpc KRpc) as [_|]; [|congruence]).
Ltac ws := unfold taken; cbn [acts fold_right]; repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b); repeat change (after ?s0 KAskip) with s0; repeat w1.
Ltac fields := constructor; cbn [r_fsm r_done r_lat r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv]; [.. | intros k L]; ws;
  try reflexivity; try apply MR; auto.

Theorem main_ok cu ad sz dn:
  (needed s <> None ->
     ev (pick codes single true curF) = (64%nat, Z.of_nat cu) /\ u64 (Z.of_nat cu) /\
     ev (pick codes single false addrF) = (64%nat, ad) /\ u64 ad /\ ev (pick codes single true sizeF) = (64%nat, sz) /\ 0 <= sz < 16) ->
  (rvalid U i s = true -> forall s0 k, (forall j, (j < nq)%nat -> s0 (rg (R_done j)) = b2z (r_done r j)) -> (k < nq)%nat -> after s0 answered (rg (R_done k)) = b2z (dn k)) ->
  mrel (next_with cu ad sz dn) (after st main).
Proof.
  intros P D. rewrite main_if. unfold next_with. destruct (r_fsm r) eqn:F.
  - unfold idleA. rewrite (after_if _ _ _ _ _ _ _ e_wr), (after_if _ _ _ _ _ _ _ e_posted), (after_if _ _ _ _ _ _ _ e_run), (after_if _ _ _ _ _ _ _ e_needed).
    destruct (wr U i s); [fields; rewrite (mr_fsm _ _ MR), F; reflexivity|].
    destruct (posted s); [fields; split; [reflexivity | apply e_stsize]|].
    destruct (run s); [|constructor; apply MR]. destruct (needed s).
    + destruct (P ltac:(discriminate)) as (P1 & P2 & P3 & P4 & P5 & P6). assert (u64 sz) by (unfold u64; lia). fields.
    + fields. rewrite (mr_fsm _ _ MR), F. reflexivity.
  - unfold readA. rewrite (after_if _ _ _ _ _ _ _ i_rva), (after_if _ _ _ _ _ _ _ e_again). destruct (rvalid U i s) eqn:RV; [destruct (again U s)|].
    + destruct (wi_rdata _ _ _ _ _ WI RV) as [E _]. assert (DR: u64 (rdata U s)).
      { unfold rdata. destruct (sl_rd (s_b U s)); [exact (flat_range _ 8 BYTES _) | unfold u64; lia]. }
      pose proof (ev_inp W st _ _ E DR). fields. rewrite (mr_fsm _ _ MR), F. reflexivity.
    + fields. apply D; [reflexivity | | exact L]. intros j J. ws. apply MR. exact J.
    + fields. rewrite (mr_fsm _ _ MR), F. reflexivity.
  - unfold writeA. rewrite (after_if _ _ _ _ _ _ _ i_bva), (after_if _ _ _ _ _ _ _ e_again).
    destruct (bvalid U i s); [destruct (again U s)|]; fields; rewrite (mr_fsm _ _ MR), F; reflexivity.
  - fields.
  - unfold resumeA. fields.
Qed.

(** *** The side of the CPU *)

Lemma inb_any j: exists b, evb (inb j) b /\ (x j = 0 -> b = false).
Proof.
  unfold UrsaWrapperProof.evb, inb. change (ev (cut 0 1 (inp j))) with (1%nat, mask 1 (Z.shiftr (mask 64 (x j)) 0)).
  rewrite Z.shiftr_0_r, mask_pow. change (2 ^ Z.of_nat 1) with 2. pose proof (Z.mod_pos_bound (mask 64 (x j)) 2 ltac:(lia)) as R.
  destruct (Z.eq_dec (mask 64 (x j) mod 2) 0) as [E|E]; [exists false; rewrite E; auto|]. exists true. split; [f_equal; cbn [b2z]; lia|].
  intros X. cbv beta in X. rewrite X in E. destruct E. reflexivity.
Qed.

Lemma e_accept: evb acceptE (accept U i s).
Proof. unfold acceptE. wires. unfold accept. rewrite (wi_ar _ _ _ _ _ WI). btauto. Qed.
Hint Resolve e_accept : wires.

Theorem front_ok s0: crel (cregs_next U view hold reread i s) (front_next (wr U i s) (c_reading c) p f) (after s0 (frontA codes hold reread)).
Proof.
  destruct IO as ([_ AX] & _ & PB). destruct (cr_idx _ _ _ CR) as [XH XR]. destruct (cr_held _ _ _ CR) as [HH HR].
  assert (HB: 0 <= hold < 2 ^ 16).
  { unfold fits in FITS. rewrite !andb_true_iff in FITS. destruct FITS as [[[[_ F1] F2] _] _]. apply Z.leb_le in F1. apply Z.ltb_lt in F2. lia. }
  assert (VI: exists z, ev (KEmux acceptE (inp I_aridx) (rd R_idx)) = (64%nat, z) /\ u64 z /\ z = c_idx (cregs_next U view hold reread i s) /\ ix z).
  { rewrite (ev_mux _ _ _ _ _ _ e_accept), (ev_reg _ _ XH). unfold cregs_next, ix, u64 in *. cbn [c_idx].
    destruct (accept U i s); eexists; (split; [first [apply ev_inp; [apply WI | unfold u64; lia] | reflexivity]|]); repeat split; auto; lia. }
  assert (VH: exists z, ev (zx (KEmux acceptE (cst 16 hold) (KEmux (orE (latchE codes reread) held0E) held16 (KEbinop KMinus held16 (cst 16 1))))) = (64%nat, z) /\ u64 z /\
                z = c_held (cregs_next U view hold reread i s) /\ 0 <= z < 2 ^ 16).
  { assert (H16: ev held16 = (16%nat, c_held c)) by (eapply ev_cut0; [exact (ev_reg _ _ HH) | exact HR]).
    assert (OR: evb (orE (latchE codes reread) held0E) (latch s || Z.eqb (c_held c) 0)) by auto with wires.
    exists (c_held (cregs_next U view hold reread i s)). unfold cregs_next. cbn [c_held].
    set (z := if accept U i s then hold else _). assert (ZR: 0 <= z < 2 ^ 16).
    { subst z. destruct (accept U i s), (latch s), (Z.eqb_spec (c_held c) 0); lia. }
    assert (u64 z) by (unfold u64; lia). split; [|auto]. apply ev_zx with (w := 16%nat); [|assumption].
    rewrite (ev_mux _ _ _ _ _ _ e_accept), (ev_mux _ _ _ _ _ _ OR). subst z. destruct (accept U i s); [apply ev_cst; exact HB|].
    destruct (latch s); cbn [orb]; [exact H16|]. destruct (Z.eqb_spec (c_held c) 0); [exact H16|].
    cbn [eval_kexpr cst]. change (eval_kexpr W st held16) with (ev held16). rewrite H16. cbn [eval_binop]. change (mask 16 1) with 1. rewrite mask_in by (change (Z.of_nat 16) with 16; lia). reflexivity. }
  destruct (inb_any I_rerr) as (b1 & B1 & N1). destruct (inb_any I_berr) as (b2 & B2 & N2).
  assert (FA: evb (orE (rdb R_fault) (orE (andE (fsmE F_READ) (andE (inb I_rvalid) (inb I_rerr))) (andE (fsmE F_WRITE) (andE (inb I_bvalid) (inb I_berr))))) false).
  { wires. assert (Y1: rvalid U i s && b1 = false) by (destruct (rvalid U i s) eqn:V; [apply N1, (proj2 (wi_rdata _ _ _ _ _ WI V)) | reflexivity]).
    assert (Y2: bvalid U i s && b2 = false) by (destruct (bvalid U i s) eqn:V; [apply N2, (wi_berr _ _ _ _ _ WI V) | reflexivity]).
    rewrite Y1, Y2, !andb_false_r. reflexivity. }
  assert (VD: exists z, ev (KEmux (rdb R_reading) (inp I_bus) (rd R_rdata)) = (64%nat, z) /\ u64 z /\ z = if c_reading c then p_bus p else f_rdata f).
  { rewrite (ev_mux _ _ _ _ _ _ e_reading). pose proof (RG R_rdata) as R. rewrite (cr_rdata _ _ _ CR) in R.
    destruct (c_reading c); eexists; (split; [first [apply ev_inp; [apply WI | exact PB] | exact (ev_reg _ _ (cr_rdata _ _ _ CR))]|]); auto. }
  destruct VI as (zi & VI1 & VI2 & VI3 & VI4). destruct VH as (zh & VH1 & VH2 & VH3 & VH4). destruct VD as (zd & VD1 & VD2 & VD3).
  unfold frontA.
  match goal with |- context [set R_held ?e] => change (set R_held e) with (wr1 R_held (zx e)) end.
  match type of FA with evb ?e _ => set (fe := e) in * end.
  constructor; ws; try (split; auto); auto; cbn [cregs_next front_next c_waiting c_reading f_bvalid f_rvalid]; f_equal.
  - destruct (accept U i s), (latch s); reflexivity.
  - rewrite <- VI3. exact VI4.
  - rewrite <- VH3. exact VH4.
Qed.

(** *** The outputs *)

Definition out_wires : list Z := [
  w_ctl U view reread i s; w_dat U view stores i s;
  word U s; w_wdata (r_addr r) (r_wdat r) (r_second r); w_wstrb (r_addr r) (r_size r) (r_second r);
  b2z (isst (r_fsm r) READ); b2z (isst (r_fsm r) WRITE);
  b2z (r_arv r); b2z (r_awv r); b2z (r_wv r);
  b2z (wr U i s); b2z (negb (f_rvalid f) && negb (c_reading c) && negb (c_waiting c));
  b2z (f_bvalid f); b2z (f_rvalid f); 0; f_rdata f ].

Lemma outs_at j: (j < 16)%nat -> ev (nth j (outs codes stores reread true) (cst 64 0)) = (64%nat, nth j out_wires 0).
Proof.
  intros L.
  assert (AR: evb (andE (notE (rdb R_rvalid)) (andE (notE (rdb R_reading)) (notE (rdb R_waiting)))) (negb (f_rvalid f) && negb (c_reading c) && negb (c_waiting c))) by (wires; destruct (f_rvalid f), (c_reading c), (c_waiting c); reflexivity).
  destruct j as [|j]; [exact (proj1 e_ctl)|].
  destruct j as [|j]; [exact (proj1 e_dat)|].
  destruct j as [|j]; [exact (proj1 e_word)|].
  destruct j as [|j]; [exact (proj1 e_wdata)|].
  destruct j as [|j]; [exact (ev_zx _ _ _ _ _ (proj1 e_wstrb) (proj2 e_wstrb))|].
  destruct j as [|j]; [exact (ev_zxb _ _ _ _ e_read)|].
  destruct j as [|j]; [exact (ev_zxb _ _ _ _ e_write)|].
  destruct j as [|j]; [exact (ev_reg _ _ (mr_arv _ _ MR))|].
  destruct j as [|j]; [exact (ev_reg _ _ (mr_awv _ _ MR))|].
  destruct j as [|j]; [exact (ev_reg _ _ (mr_wv _ _ MR))|].
  destruct j as [|j]; [exact (ev_zxb _ _ _ _ e_wr)|].
  destruct j as [|j]; [exact (ev_zxb _ _ _ _ AR)|].
  destruct j as [|j]; [exact (ev_reg _ _ (cr_bvalid _ _ _ CR))|].
  destruct j as [|j]; [exact (ev_reg _ _ (cr_rvalid _ _ _ CR))|].
  destruct j as [|j]; [exact (ev_reg _ _ (cr_fault _ _ _ CR))|].
  destruct j as [|j]; [exact (ev_reg _ _ (cr_rdata _ _ _ CR))|].
  lia.
Qed.

(** They fit their wires. *)
Lemma outs_u64 j: u64 (nth j out_wires 0).
Proof.
  assert (B: forall b, u64 (b2z b)) by (intros b; unfold u64; destruct b; cbn; lia).
  assert (Z0: u64 0) by (unfold u64; lia).
  destruct j as [|j]; [exact (proj2 e_ctl)|]. destruct j as [|j]; [exact (proj2 e_dat)|]. destruct j as [|j]; [exact (proj2 e_word)|].
  destruct j as [|j]; [exact (proj2 e_wdata)|]. destruct j as [|j]; [exact (proj2 e_wstrb)|].
  do 9 (destruct j as [|j]; [apply B|]). destruct j as [|j]; [exact Z0|].
  destruct j as [|j]; [cbn [nth out_wires]; rewrite <- (cr_rdata _ _ _ CR); apply RG | destruct j; exact Z0].
Qed.

(** An output is what the design asks with. *)
Lemma outs_ok s0 j: (j < 16)%nat -> after s0 (outsA codes stores reread true single) (rg (R_out j)) = mask 64 (st (KRext (O_ j) (nth j out_wires 0) 0)).
Proof.
  intros L. unfold outsA. change (after s0 (KAseq ?a ?b)) with (after (after s0 a) b). rewrite nw_after by (apply nw_loads; intros; nwt).
  change (acts (map ?g (seq 0 (length (outs codes stores reread true))))) with (loads g 16).
  destruct (after_loads W st (rg (R_out j)) (fun j => outA (R_out j) (O_ j) (nth j (outs codes stores reread true) (cst 64 0))) 16 j s0 L) as (s' & _ & E); [intros; nwt|].
  rewrite E. unfold outA. erewrite (after_wr1 W st s'); [|exact w64 | cbn [eval_kexpr]; rewrite (outs_at j L); reflexivity | apply mask_u64]. rewrite rg_if, Nat.eqb_refl. reflexivity.
Qed.

Lemma olat_ok s0 k z: (k < nq)%nat -> ev (latE codes single k) = (64%nat, z) ->
  after s0 (outsA codes stores reread true single) (rg (R_olat k)) = mask 64 (st (KRext (O_lat k) z 0)).
Proof.
  intros L LE. unfold outsA. change (after s0 (KAseq ?a ?b)) with (after (after s0 a) b). set (s1 := after s0 _).
  destruct (after_loads W st (rg (R_olat k)) (fun k => outA (R_olat k) (O_lat k) (latE codes single k)) nq k s1 L) as (s' & _ & E); [intros; nwt|].
  rewrite E. unfold outA. erewrite (after_wr1 W st s'); [|exact w64 | cbn [eval_kexpr]; rewrite LE; reflexivity | apply mask_u64]. rewrite rg_if, Nat.eqb_refl. reflexivity.
Qed.

(** *** The whole rule *)

Notation rule := (kd_rule (wrap codes stores hold reread true single)).

Lemma rule_main q: (match q with KRpc => True | KRpseudo _ => exists n, q = rg n /\ ((n < 16)%nat \/ exists k, n = R_done k \/ n = R_lat k) | _ => False end) ->
  after st rule q = after st main q.
Proof.
  intros Q. cbn [kd_rule wrap]. change (after st (KAseq main (KAseq (frontA codes hold reread) (outsA codes stores reread true single)))) with
    (after (after (after st main) (frontA codes hold reread)) (outsA codes stores reread true single)).
  assert (N: nw q (frontA codes hold reread) /\ nw q (outsA codes stores reread true single)).
  { destruct q; try contradiction; [|destruct Q as (n & -> & [L|(k & [->| ->])])];
      (split; [unfold frontA; nwt | split; [apply nw_loads with (n := 16%nat) | apply nw_loads]; intros; nwt]). }
  destruct N. rewrite !nw_after by assumption. reflexivity.
Qed.

Lemma rule_mrel q: mrel q (after st main) -> mrel q (after st rule).
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12].
  constructor; try (rewrite rule_main; [assumption | first [exact I | eexists; split; [reflexivity | left; lia]]]).
  intros k L. rewrite rule_main; [auto|]. eexists. split; [reflexivity|]. right. exists k. auto.
Qed.

Lemma rule_crel: crel (cregs_next U view hold reread i s) (front_next (wr U i s) (c_reading c) p f) (after st rule).
Proof.
  change (after st rule) with (after (after (after st main) (frontA codes hold reread)) (outsA codes stores reread true single)).
  assert (N: forall n, (n < 32)%nat -> nw (rg n) (outsA codes stores reread true single)) by (intros n L; split; [apply nw_loads with (n := 16%nat) | apply nw_loads]; intros; nwt).
  destruct (front_ok (after st main)). constructor; rewrite nw_after by (apply N; lia); assumption.
Qed.

Lemma after_ranged a: forall s0, ranged s0 -> ranged (after s0 a).
Proof.
  induction a as [|q e|a IHa b IHb|c0 a IHa b IHb]; intros s0 R; cbn [UrsaWrapperProof.after]; auto.
  - intros n. destruct (kreg_eq (rg n) q) as [<-|]; [rewrite w64; apply mask_u64 | apply R].
  - destruct (Z.eqb _ 0); auto.
Qed.

Lemma bytes_next: bytes (mem_next U i s).
Proof.
  unfold mem_next. destruct (bdone U i s); [|exact BYTES]. destruct (sl_aw (s_b U s)), (sl_w (s_b U s)) as [[]|]; try exact BYTES.
  intros a. unfold wr_word. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply BYTES].
Qed.


(** *** [step]: a register for the answer to each load *)

Definition nolat (q: regs) : regs :=
  mkregs (r_fsm q) (r_done q) cleared (r_busy q) (r_cur q) (r_addr q) (r_wdat q) (r_size q) (r_second q) (r_low q) (r_arv q) (r_awv q) (r_wv q).
Lemma mrel_nolat a b q: mrel a q -> nolat a = nolat b -> mrel b q.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12] E. unfold nolat in E. injection E. intros E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12.
  constructor; rewrite <- ?E1, <- ?E2, <- ?E3, <- ?E4, <- ?E5, <- ?E6, <- ?E7, <- ?E8, <- ?E9, <- ?E10, <- ?E11, <- ?E12; assumption.
Qed.

Lemma off_if a b: a && negb b = if b then false else a.
Proof. destruct a, b; reflexivity. Qed.

Lemma of_nat_u64 k: (k < nq)%nat -> u64 (Z.of_nat k).
Proof. pose proof nq_small. unfold u64. lia. Qed.

Section EACH.

Hypothesis EACH: single = false.
Hypothesis LR: lrel r st.

Lemma pick_each g gate k n a z: needed s = Some (k, n, a) -> ev (g k (nth k codes 0)) = (64%nat, z) -> ev (pick codes single gate g) = (64%nat, z).
Proof.
  intros N E. unfold pick. rewrite EACH; cbv iota. eapply (e_first g z codes 0) with (ql := v_reqs v); [reflexivity | reflexivity | exact nq_reqs | reflexivity | exact N | exact E].
Qed.

Lemma answered_done s0 k: (k < nq)%nat -> after s0 answered (rg (R_done k)) = b2z (upd (r_done r) (r_cur r) true k).
Proof.
  intros L. unfold UrsaWrapper.answered. rewrite EACH; cbv iota.
  match goal with |- after _ (loads ?h _) ?q = _ => destruct (after_loads W st q h nq k s0 L) as (s' & _ & E); [intros; nwt|] end.
  rewrite E. cbv beta zeta. change (after s' (KAseq ?a ?b)) with (after (after s' a) b). rewrite nw_after by nwt.
  erewrite after_set; [|exact w64 | apply evb_or; [exact (e_cur k L) | exact (e_done k L)]]. rewrite rg_if, Nat.eqb_refl.
  unfold upd. destruct (Nat.eqb k (r_cur r)); reflexivity.
Qed.

Lemma answered_lat s0 k: rvalid U i s = true -> (k < nq)%nat ->
  after s0 answered (rg (R_lat k)) = upd (r_lat r) (r_cur r) (w_loaded (r_addr r) (r_size r) (rdata U s) (r_low r) (r_second r)) k.
Proof.
  intros V L. unfold UrsaWrapper.answered. rewrite EACH; cbv iota.
  match goal with |- after _ (loads ?h _) ?q = _ => destruct (after_loads W st q h nq k s0 L) as (s' & _ & E); [intros; nwt|] end.
  rewrite E. cbv beta zeta. change (after s' (KAseq ?a ?b)) with (after (after s' a) b). destruct (e_loaded V) as [LE LU].
  set (z := w_loaded _ _ _ _ _) in *.
  assert (X: ev (KEmux (isE 64 (rd R_cur) (Z.of_nat k)) loadedE (rd (R_lat k))) = (64%nat, upd (r_lat r) (r_cur r) z k) /\ u64 (upd (r_lat r) (r_cur r) z k)).
  { rewrite (ev_mux _ _ _ _ _ _ (e_cur k L)), LE, (ev_reg _ _ (LR k L)). unfold upd. destruct (Nat.eqb k (r_cur r)); [auto|].
    split; [reflexivity|]. rewrite <- (LR k L). apply RG. }
  rewrite (after_wr1 _ _ _ _ _ _ _ w64 (proj1 X) (proj2 X)), rg_if, Nat.eqb_refl. reflexivity.
Qed.

Lemma clear_lat s0 k: (k < nq)%nat -> after s0 clear (rg (R_lat k)) = 0.
Proof.
  intros L. unfold UrsaWrapper.clear. rewrite EACH; cbv iota. change (after s0 (KAseq ?a ?b)) with (after (after s0 a) b). set (s1 := after s0 _).
  match goal with |- after _ (loads ?h _) ?q = _ => destruct (after_loads W st q h nq k s1 L) as (s' & _ & E); [intros; nwt|] end.
  rewrite E, (after_wr1 _ _ _ _ _ 0) by (exact w64 || reflexivity || (unfold u64; lia)). rewrite rg_if, Nat.eqb_refl. reflexivity.
Qed.

Theorem main_each: mrel (regs_next U view stores reread i s) (after st main) /\ lrel (regs_next U view stores reread i s) (after st main).
Proof.
  split.
  - set (cu := match needed s with Some (k, _, _) => k | None => O end). set (sz := match needed s with Some (_, n, _) => n | None => 0 end).
    set (ad := match needed s with Some (_, _, a) => a | None => 0 end).
    apply (mrel_nolat (next_with cu ad sz (upd (r_done r) (r_cur r) true))).
    + apply main_ok; [|intros _ s0 k _ L; apply answered_done; exact L]. intros N. destruct (needed s) as [[[k n] a]|] eqn:ND; [|congruence]. subst cu ad sz.
      destruct (UrsaOneAnswer.needed_some _ _ _ _ _ ND) as (NE & NZ & _).
      assert (L: (k < nq)%nat) by (rewrite <- nq_reqs; apply nth_error_Some; congruence).
      destruct (req_at k L) as (a' & N' & AR & AX). rewrite NE in N'. injection N' as CN <-. pose proof (codes_size k L) as CS. rewrite <- CN in CS. replace (n + 256 - 256) with n in CS by lia.
      split; [eapply pick_each; [exact ND|]; apply ev_cst; exact (of_nat_u64 k L)|]. split; [exact (of_nat_u64 k L)|].
      split; [eapply pick_each; [exact ND|]; exact (ev_addr k a AX AR)|]. split; [exact AR|]. split; [|exact CS].
      eapply pick_each; [exact ND|]. unfold sizeF. rewrite <- CN. replace (n + 256 - 256) with n by lia. apply ev_cst. change (Z.of_nat 64) with 64. lia.
    + unfold next_with, regs_next, nolat. rewrite !off_if. subst cu ad sz. destruct (r_fsm r) eqn:F.
      * destruct (wr U i s), (posted s), (run s), (needed s) as [[[k n] a]|]; cbn; rewrite ?F; reflexivity.
      * destruct (rvalid U i s), (again U s); reflexivity.
      * destruct (bvalid U i s), (again U s); reflexivity.
      * reflexivity.
      * reflexivity.
  - intros k L. pose proof (LR k L) as LK. rewrite main_if. unfold regs_next. destruct (r_fsm r) eqn:F.
    + unfold idleA. rewrite (after_if _ _ _ _ _ _ _ e_wr), (after_if _ _ _ _ _ _ _ e_posted), (after_if _ _ _ _ _ _ _ e_run), (after_if _ _ _ _ _ _ _ e_needed).
      destruct (wr U i s); [apply clear_lat; exact L|]. destruct (posted s); [rewrite nw_after by nwt; exact LK|]. destruct (run s); [|exact LK].
      destruct (needed s) as [[[k' n] a]|]; [rewrite nw_after by nwt; exact LK|]. apply clear_lat. exact L.
    + unfold readA. rewrite (after_if _ _ _ _ _ _ _ i_rva), (after_if _ _ _ _ _ _ _ e_again). destruct (rvalid U i s) eqn:V; [destruct (again U s)|]; [rewrite nw_after by nwt; exact LK | | rewrite nw_after by nwt; exact LK].
      cbn [acts fold_right]. repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b). change (after ?s0 KAskip) with s0. apply answered_lat; [exact V | exact L].
    + unfold writeA. rewrite nw_after by nwt. destruct (bvalid U i s); [destruct (again U s)|]; exact LK.
    + rewrite nw_after by nwt. exact LK.
    + unfold resumeA. repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b). apply clear_lat. exact L.
Qed.

Lemma lat_each k: (k < nq)%nat -> ev (latE codes single k) = (64%nat, r_lat r k).
Proof. intros L. unfold latE. rewrite EACH; cbv iota. exact (ev_reg _ _ (LR k L)). Qed.

End EACH.

(** *** [step1]: one register for the answers *)

Section ONE.

Hypothesis ONE: single = true.
Variable s1: sys1 U.
Hypothesis FULL: s = full U view s1.
Notation r1 := (s1_r U s1).
Hypothesis AR: st (rg R_answer) = o_answer r1.

Lemma lor_rng n a b: 0 <= n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> 0 <= Z.lor a b < 2 ^ n.
Proof.
  intros N A B. replace (Z.lor a b) with (Z.lor a b mod two_p n).
  - rewrite two_p_equiv. apply Z.mod_pos_bound. lia.
  - rewrite UrsaCircuit.mod_pow2_lor, two_p_equiv, !Z.mod_small by assumption. reflexivity.
Qed.

Lemma any_rng n h: 0 <= n -> forall l k, (forall j q, nth_error l j = Some q -> 0 <= h (k + j)%nat q < 2 ^ n) -> 0 <= any h k l < 2 ^ n.
Proof.
  intros N. induction l as [|q l IH]; intros k H; cbn [any]; [split; [lia | apply Z.pow_pos_nonneg; lia]|].
  apply lor_rng; [exact N | specialize (H O q eq_refl); rewrite Nat.add_0_r in H; exact H |]. apply IH. intros j q' J. rewrite Nat.add_succ_comm. exact (H (S j) q' J).
Qed.

Lemma req_nth j c0 a: nth_error (v_reqs v) j = Some (c0, a) -> (j < nq)%nat /\ nth j codes 0 = c0 /\ x (I_req j) = a /\ u64 a.
Proof.
  intros N. assert (L: (j < nq)%nat) by (rewrite <- nq_reqs; apply nth_error_Some; congruence).
  destruct (req_at j L) as (a' & N' & R & X). rewrite N in N'. injection N' as -> <-. auto.
Qed.

Lemma pick_one (g: nat -> Z -> kexpr) (gate: bool) (h: nat -> Z * Z -> Z):
  (forall j c0 a, nth_error (v_reqs v) j = Some (c0, a) -> ev ((if gate then ifneed g else g) j c0) = (64%nat, h j (c0, a)) /\ u64 (h j (c0, a))) ->
  ev (pick codes single gate g) = (64%nat, any h 0 (v_reqs v)) /\ u64 (any h 0 (v_reqs v)).
Proof.
  intros H. unfold pick. rewrite ONE; cbv iota. apply e_any; [apply VO | reflexivity|]. intros j [c0 a] N. exact (H j c0 a N).
Qed.

Lemma ev_ifneed (g: nat -> Z -> kexpr) j c0 z: (j < nq)%nat -> ev (g j c0) = (64%nat, z) -> u64 z -> ev (ifneed g j c0) = (64%nat, if nd j then z else 0) /\ u64 (if nd j then z else 0).
Proof.
  intros L E Z0. unfold ifneed. rewrite (ev_mux _ _ _ _ _ _ (e_need j L)), E. destruct (nd j); split; auto. unfold u64. lia.
Qed.

Lemma answered_done1 s0 k: (forall j, (j < nq)%nat -> s0 (rg (R_done j)) = b2z (r_done r j)) -> (k < nq)%nat ->
  after s0 answered (rg (R_done k)) = b2z (r_done r k || nd k).
Proof.
  intros _ L. unfold UrsaWrapper.answered. rewrite ONE; cbv iota. change (after s0 (KAseq ?a ?b)) with (after (after s0 a) b). set (s2 := after s0 _).
  match goal with |- after _ (loads ?h _) ?q = _ => destruct (after_loads W st q h nq k s2 L) as (s' & _ & E); [intros; nwt|] end.
  rewrite E. erewrite after_set; [|exact w64 | apply evb_or; [exact (e_done k L) | exact (e_need k L)]]. rewrite rg_if, Nat.eqb_refl. reflexivity.
Qed.

Lemma clear_answer s0: after s0 clear (rg R_answer) = 0.
Proof. unfold UrsaWrapper.clear. rewrite ONE; cbv iota. change (after s0 (KAseq ?a ?b)) with (after (after s0 a) b). rewrite (after_wr1 _ _ _ _ _ 0) by (exact w64 || reflexivity || (unfold u64; lia)). rewrite rg_if. reflexivity. Qed.

Lemma answered_answer s0: rvalid U i s = true -> after s0 answered (rg R_answer) = w_loaded (r_addr r) (r_size r) (rdata U s) (r_low r) (r_second r).
Proof.
  intros V. unfold UrsaWrapper.answered. rewrite ONE; cbv iota. change (after s0 (KAseq ?a ?b)) with (after (after s0 a) b). rewrite nw_after by (apply nw_loads; intros; nwt).
  destruct (e_loaded V) as [LE LU]. rewrite (after_wr1 _ _ _ _ _ _ _ w64 LE LU), rg_if. reflexivity.
Qed.

Theorem main_one l: mrel (regs_of1 l (regs1_next U view stores reread i s1)) (after st main) /\ after st main (rg R_answer) = o_answer (regs1_next U view stores reread i s1).
Proof.
  split.
  - set (cu := any (fun k _ => if nd k then Z.of_nat k else 0) 0 (v_reqs v)). set (ad := any (fun _ q => snd q) 0 (v_reqs v)).
    set (sz := any (fun k q => if nd k then fst q - 256 else 0) 0 (v_reqs v)).
    apply (mrel_nolat (next_with (Z.to_nat cu) ad sz (fun k => r_done r k || nd k))).
    + apply main_ok; [|intros _; exact answered_done1]. intros _.
      assert (CU: ev (pick codes single true curF) = (64%nat, cu) /\ u64 cu).
      { apply pick_one. intros j c0 a N. destruct (req_nth _ _ _ N) as (L & _). cbn [ifneed]. apply ev_ifneed; [exact L | | exact (of_nat_u64 j L)]. apply ev_cst. exact (of_nat_u64 j L). }
      assert (AD: ev (pick codes single false addrF) = (64%nat, ad) /\ u64 ad).
      { apply pick_one. intros j c0 a N. destruct (req_nth _ _ _ N) as (L & _ & X & RA). split; [exact (ev_addr j a X RA) | exact RA]. }
      assert (SZ: ev (pick codes single true sizeF) = (64%nat, sz) /\ u64 sz).
      { apply pick_one. intros j c0 a N. destruct (req_nth _ _ _ N) as (L & C & _). pose proof (codes_size j L) as CS. rewrite C in CS.
        cbn [fst]. apply ev_ifneed; [exact L | apply ev_cst; change (Z.of_nat 64) with 64; lia | unfold u64; lia]. }
      destruct CU as [C1 C2], AD as [D1 D2], SZ as [Z1 _]. assert (E: Z.of_nat (Z.to_nat cu) = cu) by (apply Z2Nat.id, C2). rewrite E.
      repeat (split; [assumption|]). apply (any_rng 4); [lia|]. intros j [c0 a] N. destruct (req_nth _ _ _ N) as (L & C & _). pose proof (codes_size j L) as CS. rewrite C in CS.
      cbn [fst Nat.add]. change (2 ^ 4) with 16. destruct (nd j); lia.
    + pose proof needed_some as NS. rewrite <- nq_reqs in NS. unfold next_with, regs1_next, nolat. rewrite !off_if. subst cu ad sz. rewrite FULL in *.
      cbn [full s_r s_u regs_of1 r_fsm r_done r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv] in *. destruct (o_fsm r1) eqn:F.
      * destruct (wr U i (full U view s1)), (posted (full U view s1)), (run (full U view s1)); try reflexivity; try (cbn; rewrite ?F; reflexivity). rewrite NS. destruct (needed (full U view s1)) as [[[k n] a]|]; reflexivity.
      * destruct (rvalid U i (full U view s1)), (again U (full U view s1)); reflexivity.
      * destruct (bvalid U i (full U view s1)), (again U (full U view s1)); reflexivity.
      * reflexivity.
      * reflexivity.
  - pose proof needed_some as NS. rewrite <- nq_reqs in NS. assert (FS: r_fsm r = o_fsm r1) by (rewrite FULL; reflexivity). rewrite main_if, FS. unfold regs1_next. pose proof answered_answer as AA. rewrite FULL in AA, NS.
    cbn [full s_r s_u regs_of1 r_fsm r_done r_busy r_cur r_addr r_wdat r_size r_second r_low r_arv r_awv r_wv] in *. destruct (o_fsm r1) eqn:F.
    + unfold idleA. rewrite (after_if _ _ _ _ _ _ _ e_wr), (after_if _ _ _ _ _ _ _ e_posted), (after_if _ _ _ _ _ _ _ e_run), (after_if _ _ _ _ _ _ _ e_needed). rewrite FULL.
      destruct (wr U i (full U view s1)); [exact (clear_answer _)|]. destruct (posted (full U view s1)); [rewrite nw_after by nwt; exact AR|]. destruct (run (full U view s1)); [|exact AR].
      rewrite NS. destruct (needed (full U view s1)) as [[[k' n] a]|]; [rewrite nw_after by nwt; exact AR|]. exact (clear_answer _).
    + unfold readA. rewrite (after_if _ _ _ _ _ _ _ i_rva), (after_if _ _ _ _ _ _ _ e_again). rewrite FULL. destruct (rvalid U i (full U view s1)) eqn:V; [destruct (again U (full U view s1))|]; [rewrite nw_after by nwt; exact AR | | rewrite nw_after by nwt; exact AR].
      cbn [acts fold_right]. repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b). change (after ?s0 KAskip) with s0. apply AA. reflexivity.
    + unfold writeA. rewrite nw_after by nwt. destruct (bvalid U i (full U view s1)); [destruct (again U (full U view s1))|]; exact AR.
    + rewrite nw_after by nwt. exact AR.
    + unfold resumeA. repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b). exact (clear_answer _).
Qed.

Lemma lat_one k: (k < nq)%nat -> ev (latE codes single k) = (64%nat, r_lat r k) /\ u64 (r_lat r k).
Proof.
  intros L. destruct (req_at k L) as (a & N & _). pose proof (codes_size k L) as CS. unfold latE. rewrite ONE, (ev_mux _ _ _ _ _ _ (e_done k L)).
  rewrite FULL in N |- *. cbn [full s_r s_u regs_of1 r_done r_lat] in *. unfold lat_wire. rewrite N. destruct (o_done r1 k); [|split; [reflexivity | unfold u64; lia]].
  set (n := 8 * (nth k codes 0 - 256)) in *.
  assert (C: nth k codes 0 - 256 <= 8). { unfold fits in FITS. rewrite !andb_true_iff in FITS. destruct FITS as [[_ F] _]. rewrite forallb_forall in F.
    specialize (F _ (nth_In codes 0 L)). cbn [existsb] in F. rewrite !orb_true_iff, !Z.eqb_eq in F. lia. }
  assert (R: u64 (o_answer r1 mod 2 ^ n)). { pose proof (Z.mod_pos_bound (o_answer r1) (2 ^ n) ltac:(apply Z.pow_pos_nonneg; lia)). assert (2 ^ n <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). unfold u64. lia. }
  split; [|exact R]. apply (ev_zx _ _ _ (Z.to_nat n)); [|exact R]. rewrite (ev_cut _ _ _ _ _ _ _ (ev_reg _ _ AR)). change (Z.of_nat 0) with 0.
  rewrite Z.shiftr_0_r, mask_pow, Z2Nat.id by lia. reflexivity.
Qed.

End ONE.

End CYCLE.

(** ** The two machines, and the design *)

Notation rule := (kd_rule (wrap codes stores hold reread true single)).
Notation cregs_next := (cregs_next U view hold reread).

(** The registers of the design hold a state of [step] .. *)
Record rel (s: sys) (f: front) (st: kstate) : Prop := {
  rl_regs: mrel (s_r U s) st; rl_lat: lrel (s_r U s) st;
  rl_cpu: crel (s_c U s) f st; rl_ranged: ranged st; rl_bytes: bytes (s_m U s)
}.

(** .. or of [step1]. *)
Record rel1 (s: sys1 U) (f: front) (st: kstate) : Prop := {
  r1_regs: mrel (s_r U (full U view s)) st; r1_answer: st (rg R_answer) = o_answer (s1_r U s);
  r1_cpu: crel (s1_c U s) f st; r1_ranged: ranged st; r1_bytes: bytes (s1_m U s)
}.

(** The registers that take the answers to the outputs, after the cycle:
    the outputs were [out_wires] and the answers to the loads. *)
Definition asked (i: inputs) (s: sys) (f: front) (x: Z -> Z -> Z -> Z) (st': kstate) : Prop :=
  (forall j, (j < 16)%nat -> st' (rg (R_out j)) = mask 64 (x (O_ j) (nth j (out_wires i s f) 0) 0)) /\
  (forall k, (k < nq)%nat -> st' (rg (R_olat k)) = mask 64 (x (O_lat k) (r_lat (s_r U s) k) 0)).

Lemma rule_outs st s0: after ww st s0 rule = after ww st (after ww st (after ww st s0 (mainA codes stores reread true single)) (frontA codes hold reread)) (outsA codes stores reread true single).
Proof. reflexivity. Qed.

Theorem design_step i p s f st: single = false ->
  view_ok (view (s_u U s)) -> inputs_ok i p -> wired i p s f (fun c => st (KRext c 0 0)) -> rel s f st ->
  rel (step i s) (front_next (wr U i s) (c_reading (s_c U s)) p f) (after ww st st rule) /\ asked i s f (fun c a b => st (KRext c a b)) (after ww st st rule).
Proof.
  intros SG VO IO WI [MR LR CR RG B]. destruct (main_each i p s f st VO B WI MR CR RG SG LR) as [M L]. split; [split|split].
  - apply rule_mrel. exact M.
  - intros k LK. rewrite rule_main; [exact (L k LK)|]. eexists. split; [reflexivity|]. right. exists k. auto.
  - apply rule_crel; assumption.
  - apply after_ranged. exact RG.
  - apply bytes_next. exact B.
  - intros j J. rewrite rule_outs. eapply outs_ok; eassumption.
  - intros k K. rewrite rule_outs. apply (olat_ok st _ k _ K). apply lat_each; assumption.
Qed.

Theorem design_step1 i p s f st: single = true ->
  view_ok (view (s1_u U s)) -> inputs_ok i p -> wired i p (full U view s) f (fun c => st (KRext c 0 0)) -> rel1 s f st ->
  rel1 (step1 U ucyc view stores hold reread i s) (front_next (wr U i (full U view s)) (c_reading (s1_c U s)) p f) (after ww st st rule) /\
  asked i (full U view s) f (fun c a b => st (KRext c a b)) (after ww st st rule).
Proof.
  intros SG VO IO WI [MR AR CR RG B]. destruct (main_one i p (full U view s) f st VO B WI MR CR RG SG s eq_refl AR (v_reqs (view (s1_u U (step1 U ucyc view stores hold reread i s))))) as [M A]. split; [split|split].
  - apply rule_mrel. exact M.
  - rewrite rule_main; [exact A|]. eexists. split; [reflexivity|]. left. lia.
  - apply (rule_crel i p (full U view s) f st); assumption.
  - apply after_ranged. exact RG.
  - apply (bytes_next i (full U view s)). exact B.
  - intros j J. rewrite rule_outs. eapply outs_ok; eassumption.
  - intros k K. rewrite rule_outs. apply (olat_ok st _ k _ K). eapply lat_one; try eassumption. reflexivity.
Qed.

(** The outputs, and the answers to the loads, fit their wires. *)
Theorem design_range i p s f st: view_ok (view (s_u U s)) -> inputs_ok i p -> wired i p s f (fun c => st (KRext c 0 0)) -> rel s f st ->
  (forall j, u64 (nth j (out_wires i s f) 0)) /\ (forall k, (k < nq)%nat -> u64 (r_lat (s_r U s) k)).
Proof.
  intros VO IO WI [MR LR CR RG B]. split; [intros j; eapply outs_u64; eassumption|]. intros k K. rewrite <- (LR k K). apply RG.
Qed.

Theorem design_range1 i p s f st: single = true -> view_ok (view (s1_u U s)) -> inputs_ok i p -> wired i p (full U view s) f (fun c => st (KRext c 0 0)) -> rel1 s f st ->
  (forall j, u64 (nth j (out_wires i (full U view s) f) 0)) /\ (forall k, (k < nq)%nat -> u64 (r_lat (s_r U (full U view s)) k)).
Proof.
  intros SG VO IO WI [MR AR CR RG B]. split; [intros j; eapply outs_u64; eassumption|]. intros k K. eapply lat_one; try eassumption. reflexivity.
Qed.

(** After a reset: no answers, and nothing under way. *)
Definition regs0 : regs := mkregs IDLE none cleared false O 0 0 0 false 0 false false false.
Definition regs10 : regs1 := mkregs1 IDLE none 0 false O 0 0 0 false 0 false false false.
Definition cregs0 : cregs := mkcregs false false 0 0.
Definition front0 : front := mkfront false false 0.

End STEP.
