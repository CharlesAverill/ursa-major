(** * Ursa Major: the netlist that asks for the loads ahead

    [ahead_net_ok]: a clock cycle of the netlist of [UrsaAhead.ahead_design] is one
    of the machine [hstep], and its outputs are [houts].  [hstep] is
    [UrsaAheadFsm.hnext] with the wires in place of the wrapper's state
    ([hstep_hnext]). *)

From Koika Require Import Environments.
Require Import Coqlib AST.
Require Import KIR KIRwf KIRtoKoika KoikaUnit KoikaPackage UrsaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaAdapterData UrsaAdapterFsm.
Require UrsaBits.
Require Import UrsaWrapper UrsaWrapperCircuit UrsaWrapperProof UrsaWrapperNet UrsaWrapperWires UrsaAhead UrsaAheadFsm.
Import ListNotations.
Local Open Scope Z_scope.

(** The wires: the wrapper's arvalid, rready and control word; the memory's
    arready, rvalid and rdata; the CPU's awvalid; the unit's loads. *)
Record hpins : Type := mkhpins { n_arvalid: bool; n_rready: bool; n_ctl: Z; n_arready: bool; n_rvalid: bool; n_awvalid: bool; n_rdata: Z; n_reqs: list (Z * Z) }.

Section GATES.
Variable p: hpins.
Variable h: hregs.
Definition o_open : bool := n_rready p && negb (n_arvalid p).
Definition o_take : bool := h_arv h && n_arready p.
Definition o_ready : bool := negb (Nat.eqb (h_cnt h) 0) || o_take.
Definition o_given : bool := n_arvalid p && o_ready.
Definition o_more : bool := o_take && (w_two (h_addr h) (h_size h) && negb (h_sec h)).
Definition o_load : bool := o_take && negb o_more || n_rready p && (Nat.eqb (h_ak h) 0 && negb (h_arv h)).
Definition hstep : hregs :=
  let c := (h_cnt h + (if o_take then 1 else 0) - (if o_given then 1 else 0))%nat in
  if o_load then
    match first_need (before (h_ak h)) 0 (n_reqs p) with
    | Some (k, n, a) => mkh true a n false (S k) c
    | None => mkh false (h_addr h) (h_size h) false (S (pred (length (n_reqs p)))) c
    end
  else mkh (h_arv h) (h_addr h) (h_size h) (h_sec h || o_more) (if on (n_ctl p) then 0 else h_ak h) c.
Definition houts : list Z :=
  [hword h; b2z (h_arv h); b2z o_open; b2z o_ready; b2z (n_rvalid p && o_open); b2z (n_awvalid p && Nat.eqb (h_ak h) 0); if o_open then n_rdata p else 0].
End GATES.

Section NET.

Variable codes: list Z.
Hypothesis OK: ahead_ok codes = true.
Notation D := (ahead_design codes).
Notation nq := (length codes).

Lemma ok_fits: (0 < nq)%nat /\ Z.of_nat nq < 2 ^ 16 /\ forall c, In c codes -> c = 257 \/ c = 258 \/ c = 260 \/ c = 264.
Proof.
  unfold ahead_ok, ahead_fits in OK. rewrite !andb_true_iff in OK. destruct OK as [[[[A B] C] _] _].
  split; [apply Nat.ltb_lt; exact A|]. split; [apply Z.ltb_lt; exact B|]. intros c I. rewrite forallb_forall in C. specialize (C c I).
  apply existsb_exists in C as (x & X & E). apply Z.eqb_eq in E. subst x. cbn in X. intuition.
Qed.
Lemma ok_wf: kd_wf D = true.
Proof. unfold ahead_ok in OK. rewrite !andb_true_iff in OK. tauto. Qed.
Lemma ok_once: exists l, once (kd_rule D) = Some l.
Proof. unfold ahead_ok in OK. rewrite !andb_true_iff in OK. destruct OK as [_ O]. destruct (once _); [eauto | discriminate]. Qed.

(** Its inputs *)
Definition ahead_in (p: hpins) (c: Z) : Z :=
  if Z.ltb c 100064 then
    nth (Z.to_nat (c - 100000)) [b2z (n_arvalid p); b2z (n_rready p); n_ctl p; b2z (n_arready p); b2z (n_rvalid p); b2z (n_awvalid p); n_rdata p] 0
  else snd (nth (Z.to_nat ((c - 100064) / 3)) (n_reqs p) (0, 0)).

(** The registers hold the state [h].  The address means something only while
    it is asked for. *)
Record ah_state (h: hregs) (st: kstate) : Prop := {
  hs_arv: st (rg H_arv) = b2z (h_arv h);
  hs_addr: h_arv h = true -> st (rg H_addr) = h_addr h /\ st (rg H_size) = h_size h /\ 0 <= h_addr h < 2 ^ 64 /\ 0 <= h_size h < 16;
  hs_sec: st (rg H_sec) = b2z (h_sec h);
  hs_ak: st (rg H_ak) = Z.of_nat (h_ak h) /\ (h_ak h <= nq)%nat;
  hs_cnt: st (rg H_cnt) = Z.of_nat (h_cnt h)
}.
Definition ah_holds (h: hregs) (e: kenv D) : Prop := exists st, krel D st e /\ ah_state h st.

Record pins_fit (p: hpins) : Prop := {
  pf_ctl: 0 <= n_ctl p < 2 ^ 64; pf_rdata: 0 <= n_rdata p < 2 ^ 64;
  pf_codes: map fst (n_reqs p) = codes;
  pf_reqs: forall k c a, nth_error (n_reqs p) k = Some (c, a) -> 0 <= a < 2 ^ 64
}.

Section CYCLE.

Variable p: hpins.
Variable h: hregs.
Variable st: kstate.
Notation W := (kreg_width D).
Notation ev := (eval_kexpr W st).
Notation evb := (evb W st).
Hypothesis PF: pins_fit p.
Hypothesis IN: forall c, out_code c = false -> st (KRext c 0 0) = ahead_in p c.
Hypothesis HS: ah_state h st.
Hypothesis CB: Z.of_nat (h_cnt h) < 2 ^ 31.

Lemma w64 n: W (rg n) = 64%nat. Proof. reflexivity. Qed.
Hint Resolve w64 evb_and evb_or evb_not : ah.

Lemma e_arvalid: evb (inb J_arvalid) (n_arvalid p). Proof. apply evb_inb. exact (IN J_arvalid eq_refl). Qed.
Lemma e_rready: evb (inb J_rready) (n_rready p). Proof. apply evb_inb. exact (IN J_rready eq_refl). Qed.
Lemma e_arready: evb (inb J_arready) (n_arready p). Proof. apply evb_inb. exact (IN J_arready eq_refl). Qed.
Lemma e_rvalid: evb (inb J_rvalid) (n_rvalid p). Proof. apply evb_inb. exact (IN J_rvalid eq_refl). Qed.
Lemma e_awvalid: evb (inb J_awvalid) (n_awvalid p). Proof. apply evb_inb. exact (IN J_awvalid eq_refl). Qed.
Lemma e_tick: evb (inb J_ctl) (on (n_ctl p)).
Proof.
  unfold UrsaWrapperProof.evb, inb. rewrite (ev_cut _ _ _ _ _ _ _ (ev_inp _ _ J_ctl _ (IN J_ctl eq_refl) (pf_ctl _ PF))). f_equal.
  change (Z.of_nat 0) with 0. rewrite Z.shiftr_0_r, mask_pow. unfold on. change (2 ^ Z.of_nat 1) with 2. rewrite Zmod_odd. destruct (Z.odd _); reflexivity.
Qed.
Lemma e_arv: evb arvE (h_arv h). Proof. exact (evb_rdb _ _ _ _ w64 (hs_arv _ _ HS)). Qed.
Lemma e_sec: evb (rdb H_sec) (h_sec h). Proof. exact (evb_rdb _ _ _ _ w64 (hs_sec _ _ HS)). Qed.
Hint Resolve e_arvalid e_rready e_arready e_rvalid e_awvalid e_tick e_arv e_sec : ah.

Lemma ev_reg n z: st (rg n) = z -> ev (rd n) = (64%nat, z).
Proof. intros <-. apply ev_rd. exact w64. Qed.

Lemma ak_range: 0 <= Z.of_nat (h_ak h) < 2 ^ 16.
Proof. destruct ok_fits as (_ & N & _). destruct (hs_ak _ _ HS). lia. Qed.
Lemma e_ak: ev akE = (16%nat, Z.of_nat (h_ak h)).
Proof. eapply ev_cut0; [exact (ev_reg _ _ (proj1 (hs_ak _ _ HS))) | exact ak_range]. Qed.
Lemma e_cnt: ev cntE = (32%nat, Z.of_nat (h_cnt h)).
Proof. eapply ev_cut0; [exact (ev_reg _ _ (hs_cnt _ _ HS))|]. change (Z.of_nat 32) with 32. lia. Qed.
Lemma nat_is0 n: Z.eqb (Z.of_nat n) 0 = Nat.eqb n 0.
Proof. destruct n; reflexivity. Qed.
Lemma e_idle: evb idleE (Nat.eqb (h_ak h) 0).
Proof. rewrite <- nat_is0. apply evb_is; [exact e_ak | cbn; lia]. Qed.
Lemma e_empty: evb emptyE (Nat.eqb (h_cnt h) 0).
Proof. rewrite <- nat_is0. apply evb_is; [exact e_cnt | cbn; lia]. Qed.
Hint Resolve e_idle e_empty : ah.

Lemma e_open: evb openE (o_open p). Proof. unfold openE, o_open. auto with ah. Qed.
Lemma e_take: evb takeE (o_take p h). Proof. unfold takeE, o_take. auto with ah. Qed.
Hint Resolve e_open e_take : ah.
Lemma e_ready: evb readyE (o_ready p h). Proof. unfold readyE, o_ready. auto with ah. Qed.
Hint Resolve e_ready : ah.
Lemma e_given: evb givenE (o_given p h). Proof. unfold givenE, o_given. auto with ah. Qed.

(** Whatever the address is, it counts only while it is asked for. *)
Lemma e_two: h_arv h = true -> evb twoK (w_two (h_addr h) (h_size h)).
Proof.
  intros V. destruct (hs_addr _ _ HS V) as (A & S & AR & SR). unfold UrsaWrapperProof.evb, twoK. cbn [eval_kexpr].
  assert (O: ev (cut 0 3 (rd H_addr)) = (3%nat, w_off (h_addr h))).
  { rewrite (ev_cut _ _ _ _ _ _ _ (ev_reg _ _ A)). change (Z.of_nat 0) with 0. rewrite Z.shiftr_0_r. reflexivity. }
  change (eval_kexpr W st (cut 0 4 (rd H_size))) with (ev (cut 0 4 (rd H_size))).
  rewrite (ev_cut0 _ _ 4 _ _ _ (ev_reg _ _ S)) by exact SR.
  change (eval_kexpr W st (cat (cst 1 0) (cut 0 3 (rd H_addr)))) with (ev (cat (cst 1 0) (cut 0 3 (rd H_addr)))). pose proof (off_range (h_addr h)).
  assert (Z1: ev (cst 1 0) = (1%nat, 0)) by reflexivity.
  rewrite (ev_cat _ _ _ _ 1 3 0 _ Z1 O) by (cbn -[w_off Z.pow Z.shiftr]; lia). reflexivity.
Qed.
Lemma e_bit_two: exists b, evb twoK b.
Proof. unfold UrsaWrapperProof.evb, twoK. cbn [eval_kexpr]. eexists. cbn [eval_binop]. unfold cmp_val, bool_val, b2z. reflexivity. Qed.
Lemma e_more: evb moreE (o_more p h).
Proof.
  unfold moreE, o_more. destruct (h_arv h) eqn:V.
  - apply evb_and; [auto with ah|]. apply evb_and; [exact (e_two V) | auto with ah].
  - destruct e_bit_two as [b B]. eapply evb_eq; [apply evb_and; [exact e_take | apply evb_and; [exact B | exact (evb_not _ _ _ _ e_sec)]]|]. unfold o_take. rewrite V. reflexivity.
Qed.
Hint Resolve e_more e_given : ah.
Lemma e_load: evb loadE (o_load p h). Proof. unfold loadE, o_load. auto 8 with ah. Qed.

(** *** The loads *)

Notation l := (n_reqs p).
Lemma len_reqs: length l = nq.
Proof. rewrite <- (pf_codes _ PF), length_map. reflexivity. Qed.

Lemma req_at k c a: nth_error l k = Some (c, a) -> (k < nq)%nat /\ u64 a /\ st (KRext (I_req k) 0 0) = a /\ (c = 257 \/ c = 258 \/ c = 260 \/ c = 264).
Proof.
  intros N. assert (L: (k < nq)%nat) by (rewrite <- len_reqs; apply nth_error_Some; congruence).
  split; [exact L|]. split; [exact (pf_reqs _ PF _ _ _ N)|]. split.
  - assert (O: out_code (I_req k) = false).
    { unfold out_code, I_req. rewrite (proj2 (Z.ltb_ge _ _)) by lia. replace (100064 + 3 * Z.of_nat k - 100064) with (Z.of_nat k * 3) by lia. rewrite Z.mod_mul by lia. reflexivity. }
    rewrite (IN _ O). unfold ahead_in, I_req. rewrite (proj2 (Z.ltb_ge _ _)) by lia. replace (100064 + 3 * Z.of_nat k - 100064) with (Z.of_nat k * 3) by lia.
    rewrite Z.div_mul, Nat2Z.id by lia. rewrite (nth_error_nth l k (0, 0) N). reflexivity.
  - apply (proj2 (proj2 ok_fits)). rewrite <- (pf_codes _ PF). apply (in_map fst l (c, a)). exact (nth_error_In _ _ N).
Qed.

Lemma e_ask k c a: nth_error l k = Some (c, a) -> evb (askE k) (negb (Z.eqb a 0) && negb (before (h_ak h) k)).
Proof.
  intros N. destruct (req_at k c a N) as (L & R & X & _). destruct ok_fits as (_ & NQ & _). unfold askE. apply evb_and.
  - unfold UrsaWrapperProof.evb. cbn [eval_kexpr cst]. change (KEext (I_req k) (KEconst 64 0) (KEconst 64 0)) with (inp (I_req k)). rewrite (ev_inp _ _ _ _ X R). reflexivity.
  - apply evb_not. unfold UrsaWrapperProof.evb. cbn [eval_kexpr]. change (eval_kexpr W st akE) with (ev akE). rewrite e_ak. cbn [cst eval_kexpr].
    rewrite (mask_in 16) by (change (Z.of_nat 16) with 16; lia). cbn [eval_binop]. unfold cmp_val, bool_val, b2z, before.
    replace (Z.gtb (Z.of_nat (h_ak h)) (Z.of_nat k)) with (Nat.ltb k (h_ak h)); [reflexivity|].
    destruct (Nat.ltb_spec k (h_ak h)); symmetry; [apply Z.gtb_lt; lia | rewrite Z.gtb_ltb; apply Z.ltb_ge; lia].
Qed.

(** The multiplexers give what they have for the first load to be asked for;
    or for the last one, if there is none. *)
Lemma e_first (f: nat -> Z -> kexpr) (g: nat -> Z -> Z -> Z) l': forall k0, l' <> nil ->
  (forall j c a, nth_error l' j = Some (c, a) -> ev (f (k0 + j)%nat c) = (64%nat, g (k0 + j)%nat c a) /\ evb (askE (k0 + j)) (negb (Z.eqb a 0) && negb (before (h_ak h) (k0 + j)))) ->
  ev (firstK f k0 (map fst l')) =
  (64%nat, match first_need (before (h_ak h)) k0 l' with
           | Some (k, n, a) => g k (n + 256) a
           | None => g (k0 + pred (length l'))%nat (fst (last l' (0, 0))) (snd (last l' (0, 0)))
           end).
Proof.
  induction l' as [|[c a] l' IH]; intros k0 NE H; [congruence|].
  destruct (H O c a eq_refl) as [E1 E2]. rewrite Nat.add_0_r in E1, E2. cbn [first_need].
  destruct l' as [|q l'].
  - cbn [map fst firstK length pred last snd first_need]. rewrite E1, Nat.add_0_r. destruct (_ && _); [|reflexivity]. do 2 f_equal. lia.
  - change (firstK f k0 (map fst ((c, a) :: q :: l'))) with (KEmux (askE k0) (f k0 c) (firstK f (S k0) (map fst (q :: l')))).
    rewrite (ev_mux _ _ _ _ _ _ E2). destruct (negb (Z.eqb a 0) && negb (before (h_ak h) k0)) eqn:B.
    + rewrite E1. do 2 f_equal. lia.
    + rewrite IH; [|discriminate|].
      * change (last ((c, a) :: q :: l') (0, 0)) with (last (q :: l') (0, 0)). replace (S k0 + pred (length (q :: l')))%nat with (k0 + pred (length ((c, a) :: q :: l')))%nat by (cbn [length]; lia). reflexivity.
      * intros j c' a' N. replace (S k0 + j)%nat with (k0 + S j)%nat by lia. exact (H (S j) c' a' N).
Qed.

Lemma e_some: evb (someK codes) (match first_need (before (h_ak h)) 0 l with Some _ => true | None => false end).
Proof.
  assert (G: forall l' k0, (forall j c a, nth_error l' j = Some (c, a) -> evb (askE (k0 + j)) (negb (Z.eqb a 0) && negb (before (h_ak h) (k0 + j)))) ->
     evb (fold_right (fun k e => orE (askE k) e) (cst 1 0) (seq k0 (length l'))) (match first_need (before (h_ak h)) k0 l' with Some _ => true | None => false end)).
  { induction l' as [|[c a] l' IH]; intros k0 H; [reflexivity|]. cbn [length seq fold_right first_need].
    pose proof (H O c a eq_refl) as E. rewrite Nat.add_0_r in E. eapply evb_eq; [apply evb_or; [exact E | apply IH]|].
    - intros j c' a' N. replace (S k0 + j)%nat with (k0 + S j)%nat by lia. exact (H (S j) c' a' N).
    - destruct (_ && _); reflexivity. }
  unfold someK. rewrite <- len_reqs. apply G. intros j c a N. exact (e_ask j c a N).
Qed.

Lemma reqs_some: l <> nil.
Proof. intros E. destruct ok_fits as (N & _). rewrite <- len_reqs, E in N. cbn in N. lia. Qed.
Lemma last_at: exists c a, nth_error l (pred (length l)) = Some (c, a) /\ last l (0, 0) = (c, a).
Proof.
  destruct (exists_last reqs_some) as (l' & [c a] & E). exists c, a. rewrite E, last_last. split; [|reflexivity].
  rewrite length_app. cbn [length]. replace (pred (length l' + 1)) with (length l') by lia. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Lemma first_at D' k n a: first_need D' 0 l = Some (k, n, a) -> nth_error l k = Some (n + 256, a).
Proof. intros F. destruct (first_need_some _ _ _ _ _ _ F) as (j & c & K & N & -> & _). cbn in K. subst j. rewrite N. do 2 f_equal. lia. Qed.

(** The three multiplexers *)
Lemma e_loads: exists za zs zk,
  ev (firstK (fun k _ => inp (I_req k)) 0 codes) = (64%nat, za) /\ ev (firstK (fun _ c => cst 64 (c - 256)) 0 codes) = (64%nat, zs) /\
  ev (firstK (fun k _ => cst 64 (Z.of_nat (S k))) 0 codes) = (64%nat, zk) /\ u64 za /\ 0 <= zs < 16 /\ u64 zk /\
  match first_need (before (h_ak h)) 0 l with
  | Some (k, n, a) => za = a /\ zs = n /\ zk = Z.of_nat (S k) /\ (S k <= nq)%nat
  | None => zk = Z.of_nat (S (pred (length l))) /\ (S (pred (length l)) <= nq)%nat
  end.
Proof.
  destruct ok_fits as (N0 & NQ & _).
  assert (A: forall j c a, nth_error l j = Some (c, a) -> ev (inp (I_req j)) = (64%nat, a)) by (intros j c a N; destruct (req_at j c a N) as (_ & R & X & _); apply ev_inp; assumption).
  assert (B: forall j c a, nth_error l j = Some (c, a) -> ev (cst 64 (c - 256)) = (64%nat, c - 256)) by (intros j c a N; destruct (req_at j c a N) as (_ & _ & _ & R); apply ev_cst; change (Z.of_nat 64) with 64; lia).
  assert (C: forall j c a, nth_error l j = Some (c, a) -> ev (cst 64 (Z.of_nat (S j))) = (64%nat, Z.of_nat (S j))) by (intros j c a N; destruct (req_at j c a N) as (R & _); apply ev_cst; change (Z.of_nat 64) with 64; lia).
  pose proof (e_first (fun k _ => inp (I_req k)) (fun _ _ a => a) l 0 reqs_some (fun j c a N => conj (A j c a N) (e_ask j c a N))) as E1.
  pose proof (e_first (fun _ c => cst 64 (c - 256)) (fun _ c _ => c - 256) l 0 reqs_some (fun j c a N => conj (B j c a N) (e_ask j c a N))) as E2.
  pose proof (e_first (fun k _ => cst 64 (Z.of_nat (S k))) (fun k _ _ => Z.of_nat (S k)) l 0 reqs_some (fun j c a N => conj (C j c a N) (e_ask j c a N))) as E3.
  rewrite (pf_codes _ PF) in E1, E2, E3. rewrite E1, E2, E3. clear E1 E2 E3.
  do 3 eexists. do 3 (split; [reflexivity|]). destruct (first_need (before (h_ak h)) 0 l) as [[[k n] a]|] eqn:F.
  - destruct (req_at _ _ _ (first_at _ _ _ _ F)) as (L & R & _ & S). split; [exact R|]. split; [lia|]. split; [unfold u64; lia|]. repeat split; lia.
  - destruct last_at as (c & a & N & E). rewrite E. cbn [fst snd]. destruct (req_at _ _ _ N) as (L & R & _ & S). rewrite len_reqs in *. split; [exact R|]. split; [lia|]. split; [unfold u64; lia|]. split; [reflexivity | lia].
Qed.

(** *** The outputs *)

Lemma e_word: h_arv h = true -> ev wordK = (64%nat, hword h) /\ u64 (hword h).
Proof.
  intros V. split; [|apply mask_u64]. destruct (hs_addr _ _ HS V) as (AD & _ & A & _). unfold wordK. cbn [eval_kexpr].
  change (eval_kexpr W st (cat (cut 3 61 (rd H_addr)) (cst 3 0))) with (ev (cat (cut 3 61 (rd H_addr)) (cst 3 0))).
  assert (S: 0 <= Z.shiftr (h_addr h) 3 < 2 ^ 61).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  assert (E: ev (cut 3 61 (rd H_addr)) = (61%nat, Z.shiftr (h_addr h) 3)).
  { rewrite (ev_cut _ _ _ _ _ _ _ (ev_reg _ _ AD)). f_equal. apply mask_in. exact S. }
  assert (Z3: ev (cst 3 0) = (3%nat, 0)) by reflexivity.
  rewrite (ev_cat _ _ _ _ 61 3 _ 0 E Z3) by (cbn -[Z.pow Z.shiftr]; lia).
  change (if Z.eqb (snd (ev (rdb H_sec))) 0 then eval_kexpr W st (cst 64 0) else eval_kexpr W st (cst 64 8)) with (ev (KEmux (rdb H_sec) (cst 64 8) (cst 64 0))).
  rewrite (ev_mux _ _ _ _ _ _ e_sec). unfold hword, w_word. rewrite Z.shiftl_mul_pow2 by lia.
  destruct (h_sec h); cbn [eval_kexpr cst eval_binop]; (f_equal; f_equal; change (mask 64 8) with 8; change (mask 64 0) with 0; change (Z.of_nat 3) with 3; lia).
Qed.

Lemma ahead_outs_at j: (j < 7)%nat -> (j = 0%nat -> h_arv h = true) -> ev (nth j ahead_outs (cst 64 0)) = (64%nat, nth j (houts p h) 0) /\ u64 (nth j (houts p h) 0).
Proof.
  assert (B: forall e b, evb e b -> ev (zx e) = (64%nat, b2z b) /\ u64 (b2z b)) by (intros e b E; split; [exact (ev_zxb _ _ _ _ E) | apply b2z_u64]).
  intros L A. destruct j as [|[|[|[|[|[|[|j]]]]]]]; [ | | | | | | |lia]; cbn [nth ahead_outs houts].
  - exact (e_word (A eq_refl)).
  - apply B. auto with ah.
  - apply B. auto with ah.
  - apply B. auto with ah.
  - apply B. auto with ah.
  - apply B. auto with ah.
  - rewrite (ev_mux _ _ _ _ _ _ e_open). destruct (o_open p); [split; [apply ev_inp; [exact (IN J_rdata eq_refl) | exact (pf_rdata _ PF)] | exact (pf_rdata _ PF)] | split; [reflexivity | unfold u64; lia]].
Qed.

(** *** The registers *)

Notation after := (after W st).
Notation st' := (after st (kd_rule D)).

Lemma ahead_out_after j: (j < 7)%nat -> (j = 0%nat -> h_arv h = true) -> st' (rg (R_out j)) = mask 64 (st (KRext (O_ j) (nth j (houts p h) 0) 0)).
Proof.
  intros L A. cbn [kd_rule ahead_design]. change (after st (KAseq ?a ?b)) with (after (after st a) b).
  destruct (after_loads W st (rg (R_out j)) (fun j => outA (R_out j) (O_ j) (nth j ahead_outs (cst 64 0))) 7 j (after st (ahead_regs codes)) L) as (s' & _ & E); [intros; nwt|].
  rewrite E. unfold outA. erewrite (after_wr1 W st s'); [|exact w64 | cbn [eval_kexpr]; rewrite (proj1 (ahead_outs_at j L A)); reflexivity | apply mask_u64]. rewrite rg_if, Nat.eqb_refl. reflexivity.
Qed.

Lemma e_count: ev (zx (KEbinop KMinus (KEbinop KPlus cntE (cut 0 32 (zx takeE))) (cut 0 32 (zx givenE)))) =
  (64%nat, Z.of_nat (h_cnt h + (if o_take p h then 1 else 0) - (if o_given p h then 1 else 0))).
Proof.
  assert (B: forall e b, evb e b -> ev (cut 0 32 (zx e)) = (32%nat, b2z b)) by (intros e b E; eapply ev_cut0; [exact (ev_zxb _ _ _ _ E) | destruct b; cbn; lia]).
  assert (G: o_given p h = true -> (0 < h_cnt h + (if o_take p h then 1 else 0))%nat).
  { unfold o_given, o_ready. intros G. apply andb_prop in G as [_ G]. apply orb_prop in G as [G | ->]; [|lia]. apply negb_true_iff, Nat.eqb_neq in G. lia. }
  apply (ev_zx _ _ _ 32%nat); [|unfold u64; destruct (o_take p h), (o_given p h); lia].
  cbn [eval_kexpr]. change (eval_kexpr W st cntE) with (ev cntE). change (eval_kexpr W st (cut 0 32 (zx takeE))) with (ev (cut 0 32 (zx takeE))). change (eval_kexpr W st (cut 0 32 (zx givenE))) with (ev (cut 0 32 (zx givenE))).
  rewrite e_cnt, (B _ _ e_take), (B _ _ e_given). cbn [eval_binop].
  rewrite (mask_in 32 (Z.of_nat (h_cnt h) + b2z (o_take p h))) by (change (Z.of_nat 32) with 32; destruct (o_take p h); cbn [b2z]; lia).
  rewrite mask_in; [f_equal|]; change (Z.of_nat 32) with 32; destruct (o_take p h), (o_given p h); cbn [b2z] in *; try specialize (G eq_refl); lia.
Qed.

Lemma ahead_regs_after: ah_state (hstep p h) st'.
Proof.
  assert (N: forall n, (n < 32)%nat -> st' (rg n) = after st (ahead_regs codes) (rg n)).
  { intros n L. cbn [kd_rule ahead_design]. change (after st (KAseq ?a ?b)) with (after (after st a) b). apply nw_after, nw_loads. intros; nwt. }
  pose proof e_count as CO. set (c' := (h_cnt h + (if o_take p h then 1 else 0) - (if o_given p h then 1 else 0))%nat) in *.
  assert (CR: u64 (Z.of_nat c')) by (unfold u64, c'; destruct (o_take p h), (o_given p h); lia).
  destruct e_loads as (za & zs & zk & EA & ES & EK & RA & RS & RK & M).
  assert (RS': u64 zs) by (unfold u64; lia).
  assert (OFF: evb off false) by reflexivity.
  assert (AF: forall n, (n < 32)%nat -> after st (ahead_regs codes) (rg n) =
    if Nat.eqb n 5 then Z.of_nat c' else
    if o_load p h then
      if Nat.eqb n 4 then zk else if Nat.eqb n 3 then 0 else if Nat.eqb n 2 then zs else if Nat.eqb n 1 then za else
      if Nat.eqb n 0 then b2z (match first_need (before (h_ak h)) 0 l with Some _ => true | None => false end) else st (rg n)
    else if Nat.eqb n 4 then Z.of_nat (if on (n_ctl p) then 0 else h_ak h) else if Nat.eqb n 3 then b2z (h_sec h || o_more p h) else st (rg n)).
  { intros n _. unfold ahead_regs. cbn [acts fold_right]. repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b). change (after ?s0 KAskip) with s0.
    rewrite (after_wr1 W st _ H_cnt _ _ _ w64 CO CR), rg_if. destruct (Nat.eqb n 5); [reflexivity|].
    rewrite (after_if _ _ _ _ _ _ _ e_load). destruct (o_load p h).
    - repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b). change (after ?s0 KAskip) with s0.
      rewrite (after_wr1 W st _ H_ak _ _ _ w64 EK RK), (after_set W st _ H_sec _ _ _ w64 OFF), (after_wr1 W st _ H_size _ _ _ w64 ES RS'), (after_wr1 W st _ H_addr _ _ _ w64 EA RA), (after_set W st _ H_arv _ _ _ w64 e_some), !rg_if. reflexivity.
    - repeat change (after ?s0 (KAseq ?a ?b)) with (after (after s0 a) b). change (after ?s0 KAskip) with s0.
      assert (EK': ev (KEmux (inb J_ctl) (cst 64 0) (rd H_ak)) = (64%nat, Z.of_nat (if on (n_ctl p) then 0 else h_ak h))).
      { rewrite (ev_mux _ _ _ _ _ _ e_tick). destruct (on (n_ctl p)); [reflexivity | exact (ev_reg _ _ (proj1 (hs_ak _ _ HS)))]. }
      assert (KR: u64 (Z.of_nat (if on (n_ctl p) then 0 else h_ak h))) by (pose proof ak_range; unfold u64; destruct (on (n_ctl p)); lia).
      rewrite (after_wr1 W st _ H_ak _ _ _ w64 EK' KR), (after_set W st _ H_sec _ _ _ w64 (evb_or _ _ _ _ _ _ e_sec e_more)), !rg_if. reflexivity. }
  destruct HS as [V A SC [K KL] C]. unfold hstep. fold c'.
  destruct (o_load p h) eqn:LD; [destruct (first_need (before (h_ak h)) 0 l) as [[[k n] a]|] eqn:F|]; constructor; cbn [h_arv h_addr h_size h_sec h_ak h_cnt];
    rewrite ?N, ?AF by lia; cbn [Nat.eqb]; try reflexivity; try discriminate.
  - destruct M as (-> & -> & _). auto.
  - destruct M as (_ & _ & -> & L). auto.
  - destruct M as (-> & L). auto.
  - exact V.
  - exact A.
  - split; [reflexivity|]. destruct (on (n_ctl p)); lia.
Qed.

End CYCLE.

(** A clock cycle of the netlist, and its outputs. *)
Definition ahead_cycle (p: hpins) (e: kenv D) : kenv D := wcyc D (driven (ahead_in p)) e.
Definition ahead_out (p: hpins) (e: kenv D) (j: nat) : Z := reg_of D (wcyc D (probed (ahead_in p)) e) (rg (R_out j)).

Lemma ahead_after xt st e: krel D st e -> krel D (after (kreg_width D) (with_ext xt st) (with_ext xt st) (kd_rule D)) (wcyc D xt e).
Proof.
  intros R. destruct ok_once as (l & OE).
  destruct (once_after (kreg_width D) (with_ext xt st) _ l nil (with_ext xt st) OE (fun _ _ => @in_nil _ _)) as (w & E & _).
  apply wcyc_krel with (st := with_ext xt st); [exact ok_wf | | reflexivity |].
  - unfold kcycle. rewrite E. reflexivity.
  - intros r i M. rewrite (R r i M). destruct r; try reflexivity. rewrite kmap_ext in M. discriminate.
Qed.

Theorem ahead_net_ok p h e: pins_fit p -> Z.of_nat (h_cnt h) < 2 ^ 31 -> ah_holds h e ->
  ah_holds (hstep p h) (ahead_cycle p e) /\ forall j, (j < 7)%nat -> (j = 0%nat -> h_arv h = true) -> ahead_out p e j = nth j (houts p h) 0.
Proof.
  intros PF CB (st & K & HS). split.
  - assert (IN: forall c, out_code c = false -> with_ext (driven (ahead_in p)) st (KRext c 0 0) = ahead_in p c) by (intros c O; cbn [with_ext]; unfold driven; rewrite O; reflexivity).
    eexists. split; [exact (ahead_after (driven (ahead_in p)) st e K)|]. apply (ahead_regs_after p h _ PF IN); [|exact CB]. destruct HS; constructor; assumption.
  - intros j J A. unfold ahead_out. rewrite (reg_krel _ _ _ _ (ahead_after (probed (ahead_in p)) st e K)).
    2: { destruct j as [|[|[|[|[|[|[|j]]]]]]]; [reflexivity..|lia]. }
    assert (IN: forall c, out_code c = false -> with_ext (probed (ahead_in p)) st (KRext c 0 0) = ahead_in p c) by (intros c O; cbn [with_ext]; unfold probed; rewrite O; reflexivity).
    assert (HS': ah_state h (with_ext (probed (ahead_in p)) st)) by (destruct HS; constructor; assumption).
    rewrite (ahead_out_after p h _ PF IN HS' CB j J A). cbn [with_ext]. unfold probed. replace (out_code (O_ j)) with true by (destruct j as [|[|[|[|[|[|[|j]]]]]]]; [reflexivity..|lia]).
    apply mask64. apply (ahead_outs_at p h _ PF IN HS' CB j J A).
Qed.

Lemma ahead_reset: ah_holds h0 (kreset D).
Proof.
  exists kinit. split; [apply krel_reset; cbn; lia|]. constructor; cbn; try reflexivity; try discriminate. split; [reflexivity | lia].
Qed.

End NET.
