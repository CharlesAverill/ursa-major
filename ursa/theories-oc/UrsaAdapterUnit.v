(** * Ursa Major: the adapter next to the circuit of a unit

    [UrsaAdapterFsm] has any unit that is clocked with the two words of its
    port.  Here it is the netlist of the unit with the port
    ([UrsaBusNet.ncyc] of [UrsaBusPort.bus_design]), and its memory is a
    memory of CompCert:
    - [unit_loads]: from rest, the machine gives the unit one clock cycle,
      in which it gets the answers of an adapter that is right about the
      CPU's memory ([UrsaAdapter.adapter_ok]);
    - [unit_stores]: if the unit has stopped at a store, the machine makes
      it: the bus's memory holds the CPU's memory after the store, and the
      unit has the next node in [pc] and RESUME in [cmd]. *)

From Stdlib Require Import ZArith Lia List Bool FunctionalExtensionality Permutation.
From Koika Require Import Vect Environments TypedSemantics.
From compcert Require Import Coqlib AST Integers Values Memory.
From compcert.ursa Require Import KIR KIRwf KIRopt RTLtoKIRproof UrsaCircuit UrsaUnit UrsaBits KIRtoKoika KoikaUnit UrsaNetlist UrsaBusPort UrsaBusNet UrsaReqs.
From compcert.ursa Require Import UrsaAdapter UrsaAdapterRef UrsaFlat UrsaCoherence UrsaAdapterData UrsaAdapterFsm.
From compcert.ursa Require HWFast UrsaClock UrsaLayer3.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The answers are those of an adapter *)

(** The adapter on the bus's memory.  A load at address 0 is no load
    ([KIRopt.gact]): its latch holds 0. *)
Definition bus_adapter (base: Values.block -> Z) (pm: Z -> Z) (code za zb: Z) : Z :=
  if Z.leb 256 code && Z.eqb za 0 then 0 else flat_adapter base (wrap pm) code za zb.

Section ADAPTER.

Variable base: Values.block -> Z.

Lemma valid_range m b o: realizes base m -> Mem.valid_pointer m b o = true -> 0 < base b + o < 2 ^ 64.
Proof. intros R V. apply (real_range _ _ R). rewrite V. reflexivity. Qed.

Lemma image_wrap m pm: realizes base m -> image base m pm -> image base m (wrap pm).
Proof.
  intros R IM b o mv L. unfold wrap. rewrite Z.mod_small; [exact (IM _ _ _ L)|].
  assert (V: Mem.valid_pointer m b o = true).
  { apply Mem.valid_pointer_nonempty_perm. apply Mem.perm_implies with Readable; [|constructor].
    apply (Mem.loadbytes_range_perm _ _ _ _ _ L). lia. }
  pose proof (valid_range _ _ _ R V). lia.
Qed.

Theorem bus_adapter_ok m pm: realizes base m -> image base m pm -> adapter_ok base m (bus_adapter base pm).
Proof.
  intros R IM. pose proof (flat_adapter_ok base m _ R (image_wrap _ _ R IM)) as [L F]. constructor.
  - intros ch b o v z LD P. unfold bus_adapter. destruct (Z.eqb_spec z 0) as [->|NZ]; [|rewrite andb_false_r; exact (L _ _ _ _ _ LD P)].
    exfalso. cbn [Mem.loadv] in LD. destruct (zle _ _); [|discriminate].
    assert (V: Mem.valid_pointer m b (Ptrofs.unsigned o) = true).
    { apply Mem.valid_pointer_nonempty_perm. apply Mem.perm_implies with Readable; [|constructor].
      destruct (Mem.load_valid_access _ _ _ _ _ LD) as [RP _]. apply RP. pose proof (size_chunk_pos ch). lia. }
    pose proof (valid_range _ _ _ R V). unfold penc in P. change M64 with (2 ^ 64) in P. rewrite Z.mod_small in P by lia. lia.
  - intros op args code a b rs v za zb E EV A B. unfold bus_adapter. pose proof (fpu_code_small _ _ _ _ _ E) as S.
    destruct (Z.leb_spec 256 code); [lia|]. exact (F _ _ _ _ _ _ _ _ _ E EV A B).
Qed.

(** For an access that does not run over the last address, these are the
    bytes of [pm] itself. *)
Lemma bus_adapter_flat pm c a b: 256 < c -> 0 < a -> a + (c - 256) <= 2 ^ 64 -> bus_adapter base pm c a b = flat_adapter base pm c a b.
Proof.
  intros C A R. unfold bus_adapter, flat_adapter. destruct (Z.eqb_spec a 0); [lia|]. rewrite andb_false_r.
  destruct (zlt c 256); [lia|]. apply flat_wrap; lia.
Qed.

End ADAPTER.

(** ** The requests of a circuit *)

Section AGREE.

Variable W: kreg -> nat.
Variable st: kstate.
Variables xt1 xt2: Z -> Z -> Z -> Z.
Notation E1 := (eval_kexpr W (with_ext xt1 st)).
Notation E2 := (eval_kexpr W (with_ext xt2 st)).

Definition agrees (l: list (Z * kexpr * kexpr)) : Prop :=
  forall f e1 e2, In (f, e1, e2) l -> xt1 f (snd (E1 e1)) (snd (E1 e2)) = xt2 f (snd (E1 e1)) (snd (E1 e2)).

Lemma agree_app l1 l2: agrees (l1 ++ l2) -> agrees l1 /\ agrees l2.
Proof. intros A. split; intros f e1 e2 IN; apply A; apply in_or_app; auto. Qed.

Lemma agree_eval M e: (forall f a b, M (KRext f a b) = false) -> wf_kexpr W M e = true -> agrees (exts_e e) -> E1 e = E2 e.
Proof.
  intros ME. induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [exts_e eval_kexpr wf_kexpr]; intros WF A;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X; destruct X end.
  - reflexivity.
  - destruct r; try reflexivity. rewrite ME in WF. discriminate.
  - rewrite IH1; auto.
  - apply agree_app in A. destruct A. rewrite IH1, IH2; auto.
  - apply agree_app in A. destruct A as [? A]. apply agree_app in A. destruct A. rewrite IHc, IH1, IH2; auto.
  - pose proof (A f e1 e2 (or_introl eq_refl)) as AF.
    assert (A': agrees (exts_e e1 ++ exts_e e2)) by (intros f0 x y IN; apply A; right; exact IN).
    apply agree_app in A'. destruct A'. rewrite <- IH1, <- IH2 by auto. cbn [with_ext]. rewrite AF. reflexivity.
Qed.

Lemma agree_exec M a: (forall f a b, M (KRext f a b) = false) -> wf_kaction W M a = true -> agrees (exts_a a) ->
  forall w s1 s2, (forall r, M r = true -> s1 r = s2 r) ->
  match exec_kaction W (with_ext xt1 st) w s1 a, exec_kaction W (with_ext xt2 st) w s2 a with
  | Some (w1, t1), Some (w2, t2) => w1 = w2 /\ (forall r, M r = true -> t1 r = t2 r)
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros ME. induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [exts_a wf_kaction exec_kaction]; intros WF A w s1 s2 S.
  - auto.
  - apply andb_prop in WF. destruct WF as [_ WF]. destruct (in_dec kreg_eq r w); [exact I|]. split; [reflexivity|].
    intros r0 Mr. rewrite (agree_eval M e ME WF A). destruct (kreg_eq r0 r); auto.
  - apply andb_prop in WF. destruct WF as [W1 W2]. apply agree_app in A. destruct A as [A1 A2].
    specialize (IH1 W1 A1 w s1 s2 S).
    destruct (exec_kaction W (with_ext xt1 st) w s1 a1) as [[w1 t1]|], (exec_kaction W (with_ext xt2 st) w s2 a1) as [[w2 t2]|]; try contradiction; [|exact I].
    destruct IH1 as [<- T]. apply IH2; auto.
  - apply andb_prop in WF. destruct WF as [WF W2]. apply andb_prop in WF. destruct WF as [Wc W1].
    apply agree_app in A. destruct A as [Ac A]. apply agree_app in A. destruct A as [A1 A2].
    rewrite (agree_eval M c ME Wc Ac). destruct (Z.eqb _ 0); [apply IH2 | apply IH1]; auto.
Qed.

End AGREE.

(** An expression without requests looks at registers only. *)
Lemma noext_eval W M st1 st2 e: (forall r, M r = true -> st1 r = st2 r) -> wf_kexpr W M e = true -> hasext e = false ->
  eval_kexpr W st1 e = eval_kexpr W st2 e.
Proof.
  intros AG. induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [hasext eval_kexpr wf_kexpr]; intros WF H;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X; destruct X end;
    repeat match goal with X: _ || _ = false |- _ => apply orb_false_elim in X; destruct X end; try discriminate.
  - reflexivity.
  - rewrite AG; auto.
  - rewrite IH1; auto.
  - rewrite IH1, IH2; auto.
  - rewrite IHc, IH1, IH2; auto.
Qed.

(** The value of an expression fits its width. *)
Definition fitw (v: kval) : Prop := 0 <= snd v < 2 ^ Z.of_nat (fst v).

Lemma mask_fit w z: 0 <= mask w z < 2 ^ Z.of_nat w.
Proof. unfold mask. rewrite two_power_nat_equiv. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

Lemma bool_fit b: fitw (bool_val b).
Proof. unfold fitw. destruct b; cbn; lia. Qed.

Lemma eval_fit W M st e: (forall r, M r = true -> 0 <= st r < 2 ^ Z.of_nat (W r)) -> wf_kexpr W M e = true -> fitw (eval_kexpr W st e).
Proof.
  intros S. induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [eval_kexpr wf_kexpr]; intros WF;
    repeat match goal with X: _ && _ = true |- _ => apply andb_prop in X; destruct X end.
  - apply mask_fit.
  - apply S. exact WF.
  - specialize (IH1 WF). destruct (eval_kexpr W st e1) as [w x]. destruct op; apply mask_fit.
  - specialize (IH1 ltac:(assumption)). specialize (IH2 ltac:(assumption)).
    destruct (eval_kexpr W st e1) as [w x], (eval_kexpr W st e2) as [w2 y]. unfold fitw in IH1, IH2. cbn [fst snd] in IH1, IH2.
    assert (P1: 0 < 2 ^ Z.of_nat w) by (apply Z.pow_pos_nonneg; lia). assert (P2: 0 < 2 ^ Z.of_nat w2) by (apply Z.pow_pos_nonneg; lia).
    destruct op; cbn [eval_binop]; unfold cmp_val; try destruct signed; try apply mask_fit; try apply bool_fit;
      unfold fitw; cbn [fst snd]; rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
    + split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_lt_mono_nonneg; lia].
    + assert (E: Z.lor (Z.shiftl x (Z.of_nat w2)) y = x * 2 ^ Z.of_nat w2 + y).
      { rewrite Z.shiftl_mul_pow2 by lia. rewrite <- Z.add_lor_land. enough (L0: Z.land (x * 2 ^ Z.of_nat w2) y = 0) by (rewrite L0; lia). apply Z.bits_inj'. intros n N. rewrite Z.land_spec, Z.bits_0.
        destruct (Z_lt_le_dec n (Z.of_nat w2)) as [L|L].
        - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
        - rewrite <- (Z.mod_small y (2 ^ Z.of_nat w2)) by lia. rewrite Z.mod_pow2_bits_high by lia. apply andb_false_r. }
      rewrite E. nia.
  - destruct (Z.eqb _ 0); auto.
  - apply mask_fit.
Qed.

(** ** The circuit *)

Section UNIT.

Variable d: kdesign.
Hypothesis OK: bus_ok d = true.
Hypothesis NR: list_norepet (kd_regs d).
Notation W := (kreg_width d).
Notation B := (bus_design d).

(** The registers of the netlist with the port. *)
Definition stB (e': kenv B) : kstate :=
  fun r => match kmap B r with Some i => bz (getenv (REnv (kn B)) e' i) | None => 0 end.

Lemma krel_stB e': krel B (stB e') e'.
Proof. intros r i M. unfold stB. rewrite M. reflexivity. Qed.

Lemma stB_eq st e' r: krel B st e' -> kd_mapped B r = true -> stB e' r = st r.
Proof. intros R M. unfold stB. destruct (kmap B r) as [i|] eqn:K; [exact (R _ _ K) | destruct (kmap_mapped B r M K)]. Qed.

Lemma stB_range e' r: kd_mapped B r = true -> 0 <= stB e' r < 2 ^ Z.of_nat (W r).
Proof.
  intros M. unfold stB. destruct (kmap B r) as [i|] eqn:K; [|destruct (kmap_mapped B r M K)].
  change (W r) with (kreg_width B r). rewrite <- (kmap_rw B _ _ K). apply bz_range.
Qed.

Lemma nrB: list_norepet (kd_regs B).
Proof.
  cbn [kd_regs bus_design]. apply list_norepet_app. split; [exact NR|]. split; [repeat constructor; intros []|].
  intros x y IX IY E. destruct IY as [<-|[]]. subst x. pose proof (rdreg_fresh d _ IX). lia.
Qed.

Lemma krel_inj st1 st2 (e1 e2: kenv B): krel B st1 e1 -> krel B st2 e2 -> (forall r, kd_mapped B r = true -> st1 r = st2 r) -> e1 = e2.
Proof.
  intros R1 R2 E. apply Environments.equiv_eq. intros i. destruct (UrsaClock.kmap_onto B i nrB) as (r & M).
  apply bz_inj. rewrite (R1 _ _ M), (R2 _ _ M). apply E. exact (kmap_is_mapped _ _ _ M).
Qed.

(** *** Its requests *)

Notation gates := (gates d).
(** The requests are loads, and the address of one does not depend on the
    answer to another ([UrsaReqs]). *)
Hypothesis ROK: reqs_ok d = true.
Hypothesis NOFPU: no_fpu d = true.


Definition is_load (q: Z * kexpr * kexpr) : bool := free_code (fst (fst q)).

(** The code and the address of each request in [l]. *)
Definition asks_of (l: list (Z * kexpr * kexpr)) (e': kenv B) : list (Z * Z) :=
  map (fun q => (fst (fst q), snd (eval_kexpr W (stB e') (snd (fst q))))) l.

Definition ucyc_of (c z: Z) (xt: Z -> Z -> Z -> Z) (e': kenv B) : kenv B := ncyc B (words c z xt) e'.

Lemma gate_ok f e1 e2: In (f, e1, e2) gates -> free_code f = true ->
  size_ok (f - 256) /\ wf_kexpr W (kd_mapped d) e1 = true /\ hasext e1 = false /\ kwidth W e1 = 64%nat.
Proof.
  intros IN F. unfold reqs_ok in ROK. rewrite forallb_forall in ROK. specialize (ROK _ IN). unfold req_ok in ROK.
  unfold no_fpu in NOFPU. rewrite forallb_forall in NOFPU. specialize (NOFPU _ IN). cbn in NOFPU. apply Z.leb_le in NOFPU.
  rewrite F in ROK. cbn [negb orb] in ROK. destruct (Z.ltb_spec f 256) as [LT|_]; [lia|]. cbn [orb] in ROK. rewrite !andb_true_iff in ROK. destruct ROK as [[[C WF] H] K].
  apply negb_true_iff in H. apply Nat.eqb_eq in K. split; [|auto].
  cbn [existsb] in C. rewrite !orb_true_iff, !Z.eqb_eq in C. unfold size_ok. intuition (try discriminate); lia.
Qed.

(** Only the answers to its requests matter. *)
Lemma gates_matter c z xt1 xt2 e' : c_we c = 0 ->
  (forall st, krel B st e' -> kcycle W (kd_rule d) (with_ext xt2 st) <> None) ->
  (forall f a b, In (f, a) (asks_of (filter is_load gates) e') -> xt1 f a b = xt2 f a b) ->
  ucyc_of c z xt1 e' = ucyc_of c z xt2 e'.
Proof.
  intros WE NA AG. unfold ucyc_of. set (st := stB e'). pose proof (krel_stB e') as R. fold st in R.
  set (w1 := words c z xt1). set (w2 := words c z xt2).
  assert (WFB: wf_kaction W (kd_mapped B) (kd_rule B) = true) by exact (bus_design_wf d OK).
  (* the rule runs *)
  assert (S2: exists s2, kcycle W (kd_rule B) (with_ext w2 st) = Some s2).
  { assert (V: forall r, vis d r = true -> with_ext w2 st r = with_ext xt2 st r).
    { intros r V. unfold with_ext, w2, words. destruct r; auto. cbn in V. unfold free_code in V.
      destruct (Z.eqb f bus_ctl); [discriminate|]. destruct (Z.eqb f bus_dat); [discriminate | reflexivity]. }
    pose proof (vis_kcycle d _ _ V (ok_wf d OK) (ok_free d OK)) as KK. specialize (NA st R).
    destruct (bus_cycle d (with_ext w2 st) (ok_wf d OK) (ok_small d OK)) as (s2 & X & _); [|intros _ _ N|eauto].
    - change (UrsaBusPort.we (with_ext w2 st)) with (c_we c). congruence.
    - rewrite N in KK. destruct (kcycle W (kd_rule d) (with_ext xt2 st)); [contradiction | auto]. }
  destruct S2 as (s2 & K2).
  assert (A: agrees W st w1 w2 gates).
  { intros f e1 e2 IN. unfold w1, w2, words. destruct (Z.eqb f bus_ctl) eqn:E1; [reflexivity|]. destruct (Z.eqb f bus_dat) eqn:E2; [reflexivity|].
    assert (F: free_code f = true) by (unfold free_code; rewrite E1, E2; reflexivity).
    destruct (gate_ok _ _ _ IN F) as (_ & WF & H & _).
    match goal with |- xt1 _ (snd (eval_kexpr _ ?s _)) _ = _ => rewrite (noext_eval W (kd_mapped d) s st e1) by (auto; intros r M; destruct r; auto; discriminate) end.
    apply AG. apply in_map_iff. exists (f, e1, e2). split; [reflexivity|]. apply filter_In. auto. }
  pose proof (agree_exec W st w1 w2 (kd_mapped B) (orule W (kd_rule B)) (fun _ _ _ => eq_refl) (orule_wf W _ _ WFB) A nil (with_ext w1 st) (with_ext w2 st)) as X.
  rewrite <- (orule_kcycle W (kd_mapped B) _ _ WFB) in K2. unfold kcycle in K2.
  destruct (exec_kaction W (with_ext w2 st) nil (with_ext w2 st) (orule W (kd_rule B))) as [[l2 t2]|] eqn:X2; [|discriminate]. inv K2.
  destruct (exec_kaction W (with_ext w1 st) nil (with_ext w1 st) (orule W (kd_rule B))) as [[l1 t1]|] eqn:X1; [|destruct X; intros r M; destruct r; auto; discriminate].
  destruct X as [_ X]; [intros r M; destruct r; auto; discriminate|].
  assert (RX: forall w, krel B (with_ext w st) e').
  { intros w r i M. rewrite (R r i M). unfold with_ext. destruct r; auto. rewrite kmap_ext in M. discriminate. }
  rewrite <- !kcyc_ncyc. eapply krel_inj; [| |exact X].
  - apply (krel_cycle B w1 (with_ext w1 st) t1 e' WFB); [|reflexivity | apply RX]. change (kreg_width B) with W.
    rewrite <- (orule_kcycle W (kd_mapped B) _ _ WFB). unfold kcycle. rewrite X1. reflexivity.
  - apply (krel_cycle B w2 (with_ext w2 st) s2 e' WFB); [|reflexivity | apply RX]. change (kreg_width B) with W.
    rewrite <- (orule_kcycle W (kd_mapped B) _ _ WFB). unfold kcycle. rewrite X2. reflexivity.
Qed.

End UNIT.

(** ** The order of the loads *)

(** The loads of the printed netlist are those of [gates] in another order, and
    Kôika's compiler may merge two that are equal, or remove one that does
    nothing.  A [load_order] has a list for each design, that can be the list of
    its loads: each is a load of [gates], and is there at most as often as in
    [gates]; and in a clock cycle of the unit, the netlist needs only the
    answers to them.  The ports of the wrapper have the order of the list.
    The theorems about boards are for every [load_order]. *)
Definition enough (d: kdesign) (l: list (Z * kexpr * kexpr)) : Prop :=
  forall c z xt1 xt2 e', c_we c = 0 ->
    (forall st, krel (bus_design d) st e' -> kcycle (kreg_width d) (kd_rule d) (with_ext xt2 st) <> None) ->
    (forall f a b, In (f, a) (asks_of d l e') -> xt1 f a b = xt2 f a b) ->
    ucyc_of d c z xt1 e' = ucyc_of d c z xt2 e'.

Class load_order : Type := mkorder {
  loads_of: kdesign -> list (Z * kexpr * kexpr);
  loads_some: forall d, exists rest, Permutation (loads_of d ++ rest) (filter is_load (gates d));
  loads_enough: forall d, bus_ok d = true -> list_norepet (kd_regs d) -> reqs_ok d = true -> no_fpu d = true -> enough d (loads_of d)
}.

(** That of [gates], which is meant where nothing is said. *)
Definition loads_all (d: kdesign) := filter is_load (gates d).
Lemma loads_all_some d: exists rest, Permutation (loads_all d ++ rest) (filter is_load (gates d)).
Proof. exists nil. rewrite app_nil_r. reflexivity. Qed.
#[global] Instance gates_order : load_order := {| loads_of := loads_all; loads_some := loads_all_some; loads_enough := gates_matter |}.

Section UNIT.

Context {ORD: load_order}.
Variable d: kdesign.
Hypothesis OK: bus_ok d = true.
Hypothesis NR: list_norepet (kd_regs d).
(** The requests are loads, and the address of one does not depend on the
    answer to another ([UrsaReqs]). *)
Hypothesis ROK: reqs_ok d = true.
Hypothesis NOFPU: no_fpu d = true.
Notation W := (kreg_width d).
Notation B := (bus_design d).
Notation stB := (stB d).
Notation ucyc_of := (ucyc_of d).
Notation stB_eq := (stB_eq d).

(** qN_arg *)
Definition args (e': kenv B) : list (Z * Z) := asks_of d (loads_of d) e'.

Definition uview_of (e': kenv B) : uview :=
  mkview (stB e' KRcmd) (stB e' KRstatus) (stB e' KRpc) (stB e' KRret)
    (fun p => if kd_mapped d (KRpseudo p) then stB e' (KRpseudo p) else 0) (args e').

Lemma load_in q: In q (loads_of d) -> In q (filter is_load (gates d)).
Proof. intros IN. destruct (loads_some d) as (rest & P). eapply Permutation_in; [exact P | apply in_or_app; auto]. Qed.

Lemma load_ok f e1 e2: In (f, e1, e2) (loads_of d) ->
  size_ok (f - 256) /\ wf_kexpr W (kd_mapped d) e1 = true /\ hasext e1 = false /\ kwidth W e1 = 64%nat.
Proof.
  intros IN. pose proof (load_in _ IN) as IN2. apply filter_In in IN2. destruct IN2 as [IN2 F]. exact (gate_ok d ROK NOFPU _ _ _ IN2 F).
Qed.

(** Only the answers to its requests matter. *)
Lemma answers_matter c z xt1 xt2 e' : c_we c = 0 ->
  (forall st, krel B st e' -> kcycle W (kd_rule d) (with_ext xt2 st) <> None) ->
  (forall f a b, In (f, a) (args e') -> xt1 f a b = xt2 f a b) ->
  ucyc_of c z xt1 e' = ucyc_of c z xt2 e'.
Proof. exact (loads_enough d OK NR ROK NOFPU c z xt1 xt2 e'). Qed.

Lemma args_ok e': loads_ok (uview_of e').
Proof.
  intros k c a N. cbn [v_reqs uview_of] in N. apply nth_error_In in N. apply in_map_iff in N. destruct N as ([[f e1] e2] & E & IN).
  inv E. cbn [fst snd]. destruct (load_ok _ _ _ IN) as (S & WF & H & K). split; [exact S|].
  pose proof (eval_fit W (kd_mapped d) (stB e') e1 (fun r M => stB_range d e' r (mapped_mono d r M)) WF) as X.
  unfold fitw in X. rewrite (kwidth_eval W (kd_mapped d) (stB e') e1 WF), K in X. exact X.
Qed.

(** A cycle in which it is neither clocked nor written. *)
Lemma idle_uview c z xt e': c_ce c = 0 -> c_we c = 0 -> uview_of (ucyc_of c z xt e') = uview_of e'.
Proof.
  intros C WE. destruct (cycle_state d OK c z xt (stB e') e' (krel_stB d e')) as (st' & R' & S1 & _); [congruence | congruence |].
  rewrite C, WE in S1. cbn [Z.eqb] in S1.
  assert (E: forall r, kd_mapped d r = true -> stB (ucyc_of c z xt e') r = stB e' r).
  { intros r M. unfold ucyc_of. rewrite (stB_eq _ _ r R' (mapped_mono d r M)). exact (S1 r M). }
  unfold uview_of. rewrite !E by reflexivity. f_equal.
  - apply functional_extensionality. intros p. destruct (kd_mapped d (KRpseudo p)) eqn:M; [apply E; exact M | reflexivity].
  - unfold args, asks_of. apply map_ext_in. intros [[f e1] e2] IN. destruct (load_ok _ _ _ IN) as (_ & WF & H & _). cbn [fst snd]. do 2 f_equal. exact (noext_eval W _ _ _ e1 E WF H).
Qed.

Lemma port_idle_any c z xt e' e: c_ce c = 0 -> c_we c = 0 -> port_rel d e' e -> port_rel d (ucyc_of c z xt e') e.
Proof.
  intros C WE (st & RD & RB). destruct (cycle_state d OK c z xt st e' RB) as (st' & R' & S1 & _); [congruence | congruence |].
  rewrite C, WE in S1. cbn [Z.eqb] in S1. exists st'. split; [|exact R'].
  intros r0 i M. rewrite (RD r0 i M). symmetry. apply S1. eapply kmap_is_mapped; eauto.
Qed.

Lemma idles_port u u' e: idles (kenv B) ucyc_of u u' -> port_rel d u e -> port_rel d u' e.
Proof. intros I P. induction I; [exact P|]. apply port_idle_any; auto. Qed.

(** A clock cycle of the unit.  [UrsaBusNet.port_tick] has 0 on the wires
    of the write index; the wrapper leaves what the bus has there. *)
Lemma port_tick_any c z xt st e' e: c_ce c = 1 -> c_we c = 0 ->
  krel d st e -> kcycle W (kd_rule d) (with_ext xt st) <> None -> port_rel d e' e ->
  port_rel d (ucyc_of c z xt e') (ncyc d xt e).
Proof.
  intros F1 F2 RD0 K0 (st1 & RD & RB).
  assert (K: kcycle W (kd_rule d) (with_ext xt st1) <> None).
  { assert (AG: forall r, vis d r = true -> with_ext xt st r = with_ext xt st1 r).
    { intros r1 V. destruct r1; auto; unfold with_ext; match goal with |- st ?r0 = st1 ?r0 =>
        destruct (kmap d r0) as [i|] eqn:M; [rewrite <- (RD0 _ _ M), <- (RD _ _ M); reflexivity | destruct (kmap_mapped d r0 V M)] end. }
    pose proof (vis_kcycle d _ _ AG (ok_wf d OK) (ok_free d OK)) as KK. intros N. rewrite N in KK.
    destruct (kcycle W (kd_rule d) (with_ext xt st)); [contradiction | auto]. }
  destruct (cycle_state d OK c z xt st1 e' RB) as (st' & R' & S1 & _); [congruence | intros _ _; exact K |].
  rewrite F1, F2 in S1. cbn [Z.eqb] in S1. exists st'. split; [|exact R'].
  destruct (kcycle W (kd_rule d) (with_ext xt st1)) as [s2|] eqn:C; [|congruence].
  rewrite <- kcyc_ncyc. intros r0 i M.
  assert (X: krel d s2 (kcyc d xt e)).
  { eapply krel_cycle; [apply (ok_wf d OK) | exact C | reflexivity |]. intros r1 i0 M0. rewrite (RD r1 i0 M0).
    unfold with_ext. destruct r1; auto. rewrite kmap_ext in M0. discriminate. }
  rewrite (X r0 i M). symmetry. apply S1. eapply kmap_is_mapped; eauto.
Qed.

(** The unit's rule runs, whichever names the registers have. *)
Lemma runs_any xt st0 e' e: krel d st0 e -> kcycle W (kd_rule d) (with_ext xt st0) <> None -> port_rel d e' e ->
  forall st, krel B st e' -> kcycle W (kd_rule d) (with_ext xt st) <> None.
Proof.
  intros R0 K (st1 & RD & RB) st RS.
  assert (AG: forall r, vis d r = true -> with_ext xt st0 r = with_ext xt st r).
  { intros r V. destruct r; auto; unfold with_ext; match goal with |- st0 ?r0 = st ?r0 =>
      assert (MD: kd_mapped d r0 = true) by exact V;
      rewrite <- (stB_eq _ _ r0 RS (mapped_mono d r0 MD)), (stB_eq _ _ r0 RB (mapped_mono d r0 MD));
      destruct (kmap d r0) as [i|] eqn:M; [rewrite <- (R0 _ _ M), <- (RD _ _ M); reflexivity | destruct (kmap_mapped d r0 MD M)] end. }
  pose proof (vis_kcycle d _ _ AG (ok_wf d OK) (ok_free d OK)) as KK. intros N. rewrite N in KK.
  destruct (kcycle W (kd_rule d) (with_ext xt st0)); [contradiction | auto].
Qed.

(** What the wrapper sees is what the unit holds. *)
Lemma view_get e' e idx r z: port_rel d e' e -> kreg_of_idx idx = Some r -> kget d e idx = Some z -> kd_mapped d r = true /\ stB e' r = z.
Proof.
  intros (st & RD & RB) I G. unfold kget in G. rewrite I in G. destruct (kmap d r) as [i|] eqn:M; [|discriminate]. inv G.
  pose proof (kmap_is_mapped _ _ _ M) as MD. split; [exact MD|]. rewrite (stB_eq _ _ r RB (mapped_mono d r MD)). symmetry. exact (RD _ _ M).
Qed.

Lemma st_get e' e1: port_rel d e' e1 -> kget d e1 (kreg_index KRstatus) = Some (stB e' KRstatus).
Proof. intros (st1 & R1 & R2). rewrite (kget_ctl d st1 e1 KRstatus R1 eq_refl eq_refl), (stB_eq st1 e' KRstatus R2 eq_refl). reflexivity. Qed.

Lemma cmd_get e' e1: port_rel d e' e1 -> kget d e1 (kreg_index KRcmd) = Some (stB e' KRcmd).
Proof. intros (st1 & R1 & R2). rewrite (kget_ctl d st1 e1 KRcmd R1 eq_refl eq_refl), (stB_eq st1 e' KRcmd R2 eq_refl). reflexivity. Qed.

(** ** The machine next to the unit *)

Variable hold: Z.
Hypothesis HOLD: 0 < hold.
Variable reread: bool.
Variable base: Values.block -> Z.

Notation sys := (UrsaAdapterFsm.sys (kenv B)).
Notation steps := (UrsaAdapterFsm.steps (kenv B) ucyc_of uview_of (kd_stores d) hold reread).
Notation ce := (UrsaAdapterFsm.ce (kenv B) uview_of reread).
Notation rest := (UrsaAdapterFsm.rest (kenv B)).

(** What the surroundings do: words of the right width; no write of the
    CPU, which waits; and a bus that accepts and answers. *)
Record surroundings (inp: nat -> inputs) : Prop := {
  su_ok: forall t, in_ok (inp t);
  su_wr: forall t, i_wr (inp t) = false;
  su_ar: often (fun t => i_arready (inp t) = true);
  su_r: often (fun t => i_rgo (inp t) = true);
  su_aw: often (fun t => i_awready (inp t) = true);
  su_w: often (fun t => i_wready (inp t) = true);
  su_b: often (fun t => i_bgo (inp t) = true)
}.

(** The CPU reads the unit's status, again and again. *)
Definition polled (inp: nat -> inputs) (s0: sys) : Prop :=
  (forall t, i_ar (inp t) = true -> i_aridx (inp t) = kreg_index KRstatus) /\
  (c_waiting (s_c _ s0) = true -> c_idx (s_c _ s0) = kreg_index KRstatus) /\
  often (fun t => c_waiting (s_c _ (steps inp s0 t)) = true).

Section FROM_REST.

Variable inp: nat -> inputs.
Variable s0: sys.
Variable e: kenv d.
Variable m: mem.
Hypothesis SU: surroundings inp.
Hypothesis REST: rest s0.
Hypothesis IX0: ix (c_idx (s_c _ s0)).
(** The unit holds [e], and the bus's memory holds the CPU's. *)
Hypothesis PORT: port_rel d (s_u _ s0) e.
Hypothesis REAL: realizes base m.
Hypothesis IMAGE: image base m (s_m _ s0).
Hypothesis BYTES: bytes (s_m _ s0).

(** *** A cycle with loads *)

Section LOADS.

Hypothesis NOSTORE: posted _ uview_of s0 = false.

(** What the latches give: the bytes of the bus's memory. *)
Let xt := bus_adapter base (s_m _ s0).

(** The cycle in which the clock enable comes on. *)
Theorem unit_tick i s: linv (kenv B) ucyc_of uview_of s0 s -> in_ok i -> i_wr i = false -> ce s = true ->
  (exists st, krel d st e /\ kcycle W (kd_rule d) (with_ext xt st) <> None) ->
  let s' := step (kenv B) ucyc_of uview_of (kd_stores d) hold reread i s in
  (forall k f a b, nth_error (args (s_u _ s0)) k = Some (f, a) -> r_lat (s_r _ s) k = xt f a b) /\
  (exists z, s_u _ s' = ncyc B (words (w_tick (c_idx (s_c _ s))) z xt) (s_u _ s)) /\
  port_rel d (s_u _ s) e /\ port_rel d (s_u _ s') (ncyc d xt e) /\
  s_m _ s = s_m _ s0 /\ s_m _ s' = s_m _ s0 /\ rest s' /\
  (posted _ uview_of s' = true <-> kget d e (kreg_index KRstatus) = Some st_busy /\ kget d (ncyc d xt e) (kreg_index KRstatus) = Some st_idle).
Proof.
  intros L I NW C (st & RD & K) s'.
  assert (IDL: forall w z x u, c_ce w = 0 -> c_we w = 0 -> uview_of (ucyc_of w z x u) = uview_of u) by exact (fun w z x u => idle_uview w z x u).
  pose proof (linv_answered _ _ _ _ IDL s0 s L C) as A.
  destruct (linv_tick _ _ _ (kd_stores d) hold reread IDL s0 i s L I NW C) as (U & F1 & F2 & F3 & M' & R' & BS).
  pose proof (li_u _ _ _ _ _ L) as IDS. pose proof (idles_port _ _ e IDS PORT) as PS.
  pose proof (idles_view _ _ _ IDL _ _ IDS) as V.
  assert (EQ: s_u _ s' = ucyc_of (w_ctl _ uview_of reread i s) (w_dat _ uview_of (kd_stores d) i s) xt (s_u _ s)).
  { transitivity (ucyc_of (w_ctl _ uview_of reread i s) (w_dat _ uview_of (kd_stores d) i s) (given _ uview_of s) (s_u _ s)); [exact U|].
    apply answers_matter; [exact F2 | exact (runs_any xt st (s_u _ s) e RD K PS) |].
    intros f a b IN. assert (IN0: In (f, a) (v_reqs (uview_of (s_u _ s0)))) by (rewrite <- V; exact IN).
    destruct (answered_given _ _ _ IDL s0 s L A f a b IN0) as [G1 G2].
    assert (F: 256 < f) by (apply In_nth_error in IN0; destruct IN0 as (k & N0); destruct (args_ok (s_u _ s0) k f a N0) as [S _]; unfold size_ok in S; lia).
    unfold xt, bus_adapter. destruct (Z.leb_spec 256 f); [|lia]. destruct (Z.eqb_spec a 0) as [->|NZ]; cbn [andb].
    - exact (G2 eq_refl).
    - rewrite (G1 NZ). unfold flat_adapter. destruct (zlt f 256); [lia | reflexivity]. }
  assert (WT: w_ctl _ uview_of reread i s = w_tick (c_idx (s_c _ s))).
  { apply tick_word; [exact C|]. unfold UrsaAdapterFsm.ce in C. rewrite !andb_true_iff in C. destruct C as [[[C _] _] _].
    unfold UrsaAdapterFsm.we, wr. rewrite NW. unfold isst in *. destruct (r_fsm _); try discriminate. reflexivity. }
  assert (P': port_rel d (s_u _ s') (ncyc d xt e)) by (rewrite EQ; eapply port_tick_any; eauto).
  split; [|split; [exists (w_dat _ uview_of (kd_stores d) i s); rewrite <- WT; exact EQ|]].
  { intros k f a b N0. destruct (A k f a N0) as [A1 A2]. destruct (args_ok (s_u _ s0) k f a N0) as [S _].
    assert (F: 256 < f) by (unfold size_ok in S; lia). unfold xt, bus_adapter. destruct (Z.leb_spec 256 f); [|lia].
    destruct (Z.eqb_spec a 0) as [->|NZ]; cbn [andb].
    - exact (A2 eq_refl).
    - rewrite (A1 NZ). unfold flat_adapter. destruct (zlt f 256); [lia | reflexivity]. }
  split; [exact PS|]. split; [exact P'|]. split; [exact (li_m _ _ _ _ _ L)|]. split; [exact M'|]. split; [exact R'|].
  rewrite (st_get _ _ P'), (st_get _ _ PORT). unfold posted.
  replace (r_busy (s_r _ s')) with (Z.eqb (stB (s_u _ s0) KRstatus) 1) by (symmetry; exact BS).
  cbn [v_status uview_of]. rewrite andb_true_iff, !Z.eqb_eq. unfold st_busy, st_idle. split; intros [X Y]; split; congruence.
Qed.

Hypothesis POLL: polled inp s0.
(** The unit has a command, or is busy. *)
Hypothesis RUNS: kget d e (kreg_index KRcmd) <> Some 0 \/ kget d e (kreg_index KRstatus) = Some st_busy.
Hypothesis RUN: forall xt, adapter_ok base m xt -> exists st, krel d st e /\ kcycle W (kd_rule d) (with_ext xt st) <> None.

Theorem unit_loads: exists n, let s := steps inp s0 n in let s' := steps inp s0 (S n) in
  (forall j, (j < n)%nat -> ce (steps inp s0 j) = false) /\ ce s = true /\
  adapter_ok base m xt /\
  (forall k f a b, nth_error (args (s_u _ s0)) k = Some (f, a) -> r_lat (s_r _ s) k = xt f a b) /\
  (forall f a b, 256 < f -> 0 < a -> a + (f - 256) <= 2 ^ 64 -> xt f a b = flat_adapter base (s_m _ s0) f a b) /\
  (exists z, s_u _ s' = ncyc B (words (w_tick (c_idx (s_c _ s))) z xt) (s_u _ s)) /\
  port_rel d (s_u _ s) e /\ port_rel d (s_u _ s') (ncyc d xt e) /\
  s_m _ s = s_m _ s0 /\ s_m _ s' = s_m _ s0 /\ rest s' /\
  (posted _ uview_of s' = true <-> kget d e (kreg_index KRstatus) = Some st_busy /\ kget d (ncyc d xt e) (kreg_index KRstatus) = Some st_idle).
Proof.
  destruct SU as [I NW AR RR _ _ _]. destruct POLL as (P1 & P2 & P3).
  assert (IDL: forall w z x u, c_ce w = 0 -> c_we w = 0 -> uview_of (ucyc_of w z x u) = uview_of u) by exact (fun w z x u => idle_uview w z x u).
  assert (GO: Z.eqb (v_cmd (uview_of (s_u _ s0))) 0 && negb (Z.eqb (v_status (uview_of (s_u _ s0))) 1) = false).
  { cbn [v_cmd v_status uview_of]. rewrite (st_get _ _ PORT), (cmd_get _ _ PORT) in RUNS. destruct RUNS as [N|E].
    - destruct (Z.eqb_spec (stB (s_u _ s0) KRcmd) 0) as [E|]; [rewrite E in N; congruence | reflexivity].
    - injection E as E. rewrite E. apply andb_false_r. }
  destruct (load_done (kenv B) ucyc_of uview_of (kd_stores d) hold reread IDL s0 REST NOSTORE BYTES (args_ok (s_u _ s0)) inp I NW IX0 AR RR HOLD P1 P2 P3 GO)
    as (n & C & N & L).
  pose proof (bus_adapter_ok base m (s_m _ s0) REAL IMAGE) as AOK.
  destruct (unit_tick (inp n) _ L (I n) (NW n) C (RUN _ AOK)) as (Q1 & Q2 & Q3).
  exists n. cbv zeta. split; [exact N|]. split; [exact C|]. split; [exact AOK|]. split; [exact Q1|].
  split; [intros f a b F AP R; exact (bus_adapter_flat base (s_m _ s0) f a b F AP R)|]. split; [exact Q2 | exact Q3].
Qed.

End LOADS.

(** *** A store *)

Section STORE.

Variables (ch: memory_chunk) (src next: positive).
Variables (va vd: val) (za zd: Z) (m': mem).
(** The unit has just stopped ([was_busy]) at a store of [vd] at [va]. *)
Hypothesis BUSY: r_busy (s_r _ s0) = true.
(** The CPU waits for the status. *)
Hypothesis WAIT0: c_waiting (s_c _ s0) = true.
Hypothesis IDX0: c_idx (s_c _ s0) = 1.
Hypothesis STOPPED: UrsaLayer3.kposted (existT _ d e) = Some (ch, src, next).
Hypothesis ADDR: kget d e (kreg_index KRret) = Some za.
Hypothesis DATA: kget d e (kreg_index (KRpseudo src)) = Some zd.
Hypothesis EA: encodes (penc base) va za.
Hypothesis ED: encodes (penc base) vd zd.
Hypothesis ST: Mem.storev ch m va vd = Some m'.

Theorem unit_stores: exists n, let s := steps inp s0 n in
  (forall j, (j < n)%nat -> ce (steps inp s0 j) = false) /\
  image base m' (s_m _ s) /\ s_m _ s = flat_write (s_m _ s0) za (size_chunk ch) zd /\ bytes (s_m _ s) /\
  (exists u1 r1 xt1 r2 xt2, idles (kenv B) ucyc_of (s_u _ s0) u1 /\ ix r1 /\ ix r2 /\
     s_u _ s = ncyc B (words (w_write (kreg_index KRcmd) r2) cmd_resume xt2)
                 (ncyc B (words (w_write (kreg_index KRpc) r1) (Zpos next) xt1) u1)) /\
  port_rel d (s_u _ s) (kput d (kput d e (kreg_index KRpc) (Zpos next)) (kreg_index KRcmd) cmd_resume) /\
  rest s /\ posted _ uview_of s = false.
Proof.
  destruct SU as [I NW _ _ AW DW RB].
  assert (IDL: forall w z x u, c_ce w = 0 -> c_we w = 0 -> uview_of (ucyc_of w z x u) = uview_of u) by exact (fun w z x u => idle_uview w z x u).
  unfold UrsaLayer3.kposted, UrsaLayer3.kgetu in STOPPED. cbn [projT1 projT2] in STOPPED.
  destruct (kget d e (kreg_index KRstatus)) as [z|] eqn:SS; [|discriminate]. destruct (kget d e (kreg_index KRpc)) as [pc|] eqn:PC; [|discriminate].
  destruct (Z.eqb_spec z st_idle) as [->|]; [|discriminate].
  destruct (view_get _ _ (kreg_index KRstatus) KRstatus _ PORT eq_refl SS) as [_ V1]. destruct (view_get _ _ (kreg_index KRpc) KRpc _ PORT eq_refl PC) as [_ V2].
  destruct (view_get _ _ (kreg_index KRret) KRret _ PORT eq_refl ADDR) as [_ V3].
  assert (IS: kreg_of_idx (kreg_index (KRpseudo src)) = Some (KRpseudo src)).
  { unfold kreg_of_idx. cbn [kreg_index]. repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
    destruct (Z_lt_dec 16 (16 + Zpos src)); [|lia]. do 2 f_equal. lia. }
  destruct (view_get _ _ _ (KRpseudo src) _ PORT IS DATA) as [MS V4].
  assert (P0: posted _ uview_of s0 = true) by (unfold posted; rewrite BUSY; cbn [v_status uview_of]; rewrite V1; reflexivity).
  destruct (List.find _ (kd_stores d)) as [[nd t]|] eqn:FD; [|discriminate]. injection STOPPED as ->.
  assert (AT': List.find (fun p => Z.eqb (Zpos (fst p)) (v_pc (uview_of (s_u _ s0)))) (kd_stores d) = Some (nd, (ch, src, next))).
  { cbn [v_pc uview_of]. rewrite V2. exact FD. }
  assert (RG: 0 <= za /\ za + size_chunk ch <= 2 ^ 64).
  { destruct va as [| | | | |b o]; try discriminate. cbn [Mem.storev encodes] in ST, EA. destruct (zle _ _); [|discriminate].
    assert (V: forall k, 0 <= k < size_chunk ch -> Mem.valid_pointer m b (Ptrofs.unsigned o + k) = true).
    { intros k Kr. apply Mem.valid_pointer_nonempty_perm. apply Mem.perm_implies with Writable; [|constructor].
      destruct (Mem.store_valid_access_3 _ _ _ _ _ _ ST) as [RP _]. apply RP. lia. }
    pose proof (size_chunk_pos ch) as SZ. pose proof (V 0 ltac:(lia)) as V0. rewrite Z.add_0_r in V0.
    rewrite (address base m b o za REAL V0 EA). pose proof (valid_range _ _ _ _ REAL V0).
    pose proof (valid_range _ _ _ _ REAL (V (size_chunk ch - 1) ltac:(lia))). lia. }
  assert (A1: 0 <= v_ret (uview_of (s_u _ s0))) by (cbn [v_ret uview_of]; rewrite V3; lia).
  assert (A2: v_ret (uview_of (s_u _ s0)) + size_chunk ch <= 2 ^ 64) by (cbn [v_ret uview_of]; rewrite V3; lia).
  destruct (store_done (kenv B) ucyc_of uview_of (kd_stores d) hold reread IDL s0 REST P0 nd ch src next AT' A1 A2 WAIT0 IDX0 inp I NW IX0 AW DW RB)
    as (n & (R & P & M & U & _) & C).
  exists n. cbv zeta. split; [exact C|].
  assert (M2: s_m _ (steps inp s0 n) = flat_write (s_m _ s0) za (size_chunk ch) zd).
  { rewrite M. cbn [v_ret v_x uview_of]. rewrite MS, V3, V4. reflexivity. }
  split; [rewrite M2; eapply unit_store; eauto|]. split; [exact M2|].
  split. { rewrite M2. intros z. unfold flat_write. destruct (_ && _); [apply Z.mod_pos_bound; lia | apply BYTES]. }
  destruct U as (u2 & r2 & xt2 & (u1 & r1 & xt1 & ID & X1 & U2) & X2 & U1). cbv beta in U2.
  assert (ONE: ix 1) by (unfold ix; lia). subst r1 r2. rename ONE into X1. pose proof X1 as X2. split; [|split; [|auto]].
  - exists u1, 1, xt1, 1, xt2. split; [exact ID|]. split; [exact X1|]. split; [exact X2|]. rewrite U1, U2. reflexivity.
  - pose proof (idles_port _ _ e ID PORT) as P1. rewrite U1. unfold ucyc_of.
    apply (port_write d OK); [unfold ix; cbn; lia | exact X2 | |].
    + intros r _ E. destruct r; try reflexivity; cbn [kreg_index] in E; lia.
    + rewrite U2. unfold ucyc_of. apply (port_write d OK); [unfold ix; cbn; lia | exact X1 | | exact P1].
      intros r _ E. destruct r; try reflexivity; cbn [kreg_index] in E; lia.
Qed.

End STORE.
End FROM_REST.
End UNIT.
