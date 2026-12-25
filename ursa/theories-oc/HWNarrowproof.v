(** Ursa Major: correctness of narrowing ([-fhw-narrow], [o_narrow]).

    A unit's registers of a 32-bit type are written masked to 32 bits
    ([HWFast.narrowed]).  The circuit with masking is related to the one
    without ([no_narrow opts]), which [HWFastproof] is about:

    - [arel]: the two rules are the same action, up to the masking of
      the writes to narrow registers; so after a cycle a narrow register
      holds the low 32 bits of the other's ([srel], [exec_arel]);
    - a value of a 32-bit type is encoded on 32 bits, so masking keeps
      its encoding.  A narrow register could hold a value of another
      type only if the CPU had written one there.  The value-level unit
      forgets such a value ([nval]: it becomes [Vundef], which any bits
      encode): this is the unit [vnorm], and the split shows that
      [vnorm] keeps the live registers, because the source program is
      well typed. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Op Registers RTL RTLtyping.
Require Import KIR RTLtoKIR RTLtoKIRproof HWStub UrsaDevice UrsaCircuit UrsaUnit.
Require Import HWFast HWFast0 HWFast0proof UrsaAdapter UrsaXtick HWFastproof.

Local Open Scope Z_scope.

Definition no_narrow (opts: options) : options :=
  mkoptions (o_depth opts) (o_branches opts) (o_memport opts) (o_lports opts) (o_fports opts)
            false (o_sports opts) (o_partition opts) (o_hwinline opts) (o_ext opts) (o_erase opts) (o_simp opts).

(** * Values *)

Definition nval (v: val) : val :=
  match v with Vint _ | Vsingle _ => v | _ => Vundef end.

Definition nregs (nw: PTree.t unit) (rs: regset) : regset :=
  fold_left (fun rs x => rs # (fst x) <- (nval rs # (fst x))) (PTree.elements nw) rs.

Definition vnorm (nw: PTree.t unit) (x: vunit) : vunit :=
  mkvunit (vu_status x) (vu_cmd x) (vu_pc x) (vu_ret x) (nregs nw (vu_regs x)).

Lemma nval_idem v: nval (nval v) = nval v.
Proof. destruct v; reflexivity. Qed.

Lemma nregs_list l rs r:
  (fold_left (fun rs x => rs # (fst x) <- (nval rs # (fst x))) l rs) # r =
  if in_dec peq r (map (@fst positive unit) l) then nval rs # r else rs # r.
Proof.
  revert rs. induction l as [|[q []] l IH]; intros rs; cbn [fold_left map fst]; auto.
  rewrite IH. destruct (peq r q) as [->|N].
  - rewrite Regmap.gss, nval_idem.
    destruct (in_dec peq q (map fst l)); destruct (in_dec peq q (q :: map fst l)) as [|N]; auto;
      exfalso; apply N; cbn; auto.
  - rewrite Regmap.gso by auto.
    destruct (in_dec peq r (map fst l)) as [I|I]; destruct (in_dec peq r (q :: map fst l)) as [J|J]; auto.
    + exfalso; apply J; cbn; auto.
    + exfalso. destruct J as [J|J]; auto.
Qed.

Lemma nregs_spec nw rs r:
  (nregs nw rs) # r = match nw!r with Some _ => nval rs # r | None => rs # r end.
Proof.
  unfold nregs. rewrite nregs_list. destruct (nw!r) as [[]|] eqn:E.
  - destruct (in_dec peq r _); auto. exfalso; apply n.
    change r with (fst (r, tt)). apply in_map. apply PTree.elements_correct; auto.
  - destruct (in_dec peq r _) as [i|]; auto. apply list_in_map_inv in i.
    destruct i as ([q []] & -> & IN). apply PTree.elements_complete in IN. cbn in E. congruence.
Qed.

Lemma nregs_inject j nw rs1 rs2:
  (forall r, Val.inject j rs1 # r rs2 # r) -> forall r, Val.inject j (nregs nw rs1) # r (nregs nw rs2) # r.
Proof.
  intros I r. rewrite !nregs_spec. destruct (nw!r); auto. specialize (I r).
  inversion I; cbn; auto.
Qed.

(** The narrow registers have 32-bit types: normalization keeps
    well-typed values. *)
Lemma narrow_regs_typed opts f env r:
  type_function f = OK env -> (narrow_regs opts f)!r <> None ->
  env r = Tint \/ env r = Tsingle \/ env r = Tany32.
Proof.
  intros T. unfold narrow_regs. destruct (o_narrow opts); [|rewrite PTree.gempty; congruence].
  rewrite T. generalize (used_regs f).
  assert (G: forall l t, (t!r <> None -> env r = Tint \/ env r = Tsingle \/ env r = Tany32) ->
     (fold_left (fun t r => match env r with Tint | Tsingle | Tany32 => PTree.set r tt t | _ => t end) l t)!r <> None ->
     env r = Tint \/ env r = Tsingle \/ env r = Tany32).
  { induction l as [|q l IH]; intros t H; cbn [fold_left]; auto.
    apply IH. destruct (env q) eqn:E; auto; rewrite PTree.gsspec; destruct (peq r q); subst; auto. }
  intros l. apply G. rewrite PTree.gempty. congruence.
Qed.

Lemma nregs_wt opts f env rs r:
  type_function f = OK env -> Val.has_type rs # r (env r) ->
  (nregs (narrow_regs opts f) rs) # r = rs # r.
Proof.
  intros T H. rewrite nregs_spec. destruct ((narrow_regs opts f)!r) eqn:N; auto.
  destruct (narrow_regs_typed opts f env r T) as [E|[E|E]]; [congruence| | |];
  rewrite E in H; destruct (rs # r); cbn in *; auto; try contradiction; discriminate H.
Qed.

Lemma mask_32_64 z: mask 32 (mask 64 z) = mask 32 z.
Proof.
  unfold mask. symmetry. apply Zmod_div_mod; try reflexivity.
  exists (two_power_nat 32). reflexivity.
Qed.

Lemma enc_low base v z: encodes (penc base) v z -> encodes (penc base) (nval v) (mask 32 z).
Proof.
  destruct v; cbn; auto; intros ->; apply mask_small.
  - exact (Int.unsigned_range i).
  - exact (Int.unsigned_range (Float32.to_bits f)).
Qed.

Lemma enc_nval base v z: encodes (penc base) v z -> encodes (penc base) (nval v) z.
Proof. destruct v; cbn; auto. Qed.

(** * Actions *)

Section AREL.

Variable nw: PTree.t unit.

Definition srel (s s0: kstate) : Prop :=
  forall r, s r = s0 r \/ (exists p, r = KRpseudo p /\ nw!p <> None /\ s r = mask 32 (s0 r)).

Lemma srel_enc base f x s s0:
  srel s s0 -> unit_enc base f x s0 -> unit_enc base f (vnorm nw x) s.
Proof.
  intros R E.
  assert (O: forall r, (forall p, r <> KRpseudo p) -> s r = s0 r).
  { intros r N. destruct (R r) as [|(p & -> & _)]; auto. exfalso; eapply N; eauto. }
  constructor; cbn [vnorm vu_status vu_cmd vu_pc vu_ret vu_regs]; rewrite ?O by discriminate; try apply E.
  intros r. rewrite nregs_spec. generalize (ue_regs _ _ _ _ E r). intros EN.
  destruct (R (KRpseudo r)) as [-> | (p & P & N & ->)].
  - destruct (nw!r); auto. apply enc_nval; auto.
  - inv P. destruct (nw!p); [|congruence]. apply enc_low; auto.
Qed.

Inductive arel : kaction -> kaction -> Prop :=
  | arel_skip: arel KAskip KAskip
  | arel_write r e: arel (KAwrite r e) (KAwrite r e)
  | arel_narrow r e: arel (wr r (narrowed nw r e)) (wr r e)
  | arel_seq a1 a2 b1 b2: arel a1 b1 -> arel a2 b2 -> arel (KAseq a1 a2) (KAseq b1 b2)
  | arel_if c a1 a2 b1 b2: arel a1 b1 -> arel a2 b2 -> arel (KAif c a1 a2) (KAif c b1 b2).

Lemma arel_refl a: arel a a.
Proof. induction a; constructor; auto. Qed.

Variable W: kreg -> nat.
Hypothesis W64: forall p, W (KRpseudo p) = 64%nat.

Lemma exec_arel st a b: arel a b ->
  forall w s s0 w' s0', srel s s0 ->
  exec_kaction W st w s0 b = Some (w', s0') ->
  exists s', exec_kaction W st w s a = Some (w', s') /\ srel s' s0'.
Proof.
  induction 1 as [ | r e | r e | a1 a2 b1 b2 A1 IH1 A2 IH2 | c a1 a2 b1 b2 A1 IH1 A2 IH2];
  intros w s s0 w' s0' R E.
  - cbn in *. inv E. eauto.
  - cbn in *. destruct (in_dec kreg_eq r w); [discriminate|]. inv E.
    eexists; split; [reflexivity|]. intros q. cbn. destruct (kreg_eq q r); auto.
  - unfold wr in *. cbn [exec_kaction] in *. destruct (in_dec kreg_eq (KRpseudo r) w); [discriminate|]. inv E.
    eexists; split; [reflexivity|]. intros q. cbn beta. destruct (kreg_eq q (KRpseudo r)) as [->|]; auto.
    unfold narrowed. destruct (nw!r) eqn:N; auto. right. exists r. split; auto. split; [congruence|].
    rewrite W64. cbn [eval_kexpr]. destruct (eval_kexpr W st e) as [we z]. cbn [eval_unop snd].
    change data_width with 64%nat. rewrite Z.shiftr_0_r, !mask_mask, mask_32_64.
    apply mask_small. generalize (mask_range 32 z). change (two_power_nat 32) with 4294967296.
    change (two_power_nat 64) with 18446744073709551616. lia.
  - cbn in *. destruct (exec_kaction W st w s0 b1) as [[w1 s1]|] eqn:E1; [|discriminate].
    destruct (IH1 _ _ _ _ _ R E1) as (s2 & -> & R2). eauto.
  - cbn in *. destruct (Z.eqb _ 0); eauto.
Qed.

(** * Chains and states *)

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable f: function.
Variable pcw: nat.

Lemma flush_arel env a b: arel a b -> arel (flush nw env a) (flush0 env b).
Proof.
  unfold flush, flush0. rewrite !PTree.fold_spec. revert a b.
  induction (PTree.elements env) as [|[r e] l IH]; intros a b A; cbn [fold_left]; auto.
  apply IH. constructor; auto. constructor.
Qed.

Definition crel (c: kaction * list target * wkeys) (c0: kaction * list node) (key: wkeys) : Prop :=
  arel (fst (fst c)) (fst c0) /\ snd (fst c) = map TN (snd c0) /\ snd c = key.

Lemma chain_arel fuel first env cd nb smem smem' key n:
  crel (chain opts f pcw nw None fuel first env cd nb smem nil key n)
       (chain0 opts f pcw fuel first env cd nb smem' n) key.
Proof.
  assert (F: forall env a l, crel (flush nw env a, map TN l, key) (flush0 env a, l) key).
  { intros. split; [|split; reflexivity]. apply flush_arel. apply arel_refl. }
  revert first env cd nb smem smem' n.
  induction fuel as [|fuel IH]; intros first env cd nb smem smem' n.
  { exact (F env (goto pcw n) (n :: nil)). }
  cbn [chain chain0]. destruct (fn_code f)!n as [i|] eqn:C.
  2: { exact (F env (goto pcw n) (n :: nil)). }
  rewrite touches_nil, (fast_upcall_eq opts NOMEM NOFPU).
  destruct (fast_upcall0 opts i) eqn:U.
  { apply (F env _ nil). }
  assert (NM: forall a args, mem_addr opts a args = None) by (apply mem_addr_none; auto).
  destruct i; cbn [fast_upcall0] in U; rewrite ?NM in U; try discriminate.
  - apply IH.
  - cbn in U. destruct (tr_opx opts o l) eqn:T; try discriminate.
    match goal with |- context [if fitx ?o ?f ?a ?b ?n ?c ?d ?e then _ else _] => destruct (fitx o f a b n c d e) end;
      [apply IH | exact (F env (goto pcw n) (n :: nil))].
  - cbn in U. rewrite part_access_none. destruct (tr_loadx opts m a l) eqn:T; try discriminate.
    match goal with |- context [if fitx ?o ?f ?a ?b ?n ?c ?d ?e then _ else _] => destruct (fitx o f a b n c d e) end;
      [apply IH | exact (F env (goto pcw n) (n :: nil))].
  - cbn in U. destruct (tr_condition c l) eqn:T; try discriminate.
    match goal with |- context [negb (fitx ?o ?f ?a ?b ?n ?c ?d ?e)] => destruct (fitx o f a b n c d e) end;
      cbn [negb]; [|exact (F env (goto pcw n) (n :: nil))].
    destruct nb as [|nb'].
    + apply (F env _ (n0 :: n1 :: nil)).
    + cbv zeta.
      match goal with |- context [chain0 _ _ _ _ _ _ ?cd' _ _ n0] =>
        generalize (IH false env cd' nb' smem smem' n0) (IH false env cd' nb' smem smem' n1) end.
      match goal with |- context [chain _ _ _ _ _ _ _ _ ?cd' _ _ _ _ n0] =>
        destruct (chain opts f pcw nw None fuel false env cd' nb' smem nil key n0) as [[a1 x1] k1];
        destruct (chain0 opts f pcw fuel false env cd' nb' smem' n0) as [b1 y1] end.
      intros (A1 & X1 & K1). cbn [fst snd] in A1, X1, K1. subst x1 k1.
      match goal with |- context [chain _ _ _ _ _ _ _ _ ?cd' _ _ _ _ n1] =>
        destruct (chain opts f pcw nw None fuel false env cd' nb' smem nil key n1) as [[a2 x2] k2];
        destruct (chain0 opts f pcw fuel false env cd' nb' smem' n1) as [b2 y2] end.
      intros (A2 & X2 & K2). cbn [fst snd] in A2, X2, K2. subst x2 k2.
      split; [|split]; cbn [fst snd]; auto. constructor; auto. rewrite map_app; auto.
  - apply (F env _ l).
  - apply (F _ _ nil).
Qed.

Lemma block_arel fuel key n:
  crel (block opts f pcw nw None fuel key n) (block0 opts f pcw fuel n) key.
Proof.
  assert (E: block0 opts f pcw fuel n = chain0 opts f pcw fuel true (PTree.empty _) O (o_branches opts) false n).
  { unfold block0. destruct (fn_code f)!n as [[]|]; auto. rewrite mem_addr_none by auto. auto. }
  rewrite E. apply chain_arel.
Qed.

Definition trel (t t0: PTree.t kaction) : Prop := forall n, option_rel arel (t!n) (t0!n).

Lemma states_arel fuel bf todo key acc acc0:
  trel acc acc0 ->
  trel (fst (states opts f pcw nw None fuel bf (map TN todo) key acc)) (states0 opts f pcw fuel bf todo acc0)
  /\ snd (states opts f pcw nw None fuel bf (map TN todo) key acc) = key.
Proof.
  revert todo acc acc0. induction fuel as [|fuel IH]; intros todo acc acc0 R; cbn [states states0]; auto.
  destruct todo as [|n todo']; cbn [map tkey]; auto.
  generalize (R n). intros Rn. inversion Rn as [A A0 | a a0 Ra A A0].
  - generalize (block_arel bf key n).
    destruct (block opts f pcw nw None bf key n) as [[a x] k]. destruct (block0 opts f pcw bf n) as [b y].
    intros (B1 & B2 & B3). cbn [fst snd] in B1, B2, B3. subst x k.
    rewrite <- map_app. apply IH. intros q. rewrite !PTree.gsspec. destruct (peq q n); auto. constructor; auto.
  - apply IH; auto.
Qed.

(** * The rule *)

Definition lrel (l l0: list (node * kaction)) : Prop :=
  list_forall2 (fun x y => fst x = fst y /\ arel (snd x) (snd y)) l l0.

Lemma lrel_filter g l l0: lrel l l0 ->
  lrel (filter (fun na => g (fst na)) l) (filter (fun na => g (fst na)) l0).
Proof.
  induction 1 as [|[n a] l [m b] l0 [E A] L IH]; cbn [filter]; [constructor|].
  cbn in E; subst m. cbn [fst]. destruct (g n); auto. constructor; auto.
Qed.

Lemma dispatch_arel fuel lo hi l l0: lrel l l0 ->
  arel (dispatch pcw fuel lo hi l) (dispatch pcw fuel lo hi l0).
Proof.
  assert (LF: forall n a b r r0, arel a b -> arel r r0 -> arel (leaf pcw n a r) (leaf pcw n b r0)).
  { intros. unfold leaf. constructor; auto. }
  revert lo hi l l0. induction fuel as [|fuel IH]; intros lo hi l l0 L.
  - destruct L as [|[n a] l [m b] l0 [E A] L]; [constructor|]. cbn in E, A; subst m.
    destruct L as [|[n' a'] l [m' b'] l0 [E' A'] L]; [cbn; apply LF; auto; constructor|].
    cbn in E', A'; subst m'. cbn [dispatch fold_right fst snd].
    apply LF; auto. apply LF; auto.
    induction L as [|[n1 a1] l [m1 b1] l0 [E1 A1] L IHL]; cbn; [constructor|].
    cbn in E1, A1; subst m1. apply LF; auto.
  - destruct L as [|[n a] l [m b] l0 [E A] L]; [constructor|]. cbn in E, A; subst m.
    destruct L as [|[n' a'] l [m' b'] l0 [E' A'] L]; [cbn; apply LF; auto; constructor|].
    cbn in E', A'; subst m'. cbn [dispatch].
    constructor; apply IH.
    + apply (lrel_filter (fun k => Z.ltb (Zpos k) ((lo + hi) / 2))). repeat constructor; auto.
    + apply (lrel_filter (fun k => negb (Z.ltb (Zpos k) ((lo + hi) / 2)))). repeat constructor; auto.
Qed.

Lemma rule_arel entry t t0: trel t t0 -> arel (fast_rule pcw entry t) (fast_rule pcw entry t0).
Proof.
  intros R. unfold fast_rule. constructor; [|apply arel_refl].
  apply dispatch_arel. unfold lrel.
  exact (PTree.elements_canonical_order' _ _ R).
Qed.

End AREL.

(** * Whole functions *)

Section FUNCTION.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable f0: function.
Notation opts0 := (no_narrow opts).
Notation nw := (narrow_regs opts f0).

(** The translation reads no other option than those that [no_narrow]
    keeps. *)
Lemma chain0_opts f pcw fuel first env cd nb smem n:
  chain0 opts0 f pcw fuel first env cd nb smem n = chain0 opts f pcw fuel first env cd nb smem n.
Proof. reflexivity. Qed.

Lemma ckind_opts f fuel first env cd nb n:
  ckind opts0 f fuel first env cd nb n = ckind opts f fuel first env cd nb n.
Proof. reflexivity. Qed.

Lemma gen_states_rel pcw:
  trel nw (fst (gen_states opts f0 (fast_fn f0) pcw)) (fst (gen_states opts0 f0 (fast_fn f0) pcw)) /\
  snd (gen_states opts f0 (fast_fn f0) pcw) = (nil, Pos.succ (max_pc_function f0)).
Proof.
  rewrite (gen_states_eq opts0 NOMEM NOFPU eq_refl f0 pcw). cbn [fst].
  unfold gen_states. fold (fast_part opts f0). rewrite (fast_part_none opts NOMEM).
  match goal with |- context [states _ _ _ _ _ ?fu ?bf (map TN ?todo) ?key _] =>
    apply (states_arel nw opts NOMEM NOFPU f0 pcw fu bf todo key (PTree.empty _) (PTree.empty _)) end.
  intros n. rewrite !PTree.gempty. constructor.
Qed.

Theorem fast_pcw_narrow: fast_pcw opts f0 = pc_width f0.
Proof.
  unfold fast_pcw, memo2. rewrite (proj2 (gen_states_rel 62)). cbn [snd]. rewrite Pos.pred_succ.
  unfold pc_width. apply Nat.max_id.
Qed.

Lemma fast_gen_rel:
  trel nw (fast_states opts f0) (fast_states opts0 f0) /\
  snd (fast_gen opts f0) = (nil, Pos.succ (max_pc_function f0)).
Proof.
  unfold fast_states, fast_gen, memo2.
  rewrite fast_pcw_narrow, (fast_pcw_eq opts0 NOMEM NOFPU eq_refl). apply gen_states_rel.
Qed.

Lemma fast_states_dom n: (fast_states opts f0)!n <> None <-> (fast_states opts0 f0)!n <> None.
Proof. destruct (proj1 fast_gen_rel n); split; congruence. Qed.

Lemma fast_todo_opts: fast_todo opts f0 = fast_todo opts0 f0.
Proof.
  unfold fast_todo. rewrite fast_pcw_narrow, (fast_pcw_eq opts0 NOMEM NOFPU eq_refl). reflexivity.
Qed.

Theorem fast_check_narrow: fast_check opts f0 = true -> fast_check opts0 f0 = true.
Proof.
  generalize fast_gen_rel. generalize (fast_key_eq opts0 NOMEM NOFPU eq_refl f0).
  unfold fast_check, fast_states.
  rewrite fast_pcw_narrow, (fast_pcw_eq opts0 NOMEM NOFPU eq_refl).
  rewrite (fast_part_none opts NOMEM), (fast_part_none opts0 NOMEM), fast_todo_opts.
  destruct (fast_gen opts f0) as [t key]. destruct (fast_gen opts0 f0) as [t0 key0]. cbn [fst snd].
  intros -> (R & ->) C.
  assert (HAS: forall k, match t!k with Some _ => true | None => false end
                       = match t0!k with Some _ => true | None => false end).
  { intros k. destruct (R k); auto. }
  apply andb_prop in C. destruct C as [C1 C2]. apply andb_true_intro. split.
  - rewrite forallb_forall in *. intros x IN. rewrite <- HAS. auto.
  - rewrite PTree_Properties.for_all_correct in *. intros k a E.
    assert (E1: exists a1, t!k = Some a1).
    { generalize (HAS k). rewrite E. destruct (t!k); eauto; discriminate. }
    destruct E1 as (a1 & E1). specialize (C2 k a1 E1).
    apply andb_prop in C2. destruct C2 as [C2 C3]. apply andb_true_intro. split; [exact C2|].
    destruct (Pos.leb k (mpf f0)); [|exact C3].
    rewrite (block_eq opts0 NOMEM NOFPU f0 _ _ (narrow_regs_none opts0 eq_refl f0)). cbn [fst snd].
    generalize (block_arel nw opts NOMEM NOFPU f0 (pc_width f0) (block_fuel f0) (nil, Pos.succ (max_pc_function f0)) k).
    intros (_ & X & _). rewrite X in C3.
    change (block0 opts0 f0 (pc_width f0) (block_fuel f0) k) with (block0 opts f0 (pc_width f0) (block_fuel f0) k).
    rewrite forallb_forall in *. intros x IN. rewrite <- HAS. auto.
Qed.

Lemma xtick_opts f m x x': xtick opts f m x x' -> xtick opts0 f m x x'.
Proof.
  destruct 1; [ eapply xtick_start | eapply xtick_resume | eapply xtick_upcall | eapply xtick_store | eapply xtick_nop
              | eapply xtick_op | eapply xtick_load | eapply xtick_cond | eapply xtick_jump
              | eapply xtick_return ]; eassumption.
Qed.

Lemma vchain_opts m fuel first env cd nb x x':
  vchain opts (fast_fn f0) m fuel first env cd nb x x' -> vchain opts0 (fast_fn f0) m fuel first env cd nb x x'.
Proof. induction 1; [eapply vchain_stop | eapply vchain_end | eapply vchain_next]; eauto using xtick_opts. Qed.

Lemma vfast_opts bf m x x':
  vfast opts (fast_fn f0) (fast_states opts f0) bf m x x' ->
  vfast opts0 (fast_fn f0) (fast_states opts0 f0) bf m x x'.
Proof.
  destruct 1 as [x x' NB T | x B N | x x' B N C].
  - apply vfast_idle; auto. apply xtick_opts; auto.
  - apply vfast_lost; auto. destruct ((fast_states opts0 f0)!(vu_pc x)) eqn:E; auto.
    exfalso. apply (proj2 (fast_states_dom (vu_pc x))); congruence.
  - apply vfast_block; auto. apply fast_states_dom; auto. apply vchain_opts; auto.
Qed.

(** ** The checks, for [opts] *)

Hypothesis CHECK: fast_check opts f0 = true.

Lemma fast_check_spec_n:
  (forall n, In n (fast_todo opts f0) -> (fast_states opts f0)!n <> None) /\
  (forall n a, (fast_states opts f0)!n = Some a ->
     Ple n (max_pc_function (fast_fn f0)) /\
     forall s, In s (snd (block0 opts (fast_fn f0) (pc_width (fast_fn f0)) (block_fuel f0) n)) ->
               (fast_states opts f0)!s <> None).
Proof.
  destruct (fast_check_spec opts0 NOMEM NOFPU eq_refl f0 (fast_check_narrow CHECK)) as [A B]. split.
  - intros n IN. apply fast_states_dom. apply A. rewrite <- fast_todo_opts. auto.
  - intros n a E. assert (N: (fast_states opts0 f0)!n <> None) by (apply fast_states_dom; congruence).
    destruct ((fast_states opts0 f0)!n) as [a0|] eqn:E0; [|congruence].
    destruct (B n a0 E0) as [B1 B2]. split; auto. intros s IN. apply fast_states_dom. apply B2. exact IN.
Qed.

Lemma fast_entry_in_n: (fast_states opts f0)!(fn_entrypoint (fast_fn f0)) <> None.
Proof. apply (proj1 fast_check_spec_n). cbn. auto. Qed.

Lemma fast_resume_in_n n:
  In n (upcall_succs opts (fast_fn f0) (pc_width f0)) -> (fast_states opts f0)!n <> None.
Proof. intros IN. apply (proj1 fast_check_spec_n). unfold fast_todo. rewrite fast_pcw_narrow. cbn. auto. Qed.

(** ** The unit *)

(** A cycle of the fast unit: that of [vfast]; the cycles of a busy unit
    write registers, and forget the ill-typed values of narrow ones. *)
Inductive vfast_n (m: mem) : vunit -> vunit -> Prop :=
  | vfast_n_idle x x':
      vu_status x <> st_busy ->
      vfast opts (fast_fn f0) (fast_states opts f0) (block_fuel f0) m x x' -> vfast_n m x x'
  | vfast_n_busy x x':
      vu_status x = st_busy ->
      vfast opts (fast_fn f0) (fast_states opts f0) (block_fuel f0) m x x' -> vfast_n m x (vnorm nw x').

Variable base: Values.block -> Z.
Variable id: ident.
Hypothesis BOUNDS: stub_bounds_ok f0 = true.
Notation d := (HWFast.transl_function opts id f0).

(** The circuit of the design refines the fast value-level unit, cycle
    for cycle. *)
Theorem fast_design_vfast_n st m x x':
  unit_enc base (fast_fn f0) x st -> realizes base m -> adapter_ok base m (fun f a b => st (KRext f a b)) -> vfast_n m x x' ->
  exists st1, kcycle (kreg_width d) (kd_rule d) st = Some st1 /\ unit_enc base (fast_fn f0) x' st1.
Proof.
  intros E REAL AD V.
  assert (WD: kreg_width d = HWFast.W (pc_width f0)).
  { change (kreg_width d) with (HWFast.W (fast_pcw opts f0)). rewrite fast_pcw_narrow. auto. }
  assert (RD: kd_rule d = fast_rule (pc_width f0) (fast_entry f0) (fast_states opts f0)).
  { cbn [kd_rule transl_function]. rewrite fast_pcw_narrow. auto. }
  assert (G: forall y, vfast opts (fast_fn f0) (fast_states opts f0) (block_fuel f0) m x y ->
     exists st0, kcycle (HWFast.W (pc_width f0))
                        (fast_rule (pc_width f0) (fast_entry f0) (fast_states opts0 f0)) st = Some st0 /\
                 unit_enc base (fast_fn f0) y st0).
  { intros y F. apply vfast_opts in F.
    destruct (fast_design_vfast base opts0 NOMEM NOFPU eq_refl id f0 BOUNDS (fast_check_narrow CHECK)
                st m x y E REAL AD F) as (st0 & K & E0).
    exists st0. split; auto.
    rewrite (fast_kw opts0 NOMEM NOFPU eq_refl), (fast_rule_eq opts0 NOMEM NOFPU eq_refl) in K. exact K. }
  rewrite WD, RD. destruct V as [x x' NB F | x x' B F]; destruct (G x' F) as (st0 & K & E0).
  - exists st0. split; auto. rewrite <- K. unfold kcycle, fast_rule. rewrite !exec_if_eq.
    rewrite (ue_status _ _ _ _ E). change (mask ctl_width st_busy) with 1.
    unfold st_busy in NB. rewrite (proj2 (Z.eqb_neq _ _) NB). auto.
  - unfold kcycle in K.
    destruct (exec_kaction _ st nil st (fast_rule _ _ (fast_states opts0 f0))) as [[w s0]|] eqn:EX; inv K.
    destruct (exec_arel nw (HWFast.W (pc_width f0)) (fun p => eq_refl) st _ _
                (rule_arel nw (pc_width f0) (fast_entry f0) _ _ (proj1 fast_gen_rel))
                nil st st w st0 (fun r => or_introl eq_refl) EX) as (s1 & EX1 & R).
    exists s1. split. unfold kcycle. rewrite EX1. auto. eapply srel_enc; eauto.
Qed.

End FUNCTION.
