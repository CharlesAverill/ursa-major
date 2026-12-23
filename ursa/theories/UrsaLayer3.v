(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Layer 3: the device product of the Kôika circuits (registers as    *)
(*  Kôika bit vectors, one Kôika interp_cycle of the converted rule    *)
(*  per tick) simulates the value-level device product, and so (with   *)
(*  Layer 1) the source program.                                       *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers RTL LanguageInterface OpenSmallstep.
Require Import KIR KIRwf RTLtoKIR RTLtoKIRproof HWStub UrsaCompiler UrsaDevice UrsaCircuit HWArchproof UrsaUnit UrsaSplitproof UrsaLayer2 RTLopen.
Require KoikaUnit.
Require Import UrsaAdapter.
From Stdlib Require Import Classical.

Local Open Scope Z_scope.

(** * The Kôika device *)

(** A unit's state: its design and its Kôika register file. *)
Definition kunit := { d: kdesign & KoikaUnit.kenv d }.

Definition kcycu (xt: Z -> Z -> Z -> Z) (ku: kunit) : kunit :=
  existT _ (projT1 ku) (KoikaUnit.kcyc (projT1 ku) xt (projT2 ku)).
Definition kgetu (ku: kunit) (idx: Z) : option Z := KoikaUnit.kget (projT1 ku) (projT2 ku) idx.
Definition kputu (ku: kunit) (idx z: Z) : kunit := existT _ (projT1 ku) (KoikaUnit.kput (projT1 ku) (projT2 ku) idx z).
Definition kresetu (d: kdesign) : kunit := existT _ d (KoikaUnit.kreset d).

(** The store that the unit has posted, if any: it stopped with status 0
    at one of the design's stores (the chunk, the register holding the
    value, and the next node); the address is in [ret]. *)
Definition kposted (ku: kunit) : option (memory_chunk * positive * positive) :=
  match kgetu ku (kreg_index KRstatus), kgetu ku (kreg_index KRpc) with
  | Some z, Some pc =>
      if Z.eqb z st_idle then
        match List.find (fun p => Z.eqb (Zpos (fst p)) pc) (kd_stores (projT1 ku)) with
        | Some (_, st) => Some st
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition kready (ku: kunit) : Prop :=
  kgetu ku (kreg_index KRstatus) <> Some st_busy /\ kgetu ku (kreg_index KRcmd) = Some cmd_none.

(** The adapter's answers are not part of the unit's state. *)
Lemma unit_enc_ext base f xt x st: unit_enc base f x st -> unit_enc base f x (KoikaUnit.with_ext xt st).
Proof. intros E; destruct E; constructor; auto. Qed.

Lemma krel_ext d xt st e: KoikaUnit.krel d st e -> KoikaUnit.krel d (KoikaUnit.with_ext xt st) e.
Proof.
  intros R r i M. destruct r; try exact (R _ _ M).
  rewrite KoikaUnit.kmap_ext in M. discriminate.
Qed.

Section KDEVICE.

Context `{P64: PTR64}.
Variable base: block -> Z.
Notation enc := (encodes (penc base)).
Variable designs: list (kdesign * function).

Definition kdev := int -> kunit.

Definition kupd (k: kdev) (u: int) (ku: kunit) : kdev :=
  fun u' => if Int.eq_dec u' u then ku else k u'.

Definition kinit (k: kdev) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> k u = kresetu kd.

Inductive ktick (se: symtbl) : kdev -> c_query -> kdev -> Prop :=
  | ktick_intro k kk b sg u i m kd f ku':
      Senv.find_symbol se (mmio_read_ident kk) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ kready (k u) ->
      (realizes base m -> adapter_ok base m (adapter base m) -> ku' = kcycu (adapter base m) (k u)) ->
      ktick se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (kupd k u ku').

(** Reads of registers the unit does not have return anything. *)
Inductive kanswer (se: symtbl) : kdev -> c_query -> c_reply -> kdev -> Prop :=
  | kanswer_read k kk b sg u i m kd f v:
      Senv.find_symbol se (mmio_read_ident kk) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      (Int.unsigned i = kreg_index KRstatus -> kready (k u) /\ kposted (k u) = None) ->
      (forall z, kgetu (k u) (Int.unsigned i) = Some z -> enc v z) ->
      kanswer se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (cr v m) k
  (** the status read while a store is posted: the adapter performs the
      store and resumes the unit *)
  | kanswer_store k kk b sg u i m kd f v ch src s va vd m':
      Senv.find_symbol se (mmio_read_ident kk) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      Int.unsigned i = kreg_index KRstatus -> kready (k u) ->
      kposted (k u) = Some (ch, src, s) ->
      (forall z, kgetu (k u) (kreg_index KRstatus) = Some z -> enc v z) ->
      (forall z, kgetu (k u) (kreg_index KRret) = Some z -> enc va z) ->
      (forall z, kgetu (k u) (kreg_index (KRpseudo src)) = Some z -> enc vd z) ->
      Mem.storev ch m va vd = Some m' ->
      kanswer se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (cr v m')
        (kupd k u (kputu (kputu (k u) (kreg_index KRpc) (Zpos s)) (kreg_index KRcmd) cmd_resume))
  | kanswer_write k kk b sg u i v z m kd f:
      Senv.find_symbol se (mmio_write_ident kk) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      enc v z ->
      kanswer se k (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                   (cr Vundef m) (kupd k u (kputu (k u) (Int.unsigned i) z)).

Definition kproduct {liB} (L: semantics li_c liB) : semantics li_c liB :=
  product kdev kinit ktick kanswer L.

(** * The Kôika device simulates the value-level device *)

Definition designs_wf : Prop := forall kd f, In (kd, f) designs -> kd_wf kd = true.

Hypothesis OK: designs_ok designs.
Hypothesis WF: designs_wf.

Definition kdev_rel (d: vdev) (k: kdev) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) ->
  exists e st, k u = existT _ kd e /\ unit_enc base f (d u) st /\ KoikaUnit.krel kd st e.

Lemma kready_iff kd f x st e:
  unit_enc base f x st -> KoikaUnit.krel kd st e -> (vready x <-> kready (existT _ kd e)).
Proof.
  intros E REL. unfold vready, kready, kgetu. cbn [projT1 projT2].
  rewrite (KoikaUnit.kget_ctl kd st e KRstatus REL eq_refl eq_refl).
  rewrite (KoikaUnit.kget_ctl kd st e KRcmd REL eq_refl eq_refl).
  rewrite (ue_status _ _ _ _ E), (ue_cmd _ _ _ _ E). split; intros [A B]; split; congruence.
Qed.

Lemma kdev_rel_upd d k u kd f x st e:
  kdev_rel d k -> dunit_of designs u = Some (kd, f) ->
  unit_enc base f x st -> KoikaUnit.krel kd st e ->
  kdev_rel (vupd d u x) (kupd k u (existT _ kd e)).
Proof.
  intros R D E K u' kd' f' D'. unfold vupd, kupd. destruct (Int.eq_dec u' u).
  - subst u'. rewrite D in D'. inv D'. eauto.
  - eapply R; eauto.
Qed.

Lemma pc_width_pos f: (1 <= pc_width f)%nat.
Proof. unfold pc_width. lia. Qed.

Lemma bits_of_range v: 0 <= bits_of base v < 2 ^ 64.
Proof.
  assert (A: Int.modulus <= 2 ^ 64) by (cbv; congruence).
  assert (B: Int64.modulus = 2 ^ 64) by reflexivity.
  destruct v; cbn [bits_of];
    try (generalize (Int.unsigned_range i); lia);
    try (generalize (Int64.unsigned_range i); lia);
    try (generalize (Int64.unsigned_range (Float.to_bits f)); lia);
    try (generalize (Int.unsigned_range (Float32.to_bits f)); lia).
  - lia.
  - apply Z.mod_pos_bound. reflexivity.
Qed.

Lemma canon_range id f x r:
  vranges f x ->
  0 <= canon base x r < 2 ^ Z.of_nat (kreg_width (transl_function id f) r).
Proof.
  intros (RS & RC & RP). destruct r; cbn [canon kreg_width]; unfold ctl_width, data_width.
  - change (2 ^ Z.of_nat 2) with 4. lia.
  - change (2 ^ Z.of_nat 2) with 4. lia.
  - cbn [kd_pc_width transl_function]. split; [lia|].
    rewrite <- two_power_nat_equiv. apply pc_fits. auto.
  - apply bits_of_range.
  - apply bits_of_range.
  - cbn. lia.
Qed.

Lemma tick_sim se d q d' k:
  vtick_q (units_of designs) se d q d' -> kdev_rel d k ->
  exists k', ktick se k q k' /\ kdev_rel d' k'.
Proof.
  intros T R. inv T.
  destruct (units_of_dunit _ _ _ H0) as (kd & D).
  destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
  assert (W := WF kd f (dunit_of_in _ _ _ _ D)).
  destruct (R u kd f D) as (e & st & KU & E & REL).
  assert (E': exists st' e', unit_enc base f x' st' /\ KoikaUnit.krel kd st' e' /\
                (realizes base m -> adapter_ok base m (adapter base m) -> existT _ kd e' = kcycu (adapter base m) (k u))).
  { destruct (classic (realizes base m)) as [REAL|NREAL].
    - destruct (unit_tick base (kd_name kd) f B m (d u) x' _ REAL H3 (unit_enc_ext base f (adapter base m) (d u) st E)) as (s & K & E2).
      exists s, (KoikaUnit.kcyc kd (adapter base m) e). split; [auto|]. split.
      + eapply KoikaUnit.krel_cycle; [exact W | rewrite KD; exact K | reflexivity | apply krel_ext; exact REL].
      + intros _. rewrite KU. reflexivity.
    - assert (RNG: vranges f x') by (eapply vtick_ranges; eauto; eapply unit_enc_ranges; eauto).
      exists (canon base x'), (KoikaUnit.kenc kd (canon base x')). split; [apply canon_enc; auto|].
      split; [|contradiction].
      apply KoikaUnit.krel_kenc. intros r. rewrite KD. apply canon_range; auto. }
  destruct E' as (st' & e' & E1 & K1 & K2).
  exists (kupd k u (existT _ kd e')). split.
  - econstructor; eauto. rewrite KU, <- (kready_iff _ _ _ _ _ E REL). auto.
  - eapply kdev_rel_upd; eauto.
Qed.

Lemma answer_sim se d q r d' k:
  vanswer (units_of designs) se d q r d' -> kdev_rel d k ->
  exists k', kanswer se k q r k' /\ kdev_rel d' k'.
Proof.
  intros A R. inv A.
  - destruct (units_of_dunit _ _ _ H0) as (kd & D).
    destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
    destruct (R u kd f D) as (e & st & KU & E & REL).
    exists k. split; auto. eapply kanswer_read; eauto.
    + intros I. rewrite KU. split; [rewrite <- (kready_iff _ _ _ _ _ E REL); auto|].
      unfold kposted. cbn [projT1]. replace (kd_stores kd) with (@nil (positive * (memory_chunk * positive * positive))) by (rewrite KD; reflexivity). cbn [List.find].
      destruct (kgetu _ _); auto. destruct (kgetu _ _); auto. destruct (Z.eqb _ _); auto.
    + intros z G. rewrite KU in G. unfold kgetu in G. cbn [projT1 projT2] in G.
      rewrite (KoikaUnit.krel_get kd st e _ z REL G). eapply kread_correct; eauto.
  - destruct (units_of_dunit _ _ _ H0) as (kd & D).
    destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
    destruct (R u kd f D) as (e & st & KU & E & REL).
    eexists. split.
    + econstructor; eauto. apply (bits_of_enc base).
    + rewrite KU. unfold kputu. cbn [projT1 projT2].
      apply kdev_rel_upd with (f := f) (st := kwrite (kreg_width kd) st (Int.unsigned i) (bits_of base v)); auto.
      * rewrite KD. eapply kwrite_correct; eauto. apply bits_of_enc.
      * apply KoikaUnit.krel_put. auto.
Qed.

Definition kdummy : kdesign := mkkdesign xH 1%nat nil xH KAskip nil nil nil.

Theorem koika_fsim {liB} (L: semantics li_c liB):
  forward_simulation cc_id cc_id (vproduct (units_of designs) L) (kproduct L).
Proof.
  constructor.
  eapply Forward_simulation with (fsim_order := fun (_ _: unit) => False)
    (fsim_match_states := fun _ _ _ (_: unit) (s1: pstate vdev L) (s2: pstate kdev L) =>
       fst s1 = fst s2 /\ kdev_rel (snd s1) (snd s2)).
  - reflexivity.
  - intros se1 se2 w Hse _. cbn in Hse. subst se2. constructor.
    + intros q1 q2 Hq. cbn in Hq. subst. reflexivity.
    + intros q1 q2 [s1 d] Hq INIT. cbn in Hq. subst q2. inv INIT.
      set (k0 := fun u => match dunit_of designs u with Some (kd, _) => kresetu kd | None => kresetu kdummy end).
      exists tt, (s1, k0). split.
      * constructor; auto. intros u kd f D. unfold k0. rewrite D. reflexivity.
      * split; auto. intros u kd f D. cbn [snd]. unfold k0. rewrite D.
        destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
        exists (KoikaUnit.kreset kd), UrsaUnit.kinit. split; [reflexivity|]. split.
        -- rewrite (H2 u). apply kinit_enc.
        -- apply KoikaUnit.krel_reset. rewrite KD. apply pc_width_pos.
    + intros i [s1 d] [s2 c] r [E R] F. cbn in E; subst s2. inv F.
      exists r. split; [constructor; auto | reflexivity].
    + intros i [s1 d] [s2 c] q [E R] X. cbn in E; subst s2. inv X.
      exists tt, q. split; [constructor; auto|]. split; [reflexivity|]. split; [reflexivity|].
      intros r1 r2 [s1' d'] Hr AFT. cbn in Hr; subst r2. inv AFT.
      exists tt, (s1', c). split; [constructor; auto|]. split; auto.
    + intros [s1 d] t [s1' d'] STEP i [s2 c] [E R]. cbn in E, R; subst s2.
      inv STEP.
      * exists tt, (s1', c). split; [left; apply plus_one; constructor; auto|]. split; auto.
      * match goal with HT: vtick_q _ _ _ _ _ |- _ => destruct (tick_sim _ _ _ _ _ HT R) as (c' & T & R') end.
        eexists tt, (_, c'). split; [left; apply plus_one; eapply pstep_tick; eauto|]. split; auto.
      * match goal with HA: vanswer _ _ _ _ _ _ |- _ => destruct (answer_sim _ _ _ _ _ _ HA R) as (c' & A & R') end.
        exists tt, (s1', c'). split; [left; apply plus_one; eapply pstep_mmio; eauto|]. split; auto.
  - constructor. intros [] ; constructor; intros [] [].
Qed.

End KDEVICE.

(** * Every design the compiler emits is well-sized *)

Lemma split_def_wf d d' ds kd f:
  split_def d = OK (d', ds) -> In (kd, f) ds -> kd_wf kd = true.
Proof.
  unfold split_def. destruct d as [id [[fd|ef]|v]]; intros S IN; try (inv S; contradiction).
  destruct (is_hardware_function id); [|inv S; contradiction].
  destruct (transl_stub id fd _) eqn:TS; inv S.
  destruct IN as [E|[]]. inv E. eapply transl_stub_wf; eauto.
Qed.

Theorem ursa_split_designs_wf p tp designs:
  ursa_split p = OK (tp, designs) -> designs_wf designs.
Proof.
  unfold ursa_split. intros H.
  destruct (mmap split_def (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  apply mmap_inversion in M.
  assert (D: designs = List.concat (List.map snd l)).
  { destruct (List.concat (List.map snd l)); [inv H; auto|].
    destruct (negb (mmio_decls_ok p)); [discriminate|].
    destruct (negb (uids_distinct _)); [discriminate|]. inv H; auto. }
  subst designs. intros kd f IN.
  apply in_concat in IN. destruct IN as (ds & IN1 & IN2).
  apply list_in_map_inv in IN1. destruct IN1 as ([d' ds'] & E & IN1). cbn in E; subst ds'.
  clear H. induction M as [|d0 b0 l1 l2 S0 M IH].
  - contradiction.
  - destruct IN1 as [E|IN1]; auto. inv E. eapply split_def_wf; eauto.
Qed.

(** * The whole hardware side *)

(** The source program (with the MMIO functions reserved) is simulated by
    the split program running next to the Kôika circuits obtained from its
    hardware functions. *)
Theorem ursa_split_koika_correct `{PTR64} base p tp designs:
  ursa_split p = OK (tp, designs) ->
  forward_simulation (cc_id @ cc_id) (cc_id @ cc_id)
    (reserve_mmio (RTLo.semantics p))
    (kproduct base designs (RTLo.semantics tp)).
Proof.
  intros S.
  eapply compose_forward_simulations.
  - eapply ursa_split_correct; eauto.
  - apply koika_fsim.
    + eapply ursa_split_designs_ok; eauto.
    + eapply ursa_split_designs_wf; eauto.
Qed.

