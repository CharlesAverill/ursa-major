(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  The fast units (HWFast, ccomp -fhw-fast, without memory ports) at  *)
(*  the device level: the fast value-level units (HWFastproof.vfast,   *)
(*  one clock cycle = one block chain) are simulated by the Kôika      *)
(*  circuits of the fast designs, clock cycle by clock cycle           *)
(*  ([tick_sim_f]), and the lifting to the assembly program next to    *)
(*  the circuits ([kasm_fsim_fast]) is that of UrsaKAsmProof, with     *)
(*  the same convention [cc_compcert_k].                               *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Globalenvs Events.
Require Import Op Registers RTL Locations Conventions LanguageInterface Smallstep.
Require Import CKLR Inject InjectFootprint Extends.
Require Import CallconvBig Injp Ext CAnew Composition CA.
Require Import ValueAnalysis Invariant.
Require Import KIR KIRwf RTLtoKIR RTLtoKIRproof HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnit.
Require Import UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaVRel UrsaKAsm UrsaKAsmProof.
Require Import HWFast HWFast0 HWFast0proof HWFastproof HWNarrowproof UrsaAdapter UrsaXtick.
Require Import UrsaKAsmStore.
Require KoikaUnit.
Require Asm.
From Stdlib Require Import Classical.

Local Open Scope Z_scope.

(** * The device of fast value-level units *)

(** The unit implementing [f0]: the function without its prologue
    ([fast_fn f0]: the stub runs the prologue), its heads and block
    fuel; narrow registers forget ill-typed values ([vfast_n]). *)
Definition vfast_of (opts: options) (f0: function) (m: mem) (x x': vunit) : Prop :=
  vfast_n opts f0 m x x'.

Section VFDEVICE.

Variable opts: options.
Variable H: int -> option function.

Inductive vtick_qf (se: Genv.symtbl) : vdev -> c_query -> vdev -> Prop :=
  | vtick_qf_intro d k b sg u i m f x':
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ vready (d u) ->
      vfast_of opts f m (d u) x' ->
      vtick_qf se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (vupd d u x').

(** The store that a unit has posted: it stopped with status 0 at a store
    ([HWFast.xstore]), with the address in [ret]. *)
Definition xinfo (o: options) (i: instruction) : option (memory_chunk * positive * positive) :=
  match xstore o i with
  | Some (ch, _, _, src, s, _) => Some (ch, src, s)
  | None => None
  end.

Definition xposted (f: function) (x: vunit) : option (memory_chunk * reg * node) :=
  if zeq (vu_status x) st_idle then
    match f.(fn_code)!(vu_pc x) with
    | Some i => xinfo opts i
    | None => None
    end
  else None.

(** The status read while a store is posted: the adapter performs the
    store, so the reply has the memory after it, and resumes the unit.
    [ty]: reads return a value of the read function's result type. *)
Inductive vanswer_f (ty: bool) (se: Genv.symtbl) : vdev -> c_query -> c_reply -> vdev -> Prop :=
  | vanswer_f_read d k b sg u i m f:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      (Int.unsigned i = kreg_index KRstatus -> vready (d u) /\ xposted f (d u) = None) ->
      (ty = true -> Val.has_type (vread (d u) (Int.unsigned i)) (proj_xtype (xtype_of_kind k))) ->
      vanswer_f ty se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                     (cr (vread (d u) (Int.unsigned i)) m) d
  | vanswer_f_store d k b sg u i m f ch src s m':
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      Int.unsigned i = kreg_index KRstatus -> vready (d u) ->
      (ty = true -> Val.has_type (vread (d u) (Int.unsigned i)) (proj_xtype (xtype_of_kind k))) ->
      xposted f (d u) = Some (ch, src, s) ->
      Mem.storev ch m (vu_ret (d u)) (vu_regs (d u))#src = Some m' ->
      vanswer_f ty se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                     (cr (vread (d u) (Int.unsigned i)) m')
                     (vupd d u (mkvunit st_idle cmd_resume s (vu_ret (d u)) (vu_regs (d u))))
  | vanswer_f_write d k b sg u i v m f x':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      H u = Some f ->
      vwrite f (d u) (Int.unsigned i) v = Some x' ->
      vanswer_f ty se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                     (cr Vundef m) (vupd d u x').

(** Bus accesses are those of the one-step units: [vwrite] only depends
    on the function's code and parameters, which [fast_fn] keeps. *)
Definition vproduct_f {liB} (L: semantics li_c liB) : semantics (li_dev li_c vdev) (li_dev liB vdev) :=
  product vdev vtick_qf (vanswer_f true) L.

End VFDEVICE.

(** * Injection *)

Section INJECT.

Context (R: cklr) (w: world R) (opts: options) (f0: function).
Let j := mi R w.

Lemma vchain_inject m1 m2 fuel first env cd nb x1 x1' x2:
  match_mem R w m1 m2 -> vunit_inject j x1 x2 ->
  vchain opts (fast_fn f0) m1 fuel first env cd nb x1 x1' ->
  exists x2', vchain opts (fast_fn f0) m2 fuel first env cd nb x2 x2' /\ vunit_inject j x1' x2'.
Proof.
  intros M X C. revert x2 X.
  induction C as [fuel first env cd nb x K | fuel first env cd nb x x' K T
                 | fuel first env cd nb x x1 x' fuel' env' cd' nb' K T V IH]; intros x2 X.
  - exists x2. split; auto. apply vchain_stop. rewrite <- (vi_pc _ _ _ X). auto.
  - destruct (xtick_inject R w opts (fast_fn f0) m1 m2 x x' x2 M X T) as (x2' & T2 & X').
    exists x2'. split; auto. apply vchain_end; auto. rewrite <- (vi_pc _ _ _ X). auto.
  - destruct (xtick_inject R w opts (fast_fn f0) m1 m2 x x1 x2 M X T) as (x3 & T2 & X1).
    destruct (IH x3 X1) as (x2' & C2 & X').
    exists x2'. split; auto. eapply vchain_next; eauto. rewrite <- (vi_pc _ _ _ X). eauto.
Qed.

Lemma vfast_inject1 m1 m2 x1 x1' x2:
  match_mem R w m1 m2 -> vunit_inject j x1 x2 ->
  vfast opts (fast_fn f0) (fast_states opts f0) (block_fuel f0) m1 x1 x1' ->
  exists x2', vfast opts (fast_fn f0) (fast_states opts f0) (block_fuel f0) m2 x2 x2' /\ vunit_inject j x1' x2'.
Proof.
  intros M X V.
  destruct V as [x x' NB T | x B N | x x' B N C].
  - destruct (xtick_inject R w opts (fast_fn f0) m1 m2 x x' x2 M X T) as (x2' & T2 & X').
    exists x2'. split; auto. apply vfast_idle; auto. rewrite <- (vi_status _ _ _ X). auto.
  - exists x2. split; auto. apply vfast_lost.
    + rewrite <- (vi_status _ _ _ X). auto.
    + rewrite <- (vi_pc _ _ _ X). auto.
  - destruct (vchain_inject m1 m2 _ _ _ _ _ x x' x2 M X C) as (x2' & C2 & X').
    exists x2'. split; auto. apply vfast_block; auto.
    + rewrite <- (vi_status _ _ _ X). auto.
    + rewrite <- (vi_pc _ _ _ X). auto.
Qed.

Lemma vnorm_inject nw x1 x2: vunit_inject j x1 x2 -> vunit_inject j (vnorm nw x1) (vnorm nw x2).
Proof.
  intros X. destruct X. constructor; cbn; auto. apply nregs_inject; auto.
Qed.

Lemma vfast_inject m1 m2 x1 x1' x2:
  match_mem R w m1 m2 -> vunit_inject j x1 x2 -> vfast_of opts f0 m1 x1 x1' ->
  exists x2', vfast_of opts f0 m2 x2 x2' /\ vunit_inject j x1' x2'.
Proof.
  intros M X V. unfold vfast_of in *. destruct V as [x x' NB V | x x' B V];
  destruct (vfast_inject1 m1 m2 x x' x2 M X V) as (x2' & V2 & X').
  - exists x2'. split; auto. apply vfast_n_idle; auto. rewrite <- (vi_status _ _ _ X). auto.
  - eexists. split; [|apply vnorm_inject; exact X'].
    apply vfast_n_busy; auto. rewrite <- (vi_status _ _ _ X). auto.
Qed.

End INJECT.

Lemma xposted_inject j opts f x1 x2:
  vunit_inject j x1 x2 -> xposted opts f x1 = xposted opts f x2.
Proof. intros [XS XC XP XR XG]. unfold xposted. rewrite XS, XP. auto. Qed.

(** * Ranges *)

Lemma fast_bounds opts f0:
  o_memport opts = false -> o_fports opts = O ->
  stub_bounds_ok f0 = true -> fast_check opts f0 = true -> stub_bounds_ok (fast_fn f0) = true.
Proof.
  intros N1 N2 B C. generalize B. unfold stub_bounds_ok, stub_bounds_ok_with. intros B'.
  apply andb_prop in B'. destruct B' as [B1 _]. apply andb_true_intro. split; [exact B1|].
  apply Pos.leb_le. destruct (fast_states opts f0) ! (fn_entrypoint (fast_fn f0)) as [a|] eqn:A.
  - exact (proj1 (proj2 (fast_check_spec_n opts N1 N2 f0 C) _ a A)).
  - exfalso. eapply fast_entry_in_n; eauto.
Qed.

Lemma vchain_ranges opts f0 m fuel first env cd nb x x':
  o_memport opts = false -> o_fports opts = O ->
  stub_bounds_ok f0 = true -> fast_check opts f0 = true ->
  vchain opts (fast_fn f0) m fuel first env cd nb x x' -> vranges f0 x -> vranges f0 x'.
Proof.
  intros N1 N2 B C V. induction V; intros RG; auto.
  - exact (xtick_ranges opts (fast_fn f0) m x x' (fast_bounds opts f0 N1 N2 B C) H0 RG).
  - apply IHV. exact (xtick_ranges opts (fast_fn f0) m x x1 (fast_bounds opts f0 N1 N2 B C) H0 RG).
Qed.

Lemma vfast_ranges opts f0 m x x':
  o_memport opts = false -> o_fports opts = O ->
  stub_bounds_ok f0 = true -> fast_check opts f0 = true ->
  vfast_of opts f0 m x x' -> vranges f0 x -> vranges f0 x'.
Proof.
  intros N1 N2 B C V RG.
  assert (G: forall y, vfast opts (fast_fn f0) (fast_states opts f0) (block_fuel f0) m x y -> vranges f0 y).
  2: { destruct V as [x x' NB V | x x' BB V]; auto. exact (G x' V). }
  clear V x'. intros x' V. destruct V; auto.
  - exact (xtick_ranges opts (fast_fn f0) m x x' (fast_bounds opts f0 N1 N2 B C) H0 RG).
  - eapply vchain_ranges; eauto.
Qed.

(** * Layer 3: the Kôika circuits of fast designs simulate fast units *)

Lemma unit_enc_fast base f0 x st: unit_enc base f0 x st <-> unit_enc base (fast_fn f0) x st.
Proof. split; intros E; destruct E; constructor; auto. Qed.

Lemma vread_ret' x: vread x (kreg_index KRret) = vu_ret x.
Proof. reflexivity. Qed.

Lemma vread_pseudo' x r: vread x (kreg_index (KRpseudo r)) = (vu_regs x)#r.
Proof.
  unfold vread, kreg_index. repeat (destruct (zeq _ _); [lia|]). destruct (zlt _ _); [|lia].
  replace (16 + Zpos r - 16) with (Zpos r) by lia. reflexivity.
Qed.

Section KFAST.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Notation enc := (encodes (penc base)).
Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable designs: list (kdesign * function).

(** What the compiler guarantees about every fast design it emits. *)
Definition designs_ok_fast : Prop :=
  forall kd f, In (kd, f) designs ->
  kd = HWFast.transl_function opts (kd_name kd) f /\ stub_bounds_ok f = true /\ fast_check opts f = true.

Hypothesis OKF: designs_ok_fast.
Hypothesis WF: designs_wf designs.

Lemma kw_fast id f:
  kreg_width (HWFast.transl_function opts id f) = kreg_width (RTLtoKIR.transl_function id f).
Proof.
  change (kreg_width (HWFast.transl_function opts id f)) with (HWFast.W (fast_pcw opts f)).
  change (kreg_width (RTLtoKIR.transl_function id f)) with (HWFast.W (pc_width f)).
  rewrite fast_pcw_narrow by auto. reflexivity.
Qed.

Lemma kwrite_fast id f st idx z:
  kwrite (kreg_width (HWFast.transl_function opts id f)) st idx z =
  kwrite (kreg_width (RTLtoKIR.transl_function id f)) st idx z.
Proof.
  change (kreg_width (HWFast.transl_function opts id f)) with (HWFast.W (fast_pcw opts f)).
  change (kreg_width (RTLtoKIR.transl_function id f)) with (HWFast.W (pc_width f)).
  rewrite fast_pcw_narrow by auto. reflexivity.
Qed.

Lemma tick_sim_f se d q d' k:
  vtick_qf opts (units_of designs) se d q d' -> kdev_rel base designs d k ->
  exists k', ktick base designs se k q k' /\ kdev_rel base designs d' k'.
Proof.
  intros T R. inv T.
  destruct (units_of_dunit _ _ _ H0) as (kd & D).
  destruct (OKF kd f (dunit_of_in _ _ _ _ D)) as (KD & B & CK).
  assert (W := WF kd f (dunit_of_in _ _ _ _ D)).
  destruct (R u kd f D) as (e & st & KU & E & REL).
  assert (E': exists st' e', unit_enc base f x' st' /\ KoikaUnit.krel kd st' e' /\
                (realizes base m -> adapter_ok base m (adapter base m) -> existT _ kd e' = kcycu (adapter base m) (k u))).
  { destruct (classic (realizes base m /\ adapter_ok base m (adapter base m))) as [[REAL ADOK]|NREAL].
    - destruct (fast_design_vfast_n opts NOMEM NOFPU f CK base (kd_name kd) B
                  (KoikaUnit.with_ext (adapter base m) st) m (d u) x'
                  (unit_enc_ext _ _ _ _ _ (proj1 (unit_enc_fast _ _ _ _) E)) REAL ADOK H3) as (s & K & E2).
      exists s, (KoikaUnit.kcyc kd (adapter base m) e). split; [apply unit_enc_fast; auto|]. split.
      + eapply KoikaUnit.krel_cycle; [exact W | rewrite KD; exact K | reflexivity | apply krel_ext; exact REL].
      + intros _ _. rewrite KU. reflexivity.
    - assert (RNG: vranges f x') by (eapply vfast_ranges; eauto; eapply unit_enc_ranges; eauto).
      exists (canon base x'), (KoikaUnit.kenc kd (canon base x')). split; [apply canon_enc; auto|].
      split; [|intros X Y; exfalso; auto].
      apply KoikaUnit.krel_kenc. intros r. rewrite KD, kw_fast. exact (canon_range base (kd_name kd) f x' r RNG). }
  destruct E' as (st' & e' & E1 & K1 & K2).
  exists (kupd k u (existT _ kd e')). split.
  - econstructor; eauto. rewrite KU, <- (kready_iff _ _ _ _ _ _ E REL). auto.
  - eapply kdev_rel_upd; eauto.
Qed.

(** The table of stores of the design is the function's. *)
Lemma fast_stores_find f pc i:
  f.(fn_code)!pc = Some i ->
  match List.find (fun p => Z.eqb (Zpos (fst p)) (Zpos pc)) (fast_store_nodes opts f) with
  | Some (_, st) => Some st
  | None => None
  end = xinfo opts i.
Proof.
  intros C.
  set (g := fun l (p: positive * instruction) =>
              match xstore opts (snd p) with
              | Some (ch, _, _, src, s, _) => (fst p, (ch, src, s)) :: l
              | None => l
              end).
  assert (F: fast_store_nodes opts f = fold_left g (PTree.elements f.(fn_code)) nil).
  { unfold fast_store_nodes. rewrite PTree.fold_spec. reflexivity. }
  assert (G: forall l acc n st, In (n, st) (fold_left g l acc) ->
             In (n, st) acc \/ exists i, In (n, i) l /\
               xinfo opts i = Some st).
  { induction l as [|[n0 i0] l IH]; intros acc n st IN; cbn [fold_left] in IN; auto.
    destruct (IH _ _ _ IN) as [IN'|(j & J & X)]; [|right; exists j; split; auto; right; auto].
    unfold g in IN'. cbn [fst snd] in IN'.
    destruct (xstore opts i0) as [[[[[[ch a] args] src] s] ea]|] eqn:X; auto.
    destruct IN' as [E|IN']; auto. inv E. right. exists i0. unfold xinfo. rewrite X. split; [left; auto|auto]. }
  assert (KEEP: forall l acc p, In p acc -> In p (fold_left g l acc)).
  { induction l as [|p0 l IH]; intros acc p IN; cbn [fold_left]; auto.
    apply IH. unfold g. destruct (xstore opts (snd p0)) as [[[[[[? ?] ?] ?] ?] ?]|]; auto. right; auto. }
  assert (G2: forall l acc st, In (pc, i) l ->
             xinfo opts i = Some st ->
             In (pc, st) (fold_left g l acc)).
  { induction l as [|p0 l IH]; intros acc st IN X; [contradiction|]. cbn [fold_left].
    destruct IN as [->|IN]; [|apply IH; auto]. apply KEEP. unfold g. cbn [fst snd]. unfold xinfo in X.
    destruct (xstore opts i) as [[[[[[? ?] ?] ?] ?] ?]|]; [|discriminate]. inv X. left; auto. }
  rewrite F.
  destruct (List.find _ _) as [[n st]|] eqn:FD.
  - apply find_some in FD. destruct FD as [IN EQ]. cbn [fst] in EQ. apply Z.eqb_eq in EQ. inv EQ.
    destruct (G _ _ _ _ IN) as [XX|(j & J & X)]; [contradiction|]. apply PTree.elements_complete in J.
    assert (j = i) by congruence. subst j. symmetry. exact X.
  - destruct (xinfo opts i) as [st|] eqn:X; auto.
    exfalso.
    assert (I0: In (pc, st) (fold_left g (PTree.elements f.(fn_code)) nil))
      by (apply G2; [apply PTree.elements_correct; exact C | reflexivity]).
    pose proof (find_none _ _ FD _ I0) as N.
    cbn [fst] in N. rewrite Z.eqb_refl in N. discriminate.
Qed.

Lemma fast_stores_miss f pc:
  f.(fn_code)!pc = None ->
  List.find (fun p => Z.eqb (Zpos (fst p)) (Zpos pc)) (fast_store_nodes opts f) = None.
Proof.
  intros C. destruct (List.find _ _) as [[n st]|] eqn:FD; auto. exfalso.
  apply find_some in FD. destruct FD as [IN EQ]. cbn [fst] in EQ. apply Z.eqb_eq in EQ. inv EQ.
  unfold fast_store_nodes in IN. rewrite PTree.fold_spec in IN.
  assert (G: forall l acc, In (pc, st) (fold_left (fun l (p: positive * instruction) =>
              match xstore opts (snd p) with
              | Some (ch, _, _, src, s, _) => (fst p, (ch, src, s)) :: l
              | None => l
              end) l acc) -> In (pc, st) acc \/ exists i, In (pc, i) l).
  { induction l as [|[n0 i0] l IH]; intros acc I; cbn [fold_left fst snd] in I; auto.
    destruct (IH _ I) as [I'|(j & J)]; [|right; exists j; right; auto].
    destruct (xstore opts i0) as [[[[[[? ?] ?] ?] ?] ?]|]; auto.
    destruct I' as [E|I']; auto. inv E. right. exists i0. left; auto. }
  destruct (G _ _ IN) as [XX|(j & J)]; [contradiction|]. apply PTree.elements_complete in J. congruence.
Qed.

Lemma kposted_iff kd f x st e:
  kd = HWFast.transl_function opts (kd_name kd) f ->
  unit_enc base f x st -> KoikaUnit.krel kd st e ->
  kposted (existT _ kd e) = xposted opts f x.
Proof.
  intros KD E REL. unfold kposted, xposted, kgetu. cbn [projT1 projT2].
  rewrite (KoikaUnit.kget_ctl kd st e KRstatus REL eq_refl eq_refl).
  rewrite (KoikaUnit.kget_ctl kd st e KRpc REL eq_refl eq_refl).
  rewrite (ue_status _ _ _ _ E), (ue_pc _ _ _ _ E).
  replace (kd_stores kd) with (fast_store_nodes opts (fast_fn f)) by (rewrite KD; reflexivity).
  destruct (zeq (vu_status x) st_idle) as [->|N]; [|rewrite (proj2 (Z.eqb_neq _ _) N); auto].
  cbn [Z.eqb st_idle]. change (Z.eqb st_idle st_idle) with true. cbv iota.
  destruct (f.(fn_code)!(vu_pc x)) as [i|] eqn:C.
  - exact (fast_stores_find (fast_fn f) (vu_pc x) i C).
  - exact (f_equal (fun o: option (positive * (memory_chunk * positive * positive)) =>
                      match o with Some (_, st) => Some st | None => None end)
                   (fast_stores_miss (fast_fn f) (vu_pc x) C)).
Qed.

(** Resuming the unit after its store, on both sides. *)
Lemma resume_store kd f x st e s:
  kd = HWFast.transl_function opts (kd_name kd) f -> stub_bounds_ok f = true ->
  unit_enc base f x st -> KoikaUnit.krel kd st e -> Ple s (max_pc_function f) ->
  exists st',
    unit_enc base f (mkvunit (vu_status x) cmd_resume s (vu_ret x) (vu_regs x)) st' /\
    KoikaUnit.krel kd st' (KoikaUnit.kput kd (KoikaUnit.kput kd e (kreg_index KRpc) (Zpos s))
                                          (kreg_index KRcmd) cmd_resume).
Proof.
  intros KD B E REL SM.
  assert (PCB: Zpos s < two_p 62).
  { generalize (bounds_max f B). unfold Ple in SM. lia. }
  assert (US: Int64.unsigned (Int64.repr (Zpos s)) = Zpos s).
  { apply Int64.unsigned_repr. change Int64.max_unsigned with 18446744073709551615.
    change (two_p 62) with 4611686018427387904 in PCB. lia. }
  assert (W1: vwrite f x (kreg_index KRpc) (Vlong (Int64.repr (Zpos s))) =
              Some (mkvunit (vu_status x) (vu_cmd x) s (vu_ret x) (vu_regs x))).
  { pose proof (vwrite_pc f x (Int64.repr (Zpos s))) as V. rewrite US in V. cbn [Z.to_pos] in V.
    apply V. unfold Ple in SM. lia. }
  assert (W2: vwrite f (mkvunit (vu_status x) (vu_cmd x) s (vu_ret x) (vu_regs x)) (kreg_index KRcmd)
                     (Vlong (Int64.repr cmd_resume)) =
              Some (mkvunit (vu_status x) cmd_resume s (vu_ret x) (vu_regs x))).
  { pose proof (vwrite_cmd f (mkvunit (vu_status x) (vu_cmd x) s (vu_ret x) (vu_regs x)) (Int64.repr cmd_resume)) as V.
    change (Int64.unsigned (Int64.repr cmd_resume)) with cmd_resume in V. apply V. unfold cmd_resume. lia. }
  eexists. split.
  - eapply (kwrite_correct base (kd_name kd) f); [exact B | | exact W2 | reflexivity].
    eapply (kwrite_correct base (kd_name kd) f); [exact B | exact E | exact W1 |].
    cbn. symmetry. exact US.
  - rewrite <- !(kwrite_fast (kd_name kd) f). rewrite <- KD.
    apply KoikaUnit.krel_put. apply KoikaUnit.krel_put. exact REL.
Qed.

Lemma answer_sim_f ty se d q r d' k:
  vanswer_f opts (units_of designs) ty se d q r d' -> kdev_rel base designs d k ->
  exists k', kanswer base designs se k q r k' /\ kdev_rel base designs d' k'.
Proof.
  intros A R. inv A.
  - destruct (units_of_dunit _ _ _ H0) as (kd & D).
    destruct (OKF kd f (dunit_of_in _ _ _ _ D)) as (KD & B & _).
    destruct (R u kd f D) as (e & st & KU & E & REL).
    exists k. split; auto. eapply kanswer_read; eauto.
    + intros I. match goal with R0: _ = _ -> vready _ /\ _ |- _ => destruct (R0 I) as (RD & XP) end.
      rewrite KU. split; [rewrite <- (kready_iff _ _ _ _ _ _ E REL); auto|].
      etransitivity; [exact (kposted_iff kd f _ st e KD E REL)|]. auto.
    + intros z G. rewrite KU in G. unfold kgetu in G. cbn [projT1 projT2] in G.
      rewrite (KoikaUnit.krel_get kd st e _ z REL G). eapply kread_correct; eauto.
  - (* the adapter performs the unit's store *)
    destruct (units_of_dunit _ _ _ H0) as (kd & D).
    destruct (OKF kd f (dunit_of_in _ _ _ _ D)) as (KD & B & _).
    destruct (R u kd f D) as (e & st & KU & E & REL).
    match goal with X: xposted _ _ _ = Some _ |- _ => rename X into XP end.
    assert (SX: vu_status (d u) = st_idle /\ Ple s (max_pc_function f)).
    { revert XP. unfold xposted. destruct (zeq (vu_status (d u)) st_idle) as [Z0|]; [|discriminate].
      destruct (f.(fn_code)!(vu_pc (d u))) as [i0|] eqn:C; [|discriminate].
      unfold xinfo. destruct (xstore opts i0) as [[[[[[ch0 a] args] src0] s0] ea]|] eqn:X; [|discriminate].
      intros E1; inv E1. split; auto. destruct (xstore_inv _ _ _ _ _ _ _ _ X) as (-> & _).
      eapply bounds_succ; eauto. cbn; auto. }
    destruct SX as [SX SM].
    destruct (resume_store kd f (d u) st e s KD B E REL SM) as (st' & E' & REL').
    assert (RDX: forall idx z, kgetu (k u) idx = Some z -> encodes (penc base) (vread (d u) idx) z).
    { intros idx z G. rewrite KU in G. unfold kgetu in G. cbn [projT1 projT2] in G.
      rewrite (KoikaUnit.krel_get kd st e _ z REL G). eapply kread_correct; eauto. }
    eexists. split.
    + eapply kanswer_store with (ch := ch) (src := src) (s := s) (va := vu_ret (d u)) (vd := (vu_regs (d u))#src);
        [eassumption | eassumption | eassumption | | | | | | eassumption].
      * rewrite KU, <- (kready_iff _ _ _ _ _ _ E REL). auto.
      * rewrite KU. etransitivity; [exact (kposted_iff kd f _ st e KD E REL)|]. auto.
      * intros z G. match goal with I: Int.unsigned _ = _ |- _ => rewrite I end. apply RDX. exact G.
      * intros z G. apply RDX in G. rewrite vread_ret' in G. exact G.
      * intros z G. apply RDX in G. rewrite vread_pseudo' in G. exact G.
    + rewrite KU. unfold kputu. cbn [projT1 projT2]. rewrite SX in E'.
      eapply kdev_rel_upd; eauto.
  - destruct (units_of_dunit _ _ _ H0) as (kd & D).
    destruct (OKF kd f (dunit_of_in _ _ _ _ D)) as (KD & B & _).
    destruct (R u kd f D) as (e & st & KU & E & REL).
    eexists. split.
    + econstructor; eauto. apply (bits_of_enc base).
    + rewrite KU. unfold kputu. cbn [projT1 projT2].
      apply kdev_rel_upd with (f := f) (st := kwrite (kreg_width kd) st (Int.unsigned i) (bits_of base v)); auto.
      * rewrite KD, kwrite_fast. eapply kwrite_correct; eauto. apply bits_of_enc.
      * apply KoikaUnit.krel_put. auto.
Qed.

End KFAST.

(** * The lifting to the assembly program next to the circuits *)

Section DEVICE.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable designs: list (kdesign * RTL.function).
Hypothesis OKF: designs_ok_fast opts designs.
Hypothesis WF: designs_wf designs.

Let Hu := units_of designs.

Notation drel := (UrsaKAsmProof.drel base designs).
Let tick_sim_f := tick_sim_f base opts NOMEM NOFPU designs OKF WF.
Let answer_sim_f := answer_sim_f base opts NOMEM NOFPU designs OKF.

Lemma dev_tick_f wa se1 se2 q1 q2 d d' k:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) ->
  vtick_qf opts Hu se1 d q1 d' -> drel (wj wa) d k ->
  exists k', ktick_asm base designs se2 k q2 k' /\ drel (wj wa) d' k'.
Proof.
  intros SE Q SIG T (d2 & DI & KR). inv T.
  match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
    rename S into S1; rename kk into k0 end.
  edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|].
  cbn [cq_args cq_sg cq_mem] in ARGS, MI.
  assert (ESG: sg = mmio_read_sig k0) by (exact (SIG k0 _ eq_refl S1)). subst sg.
  apply inject_list_ints2 in ARGS.
  edestruct (vfast_inject injp (injpw (wj wa) _ _ MI) opts f) as (x2' & VT2 & X');
    [constructor | exact (DI u) | eassumption |].
  edestruct (tick_sim_f se2 d2
               (cq (Vptr b2 Ptrofs.zero) (mmio_read_sig k0) (Vint u :: Vint i :: nil) m2)
               (vupd d2 u x2') k) as (k' & KT & KR').
  { econstructor; eauto. rewrite <- (vready_inject _ _ _ (DI u)). auto. }
  { exact KR. }
  exists k'. split.
  - econstructor; eauto. unfold cview. rewrite ARGS. exact KT.
  - exists (vupd d2 u x2'). split; auto. apply vunit_inject_upd; auto.
Qed.

Lemma dev_answer_f wa se1 se2 q1 q2 r1 d d' k:
  GS.match_senv cc_compcert wa se1 se2 ->
  GS.match_query cc_compcert wa q1 q2 ->
  (forall kk b, cq_vf q1 = Vptr b Ptrofs.zero ->
     (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q1 = mmio_read_sig kk) /\
     (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q1 = mmio_write_sig kk)) ->
  vanswer_f opts Hu true se1 d q1 r1 d' -> drel (wj wa) d k ->
  exists r2 k' gw', kanswer_asm base designs se2 k q2 r2 k' /\ get wa o-> gw' /\ get wa *-> gw' /\
           drel (gw_j gw') d' k' /\ GS.match_reply cc_compcert (set wa gw') r1 r2.
Proof.
  intros SE Q SIG A (d2 & DI & KR).
  inv A.
  - match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    edestruct (answer_sim_f false se2 d2
                 (cq (Vptr b2 Ptrofs.zero) (mmio_read_sig k0) (Vint u :: Vint i :: nil) m2)
                 (cr (vread (d2 u) (Int.unsigned i)) m2) d2 k) as (k' & KA & KR').
    { eapply vanswer_f_read; eauto; [|discriminate].
      intros I. match goal with R0: _ = _ -> vready _ /\ _ |- _ => destruct (R0 I) as (RD & XP) end.
      split; [rewrite <- (vready_inject _ _ _ (DI u)); auto|].
      rewrite <- (xposted_inject _ _ _ _ _ (DI u)). auto. }
    { exact KR. }
    exists (asm_ret (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i)) rs2, m2), k', (get wa).
    split; [|split; [|split; [|split]]].
    + eapply kanswer_asm_read; eauto. unfold cview. rewrite ARGS. exact KA.
    + apply gw_acce_refl.
    + reflexivity.
    + exists d2; auto.
    + rewrite set_get. apply REP; auto. exact (vread_inject injp (injpw (wj wa) _ _ MI) _ _ _ (DI u)).
  - (* a store by the adapter *)
    match goal with S: Genv.find_symbol se1 (mmio_read_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    match goal with X: Mem.storev _ _ _ _ = Some _ |- _ => rename X into ST end.
    match goal with X: xposted _ _ _ = Some _ |- _ => rename X into XP end.
    pose proof Q as Q'.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & EQ2 & PC2 & S2 & ARGS & MI & _); eauto; [reflexivity|]. rewrite EQ2 in Q' |- *.
    edestruct (cc_compcert_store wa se1 se2 _ rs2 m2 _ _ ch (vu_ret (d u)) (vu_ret (d2 u))
                 (vu_regs (d u))#src (vu_regs (d2 u))#src m' SE Q' eq_refl S1 ST
                 (vi_ret _ _ _ (DI u)) (vi_regs _ _ _ (DI u) src))
      as (m2' & gw' & ST2 & AE & AI & WJ & REP).
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_read_sig k0) by (exact (proj1 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints2 in ARGS.
    edestruct (answer_sim_f false se2 d2
                 (cq (Vptr b2 Ptrofs.zero) (mmio_read_sig k0) (Vint u :: Vint i :: nil) m2)
                 (cr (vread (d2 u) (Int.unsigned i)) m2')
                 (vupd d2 u (mkvunit st_idle cmd_resume s (vu_ret (d2 u)) (vu_regs (d2 u)))) k) as (k' & KA & KR').
    { eapply vanswer_f_store with (ch := ch) (src := src); eauto; [|discriminate|].
      - rewrite <- (vready_inject _ _ _ (DI u)). auto.
      - rewrite <- (xposted_inject _ _ _ _ _ (DI u)). auto. }
    { exact KR. }
    exists (asm_ret (mmio_read_sig k0) (vread (d2 u) (Int.unsigned i)) rs2, m2'), k', gw'.
    split; [|split; [|split; [|split]]]; auto.
    + eapply kanswer_asm_read; eauto. unfold cview. rewrite ARGS. exact KA.
    + rewrite WJ. eexists; split; [|exact KR']. apply vunit_inject_upd; auto.
      destruct (DI u). constructor; cbn; auto.
    + apply REP; auto. exact (vread_inject injp (injpw (wj wa) _ _ MI) _ _ _ (DI u)).
  - match goal with S: Genv.find_symbol se1 (mmio_write_ident ?kk) = Some ?b |- _ =>
      rename S into S1; rename kk into k0 end.
    edestruct cc_compcert_call as (b2 & rs2 & m2 & -> & PC2 & S2 & ARGS & MI & REP); eauto; [reflexivity|].
    cbn [cq_args cq_sg cq_mem] in ARGS, MI, REP.
    assert (ESG: sg = mmio_write_sig k0) by (exact (proj2 (SIG k0 _ eq_refl) S1)). subst sg.
    apply inject_list_ints3 in ARGS. destruct ARGS as (v2 & ARGS & V).
    edestruct (vwrite_inject injp (injpw (wj wa) _ _ MI) f) as (x2' & VW2 & X');
      [exact (DI u) | exact V | eassumption |].
    edestruct (answer_sim_f false se2 d2
                 (cq (Vptr b2 Ptrofs.zero) (mmio_write_sig k0) (Vint u :: Vint i :: v2 :: nil) m2)
                 (cr Vundef m2) (vupd d2 u x2') k) as (k' & KA & KR').
    { eapply vanswer_f_write; eauto. }
    { exact KR. }
    exists (asm_ret (mmio_write_sig k0) Vundef rs2, m2), k', (get wa).
    split; [|split; [|split; [|split]]].
    + eapply kanswer_asm_write; eauto. unfold cview. rewrite ARGS. exact KA.
    + apply gw_acce_refl.
    + reflexivity.
    + exists (vupd d2 u x2'). split; auto. apply vunit_inject_upd; auto.
    + rewrite set_get. apply REP; constructor.
Qed.

End DEVICE.

Section LIFT.

Context {AD: Adapter}.

Variable base: Values.block -> Z.
Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable designs: list (kdesign * RTL.function).
Hypothesis OKF: designs_ok_fast opts designs.
Hypothesis WF: designs_wf designs.

Variable L1: semantics li_c li_c.
Variable L2: semantics Asm.li_asm Asm.li_asm.

Hypothesis ext_nostep: forall se s q t s',
  at_external (L1 se) s q -> Step (L1 se) s t s' -> False.
Hypothesis ext_det: forall se s q q',
  at_external (L1 se) s q -> at_external (L1 se) s q' -> q = q'.
Hypothesis ext_nofinal: forall se s q r,
  at_external (L1 se) s q -> final_state (L1 se) s r -> False.
Hypothesis ext_mmio_sig: forall se s q kk b,
  designs <> nil -> Genv.valid_for (skel L1) se ->
  at_external (L1 se) s q -> cq_vf q = Vptr b Ptrofs.zero ->
  (Genv.find_symbol se (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
  (Genv.find_symbol se (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk).

Let dev_tick_f := dev_tick_f base opts NOMEM NOFPU designs OKF WF.
Let dev_answer_f := dev_answer_f base opts NOMEM NOFPU designs OKF.

Theorem kasm_fsim_fast:
  GS.forward_simulation cc_compcert L1 L2 ->
  GS.forward_simulation (cc_compcert_k base designs)
    (vproduct_f opts (units_of designs) L1) (kproduct_asm base designs L2).
Proof.
  intros [FS]. destruct FS as [ind ord ms SK LTS WFo]. constructor.
  set (PM := fun se1 se2 wb gw (i: ind) (p1: pstate vdev L1) (p2: kstate L2) =>
    let (s1, d) := p1 in let (s2, k) := p2 in
    (exists gw', gw *-> gw' /\ ms se1 se2 wb gw' i s1 s2 /\ drel base designs (gw_j gw') d k)
    \/ (exists wa q1 q2, gw *-> get wa /\ at_external (L1 se1) s1 q1 /\ mmio_query se1 q1 /\
          at_external (L2 se2) s2 q2 /\ GS.match_query cc_compcert wa q1 q2 /\
          GS.match_senv cc_compcert wa se1 se2 /\ drel base designs (wj wa) d k /\
          forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply cc_compcert (set wa gw2) r1 r2 ->
          after_external (L1 se1) s1 r1 s1' ->
          exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2')).
  apply GS.Forward_simulation with (fsim_order := ord) (fsim_match_states := PM); auto.
  intros se1 se2 wb Hse VF. specialize (LTS se1 se2 wb Hse VF) as FP.
  (* the external calls of the source, as seen through the back end *)
  assert (EXT: forall gw i s1 s2 q1, ms se1 se2 wb gw i s1 s2 -> at_external (L1 se1) s1 q1 ->
            exists wa q2, at_external (L2 se2) s2 q2 /\ gw *-> get wa /\
            GS.match_query cc_compcert wa q1 q2 /\ GS.match_senv cc_compcert wa se1 se2 /\
            forall gw2 r1 r2 s1', get wa o-> gw2 -> GS.match_reply cc_compcert (set wa gw2) r1 r2 ->
            after_external (L1 se1) s1 r1 s1' ->
            exists i' s2', after_external (L2 se2) s2 r2 s2' /\ ms se1 se2 wb gw2 i' s1' s2').
  { intros gw i s1 s2 q1 M AT.
    destruct (GS.fsim_match_external FP gw i s1 s2 q1 M AT)
      as (wa & q2 & AT2 & ACC & MQ & MS & CONT).
    exists wa, q2. repeat (split; auto).
    intros gw2 r1 r2 s1' ACE MR AFT. eapply CONT; eauto. }
  constructor.
  - (* valid queries *)
    intros [q1 d] [q2 k] [Hq _]. cbn. eapply GS.fsim_match_valid_query; eauto.
  - (* initial states *)
    intros [q1 d] [q2 k] [s1 d'] [Hq R] INIT Hse'. inv INIT.
    edestruct (GS.fsim_match_initial_states FP) as (i & s2 & INIT2 & M); eauto.
    exists i, (s2, k). split.
    + constructor; auto.
    + left. exists (get wb). split; [reflexivity|]. split; auto.
  - (* final states *)
    intros gw i [s1 d] [s2 k] r1 M F. inv F.
    destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
    + edestruct (GS.fsim_match_final_states FP) as (r2 & gw'' & F2 & A1 & A2 & MR); eauto.
      exists (r2, k), gw''. split; [constructor; auto|]. split; auto. split; [etransitivity; eauto|].
      split; [exact MR|]. cbn [snd]. rewrite wj_set.
      eapply drel_incr; [eapply gw_acci_incr; eauto | exact R].
    + exfalso. eauto.
  - (* external calls *)
    intros gw i [s1 d] [s2 k] qd M X. inv X.
    destruct M as [(gw' & ACC & M & R) | (wa & q1' & q2 & _ & AT & MM & _)].
    + match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        rename A into AT; rename N into NM; rename q into q1 end.
      destruct (GS.fsim_match_external FP gw' i s1 s2 q1 M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
      exists wa, (q2, k). split.
      { constructor; auto. intros MM2. apply NM. eapply cc_compcert_mmio_reflect; eauto. }
      split; [etransitivity; eauto|]. split.
      { split; [exact MQ|]. eapply drel_incr; [eapply gw_acci_incr; eauto | exact R]. }
      split; auto.
      intros [r1 d'] [r2 k'] [s1' d''] gw'' ACC' [MR R'] AFT. inv AFT.
      match goal with A: after_external _ s1 r1 s1' |- _ => rename A into AFT end.
      edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
      exists i', (s2', k'). split; [constructor; auto|].
      left. exists gw''. split; [reflexivity|]. split; auto.
      cbn [snd] in R'. rewrite wj_set in R'. exact R'.
    + exfalso. match goal with A: at_external _ _ ?q, N: ~ mmio_query _ ?q |- _ =>
        assert (q = q1') by eauto; subst; auto end.
  - (* steps *)
    intros [s1 d] t [s1' d'] STEP gw i [s2 k] M. inv STEP.
    + (* a step of the program *)
      match goal with A: Step _ s1 t s1' |- _ => rename A into ST end.
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & _ & AT & _)].
      * edestruct (GS.fsim_simulation FP) as (i' & s2' & STEPS & M'); eauto.
        exists i', (s2', k). split.
        { destruct STEPS as [P | [S O]].
          - left. apply kproduct_plus; auto.
          - right. split; auto. apply kproduct_star; auto. }
        left. exists gw'. auto.
      * exfalso. eauto.
    + (* a clock cycle of a unit *)
      match goal with A: at_external _ s1' ?q, T: vtick_qf _ _ _ _ ?q _ |- _ =>
        rename A into AT; rename T into TK; rename q into q end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk).
      { intros kk b E S. inv TK. exact (proj1 (ext_mmio_sig se1 s1' _ kk b (units_of_nonnil designs _ _ ltac:(eassumption)) VF AT E) S). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1' s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (dev_tick_f wa se1 se2 q q2 d d' k) as (k' & KT & R'); eauto.
        { eapply drel_incr; [eapply gw_acci_incr; eauto | exact R]. }
        exists i, (s2, k'). split.
        { left. apply plus_one. cbn. eapply kstep_tick; eauto. }
        right. exists wa, q, q2. split; [etransitivity; eauto|]. auto 10.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_tick_f wa se1 se2 q q2 d d' k) as (k' & KT & R'); eauto.
        exists i, (s2, k'). split.
        { left. apply plus_one. cbn. eapply kstep_tick; eauto. }
        right. exists wa, q, q2. auto 10.
    + (* an access to a unit's registers *)
      match goal with A: at_external _ s1 ?q, T: vanswer_f _ _ _ _ _ ?q ?r _,
                      F: after_external _ s1 ?r s1' |- _ =>
        rename A into AT; rename T into AN; rename F into AFT; rename q into q; rename r into r1 end.
      assert (SIG: forall kk b, cq_vf q = Vptr b Ptrofs.zero ->
                (Genv.find_symbol se1 (mmio_read_ident kk) = Some b -> cq_sg q = mmio_read_sig kk) /\
                (Genv.find_symbol se1 (mmio_write_ident kk) = Some b -> cq_sg q = mmio_write_sig kk)).
      { intros kk b E. assert (NN: designs <> nil) by (inv AN; eapply units_of_nonnil; eauto).
        exact (ext_mmio_sig se1 s1 q kk b NN VF AT E). }
      destruct M as [(gw' & ACC & M & R) | (wa & q1 & q2 & ACC & AT1 & MM & AT2 & MQ & MS & R & CONT)].
      * destruct (EXT gw' i s1 s2 q M AT) as (wa & q2 & AT2 & ACC2 & MQ & MS & CONT).
        edestruct (dev_answer_f wa se1 se2 q q2 r1 d d' k) as (r2 & k' & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        { eapply drel_incr; [eapply gw_acci_incr; eauto | exact R]. }
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k'). split.
        { left. apply plus_one. cbn. eapply kstep_mmio; eauto. }
        left. exists gw2. split; [etransitivity; [exact ACC|]; etransitivity; [exact ACC2|exact AI2]|]. split; auto.
      * assert (q1 = q) by eauto. subst q1.
        edestruct (dev_answer_f wa se1 se2 q q2 r1 d d' k) as (r2 & k' & gw2 & KA & AE2 & AI2 & R' & MR); eauto.
        edestruct CONT as (i' & s2' & AFT2 & M'); eauto.
        exists i', (s2', k'). split.
        { left. apply plus_one. cbn. eapply kstep_mmio; eauto. }
        left. exists gw2. split; [etransitivity; [exact ACC|exact AI2]|]. auto.
Qed.

End LIFT.

(** * Every fast design the compiler emits passes the checks *)

Lemma transl_stub_pro_bounds id f kd pro stub:
  transl_stub_pro id f kd pro = OK stub -> stub_bounds_ok f = true /\ kd_wf kd = true.
Proof.
  unfold transl_stub_pro. destruct (stub_bounds_ok f); [|discriminate].
  destruct (kd_wf kd); [auto|discriminate].
Qed.

Lemma split_def_fast_designs opts d d' ds kd f:
  split_def_fast opts d = OK (d', ds) -> In (kd, f) ds ->
  (kd = HWFast.transl_function opts (kd_name kd) f /\ stub_bounds_ok f = true /\ fast_check opts f = true)
  /\ kd_wf kd = true.
Proof.
  destruct d as [id gd]. unfold split_def_fast.
  destruct gd as [fd0|v]; [destruct fd0 as [fd|ef]|].
  2, 3: intros S IN; injection S; intros E1 E2; subst ds; contradiction.
  destruct (is_hardware_function id).
  2: intros S IN; injection S; intros E1 E2; subst ds; contradiction.
  destruct (fast_check opts fd) eqn:CK.
  2: intros S; discriminate.
  change (negb true) with false. cbv iota.
  destruct (transl_stub_pro id fd (HWFast.transl_function opts id fd) (fst (prologue_of fd))) as [stub|msg] eqn:TS.
  2: intros S; discriminate.
  intros S IN. injection S; intros E1 E2; subst ds.
  destruct IN as [E|F]; [|contradiction]. injection E; intros E3 E4; subst kd f.
  apply transl_stub_pro_bounds in TS. destruct TS as [B W]. auto.
Qed.

Theorem ursa_split_fast_designs opts p tp designs:
  ursa_split_fast opts p = OK (tp, designs) -> designs_ok_fast opts designs /\ designs_wf designs.
Proof.
  unfold ursa_split_fast. intros H.
  destruct (mmap (split_def_fast opts) (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  apply mmap_inversion in M.
  assert (D: designs = List.concat (List.map snd l)).
  { destruct (List.concat (List.map snd l)).
    - injection H; intros E1 E2; auto.
    - destruct (negb (mmio_decls_ok p)); [discriminate|].
      destruct (negb (uids_distinct _)); [discriminate|]. injection H; intros E1 E2; auto. }
  subst designs. clear H.
  assert (ALL: forall kd f, In (kd, f) (List.concat (List.map snd l)) ->
            (kd = HWFast.transl_function opts (kd_name kd) f /\ stub_bounds_ok f = true /\ fast_check opts f = true)
            /\ kd_wf kd = true).
  { intros kd f IN.
    apply in_concat in IN. destruct IN as (ds & IN1 & IN2).
    apply list_in_map_inv in IN1. destruct IN1 as ([d' ds'] & E & IN1). cbn in E; subst ds'.
    induction M as [|d0 b0 l1 l2 S0 M IH].
    - contradiction.
    - destruct IN1 as [E|IN1]; auto. first [rewrite <- E in S0 | rewrite E in S0]; eapply split_def_fast_designs; eauto. }
  split; intros kd f IN; apply (ALL kd f IN).
Qed.
