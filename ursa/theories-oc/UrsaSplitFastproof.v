(** * Correctness of the split with fast units ([ursa_split_fast])

    For an RTL program [p] that [ursa_split_fast] turns into [tp]
    (hardware functions replaced by their prologue stubs,
    [HWStub.transl_stub_pro]), the open semantics of [p] is simulated by
    the device product of [tp] with the fast value-level units
    ([UrsaFastLift.vproduct_f]: one clock cycle of a busy unit runs the
    whole chain of a block, [HWFastproof.vfast]):

<<
    forward_simulation cc_ready cc_ready
      (restrict (reserve_mmio (RTL.semantics p)) wt_c wt_c (pt_inv p))
      (vproduct_f opts (units_of designs) (RTL.semantics tp))
>>

    in the configuration of the reference model HWFast0 (no memory
    ports, FPU ports or narrowing; see HWFast0proof).

    This is the analogue of UrsaSplitproof for fast units, and it reuses
    its stub-execution lemmas (copied: they are stated for the device
    product of one-step units).  The new part is the simulation of
    blocks.  The unit *lags*: while the source runs the instructions of a
    block one at a time, the unit stays at the block's head [h] (or has
    been told to start or resume there), and the source's progress since
    [h] is a ghost prefix of the block's chain ([HWFastproof.vprefix]) in
    the current memory: the source steps inside the block are matched by
    no target step, with the remaining chain fuel as the decreasing
    measure.  When the source executes the step that ends the chain, the
    unit makes the whole block in one clock cycle (a status read of the
    stub), which ends at an exit of the block: a head (HWFast.fast_check),
    a call to the CPU, or the return.  When the chain stops before the
    source's node (out of depth budget), the unit first runs the block up
    to there, which is a head, and the source's step starts the next one.

    Before the unit starts, the stub runs the function's prologue (the
    [Oleal] instructions at its entry) in lock step with the source, and
    sends the prologue's registers with the others. *)

Require Import Coqlib Maps Errors AST Integers Floats Values Memory Events Globalenvs.
Require Import Op Registers RTL RTLtyping Liveness.
Require Import KIR RTLtoKIR HWStub UrsaStubspec UrsaStubspecPro UrsaCompiler.
Require Import LanguageInterface Smallstep UrsaGenv UrsaDevice UrsaPoll Invariant UrsaTyping.
Require Import UrsaSplitproof.
Require Import HWFast HWFast0 HWFast0proof HWFastproof HWNarrowproof UrsaAdapter UrsaXtick UrsaFastLift.

(** ** The operations of the unit do not depend on the program *)

(** The fast units next to a program that waits in polling loops. *)
Definition vproduct_fp (opts: options) (H: int -> option function) (tp: RTL.program) :=
  gproduct vdev (vtick_qf opts H) (vanswer_f opts H true) (RTL.semantics tp)
           (fun se s => polling (Genv.globalenv se tp) s).

Lemma opx_indep opts op args e:
  tr_opx opts op args = Some e ->
  forall (ge1: Genv.symtbl) sp1 vl m,
  eval_operation ge1 sp1 op vl m = eval_operation native_ge Vundef op vl m.
Proof.
  unfold tr_opx. intros H. destruct (tr_operation op args) eqn:T.
  - intros. clear H. destruct op; try reflexivity; cbn in T; try discriminate;
    destruct a; try reflexivity; discriminate.
  - destruct (o_ext opts); [|discriminate].
    intros. destruct op; try reflexivity; cbn in H; discriminate.
Qed.

Lemma storex_indep opts i ch a args src s ea:
  xstore opts i = Some (ch, a, args, src, s, ea) ->
  forall (ge1: Genv.symtbl) sp1 vl,
  eval_addressing ge1 sp1 a vl = eval_addressing native_ge Vundef a vl.
Proof.
  intros X. destruct (xstore_inv _ _ _ _ _ _ _ _ X) as (_ & H & _). intros.
  destruct a; try reflexivity; discriminate.
Qed.

Lemma loadx_indep opts ch a args e:
  tr_loadx opts ch a args = Some e ->
  forall (ge1: Genv.symtbl) sp1 vl,
  eval_addressing ge1 sp1 a vl = eval_addressing native_ge Vundef a vl.
Proof.
  unfold tr_loadx. destruct (o_ext opts); [|discriminate]. intros H. intros.
  destruct a; try reflexivity; discriminate.
Qed.

(** ** Exits of chains, at the value level *)

Section EXITS.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Variable f: function.
Variable pcw: nat.

Definition cexits (fuel: nat) (first: bool) (env: PTree.t kexpr) (cd nb: nat) (n: node) : list node :=
  snd (chain0 opts f pcw fuel first env cd nb false n).

Lemma fits_first cd n env e w: fitx opts f true cd n env e w = true.
Proof. reflexivity. Qed.

Lemma ckind_code fuel first env cd nb n:
  ckind opts f fuel first env cd nb n <> KStop ->
  exists fuel' i, fuel = S fuel' /\ f.(fn_code)!n = Some i.
Proof.
  unfold ckind. destruct fuel as [|fuel]; [congruence|].
  destruct (f.(fn_code)!n) as [i|]; [|congruence]. intros _. eauto.
Qed.

Lemma ckind_stop_exit fuel first env cd nb n:
  ckind opts f fuel first env cd nb n = KStop -> In n (cexits fuel first env cd nb n).
Proof.
  unfold ckind, cexits. destruct fuel as [|fuel]; cbn [chain0]; [intros; cbn; auto|].
  destruct (f.(fn_code)!n) as [i|]; [|intros; cbn; auto].
  destruct (fast_upcall0 opts i); [discriminate|].
  destruct i; intros K; try discriminate; cbn; rewrite ?(mem_addr_none opts NOMEM); cbn; auto.
  - destruct (tr_opx opts o l); [|cbn; auto].
    destruct (fitx opts f first cd _ _ _ _); [discriminate|cbn; auto].
  - destruct (tr_loadx opts m a l); [|cbn; auto].
    destruct (fitx opts f first cd _ _ _ _); [discriminate|cbn; auto].
  - destruct (tr_condition c l); [|cbn; auto].
    destruct (fitx opts f first cd _ _ _ _); cbn [negb]; [|cbn; auto].
    destruct nb; discriminate.
Qed.

Lemma ckind_next_fuel fuel first env cd nb n fuel' env' cd' nb':
  ckind opts f fuel first env cd nb n = KNext fuel' env' cd' nb' -> fuel = S fuel'.
Proof.
  unfold ckind. destruct fuel as [|fuel]; [discriminate|].
  destruct (f.(fn_code)!n) as [i|]; [|discriminate].
  destruct (fast_upcall0 opts i); [discriminate|].
  destruct i; try discriminate.
  - intros E; inv E; auto.
  - destruct (tr_opx opts o l); [|discriminate]. destruct (fitx _ _ _ _ _ _ _ _); [|discriminate]. intros E; inv E; auto.
  - destruct (tr_loadx opts m a l); [|discriminate]. destruct (fitx _ _ _ _ _ _ _ _); [|discriminate]. intros E; inv E; auto.
  - destruct (tr_condition c l); [|discriminate]. destruct (fitx _ _ _ _ _ _ _ _); [|discriminate].
    destruct nb; [discriminate|]. intros E; inv E; auto.
Qed.

(** What the step of a busy unit at [n] does, by the kind of [n] in the
    chain. *)
Lemma ckind_step fuel first env cd nb x m x':
  vu_status x = st_busy -> xtick opts f m x x' ->
  match ckind opts f fuel first env cd nb (vu_pc x) with
  | KStop => True
  | KEnd => vu_status x' = st_busy -> In (vu_pc x') (cexits fuel first env cd nb (vu_pc x))
  | KNext fuel' env' cd' nb' =>
      vu_status x' = st_busy /\ vu_cmd x' = vu_cmd x /\ vu_ret x' = vu_ret x /\
      List.incl (cexits fuel' false env' cd' nb' (vu_pc x')) (cexits fuel first env cd nb (vu_pc x))
  end.
Proof.
  intros B T. destruct (xtick_busy opts f m x x' B T) as (i & C & S).
  unfold ckind, cexits. destruct fuel as [|fuel]; [exact I|]. cbn [chain0]. rewrite C.
  rewrite (fast_upcall_nomem opts i NOMEM). unfold vstep_instr in S.
  destruct (xneeds opts i) eqn:U.
  - destruct (xstore opts i) as [[[[[[ch a] args] src] s] ea]|].
    + destruct S as (va & _ & ->). cbn. intros E. unfold st_idle, st_busy in E. discriminate.
    + subst x'. cbn. intros E. unfold st_upcall, st_busy in E. discriminate.
  - destruct i; try contradiction; cbn in U.
    + subst x'. cbn. split; auto. split; auto. split; auto. apply List.incl_refl.
    + destruct S as (e & v & TR & EV & ->). rewrite TR.
      destruct (fitx opts f first cd _ _ _ _); [|exact I]. cbn. split; auto. split; auto. split; auto. apply List.incl_refl.
    + destruct S as (e & va & v & TR & EA & LD & ->). rewrite TR.
      destruct (fitx opts f first cd _ _ _ _); [|exact I]. cbn. split; auto. split; auto. split; auto. apply List.incl_refl.
    + destruct S as (e & b & TR & EV & ->). rewrite TR.
      destruct (fitx opts f first cd _ _ _ _); cbn [negb]; [|exact I].
      destruct nb as [|nb].
      * cbn. intros _. destruct b; auto.
      * destruct (chain0 opts f pcw fuel false env _ nb false n) as [a1 x1] eqn:E1.
        destruct (chain0 opts f pcw fuel false env _ nb false n0) as [a2 x2] eqn:E2.
        cbn. split; auto. split; auto. split; auto.
        destruct b; [rewrite E1 | rewrite E2]; cbn; intros y IN; apply in_or_app; auto.
    + destruct S as (k & s & R & N & ->). cbn. intros _. eapply list_nth_z_in; eauto.
    + subst x'. cbn. intros E. unfold st_done, st_busy in E. discriminate.
Qed.

Lemma vprefix_exits m fuel first env cd nb x fuel2 first2 env2 cd2 nb2 x2:
  vprefix opts f m fuel first env cd nb x fuel2 first2 env2 cd2 nb2 x2 ->
  vu_status x = st_busy ->
  vu_status x2 = st_busy /\ vu_cmd x2 = vu_cmd x /\ vu_ret x2 = vu_ret x /\
  List.incl (cexits fuel2 first2 env2 cd2 nb2 (vu_pc x2)) (cexits fuel first env cd nb (vu_pc x)).
Proof.
  induction 1 as [fuel first env cd nb x | fuel first env cd nb x x1 fuel' env' cd' nb' fuel2 first2 env2 cd2 nb2 x2 K T V IH];
  intros B.
  - split; auto. split; auto. split; auto. apply List.incl_refl.
  - generalize (ckind_step fuel first env cd nb x m x1 B T). rewrite K.
    intros (B1 & C1 & R1 & I1). destruct (IH B1) as (B2 & C2 & R2 & I2).
    split; auto. split; [congruence|]. split; [congruence|]. eapply incl_tran; eauto.
Qed.

(** At a head, a chain never stops before its first step. *)
Lemma ckind_fresh fuel env cd nb n i:
  f.(fn_code)!n = Some i -> ckind opts f (S fuel) true env cd nb n <> KStop.
Proof.
  intros C. unfold ckind. rewrite C. rewrite (fast_upcall_nomem opts i NOMEM).
  destruct (xneeds opts i) eqn:U; [discriminate|].
  destruct i; cbn in U; try discriminate.
  - destruct (tr_opx opts o l); [rewrite fits_first; discriminate | discriminate].
  - destruct (tr_loadx opts m a l); [rewrite fits_first; discriminate | discriminate].
  - destruct (tr_condition c l); [rewrite fits_first; destruct nb; discriminate | discriminate].
Qed.

End EXITS.

Lemma prologue_spec c fuel n: pro_at c n (fst (prologue c fuel n)) (snd (prologue c fuel n)).
Proof.
  revert n. induction fuel as [|fuel IH]; intros n; cbn [prologue]; [cbn; auto|].
  assert (G: forall r op s, c!n = Some (Iop op nil r s) ->
             pro_at c n (fst (let (l, e) := prologue c fuel s in ((r, op) :: l, e)))
                        (snd (let (l, e) := prologue c fuel s in ((r, op) :: l, e)))).
  { intros r op s C. destruct (prologue c fuel s) as [l e] eqn:E. cbn. exists s. split; auto.
    specialize (IH s). rewrite E in IH. exact IH. }
  destruct (c!n) as [i|] eqn:C; [|cbn; auto].
  destruct i; try (cbn; auto; fail).
  destruct o; try (cbn; auto; fail);
    try match goal with a: addressing |- _ => destruct a; try (cbn; auto; fail) end; destruct l; try (cbn; auto; fail); apply G; auto.
Qed.
Section PRESERVATION.

Variables p tp: RTL.program.
Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.
Variable units: int -> option function.

(** The registers that the stub of [f] keeps itself. *)
Definition hkeep (f: function) (upcalls: list node) : PTree.t unit :=
  stub_keep f upcalls (keep_cand f (fst (prologue_of f))).

Record hw_data (id: ident) (f tf: function) (env: regenv) (live: PMap.t Regset.t)
               (upcalls: list node) (sn: stub_nodes) : Prop := {
  hd_unit: units (uid_of id) = Some f;
  hd_wt: wt_function f env;
  hd_live: analyze (strict_function f) = Some live;
  hd_bounds: stub_bounds_ok f = true;
  hd_check: fast_check opts f = true;
  hd_live_bounded: forall r,
    In r (live_at_entry f live ++ List.map fst (fst (prologue_of f)) ++
          List.concat (List.map (live_after live) upcalls)) ->
    Ple r (max_reg_function f) /\ In r (used_regs f);
  hd_sig: tf.(fn_sig) = f.(fn_sig);
  hd_params: tf.(fn_params) = f.(fn_params);
  hd_stack: tf.(fn_stacksize) = f.(fn_stacksize);
  hd_shape: stub_shape_pro (stub_params id f env) tf.(fn_code) f live upcalls
                           (fst (prologue_of f)) (hkeep f upcalls) tf.(fn_entrypoint) sn;
  hd_complete: forall n i, f.(fn_code)!n = Some i -> xneeds opts i = true -> xstore opts i = None ->
               In n upcalls;
  hd_sound: forall n i, f.(fn_code)!n = Some i -> In n upcalls -> xneeds opts i = true;
  hd_mmio: mmio_decls_ok tp = true;
  hd_tf: type_function f = OK env;
  hd_exact: types_exact f env = true
}.

Inductive match_fundef: fundef -> fundef -> Prop :=
  | match_fundef_same fd: match_fundef fd fd
  | match_fundef_hw id f tf env live upcalls sn:
      hw_data id f tf env live upcalls sn -> match_fundef (Internal f) (Internal tf).

Inductive match_globdef: globdef fundef unit -> globdef fundef unit -> Prop :=
  | match_globdef_fun fd tfd: match_fundef fd tfd -> match_globdef (Gfun fd) (Gfun tfd)
  | match_globdef_var v: match_globdef (Gvar v) (Gvar v).

Hypothesis DEFMAP: forall id, option_rel match_globdef ((prog_defmap p)!id) ((prog_defmap tp)!id).
Hypothesis PUBLIC: prog_public tp = prog_public p.

Lemma erase_defmap {F V: Type} (q: AST.program F V) id g:
  (prog_defmap q)!id = Some g -> exists g', (prog_defmap (erase_program q))!id = Some g'.
Proof.
  intros D. apply prog_defmap_dom. unfold prog_defs_names, erase_program; cbn.
  apply in_prog_defmap in D. rewrite List.map_map.
  change id with (fst (id, g)). apply (List.in_map (fun x => fst (let '(id0, g0) := x in (id0, erase_globdef g0)))) in D.
  cbn in D. exact D.
Qed.

Section WITH_SE.

Variable se: Genv.symtbl.
Hypothesis VALID: Genv.valid_for (erase_program p) se.

Let ge := genv_of se p.
Let tge := genv_of se tp.

Lemma symbols_preserved id: Genv.find_symbol tge id = Genv.find_symbol ge id.
Proof. reflexivity. Qed.

Lemma defs_preserved b: option_rel match_globdef (Genv.find_def ge b) (Genv.find_def tge b).
Proof. exact (genv_of_match_def match_globdef p tp DEFMAP se b). Qed.

Lemma funct_ptr_translated b:
  option_rel match_fundef (Genv.find_funct_ptr ge b) (Genv.find_funct_ptr tge b).
Proof.
  unfold Genv.find_funct_ptr. destruct (defs_preserved b) as [|g tg R]; [constructor|].
  inv R; constructor; auto.
Qed.

Lemma funct_translated v:
  option_rel match_fundef (Genv.find_funct ge v) (Genv.find_funct tge v).
Proof.
  unfold Genv.find_funct. destruct v; try constructor.
  destruct (Ptrofs.eq_dec i Ptrofs.zero); [apply funct_ptr_translated | constructor].
Qed.

(** Both global environments extend the same symbol table. *)
Lemma senv_preserved: Genv.to_senv tge = Genv.to_senv ge.
Proof. reflexivity. Qed.

Lemma ros_address_preserved ros rs: ros_address tge ros rs = ros_address ge ros rs.
Proof. reflexivity. Qed.

Lemma find_function_translated vf fd:
  Genv.find_funct ge vf = Some fd ->
  exists tfd, Genv.find_funct tge vf = Some tfd /\ match_fundef fd tfd.
Proof.
  intros F. destruct (funct_translated vf) as [|x y R]; try discriminate. inv F. eauto.
Qed.

Lemma sig_preserved fd tfd: match_fundef fd tfd -> funsig tfd = funsig fd.
Proof. destruct 1; auto. cbn. eapply hd_sig; eauto. Qed.

Lemma tge_def id g:
  (prog_defmap tp)!id = Some g ->
  exists b, Genv.find_symbol se id = Some b /\ Genv.find_symbol tge id = Some b /\
            Genv.find_def tge b = Some g.
Proof.
  intros D. specialize (DEFMAP id). rewrite D in DEFMAP. inv DEFMAP.
  destruct (erase_defmap p id x) as [g' E]; auto.
  destruct (VALID id g' E) as (b & ? & FS & _).
  exists b. split; auto. split.
  - unfold tge. rewrite genv_of_find_symbol. auto.
  - unfold tge. apply genv_of_find_def. exists id; auto.
Qed.

Lemma mmio_declared_spec k:
  mmio_decls_ok tp = true ->
  (prog_defmap tp)!(mmio_read_ident k) = Some (Gfun (External (EF_external (mmio_read_name k) (mmio_read_sig k)))) /\
  (prog_defmap tp)!(mmio_write_ident k) = Some (Gfun (External (EF_external (mmio_write_name k) (mmio_write_sig k)))).
Proof.
  intros OK. unfold mmio_decls_ok in OK. rewrite forallb_forall in OK.
  assert (D: mmio_declared tp k = true) by (apply OK; destruct k; cbn; auto).
  unfold mmio_declared in D. apply andb_prop in D. destruct D as [D1 D2].
  split.
  - destruct ((prog_defmap tp)!(mmio_read_ident k)) as [g|]; [|discriminate].
    destruct g as [fd|]; [|discriminate]. destruct fd as [|ef]; [discriminate|].
    destruct ef; try discriminate.
    apply andb_prop in D1. destruct D1 as [N S]. apply String.eqb_eq in N. subst.
    destruct signature_eq as [E|]; [subst; auto | discriminate].
  - destruct ((prog_defmap tp)!(mmio_write_ident k)) as [g|]; [|discriminate].
    destruct g as [fd|]; [|discriminate]. destruct fd as [|ef]; [discriminate|].
    destruct ef; try discriminate.
    apply andb_prop in D2. destruct D2 as [N S]. apply String.eqb_eq in N. subst.
    destruct signature_eq as [E|]; [subst; auto | discriminate].
Qed.

(** The addresses the stubs call the MMIO functions at. *)
Definition rd_vf (k: mmio_kind) : val := Genv.symbol_address tge (mmio_read_ident k) Ptrofs.zero.
Definition wr_vf (k: mmio_kind) : val := Genv.symbol_address tge (mmio_write_ident k) Ptrofs.zero.

Lemma find_funct_symbol b g:
  Genv.find_def tge b = Some (Gfun g) -> Genv.find_funct tge (Vptr b Ptrofs.zero) = Some g.
Proof.
  intros D. cbn. destruct Ptrofs.eq_dec as [_|N]; [|congruence].
  unfold Genv.find_funct_ptr. rewrite D. auto.
Qed.

Lemma mmio_read_fn k:
  mmio_decls_ok tp = true ->
  exists b, Genv.find_symbol se (mmio_read_ident k) = Some b /\
            rd_vf k = Vptr b Ptrofs.zero /\
            Genv.find_funct tge (rd_vf k) = Some (External (EF_external (mmio_read_name k) (mmio_read_sig k))).
Proof.
  intros OK. destruct (mmio_declared_spec k OK) as [D _].
  destruct (tge_def _ _ D) as (b & A & B & C).
  assert (RV: rd_vf k = Vptr b Ptrofs.zero) by (unfold rd_vf, Genv.symbol_address; rewrite B; auto).
  exists b. split; auto. split; auto. rewrite RV. apply find_funct_symbol; auto.
Qed.

Lemma mmio_write_fn k:
  mmio_decls_ok tp = true ->
  exists b, Genv.find_symbol se (mmio_write_ident k) = Some b /\
            wr_vf k = Vptr b Ptrofs.zero /\
            Genv.find_funct tge (wr_vf k) = Some (External (EF_external (mmio_write_name k) (mmio_write_sig k))).
Proof.
  intros OK. destruct (mmio_declared_spec k OK) as [_ D].
  destruct (tge_def _ _ D) as (b & A & B & C).
  assert (RV: wr_vf k = Vptr b Ptrofs.zero) by (unfold wr_vf, Genv.symbol_address; rewrite B; auto).
  exists b. split; auto. split; auto. rewrite RV. apply find_funct_symbol; auto.
Qed.

(** ** Target execution *)

Let tsem := vproduct_fp opts units tp.
Notation TL := (tsem se).

Lemma tstep_rtl s t s' d:
  RTL.step tge s t s' -> Step TL (s, d) t (s', d).
Proof. intros. apply gpstep_internal. auto. Qed.

Ltac tstep := eapply tstep_rtl.

Lemma exec_Icall_args (g: RTL.genv) s f sp pc rs m sig ros args res pc' fd vf vl:
  (fn_code f)!pc = Some (Icall sig ros args res pc') ->
  Genv.find_funct g vf = Some fd ->
  vf = ros_address g ros rs -> funsig fd = sig -> vl = rs##args ->
  RTL.step g (State s f sp pc rs m) E0 (Callstate (Stackframe res f sp pc' rs :: s) vf vl m).
Proof. intros; subst; eapply exec_Icall; eauto. Qed.

Lemma exec_Ireturn_val (g: RTL.genv) s f stk pc rs m or m' v:
  (fn_code f)!pc = Some (Ireturn or) ->
  Mem.free m stk 0 f.(fn_stacksize) = Some m' -> v = regmap_optget or Vundef rs ->
  RTL.step g (State s f (Vptr stk Ptrofs.zero) pc rs m) E0 (Returnstate s v m').
Proof. intros; subst; eapply exec_Ireturn; eauto. Qed.

Lemma exec_Itailcall_args (g: RTL.genv) s f stk pc rs m sig ros args fd vf m' vl:
  (fn_code f)!pc = Some (Itailcall sig ros args) ->
  Genv.find_funct g vf = Some fd ->
  vf = ros_address g ros rs -> funsig fd = sig ->
  Mem.free m stk 0 f.(fn_stacksize) = Some m' -> vl = rs##args ->
  RTL.step g (State s f (Vptr stk Ptrofs.zero) pc rs m) E0 (Callstate s vf vl m').
Proof. intros; subst; eapply exec_Itailcall; eauto. Qed.

(** The state of a unit about to run the block of head [h] of [f]: busy
    at [h]; or resumed at [h]; or started ([h] is then the node after
    the prologue). *)
Definition unit_atf (x: vunit) (f: function) (h: node) : Prop :=
     (vu_status x = st_busy /\ vu_cmd x = cmd_none /\ vu_pc x = h)
  \/ (vu_status x <> st_busy /\ vu_cmd x = cmd_resume /\ vu_pc x = h)
  \/ (vu_status x <> st_busy /\ vu_cmd x = cmd_start /\ h = fast_entry f).

(** The unit [y], busy at [h] (the state its block starts from). *)
Definition xhead (y: vunit) (h: node) : vunit := mkvunit st_busy cmd_none h (vu_ret y) (vu_regs y).

Section STUB.

Variables (id: ident) (f tf: function) (env: regenv) (live: PMap.t Regset.t)
          (upcalls: list node) (sn: stub_nodes).
Hypothesis HW: hw_data id f tf env live upcalls sn.

Let P := stub_params id f env.
Let c := tf.(fn_code).
Let u := uid_of id.
Let mr := max_reg_function f.

Lemma max_reg_small: Zpos mr < two_p 30.
Proof.
  generalize (hd_bounds _ _ _ _ _ _ _ HW). unfold stub_bounds_ok, stub_bounds_ok_with.
  intros B. apply andb_prop in B. destruct B as [B _]. apply andb_prop in B. destruct B as [B _]. apply andb_prop in B. destruct B as [_ B].
  apply Z.ltb_lt in B. exact B.
Qed.

Lemma max_pc_small: Zpos (max_pc_function f) < two_p 62.
Proof.
  generalize (hd_bounds _ _ _ _ _ _ _ HW). unfold stub_bounds_ok, stub_bounds_ok_with.
  intros B. apply andb_prop in B. destruct B as [B _]. apply andb_prop in B. destruct B as [B _]. apply andb_prop in B. destruct B as [B _].
  apply Z.ltb_lt in B. exact B.
Qed.

Lemma no_splitlong pc ef args res s:
  f.(fn_code)!pc = Some (Ibuiltin ef args res s) ->
  match res with BR_splitlong _ _ => False | _ => True end.
Proof.
  intros C. generalize (hd_bounds _ _ _ _ _ _ _ HW). unfold stub_bounds_ok, stub_bounds_ok_with.
  intros B. apply andb_prop in B. destruct B as [B _]. apply andb_prop in B. destruct B as [_ B].
  rewrite PTree_Properties.for_all_correct in B. specialize (B _ _ C). cbn in B.
  destruct res; auto. discriminate.
Qed.

Lemma reg_small r: Ple r mr -> Zpos r < two_p 30.
Proof. intros. generalize max_reg_small. unfold Ple in *. lia. Qed.

Lemma pc_small pc i: f.(fn_code)!pc = Some i -> Zpos pc < two_p 62.
Proof.
  intros C. apply max_pc_function_sound in C. generalize max_pc_small. unfold Ple in *. lia.
Qed.

(** The scratch registers are above every register of [f], and distinct. *)
Ltac scratch :=
  unfold mr in *;
  match goal with
  | |- _ <> _ => let E := fresh in intro E;
                 repeat match goal with H: Ple _ _ |- _ => revert H end;
                 try (injection E; clear E; intro E);
                 try (rewrite <- E || rewrite E); unfold Ple; lia
  end.

Lemma sr_neq: sr1 f <> sr2 f /\ sr1 f <> sr3 f /\ sr2 f <> sr3 f /\
              sr1 f <> sr7 f /\ sr2 f <> sr7 f /\ sr3 f <> sr7 f.
Proof. repeat split; intro E; apply (f_equal Zpos) in E; rewrite !Pos2Z.inj_succ in E; lia. Qed.

Lemma sr_above r: Ple r mr ->
  r <> sr1 f /\ r <> sr2 f /\ r <> sr3 f /\ r <> sr4 f /\ r <> sr5 f /\ r <> sr6 f /\ r <> sr7 f.
Proof.
  unfold mr; intros L. unfold Ple in L.
  repeat split; intro E; apply (f_equal Zpos) in E; rewrite ?Pos2Z.inj_succ in E; lia.
Qed.

Definition below (rs rs': regset) : Prop := forall r, Ple r mr -> rs' # r = rs # r.

Lemma below_refl rs: below rs rs.
Proof. red; auto. Qed.

Lemma below_trans rs1 rs2 rs3: below rs1 rs2 -> below rs2 rs3 -> below rs1 rs3.
Proof. unfold below; intros A B r L. rewrite B, A; auto. Qed.

Lemma below_set rs r v: Plt mr r -> below rs (rs # r <- v).
Proof.
  intros A r' L. rewrite Regmap.gso; auto. intro; subst. unfold Plt, Ple in *. lia.
Qed.

Lemma sr_plt: Plt mr (sr1 f) /\ Plt mr (sr2 f) /\ Plt mr (sr3 f) /\ Plt mr (sr4 f) /\ Plt mr (sr5 f) /\ Plt mr (sr6 f) /\ Plt mr (sr7 f).
Proof. unfold mr, Plt. repeat split; lia. Qed.

Definition others_same (d d': vdev) : Prop := forall u', u' <> u -> d' u' = d u'.

Lemma others_same_refl d: others_same d d.
Proof. red; auto. Qed.

Lemma others_same_trans d1 d2 d3: others_same d1 d2 -> others_same d2 d3 -> others_same d1 d3.
Proof. unfold others_same; intros A B u' N. rewrite B, A; auto. Qed.

Lemma others_same_upd d x: others_same d (vupd d u x).
Proof. red; intros. apply vupd_other; auto. Qed.

Definition mmio_ok := hd_mmio _ _ _ _ _ _ _ HW.

(** One MMIO read: up to the pending external call, then its answer. *)

Lemma exec_read_call stk sp n k idx dst succ rs m d:
  read_at P c n k idx dst succ ->
  Plus TL (State stk tf sp n rs m, d) E0
       (Callstate (Stackframe dst tf sp succ ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr idx))) :: stk)
                  (rd_vf k)
                  (Vint u :: Vint (Int.repr idx) :: nil) m, d).
Proof.
  intros (n1 & n2 & C0 & C1 & C2).
  destruct (mmio_read_fn k mmio_ok) as (b & FS & TFS & FF).
  destruct sr_neq as (N12 & _).
  eapply plus_left. tstep. eapply exec_Iop; eauto. reflexivity.
  eapply star_step. tstep. eapply exec_Iop; eauto. reflexivity.
  eapply star_one. tstep. eapply exec_Icall_args. exact C2.
  exact FF. reflexivity. reflexivity.
  cbn. rewrite Regmap.gss, Regmap.gso, Regmap.gss by auto. reflexivity.
  reflexivity. reflexivity.
Qed.

(** The stub's accesses are to registers that the unit has on the bus. *)
Lemma bus_pseudo r: Zpos r < two_p 30 -> on_bus opts f r = true ->
  bus_idx opts f (Int.unsigned (Int.repr (kreg_index (KRpseudo r)))).
Proof.
  intros B O _. rewrite pseudo_index by exact B. replace (Z.to_pos (16 + Zpos r - 16)) with r by lia. exact O.
Qed.

Lemma bus_ctl z: 0 <= z <= 16 -> bus_idx opts f (Int.unsigned (Int.repr z)).
Proof.
  intros B L. rewrite Int.unsigned_repr in L by (change Int.max_unsigned with 4294967295; lia). lia.
Qed.

Lemma exec_read_answer stk sp k idx dst succ rs m d f':
  units u = Some f' -> bus_idx opts f' (Int.unsigned (Int.repr idx)) -> has_idx f' (Int.unsigned (Int.repr idx)) ->
  vready (d u) -> (Int.unsigned (Int.repr idx) = kreg_index KRstatus -> vu_status (d u) <> st_idle) ->
  Val.has_type (vread (d u) (Int.unsigned (Int.repr idx))) (proj_xtype (xtype_of_kind k)) ->
  Plus TL (Callstate (Stackframe dst tf sp succ rs :: stk)
                     (rd_vf k)
                     (Vint u :: Vint (Int.repr idx) :: nil) m, d) E0
       (State stk tf sp succ (rs # dst <- (vread (d u) (Int.unsigned (Int.repr idx)))) m, d).
Proof.
  intros U BI HI RY R TY.
  destruct (mmio_read_fn k mmio_ok) as (b & FS & TFS & FF).
  eapply plus_left.
  - eapply gpstep_mmio.
    + cbn. econstructor. exact FF.
    + rewrite TFS. eapply mmio_query_read; eauto.
    + rewrite TFS. eapply vanswer_f_read; eauto.
      intros I. pose proof (R I) as R2. split; auto.
      unfold xposted. destruct (zeq _ _); [contradiction|auto].
    + constructor.
  - apply star_one. tstep. constructor.
  - reflexivity.
Qed.

Lemma exec_read stk sp n k idx dst succ rs m d:
  read_at P c n k idx dst succ -> bus_idx opts f (Int.unsigned (Int.repr idx)) -> has_idx f (Int.unsigned (Int.repr idx)) ->
  vready (d u) -> (Int.unsigned (Int.repr idx) = kreg_index KRstatus -> vu_status (d u) <> st_idle) ->
  Val.has_type (vread (d u) (Int.unsigned (Int.repr idx))) (proj_xtype (xtype_of_kind k)) ->
  Plus TL (State stk tf sp n rs m, d) E0
       (State stk tf sp succ (((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr idx)))
                                 # dst <- (vread (d u) (Int.unsigned (Int.repr idx)))) m, d).
Proof.
  intros R BI HI RY ST TY. eapply plus_trans. eapply exec_read_call; eauto.
  eapply exec_read_answer; eauto. eapply hd_unit; eauto. reflexivity.
Qed.

Lemma exec_write stk sp n k idx src succ rs m d x':
  write_at P c n k idx src succ ->
  src <> sr1 f -> src <> sr2 f -> bus_idx opts f (Int.unsigned (Int.repr idx)) -> vready (d u) ->
  vwrite f (d u) (Int.unsigned (Int.repr idx)) (rs # src) = Some x' ->
  exists rs',
  Plus TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, vupd d u x')
  /\ below rs rs'.
Proof.
  intros (n1 & n2 & C0 & C1 & C2) S1 S2 BI RY W.
  destruct (mmio_write_fn k mmio_ok) as (b & FS & TFS & FF).
  destruct sr_neq as (N12 & N13 & N23 & N17 & N27 & N37).
  eexists. split.
  - eapply plus_left. tstep. eapply exec_Iop; eauto. reflexivity.
    eapply star_step. tstep. eapply exec_Iop; eauto. reflexivity.
    eapply star_step. tstep. eapply exec_Icall_args. exact C2.
    exact FF. reflexivity. reflexivity. reflexivity.
    eapply star_step.
    + eapply gpstep_mmio.
      * cbn. econstructor. exact FF.
      * rewrite TFS. eapply mmio_query_write; eauto.
      * cbn. rewrite TFS. rewrite Regmap.gso, Regmap.gss, Regmap.gss, Regmap.gso, Regmap.gso by auto.
        eapply vanswer_f_write; eauto. eapply hd_unit; eauto.
      * constructor.
    + eapply star_one. tstep. constructor.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - destruct sr_plt as (L1 & L2 & L3 & L4 & L5 & L6 & L7).
    eapply below_trans; [|apply below_set; exact L7].
    eapply below_trans; [|apply below_set; exact L2].
    apply below_set; exact L1.
Qed.

Lemma exec_wconst stk sp n idx v succ rs m d x':
  wconst_at P c n idx v succ -> bus_idx opts f (Int.unsigned (Int.repr idx)) -> vready (d u) ->
  vwrite f (d u) (Int.unsigned (Int.repr idx)) (Vlong (Int64.repr v)) = Some x' ->
  exists rs',
  Plus TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, vupd d u x')
  /\ below rs rs'.
Proof.
  intros (n1 & C0 & WR) BI RY W.
  destruct sr_neq as (N12 & N13 & N23 & N17 & N27 & N37).
  edestruct (exec_write stk sp n1 MK_i64 idx (sr3 f) succ (rs # (sr3 f) <- (Vlong (Int64.repr v))) m d x')
    as (rs' & A & B); auto.
  rewrite Regmap.gss; auto.
  exists rs'. split.
  - eapply plus_left. tstep. eapply exec_Iop; eauto. reflexivity.
    apply plus_star; eauto. reflexivity.
  - eapply below_trans; [|exact B]. apply below_set. apply sr_plt.
Qed.

(** Sequences of register writes and reads. *)

Lemma exec_writes stk sp l n succ rs m d:
  writes_at P c n l succ -> vready (d u) -> (forall r, In r l -> on_bus opts f r = true) ->
  (forall r, In r l -> Ple r mr) ->
  exists rs' d',
     Star TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, d')
  /\ below rs rs' /\ others_same d d'
  /\ vu_status (d' u) = vu_status (d u) /\ vu_cmd (d' u) = vu_cmd (d u)
  /\ vu_pc (d' u) = vu_pc (d u) /\ vu_ret (d' u) = vu_ret (d u)
  /\ (forall r, In r l -> (vu_regs (d' u)) # r = rs # r)
  /\ (forall r, ~ In r l -> (vu_regs (d' u)) # r = (vu_regs (d u)) # r).
Proof.
  revert n rs d. induction l as [|r l IH]; intros n rs d W RY ON B; cbn [writes_at] in W.
  - subst. exists rs, d. split. apply star_refl. split. apply below_refl.
    split. apply others_same_refl. repeat split; auto. intros r' [].
  - destruct W as (n' & W1 & W2).
    assert (Br: Ple r mr) by (apply B; auto with coqlib).
    destruct (sr_above r Br) as (A1 & A2 & _).
    edestruct exec_write as (rs1 & S1 & B1); eauto.
    apply bus_pseudo; [apply reg_small; auto | apply ON; auto with coqlib].
    apply vwrite_pseudo. apply reg_small; auto. exact Br.
    destruct (IH n' rs1 (vupd d u (mkvunit (vu_status (d u)) (vu_cmd (d u)) (vu_pc (d u)) (vu_ret (d u))
                                          (vu_regs (d u)) # r <- (rs # r))))
      as (rs2 & d2 & S2 & B2 & O2 & ST & CM & PC & RT & IN & OUT); auto with coqlib.
    { rewrite vupd_same. exact RY. }
    rewrite vupd_same in ST, CM, PC, RT, OUT.
    exists rs2, d2. split. eapply star_trans. apply plus_star; eauto. eauto. reflexivity.
    split. eapply below_trans; eauto.
    split. { intros u' N. rewrite O2 by auto. apply vupd_other; auto. }
    split; auto. split; auto. split; auto. split; auto. split.
    + intros r' [<- | IN'].
      * destruct (In_dec peq r l) as [INl|NIN].
        -- rewrite IN by auto. apply B1; auto.
        -- rewrite OUT by auto. cbn. rewrite Regmap.gss; auto.
      * rewrite IN by auto. apply B1. apply B; auto with coqlib.
    + intros r' NIN. rewrite OUT by (intro; apply NIN; auto with coqlib).
      cbn. rewrite Regmap.gso; auto.
      intro; subst; apply NIN; auto with coqlib.
Qed.

Lemma exec_reads stk sp l n succ rs m d:
  reads_at P c n l succ -> vready (d u) -> (forall r, In r l -> on_bus opts f r = true) ->
  (forall r, In r l -> Ple r mr) -> (forall r, In r l -> In r (used_regs f)) ->
  (forall r, In r l -> Val.has_type (vu_regs (d u)) # r (env r)) ->
  exists rs',
     Star TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, d)
  /\ (forall r, In r l -> rs' # r = (vu_regs (d u)) # r)
  /\ (forall r, ~ In r l -> Ple r mr -> rs' # r = rs # r).
Proof.
  revert n rs. induction l as [|r l IH]; intros n rs R RY ON B US TY; cbn [reads_at] in R.
  - subst. exists rs. split. apply star_refl. split; intros; [contradiction|auto].
  - destruct R as (n' & R1 & R2).
    assert (Br: Ple r mr) by (apply B; auto with coqlib).
    destruct (sr_above r Br) as (A1 & A2 & _).
    edestruct (IH n') as (rs2 & S2 & IN & OUT); eauto with coqlib.
    exists rs2. split.
    + eapply star_trans. apply plus_star. eapply exec_read. exact R1.
      apply bus_pseudo; [apply reg_small; auto | apply ON; auto with coqlib].
      { intros _. rewrite pseudo_index by (apply reg_small; auto). replace (Z.to_pos (16 + Zpos r - 16)) with r by lia. auto with coqlib. }
      exact RY.
      intros E. rewrite pseudo_index in E by (apply reg_small; auto). unfold kreg_index in E. lia.
      rewrite vread_pseudo by (apply reg_small; auto).
      rewrite exact_kind by (eapply types_exact_reg; eauto; eapply hd_exact; eauto).
      apply TY; auto with coqlib.
      exact S2. reflexivity.
    + split.
      * intros r' [<- | IN']. destruct (In_dec peq r l) as [IN'|NIN]; auto.
        rewrite OUT; auto. rewrite Regmap.gss. apply vread_pseudo. apply reg_small; auto.
        auto.
      * intros r' NIN L. rewrite OUT; auto. rewrite Regmap.gso.
        destruct (sr_above r' L) as (B1 & B2 & _).
        rewrite Regmap.gso, Regmap.gso; auto.
        intro; subst; apply NIN; auto with coqlib.
        intro; apply NIN; auto with coqlib.
Qed.

Lemma exec_resume stk sp n pc loop rs m d:
  resume_spec P c n pc loop -> vready (d u) -> Zpos pc < two_p 62 -> Ple pc (max_pc_function f) ->
  exists rs' d',
     Plus TL (State stk tf sp n rs m, d) E0 (State stk tf sp loop rs' m, d')
  /\ below rs rs' /\ others_same d d'
  /\ d' u = mkvunit (vu_status (d u)) cmd_resume pc (vu_ret (d u)) (vu_regs (d u)).
Proof.
  intros (n1 & W1 & W2) RY PCS PCM.
  edestruct exec_wconst as (rs1 & S1 & B1). eexact W1. apply bus_ctl; cbn; lia. exact RY.
  { apply vwrite_pc. rewrite int64_unsigned_small by lia. unfold Ple in PCM. lia. }
  edestruct (exec_wconst stk sp n1 (kreg_index KRcmd) cmd_resume loop rs1 m
    (vupd d u (mkvunit (vu_status (d u)) (vu_cmd (d u)) (Z.to_pos (Int64.unsigned (Int64.repr (Zpos pc)))) (vu_ret (d u)) (vu_regs (d u))))) as (rs2 & S2 & B2). eexact W2. apply bus_ctl; cbn; lia. { rewrite vupd_same. exact RY. }
  { apply vwrite_cmd. rewrite int64_unsigned_small; unfold cmd_resume; [lia|].
    change (two_p 62) with 4611686018427387904. lia. }
  exists rs2. eexists. split. { eapply plus_trans. exact S1. exact S2. reflexivity. }
  split. eapply below_trans; eauto.
  split. { intros u' N. rewrite !vupd_other; auto. }
  rewrite !vupd_same. cbn. rewrite (int64_unsigned_small (Zpos pc)) by lia.
  rewrite (int64_unsigned_small cmd_resume).
  reflexivity. unfold cmd_resume. change (two_p 62) with 4611686018427387904. lia.
Qed.

Let SH := hd_shape _ _ _ _ _ _ _ HW.

Definition pending (stk: list stackframe) (sp: val) (rs: regset) (m: mem) : RTL.state :=
  Callstate (Stackframe (sr4 f) tf sp (sn_isdone sn) ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) :: stk)
            (rd_vf MK_i64)
            (Vint u :: Vint (Int.repr (kreg_index KRstatus)) :: nil) m.

Lemma exec_loop stk sp rs m d:
  exists rs',
  Plus TL (State stk tf sp (sn_loop sn) rs m, d) E0 (pending stk sp rs' m, d) /\ below rs rs'.
Proof.
  destruct SH as [_ _ L PO _ _ _ _ _].
  exists rs. split.
  - eapply plus_left. tstep. eapply exec_Inop. exact L.
    apply plus_star. eapply exec_read_call. exact PO. reflexivity.
  - apply below_refl.
Qed.

Lemma exec_tick stk sp rs m d x':
  ~ vready (d u) -> vfast_of opts f m (d u) x' ->
  Step TL (pending stk sp rs m, d) E0 (pending stk sp rs m, vupd d u x').
Proof.
  intros NR T. destruct (mmio_read_fn MK_i64 mmio_ok) as (b & FS & TFS & FF).
  eapply gpstep_tick.
  - cbn. econstructor. exact FF.
  - rewrite TFS. eapply mmio_query_read; eauto.
  - rewrite TFS. eapply vtick_qf_intro; eauto. eapply hd_unit; eauto.
  - destruct SH as [_ _ L PO _ _ _ _ _]. destruct PO as (n1 & n2 & C0 & C1 & C2).
    destruct SH as [_ _ _ _ ISD ISU _ _ _]. destruct sr_neq as (N12 & _).
    refine (polling_intro _ stk tf sp rs (sr4 f) (sr1 f) (sr2 f) _ _ (sn_poll sn) n1 n2 (sn_isdone sn) (sn_isup sn)
              (sn_loop sn) _ _ m _ ISD ISU L C0 C1 C2 N12 _ _ FF eq_refl).
    all: intro E; apply (f_equal Zpos) in E; rewrite ?Pos2Z.inj_succ in E; lia.
Qed.

Lemma exec_poll stk sp rs m d:
  vready (d u) -> vu_status (d u) <> st_idle ->
  Plus TL (pending stk sp rs m, d) E0
       (State stk tf sp (sn_isdone sn) (((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) # (sr4 f) <- (Vlong (Int64.repr (vu_status (d u))))) m, d).
Proof.
  intros R R'. generalize (exec_read_answer stk sp MK_i64 (kreg_index KRstatus) (sr4 f) (sn_isdone sn) ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) m d f
                          (hd_unit _ _ _ _ _ _ _ HW) (bus_ctl (kreg_index KRstatus) ltac:(cbn; lia)) (has_idx_ctl f (kreg_index KRstatus) ltac:(cbn; lia)) R (fun _ => R') ltac:(rewrite vread_status; exact I)).
  rewrite vread_status. auto.
Qed.

Lemma exec_writeback_pending stk sp n defs succ rs m d:
  writeback_at P c n defs succ (sn_loop sn) -> vready (d u) -> (forall r, In r defs -> on_bus opts f r = true) ->
  (forall r, In r defs -> Ple r mr) -> Zpos succ < two_p 62 -> Ple succ (max_pc_function f) ->
  exists rs' d',
     Plus TL (State stk tf sp n rs m, d) E0 (pending stk sp rs' m, d')
  /\ below rs rs'
  /\ others_same d d'
  /\ vu_status (d' u) = vu_status (d u) /\ vu_cmd (d' u) = cmd_resume /\ vu_pc (d' u) = succ
  /\ (forall r, In r defs -> (vu_regs (d' u)) # r = rs # r)
  /\ (forall r, ~ In r defs -> (vu_regs (d' u)) # r = (vu_regs (d u)) # r).
Proof.
  intros (k & W & R) RY ON B S SM.
  destruct (exec_writes stk sp defs n k rs m d W RY ON B)
    as (rs1 & d1 & S1 & B1 & O1 & ST1 & CM1 & PC1 & RT1 & IN1 & OUT1).
  destruct (exec_resume stk sp k succ (sn_loop sn) rs1 m d1 R ltac:(split; [rewrite ST1; exact (proj1 RY) | rewrite CM1; exact (proj2 RY)]) S SM) as (rs2 & d2 & S2 & B2 & O2 & E2).
  destruct (exec_loop stk sp rs2 m d2) as (rs3 & S3 & B3).
  exists rs3, d2. split.
  { eapply star_plus_trans. exact S1. eapply plus_trans. exact S2. exact S3. reflexivity. reflexivity. }
  split. { eapply below_trans. exact B1. eapply below_trans; eauto. }
  split. { eapply others_same_trans; eauto. }
  rewrite E2; cbn. repeat split; auto.
Qed.

Lemma exec_dispatch stk sp l n pc i rs m d:
  dispatch_keep_at P c (hkeep f upcalls) (fn_code f) (live_after live) n l (sn_loop sn) ->
  In pc l -> (fn_code f)!pc = Some i ->
  rs # (sr5 f) = Vlong (Int64.repr (Zpos pc)) ->
  exists site,
     Star TL (State stk tf sp n rs m, d) E0 (State stk tf sp site rs m, d)
  /\ service_keep_at P c (hkeep f upcalls) site (live_after live pc) i (sn_loop sn).
Proof.
  revert n. induction l as [|x l IH]; intros n D IN C R; [contradiction|].
  cbn [dispatch_keep_at] in D. destruct ((fn_code f)!x) as [ix|] eqn:CX.
  - destruct D as (site & next & CI & SV & D').
    destruct (peq x pc) as [E|NE].
    + subst x. rewrite C in CX. inv CX. exists site. split; auto.
      apply star_one. tstep. eapply exec_Icond. exact CI.
      change (sp_pc P) with (sr5 f). cbn [List.map]. rewrite R. apply eval_ccompluimm_eq.
      rewrite Int64.eq_true. reflexivity.
    + destruct IN as [E|IN]; [congruence|].
      destruct (IH next D' IN C R) as (site' & S' & SV').
      exists site'. split; auto.
      eapply star_step. tstep. eapply exec_Icond. exact CI.
      change (sp_pc P) with (sr5 f). cbn [List.map]. rewrite R. apply eval_ccompluimm_eq.
      rewrite int64_eq_pos. destruct (peq pc x); [congruence|]. reflexivity.
      eapply pc_small; eauto. eapply pc_small; eauto.
      exact S'. reflexivity.
  - destruct IN as [E|IN]; [subst; congruence|]. apply IH; auto.
Qed.

Lemma exec_upcall_dispatch stk sp rs m d pc i:
  vu_status (d u) = st_upcall -> vu_cmd (d u) = cmd_none -> vu_pc (d u) = pc ->
  (fn_code f)!pc = Some i -> xneeds opts i = true -> xstore opts i = None ->
  exists site rs',
     Plus TL (pending stk sp rs m, d) E0 (State stk tf sp site rs' m, d)
  /\ below rs rs'
  /\ service_keep_at P c (hkeep f upcalls) site (live_after live pc) i (sn_loop sn).
Proof.
  intros ST CM PC C NU XN.
  destruct SH as [_ _ _ _ ISD ISU UP DISP _].
  assert (R: vready (d u)).
  { split. rewrite ST. unfold st_upcall, st_busy. lia. auto. }
  set (rs1 := ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) # (sr4 f) <- (Vlong (Int64.repr (vu_status (d u))))).
  generalize (exec_read stk sp (sn_upcall sn) MK_i64 (kreg_index KRpc) (sr5 f) (sn_disp sn) rs1 m d UP (bus_ctl (kreg_index KRpc) ltac:(cbn; lia)) (has_idx_ctl f (kreg_index KRpc) ltac:(cbn; lia)) R).
  intros RD. specialize (RD (fun E => ltac:(discriminate E)) ltac:(rewrite vread_pc; exact I)).
  set (rs2 := ((rs1 # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRpc))))
                # (sr5 f) <- (vread (d u) (Int.unsigned (Int.repr (kreg_index KRpc))))) in RD.
  destruct (exec_dispatch stk sp upcalls (sn_disp sn) pc i rs2 m d DISP) as (site & S & SV).
  eapply hd_complete; eauto. exact C.
  unfold rs2. rewrite Regmap.gss, vread_pc, PC. reflexivity.
  exists site, rs2. split; [|split; auto].
  2: { unfold rs2, rs1. eapply below_trans; [|apply below_set; apply sr_plt].
       eapply below_trans; [|apply below_set; apply sr_plt].
       eapply below_trans; [|apply below_set; apply sr_plt].
       eapply below_trans; [|apply below_set; apply sr_plt].
       eapply below_trans; [|apply below_set; apply sr_plt]. apply below_set; apply sr_plt. }
  eapply plus_trans. apply exec_poll; [exact R | rewrite ST; discriminate].
  eapply plus_left. tstep. eapply exec_Icond. exact ISD.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  eapply star_step. tstep. eapply exec_Icond. exact ISU.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  eapply star_trans. apply plus_star. exact RD. exact S.
  reflexivity. reflexivity. reflexivity. reflexivity.
Qed.

(** The adapter performs the store that the unit posted, when the stub
    polls: the poll returns 0 and the stub polls again. *)
Lemma exec_store stk sp rs m d ch src s m':
  vu_status (d u) = st_idle -> vu_cmd (d u) = cmd_none ->
  xposted opts f (d u) = Some (ch, src, s) ->
  Mem.storev ch m (vu_ret (d u)) (vu_regs (d u)) # src = Some m' ->
  exists rs',
     Plus TL (pending stk sp rs m, d) E0
          (pending stk sp rs' m', vupd d u (mkvunit st_idle cmd_resume s (vu_ret (d u)) (vu_regs (d u))))
  /\ below rs rs'.
Proof.
  intros ST CM XP STO.
  destruct SH as [_ _ _ _ ISD ISU _ _ _].
  assert (R: vready (d u)).
  { split. rewrite ST. unfold st_idle, st_busy. lia. auto. }
  set (d1 := vupd d u (mkvunit st_idle cmd_resume s (vu_ret (d u)) (vu_regs (d u)))).
  set (rs1 := ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) # (sr4 f) <- (Vlong (Int64.repr (vu_status (d u))))).
  destruct (exec_loop stk sp rs1 m' d1) as (rs2 & S2 & B2).
  exists rs2. split.
  2: { eapply below_trans; [|exact B2]. unfold rs1. eapply below_trans; [|apply below_set; apply sr_plt].
       eapply below_trans; [|apply below_set; apply sr_plt]. apply below_set; apply sr_plt. }
  destruct (mmio_read_fn MK_i64 mmio_ok) as (b & FS & TFS & FF).
  eapply plus_left.
  { eapply gpstep_mmio.
    - cbn. econstructor. exact FF.
    - rewrite TFS. eapply mmio_query_read; eauto.
    - rewrite TFS. eapply vanswer_f_store with (ch := ch) (src := src); eauto.
      + eapply hd_unit; eauto.
      + intros _. exact I.
    - constructor. }
  eapply star_step. tstep. constructor.
  change (vread (d u) (Int.unsigned (Int.repr (kreg_index KRstatus)))) with (Vlong (Int64.repr (vu_status (d u)))).
  fold rs1. fold d1.
  eapply star_step. tstep. eapply exec_Icond. exact ISD.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  eapply star_step. tstep. eapply exec_Icond. exact ISU.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  apply plus_star. exact S2.
  reflexivity. reflexivity. reflexivity. reflexivity.
Qed.

Lemma exec_done stk sp rs m d b m':
  vu_status (d u) = st_done -> vu_cmd (d u) = cmd_none ->
  (forall k, ret_kind (fn_sig f) = Some k -> Val.has_type (vu_ret (d u)) (proj_xtype (xtype_of_kind k))) ->
  sp = Vptr b Ptrofs.zero -> Mem.free m b 0 f.(fn_stacksize) = Some m' ->
  Plus TL (pending stk sp rs m, d) E0
       (Returnstate stk (match ret_kind (fn_sig f) with None => Vundef | Some _ => vu_ret (d u) end) m', d).
Proof.
  intros ST CM RTY SP FR. subst sp.
  destruct SH as [_ _ _ _ ISD _ _ _ DONE].
  assert (R: vready (d u)).
  { split. rewrite ST. unfold st_done, st_busy. lia. auto. }
  set (rs1 := ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) # (sr4 f) <- (Vlong (Int64.repr (vu_status (d u))))).
  eapply plus_trans. apply exec_poll; [exact R | rewrite ST; discriminate].
  eapply plus_left. tstep. eapply exec_Icond. exact ISD.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  2: reflexivity. 2: reflexivity.
  unfold done_at in DONE.
  destruct (ret_kind (fn_sig f)) as [k|].
  - destruct DONE as (n' & RD & RET).
    eapply star_trans. apply plus_star. eapply exec_read. exact RD. apply bus_ctl; cbn; lia. apply has_idx_ctl; cbn; lia. exact R. intros E; discriminate E.
    rewrite vread_ret. apply RTY; auto.
    apply star_one. tstep. eapply exec_Ireturn_val. exact RET.
    rewrite (hd_stack _ _ _ _ _ _ _ HW). exact FR.
    change (sp_ret P) with (sr6 f). cbn. rewrite Regmap.gss, vread_ret. reflexivity.
    reflexivity.
  - apply star_one. tstep. eapply exec_Ireturn_val. exact DONE.
    rewrite (hd_stack _ _ _ _ _ _ _ HW). exact FR. reflexivity.
Qed.


(** One clock cycle that runs the block of head [h]: after a START or
    RESUME, first the cycle that takes the command. *)
Lemma exec_cycle stk sp rs m d h x':
  unit_atf (d u) f h -> (fast_states opts f)!h <> None ->
  vchain opts (fast_fn f) m (block_fuel f) true (PTree.empty _) O (o_branches opts) (xhead (d u) h) x' ->
  exists d2,
     Plus TL (pending stk sp rs m, d) E0 (pending stk sp rs m, d2)
  /\ others_same d d2 /\ d2 u = vnorm (narrow_regs opts f) x'.
Proof.
  intros UA HD CH.
  assert (BLK: forall d0, d0 u = xhead (d u) h ->
                 Step TL (pending stk sp rs m, d0) E0 (pending stk sp rs m, vupd d0 u (vnorm (narrow_regs opts f) x'))).
  { intros d0 E. apply exec_tick.
    - rewrite E. intros [A _]. apply A. reflexivity.
    - unfold vfast_of. rewrite E. apply vfast_n_busy; auto. apply vfast_block; auto. }
  destruct UA as [(ST & CM & PC) | [(ST & CM & PC) | (ST & CM & PC)]].
  - assert (E: d u = xhead (d u) h).
    { unfold xhead. destruct (d u); cbn in *; subst; auto. }
    exists (vupd d u (vnorm (narrow_regs opts f) x')). split. apply plus_one. apply BLK; auto.
    split. apply others_same_upd. apply vupd_same.
  - set (d1 := vupd d u (xhead (d u) h)).
    exists (vupd d1 u (vnorm (narrow_regs opts f) x')). split.
    + eapply plus_two.
      * apply exec_tick. intros [_ E]. rewrite CM in E. discriminate.
        unfold vfast_of. apply vfast_n_idle; auto. apply vfast_idle; auto.
        assert (T: xtick opts (fast_fn f) m (d u) (xhead (d u) h)).
        { unfold xhead. rewrite <- PC. apply xtick_resume; auto. }
        exact T.
      * apply BLK. unfold d1. apply vupd_same.
      * reflexivity.
    + split. eapply others_same_trans; apply others_same_upd. apply vupd_same.
  - set (d1 := vupd d u (xhead (d u) h)).
    exists (vupd d1 u (vnorm (narrow_regs opts f) x')). split.
    + eapply plus_two.
      * apply exec_tick. intros [_ E]. rewrite CM in E. discriminate.
        unfold vfast_of. apply vfast_n_idle; auto. apply vfast_idle; auto.
        assert (T: xtick opts (fast_fn f) m (d u) (xhead (d u) h)).
        { unfold xhead. rewrite PC. apply (xtick_start opts (fast_fn f)); auto. }
        exact T.
      * apply BLK. unfold d1. apply vupd_same.
      * reflexivity.
    + split. eapply others_same_trans; apply others_same_upd. apply vupd_same.
Qed.

End STUB.

Lemma eval_op_tge sp op vl m: eval_operation tge sp op vl m = eval_operation ge sp op vl m.
Proof. reflexivity. Qed.

Lemma eval_addr_tge sp addr vl: eval_addressing tge sp addr vl = eval_addressing ge sp addr vl.
Proof. reflexivity. Qed.

Lemma eval_builtin_args_agree (e1 e2: reg -> val) sp m al vl:
  eval_builtin_args ge e1 sp m al vl ->
  (forall r, In r (params_of_builtin_args al) -> e2 r = e1 r) ->
  eval_builtin_args tge e2 sp m al vl.
Proof.
  intros EV AG. change (eval_builtin_args (Genv.to_senv ge) e2 sp m al vl).
  revert AG. induction EV as [|a1 al v1 vl EV1 EVL IH]; intros AG; constructor.
  - assert (AG1: forall r, In r (params_of_builtin_arg a1) -> e2 r = e1 r).
    { intros r IN. apply AG. unfold params_of_builtin_args; cbn. apply in_or_app; auto. }
    clear - EV1 AG1. induction EV1; cbn in AG1; try (constructor; auto; fail).
    + rewrite <- AG1 by auto. constructor.
    + constructor; [apply IHEV1_1 | apply IHEV1_2]; intros; apply AG1; apply in_or_app; auto.
    + constructor; [apply IHEV1_1 | apply IHEV1_2]; intros; apply AG1; apply in_or_app; auto.
  - apply IH. intros r IN. apply AG. unfold params_of_builtin_args in *; cbn. apply in_or_app; auto.
Qed.

Lemma valid_succ_wt f env pc i s:
  wt_function f env -> f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
  exists i', f.(fn_code)!s = Some i'.
Proof.
  intros WT C IN. apply (wt_instrs _ _ WT) in C. unfold valid_successor in *.
  inv C; cbn in IN; try (repeat (destruct IN as [<- | IN]; [assumption|]); contradiction);
  match goal with H: forall s, In s _ -> valid_successor _ _ |- _ => exact (H _ IN) end.
Qed.

Lemma others_ready_same d d' id: others_ready d (uid_of id) -> others_same id d d' -> others_ready d' (uid_of id).
Proof. intros R S u' N. rewrite S; auto. Qed.

Lemma regs_agree_list (rs1 rs2: regset) (l: list reg):
  (forall r, In r l -> rs1 # r = rs2 # r) -> rs1 ## l = rs2 ## l.
Proof. induction l as [|r l IH]; intros A; cbn; auto. f_equal; auto with coqlib. Qed.

(** ** Steps of a hardware function *)


(** ** The simulation relation *)

Inductive match_stackframes: list stackframe -> list stackframe -> Prop :=
  | msf_nil: match_stackframes nil nil
  | msf_same res f sp pc rs stk stk':
      match_stackframes stk stk' ->
      match_stackframes (Stackframe res f sp pc rs :: stk) (Stackframe res f sp pc rs :: stk')
  | msf_hw id f tf env live upcalls sn res sp pc rs rs' stk stk' n sig ros args k:
      hw_data id f tf env live upcalls sn ->
      f.(fn_code)!n = Some (Icall sig ros args res pc) ->
      writeback_at (stub_params id f env) tf.(fn_code) k
                   (res :: List.filter (fun r => negb (Pos.eqb r res)) (live_after live n)) pc (sn_loop sn) ->
      (forall r, In r (live_after live n) -> r <> res -> rs' # r = rs # r) ->
      (forall r, kept (hkeep f upcalls) r = true -> r <> res -> rs' # r = rs # r) ->
      match_stackframes stk stk' ->
      match_stackframes (Stackframe res f sp pc rs :: stk) (Stackframe res tf sp k rs' :: stk').

(** The index is the remaining fuel of the chain that the source is in
    (it decreases at each source step inside a block). *)
Inductive match_states: nat -> RTL.state -> (RTL.state * vdev) -> Prop :=
  | ms_state i stk f sp pc rs m stk' d:
      match_stackframes stk stk' -> all_ready d ->
      match_states i (State stk f sp pc rs m) (State stk' f sp pc rs m, d)
  | ms_call i stk vf args m stk' d:
      match_stackframes stk stk' -> all_ready d ->
      match_states i (Callstate stk vf args m) (Callstate stk' vf args m, d)
  | ms_return i stk v m stk' d:
      match_stackframes stk stk' -> all_ready d ->
      match_states i (Returnstate stk v m) (Returnstate stk' v m, d)
  | ms_pro i id f tf env live upcalls sn stk sp n n' l send rs m stk' d:
      (* the prologue: the stub runs it in lock step *)
      hw_data id f tf env live upcalls sn ->
      match_stackframes stk stk' -> all_ready d -> l <> nil ->
      pro_at f.(fn_code) n l (fast_entry f) ->
      pro_at tf.(fn_code) n' l send ->
      writes_at (stub_params id f env) tf.(fn_code) send
                (nodup_regs (f.(fn_params) ++ live_at_entry f live ++ List.map fst (fst (prologue_of f))))
                (sn_start sn) ->
      match_states i (State stk f sp n rs m) (State stk' tf sp n' rs m, d)
  | ms_hw id f tf env live upcalls sn stk sp pc rs m stk' rs' d h fuel first cenv cd nb x:
      (* the unit lags at head [h]; the source is at [pc], at the end of
         the prefix [x] of [h]'s chain *)
      hw_data id f tf env live upcalls sn ->
      match_stackframes stk stk' ->
      others_ready d (uid_of id) ->
      unit_atf (d (uid_of id)) f h ->
      (fast_states opts f)!h <> None ->
      vprefix opts (fast_fn f) m (block_fuel f) true (PTree.empty _) O (o_branches opts)
              (xhead (d (uid_of id)) h) fuel first cenv cd nb x ->
      vu_pc x = pc ->
      agree (livein f live pc) (vu_regs x) rs ->
      (* the stub's copies of the registers it keeps *)
      (forall r, kept (hkeep f upcalls) r = true -> rs' # r = rs # r) ->
      match_states fuel (State stk f sp pc rs m) (pending id f tf sn stk' sp rs' m, d).

Lemma ckind_next_native f fuel first env cd nb n fuel' env' cd' nb' i:
  ckind opts f fuel first env cd nb n = KNext fuel' env' cd' nb' ->
  f.(fn_code)!n = Some i -> xneeds opts i = false /\ (forall o, i <> Ireturn o).
Proof.
  unfold ckind. destruct fuel as [|fuel]; [discriminate|]. intros K C. rewrite C in K.
  rewrite (fast_upcall_nomem opts i NOMEM) in K.
  destruct (xneeds opts i) eqn:U; [discriminate|]. split; auto.
  destruct i; try discriminate; intros o E; discriminate.
Qed.

Lemma step_code stk f sp pc rs m t s':
  RTL.step ge (State stk f sp pc rs m) t s' -> exists i, f.(fn_code)!pc = Some i.
Proof. intros S; inv S; eauto. Qed.

Lemma fold_upcall_in (P: instruction -> bool) (g: node -> instruction -> list node) (c: code) n i y:
  c!n = Some i -> P i = true -> In y (g n i) ->
  In y (PTree.fold (fun l n i => if P i then g n i ++ l else l) c nil).
Proof.
  intros C U IN. rewrite PTree.fold_spec. apply PTree.elements_correct in C.
  assert (KEEP: forall l acc, In y acc ->
            In y (fold_left (fun a p => if P (snd p) then g (fst p) (snd p) ++ a else a) l acc)).
  { induction l as [|[n0 i0] l IH]; intros acc A; cbn; auto.
    apply IH. destruct (P i0); auto. apply in_or_app; auto. }
  revert C. generalize (@nil node). induction (PTree.elements c) as [|[n0 i0] l IH]; intros acc E; [contradiction|].
  cbn. destruct E as [E | E].
  - inv E. apply KEEP. rewrite U. apply in_or_app; auto.
  - apply IH; auto.
Qed.

Lemma fast_upcall_needs i: fast_upcall opts i = xneeds opts i.
Proof. rewrite (fast_upcall_eq opts NOMEM NOFPU). apply fast_upcall_nomem; auto. Qed.

Lemma fast_upcall_nodes_sound f pcw n i:
  f.(fn_code)!n = Some i -> In n (fast_upcall_nodes opts f pcw) -> xneeds opts i = true.
Proof.
  intros C. unfold fast_upcall_nodes. rewrite PTree.fold_spec.
  assert (G: forall l acc,
    In n (fold_left (fun a p => if (fast_upcall opts (snd p) && match xstore opts (snd p) with None => true | _ => false end) then fst p :: a else a) l acc) ->
    In n acc \/ exists i0, In (n, i0) l /\ (fast_upcall opts i0 && match xstore opts i0 with None => true | _ => false end) = true).
  { induction l as [|[n0 i0] l IH]; intros acc IN; cbn in *; auto.
    destruct (IH _ IN) as [IN'|(j & J & U)]; [|right; eauto].
    destruct (fast_upcall opts i0 && match xstore opts i0 with None => true | _ => false end) eqn:U; auto. destruct IN' as [<-|IN']; auto. right; eauto. }
  intros IN. destruct (G _ _ IN) as [[]|(j & J & U)].
  apply PTree.elements_complete in J. assert (j = i) by congruence. subst j.
  rewrite <- fast_upcall_needs. apply andb_prop in U. tauto.
Qed.

Lemma fast_upcall_nodes_complete f pcw n i:
  f.(fn_code)!n = Some i -> xneeds opts i = true -> xstore opts i = None ->
  In n (fast_upcall_nodes opts f pcw).
Proof.
  intros C NU XN. unfold fast_upcall_nodes. rewrite PTree.fold_spec.
  apply PTree.elements_correct in C.
  assert (KEEP: forall l acc, In n acc ->
            In n (fold_left (fun a p => if (fast_upcall opts (snd p) && match xstore opts (snd p) with None => true | _ => false end) then fst p :: a else a) l acc)).
  { induction l as [|[n0 i0] l IH]; intros acc IN; cbn; auto.
    apply IH. destruct (fast_upcall opts i0 && match xstore opts i0 with None => true | _ => false end); auto with coqlib. }
  assert (GEN: forall l acc, In (n, i) l ->
            In n (fold_left (fun a p => if (fast_upcall opts (snd p) && match xstore opts (snd p) with None => true | _ => false end) then fst p :: a else a) l acc)).
  { induction l as [|[n0 i0] l IH]; intros acc IN; [contradiction|].
    cbn. destruct IN as [E | IN].
    - inv E. apply KEEP. rewrite fast_upcall_needs, NU, XN. cbn. auto with coqlib.
    - apply IH; auto. }
  apply GEN; auto.
Qed.

(** ** Steps of a hardware function *)

Section HWSTEP.

Variables (id: ident) (f tf: function) (env: regenv) (live: PMap.t Regset.t)
          (upcalls: list node) (sn: stub_nodes).
Hypothesis HW: hw_data id f tf env live upcalls sn.

Local Notation u := (uid_of id).
Local Notation P := (stub_params id f env).
Local Notation mr := (max_reg_function f).
Local Notation L := (livein f live).
Local Notation sts := (fast_states opts f).
Local Notation bf := (block_fuel f).
Local Notation nb0 := (o_branches opts).
Local Notation ff := (fast_fn f).
Let LIVE := hd_live _ _ _ _ _ _ _ HW.
Let WT := hd_wt _ _ _ _ _ _ _ HW.
Let CHECK := hd_check _ _ _ _ _ _ _ HW.
Local Notation nw := (narrow_regs opts f).

(** The narrow registers keep the values that agree with the source's,
    which are well typed. *)
Lemma nregs_agree1 regs rs r:
  wt_regset env rs -> regs # r = rs # r -> (nregs nw regs) # r = rs # r.
Proof.
  intros W A. rewrite <- A. apply nregs_wt with env. exact (hd_tf _ _ _ _ _ _ _ HW).
  rewrite A. apply W.
Qed.

Lemma nregs_agree S regs rs: wt_regset env rs -> agree S regs rs -> agree S (nregs nw regs) rs.
Proof. intros W A r IN. apply nregs_agree1; auto. Qed.

Local Notation keeps := (fun r => kept (hkeep f upcalls) r = true).

Lemma keep_below r: keeps r -> Ple r mr.
Proof. intros K. apply (proj1 (stub_keep_ok _ _ _ _ K)). Qed.

(** Native instructions do not define the registers that the stub keeps. *)
Lemma native_keep stk sp pc rs m t pc' rs' m' i:
  RTL.step ge (State stk f sp pc rs m) t (State stk f sp pc' rs' m') ->
  f.(fn_code)!pc = Some i -> xneeds opts i = false ->
  forall r, keeps r -> rs' # r = rs # r.
Proof.
  intros STEP C NU r K. destruct (stub_keep_ok _ _ _ _ K) as [_ ND].
  specialize (ND _ _ C (fun IN => ltac:(rewrite (hd_sound _ _ _ _ _ _ _ HW _ _ C IN) in NU; discriminate))).
  inv STEP; match goal with H: (fn_code f)!_ = Some _ |- _ => rewrite C in H; inv H end;
    cbn in NU, ND; try discriminate; auto; apply Regmap.gso; intro; subst; auto.
Qed.

(** Native instructions keep the source's registers well typed. *)
Lemma native_wt stk sp pc rs m t pc' rs' m' i:
  RTL.step ge (State stk f sp pc rs m) t (State stk f sp pc' rs' m') ->
  f.(fn_code)!pc = Some i -> xneeds opts i = false -> wt_regset env rs -> wt_regset env rs'.
Proof.
  intros STEP C NU W.
  inv STEP; match goal with H: (fn_code f)!_ = Some _ |- _ => rewrite C in H; inv H end;
    cbn in NU; try discriminate; auto.
  eapply wt_exec_Iop; eauto. eapply wt_instrs; eauto.
  eapply wt_exec_Iload; eauto. eapply wt_instrs; eauto.
Qed.

Lemma succ_small pc i s:
  f.(fn_code)!pc = Some i -> In s (successors_instr i) -> Zpos s < two_p 62.
Proof.
  intros C IN. destruct (valid_succ_wt _ _ _ _ _ WT C IN) as [i' C'].
  eapply pc_small; eauto.
Qed.

Lemma succ_le pc i s:
  f.(fn_code)!pc = Some i -> In s (successors_instr i) -> Ple s (max_pc_function f).
Proof.
  intros C IN. destruct (valid_succ_wt _ _ _ _ _ WT C IN) as [i' C'].
  eapply max_pc_function_sound; eauto.
Qed.

Lemma saved_bounded pc i r:
  f.(fn_code)!pc = Some i -> xneeds opts i = true -> xstore opts i = None ->
  In r (live_after live pc) -> Ple r mr.
Proof.
  intros C NU XN IN. apply (hd_live_bounded _ _ _ _ _ _ _ HW). apply in_or_app. right. apply in_or_app. right.
  apply in_concat. exists (live_after live pc). split; auto. apply in_map.
  eapply hd_complete; eauto.
Qed.

Lemma uses_bounded pc i r:
  f.(fn_code)!pc = Some i -> xneeds opts i = true -> xstore opts i = None ->
  In r (service_uses (live_after live pc) i) -> Ple r mr.
Proof.
  intros C NU XN IN. unfold service_uses in IN. rewrite nodup_regs_in in IN.
  apply in_app_or in IN. destruct IN as [IN|IN].
  - eapply max_reg_function_use; eauto.
  - destruct i; try contradiction. apply filter_In in IN as [IN _]. eapply saved_bounded; eauto.
Qed.

Lemma uses_used pc i r:
  f.(fn_code)!pc = Some i -> xneeds opts i = true -> xstore opts i = None ->
  In r (service_uses (live_after live pc) i) -> In r (used_regs f).
Proof.
  intros C NU XN IN. unfold service_uses in IN. rewrite nodup_regs_in in IN.
  apply in_app_or in IN. destruct IN as [IN|IN]; [eapply used_uses; eauto|].
  destruct i; try contradiction. apply filter_In in IN as [IN _].
  apply (hd_live_bounded _ _ _ _ _ _ _ HW). apply in_or_app. right. apply in_or_app. right.
  apply in_concat. exists (live_after live pc). split; [apply in_map; eapply hd_complete; eauto | exact IN].
Qed.

(** The stub resumes the unit at heads only. *)
Lemma resume_head pc i s:
  f.(fn_code)!pc = Some i -> xneeds opts i = true -> In s (successors_instr i) -> sts!s <> None.
Proof.
  intros C NU IN. apply (fast_resume_in_n opts NOMEM NOFPU f CHECK).
  unfold upcall_succs. apply (fold_upcall_in (fast_upcall opts) (fun _ i => successors_instr i) _ pc i); auto.
  rewrite fast_upcall_needs; auto.
Qed.

(** Every exit of a block is a head. *)
Lemma exit_head m y h fuel first cenv cd nb x s:
  sts!h <> None ->
  vprefix opts ff m bf true (PTree.empty _) O nb0 (xhead y h) fuel first cenv cd nb x ->
  In s (cexits opts ff (pc_width ff) fuel first cenv cd nb (vu_pc x)) -> sts!s <> None.
Proof.
  intros HD PF IN. destruct (vprefix_exits opts NOMEM ff (pc_width ff) _ _ _ _ _ _ _ _ _ _ _ _ _ PF eq_refl)
    as (_ & _ & _ & INC).
  apply INC in IN. cbn [vu_pc xhead] in IN.
  destruct (sts!h) as [a|] eqn:A; [|congruence].
  apply (proj2 (proj2 (fast_check_spec_n opts NOMEM NOFPU f CHECK) h a A)).
  rewrite block_nomem by auto. exact IN.
Qed.

(** A native step of the source is a step of the unit. *)
Lemma native_tick stk sp pc rs m t s' x i:
  RTL.step ge (State stk f sp pc rs m) t s' ->
  f.(fn_code)!pc = Some i -> xneeds opts i = false -> (forall o, i <> Ireturn o) ->
  vu_status x = st_busy -> vu_pc x = pc -> agree (L pc) (vu_regs x) rs ->
  exists pc' rs' x',
     s' = State stk f sp pc' rs' m /\ t = E0 /\ xtick opts ff m x x'
  /\ vu_pc x' = pc' /\ vu_status x' = st_busy /\ vu_cmd x' = vu_cmd x /\ vu_ret x' = vu_ret x
  /\ agree (L pc') (vu_regs x') rs'.
Proof.
  intros STEP C NU NR B PC AG.
  assert (USES: forall r, In r (instr_uses i) -> (vu_regs x) # r = rs # r).
  { intros r IN. apply AG. eapply livein_uses; eauto. }
  assert (AFTER: forall s r, In s (successors_instr i) -> Regset.In r (L s) -> ~ instr_kills i r ->
                 (vu_regs x) # r = rs # r).
  { intros s0 r SUCC IN NK. apply AG. eapply livein_after; eauto. eapply livein_succ; eauto. }
  inv STEP; match goal with H: (fn_code f)!_ = Some _ |- _ => rewrite C in H; inv H end;
    cbn in NU; try discriminate.
  - (* Inop *)
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split.
    { apply xtick_nop; auto. exact C. }
    cbn. repeat (split; [reflexivity|]).
    intros r IN. apply AFTER with pc'; cbn; auto.
  - (* Iop *)
    destruct (tr_opx opts op args) as [e|] eqn:TR; [|discriminate].
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split.
    { eapply xtick_op; eauto.
      rewrite (regs_agree_list _ rs) by (intros; apply USES; auto).
      rewrite <- (opx_indep opts op args e TR ge sp). eauto. }
    cbn. repeat (split; [reflexivity|]).
    intros r IN. destruct (peq r res).
    + subst. rewrite !Regmap.gss. auto.
    + rewrite !Regmap.gso by auto. apply AFTER with pc'; cbn; auto.
  - (* Iload *)
    destruct (tr_loadx opts chunk addr args) as [e|] eqn:TR; [|discriminate].
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split.
    { eapply xtick_load; eauto.
      rewrite (regs_agree_list _ rs) by (intros; apply USES; auto).
      rewrite <- (loadx_indep opts chunk addr args e TR ge sp). eauto. }
    cbn. repeat (split; [reflexivity|]).
    intros r IN. destruct (peq r dst).
    + subst. rewrite !Regmap.gss. auto.
    + rewrite !Regmap.gso by auto. apply AFTER with pc'; cbn; auto.
  - (* Icond *)
    destruct (tr_condition cond args) as [e|] eqn:TR; [|discriminate].
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split.
    { eapply xtick_cond; eauto.
      rewrite (regs_agree_list _ rs) by (intros; apply USES; auto). eauto. }
    cbn. repeat (split; [reflexivity|]).
    intros r IN. apply AFTER with (if b then ifso else ifnot); cbn; auto. destruct b; auto.
  - (* Ijumptable *)
    do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split.
    { eapply xtick_jump; eauto. rewrite USES by (cbn; auto). eauto. }
    cbn. repeat (split; [reflexivity|]).
    intros r IN. apply AFTER with pc'; cbn; auto. eapply list_nth_z_in; eauto.
  - (* Ireturn *)
    exfalso. eapply NR; eauto.
Qed.

(** The registers of an instruction for the CPU are on the bus. *)
Lemma service_on n i r:
  f.(fn_code)!n = Some i -> xneeds opts i = true -> xstore opts i = None ->
  In r (service_uses (live_after live n) i) \/ In r (service_defs (live_after live n) i) -> on_bus opts f r = true.
Proof.
  intros C NU XN IN. unfold on_bus, stub_regs. rewrite (hd_live _ _ _ _ _ _ _ HW).
  match goal with |- context [in_dec peq r ?l] => destruct (in_dec peq r l) as [|NI]; [apply orb_true_r|] end.
  exfalso. apply NI. rewrite nodup_regs_in. apply in_or_app. right. apply in_flat_map.
  exists n. split; [exact (fast_upcall_nodes_complete (fast_fn f) O n i C NU XN)|].
  rewrite C. apply in_or_app. exact IN.
Qed.

(** After the unit stopped at an upcall instruction: dispatch, then read
    the registers the instruction uses. *)
Lemma upcall_service sp pc i m stk' rs' d:
  vu_status (d u) = st_upcall -> vu_cmd (d u) = cmd_none -> vu_pc (d u) = pc ->
  f.(fn_code)!pc = Some i -> xneeds opts i = true -> xstore opts i = None ->
  (forall r, In r (service_uses (live_after live pc) i) -> Val.has_type (vu_regs (d u)) # r (env r)) ->
  exists exec rs3,
     Plus TL (pending id f tf sn stk' sp rs' m, d) E0 (State stk' tf sp exec rs3 m, d)
  /\ exec_at P tf.(fn_code) (live_after live pc) i exec (sn_loop sn)
  /\ (forall r, In r (service_uses (live_after live pc) i) -> ~ keeps r -> rs3 # r = (vu_regs (d u)) # r)
  /\ (forall r, keeps r -> rs3 # r = rs' # r).
Proof.
  intros ST CM PC C NU XN TYU.
  destruct (exec_upcall_dispatch id f tf env live upcalls sn HW stk' sp rs' m d pc i ST CM PC C NU XN)
    as (site & rs2 & S2 & B2 & (exec & RD & EX)).
  assert (RYU: vready (d u)) by (split; [rewrite ST; discriminate | exact CM]).
  destruct (exec_reads id f tf env live upcalls sn HW stk' sp _ site exec rs2 m d RD RYU (fun r IN => service_on _ _ r C NU XN (or_introl (proj1 (proj1 (filter_In _ _ _) IN)))))
    as (rs3 & S3 & IN3 & OUT3).
  intros r IN. apply filter_In in IN as [IN _]. eapply uses_bounded; eauto.
  intros r IN. apply filter_In in IN as [IN _]. eapply uses_used; eauto.
  intros r IN. apply filter_In in IN as [IN _]. auto.
  exists exec, rs3. split.
  { eapply plus_star_trans. exact S2. exact S3. reflexivity. }
  split; auto. split.
  - intros r IN NK. apply IN3. apply filter_In. split; auto.
    destruct (kept (hkeep f upcalls) r) eqn:K; auto; exfalso; auto.
  - intros r K. rewrite OUT3; [apply B2; apply keep_below; auto | | apply keep_below; auto].
    intros IN. apply filter_In in IN as [_ N]. cbn beta in K. rewrite K in N. discriminate.
Qed.

(** Back to waiting on the unit, resumed at node [s] (a head), after the
    CPU executed an instruction and wrote back its results [defs]. *)
Lemma resume_suffix stk stk' sp n defs s rs rs3 m d2 pc i:
  writeback_at P tf.(fn_code) n defs s (sn_loop sn) ->
  (forall r, In r defs -> Ple r mr) ->
  f.(fn_code)!pc = Some i -> xneeds opts i = true -> xstore opts i = None -> List.incl defs (service_defs (live_after live pc) i) -> In s (successors_instr i) ->
  match_stackframes stk stk' ->
  others_ready d2 u -> vready (d2 u) -> vu_status (d2 u) <> st_busy ->
  (forall r, Regset.In r (L s) -> In r defs -> rs3 # r = rs # r) ->
  (forall r, Regset.In r (L s) -> ~ In r defs -> (vu_regs (d2 u)) # r = rs # r) ->
  (forall r, keeps r -> rs3 # r = rs # r) ->
  exists s2',
     Plus TL (State stk' tf sp n rs3 m, d2) E0 s2'
  /\ match_states bf (State stk f sp s rs m) s2'.
Proof.
  intros WB B C NU XN SD SUCC MS OR RY NB IN OUT KP.
  destruct (exec_writeback_pending id f tf env live upcalls sn HW stk' sp n defs s rs3 m d2 WB RY (fun r IN => service_on _ _ r C NU XN (or_intror (SD r IN))) B)
    as (rs4 & d3 & S & B4 & O3 & ST3 & CM3 & PC3 & IN3 & OUT3).
  eapply succ_small; eauto. eapply succ_le; eauto.
  exists (pending id f tf sn stk' sp rs4 m, d3). split; auto.
  eapply ms_hw with (h := s) (x := xhead (d3 u) s); eauto.
  - eapply others_ready_same; eauto.
  - right; left. split; [congruence|]. auto.
  - eapply resume_head; eauto.
  - apply vprefix_refl.
  - intros r LR. cbn. destruct (In_dec peq r defs).
    + rewrite IN3; auto.
    + rewrite OUT3; auto.
  - intros r K. rewrite (B4 r (keep_below r K)). auto.
Qed.

#[local] Hint Extern 1 (List.incl _ (service_defs _ _)) => first [apply List.incl_refl | intros ? []] : core.

(** A definition by the CPU is made by the stub too. *)
Lemma keep_set (rs3 rs: regset) d v r: (keeps r -> rs3 # r = rs # r) -> keeps r -> (rs3 # d <- v) # r = (rs # d <- v) # r.
Proof. intros E K. rewrite !Regmap.gsspec. destruct (peq r d); auto. Qed.

Lemma ready_upcall x: vu_status x = st_upcall -> vu_cmd x = cmd_none -> vready x.
Proof. intros A B. split; auto. rewrite A. unfold st_upcall, st_busy. lia. Qed.

Lemma ros_address_agree (g: RTL.genv) ros (rs1 rs2: regset):
  (forall r, ros = inl r -> rs1 # r = rs2 # r) -> ros_address g ros rs1 = ros_address g ros rs2.
Proof. intros A. destruct ros; cbn; auto. Qed.

Ltac after_tac AFTER :=
  eapply AFTER; eauto;
  try solve [cbn; auto | cbn; intro; subst; auto with coqlib
            | cbn; intros [? | []]; subst; auto with coqlib].

(** A source step at [pc] that does not stop the chain: inside the block
    (no target step), or at its end (the unit runs the block). *)
Lemma hw_block stk sp pc rs m t s' stk' rs' d h fuel first cenv cd nb x:
  match_stackframes stk stk' ->
  others_ready d u -> unit_atf (d u) f h -> sts!h <> None ->
  vprefix opts ff m bf true (PTree.empty _) O nb0 (xhead (d u) h) fuel first cenv cd nb x ->
  vu_pc x = pc ->
  agree (L pc) (vu_regs x) rs ->
  (forall r, keeps r -> rs' # r = rs # r) ->
  wt_regset env rs ->
  ckind opts ff fuel first cenv cd nb pc <> KStop ->
  RTL.step ge (State stk f sp pc rs m) t s' ->
  exists i' s2', (Plus TL (pending id f tf sn stk' sp rs' m, d) t s2'
                  \/ (Star TL (pending id f tf sn stk' sp rs' m, d) t s2' /\ (i' < fuel)%nat))
              /\ match_states i' s' s2'.
Proof.
  intros MS OR UA HD PF PC AG KP WTRS NS STEP.
  destruct (vprefix_exits opts NOMEM ff (pc_width ff) _ _ _ _ _ _ _ _ _ _ _ _ _ PF eq_refl)
    as (BX & CX & RX & _).
  cbn [vu_cmd vu_ret xhead] in CX, RX.
  assert (EXITS: forall s, In s (cexits opts ff (pc_width ff) fuel first cenv cd nb pc) -> sts!s <> None).
  { intros s IN. eapply exit_head; eauto. rewrite PC; auto. }
  assert (CYCLE: forall x', vchain opts ff m fuel first cenv cd nb x x' ->
            exists d2, Plus TL (pending id f tf sn stk' sp rs' m, d) E0 (pending id f tf sn stk' sp rs' m, d2)
                    /\ others_same id d d2 /\ d2 u = vnorm nw x').
  { intros x' CH. eapply exec_cycle; eauto. eapply vprefix_chain; eauto. }
  destruct (step_code _ _ _ _ _ _ _ _ STEP) as (i & C).
  assert (USES: forall r, In r (instr_uses i) -> (vu_regs x) # r = rs # r).
  { intros r IN. apply AG. eapply livein_uses; eauto. }
  assert (AFTER: forall s r, In s (successors_instr i) ->
                 Regset.In r (L s) -> ~ instr_kills i r -> (vu_regs x) # r = rs # r).
  { intros s0 r SUCC IN NK. apply AG. eapply livein_after; eauto. eapply livein_succ; eauto. }
  destruct (ckind opts ff fuel first cenv cd nb pc) as [| |fuel' cenv' cd' nb'] eqn:K.
  - congruence.
  - (* the step ends the chain: the unit runs the block in one cycle *)
    assert (NATIVE: xneeds opts i = false -> (forall o, i <> Ireturn o) ->
      exists i' s2', (Plus TL (pending id f tf sn stk' sp rs' m, d) t s2'
                      \/ (Star TL (pending id f tf sn stk' sp rs' m, d) t s2' /\ (i' < fuel)%nat))
                  /\ match_states i' s' s2').
    { intros NU NR.
      destruct (native_tick stk sp pc rs m t s' x i STEP C NU NR BX PC AG)
        as (pc' & rs2 & x' & -> & -> & T & PC' & B' & C' & R' & AG').
      generalize (ckind_step opts NOMEM ff (pc_width ff) fuel first cenv cd nb x m x' BX T).
      rewrite PC, K. intros EX. specialize (EX B'). rewrite PC' in EX.
      destruct (CYCLE x') as (d2 & S2 & O2 & E2).
      { eapply vchain_end; eauto. rewrite PC; auto. }
      exists bf, (pending id f tf sn stk' sp rs' m, d2). split. left. exact S2.
      eapply ms_hw with (h := pc') (x := xhead (d2 u) pc'); eauto.
      - eapply others_ready_same; eauto.
      - left. rewrite E2. cbn. split; auto. split; [congruence|auto].
      - apply vprefix_refl.
      - cbn. rewrite E2. cbn. apply nregs_agree; auto. eapply native_wt; eauto.
      - intros r Kr. rewrite KP by auto. symmetry. exact (native_keep _ _ _ _ _ _ _ _ _ _ STEP C NU r Kr). }
    assert (UPC: xneeds opts i = true -> xstore opts i = None ->
      exists exec rs3 d2,
         Plus TL (pending id f tf sn stk' sp rs' m, d) E0 (State stk' tf sp exec rs3 m, d2)
      /\ exec_at P tf.(fn_code) (live_after live pc) i exec (sn_loop sn)
      /\ others_ready d2 u /\ vready (d2 u) /\ vu_status (d2 u) <> st_busy
      /\ (forall r, (vu_regs x) # r = rs # r -> (vu_regs (d2 u)) # r = rs # r)
      /\ (forall r, In r (instr_uses i) -> rs3 # r = rs # r)
      /\ (forall r, In r (service_uses (live_after live pc) i) -> rs3 # r = rs # r)
      /\ (forall r, keeps r -> rs3 # r = rs # r)).
    { intros NU XN.
      set (x2 := mkvunit st_upcall (vu_cmd x) (vu_pc x) (vu_ret x) (vu_regs x)).
      assert (T: xtick opts ff m x x2) by (apply xtick_upcall with i; auto; rewrite PC; exact C).
      destruct (CYCLE x2) as (d2 & S2 & O2 & E2).
      { eapply vchain_end; eauto. rewrite PC; auto. }
      assert (RG2: forall r, (vu_regs x) # r = rs # r -> (vu_regs (d2 u)) # r = rs # r).
      { intros r E. rewrite E2. cbn. apply nregs_agree1; auto. }
      assert (SU: forall r, In r (service_uses (live_after live pc) i) -> (vu_regs (d2 u)) # r = rs # r).
      { intros r IN. unfold service_uses in IN. rewrite nodup_regs_in in IN. apply in_app_or in IN.
        apply RG2.
        { destruct IN as [IN|IN].
          - apply USES; auto.
          - destruct i; try contradiction. apply filter_In in IN as [IN NE].
            apply negb_true_iff, Pos.eqb_neq in NE.
            apply AG. eapply livein_after; [exact C | apply elements_in; exact IN | cbn; auto]. }
      }
      assert (TYU: forall r, In r (service_uses (live_after live pc) i) -> Val.has_type (vu_regs (d2 u)) # r (env r)).
      { intros r IN. rewrite SU by auto. apply WTRS. }
      destruct (upcall_service sp pc i m stk' rs' d2) as (exec & rs3 & S3 & EX & IN3 & KP3); auto.
      { rewrite E2. reflexivity. }
      { rewrite E2. cbn. exact CX. }
      { rewrite E2. cbn. exact PC. }
      assert (ALL3: forall r, In r (service_uses (live_after live pc) i) -> rs3 # r = rs # r).
      { intros r IN. destruct (kept (hkeep f upcalls) r) eqn:Kr.
        - rewrite KP3, KP; auto.
        - rewrite IN3; auto. rewrite Kr. discriminate. }
      exists exec, rs3, d2. split.
      { eapply plus_trans. exact S2. exact S3. reflexivity. }
      split; auto. split. eapply others_ready_same; eauto.
      split. apply ready_upcall; rewrite E2; cbn; auto.
      split. rewrite E2. cbn. unfold st_upcall, st_busy. lia.
      split; auto. split.
      - intros r IN. assert (IN': In r (service_uses (live_after live pc) i)). 2: { apply ALL3; auto. }
        unfold service_uses. rewrite nodup_regs_in. apply in_or_app; auto.
      - split; [exact ALL3|]. intros r Kr. rewrite KP3, KP; auto. }
    pose proof STEP as STEP0.
    inv STEP; match goal with H: (fn_code f)!_ = Some _ |- _ => rewrite C in H; inv H end;
    try (match goal with H: Genv.find_funct ge _ = Some _ |- _ => rename H into FF end);
    try (match goal with H: Mem.free _ _ _ _ = Some _ |- _ => rename H into FR end).
    + (* Inop *)
      apply NATIVE; [reflexivity | congruence].
    + (* Iop *)
      destruct (tr_opx opts op args) as [e|] eqn:TR.
      * apply NATIVE; [cbn; rewrite TR; auto | congruence].
      * assert (NU: xneeds opts (Iop op args res pc') = true) by (cbn; rewrite TR; auto).
        destruct (UPC NU ltac:(first [reflexivity | exact XN])) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _ & K3).
        edestruct (resume_suffix stk stk' sp k (res :: nil) pc' (rs # res <- v) (rs3 # res <- v) m d2)
          as (s2' & S' & M'); eauto.
        -- intros r [<- | []]. eapply max_reg_function_def; eauto; reflexivity.
        -- cbn; auto.
        -- intros r _ [<- | []]. rewrite !Regmap.gss; auto.
        -- intros r IN NIN. assert (r <> res) by (intro; subst; apply NIN; auto with coqlib).
           rewrite Regmap.gso by auto. apply RG2. after_tac AFTER.
        -- intros r Kr. apply keep_set; auto.
        -- exists bf, s2'. split; [left|exact M'].
           eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Iop. exact CE.
           rewrite (regs_agree_list _ rs) by auto. eauto.
           apply plus_star; eauto. reflexivity. reflexivity.
    + (* Iload *)
      destruct (tr_loadx opts chunk addr args) as [e|] eqn:TR.
      { apply NATIVE; [cbn; rewrite TR; auto | congruence]. }
      match type of C with _ = Some ?i => assert (NU: xneeds opts i = true) by (cbn; rewrite TR; auto) end.
      destruct (UPC NU ltac:(first [reflexivity | exact XN])) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _ & K3).
      edestruct (resume_suffix stk stk' sp k (dst :: nil) pc' (rs # dst <- v) (rs3 # dst <- v) m d2)
        as (s2' & S' & M'); eauto.
      * intros r [<- | []]. eapply max_reg_function_def; eauto; reflexivity.
      * cbn; auto.
      * intros r _ [<- | []]. rewrite !Regmap.gss; auto.
      * intros r IN NIN. assert (r <> dst) by (intro; subst; apply NIN; auto with coqlib).
        rewrite Regmap.gso by auto. apply RG2. after_tac AFTER.
      * intros r Kr. apply keep_set; auto.
      * exists bf, s2'. split; [left|exact M'].
        eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Iload. exact CE.
        rewrite (regs_agree_list _ rs) by auto. eauto. eauto.
        apply plus_star; eauto. reflexivity. reflexivity.
    + (* Istore *)
      destruct (xstore opts (Istore chunk addr args src pc')) as [[[[[[ch0 a0] args0] src0] s0] ea]|] eqn:XN.
      { (* the unit posts the store; the adapter performs it at the next poll *)
        destruct (xstore_inv _ _ _ _ _ _ _ _ XN) as (EI & _ & NU). inv EI.
        match goal with X: eval_addressing _ _ _ _ = Some ?va, Y: Mem.storev _ _ ?va _ = Some _ |- _ =>
          rename X into EA; rename Y into STO; rename va into va0 end.
        set (x2 := mkvunit st_idle (vu_cmd x) (vu_pc x) va0 (vu_regs x)).
        assert (T: xtick opts ff m x x2).
        { eapply xtick_store; [exact BX | exact C | exact XN |].
          rewrite (regs_agree_list _ rs) by (intros; apply USES; cbn; auto).
          rewrite <- (storex_indep _ _ _ _ _ _ _ _ XN ge sp). exact EA. }
        destruct (CYCLE x2) as (d2 & S2 & O2 & E2).
        { eapply vchain_end; eauto. }
        assert (RG2: forall r, (vu_regs x) # r = rs # r -> (vu_regs (d2 u)) # r = rs # r).
        { intros r E. rewrite E2. cbn. apply nregs_agree1; auto. }
        destruct (exec_store id f tf env live upcalls sn HW stk' sp rs' m d2 ch0 src0 s0 m')
          as (rs3 & S3 & B3).
        { rewrite E2. reflexivity. }
        { rewrite E2. cbn. exact CX. }
        { rewrite E2. unfold xposted, vnorm, x2. cbn [vu_status vu_pc].
          destruct (zeq st_idle st_idle); [|congruence]. rewrite C. unfold xinfo. rewrite XN. reflexivity. }
        { rewrite RG2 by (apply USES; cbn; auto). rewrite E2. exact STO. }
        exists bf, (pending id f tf sn stk' sp rs3 m',
                    vupd d2 u (mkvunit st_idle cmd_resume s0 (vu_ret (d2 u)) (vu_regs (d2 u)))).
        split. { left. eapply plus_trans. exact S2. exact S3. reflexivity. }
        eapply ms_hw with (h := s0)
          (x := xhead (vupd d2 u (mkvunit st_idle cmd_resume s0 (vu_ret (d2 u)) (vu_regs (d2 u))) u) s0); eauto.
        - intros u' N. rewrite vupd_other by auto. rewrite O2 by auto. apply OR; auto.
        - right; left. rewrite vupd_same. cbn. split; [unfold st_idle, st_busy; lia | auto].
        - eapply resume_head; [exact C | exact NU | cbn; auto].
        - apply vprefix_refl.
        - rewrite vupd_same. cbn. intros r IN. apply RG2. after_tac AFTER.
        - intros r Kr. rewrite (B3 r (keep_below r Kr)). auto. }
      match type of C with _ = Some ?i => assert (NU: xneeds opts i = true) by reflexivity end.
      destruct (UPC NU ltac:(first [reflexivity | exact XN])) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _ & K3).
      edestruct (resume_suffix stk stk' sp k nil pc' rs rs3 m' d2) as (s2' & S' & M'); eauto.
      * intros r [].
      * cbn; auto.
      * intros r IN _. apply RG2. after_tac AFTER.
      * exists bf, s2'. split; [left|exact M'].
        eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Istore. exact CE.
        rewrite (regs_agree_list _ rs) by (intros; apply U3; cbn; auto). eauto.
        rewrite U3 by (cbn; auto). eauto.
        apply plus_star; eauto. reflexivity. reflexivity.
    + (* Icall *)
      match type of C with _ = Some ?i => assert (NU: xneeds opts i = true) by reflexivity end.
      destruct (UPC NU ltac:(first [reflexivity | exact XN])) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & SV3 & K3).
      destruct (find_function_translated _ fd FF) as (tfd & TF & MF).
      exists O. eexists (Callstate (Stackframe res tf sp k rs3 :: stk') _ rs##args m, d2). split.
      * left. eapply plus_right. apply plus_star; exact S. tstep. eapply exec_Icall_args. exact CE.
        exact TF.
        { transitivity (ros_address tge ros rs); [reflexivity|]. apply ros_address_agree.
          intros r E; subst; symmetry; apply U3; cbn; auto. }
        rewrite (sig_preserved _ _ MF). auto.
        symmetry. apply regs_agree_list. intros r IN; apply U3. destruct ros; cbn; auto with coqlib.
        reflexivity.
      * eapply ms_call; auto.
        -- eapply msf_hw; eauto.
           intros r IN NE. apply SV3.
           unfold service_uses. rewrite nodup_regs_in. apply in_or_app. right.
           apply filter_In. split; auto. apply negb_true_iff, Pos.eqb_neq. auto.
        -- intros u'. destruct (Int.eq_dec u' u). subst; auto. apply OR2; auto.
    + (* Itailcall *)
      match type of C with _ = Some ?i => assert (NU: xneeds opts i = true) by reflexivity end.
      destruct (UPC NU ltac:(first [reflexivity | exact XN])) as (exec & rs3 & d2 & S & CE & OR2 & RD2 & NB2 & RG2 & U3 & _ & K3).
      destruct (find_function_translated _ fd FF) as (tfd & TF & MF).
      exists O. eexists (Callstate stk' _ rs##args m', d2). split.
      * left. eapply plus_right. apply plus_star; exact S. tstep. eapply exec_Itailcall_args. exact CE.
        exact TF.
        { transitivity (ros_address tge ros rs); [reflexivity|]. apply ros_address_agree.
          intros r E; subst; symmetry; apply U3; cbn; auto. }
        rewrite (sig_preserved _ _ MF). auto.
        rewrite (hd_stack _ _ _ _ _ _ _ HW). eauto.
        symmetry. apply regs_agree_list. intros r IN; apply U3. destruct ros; cbn; auto with coqlib.
        reflexivity.
      * eapply ms_call; auto.
        intros u'. destruct (Int.eq_dec u' u). subst; auto. apply OR2; auto.
    + (* Ibuiltin *)
      match type of C with _ = Some ?i => assert (NU: xneeds opts i = true) by reflexivity end.
      destruct (UPC NU ltac:(first [reflexivity | exact XN])) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _ & K3).
      assert (NS' := no_splitlong id f tf env live upcalls sn HW _ _ _ _ _ C).
      edestruct (resume_suffix stk stk' sp k (params_of_builtin_res res) pc'
                   (regmap_setres res vres rs) (regmap_setres res vres rs3) m' d2) as (s2' & S' & M'); eauto.
      * intros r IN. destruct res; cbn in IN; try contradiction.
        destruct IN as [<- | []]. eapply max_reg_function_def; eauto; reflexivity.
      * cbn; auto.
      * intros r _ IN. destruct res; cbn in IN; try contradiction.
        destruct IN as [<- | []]. cbn. rewrite !Regmap.gss; auto.
      * intros r IN NIN. destruct res; cbn in *.
        -- rewrite Regmap.gso by (intro; subst; auto). apply RG2. after_tac AFTER.
        -- apply RG2. after_tac AFTER.
        -- contradiction.
      * intros r Kr. destruct res; cbn; auto. apply keep_set; auto.
      * exists bf, s2'. split; [left|exact M'].
        eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Ibuiltin. exact CE.
        eapply eval_builtin_args_agree; eauto.
        change (Genv.to_senv tge) with (Genv.to_senv ge); eauto.
        apply plus_star; eauto. traceEq. traceEq.
    + (* Icond *)
      destruct (tr_condition cond args) as [e|] eqn:TR.
      * apply NATIVE; [cbn; rewrite TR; auto | congruence].
      * assert (NU: xneeds opts (Icond cond args ifso ifnot) = true) by (cbn; rewrite TR; auto).
        destruct (UPC NU ltac:(first [reflexivity | exact XN])) as (exec & rs3 & d2 & S & (k1 & k2 & CE & WB1 & WB2) & OR2 & RD2 & NB2 & RG2 & U3 & _ & K3).
        edestruct (resume_suffix stk stk' sp (if b then k1 else k2) nil (if b then ifso else ifnot) rs rs3 m d2)
          as (s2' & S' & M'); eauto.
        -- destruct b; auto.
        -- intros r [].
        -- destruct b; cbn; auto.
        -- intros r IN _. apply RG2. eapply AFTER; eauto; try (destruct b; cbn; auto; fail); cbn; auto.
        -- exists bf, s2'. split; [left|exact M'].
           eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Icond. exact CE.
           rewrite (regs_agree_list _ rs) by auto. eauto. reflexivity.
           apply plus_star; eauto. reflexivity. reflexivity.
    + (* Ijumptable *)
      apply NATIVE; [reflexivity | congruence].
    + (* Ireturn *)
      match type of FR with Mem.free _ ?bb _ _ = Some ?m2 => rename bb into blk; rename m2 into mret end.
      set (x2 := mkvunit st_done (vu_cmd x) (vu_pc x) (regmap_optget or Vundef (vu_regs x)) (Regmap.init Vundef)).
      assert (T: xtick opts ff m x x2) by (apply xtick_return; auto).
      destruct (CYCLE x2) as (d2 & S2 & O2 & E2).
      { eapply vchain_end; eauto. }
      assert (ST2: vu_status (d2 u) = st_done) by (rewrite E2; reflexivity).
      assert (CM2: vu_cmd (d2 u) = cmd_none) by (rewrite E2; cbn; auto).
      assert (RTY: forall k, ret_kind (fn_sig f) = Some k -> Val.has_type (vu_ret (d2 u)) (proj_xtype (xtype_of_kind k))).
      { intros k RK. rewrite (ret_kind_exact f env k (hd_exact _ _ _ _ _ _ _ HW) RK).
        rewrite E2. cbn. generalize (wt_instrs _ _ WT _ _ C). intros WI. inv WI.
        - unfold ret_kind in RK. match goal with H: sig_res (fn_sig f) = Xvoid |- _ => rewrite H in RK end. discriminate.
        - cbn. rewrite (USES arg) by (cbn; auto).
          match goal with H: env arg = _ |- _ => rewrite <- H end. apply WTRS. }
      generalize (exec_done id f tf env live upcalls sn HW stk' (Vptr blk Ptrofs.zero) rs' m d2 blk mret
                    ST2 CM2 RTY eq_refl FR). intros DN.
      assert (RV: match ret_kind (fn_sig f) with None => Vundef | Some _ => vu_ret (d2 u) end
                  = regmap_optget or Vundef rs).
      { rewrite E2. cbn. generalize (wt_instrs _ _ WT _ _ C). intros WI. inv WI.
        - unfold ret_kind. match goal with H: sig_res (fn_sig f) = Xvoid |- _ => rewrite H end. auto.
        - unfold ret_kind. destruct (sig_res (fn_sig f)); try congruence; cbn;
          apply (USES arg); cbn; auto. }
      rewrite RV in DN.
      exists O, (Returnstate stk' (regmap_optget or Vundef rs) mret, d2). split.
      * left. eapply plus_trans. exact S2. exact DN. reflexivity.
      * constructor; auto. intros u'. destruct (Int.eq_dec u' u).
        -- subst. split. rewrite ST2. unfold st_done, st_busy. lia. auto.
        -- rewrite O2 by auto. apply OR; auto.
  - (* the step continues the chain: the unit stays at the head *)
    destruct (ckind_next_native ff _ _ _ _ _ _ _ _ _ _ i K C) as (NU & NR).
    destruct (native_tick stk sp pc rs m t s' x i STEP C NU NR BX PC AG)
      as (pc' & rs2 & x' & -> & -> & T & PC' & B' & C' & R' & AG').
    assert (FL: fuel = S fuel') by (eapply ckind_next_fuel; eauto).
    rewrite <- PC in K.
    exists fuel', (pending id f tf sn stk' sp rs' m, d). split.
    + right. split. apply star_refl. lia.
    + eapply ms_hw with (x := x'); eauto. eapply vprefix_snoc; eauto.
      intros r Kr. rewrite KP by auto. symmetry. exact (native_keep _ _ _ _ _ _ _ _ _ _ STEP C NU r Kr).
Qed.

(** Any source step of a hardware function. *)
Lemma hw_step stk sp pc rs m t s' stk' rs' d h fuel first cenv cd nb x:
  match_stackframes stk stk' ->
  others_ready d u -> unit_atf (d u) f h -> sts!h <> None ->
  vprefix opts ff m bf true (PTree.empty _) O nb0 (xhead (d u) h) fuel first cenv cd nb x ->
  vu_pc x = pc ->
  agree (L pc) (vu_regs x) rs ->
  (forall r, keeps r -> rs' # r = rs # r) ->
  wt_regset env rs ->
  RTL.step ge (State stk f sp pc rs m) t s' ->
  exists i' s2', (Plus TL (pending id f tf sn stk' sp rs' m, d) t s2'
                  \/ (Star TL (pending id f tf sn stk' sp rs' m, d) t s2' /\ (i' < fuel)%nat))
              /\ match_states i' s' s2'.
Proof.
  intros MS OR UA HD PF PC AG KP WTRS STEP.
  destruct (ckind opts ff fuel first cenv cd nb pc) eqn:K.
  2, 3: eapply hw_block; eauto; congruence.
  (* the chain stops before [pc]: the unit catches up first, then [pc] is a head *)
  destruct (vprefix_exits opts NOMEM ff (pc_width ff) _ _ _ _ _ _ _ _ _ _ _ _ _ PF eq_refl)
    as (BX & CX & RX & _).
  cbn [vu_cmd vu_ret xhead] in CX, RX.
  assert (HP: sts!pc <> None).
  { eapply exit_head; eauto. rewrite PC. eapply ckind_stop_exit; eauto. }
  destruct (exec_cycle id f tf env live upcalls sn HW stk' sp rs' m d h x UA HD) as (d1 & S1 & O1 & E1).
  { eapply vprefix_chain; eauto. apply vchain_stop. rewrite PC; auto. }
  destruct (step_code _ _ _ _ _ _ _ _ STEP) as (i & C).
  edestruct (hw_block stk sp pc rs m t s' stk' rs' d1 pc bf true (PTree.empty _) O nb0 (xhead (d1 u) pc))
    as (i' & s2' & ST & M); eauto.
  - eapply others_ready_same; eauto.
  - left. rewrite E1. repeat split; auto.
  - apply vprefix_refl.
  - cbn. rewrite E1. cbn. apply nregs_agree; auto.
  - unfold block_fuel, memo1. eapply ckind_fresh; eauto.
  - exists i', s2'. split; auto. left.
    destruct ST as [P2 | [S2 _]].
    + eapply plus_trans; eauto.
    + eapply plus_star_trans; eauto.
Qed.

(** ** Entry: the prologue, then START *)

Lemma live_pro n l:
  pro_at f.(fn_code) n l (fast_entry f) ->
  forall r, Regset.In r (L (fast_entry f)) -> Regset.In r (L n) \/ In r (List.map fst l).
Proof.
  revert n. induction l as [|[r0 op] l IH]; intros n PR r IN; cbn in PR.
  - subst n. auto.
  - destruct PR as (n' & C & PR). destruct (IH n' PR r IN) as [IN' | IN'].
    + destruct (peq r r0).
      * subst. right. cbn. auto.
      * left. eapply livein_after; eauto. eapply livein_succ; eauto. cbn; auto. all: cbn; auto.
    + right. cbn. auto.
Qed.

Lemma pro_spec: pro_at f.(fn_code) f.(fn_entrypoint) (fst (prologue_of f)) (fast_entry f).
Proof. unfold fast_entry, prologue_of. apply prologue_spec. Qed.

Lemma send_start stk stk' sp rs m d send:
  match_stackframes stk stk' -> all_ready d ->
  writes_at P tf.(fn_code) send
    (nodup_regs (f.(fn_params) ++ live_at_entry f live ++ List.map fst (fst (prologue_of f)))) (sn_start sn) ->
  exists s2', Plus TL (State stk' tf sp send rs m, d) E0 s2'
           /\ match_states bf (State stk f sp (fast_entry f) rs m) s2'.
Proof.
  intros MS AR W.
  destruct (hd_shape _ _ _ _ _ _ _ HW) as [_ STA _ _ _ _ _ _ _].
  set (l := nodup_regs (f.(fn_params) ++ live_at_entry f live ++ List.map fst (fst (prologue_of f)))) in *.
  assert (entry_on: forall r, In r l -> on_bus opts f r = true).
  { intros r IN. unfold on_bus, stub_regs. rewrite (hd_live _ _ _ _ _ _ _ HW).
    match goal with |- context [in_dec peq r ?l0] => destruct (in_dec peq r l0) as [|NI]; [apply orb_true_r|] end.
    exfalso. apply NI. rewrite nodup_regs_in. apply in_or_app. left. apply nodup_regs_in. exact IN. }
  destruct (exec_writes id f tf env live upcalls sn HW stk' sp l send (sn_start sn) rs m d W (AR u) entry_on)
    as (rs1 & d1 & S1 & B1 & O1 & ST1 & CM1 & PC1 & RT1 & IN1 & OUT1).
  { intros r IN. unfold l in IN. rewrite nodup_regs_in in IN. apply in_app_or in IN.
    destruct IN as [IN|IN]. apply max_reg_function_params; auto.
    apply (hd_live_bounded _ _ _ _ _ _ _ HW). rewrite app_assoc. apply in_or_app. left. exact IN. }
  destruct (exec_wconst id f tf env live upcalls sn HW stk' sp (sn_start sn)
              (kreg_index KRcmd) cmd_start (sn_loop sn) rs1 m d1 _ STA (bus_ctl f (kreg_index KRcmd) ltac:(cbn; lia)) ltac:(split; [rewrite ST1; exact (proj1 (AR u)) | rewrite CM1; exact (proj2 (AR u))]) (vwrite_cmd _ _ (Int64.repr cmd_start) cmd_start_small))
    as (rs2 & S2 & B2).
  destruct (exec_loop id f tf env live upcalls sn HW stk' sp rs2 m
              (vupd d1 (uid_of id) (mkvunit (vu_status (d1 u)) (Int64.unsigned (Int64.repr cmd_start))
                                            (vu_pc (d1 u)) (vu_ret (d1 u)) (vu_regs (d1 u)))))
    as (rs3 & S3 & B3).
  eexists. split.
  - eapply star_plus_trans. exact S1. eapply plus_trans. exact S2. exact S3. reflexivity. reflexivity.
  - eapply ms_hw with (h := fast_entry f)
      (x := xhead (vupd d1 (uid_of id) (mkvunit (vu_status (d1 u)) (Int64.unsigned (Int64.repr cmd_start))
                                            (vu_pc (d1 u)) (vu_ret (d1 u)) (vu_regs (d1 u))) u) (fast_entry f)); eauto.
    + intros u' N. rewrite vupd_other, O1; auto.
    + right; right. rewrite vupd_same; cbn. split.
      rewrite ST1. destruct (AR u) as [A _]; auto.
      split; [reflexivity | auto].
    + apply (fast_entry_in_n opts NOMEM NOFPU f CHECK).
    + apply vprefix_refl.
    + intros r IN. cbn. rewrite vupd_same; cbn. apply IN1.
      unfold l. rewrite nodup_regs_in.
      destruct (live_pro (fn_entrypoint f) (fst (prologue_of f)) pro_spec r IN) as [IN'|IN'].
      * apply in_or_app. right. apply in_or_app. left. unfold live_at_entry. apply elements_in. exact IN'.
      * apply in_or_app. right. apply in_or_app. right. exact IN'.
    + intros r K. assert (Kr := keep_below r K). rewrite (B3 r Kr), (B2 r Kr). auto.
Qed.

Lemma hw_entry_pro stk stk' sp rs m d l send:
  match_stackframes stk stk' -> all_ready d ->
  pro_at f.(fn_code) f.(fn_entrypoint) l (fast_entry f) ->
  pro_at tf.(fn_code) tf.(fn_entrypoint) l send ->
  writes_at P tf.(fn_code) send
    (nodup_regs (f.(fn_params) ++ live_at_entry f live ++ List.map fst (fst (prologue_of f)))) (sn_start sn) ->
  exists i' s2', Star TL (State stk' tf sp tf.(fn_entrypoint) rs m, d) E0 s2'
              /\ match_states i' (State stk f sp f.(fn_entrypoint) rs m) s2'.
Proof.
  intros MS AR PF PT W. destruct l as [|ro l].
  - cbn in PF, PT. rewrite PF, PT.
    destruct (send_start stk stk' sp rs m d send MS AR W) as (s2' & S & M).
    exists bf, s2'. split; auto. apply plus_star; auto.
  - exists O, (State stk' tf sp tf.(fn_entrypoint) rs m, d). split. apply star_refl.
    eapply ms_pro; eauto. congruence.
Qed.

Lemma hw_entry stk vf args m stk' d m' b:
  match_stackframes stk stk' -> all_ready d ->
  Genv.find_funct tge vf = Some (Internal tf) ->
  Val.has_argtype_list args f.(fn_sig).(sig_args) ->
  Mem.alloc m 0 f.(fn_stacksize) = (m', b) ->
  exists i' s2', Plus TL (Callstate stk' vf args m, d) E0 s2'
           /\ match_states i' (State stk f (Vptr b Ptrofs.zero) f.(fn_entrypoint) (init_regs args f.(fn_params)) m') s2'.
Proof.
  intros MS AR TF AT AL.
  destruct (hd_shape _ _ _ _ _ _ _ HW) as [(send & PRO & SEND) _ _ _ _ _ _ _ _].
  destruct (hw_entry_pro stk stk' (Vptr b Ptrofs.zero) (init_regs args f.(fn_params)) m' d _ send MS AR
              pro_spec PRO SEND) as (i' & s2' & S & M).
  exists i', s2'. split; auto.
  eapply plus_left. tstep. econstructor. exact TF. rewrite (hd_sig _ _ _ _ _ _ _ HW); exact AT. rewrite (hd_stack _ _ _ _ _ _ _ HW); eauto.
  rewrite (hd_params _ _ _ _ _ _ _ HW). exact S. reflexivity.
Qed.

Lemma pro_step stk stk' sp n n' r op l send rs m d t s':
  match_stackframes stk stk' -> all_ready d ->
  pro_at f.(fn_code) n ((r, op) :: l) (fast_entry f) ->
  pro_at tf.(fn_code) n' ((r, op) :: l) send ->
  writes_at P tf.(fn_code) send
    (nodup_regs (f.(fn_params) ++ live_at_entry f live ++ List.map fst (fst (prologue_of f)))) (sn_start sn) ->
  RTL.step ge (State stk f sp n rs m) t s' ->
  exists i' s2', Plus TL (State stk' tf sp n' rs m, d) t s2' /\ match_states i' s' s2'.
Proof.
  intros MS AR (n1 & C & PF) (n1' & C' & PT) W STEP.
  inv STEP; match goal with H: (fn_code f)!n = Some _ |- _ => rewrite C in H; inv H end.
  destruct l as [|ro l'].
  - cbn in PF, PT. subst.
    edestruct (send_start stk stk' sp (rs # res <- v) m d send MS AR W) as (s2' & S & M).
    exists bf, s2'. split; auto.
    eapply plus_left. tstep. eapply exec_Iop. exact C'. rewrite eval_op_tge. eauto.
    apply plus_star; exact S. reflexivity.
  - eexists O, (State stk' tf sp _ _ m, d). split.
    + apply plus_one. tstep. eapply exec_Iop. exact C'. rewrite eval_op_tge. eauto.
    + eapply ms_pro; eauto. congruence.
Qed.

Lemma hw_return stk stk' res sp pc rs rs' n sig ros args k v m d:
  f.(fn_code)!n = Some (Icall sig ros args res pc) ->
  writeback_at P tf.(fn_code) k (res :: List.filter (fun r => negb (Pos.eqb r res)) (live_after live n)) pc (sn_loop sn) ->
  (forall r, In r (live_after live n) -> r <> res -> rs' # r = rs # r) ->
  (forall r, keeps r -> r <> res -> rs' # r = rs # r) ->
  match_stackframes stk stk' -> all_ready d ->
  exists i' s2', Plus TL (Returnstate (Stackframe res tf sp k rs' :: stk') v m, d) E0 s2'
           /\ match_states i' (State stk f sp pc (rs # res <- v) m) s2'.
Proof.
  intros C WB FR KF MS AR.
  assert (INF: forall r, In r (List.filter (fun r => negb (Pos.eqb r res)) (live_after live n)) <->
                         In r (live_after live n) /\ r <> res).
  { intros r. rewrite filter_In. rewrite negb_true_iff, Pos.eqb_neq. tauto. }
  edestruct (resume_suffix stk stk' sp k (res :: List.filter (fun r => negb (Pos.eqb r res)) (live_after live n))
               pc (rs # res <- v) (rs' # res <- v) m d n (Icall sig ros args res pc)) as (s2' & S' & M'); eauto.
  - intros r [<- | IN]. eapply max_reg_function_def; eauto; reflexivity.
    apply INF in IN. eapply saved_bounded; [exact C | reflexivity | reflexivity | apply IN].
  - cbn; auto.
  - intros u' _. apply AR.
  - destruct (AR u); auto.
  - intros r _ [<- | IN]. rewrite !Regmap.gss; auto.
    apply INF in IN. destruct IN as [IN NE]. rewrite !Regmap.gso by auto. apply FR; auto.
  - intros r IN NIN. exfalso. apply NIN.
    assert (LA: In r (live_after live n)).
    { unfold live_after. apply elements_in. eapply livein_succ; eauto. cbn; auto. }
    destruct (peq r res). left; auto. right. apply INF; auto.
  - intros r Kr. rewrite !Regmap.gsspec. destruct (peq r res); auto.
  - exists bf, s2'. split; auto. eapply plus_left. tstep. constructor. apply plus_star; eauto. reflexivity.
Qed.

End HWSTEP.

(** ** Simulation of every source step *)

Lemma step_sim i s1 t s1' s2:
  (forall stk f sp pc rs m env, s1 = State stk f sp pc rs m -> type_function f = OK env -> wt_regset env rs) ->
  RTL.step ge s1 t s1' -> match_states i s1 s2 ->
  exists i' s2', (Plus TL s2 t s2' \/ (Star TL s2 t s2' /\ (i' < i)%nat)) /\ match_states i' s1' s2'.
Proof.
  intros WTS STEP MS. inv MS.
  - (* a function that runs on the CPU *)
    exists O. inv STEP.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Inop; eauto. constructor; auto.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Iop; eauto. eauto.
      constructor; auto.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Iload; eauto. eauto.
      constructor; auto.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Istore; eauto. eauto.
      constructor; auto.
    + edestruct find_function_translated as (tfd & TF & MF); eauto.
      eexists; split. left. apply plus_one. tstep. eapply exec_Icall; eauto.
      rewrite (sig_preserved _ _ MF); auto.
      constructor; auto. constructor; auto.
    + edestruct find_function_translated as (tfd & TF & MF); eauto.
      eexists; split. left. apply plus_one. tstep. eapply exec_Itailcall; eauto.
      rewrite (sig_preserved _ _ MF); auto.
      constructor; auto.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Ibuiltin; eauto.
      constructor; auto.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Icond; eauto. constructor; auto.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Ijumptable; eauto. constructor; auto.
    + eexists; split. left. apply plus_one. tstep. eapply exec_Ireturn; eauto. constructor; auto.
  - (* calls *)
    inv STEP.
    + edestruct find_function_translated as (tfd & TF & MF); eauto. inv MF.
      * exists O. eexists; split. left. apply plus_one. tstep. eapply exec_function_internal; eauto. constructor; auto.
      * edestruct hw_entry as (i' & s2' & S & M); eauto.
    + edestruct find_function_translated as (tfd & TF & MF); eauto. inv MF.
      exists O. eexists; split. left. apply plus_one. tstep.
      eapply exec_function_external; eauto. change (Genv.to_senv tge) with (Genv.to_senv ge); eauto.
      constructor; auto.
  - (* returns *)
    inv STEP. match goal with H: match_stackframes (_ :: _) _ |- _ => inv H end.
    + exists O. eexists; split. left. apply plus_one. tstep. constructor. constructor; auto.
    + edestruct hw_return as (i' & s2' & S & M); eauto.
  - (* the prologue of a hardware function *)
    destruct l as [|[r op] l]; [congruence|].
    edestruct pro_step as (i' & s2' & S & M); eauto.
  - (* hardware functions *)
    eapply hw_step; eauto. eapply WTS; eauto. eapply hd_tf; eauto.
Qed.

End WITH_SE.

(** ** The forward simulation *)

Hypothesis SKEL: erase_program p = erase_program tp.

Theorem split_fast_fsim:
  forward_simulation cc_ready cc_ready
    (restrict (reserve_mmio (RTL.semantics p)) wt_c wt_c (pt_inv p))
    (vproduct_fp opts units tp).
Proof.
  constructor.
  eapply Forward_simulation with (fsim_order := lt)
                                 (fsim_match_states := fun se1 _ _ (i: nat) s1 s2 => match_states se1 i s1 s2).
  - cbn. exact SKEL.
  - intros se1 se2 w Hse VALID. cbn in Hse. subst se2. constructor.
    + (* valid queries *)
      intros q1 [q2 d] [Hq _]. cbn in Hq. subst q2. cbn. unfold Genv.is_internal.
      destruct (funct_translated se1 (cq_vf q1)) as [|fd tfd MF]; auto.
      inv MF; auto.
    + (* initial states *)
      intros q1 [q2 d] s1 [Hq RD] [INIT _]. cbn in Hq, RD. subst q2. cbn in INIT. inv INIT.
      edestruct find_function_translated as (tfd & TF & MF); eauto.
      exists O, (Callstate nil vf vargs m, d). split.
      * constructor. inv MF.
        -- constructor; auto.
        -- erewrite <- hd_sig; eauto. constructor; auto.
      * constructor. constructor. exact RD.
    + (* final states *)
      intros i s1 s2 r1 MS [FIN _]. cbn in FIN. inv FIN. inv MS. match goal with H: match_stackframes nil _ |- _ => inv H end.
      exists (cr r m, d). split. constructor. constructor. split; auto.
    + (* outgoing calls *)
      intros i s1 s2 q1 MS [[EXT NMMIO] _]. cbn in EXT. inv EXT. inv MS.
      edestruct find_function_translated as (tfd & TF & MF); eauto. inv MF.
      exists tt, (cq vf sg vargs m, d). split.
      { constructor. cbn. econstructor. exact TF. exact NMMIO. }
      split. { split; auto. } split. reflexivity.
      intros r1 [r2 d'] s1' [Hr RD'] [AFT _]. cbn in Hr, RD'. subst r2. inv AFT.
      exists O, (Returnstate stk' vres m', d'). split.
      * constructor. cbn. constructor.
      * constructor; auto.
    + (* steps *)
      intros s1 t s1' [STEP ([se' sg] & SI & IS1 & IS2)] i s2 MS.
      assert (WTS: forall stk f sp pc rs m env, s1 = State stk f sp pc rs m ->
                     type_function f = OK env -> wt_regset env rs).
      { intros. subst. cbn in IS1. eapply pt_state_regs; eauto. }
      exact (step_sim se1 VALID i s1 t s1' s2 WTS STEP MS).
  - apply lt_wf.
Qed.

End PRESERVATION.

(** * From [ursa_split_fast] to the simulation *)

Section SPLIT_FAST.

Variable opts: options.
Hypothesis NOMEM: o_memport opts = false.
Hypothesis NOFPU: o_fports opts = O.

(** How [ursa_split_fast] relates definitions. *)
Inductive gsplit (designs: list (kdesign * function)) (id: ident) :
          globdef fundef unit -> globdef fundef unit -> Prop :=
  | gsplit_same g: gsplit designs id g g
  | gsplit_hw f stub:
      In (HWFast.transl_function opts id f, f) designs ->
      fast_check opts f = true ->
      transl_stub_pro id f (HWFast.transl_function opts id f) (fst (prologue_of f)) = OK stub ->
      gsplit designs id (Gfun (Internal f)) (Gfun (Internal stub)).

Definition dsplit designs (a b: ident * globdef fundef unit) : Prop :=
  fst a = fst b /\ gsplit designs (fst a) (snd a) (snd b).

Lemma split_def_rel designs d d' ds:
  split_def_fast opts d = OK (d', ds) -> List.incl ds designs -> dsplit designs d d'.
Proof.
  destruct d as [id g]. unfold split_def_fast.
  destruct g as [[f|ef]|v].
  2, 3: intros S INC; injection S; intros; subst; split; auto; constructor.
  destruct (is_hardware_function id).
  2: intros S INC; injection S; intros; subst; split; auto; constructor.
  destruct (fast_check opts f) eqn:CK.
  2: intros S; discriminate.
  change (negb true) with false. cbv iota.
  destruct (transl_stub_pro id f (HWFast.transl_function opts id f) (fst (prologue_of f))) as [stub|msg] eqn:T.
  2: intros S; discriminate.
  intros S INC. injection S; intros; subst. split; [reflexivity|]. cbn [fst snd].
  apply gsplit_hw; [|exact CK|exact T]. apply INC. left. reflexivity.
Qed.

Section SPLIT.

Variables (p tp: RTL.program) (designs: list (kdesign * function)).
Hypothesis DEFS: list_forall2 (dsplit designs) (prog_defs p) (prog_defs tp).
Hypothesis PUB: prog_public tp = prog_public p.
Hypothesis MAIN: prog_main tp = prog_main p.
Hypothesis MMIO_P: designs <> nil -> mmio_decls_ok p = true.
(** The units on the device: these designs, and perhaps those of other
    modules ([UrsaLink]). *)
Variable units: int -> option function.
Hypothesis UNITS: forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f.

Lemma split_defmap id: option_rel (gsplit designs id) ((prog_defmap p)!id) ((prog_defmap tp)!id).
Proof. apply (of_list_rel (gsplit designs)). exact DEFS. Qed.

Lemma split_ext id ef:
  (prog_defmap p)!id = Some (Gfun (External ef)) -> (prog_defmap tp)!id = Some (Gfun (External ef)).
Proof.
  intros E. generalize (split_defmap id). rewrite E. intros R. inv R.
  match goal with H: gsplit _ _ _ _ |- _ => inv H end; auto.
Qed.

Lemma split_mmio: designs <> nil -> mmio_decls_ok tp = true.
Proof.
  intros NE. generalize (MMIO_P NE). unfold mmio_decls_ok. rewrite !forallb_forall.
  intros OK k IN. specialize (OK k IN). unfold mmio_declared in *. cbv zeta in *.
  apply andb_prop in OK. destruct OK as [A B]. apply andb_true_intro. split.
  - destruct ((prog_defmap p)!(mmio_read_ident k)) as [[[f0|ef]|v]|] eqn:E; try discriminate.
    rewrite (split_ext _ _ E). exact A.
  - destruct ((prog_defmap p)!(mmio_write_ident k)) as [[[f0|ef]|v]|] eqn:E; try discriminate.
    rewrite (split_ext _ _ E). exact B.
Qed.

Lemma split_match_defmap id:
  option_rel (match_globdef tp opts units) ((prog_defmap p)!id) ((prog_defmap tp)!id).
Proof.
  generalize (split_defmap id). intros R. inv R; constructor.
  match goal with H: gsplit _ _ _ _ |- _ => destruct H as [g | f stub IN CK T] end.
  - destruct g; constructor. apply match_fundef_same.
  - constructor.
    destruct (transl_stub_pro_shape id f _ _ stub T)
      as (env & live & TF & TE & LV & BD & KW & LB & SG & PR & SS & sn & SH).
    apply match_fundef_hw with id env live (kd_upcalls (HWFast.transl_function opts id f)) sn. constructor; auto;
      try exact (type_function_correct _ _ TF).
    + exact (UNITS (HWFast.transl_function opts id f) f IN).
    + intros n i C NU XN. exact (fast_upcall_nodes_complete opts NOMEM NOFPU _ O n i C NU XN).
    + intros n i C IN0. eapply (fast_upcall_nodes_sound opts) with (pcw := O); [exact NOMEM | exact NOFPU | exact C | exact IN0].
    + apply split_mmio. intro E; rewrite E in IN; contradiction.
Qed.

Lemma split_skel: erase_program p = erase_program tp.
Proof.
  unfold erase_program. rewrite PUB, MAIN. f_equal.
  induction DEFS as [|[id g] l [id' g'] l' [E G] F IH]; cbn; auto.
  cbn in E, G. subst id'. f_equal; auto. f_equal.
  destruct G; auto.
Qed.

End SPLIT.

Lemma split_defs_rel ds l1 l:
  list_forall2 (fun x y => split_def_fast opts x = OK y) l1 l ->
  (forall r, In r l -> List.incl (snd r) ds) ->
  list_forall2 (dsplit ds) l1 (List.map fst l).
Proof.
  induction 1 as [|d al [d' dds] bl S F IH]; intros INCL; cbn; constructor.
  - eapply split_def_rel; eauto. apply (INCL (d', dds)); auto with coqlib.
  - apply IH. intros; apply INCL; auto with coqlib.
Qed.

(** ** The split of fast units *)

Theorem ursa_split_fast_correct_typed p tp designs units:
  ursa_split_fast opts p = OK (tp, designs) ->
  (forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f) ->
  forward_simulation cc_ready cc_ready
    (restrict (reserve_mmio (RTL.semantics p)) wt_c wt_c (pt_inv p))
    (vproduct_fp opts units tp).
Proof.
  unfold ursa_split_fast. intros H UNITS.
  destruct (mmap (split_def_fast opts) (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  cbv zeta in H.
  apply mmap_inversion in M.
  assert (DEFS: list_forall2 (dsplit (List.concat (List.map snd l))) (prog_defs p) (List.map fst l)).
  { apply split_defs_rel; auto.
    intros r IN x IX. apply in_concat. exists (snd r). split; auto. apply in_map; auto. }
  destruct (List.concat (List.map snd l)) as [|d ds] eqn:DS.
  - inv H. apply split_fast_fsim; try assumption; [|reflexivity].
    intros id. destruct ((prog_defmap tp)!id) as [g|]; constructor.
    destruct g; constructor. apply match_fundef_same.
  - destruct (negb (mmio_decls_ok p)) eqn:MP; [discriminate|].
    destruct (negb (uids_distinct (List.map (fun d0 => kd_name (fst d0)) (d :: ds)))) eqn:UD; [discriminate|].
    inv H. apply negb_false_iff in MP. apply negb_false_iff in UD.
    apply split_fast_fsim; try assumption.
    + apply split_match_defmap with (p := p) (designs := d :: ds); auto. all: try (rewrite <- DS; auto); try congruence.
    + apply split_skel with (designs := d :: ds); auto. all: try (rewrite <- DS; auto).
Qed.

Lemma ursa_split_fast_wt p tp designs:
  ursa_split_fast opts p = OK (tp, designs) -> wt_program tp -> wt_program p.
Proof.
  unfold ursa_split_fast. intros H WT.
  destruct (mmap (split_def_fast opts) (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  cbv zeta in H.
  apply mmap_inversion in M.
  assert (DEFS: list_forall2 (dsplit (List.concat (List.map snd l))) (prog_defs p) (List.map fst l)).
  { apply split_defs_rel; auto.
    intros r IN x IX. apply in_concat. exists (snd r). split; auto. apply in_map; auto. }
  destruct (List.concat (List.map snd l)) as [|d ds] eqn:DS.
  - inv H. auto.
  - destruct (negb (mmio_decls_ok p)); [discriminate|].
    destruct (negb (uids_distinct _)); [discriminate|].
    inv H. intros i f IN.
    exploit list_forall2_in_left; [exact DEFS | exact IN |].
    intros ([i' g'] & IN' & E & G).
    cbn in E, G. subst i'. inv G.
    + eapply WT; eauto.
    + match goal with H: transl_stub_pro _ _ _ _ = OK _ |- _ =>
        destruct (transl_stub_pro_shape _ _ _ _ _ H) as (env & live & TF & _) end.
      econstructor. apply type_function_correct; eauto.
Qed.

(** When there is hardware, the MMIO functions are declared in the split
    program. *)
Lemma ursa_split_fast_mmio p tp designs:
  ursa_split_fast opts p = OK (tp, designs) -> designs <> nil -> mmio_decls_ok tp = true.
Proof.
  unfold ursa_split_fast. intros H NE.
  destruct (mmap (split_def_fast opts) (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  cbv zeta in H.
  apply mmap_inversion in M.
  assert (DEFS: list_forall2 (dsplit (List.concat (List.map snd l))) (prog_defs p) (List.map fst l)).
  { apply split_defs_rel; auto.
    intros r IN x IX. apply in_concat. exists (snd r). split; auto. apply in_map; auto. }
  destruct (List.concat (List.map snd l)) as [|d ds] eqn:DS.
  - inv H. congruence.
  - destruct (negb (mmio_decls_ok p)) eqn:MP; [discriminate|].
    destruct (negb (uids_distinct (List.map (fun d0 => kd_name (fst d0)) (d :: ds)))) eqn:UD; [discriminate|].
    inv H. apply negb_false_iff in MP.
    eapply split_mmio with (p := p) (designs := d :: ds); eauto; try congruence.
    all: try (rewrite <- DS; auto).
Qed.

(** For a well-typed source program, the typing invariant is discharged
    by [source_invariant_fsim]. *)
Theorem ursa_split_fast_correct_polling_in p tp designs units:
  ursa_split_fast opts p = OK (tp, designs) ->
  (forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_fp opts units tp).
Proof.
  intros S UN WT.
  apply source_invariant_fsim with (IS := pt_inv p).
  - apply pt_reserve_preserves; auto.
  - eapply ursa_split_fast_correct_typed; eauto.
Qed.

Theorem ursa_split_fast_correct_in p tp designs units:
  ursa_split_fast opts p = OK (tp, designs) ->
  (forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_f opts units (RTL.semantics tp)).
Proof. intros S UN WT. eapply gproduct_weaken. eapply ursa_split_fast_correct_polling_in; eauto. Qed.

Lemma ursa_split_fast_units p tp designs:
  ursa_split_fast opts p = OK (tp, designs) ->
  forall kd f, In (kd, f) designs -> units_of designs (uid_of (kd_name kd)) = Some f.
Proof.
  unfold ursa_split_fast. intros H kd f IN.
  destruct (mmap (split_def_fast opts) (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  cbv zeta in H. destruct (List.concat (List.map snd l)) as [|d ds] eqn:DS.
  - inv H. contradiction.
  - destruct (negb (mmio_decls_ok p)); [discriminate|].
    destruct (negb (uids_distinct (List.map (fun d0 => kd_name (fst d0)) (d :: ds)))) eqn:UD; [discriminate|].
    inv H. apply negb_false_iff in UD. apply units_of_spec; auto.
Qed.

Theorem ursa_split_fast_correct_polling p tp designs:
  ursa_split_fast opts p = OK (tp, designs) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_fp opts (units_of designs) tp).
Proof. intros S. exact (ursa_split_fast_correct_polling_in _ _ _ _ S (ursa_split_fast_units _ _ _ S)). Qed.

Theorem ursa_split_fast_correct p tp designs:
  ursa_split_fast opts p = OK (tp, designs) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_f opts (units_of designs) (RTL.semantics tp)).
Proof. intros S. exact (ursa_split_fast_correct_in _ _ _ _ S (ursa_split_fast_units _ _ _ S)). Qed.

End SPLIT_FAST.
