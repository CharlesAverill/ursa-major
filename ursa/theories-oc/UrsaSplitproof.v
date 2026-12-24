(** * Correctness of the hardware/software split (the central lemma)

    For an RTL program [p] that [ursa_split] turns into [tp] (hardware
    functions replaced by their stubs), the open semantics of [p] is
    simulated by the device product of [tp] with the value-level units
    that run the hardware functions:

<<
    forward_simulation cc_ready cc_ready
      (reserve_mmio (RTL.semantics p))
      (vproduct_t (units_of designs) (RTL.semantics tp))
>>

    The source may not call the MMIO functions itself ([reserve_mmio]).
    Every source step is matched by one or more target steps (no
    stuttering), memory and stack pointers are identical, and the
    convention [cc_ready] passes queries and replies unchanged, the
    target's carrying the state of the units, which is ready (no unit is
    busy or has a command pending) at every call and return across the
    interface. A re-entrant activation, or the environment, may leave
    the units in any ready state.

    Simulation invariant, for a hardware function [f] whose unit is [u]:
    while the source executes [f] at node [pc] with registers [rs], the
    target is in [f]'s stub, waiting on a status read of [u] (the MMIO
    call is pending), and
    - [u] is about to execute [pc] (busy at [pc]; or resumed at [pc]; or
      started, with [pc] the entry point of [f]);
    - [u]'s registers agree with [rs] on the registers live at [pc]
      (strict liveness);
    - every other unit is ready.
    At calls, returns and outgoing calls all units are ready. In a
    hardware function's stack frame, the stub's registers agree with the
    source's on the registers live after the call. *)

Require Import Coqlib.
Require Import Maps.
Require Import Errors.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Values.
Require Import Memory.
Require Import Events.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import RTLtyping.
Require Import Liveness.
Require Import KIR.
Require Import RTLtoKIR.
Require Import HWStub.
Require Import UrsaStubspec.
Require Import UrsaCompiler.
Require Import LanguageInterface.
Require Import Smallstep.
Require Import UrsaGenv.
Require Import UrsaDevice UrsaPoll.
Require Import Invariant.
Require CallconvAlgebra.
Require Import UrsaTyping.


Module RegsetF := FSetFacts.Facts(Regset).

(** ** Arithmetic of the encodings *)

Lemma int_unsigned_small z: 0 <= z < two_p 31 -> Int.unsigned (Int.repr z) = z.
Proof.
  intros. apply Int.unsigned_repr.
  assert (Int.max_unsigned = 4294967295) by reflexivity.
  change (two_p 31) with 2147483648 in H. lia.
Qed.

Lemma int64_unsigned_small z: 0 <= z < two_p 62 -> Int64.unsigned (Int64.repr z) = z.
Proof.
  intros. apply Int64.unsigned_repr.
  assert (Int64.max_unsigned = 18446744073709551615) by reflexivity.
  change (two_p 62) with 4611686018427387904 in H. lia.
Qed.

Lemma pseudo_index r: Zpos r < two_p 30 ->
  Int.unsigned (Int.repr (kreg_index (KRpseudo r))) = 16 + Zpos r.
Proof.
  intros. unfold kreg_index. apply int_unsigned_small.
  change (two_p 30) with 1073741824 in H. change (two_p 31) with 2147483648. lia.
Qed.

Lemma vread_pseudo x r: Zpos r < two_p 30 ->
  vread x (Int.unsigned (Int.repr (kreg_index (KRpseudo r)))) = x.(vu_regs) # r.
Proof.
  intros. rewrite pseudo_index by auto. unfold vread, kreg_index.
  repeat (destruct zeq; [lia|]). destruct zlt; [|lia].
  replace (16 + Zpos r - 16) with (Zpos r) by lia. reflexivity.
Qed.

Lemma vread_status x:
  vread x (Int.unsigned (Int.repr (kreg_index KRstatus))) = Vlong (Int64.repr x.(vu_status)).
Proof. reflexivity. Qed.

Lemma vread_pc x:
  vread x (Int.unsigned (Int.repr (kreg_index KRpc))) = Vlong (Int64.repr (Zpos x.(vu_pc))).
Proof. reflexivity. Qed.

Lemma vread_ret x:
  vread x (Int.unsigned (Int.repr (kreg_index KRret))) = x.(vu_ret).
Proof. reflexivity. Qed.

Lemma vwrite_pseudo f x r v: Zpos r < two_p 30 -> Ple r (max_reg_function f) ->
  vwrite f x (Int.unsigned (Int.repr (kreg_index (KRpseudo r)))) v =
  Some (mkvunit x.(vu_status) x.(vu_cmd) x.(vu_pc) x.(vu_ret) (x.(vu_regs) # r <- v)).
Proof.
  intros S L. rewrite pseudo_index by auto. unfold vwrite, kreg_index.
  repeat (destruct zeq; [lia|]). destruct zlt; [|lia].
  replace (16 + Zpos r - 16) with (Zpos r) by lia.
  destruct zle; [reflexivity|]. unfold Ple in L. lia.
Qed.

Lemma vwrite_cmd f x n: Int64.unsigned n < 4 ->
  vwrite f x (Int.unsigned (Int.repr (kreg_index KRcmd))) (Vlong n) =
  Some (mkvunit x.(vu_status) (Int64.unsigned n) x.(vu_pc) x.(vu_ret) x.(vu_regs)).
Proof.
  intros L. unfold vwrite. change (Int.unsigned (Int.repr (kreg_index KRcmd))) with 0.
  cbn [kreg_index]. destruct (zeq 0 0); [|congruence]. destruct (zlt _ 4); [reflexivity|lia].
Qed.

Lemma cmd_start_small: Int64.unsigned (Int64.repr cmd_start) < 4.
Proof. reflexivity. Qed.

Lemma vwrite_pc f x n: 1 <= Int64.unsigned n <= Zpos (max_pc_function f) ->
  vwrite f x (Int.unsigned (Int.repr (kreg_index KRpc))) (Vlong n) =
  Some (mkvunit x.(vu_status) x.(vu_cmd) (Z.to_pos (Int64.unsigned n)) x.(vu_ret) x.(vu_regs)).
Proof.
  intros L. unfold vwrite. change (Int.unsigned (Int.repr (kreg_index KRpc))) with 2.
  cbn [kreg_index]. destruct (zeq 2 0); [discriminate|]. destruct (zeq 2 2); [|congruence].
  destruct (zle 1 _); [|lia]. destruct (zle _ _); [reflexivity|lia].
Qed.

Lemma vupd_same d u x: vupd d u x u = x.
Proof. unfold vupd. destruct Int.eq_dec; congruence. Qed.

Lemma vupd_other d u x u': u' <> u -> vupd d u x u' = d u'.
Proof. intros. unfold vupd. destruct Int.eq_dec; congruence. Qed.

Lemma int64_eq_pos (a b: positive):
  Zpos a < two_p 62 -> Zpos b < two_p 62 ->
  Int64.eq (Int64.repr (Zpos a)) (Int64.repr (Zpos b)) = (if peq a b then true else false).
Proof.
  intros. unfold Int64.eq. rewrite !int64_unsigned_small by lia.
  destruct (zeq (Zpos a) (Zpos b)), (peq a b); congruence.
Qed.

(** ** Registers and liveness *)

Definition agree (S: Regset.t) (rs1 rs2: regset) : Prop :=
  forall r, Regset.In r S -> rs1 # r = rs2 # r.

Lemma reg_list_live_spec l s r:
  Regset.In r (reg_list_live l s) <-> In r l \/ Regset.In r s.
Proof.
  revert s. induction l as [|a l IH]; intros s; cbn.
  - tauto.
  - rewrite IH. unfold reg_live. rewrite RegsetF.add_iff. intuition.
Qed.

Lemma reg_list_dead_spec l s r:
  Regset.In r (reg_list_dead l s) <-> ~ In r l /\ Regset.In r s.
Proof.
  revert s. induction l as [|a l IH]; intros s; cbn.
  - tauto.
  - rewrite IH. unfold reg_dead. rewrite RegsetF.remove_iff. intuition.
Qed.

Lemma elements_in r s: In r (Regset.elements s) <-> Regset.In r s.
Proof.
  rewrite RegsetF.elements_iff. rewrite SetoidList.InA_alt. split.
  - intros IN. exists r; auto.
  - intros (y & E & IN). rewrite E; auto.
Qed.

Lemma params_of_BA (l: list reg): params_of_builtin_args (List.map (@BA reg) l) = l.
Proof. induction l as [|a l IH]; [reflexivity|]. unfold params_of_builtin_args in *; cbn in *. rewrite IH. reflexivity. Qed.

Lemma nodup_regs_in r l: In r (nodup_regs l) <-> In r l.
Proof. unfold nodup_regs. apply nodup_In. Qed.

Section LIVENESS.

Variable f: function.
Variable live: PMap.t Regset.t.
Hypothesis LIVE: analyze (strict_function f) = Some live.

Definition livein (pc: node) : Regset.t := transfer (strict_function f) pc live!!pc.

Lemma strict_code pc: (strict_function f).(fn_code)!pc = option_map strictify (f.(fn_code)!pc).
Proof. unfold strict_function; cbn. apply PTree.gmap1. Qed.

Lemma successors_strictify i: successors_instr (strictify i) = successors_instr i.
Proof. destruct i; reflexivity. Qed.

Lemma livein_succ pc i s:
  f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
  Regset.Subset (livein s) (live!!pc).
Proof.
  intros C IN. unfold livein. eapply analyze_solution with (i := strictify i).
  exact LIVE. rewrite strict_code, C. reflexivity.
  rewrite successors_strictify; auto.
Qed.

Lemma livein_uses pc i r:
  f.(fn_code)!pc = Some i -> In r (instr_uses i) -> Regset.In r (livein pc).
Proof.
  intros C IN. unfold livein, transfer. rewrite strict_code, C. cbn.
  unfold reg_live, reg_sum_live, reg_option_live in *.
  destruct i; cbn in *; try contradiction; try destruct s0; try destruct o; cbn in *;
  rewrite ?reg_list_live_spec, ?params_of_BA, ?RegsetF.add_iff; intuition (subst; auto).
Qed.

(** Registers live after [pc] that [pc] does not define are live before. *)
Definition instr_kills (i: instruction) (r: reg) : Prop :=
  match i with
  | Iop _ _ res _ | Iload _ _ _ res _ | Icall _ _ _ res _ => r = res
  | Ibuiltin _ _ res _ => In r (params_of_builtin_res res)
  | Itailcall _ _ _ | Ireturn _ => True
  | _ => False
  end.

Lemma livein_after pc i r:
  f.(fn_code)!pc = Some i -> Regset.In r (live!!pc) -> ~ instr_kills i r ->
  Regset.In r (livein pc).
Proof.
  intros C IN NK. unfold livein, transfer. rewrite strict_code, C. cbn.
  unfold reg_live, reg_dead, reg_sum_live, reg_option_live in *.
  destruct i; cbn in *; try (elim NK; auto; fail); try destruct s0; cbn in *;
  rewrite ?reg_list_live_spec, ?params_of_BA, ?reg_list_dead_spec, ?RegsetF.add_iff, ?RegsetF.remove_iff;
  cbn; intuition (subst; auto).
Qed.

End LIVENESS.

(** ** Native operations do not depend on the environment *)

Lemma native_op_indep op args e:
  tr_operation op args = Some e ->
  forall F1 V1 F2 V2 (ge1: Genv.t F1 V1) (ge2: Genv.t F2 V2) sp1 sp2 vl m,
  eval_operation ge1 sp1 op vl m = eval_operation ge2 sp2 op vl m.
Proof.
  intros H. intros.
  destruct op; try reflexivity; cbn in H; try discriminate;
  destruct a; try reflexivity; discriminate.
Qed.

(** ** The split, abstractly *)

(** ** Exact types *)

Lemma exact_kind t: typ_exact t = true -> proj_xtype (xtype_of_kind (mmio_kind_of_typ t)) = t.
Proof. destruct t; cbn; congruence. Qed.

Lemma regs_exact_spec env n r:
  regs_exact env n = true -> (Pos.to_nat r <= n)%nat -> typ_exact (env r) = true.
Proof.
  induction n as [|n IH]; intros E L.
  - pose proof (Pos2Nat.is_pos r). lia.
  - cbn in E. apply andb_true_iff in E as [E1 E2].
    destruct (Nat.eq_dec (Pos.to_nat r) (S n)) as [EQ|NE].
    + replace r with (Pos.of_succ_nat n); auto.
      apply Pos2Nat.inj. rewrite SuccNat2Pos.id_succ. auto.
    + apply IH; auto. lia.
Qed.

Lemma types_exact_reg f env r:
  types_exact f env = true -> Ple r (max_reg_function f) -> typ_exact (env r) = true.
Proof.
  unfold types_exact. intros E L. apply andb_true_iff in E as [E _].
  eapply regs_exact_spec; eauto. apply Pos2Nat.inj_le. auto.
Qed.

Lemma ret_kind_exact f env k:
  types_exact f env = true -> ret_kind (fn_sig f) = Some k -> proj_xtype (xtype_of_kind k) = proj_sig_res (fn_sig f).
Proof.
  unfold types_exact, ret_kind, proj_sig_res. intros E R. apply andb_true_iff in E as [_ E].
  unfold proj_sig_res in E.
  destruct (sig_res (fn_sig f)); try discriminate; inv R; first [apply exact_kind; auto | reflexivity].
Qed.

Section PRESERVATION.

Variables p tp: RTL.program.
Variable units: int -> option function.

Definition uid_of (id: ident) : int := Int.repr (unit_id_of id).

Record hw_data (id: ident) (f tf: function) (env: regenv) (live: PMap.t Regset.t)
               (upcalls: list node) (sn: stub_nodes) : Prop := {
  hd_unit: units (uid_of id) = Some f;
  hd_wt: wt_function f env;
  hd_live: analyze (strict_function f) = Some live;
  hd_bounds: stub_bounds_ok f = true;
  hd_live_bounded: forall r,
    In r (live_at_entry f live ++ List.concat (List.map (live_after live) upcalls)) ->
    Ple r (max_reg_function f) /\ In r (used_regs f);
  hd_sig: tf.(fn_sig) = f.(fn_sig);
  hd_params: tf.(fn_params) = f.(fn_params);
  hd_stack: tf.(fn_stacksize) = f.(fn_stacksize);
  hd_shape: stub_shape (stub_params id f env) tf.(fn_code) f live upcalls tf.(fn_entrypoint) sn;
  hd_complete: forall n i, f.(fn_code)!n = Some i -> needs_upcall i = true -> In n upcalls;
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

Let tsem := vproduct_tp units tp.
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

(** The state of a unit about to execute node [pc] of [f]. *)
Definition unit_at (x: vunit) (f: function) (pc: node) : Prop :=
     (vu_status x = st_busy /\ vu_cmd x = cmd_none /\ vu_pc x = pc)
  \/ (vu_status x <> st_busy /\ vu_cmd x = cmd_resume /\ vu_pc x = pc)
  \/ (vu_status x <> st_busy /\ vu_cmd x = cmd_start /\ pc = fn_entrypoint f).

Definition all_ready (d: vdev) : Prop := forall u, vready (d u).

(** The convention of the split's simulation: queries and replies are
    unchanged; the units are ready when control crosses the interface. *)
Program Definition cc_ready : callconv li_c (li_dev li_c vdev) :=
  {| ccworld := unit;
     match_senv _ se1 se2 := se1 = se2;
     match_query _ q1 (q2: query (li_dev li_c vdev)) := fst q2 = q1 /\ all_ready (snd q2);
     match_reply _ r1 (r2: reply (li_dev li_c vdev)) := fst r2 = r1 /\ all_ready (snd r2) |}.
Definition others_ready (d: vdev) (u: int) : Prop := forall u', u' <> u -> vready (d u').

Lemma eval_ccompluimm_eq (m: mem) (a b: int64):
  eval_condition (Ccompluimm Ceq b) (Vlong a :: nil) m = Some (Int64.eq a b).
Proof. reflexivity. Qed.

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

Lemma exec_read_answer stk sp k idx dst succ rs m d f':
  units u = Some f' -> has_idx f' (Int.unsigned (Int.repr idx)) ->
  vready (d u) ->
  Val.has_type (vread (d u) (Int.unsigned (Int.repr idx))) (proj_xtype (xtype_of_kind k)) ->
  Plus TL (Callstate (Stackframe dst tf sp succ rs :: stk)
                     (rd_vf k)
                     (Vint u :: Vint (Int.repr idx) :: nil) m, d) E0
       (State stk tf sp succ (rs # dst <- (vread (d u) (Int.unsigned (Int.repr idx)))) m, d).
Proof.
  intros U HI R TY.
  destruct (mmio_read_fn k mmio_ok) as (b & FS & TFS & FF).
  eapply plus_left.
  - eapply gpstep_mmio.
    + cbn. econstructor. exact FF.
    + rewrite TFS. eapply mmio_query_read; eauto.
    + rewrite TFS. eapply vanswer_t_read; eauto.
    + constructor.
  - apply star_one. tstep. constructor.
  - reflexivity.
Qed.

Lemma exec_read stk sp n k idx dst succ rs m d:
  read_at P c n k idx dst succ -> has_idx f (Int.unsigned (Int.repr idx)) ->
  vready (d u) ->
  Val.has_type (vread (d u) (Int.unsigned (Int.repr idx))) (proj_xtype (xtype_of_kind k)) ->
  Plus TL (State stk tf sp n rs m, d) E0
       (State stk tf sp succ (((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr idx)))
                                 # dst <- (vread (d u) (Int.unsigned (Int.repr idx)))) m, d).
Proof.
  intros R HI ST TY. eapply plus_trans. eapply exec_read_call; eauto.
  eapply exec_read_answer; eauto. eapply hd_unit; eauto. reflexivity.
Qed.

Lemma exec_write stk sp n k idx src succ rs m d x':
  write_at P c n k idx src succ ->
  src <> sr1 f -> src <> sr2 f -> vready (d u) ->
  vwrite f (d u) (Int.unsigned (Int.repr idx)) (rs # src) = Some x' ->
  exists rs',
  Plus TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, vupd d u x')
  /\ below rs rs'.
Proof.
  intros (n1 & n2 & C0 & C1 & C2) S1 S2 VR W.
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
        eapply vanswer_t_write; eauto. eapply hd_unit; eauto.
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
  wconst_at P c n idx v succ -> vready (d u) ->
  vwrite f (d u) (Int.unsigned (Int.repr idx)) (Vlong (Int64.repr v)) = Some x' ->
  exists rs',
  Plus TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, vupd d u x')
  /\ below rs rs'.
Proof.
  intros (n1 & C0 & WR) VR W.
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
  writes_at P c n l succ -> vready (d u) ->
  (forall r, In r l -> Ple r mr) ->
  exists rs' d',
     Star TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, d')
  /\ below rs rs' /\ others_same d d'
  /\ vu_status (d' u) = vu_status (d u) /\ vu_cmd (d' u) = vu_cmd (d u)
  /\ vu_pc (d' u) = vu_pc (d u) /\ vu_ret (d' u) = vu_ret (d u)
  /\ (forall r, In r l -> (vu_regs (d' u)) # r = rs # r)
  /\ (forall r, ~ In r l -> (vu_regs (d' u)) # r = (vu_regs (d u)) # r).
Proof.
  revert n rs d. induction l as [|r l IH]; intros n rs d W VR B; cbn [writes_at] in W.
  - subst. exists rs, d. split. apply star_refl. split. apply below_refl.
    split. apply others_same_refl. repeat split; auto. intros r' [].
  - destruct W as (n' & W1 & W2).
    assert (Br: Ple r mr) by (apply B; auto with coqlib).
    destruct (sr_above r Br) as (A1 & A2 & _).
    edestruct exec_write as (rs1 & S1 & B1); eauto.
    apply vwrite_pseudo. apply reg_small; auto. exact Br.
    destruct (IH n' rs1 (vupd d u (mkvunit (vu_status (d u)) (vu_cmd (d u)) (vu_pc (d u)) (vu_ret (d u))
                                          (vu_regs (d u)) # r <- (rs # r))))
      as (rs2 & d2 & S2 & B2 & O2 & ST & CM & PC & RT & IN & OUT); auto with coqlib.
    { rewrite vupd_same. exact VR. }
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
  reads_at P c n l succ -> vready (d u) ->
  (forall r, In r l -> Ple r mr) -> (forall r, In r l -> In r (used_regs f)) ->
  (forall r, In r l -> Val.has_type (vu_regs (d u)) # r (env r)) ->
  exists rs',
     Star TL (State stk tf sp n rs m, d) E0 (State stk tf sp succ rs' m, d)
  /\ (forall r, In r l -> rs' # r = (vu_regs (d u)) # r)
  /\ (forall r, ~ In r l -> Ple r mr -> rs' # r = rs # r).
Proof.
  revert n rs. induction l as [|r l IH]; intros n rs R VR B US TY; cbn [reads_at] in R.
  - subst. exists rs. split. apply star_refl. split; intros; [contradiction|auto].
  - destruct R as (n' & R1 & R2).
    assert (Br: Ple r mr) by (apply B; auto with coqlib).
    destruct (sr_above r Br) as (A1 & A2 & _).
    edestruct (IH n') as (rs2 & S2 & IN & OUT); eauto with coqlib.
    exists rs2. split.
    + eapply star_trans. apply plus_star. eapply exec_read. exact R1.
      { intros _. rewrite pseudo_index by (apply reg_small; auto). replace (Z.to_pos (16 + Zpos r - 16)) with r by lia. auto with coqlib. }
      exact VR.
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
  intros (n1 & W1 & W2) VR PCS PCM.
  edestruct exec_wconst as (rs1 & S1 & B1). eexact W1. exact VR.
  { apply vwrite_pc. rewrite int64_unsigned_small by lia. unfold Ple in PCM. lia. }
  assert (VR2: vready (vupd d u (mkvunit (vu_status (d u)) (vu_cmd (d u)) (Z.to_pos (Int64.unsigned (Int64.repr (Zpos pc))))
                                   (vu_ret (d u)) (vu_regs (d u))) u)) by (rewrite vupd_same; exact VR).
  edestruct exec_wconst as (rs2 & S2 & B2). eexact W2. exact VR2.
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
  Plus TL (State stk tf sp (sn_loop sn) rs m, d) E0 (pending stk sp rs' m, d).
Proof.
  destruct SH as [_ _ L PO _ _ _ _ _].
  exists rs. eapply plus_left. tstep. eapply exec_Inop. exact L.
  apply plus_star. eapply exec_read_call. exact PO. reflexivity.
Qed.

Lemma exec_tick stk sp rs m d x':
  ~ vready (d u) -> vtick f m (d u) x' ->
  Step TL (pending stk sp rs m, d) E0 (pending stk sp rs m, vupd d u x').
Proof.
  intros NR T. destruct (mmio_read_fn MK_i64 mmio_ok) as (b & FS & TFS & FF).
  eapply gpstep_tick.
  - cbn. econstructor. exact FF.
  - rewrite TFS. eapply mmio_query_read; eauto.
  - rewrite TFS. eapply vtick_q_intro; eauto. eapply hd_unit; eauto.
  - destruct SH as [_ _ L PO _ _ _ _ _]. destruct PO as (n1 & n2 & C0 & C1 & C2).
    destruct SH as [_ _ _ _ ISD ISU _ _ _]. destruct sr_neq as (N12 & _).
    refine (polling_intro _ stk tf sp rs (sr4 f) (sr1 f) (sr2 f) _ _ (sn_poll sn) n1 n2 (sn_isdone sn) (sn_isup sn)
              (sn_loop sn) _ _ m _ ISD ISU L C0 C1 C2 N12 _ _ FF eq_refl).
    all: intro E; apply (f_equal Zpos) in E; rewrite ?Pos2Z.inj_succ in E; lia.
Qed.

Lemma exec_poll stk sp rs m d:
  vready (d u) ->
  Plus TL (pending stk sp rs m, d) E0
       (State stk tf sp (sn_isdone sn) (((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) # (sr4 f) <- (Vlong (Int64.repr (vu_status (d u))))) m, d).
Proof.
  intros R. generalize (exec_read_answer stk sp MK_i64 (kreg_index KRstatus) (sr4 f) (sn_isdone sn) ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) m d f
                          (hd_unit _ _ _ _ _ _ _ HW) (has_idx_ctl f (kreg_index KRstatus) ltac:(cbn; lia)) R ltac:(rewrite vread_status; exact I)).
  rewrite vread_status. auto.
Qed.

Lemma exec_writeback_pending stk sp n defs succ rs m d:
  writeback_at P c n defs succ (sn_loop sn) -> vready (d u) ->
  (forall r, In r defs -> Ple r mr) -> Zpos succ < two_p 62 -> Ple succ (max_pc_function f) ->
  exists rs' d',
     Plus TL (State stk tf sp n rs m, d) E0 (pending stk sp rs' m, d')
  /\ others_same d d'
  /\ vu_status (d' u) = vu_status (d u) /\ vu_cmd (d' u) = cmd_resume /\ vu_pc (d' u) = succ
  /\ (forall r, In r defs -> (vu_regs (d' u)) # r = rs # r)
  /\ (forall r, ~ In r defs -> (vu_regs (d' u)) # r = (vu_regs (d u)) # r).
Proof.
  intros (k & W & R) VR B S SM.
  destruct (exec_writes stk sp defs n k rs m d W VR B)
    as (rs1 & d1 & S1 & B1 & O1 & ST1 & CM1 & PC1 & RT1 & IN1 & OUT1).
  destruct (exec_resume stk sp k succ (sn_loop sn) rs1 m d1 R ltac:(destruct VR; split; congruence) S SM) as (rs2 & d2 & S2 & B2 & O2 & E2).
  destruct (exec_loop stk sp rs2 m d2) as (rs3 & S3).
  exists rs3, d2. split.
  { eapply star_plus_trans. exact S1. eapply plus_trans. exact S2. exact S3. reflexivity. reflexivity. }
  split. { eapply others_same_trans; eauto. }
  rewrite E2; cbn. repeat split; auto.
Qed.

Lemma exec_dispatch stk sp l n pc i rs m d:
  dispatch_at P c (fn_code f) (live_after live) n l (sn_loop sn) ->
  In pc l -> (fn_code f)!pc = Some i ->
  rs # (sr5 f) = Vlong (Int64.repr (Zpos pc)) ->
  exists site,
     Star TL (State stk tf sp n rs m, d) E0 (State stk tf sp site rs m, d)
  /\ service_at P c site (live_after live pc) i (sn_loop sn).
Proof.
  revert n. induction l as [|x l IH]; intros n D IN C R; [contradiction|].
  cbn [dispatch_at] in D. destruct ((fn_code f)!x) as [ix|] eqn:CX.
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
  (fn_code f)!pc = Some i -> needs_upcall i = true ->
  exists site rs',
     Plus TL (pending stk sp rs m, d) E0 (State stk tf sp site rs' m, d)
  /\ service_at P c site (live_after live pc) i (sn_loop sn).
Proof.
  intros ST CM PC C NU.
  destruct SH as [_ _ _ _ ISD ISU UP DISP _].
  assert (R: vready (d u)).
  { split. rewrite ST. unfold st_upcall, st_busy. lia. auto. }
  set (rs1 := ((rs # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRstatus)))) # (sr4 f) <- (Vlong (Int64.repr (vu_status (d u))))).
  generalize (exec_read stk sp (sn_upcall sn) MK_i64 (kreg_index KRpc) (sr5 f) (sn_disp sn) rs1 m d UP (has_idx_ctl f (kreg_index KRpc) ltac:(cbn; lia))).
  intros RD. specialize (RD R ltac:(rewrite vread_pc; exact I)).
  set (rs2 := ((rs1 # (sr1 f) <- (Vint u)) # (sr2 f) <- (Vint (Int.repr (kreg_index KRpc))))
                # (sr5 f) <- (vread (d u) (Int.unsigned (Int.repr (kreg_index KRpc))))) in RD.
  destruct (exec_dispatch stk sp upcalls (sn_disp sn) pc i rs2 m d DISP) as (site & S & SV).
  eapply hd_complete; eauto. exact C.
  unfold rs2. rewrite Regmap.gss, vread_pc, PC. reflexivity.
  exists site, rs2. split; auto.
  eapply plus_trans. apply exec_poll; auto.
  eapply plus_left. tstep. eapply exec_Icond. exact ISD.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  eapply star_step. tstep. eapply exec_Icond. exact ISU.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  eapply star_trans. apply plus_star. exact RD. exact S.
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
  eapply plus_trans. apply exec_poll; auto.
  eapply plus_left. tstep. eapply exec_Icond. exact ISD.
  change (sp_status P) with (sr4 f). cbn [List.map]. unfold rs1. rewrite Regmap.gss, ST. apply eval_ccompluimm_eq. reflexivity.
  2: reflexivity. 2: reflexivity.
  unfold done_at in DONE.
  destruct (ret_kind (fn_sig f)) as [k|].
  - destruct DONE as (n' & RD & RET).
    eapply star_trans. apply plus_star. eapply exec_read. exact RD. apply has_idx_ctl; cbn; lia. exact R.
    rewrite vread_ret. apply RTY; auto.
    apply star_one. tstep. eapply exec_Ireturn_val. exact RET.
    rewrite (hd_stack _ _ _ _ _ _ _ HW). exact FR.
    change (sp_ret P) with (sr6 f). cbn. rewrite Regmap.gss, vread_ret. reflexivity.
    reflexivity.
  - apply star_one. tstep. eapply exec_Ireturn_val. exact DONE.
    rewrite (hd_stack _ _ _ _ _ _ _ HW). exact FR. reflexivity.
Qed.

Lemma exec_normalize stk sp rs m d pc:
  unit_at (d u) f pc ->
  exists d1,
     Star TL (pending stk sp rs m, d) E0 (pending stk sp rs m, d1)
  /\ others_same d d1
  /\ vu_status (d1 u) = st_busy /\ vu_cmd (d1 u) = cmd_none /\ vu_pc (d1 u) = pc
  /\ vu_regs (d1 u) = vu_regs (d u).
Proof.
  intros [(ST & CM & PC) | [(ST & CM & PC) | (ST & CM & PC)]].
  - exists d. split. apply star_refl. split. apply others_same_refl. auto.
  - eexists. split. apply star_one. apply exec_tick.
    intros [_ E]. rewrite CM in E. discriminate.
    apply vtick_resume; eauto.
    split. apply others_same_upd. rewrite vupd_same. cbn. auto.
  - eexists. split. apply star_one. apply exec_tick.
    intros [_ E]. rewrite CM in E. discriminate.
    apply vtick_start; eauto.
    split. apply others_same_upd. rewrite vupd_same. cbn. auto.
Qed.

End STUB.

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
      match_stackframes stk stk' ->
      match_stackframes (Stackframe res f sp pc rs :: stk) (Stackframe res tf sp k rs' :: stk').

Inductive match_states: RTL.state -> (RTL.state * vdev) -> Prop :=
  | ms_state stk f sp pc rs m stk' d:
      match_stackframes stk stk' -> all_ready d ->
      match_states (State stk f sp pc rs m) (State stk' f sp pc rs m, d)
  | ms_call stk vf args m stk' d:
      match_stackframes stk stk' -> all_ready d ->
      match_states (Callstate stk vf args m) (Callstate stk' vf args m, d)
  | ms_return stk v m stk' d:
      match_stackframes stk stk' -> all_ready d ->
      match_states (Returnstate stk v m) (Returnstate stk' v m, d)
  | ms_hw id f tf env live upcalls sn stk sp pc rs m stk' rs' d:
      hw_data id f tf env live upcalls sn ->
      match_stackframes stk stk' ->
      others_ready d (uid_of id) ->
      unit_at (d (uid_of id)) f pc ->
      agree (livein f live pc) (vu_regs (d (uid_of id))) rs ->
      match_states (State stk f sp pc rs m) (pending id f tf sn stk' sp rs' m, d).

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

Section HWSTEP.

Variables (id: ident) (f tf: function) (env: regenv) (live: PMap.t Regset.t)
          (upcalls: list node) (sn: stub_nodes).
Hypothesis HW: hw_data id f tf env live upcalls sn.

Local Notation u := (uid_of id).
Local Notation P := (stub_params id f env).
Local Notation mr := (max_reg_function f).
Local Notation L := (livein f live).
Let LIVE := hd_live _ _ _ _ _ _ _ HW.
Let WT := hd_wt _ _ _ _ _ _ _ HW.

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
  f.(fn_code)!pc = Some i -> needs_upcall i = true -> In r (live_after live pc) -> Ple r mr.
Proof.
  intros C NU IN. apply (hd_live_bounded _ _ _ _ _ _ _ HW). apply in_or_app. right.
  apply in_concat. exists (live_after live pc). split; auto. apply in_map.
  eapply hd_complete; eauto.
Qed.

Lemma uses_bounded pc i r:
  f.(fn_code)!pc = Some i -> needs_upcall i = true ->
  In r (service_uses (live_after live pc) i) -> Ple r mr.
Proof.
  intros C NU IN. unfold service_uses in IN. rewrite nodup_regs_in in IN.
  apply in_app_or in IN. destruct IN as [IN|IN].
  - eapply max_reg_function_use; eauto.
  - destruct i; try contradiction. apply filter_In in IN as [IN _]. eapply saved_bounded; eauto.
Qed.

Lemma uses_used pc i r:
  f.(fn_code)!pc = Some i -> needs_upcall i = true -> In r (service_uses (live_after live pc) i) -> In r (used_regs f).
Proof.
  intros C NU IN. unfold service_uses in IN. rewrite nodup_regs_in in IN. apply in_app_or in IN. destruct IN as [IN|IN]; [eapply used_uses; eauto|].
  destruct i; try contradiction. apply filter_In in IN as [IN _].
  apply (hd_live_bounded _ _ _ _ _ _ _ HW). apply in_or_app. right.
  apply in_concat. exists (live_after live pc). split; [apply in_map; eapply hd_complete; eauto | exact IN].
Qed.

(** After the unit stopped at an upcall instruction: dispatch, then read
    the registers the instruction uses. *)
Lemma upcall_prefix sp pc i m stk' rs' d:
  unit_at (d u) f pc ->
  f.(fn_code)!pc = Some i -> needs_upcall i = true ->
  (forall r, In r (service_uses (live_after live pc) i) -> Val.has_type (vu_regs (d u)) # r (env r)) ->
  exists exec rs3 d2,
     Plus TL (pending id f tf sn stk' sp rs' m, d) E0 (State stk' tf sp exec rs3 m, d2)
  /\ exec_at P tf.(fn_code) (live_after live pc) i exec (sn_loop sn)
  /\ others_same id d d2
  /\ vu_status (d2 u) = st_upcall /\ vu_cmd (d2 u) = cmd_none /\ vu_pc (d2 u) = pc
  /\ vu_regs (d2 u) = vu_regs (d u)
  /\ (forall r, In r (service_uses (live_after live pc) i) -> rs3 # r = (vu_regs (d u)) # r).
Proof.
  intros UA C NU TYU.
  destruct (exec_normalize id f tf env live upcalls sn HW stk' sp rs' m d pc UA)
    as (d1 & S1 & O1 & ST1 & CM1 & PC1 & RG1).
  set (x2 := mkvunit st_upcall (vu_cmd (d1 u)) (vu_pc (d1 u)) (vu_ret (d1 u)) (vu_regs (d1 u))).
  assert (T: vtick f m (d1 u) x2).
  { apply vtick_upcall with i; auto. rewrite PC1; auto. }
  set (d2 := vupd d1 u x2).
  assert (ST2: vu_status (d2 u) = st_upcall) by (unfold d2; rewrite vupd_same; auto).
  assert (CM2: vu_cmd (d2 u) = cmd_none) by (unfold d2; rewrite vupd_same; cbn; auto).
  assert (PC2: vu_pc (d2 u) = pc) by (unfold d2; rewrite vupd_same; cbn; auto).
  assert (RG2: vu_regs (d2 u) = vu_regs (d u)) by (unfold d2; rewrite vupd_same; cbn; auto).
  destruct (exec_upcall_dispatch id f tf env live upcalls sn HW stk' sp rs' m d2 pc i ST2 CM2 PC2 C NU)
    as (site & rs2 & S2 & (exec & RD & EX)).
  destruct (exec_reads id f tf env live upcalls sn HW stk' sp _ site exec rs2 m d2 RD ltac:(split; [rewrite ST2; discriminate | exact CM2]))
    as (rs3 & S3 & IN3 & _).
  intros r IN. eapply uses_bounded; eauto.
  intros r IN. eapply uses_used; eauto.
  intros r IN. rewrite RG2. auto.
  exists exec, rs3, d2. split.
  { eapply star_plus_trans. exact S1.
    eapply plus_left. apply (exec_tick id f tf env live upcalls sn HW).
    { intros [E _]. rewrite ST1 in E. apply E. reflexivity. }
    { exact T. }
    eapply star_trans. apply plus_star. exact S2. exact S3. reflexivity. reflexivity. reflexivity. }
  split; auto. split.
  { eapply others_same_trans; eauto. apply others_same_upd. }
  split; auto. split; auto. split; auto. split; auto.
  intros r IN. rewrite IN3, RG2; auto.
Qed.

(** Back to waiting on the unit, at node [s], after the CPU executed an
    instruction and wrote back its results [defs]. *)
Lemma resume_suffix stk stk' sp n defs s rs rs3 m d2 pc i:
  writeback_at P tf.(fn_code) n defs s (sn_loop sn) ->
  (forall r, In r defs -> Ple r mr) ->
  f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
  match_stackframes stk stk' ->
  others_ready d2 u -> vready (d2 u) ->
  (forall r, Regset.In r (L s) -> In r defs -> rs3 # r = rs # r) ->
  (forall r, Regset.In r (L s) -> ~ In r defs -> (vu_regs (d2 u)) # r = rs # r) ->
  exists s2',
     Plus TL (State stk' tf sp n rs3 m, d2) E0 s2'
  /\ match_states (State stk f sp s rs m) s2'.
Proof.
  intros WB B C SUCC MS OR NB IN OUT.
  destruct (exec_writeback_pending id f tf env live upcalls sn HW stk' sp n defs s rs3 m d2 WB NB B)
    as (rs4 & d3 & S & O3 & ST3 & CM3 & PC3 & IN3 & OUT3).
  eapply succ_small; eauto. eapply succ_le; eauto.
  exists (pending id f tf sn stk' sp rs4 m, d3). split; auto.
  eapply ms_hw; eauto.
  - eapply others_ready_same; eauto.
  - right; left. split; [destruct NB; congruence|]. auto.
  - intros r LR. destruct (In_dec peq r defs).
    + rewrite IN3; auto.
    + rewrite OUT3; auto.
Qed.

Lemma ready_upcall x: vu_status x = st_upcall -> vu_cmd x = cmd_none -> vready x.
Proof. intros A B. split; auto. rewrite A. unfold st_upcall, st_busy. lia. Qed.

Lemma native_finish stk sp pc' rs2 m stk' rs' d d1 x2:
  match_stackframes stk stk' ->
  Star TL (pending id f tf sn stk' sp rs' m, d) E0 (pending id f tf sn stk' sp rs' m, d1) ->
  others_ready d1 u -> ~ vready (d1 u) ->
  vtick f m (d1 u) x2 ->
  vu_status x2 = st_busy -> vu_cmd x2 = cmd_none -> vu_pc x2 = pc' ->
  agree (L pc') (vu_regs x2) rs2 ->
  exists s2', Plus TL (pending id f tf sn stk' sp rs' m, d) E0 s2'
           /\ match_states (State stk f sp pc' rs2 m) s2'.
Proof.
  intros MS S OR NR T ST CM PC AG.
  exists (pending id f tf sn stk' sp rs' m, vupd d1 u x2). split.
  - eapply star_plus_trans. exact S. apply plus_one.
    apply (exec_tick id f tf env live upcalls sn HW); auto. reflexivity.
  - eapply ms_hw; eauto.
    + intros u' N. rewrite vupd_other; auto.
    + left. rewrite vupd_same. auto.
    + rewrite vupd_same. auto.
Qed.

Lemma ros_address_agree (g: RTL.genv) ros (rs1 rs2: regset):
  (forall r, ros = inl r -> rs1 # r = rs2 # r) -> ros_address g ros rs1 = ros_address g ros rs2.
Proof. intros A. destruct ros; cbn; auto. Qed.

Ltac after_tac AFTER :=
  eapply AFTER; eauto;
  try solve [cbn; auto | cbn; intro; subst; auto with coqlib
            | cbn; intros [? | []]; subst; auto with coqlib].

Lemma hw_step stk sp pc rs m t s' stk' rs' d:
  match_stackframes stk stk' ->
  others_ready d u -> unit_at (d u) f pc ->
  agree (L pc) (vu_regs (d u)) rs ->
  wt_regset env rs ->
  RTL.step ge (State stk f sp pc rs m) t s' ->
  exists s2', Plus TL (pending id f tf sn stk' sp rs' m, d) t s2' /\ match_states s' s2'.
Proof.
  intros MS OR UA AG WTRS STEP.
  assert (USES: forall i r, f.(fn_code)!pc = Some i -> In r (instr_uses i) -> (vu_regs (d u)) # r = rs # r).
  { intros i r C IN. apply AG. eapply livein_uses; eauto. }
  assert (AFTER: forall i s r, f.(fn_code)!pc = Some i -> In s (successors_instr i) ->
                 Regset.In r (L s) -> ~ instr_kills i r -> (vu_regs (d u)) # r = rs # r).
  { intros i s0 r C SUCC IN NK. apply AG. eapply livein_after; eauto.
    eapply livein_succ; eauto. }
  assert (TYU: forall i, f.(fn_code)!pc = Some i ->
                 forall r, In r (service_uses (live_after live pc) i) -> Val.has_type (vu_regs (d u)) # r (env r)).
  { intros i C r IN. unfold service_uses in IN. rewrite nodup_regs_in in IN. apply in_app_or in IN.
    assert (E: (vu_regs (d u)) # r = rs # r).
    { destruct IN as [IN|IN].
      - eapply USES; eauto.
      - destruct i; try contradiction. apply filter_In in IN as [IN NE].
        apply negb_true_iff, Pos.eqb_neq in NE.
        apply AG. eapply livein_after; [exact C | apply elements_in; exact IN | cbn; auto]. }
    rewrite E. apply WTRS. }
  assert (UPC: forall i, f.(fn_code)!pc = Some i -> needs_upcall i = true ->
    exists exec rs3 d2,
       Plus TL (pending id f tf sn stk' sp rs' m, d) E0 (State stk' tf sp exec rs3 m, d2)
    /\ exec_at P tf.(fn_code) (live_after live pc) i exec (sn_loop sn)
    /\ others_ready d2 u /\ vready (d2 u) /\ vu_status (d2 u) <> st_busy
    /\ vu_regs (d2 u) = vu_regs (d u)
    /\ (forall r, In r (instr_uses i) -> rs3 # r = rs # r)
    /\ (forall r, In r (service_uses (live_after live pc) i) -> rs3 # r = (vu_regs (d u)) # r)).
  { intros i C NU.
    destruct (upcall_prefix sp pc i m stk' rs' d UA C NU (TYU i C))
      as (exec & rs3 & d2 & S & EX & O2 & ST2 & CM2 & PC2 & RG2 & IN3).
    exists exec, rs3, d2. split; auto. split; auto. split. eapply others_ready_same; eauto.
    split. apply ready_upcall; auto. split. rewrite ST2. unfold st_upcall, st_busy. lia.
    split; auto. split; auto.
    intros r IN. rewrite IN3. eapply USES; eauto.
    unfold service_uses. rewrite nodup_regs_in. apply in_or_app; auto. }
  destruct (exec_normalize id f tf env live upcalls sn HW stk' sp rs' m d pc UA)
    as (d1 & S1 & O1 & ST1 & CM1 & PC1 & RG1).
  assert (NR1: ~ vready (d1 u)) by (intros [E _]; rewrite ST1 in E; apply E; reflexivity).
  assert (OR1: others_ready d1 u) by (eapply others_ready_same; eauto).
  revert PC1 RG1 ST1 CM1. inv STEP; intros PC1 RG1 ST1 CM1;
  match goal with H: (fn_code f)!pc = Some _ |- _ => rename H into C end;
  try (match goal with H: Genv.find_funct ge _ = Some _ |- _ => rename H into FF end);
  try (match goal with H: Mem.free _ _ _ _ = Some _ |- _ => rename H into FR end).
  - (* Inop *)
    apply native_finish with (d1 := d1)
      (x2 := mkvunit st_busy (vu_cmd (d1 u)) pc' (vu_ret (d1 u)) (vu_regs (d1 u))); auto.
    + apply vtick_nop; auto. rewrite PC1; eauto.
    + intros r IN. cbn. rewrite RG1. after_tac AFTER.
  - (* Iop *)
    destruct (tr_operation op args) as [e|] eqn:TR.
    + apply native_finish with (d1 := d1)
        (x2 := mkvunit st_busy (vu_cmd (d1 u)) pc' (vu_ret (d1 u)) ((vu_regs (d1 u)) # res <- v)); auto.
      * eapply vtick_op; eauto. rewrite PC1; eauto.
        rewrite RG1, (regs_agree_list _ rs) by (intros; eapply USES; eauto).
        erewrite native_op_indep by eauto. eauto.
      * intros r IN. cbn. rewrite RG1. destruct (peq r res).
        -- subst. rewrite !Regmap.gss. auto.
        -- rewrite !Regmap.gso by auto. after_tac AFTER.
    + assert (NU: needs_upcall (Iop op args res pc') = true) by (cbn; rewrite TR; auto).
      destruct (UPC _ C NU) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _).
      edestruct (resume_suffix stk stk' sp k (res :: nil) pc' (rs # res <- v) (rs3 # res <- v) m d2)
        as (s2' & S' & M'); eauto.
      * intros r [<- | []]. eapply max_reg_function_def; eauto; reflexivity.
      * cbn; auto.
      * intros r _ [<- | []]. rewrite !Regmap.gss; auto.
      * intros r IN NIN. assert (r <> res) by (intro; subst; apply NIN; auto with coqlib).
        rewrite RG2, Regmap.gso by auto. after_tac AFTER.
      * exists s2'. split; auto.
        eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Iop. exact CE.
        rewrite (regs_agree_list _ rs) by auto. eauto.
        apply plus_star; eauto. reflexivity. reflexivity.
  - (* Iload *)
    match type of C with _ = Some ?i => assert (NU: needs_upcall i = true) by reflexivity end.
    destruct (UPC _ C NU) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _).
    edestruct (resume_suffix stk stk' sp k (dst :: nil) pc' (rs # dst <- v) (rs3 # dst <- v) m d2)
      as (s2' & S' & M'); eauto.
    + intros r [<- | []]. eapply max_reg_function_def; eauto; reflexivity.
    + cbn; auto.
    + intros r _ [<- | []]. rewrite !Regmap.gss; auto.
    + intros r IN NIN. assert (r <> dst) by (intro; subst; apply NIN; auto with coqlib).
      rewrite RG2, Regmap.gso by auto. after_tac AFTER.
    + exists s2'. split; auto.
      eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Iload. exact CE.
      rewrite (regs_agree_list _ rs) by auto. eauto. eauto.
      apply plus_star; eauto. reflexivity. reflexivity.
  - (* Istore *)
    match type of C with _ = Some ?i => assert (NU: needs_upcall i = true) by reflexivity end.
    destruct (UPC _ C NU) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _).
    edestruct (resume_suffix stk stk' sp k nil pc' rs rs3 m' d2) as (s2' & S' & M'); eauto.
    + intros r [].
    + cbn; auto.
    + intros r _ [].
    + intros r IN _. rewrite RG2. after_tac AFTER.
    + exists s2'. split; auto.
      eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Istore. exact CE.
      rewrite (regs_agree_list _ rs) by (intros; apply U3; cbn; auto). eauto.
      rewrite U3 by (cbn; auto). eauto.
      apply plus_star; eauto. reflexivity. reflexivity.
  - (* Icall *)
    match type of C with _ = Some ?i => assert (NU: needs_upcall i = true) by reflexivity end.
    destruct (UPC _ C NU) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & SV3).
    destruct (find_function_translated _ fd FF) as (tfd & TF & MF).
    eexists (Callstate (Stackframe res tf sp k rs3 :: stk') _ rs##args m, d2). split.
    + eapply plus_right. apply plus_star; exact S. tstep. eapply exec_Icall_args. exact CE.
      exact TF.
      { transitivity (ros_address tge ros rs); [reflexivity|]. apply ros_address_agree.
        intros r E; subst; symmetry; apply U3; cbn; auto. }
      rewrite (sig_preserved _ _ MF). auto.
      symmetry. apply regs_agree_list. intros r IN; apply U3. destruct ros; cbn; auto with coqlib.
      reflexivity.
    + eapply ms_call; auto.
      * eapply msf_hw; eauto.
        intros r IN NE. rewrite SV3.
        -- apply AG. eapply livein_after; [exact C | apply elements_in; exact IN | cbn; auto].
        -- unfold service_uses. rewrite nodup_regs_in. apply in_or_app. right.
           apply filter_In. split; auto. apply negb_true_iff, Pos.eqb_neq. auto.
      * intros u'. destruct (Int.eq_dec u' u). subst; auto. apply OR2; auto.
  - (* Itailcall *)
    match type of C with _ = Some ?i => assert (NU: needs_upcall i = true) by reflexivity end.
    destruct (UPC _ C NU) as (exec & rs3 & d2 & S & CE & OR2 & RD2 & NB2 & RG2 & U3 & _).
    destruct (find_function_translated _ fd FF) as (tfd & TF & MF).
    eexists (Callstate stk' _ rs##args m', d2). split.
    + eapply plus_right. apply plus_star; exact S. tstep. eapply exec_Itailcall_args. exact CE.
      exact TF.
      { transitivity (ros_address tge ros rs); [reflexivity|]. apply ros_address_agree.
        intros r E; subst; symmetry; apply U3; cbn; auto. }
      rewrite (sig_preserved _ _ MF). auto.
      rewrite (hd_stack _ _ _ _ _ _ _ HW). eauto.
      symmetry. apply regs_agree_list. intros r IN; apply U3. destruct ros; cbn; auto with coqlib.
      reflexivity.
    + eapply ms_call; auto.
      intros u'. destruct (Int.eq_dec u' u). subst; auto. apply OR2; auto.
  - (* Ibuiltin *)
    match type of C with _ = Some ?i => assert (NU: needs_upcall i = true) by reflexivity end.
    destruct (UPC _ C NU) as (exec & rs3 & d2 & S & (k & CE & WB) & OR2 & RD2 & NB2 & RG2 & U3 & _).
    assert (NS := no_splitlong id f tf env live upcalls sn HW _ _ _ _ _ C).
    edestruct (resume_suffix stk stk' sp k (params_of_builtin_res res) pc'
                 (regmap_setres res vres rs) (regmap_setres res vres rs3) m' d2) as (s2' & S' & M'); eauto.
    + intros r IN. destruct res; cbn in IN; try contradiction.
      destruct IN as [<- | []]. eapply max_reg_function_def; eauto; reflexivity.
    + cbn; auto.
    + intros r _ IN. destruct res; cbn in IN; try contradiction.
      destruct IN as [<- | []]. cbn. rewrite !Regmap.gss; auto.
    + intros r IN NIN. rewrite RG2. destruct res; cbn in *.
      * rewrite Regmap.gso by (intro; subst; auto). after_tac AFTER.
      * after_tac AFTER.
      * contradiction.
    + exists s2'. split; auto.
      eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Ibuiltin. exact CE.
      eapply eval_builtin_args_agree; eauto.
      change (Genv.to_senv tge) with (Genv.to_senv ge); eauto.
      apply plus_star; eauto. traceEq. traceEq.
  - (* Icond *)
    destruct (tr_condition cond args) as [e|] eqn:TR.
    + apply native_finish with (d1 := d1)
        (x2 := mkvunit st_busy (vu_cmd (d1 u)) (if b then ifso else ifnot) (vu_ret (d1 u)) (vu_regs (d1 u))); auto.
      * eapply vtick_cond; eauto. rewrite PC1; eauto.
        rewrite RG1, (regs_agree_list _ rs) by (intros; eapply USES; eauto). eauto.
      * intros r IN. cbn. rewrite RG1. eapply AFTER; eauto; try (destruct b; cbn; auto; fail); cbn; auto.
    + assert (NU: needs_upcall (Icond cond args ifso ifnot) = true) by (cbn; rewrite TR; auto).
      destruct (UPC _ C NU) as (exec & rs3 & d2 & S & (k1 & k2 & CE & WB1 & WB2) & OR2 & RD2 & NB2 & RG2 & U3 & _).
      edestruct (resume_suffix stk stk' sp (if b then k1 else k2) nil (if b then ifso else ifnot) rs rs3 m d2)
        as (s2' & S' & M'); eauto.
      * destruct b; auto.
      * intros r [].
      * destruct b; cbn; auto.
      * intros r _ [].
      * intros r IN _. rewrite RG2. eapply AFTER; eauto; try (destruct b; cbn; auto; fail); cbn; auto.
      * exists s2'. split; auto.
        eapply plus_trans. exact S. eapply plus_left. tstep. eapply exec_Icond. exact CE.
        rewrite (regs_agree_list _ rs) by auto. eauto. reflexivity.
        apply plus_star; eauto. reflexivity. reflexivity.
  - (* Ijumptable *)
    apply native_finish with (d1 := d1)
      (x2 := mkvunit st_busy (vu_cmd (d1 u)) pc' (vu_ret (d1 u)) (vu_regs (d1 u))); auto.
    + eapply vtick_jump; eauto. rewrite PC1; eauto.
      rewrite RG1, (USES _ arg C) by (cbn; auto). eauto.
    + intros r IN. cbn. rewrite RG1.
      eapply AFTER; eauto; try (cbn; eapply list_nth_z_in; eauto; fail); cbn; auto.
  - (* Ireturn *)
    match type of FR with Mem.free _ ?bb _ _ = Some ?m2 => rename bb into blk; rename m2 into mret end.
    set (x2 := mkvunit st_done (vu_cmd (d1 u)) (vu_pc (d1 u))
                       (regmap_optget or Vundef (vu_regs (d1 u))) (vu_regs (d1 u))).
    assert (T: vtick f m (d1 u) x2) by (apply vtick_return; auto; rewrite PC1; auto).
    assert (ST2: vu_status (vupd d1 u x2 u) = st_done) by (rewrite vupd_same; auto).
    assert (CM2: vu_cmd (vupd d1 u x2 u) = cmd_none) by (rewrite vupd_same; cbn; auto).
    assert (RTY: forall k, ret_kind (fn_sig f) = Some k -> Val.has_type (vu_ret (vupd d1 u x2 u)) (proj_xtype (xtype_of_kind k))).
    { intros k RK. rewrite (ret_kind_exact f env k (hd_exact _ _ _ _ _ _ _ HW) RK).
      rewrite vupd_same. cbn. generalize (wt_instrs _ _ WT _ _ C). intros WI. inv WI.
      - unfold ret_kind in RK. match goal with H: sig_res (fn_sig f) = Xvoid |- _ => rewrite H in RK end. discriminate.
      - cbn. rewrite RG1, (USES _ arg C) by (cbn; auto).
        match goal with H: env arg = _ |- _ => rewrite <- H end. apply WTRS. }
    generalize (exec_done id f tf env live upcalls sn HW stk' (Vptr blk Ptrofs.zero) rs' m (vupd d1 u x2) blk mret
                  ST2 CM2 RTY eq_refl FR). intros DN.
    assert (RV: match ret_kind (fn_sig f) with None => Vundef | Some _ => vu_ret (vupd d1 u x2 u) end
                = regmap_optget or Vundef rs).
    { rewrite vupd_same. cbn. generalize (wt_instrs _ _ WT _ _ C). intros WI. inv WI.
      - unfold ret_kind. match goal with H: sig_res (fn_sig f) = Xvoid |- _ => rewrite H end. auto.
      - unfold ret_kind. destruct (sig_res (fn_sig f)); try congruence; cbn;
        rewrite RG1; apply (USES _ arg C); cbn; auto. }
    rewrite RV in DN.
    exists (Returnstate stk' (regmap_optget or Vundef rs) mret, vupd d1 u x2). split.
    + eapply star_plus_trans. exact S1. eapply plus_left.
      apply (exec_tick id f tf env live upcalls sn HW). exact NR1. exact T.
      apply plus_star; exact DN. reflexivity. reflexivity.
    + constructor; auto. intros u'. destruct (Int.eq_dec u' u).
      * subst. split. rewrite ST2. unfold st_done, st_busy. lia. auto.
      * rewrite vupd_other; auto.
Qed.

Lemma hw_entry stk vf args m stk' d m' b:
  match_stackframes stk stk' -> all_ready d ->
  Genv.find_funct tge vf = Some (Internal tf) ->
  Val.has_argtype_list args f.(fn_sig).(sig_args) ->
  Mem.alloc m 0 f.(fn_stacksize) = (m', b) ->
  exists s2', Plus TL (Callstate stk' vf args m, d) E0 s2'
           /\ match_states (State stk f (Vptr b Ptrofs.zero) f.(fn_entrypoint) (init_regs args f.(fn_params)) m') s2'.
Proof.
  intros MS AR TF AT AL.
  destruct (hd_shape _ _ _ _ _ _ _ HW) as [EN STA _ _ _ _ _ _ _].
  set (rs0 := init_regs args f.(fn_params)).
  set (l := nodup_regs (fn_params f ++ live_at_entry f live)).
  destruct (exec_writes id f tf env live upcalls sn HW stk' (Vptr b Ptrofs.zero) l (fn_entrypoint tf) (sn_start sn) rs0 m' d EN (AR u))
    as (rs1 & d1 & S1 & B1 & O1 & ST1 & CM1 & PC1 & RT1 & IN1 & OUT1).
  { intros r IN. unfold l in IN. rewrite nodup_regs_in in IN. apply in_app_or in IN.
    destruct IN as [IN|IN]. apply max_reg_function_params; auto.
    apply (hd_live_bounded _ _ _ _ _ _ _ HW). apply in_or_app; auto. }
  destruct (exec_wconst id f tf env live upcalls sn HW stk' (Vptr b Ptrofs.zero) (sn_start sn)
              (kreg_index KRcmd) cmd_start (sn_loop sn) rs1 m' d1 _ STA ltac:(destruct (AR u); split; congruence) (vwrite_cmd _ _ (Int64.repr cmd_start) cmd_start_small))
    as (rs2 & S2 & B2).
  destruct (exec_loop id f tf env live upcalls sn HW stk' (Vptr b Ptrofs.zero) rs2 m'
              (vupd d1 (uid_of id) (mkvunit (vu_status (d1 u)) (Int64.unsigned (Int64.repr cmd_start))
                                            (vu_pc (d1 u)) (vu_ret (d1 u)) (vu_regs (d1 u)))))
    as (rs3 & S3).
  eexists. split.
  - eapply plus_left. tstep. econstructor.
    exact TF. rewrite (hd_sig _ _ _ _ _ _ _ HW); exact AT. rewrite (hd_stack _ _ _ _ _ _ _ HW); eauto.
    eapply star_trans. rewrite (hd_params _ _ _ _ _ _ _ HW). exact S1.
    eapply star_trans. apply plus_star; exact S2. apply plus_star; exact S3.
    reflexivity. reflexivity. reflexivity.
  - eapply ms_hw; eauto.
    + intros u' N. rewrite vupd_other, O1; auto.
    + right; right. rewrite vupd_same; cbn. split.
      rewrite ST1. destruct (AR u) as [A _]; auto.
      split; [reflexivity | auto].
    + intros r IN. rewrite vupd_same; cbn. apply IN1.
      unfold l. rewrite nodup_regs_in. apply in_or_app. right.
      unfold live_at_entry. apply elements_in. exact IN.
Qed.

Lemma hw_return stk stk' res sp pc rs rs' n sig ros args k v m d:
  f.(fn_code)!n = Some (Icall sig ros args res pc) ->
  writeback_at P tf.(fn_code) k (res :: List.filter (fun r => negb (Pos.eqb r res)) (live_after live n)) pc (sn_loop sn) ->
  (forall r, In r (live_after live n) -> r <> res -> rs' # r = rs # r) ->
  match_stackframes stk stk' -> all_ready d ->
  exists s2', Plus TL (Returnstate (Stackframe res tf sp k rs' :: stk') v m, d) E0 s2'
           /\ match_states (State stk f sp pc (rs # res <- v) m) s2'.
Proof.
  intros C WB FR MS AR.
  assert (INF: forall r, In r (List.filter (fun r => negb (Pos.eqb r res)) (live_after live n)) <->
                         In r (live_after live n) /\ r <> res).
  { intros r. rewrite filter_In. rewrite negb_true_iff, Pos.eqb_neq. tauto. }
  edestruct (resume_suffix stk stk' sp k (res :: List.filter (fun r => negb (Pos.eqb r res)) (live_after live n))
               pc (rs # res <- v) (rs' # res <- v) m d) as (s2' & S' & M'); eauto.
  - intros r [<- | IN]. eapply max_reg_function_def; eauto; reflexivity.
    apply INF in IN. eapply saved_bounded; [exact C | reflexivity | apply IN].
  - cbn; auto.
  - intros u' _. apply AR.
  - intros r _ [<- | IN]. rewrite !Regmap.gss; auto.
    apply INF in IN. destruct IN as [IN NE]. rewrite !Regmap.gso by auto. apply FR; auto.
  - intros r IN NIN. exfalso. apply NIN.
    assert (LA: In r (live_after live n)).
    { unfold live_after. apply elements_in. eapply livein_succ; eauto. cbn; auto. }
    destruct (peq r res). left; auto. right. apply INF; auto.
  - exists s2'. split; auto. eapply plus_left. tstep. constructor. apply plus_star; eauto. reflexivity.
Qed.

End HWSTEP.

(** ** Simulation of every source step *)

Lemma step_sim s1 t s1' s2:
  (forall stk f sp pc rs m env, s1 = State stk f sp pc rs m -> type_function f = OK env -> wt_regset env rs) ->
  RTL.step ge s1 t s1' -> match_states s1 s2 ->
  exists s2', Plus TL s2 t s2' /\ match_states s1' s2'.
Proof.
  intros WTS STEP MS. inv MS.
  - (* a function that runs on the CPU *)
    inv STEP.
    + eexists; split. apply plus_one. tstep. eapply exec_Inop; eauto. constructor; auto.
    + eexists; split. apply plus_one. tstep. eapply exec_Iop; eauto. eauto.
      constructor; auto.
    + eexists; split. apply plus_one. tstep. eapply exec_Iload; eauto. eauto.
      constructor; auto.
    + eexists; split. apply plus_one. tstep. eapply exec_Istore; eauto. eauto.
      constructor; auto.
    + edestruct find_function_translated as (tfd & TF & MF); eauto.
      eexists; split. apply plus_one. tstep. eapply exec_Icall; eauto.
      rewrite (sig_preserved _ _ MF); auto.
      constructor; auto. constructor; auto.
    + edestruct find_function_translated as (tfd & TF & MF); eauto.
      eexists; split. apply plus_one. tstep. eapply exec_Itailcall; eauto.
      rewrite (sig_preserved _ _ MF); auto.
      constructor; auto.
    + eexists; split. apply plus_one. tstep. eapply exec_Ibuiltin; eauto.
      constructor; auto.
    + eexists; split. apply plus_one. tstep. eapply exec_Icond; eauto. constructor; auto.
    + eexists; split. apply plus_one. tstep. eapply exec_Ijumptable; eauto. constructor; auto.
    + eexists; split. apply plus_one. tstep. eapply exec_Ireturn; eauto. constructor; auto.
  - (* calls *)
    inv STEP.
    + edestruct find_function_translated as (tfd & TF & MF); eauto. inv MF.
      * eexists; split. apply plus_one. tstep. eapply exec_function_internal; eauto. constructor; auto.
      * eapply hw_entry; eauto.
    + edestruct find_function_translated as (tfd & TF & MF); eauto. inv MF.
      eexists; split. apply plus_one. tstep.
      eapply exec_function_external; eauto. change (Genv.to_senv tge) with (Genv.to_senv ge); eauto.
      constructor; auto.
  - (* returns *)
    inv STEP. match goal with H: match_stackframes (_ :: _) _ |- _ => inv H end.
    + eexists; split. apply plus_one. tstep. constructor. constructor; auto.
    + eapply hw_return; eauto.
  - (* hardware functions *)
    eapply hw_step; eauto. eapply WTS; eauto. eapply hd_tf; eauto.
Qed.

End WITH_SE.

(** ** The forward simulation *)

Definition dev0 : vdev := fun _ => vreset.

Lemma dev0_init: vinit dev0.
Proof. intros u. reflexivity. Qed.

Lemma dev0_ready: all_ready dev0.
Proof. intros u. split; cbn; unfold st_idle, st_busy, cmd_none; congruence. Qed.

Hypothesis SKEL: erase_program p = erase_program tp.

Theorem split_fsim:
  forward_simulation cc_ready cc_ready
    (restrict (reserve_mmio (RTL.semantics p)) wt_c wt_c (pt_inv p))
    (vproduct_tp units tp).
Proof.
  constructor.
  eapply Forward_simulation with (fsim_order := fun (_ _: unit) => False)
                                 (fsim_match_states := fun se1 _ _ (_: unit) s1 s2 => match_states se1 s1 s2).
  - cbn. exact SKEL.
  - intros se1 se2 w Hse VALID. cbn in Hse. subst se2. constructor.
    + (* valid queries *)
      intros q1 [q2 d] [Hq _]. cbn in Hq. subst q2. cbn. unfold Genv.is_internal.
      destruct (funct_translated se1 (cq_vf q1)) as [|fd tfd MF]; auto.
      inv MF; auto.
    + (* initial states *)
      intros q1 [q2 d] s1 [Hq RD] [INIT _]. cbn in Hq, RD. subst q2. cbn in INIT. inv INIT.
      edestruct find_function_translated as (tfd & TF & MF); eauto.
      exists tt, (Callstate nil vf vargs m, d). split.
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
      exists tt, (Returnstate stk' vres m', d'). split.
      * constructor. cbn. constructor.
      * constructor; auto.
    + (* steps *)
      intros s1 t s1' [STEP ([se' sg] & SI & IS1 & IS2)] i s2 MS.
      assert (WTS: forall stk f sp pc rs m env, s1 = State stk f sp pc rs m ->
                     type_function f = OK env -> wt_regset env rs).
      { intros. subst. cbn in IS1. eapply pt_state_regs; eauto. }
      destruct (step_sim se1 VALID s1 t s1' s2 WTS STEP MS) as (s2' & P2 & M2).
      exists tt, s2'. split; auto.
  - intros []. constructor. intros [] [].
Qed.

End PRESERVATION.

(** * From [ursa_split] to the simulation *)

(** The hardware units of a split program: unit number -> function. *)
Definition units_of (designs: list (kdesign * function)) (u: int) : option function :=
  match List.find (fun d => Int.eq (Int.repr (unit_id_of (kd_name (fst d)))) u) designs with
  | Some (_, f) => Some f
  | None => None
  end.

Lemma units_of_spec designs kd f:
  In (kd, f) designs -> uids_distinct (List.map (fun d => kd_name (fst d)) designs) = true ->
  units_of designs (uid_of (kd_name kd)) = Some f.
Proof.
  induction designs as [|[kd0 f0] ds IH]; intros IN D; [contradiction|].
  cbn in D. apply andb_prop in D. destruct D as [D1 D2]. unfold units_of; cbn.
  destruct (Int.eq (Int.repr (unit_id_of (kd_name kd0))) (uid_of (kd_name kd))) eqn:E.
  - destruct IN as [EQ | IN]. inv EQ; auto. exfalso. rewrite forallb_forall in D1.
    specialize (D1 (kd_name kd) (in_map (fun d => kd_name (fst d)) ds (kd, f) IN)).
    unfold uid_of in E. rewrite E in D1. discriminate.
  - destruct IN as [EQ | IN].
    + inv EQ. unfold uid_of in E. rewrite Int.eq_true in E. discriminate.
    + apply IH; auto.
Qed.

Lemma upcall_nodes_complete f n i:
  f.(fn_code)!n = Some i -> needs_upcall i = true -> In n (upcall_nodes f).
Proof.
  intros C NU. unfold upcall_nodes. rewrite PTree.fold_spec.
  apply PTree.elements_correct in C.
  assert (KEEP: forall l acc, In n acc ->
            In n (fold_left (fun a p => if needs_upcall (snd p) then fst p :: a else a) l acc)).
  { induction l as [|[n0 i0] l IH]; intros acc IN; cbn; auto.
    apply IH. destruct (needs_upcall i0); auto with coqlib. }
  assert (GEN: forall l acc, In (n, i) l ->
            In n (fold_left (fun a p => if needs_upcall (snd p) then fst p :: a else a) l acc)).
  { induction l as [|[n0 i0] l IH]; intros acc IN; [contradiction|].
    cbn. destruct IN as [E | IN].
    - inv E. apply KEEP. rewrite NU. auto with coqlib.
    - apply IH; auto. }
  apply GEN; auto.
Qed.

(** How [ursa_split] relates definitions. *)
Inductive gsplit (designs: list (kdesign * function)) (id: ident) :
          globdef fundef unit -> globdef fundef unit -> Prop :=
  | gsplit_same g: gsplit designs id g g
  | gsplit_hw f stub:
      In (transl_function id f, f) designs ->
      transl_stub id f (upcall_nodes f) = OK stub ->
      gsplit designs id (Gfun (Internal f)) (Gfun (Internal stub)).

Definition dsplit designs (a b: ident * globdef fundef unit) : Prop :=
  fst a = fst b /\ gsplit designs (fst a) (snd a) (snd b).

Lemma split_def_rel designs d d' ds:
  split_def d = OK (d', ds) -> List.incl ds designs -> dsplit designs d d'.
Proof.
  unfold split_def. intros S INC. destruct d as [id g].
  destruct g as [[f|ef]|v]; try (inv S; split; auto; constructor; fail).
  destruct (is_hardware_function id).
  - destruct (transl_stub id f (kd_upcalls (transl_function id f))) as [stub|msg] eqn:T; inv S.
    split; auto. cbn. apply gsplit_hw; auto. apply INC; auto with coqlib.
  - inv S. split; auto. constructor.
Qed.

Lemma of_list_rel {A B: Type} (R: positive -> A -> B -> Prop) l1 l2:
  list_forall2 (fun a b => fst a = fst b /\ R (fst a) (snd a) (snd b)) l1 l2 ->
  forall id, option_rel (R id) (PTree_Properties.of_list l1)!id (PTree_Properties.of_list l2)!id.
Proof.
  unfold PTree_Properties.of_list.
  assert (G: forall l1 l2 m1 m2,
    list_forall2 (fun a b => fst a = fst b /\ R (fst a) (snd a) (snd b)) l1 l2 ->
    (forall id, option_rel (R id) m1!id m2!id) ->
    forall id, option_rel (R id)
      (fold_left (fun m k_v => PTree.set (fst k_v) (snd k_v) m) l1 m1)!id
      (fold_left (fun m k_v => PTree.set (fst k_v) (snd k_v) m) l2 m2)!id).
  { intros l1' l2' m1 m2 F. revert m1 m2.
    induction F as [|a1 al b1 bl [E R1] F IH]; intros m1 m2 M; cbn; auto.
    apply IH. intros id. rewrite !PTree.gsspec. rewrite <- E.
    destruct (peq id (fst a1)); auto. subst. constructor; auto. }
  intros F id. apply G; auto. intros. rewrite !PTree.gempty. constructor.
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
  option_rel (match_globdef tp units) ((prog_defmap p)!id) ((prog_defmap tp)!id).
Proof.
  generalize (split_defmap id). intros R. inv R; constructor.
  match goal with H: gsplit _ _ _ _ |- _ => destruct H as [g | f stub IN T] end.
  - destruct g; constructor. apply match_fundef_same.
  - constructor.
    destruct (transl_stub_shape id f (upcall_nodes f) stub T)
      as (env & live & TF & TE & LV & BD & LB & SG & PR & SS & sn & SH).
    apply match_fundef_hw with id env live (upcall_nodes f) sn. constructor; auto;
      try exact (type_function_correct _ _ TF).
    + exact (UNITS (transl_function id f) f IN).
    + intros; eapply upcall_nodes_complete; eauto.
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
  list_forall2 (fun x y => split_def x = OK y) l1 l ->
  (forall r, In r l -> List.incl (snd r) ds) ->
  list_forall2 (dsplit ds) l1 (List.map fst l).
Proof.
  induction 1 as [|d al [d' dds] bl S F IH]; intros INCL; cbn; constructor.
  - eapply split_def_rel; eauto. apply (INCL (d', dds)); auto with coqlib.
  - apply IH. intros; apply INCL; auto with coqlib.
Qed.

(** ** The central lemma *)

Theorem ursa_split_correct_typed p tp designs units:
  ursa_split p = OK (tp, designs) ->
  (forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f) ->
  forward_simulation cc_ready cc_ready
    (restrict (reserve_mmio (RTL.semantics p)) wt_c wt_c (pt_inv p))
    (vproduct_tp units tp).
Proof.
  unfold ursa_split. intros H UNITS.
  destruct (mmap split_def (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  cbv zeta in H.
  apply mmap_inversion in M.
  assert (DEFS: list_forall2 (dsplit (List.concat (List.map snd l))) (prog_defs p) (List.map fst l)).
  { apply split_defs_rel; auto.
    intros r IN x IX. apply in_concat. exists (snd r). split; auto. apply in_map; auto. }
  destruct (List.concat (List.map snd l)) as [|d ds] eqn:DS.
  - inv H. apply split_fsim.
    + intros id. destruct ((prog_defmap tp)!id) as [g|]; constructor.
      destruct g; constructor. apply match_fundef_same.
    + auto.
  - destruct (negb (mmio_decls_ok p)) eqn:MP; [discriminate|].
    destruct (negb (uids_distinct (List.map (fun d0 => kd_name (fst d0)) (d :: ds)))) eqn:UD; [discriminate|].
    inv H. apply negb_false_iff in MP. apply negb_false_iff in UD.
    apply split_fsim.
    + apply split_match_defmap with (p := p) (designs := d :: ds); auto. all: try (rewrite <- DS; auto); try congruence.
    + apply split_skel with (designs := d :: ds); auto. all: try (rewrite <- DS; auto).
Qed.

(** The source program is well typed when the split program is: software
    functions are shared, and [transl_stub] type-checks every hardware
    function. *)

Lemma ursa_split_wt p tp designs:
  ursa_split p = OK (tp, designs) -> wt_program tp -> wt_program p.
Proof.
  unfold ursa_split. intros H WT.
  destruct (mmap split_def (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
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
    + destruct (transl_stub_shape _ _ _ _ H1) as (env & live & TF & _).
      econstructor. apply type_function_correct; eauto.
Qed.

(** When there is hardware, the MMIO functions are declared in the split
    program. *)

Lemma ursa_split_mmio p tp designs:
  ursa_split p = OK (tp, designs) -> designs <> nil -> mmio_decls_ok tp = true.
Proof.
  unfold ursa_split. intros H NE.
  destruct (mmap split_def (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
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

Theorem ursa_split_correct_polling_in p tp designs units:
  ursa_split p = OK (tp, designs) ->
  (forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_tp units tp).
Proof.
  intros S UN WT.
  apply source_invariant_fsim with (IS := pt_inv p).
  - apply pt_reserve_preserves; auto.
  - eapply ursa_split_correct_typed; eauto.
Qed.

Theorem ursa_split_correct_in p tp designs units:
  ursa_split p = OK (tp, designs) ->
  (forall kd f, In (kd, f) designs -> units (uid_of (kd_name kd)) = Some f) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_t units (RTL.semantics tp)).
Proof. intros S UN WT. eapply gproduct_weaken. eapply ursa_split_correct_polling_in; eauto. Qed.

Lemma ursa_split_units p tp designs:
  ursa_split p = OK (tp, designs) ->
  forall kd f, In (kd, f) designs -> units_of designs (uid_of (kd_name kd)) = Some f.
Proof.
  unfold ursa_split. intros H kd f IN.
  destruct (mmap split_def (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  cbv zeta in H. destruct (List.concat (List.map snd l)) as [|d ds] eqn:DS.
  - inv H. contradiction.
  - destruct (negb (mmio_decls_ok p)); [discriminate|].
    destruct (negb (uids_distinct (List.map (fun d0 => kd_name (fst d0)) (d :: ds)))) eqn:UD; [discriminate|].
    inv H. apply negb_false_iff in UD. apply units_of_spec; auto.
Qed.

Theorem ursa_split_correct_polling p tp designs:
  ursa_split p = OK (tp, designs) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_tp (units_of designs) tp).
Proof. intros S. exact (ursa_split_correct_polling_in _ _ _ _ S (ursa_split_units _ _ _ S)). Qed.

Theorem ursa_split_correct p tp designs:
  ursa_split p = OK (tp, designs) ->
  wt_program p ->
  forward_simulation (wt_c @ cc_ready) (wt_c @ cc_ready)
    (reserve_mmio (RTL.semantics p))
    (vproduct_t (units_of designs) (RTL.semantics tp)).
Proof. intros S. exact (ursa_split_correct_in _ _ _ _ S (ursa_split_units _ _ _ S)). Qed.
