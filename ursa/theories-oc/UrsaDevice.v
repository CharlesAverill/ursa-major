(** * Hardware units as CompCertO components with private state

    1. [mmio_query]: the outgoing C-level queries that are MMIO calls
       (calls to [__ursa_mmio_*]).
    2. [product]: the *device product* of an open component [L] with a
       device. MMIO calls of [L] never leave the product: while the device
       is not ready to answer, it makes internal steps ([dev_tick], one
       clock cycle each); then it answers ([dev_answer]). Every other
       outgoing call of [L] remains an outgoing call of the product. The
       device state is passed in queries and replies ([li_dev]): it is
       shared with the environment, in particular with re-entrant
       activations of the program.
    3. The *value-level* units of Ursa Major ([vtick], [vanswer]): a unit
       runs the native instructions of an RTL function on a register file
       of CompCert values, one instruction per clock cycle, and stops
       (status UPCALL) at instructions that the CPU must execute. This is
       the device of the split's correctness theorem (UrsaSplitproof.v);
       the Kôika circuits refine it cycle by cycle (RTLtoKIRproof.v). *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Events.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import KIR.
Require Import RTLtoKIR.
Require Import HWStub.
Require Import LanguageInterface.
Require Import Smallstep.
Require UrsaCircuit.
Notation symtbl := Genv.symtbl.

(** ** MMIO queries *)

Inductive mmio_query (se: symtbl) : c_query -> Prop :=
  | mmio_query_read k b sg args m:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      mmio_query se (cq (Vptr b Ptrofs.zero) sg args m)
  | mmio_query_write k b sg args m:
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      mmio_query se (cq (Vptr b Ptrofs.zero) sg args m).

(** Calling the MMIO functions directly (not through a stub) is undefined
    behavior of the source program: [reserve_mmio L] is [L] where such
    calls get stuck. *)

Section RESERVE.

Context {liB: language_interface} (L: semantics li_c liB).

Definition reserve_mmio : semantics li_c liB :=
  {| skel := skel L;
     state := state L;
     activate se :=
       {| genvtype := genvtype (L se);
          step := step (L se);
          valid_query := valid_query (L se);
          initial_state := initial_state (L se);
          at_external s q := at_external (L se) s q /\ ~ mmio_query se q;
          after_external := after_external (L se);
          final_state := final_state (L se);
          globalenv := globalenv (L se) |} |}.

End RESERVE.

(** ** Device state at the interface

    The hardware units are shared by every activation of the program: a
    callback from the environment into the program sees the units as the
    interrupted activation left them, and the environment may itself
    change them.  So, as CompCertO does for memory, the state of the
    units is passed in queries and replies: [li_dev li DS] is [li] with
    the device state attached to each query and reply. *)

Definition li_dev (li: language_interface) (DS: Type) : language_interface :=
  {| query := query li * DS;
     reply := reply li * DS;
     entry q := entry (fst q) |}.

(** ** The device product *)

Section PRODUCT.

Context {liB: language_interface}.
Context (DS: Type)
        (dev_tick: symtbl -> DS -> c_query -> DS -> Prop)
        (dev_answer: symtbl -> DS -> c_query -> c_reply -> DS -> Prop).
Context (L: semantics li_c liB).

Section WITH_SE.

Context (se: symtbl).

Definition pstate : Type := (state L * DS)%type.

Inductive pstep : pstate -> trace -> pstate -> Prop :=
  | pstep_internal s t s' ds:
      Step (L se) s t s' ->
      pstep (s, ds) t (s', ds)
  | pstep_tick s q ds ds':
      at_external (L se) s q ->
      mmio_query se q ->
      dev_tick se ds q ds' ->
      pstep (s, ds) E0 (s, ds')
  | pstep_mmio s q r s' ds ds':
      at_external (L se) s q ->
      mmio_query se q ->
      dev_answer se ds q r ds' ->
      after_external (L se) s r s' ->
      pstep (s, ds) E0 (s', ds').

Inductive pinitial : query (li_dev liB DS) -> pstate -> Prop :=
  | pinitial_intro q s ds:
      initial_state (L se) q s ->
      pinitial (q, ds) (s, ds).

Inductive pat_external : pstate -> query (li_dev li_c DS) -> Prop :=
  | pat_external_intro s ds q:
      at_external (L se) s q ->
      ~ mmio_query se q ->
      pat_external (s, ds) (q, ds).

Inductive pafter_external : pstate -> reply (li_dev li_c DS) -> pstate -> Prop :=
  | pafter_external_intro s ds r ds' s':
      after_external (L se) s r s' ->
      pafter_external (s, ds) (r, ds') (s', ds').

Inductive pfinal : pstate -> reply (li_dev liB DS) -> Prop :=
  | pfinal_intro s ds r:
      final_state (L se) s r ->
      pfinal (s, ds) (r, ds).

End WITH_SE.

Definition product : semantics (li_dev li_c DS) (li_dev liB DS) :=
  {| skel := skel L;
     state := pstate;
     activate se :=
       {| genvtype := unit;
          step _ := pstep se;
          valid_query (q: query (li_dev liB DS)) := valid_query (L se) (fst q);
          initial_state := pinitial se;
          at_external := pat_external se;
          after_external := pafter_external se;
          final_state := pfinal se;
          globalenv := tt |} |}.

Lemma product_star se s t s' ds:
  Star (L se) s t s' -> Star (product se) (s, ds) t (s', ds).
Proof.
  induction 1 as [| s1 t1 s2 t2 s3 t0 H1 H2 IH Ht].
  - apply star_refl.
  - apply star_step with (t1 := t1) (s2 := (s2, ds)) (t2 := t2); auto.
    cbn. apply pstep_internal; auto.
Qed.

Lemma product_plus se s t s' ds:
  Plus (L se) s t s' -> Plus (product se) (s, ds) t (s', ds).
Proof.
  destruct 1 as [s1 t1 s2 t2 s3 t0 H1 H2 Ht].
  apply plus_left with (t1 := t1) (s2 := (s2, ds)) (t2 := t2); auto.
  cbn. apply pstep_internal; auto.
  apply product_star; auto.
Qed.

End PRODUCT.

(** ** Value-level hardware units *)

Record vunit : Type := mkvunit {
  vu_status: Z;
  vu_cmd: Z;
  vu_pc: node;
  vu_ret: val;
  vu_regs: regset
}.

(** The devices: unit number (as sent by the stubs) -> unit state. *)
Definition vdev := int -> vunit.

Definition vupd (d: vdev) (u: int) (x: vunit) : vdev :=
  fun u' => if Int.eq_dec u' u then x else d u'.

Definition vready (x: vunit) : Prop := x.(vu_status) <> st_busy /\ x.(vu_cmd) = cmd_none.

(** Native instructions do not depend on the global environment or on
    the stack pointer (RTLtoKIR does not translate symbol or stack
    addressing); the unit evaluates them in an empty environment. *)
Definition native_ge : RTL.genv := UrsaCircuit.empty_ge.

(** One clock cycle of the unit implementing [f]; [m] is the memory at the
    time (operations and conditions may test pointer validity). *)
Inductive vtick (f: function) (m: mem) : vunit -> vunit -> Prop :=
  | vtick_start x:
      x.(vu_status) <> st_busy -> x.(vu_cmd) = cmd_start ->
      vtick f m x (mkvunit st_busy cmd_none f.(fn_entrypoint) x.(vu_ret) x.(vu_regs))
  | vtick_resume x:
      x.(vu_status) <> st_busy -> x.(vu_cmd) = cmd_resume ->
      vtick f m x (mkvunit st_busy cmd_none x.(vu_pc) x.(vu_ret) x.(vu_regs))
  | vtick_upcall x i:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some i -> needs_upcall i = true ->
      vtick f m x (mkvunit st_upcall x.(vu_cmd) x.(vu_pc) x.(vu_ret) x.(vu_regs))
  | vtick_nop x s:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Inop s) ->
      vtick f m x (mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs))
  | vtick_op x op args res s e v:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Iop op args res s) ->
      tr_operation op args = Some e ->
      eval_operation native_ge Vundef op x.(vu_regs)##args m = Some v ->
      vtick f m x (mkvunit st_busy x.(vu_cmd) s x.(vu_ret) (x.(vu_regs)#res <- v))
  | vtick_cond x c args s1 s2 e b:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Icond c args s1 s2) ->
      tr_condition c args = Some e ->
      eval_condition c x.(vu_regs)##args m = Some b ->
      vtick f m x (mkvunit st_busy x.(vu_cmd) (if b then s1 else s2) x.(vu_ret) x.(vu_regs))
  | vtick_jump x r tbl n s:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Ijumptable r tbl) ->
      x.(vu_regs)#r = Vint n -> list_nth_z tbl (Int.unsigned n) = Some s ->
      vtick f m x (mkvunit st_busy x.(vu_cmd) s x.(vu_ret) x.(vu_regs))
  | vtick_return x o:
      x.(vu_status) = st_busy -> f.(fn_code)!(x.(vu_pc)) = Some (Ireturn o) ->
      vtick f m x (mkvunit st_done x.(vu_cmd) x.(vu_pc) (regmap_optget o Vundef x.(vu_regs)) x.(vu_regs)).

(** Bus reads and writes of the unit's registers (index map of KIR). *)

Definition vread (x: vunit) (idx: Z) : val :=
  if zeq idx (kreg_index KRstatus) then Vlong (Int64.repr x.(vu_status))
  else if zeq idx (kreg_index KRpc) then Vlong (Int64.repr (Zpos x.(vu_pc)))
  else if zeq idx (kreg_index KRret) then x.(vu_ret)
  else if zeq idx (kreg_index KRcmd) then Vlong (Int64.repr x.(vu_cmd))
  else if zlt 16 idx then x.(vu_regs) # (Z.to_pos (idx - 16))
  else Vundef.

(** A write must fit the register it targets: the command register is two
    bits wide, [pc] must name a node of the function ([1..max_pc], which
    fits the hardware [pc] register), and a pseudo-register must be one of
    the function's ([1..max_reg]): the unit has no others.  Other writes are refused: the device
    gets stuck, so they are not behaviors of the system (the stubs never
    make them, see [UrsaSplitproof]). *)
Definition vwrite (f: function) (x: vunit) (idx: Z) (v: val) : option vunit :=
  if zeq idx (kreg_index KRcmd) then
    match v with
    | Vlong n =>
        if zlt (Int64.unsigned n) 4
        then Some (mkvunit x.(vu_status) (Int64.unsigned n) x.(vu_pc) x.(vu_ret) x.(vu_regs))
        else None
    | _ => None
    end
  else if zeq idx (kreg_index KRpc) then
    match v with
    | Vlong n =>
        if zle 1 (Int64.unsigned n) then
          if zle (Int64.unsigned n) (Zpos (max_pc_function f))
          then Some (mkvunit x.(vu_status) x.(vu_cmd) (Z.to_pos (Int64.unsigned n)) x.(vu_ret) x.(vu_regs))
          else None
        else None
    | _ => None
    end
  else if zlt 16 idx then
    if zle (idx - 16) (Zpos (max_reg_function f)) then
      Some (mkvunit x.(vu_status) x.(vu_cmd) x.(vu_pc) x.(vu_ret) (x.(vu_regs) # (Z.to_pos (idx - 16)) <- v))
    else None
  else None.

Section VDEVICE.

(** [H u]: the RTL function implemented by unit [u], if any. *)
Variable H: int -> option function.

(** At reset every unit is idle, with no command, [pc = 1] and undefined
    registers: the reset state of the generated circuits (UrsaUnit.kinit). *)
Definition vreset : vunit := mkvunit st_idle cmd_none 1%positive Vundef (Regmap.init Vundef).

Definition vinit (d: vdev) : Prop := forall u, d u = vreset.

(** The pseudo-register with index [i], if any, is one of the unit's. *)
Definition has_idx (f: function) (i: Z) : Prop := 16 < i -> In (Z.to_pos (i - 16)) (used_regs f).

Definition typed_as (sg: signature) (v: val) : val := Val.ensure_type v (proj_sig_res sg).

Lemma typed_as_id sg v: Val.has_type v (proj_sig_res sg) -> typed_as sg v = v.
Proof. exact (Val.has_type_ensure v (proj_sig_res sg)). Qed.

Lemma typed_as_or sg v: typed_as sg v = v \/ typed_as sg v = Vundef.
Proof. unfold typed_as, Val.ensure_type. destruct v, (proj_sig_res sg); auto. Qed.

Lemma typed_as_encodes penc sg v z: RTLtoKIRproof.encodes penc v z -> RTLtoKIRproof.encodes penc (typed_as sg v) z.
Proof. intros E. destruct (typed_as_or sg v) as [T|T]; rewrite T; [exact E | exact I]. Qed.

Lemma typed_as_inject j sg v1 v2:
  Val.inject j v1 v2 -> Val.has_type v1 (proj_sig_res sg) -> Val.inject j v1 (typed_as sg v2).
Proof.
  intros I T. inv I; try constructor; rewrite typed_as_id; try exact T; econstructor; eauto.
Qed.

Lemma has_idx_ctl f z: 0 <= z <= 16 -> has_idx f (Int.unsigned (Int.repr z)).
Proof.
  intros B L. rewrite Int.unsigned_repr in L by (change Int.max_unsigned with 4294967295; lia). lia.
Qed.

(** The registers of the function's instructions are the unit's. *)
Lemma add_regs_mono l: forall s r, s!r <> None -> (fold_left add_reg l s)!r <> None.
Proof.
  induction l as [|x l IH]; intros s r N; [exact N|]. cbn [fold_left]. apply IH. unfold add_reg.
  rewrite PTree.gsspec. destruct (peq r x); [discriminate | exact N].
Qed.

Lemma add_regs_in l: forall s r, In r l -> (fold_left add_reg l s)!r <> None.
Proof.
  induction l as [|x l IH]; intros s r IN; [contradiction|]. cbn [fold_left]. destruct IN as [->|IN]; [|apply IH; exact IN].
  apply add_regs_mono. unfold add_reg. rewrite PTree.gss. discriminate.
Qed.

Lemma regs_of_instr_mono s i r: s!r <> None -> (regs_of_instr s i)!r <> None.
Proof.
  intros N. unfold regs_of_instr. pose proof (add_regs_mono (instr_uses i) s r N) as X.
  destruct (instr_defs i) as [d|]; [|exact X]. unfold add_reg at 1. rewrite PTree.gsspec. destruct (peq r d); [discriminate | exact X].
Qed.

Lemma used_uses f n i r: f.(fn_code)!n = Some i -> In r (instr_uses i) -> In r (used_regs f).
Proof.
  intros C IN. unfold used_regs. rewrite PTree.fold_spec. generalize (fold_left add_reg (fn_params f) (PTree.empty unit)). intros s0.
  apply PTree.elements_correct in C. revert C. generalize (PTree.elements (fn_code f)). intros l C.
  assert (M: forall l s, s!r <> None -> (fold_left (fun a (p: positive * instruction) => regs_of_instr a (snd p)) l s)!r <> None).
  { induction l0 as [|x l0 IH]; intros s N; [exact N|]. cbn [fold_left]. apply IH. apply regs_of_instr_mono. exact N. }
  assert (X: (fold_left (fun a (p: positive * instruction) => regs_of_instr a (snd p)) l s0)!r <> None).
  { revert s0. induction l as [|x l IH]; intros s0; [contradiction|]. cbn [fold_left]. destruct C as [->|C]; [|apply IH; exact C].
    apply M. cbn [snd]. unfold regs_of_instr. pose proof (add_regs_in (instr_uses i) s0 r IN) as X.
    destruct (instr_defs i) as [d|]; [|exact X]. unfold add_reg at 1. rewrite PTree.gsspec. destruct (peq r d); [discriminate | exact X]. }
  destruct ((fold_left (fun a (p: positive * instruction) => regs_of_instr a (snd p)) l s0)!r) as [[]|] eqn:E; [|congruence].
  apply PTree.elements_correct in E. apply (in_map fst) in E. exact E.
Qed.

Inductive vtick_q (se: symtbl) : vdev -> c_query -> vdev -> Prop :=
  | vtick_q_intro d k b sg u i m f x':
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ vready (d u) ->
      vtick f m (d u) x' ->
      vtick_q se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (vupd d u x').

(** The CPU reads and writes a unit's registers only while the unit is
    ready: other accesses are refused, so that the system would be stuck.
    That the stubs never make them is part of the proof.

    It reads only registers that the unit has ([has_idx]), and what it
    gets is of the type that the read function returns ([typed_as]): the
    value of the register, or an undefined one if it is of another type. *)
Inductive vanswer (se: symtbl) : vdev -> c_query -> c_reply -> vdev -> Prop :=
  | vanswer_read d k b sg u i m f:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      vready (d u) ->
      has_idx f (Int.unsigned i) ->
      vanswer se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                   (cr (typed_as sg (vread (d u) (Int.unsigned i))) m) d
  | vanswer_write d k b sg u i v m f x':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      H u = Some f ->
      vready (d u) ->
      vwrite f (d u) (Int.unsigned i) v = Some x' ->
      vanswer se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                   (cr Vundef m) (vupd d u x').


(** Reads that return a value of the read function's result type (the
    hardware moves each register with the transfer of its type). *)
Inductive vanswer_t (se: symtbl) : vdev -> c_query -> c_reply -> vdev -> Prop :=
  | vanswer_t_read d k b sg u i m f:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      vready (d u) ->
      Val.has_type (vread (d u) (Int.unsigned i)) (proj_xtype (xtype_of_kind k)) ->
      has_idx f (Int.unsigned i) ->
      vanswer_t se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                     (cr (vread (d u) (Int.unsigned i)) m) d
  | vanswer_t_write d k b sg u i v m f x':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      H u = Some f ->
      vready (d u) ->
      vwrite f (d u) (Int.unsigned i) v = Some x' ->
      vanswer_t se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                     (cr Vundef m) (vupd d u x').

Definition vproduct_t {liB} (L: semantics li_c liB) : semantics (li_dev li_c vdev) (li_dev liB vdev) :=
  product vdev vtick_q vanswer_t L.



End VDEVICE.
