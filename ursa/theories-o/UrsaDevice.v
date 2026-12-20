(** * Hardware units as CompCertO components with private state

    1. [mmio_query]: the outgoing C-level queries that are MMIO calls
       (calls to [__ursa_mmio_*]).
    2. [product]: the *device product* of an open component [L] with a
       device. MMIO calls of [L] never leave the product: while the device
       is not ready to answer, it makes internal steps ([dev_tick], one
       clock cycle each); then it answers ([dev_answer]). The device state
       is private. Every other outgoing call of [L] remains an outgoing
       call of the product.
    3. [product_fsim], [product_fsim_cc]: the device product preserves
       open simulations (for [cc_id], and for any MMIO-transparent
       convention).
    4. The *value-level* units of Ursa Major ([vtick], [vanswer]): a unit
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

(** ** The device product *)

Section PRODUCT.

Context {liB: language_interface}.
Context (DS: Type)
        (dev_init: DS -> Prop)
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

Inductive pinitial (q: query liB) : pstate -> Prop :=
  | pinitial_intro s ds:
      initial_state (L se) q s ->
      dev_init ds ->
      pinitial q (s, ds).

Inductive pat_external : pstate -> c_query -> Prop :=
  | pat_external_intro s ds q:
      at_external (L se) s q ->
      ~ mmio_query se q ->
      pat_external (s, ds) q.

Inductive pafter_external : pstate -> c_reply -> pstate -> Prop :=
  | pafter_external_intro s ds r s':
      after_external (L se) s r s' ->
      pafter_external (s, ds) r (s', ds).

Inductive pfinal : pstate -> reply liB -> Prop :=
  | pfinal_intro s ds r:
      final_state (L se) s r ->
      pfinal (s, ds) r.

End WITH_SE.

Definition product : semantics li_c liB :=
  {| skel := skel L;
     state := pstate;
     activate se :=
       {| genvtype := unit;
          step _ := pstep se;
          valid_query := valid_query (L se);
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

(** ** The device product preserves open simulations *)

(** A convention on the outgoing C interface is MMIO-transparent when it
    relates MMIO calls only to MMIO calls, on which the device behaves
    the same way. *)

Definition mmio_transparent {DS: Type}
           (dev_tick: symtbl -> DS -> c_query -> DS -> Prop)
           (dev_answer: symtbl -> DS -> c_query -> c_reply -> DS -> Prop)
           (cc: callconv li_c li_c) : Prop :=
  forall w se1 se2 q1 q2,
  match_senv cc w se1 se2 ->
  match_query cc w q1 q2 ->
  (mmio_query se1 q1 <-> mmio_query se2 q2) /\
  (forall ds ds', dev_tick se1 ds q1 ds' -> dev_tick se2 ds q2 ds') /\
  (forall ds r1 ds', dev_answer se1 ds q1 r1 ds' ->
   exists r2, dev_answer se2 ds q2 r2 ds' /\ match_reply cc w r1 r2).

Lemma cc_id_mmio_transparent {DS} dt da: @mmio_transparent DS dt da cc_id.
Proof.
  intros w se1 se2 q1 q2 Hse Hq. cbn in Hse, Hq. subst. split; [tauto|]. split; auto.
  intros. exists r1. split; auto. reflexivity.
Qed.

Section PRODUCT_FSIM.

Context {DS: Type} (dinit: DS -> Prop)
        (dtick: symtbl -> DS -> c_query -> DS -> Prop)
        (danswer: symtbl -> DS -> c_query -> c_reply -> DS -> Prop).
Context {liB1 liB2: language_interface} (ccA: callconv li_c li_c) (ccB: callconv liB1 liB2).
Context (L1: semantics li_c liB1) (L2: semantics li_c liB2).

Theorem product_fsim_cc:
  mmio_transparent dtick danswer ccA ->
  forward_simulation ccA ccB L1 L2 ->
  forward_simulation ccA ccB (product DS dinit dtick danswer L1)
                             (product DS dinit dtick danswer L2).
Proof.
  intros HT [[index order ms Hsk props wf]].
  constructor.
  eapply Forward_simulation with
    (fsim_match_states := fun se1 se2 w i (s1: pstate DS L1) (s2: pstate DS L2) =>
       ms se1 se2 w i (fst s1) (fst s2) /\ snd s1 = snd s2); eauto.
  intros se1 se2 w Hse Hse1.
  specialize (props se1 se2 w Hse Hse1).
  constructor.
  - (* valid queries *)
    intros q1 q2 Hq. cbn. eapply fsim_match_valid_query; eauto.
  - (* initial states *)
    intros q1 q2 [s1 ds] Hq Hs1. inv Hs1.
    edestruct (@fsim_match_initial_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (i & s2 & A & B); eauto.
    exists i, (s2, ds). split. constructor; auto. split; auto.
  - (* final states *)
    intros i [s1 ds1] [s2 ds2] r1 [Hms Hds] Hf. cbn in *. inv Hf.
    edestruct (@fsim_match_final_states _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (r2 & A & B); eauto.
    exists r2. split; auto. constructor; auto.
  - (* outgoing calls (other than MMIO) *)
    intros i [s1 ds1] [s2 ds2] q1 [Hms Hds] Hq. cbn in *. subst ds2. inv Hq.
    edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
      as (wA & q2 & A & B & C & D); eauto.
    destruct (HT wA se1 se2 q1 q2 C B) as [Hiff _].
    exists wA, q2. split; [constructor; auto; rewrite <- Hiff; auto|].
    split; [exact B|]. split; [exact C|].
    intros r1 r2 [s1' ds1'] Hr Haft. inv Haft.
    edestruct D as (i' & s2' & E & F); eauto.
    exists i', (s2', ds1'). split. constructor; auto. split; auto.
  - (* steps *)
    intros [s1 ds] t [s1' ds'] Hstep i [s2 ds2] [Hms Hds]. cbn in *. subst ds2.
    inv Hstep.
    + (* internal step of the CPU side *)
      edestruct (@fsim_simulation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
        as (i' & s2' & A & B); eauto.
      exists i', (s2', ds'). split; [|split; auto].
      destruct A as [A | [A C]].
      * left. apply (product_plus DS dinit dtick danswer); auto.
      * right. split; auto. apply (product_star DS dinit dtick danswer); auto.
    + (* a clock cycle of the devices *)
      edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
        as (wA & q2 & A & B & C & D); eauto.
      destruct (HT wA se1 se2 q q2 C B) as (Hiff & Htick & _).
      exists i, (s2, ds'). split; [|split; auto].
      left. apply plus_one. eapply pstep_tick; eauto. apply Hiff; auto.
    + (* an MMIO call answered by the devices *)
      edestruct (@fsim_match_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ props)
        as (wA & q2 & A & B & C & D); eauto.
      destruct (HT wA se1 se2 q q2 C B) as (Hiff & _ & Hans).
      edestruct Hans as (r2 & Hr2 & Hrr); eauto.
      edestruct D as (i' & s2' & E & F); eauto.
      exists i', (s2', ds'). split; [|split; auto].
      left. apply plus_one. eapply pstep_mmio; eauto. apply Hiff; auto.
Qed.

End PRODUCT_FSIM.

Corollary product_fsim {DS} dinit dtick danswer {liB} (L1 L2: semantics li_c liB):
  forward_simulation cc_id cc_id L1 L2 ->
  forward_simulation cc_id cc_id (product DS dinit dtick danswer L1)
                                 (product DS dinit dtick danswer L2).
Proof.
  apply product_fsim_cc. apply cc_id_mmio_transparent.
Qed.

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

Inductive vtick_q (se: symtbl) : vdev -> c_query -> vdev -> Prop :=
  | vtick_q_intro d k b sg u i m f x':
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ vready (d u) ->
      vtick f m (d u) x' ->
      vtick_q se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (vupd d u x').

Inductive vanswer (se: symtbl) : vdev -> c_query -> c_reply -> vdev -> Prop :=
  | vanswer_read d k b sg u i m f:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      (Int.unsigned i = kreg_index KRstatus -> vready (d u)) ->
      vanswer se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                   (cr (vread (d u) (Int.unsigned i)) m) d
  | vanswer_write d k b sg u i v m f x':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      H u = Some f ->
      vwrite f (d u) (Int.unsigned i) v = Some x' ->
      vanswer se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                   (cr Vundef m) (vupd d u x').

(** The value-level device product. *)
Definition vproduct {liB} (L: semantics li_c liB) : semantics li_c liB :=
  product vdev vinit vtick_q vanswer L.

(** Reads that return a value of the read function's result type (the
    hardware moves each register with the transfer of its type). *)
Inductive vanswer_t (se: symtbl) : vdev -> c_query -> c_reply -> vdev -> Prop :=
  | vanswer_t_read d k b sg u i m f:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      H u = Some f ->
      (Int.unsigned i = kreg_index KRstatus -> vready (d u)) ->
      Val.has_type (vread (d u) (Int.unsigned i)) (xtype_of_kind k) ->
      vanswer_t se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m)
                     (cr (vread (d u) (Int.unsigned i)) m) d
  | vanswer_t_write d k b sg u i v m f x':
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      H u = Some f ->
      vwrite f (d u) (Int.unsigned i) v = Some x' ->
      vanswer_t se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                     (cr Vundef m) (vupd d u x').

Lemma vanswer_t_vanswer se d q r d': vanswer_t se d q r d' -> vanswer se d q r d'.
Proof. intros A. inv A; econstructor; eauto. Qed.

Definition vproduct_t {liB} (L: semantics li_c liB) : semantics li_c liB :=
  product vdev vinit vtick_q vanswer_t L.

(** Typed reads are reads: the typed product refines the untyped one. *)
Lemma vproduct_t_fsim {liB} (L: semantics li_c liB):
  forward_simulation cc_id cc_id (vproduct_t L) (vproduct L).
Proof.
  constructor.
  eapply Forward_simulation with (fsim_order := fun (_ _: unit) => False)
                                 (fsim_match_states := fun _ _ _ (_: unit) (s1: pstate vdev L) (s2: pstate vdev L) => s1 = s2).
  - reflexivity.
  - intros se1 se2 w Hse VALID. cbn in Hse. subst se2. constructor.
    + intros q1 q2 Hq. cbn in Hq. subst. reflexivity.
    + intros q1 q2 s1 Hq INIT. cbn in Hq. subst. exists tt, s1. auto.
    + intros i s1 s2 r1 E F. subst. exists r1. split; auto. reflexivity.
    + intros i s1 s2 q1 E A. subst. exists tt, q1. split; auto. split; [reflexivity|]. split; [reflexivity|].
      intros r1 r2 s1' Hr AF. cbn in Hr. subst. exists tt, s1'. auto.
    + intros s1 t s1' STEP i s2 E. subst. exists tt, s1'. split; auto. left. apply plus_one.
      destruct STEP; [econstructor 1|econstructor 2|econstructor 3]; eauto.
      eapply vanswer_t_vanswer; eauto.
  - intros i. destruct i. constructor. intros y Hy. contradiction.
Qed.

End VDEVICE.
