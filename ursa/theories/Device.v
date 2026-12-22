(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Joining CompCert and hardware semantics at the level of traces.    *)
(*                                                                     *)
(*  The compiled software talks to the hardware units only through     *)
(*  the external functions __ursa_mmio_{read,write}_<k>.  In CompCert, *)
(*  an external call is an event of the trace.  Hence the trace of the *)
(*  compiled program contains the whole MMIO conversation, in order,   *)
(*  interleaved with the real I/O events.  This file defines           *)
(*    - MMIO operations and how they appear as events,                 *)
(*    - the device LTS of a set of KIR units (labels: MMIO ops,        *)
(*      silent clock ticks),                                           *)
(*    - device-consistency of a trace, erasure of MMIO events, and     *)
(*    - the behaviors of the CPU + devices system.                     *)
(*  See docs/correctness.md, section 2.                                *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Values.
Require Import Events.
Require Import Smallstep.
Require Import Behaviors.
Require Import KIR.
Require Import HWStub.

Local Open Scope Z_scope.

(** * MMIO operations *)

Inductive mmio_op : Type :=
  | MRead (unit idx: Z) (v: Z)     (**r CPU reads register [idx] of [unit], obtains [v] *)
  | MWrite (unit idx: Z) (v: Z).   (**r CPU writes [v] into register [idx] of [unit] *)

(** Bit-level view of the value transferred by an MMIO call of kind [k]. *)
Definition eventval_bits (k: mmio_kind) (ev: eventval) : option Z :=
  match k, ev with
  | MK_i32, EVint n => Some (Int.unsigned n)
  | MK_i64, EVlong n => Some (Int64.unsigned n)
  | MK_f32, EVsingle f => Some (Int.unsigned (Float32.to_bits f))
  | MK_f64, EVfloat f => Some (Int64.unsigned (Float.to_bits f))
  | _, _ => None
  end.

Definition kind_of_read_name (s: string) : option mmio_kind :=
  if String.eqb s (mmio_read_name MK_i32) then Some MK_i32 else
  if String.eqb s (mmio_read_name MK_i64) then Some MK_i64 else
  if String.eqb s (mmio_read_name MK_f32) then Some MK_f32 else
  if String.eqb s (mmio_read_name MK_f64) then Some MK_f64 else None.

Definition kind_of_write_name (s: string) : option mmio_kind :=
  if String.eqb s (mmio_write_name MK_i32) then Some MK_i32 else
  if String.eqb s (mmio_write_name MK_i64) then Some MK_i64 else
  if String.eqb s (mmio_write_name MK_f32) then Some MK_f32 else
  if String.eqb s (mmio_write_name MK_f64) then Some MK_f64 else None.

(** Is this event an MMIO call?  [None]: not MMIO (a real I/O event).
    [Some None]: an ill-formed MMIO call.  [Some (Some op)]: an MMIO op. *)
Definition mmio_of_event (e: event) : option (option mmio_op) :=
  match e with
  | Event_syscall name args res =>
      match kind_of_read_name name, kind_of_write_name name with
      | Some k, _ =>
          Some (match args, eventval_bits k res with
                | EVint u :: EVint i :: nil, Some v => Some (MRead (Int.signed u) (Int.signed i) v)
                | _, _ => None
                end)
      | None, Some k =>
          Some (match args with
                | EVint u :: EVint i :: a :: nil =>
                    match eventval_bits k a with
                    | Some v => Some (MWrite (Int.signed u) (Int.signed i) v)
                    | None => None
                    end
                | _ => None
                end)
      | None, None => None
      end
  | _ => None
  end.

Definition is_mmio (e: event) : bool :=
  match mmio_of_event e with Some _ => true | None => false end.

(** Erasure of MMIO events (finite traces). *)
Definition erase (t: trace) : trace := List.filter (fun e => negb (is_mmio e)) t.

Lemma erase_app: forall t1 t2, erase (t1 ** t2) = erase t1 ** erase t2.
Proof. intros. unfold erase, Eapp. apply List.filter_app. Qed.

Lemma erase_E0: erase E0 = E0.
Proof. reflexivity. Qed.

(** * The device LTS *)

(** The units of a system, indexed by their MMIO unit number. *)
Definition units := Z -> option kdesign.

Definition units_of (ds: list kdesign) : units :=
  fun u => List.find (fun d => Z.eqb (unit_id_of d.(kd_name)) u) ds.

(** State of all devices: one register valuation per unit. *)
Definition dstate := Z -> kstate.

Definition reg_of_index (i: Z) : option kreg :=
  if Z.eqb i 0 then Some KRcmd else
  if Z.eqb i 1 then Some KRstatus else
  if Z.eqb i 2 then Some KRpc else
  if Z.eqb i 3 then Some KRret else
  if Z.ltb 16 i then Some (KRpseudo (Z.to_pos (i - 16))) else None.

Lemma reg_of_index_kreg_index: forall r,
  (forall f a b, r <> KRext f a b) -> reg_of_index (kreg_index r) = Some r.
Proof.
  destruct r; intros NE; try reflexivity.
  2: { exfalso. eapply NE; eauto. }
  unfold kreg_index, reg_of_index.
  replace (16 + Z.pos r - 16) with (Z.pos r) by lia.
  destruct (Z.eqb_spec (16 + Z.pos r) 0); try lia.
  destruct (Z.eqb_spec (16 + Z.pos r) 1); try lia.
  destruct (Z.eqb_spec (16 + Z.pos r) 2); try lia.
  destruct (Z.eqb_spec (16 + Z.pos r) 3); try lia.
  destruct (Z.ltb_spec 16 (16 + Z.pos r)); try lia.
  reflexivity.
Qed.

Definition kset (d: kdesign) (st: kstate) (r: kreg) (v: Z) : kstate :=
  fun r' => if kreg_eq r' r then mask (kreg_width d r) v else st r'.

Definition dupd (ds: dstate) (u: Z) (st: kstate) : dstate :=
  fun u' => if Z.eq_dec u' u then st else ds u'.

Inductive dev_step (U: units) : dstate -> option mmio_op -> dstate -> Prop :=
  | dev_tick: forall ds u d st',
      U u = Some d ->
      kcycle (kreg_width d) d.(kd_rule) (ds u) = Some st' ->
      dev_step U ds None (dupd ds u st')
  | dev_write: forall ds u d i r v,
      U u = Some d ->
      reg_of_index i = Some r ->
      dev_step U ds (Some (MWrite u i v)) (dupd ds u (kset d (ds u) r v))
  | dev_read: forall ds u d i r,
      U u = Some d ->
      reg_of_index i = Some r ->
      dev_step U ds (Some (MRead u i (ds u r))) ds.

(** Running the devices through a sequence of MMIO operations, with any
    number of clock ticks in between. *)
Inductive dev_accepts (U: units) : dstate -> list mmio_op -> dstate -> Prop :=
  | dev_accepts_nil: forall ds, dev_accepts U ds nil ds
  | dev_accepts_tick: forall ds ds' ops ds'',
      dev_step U ds None ds' -> dev_accepts U ds' ops ds'' -> dev_accepts U ds ops ds''
  | dev_accepts_op: forall ds op ds' ops ds'',
      dev_step U ds (Some op) ds' -> dev_accepts U ds' ops ds'' ->
      dev_accepts U ds (op :: ops) ds''.

Definition dev_initial : dstate := fun _ _ => 0.

(** MMIO projection of a trace; [None] if it contains an ill-formed MMIO call. *)
Fixpoint mmio_ops (t: trace) : option (list mmio_op) :=
  match t with
  | nil => Some nil
  | e :: t' =>
      match mmio_of_event e, mmio_ops t' with
      | None, Some ops => Some ops
      | Some (Some op), Some ops => Some (op :: ops)
      | _, _ => None
      end
  end.

Definition device_consistent (U: units) (t: trace) : Prop :=
  exists ops ds, mmio_ops t = Some ops /\ dev_accepts U dev_initial ops ds.

(** Infinite traces: every finite prefix is consistent. *)
Definition device_consistent_inf (U: units) (T: traceinf) : Prop :=
  forall t T', T = t *** T' -> device_consistent U t.

(** Erasure on infinite traces is a relation: an infinite trace whose
    tail consists only of MMIO events erases to a finite trace (the
    hardware keeps the CPU busy forever: the system diverges silently). *)
CoInductive erase_inf : traceinf -> traceinf -> Prop :=
  | erase_inf_keep: forall e T T',
      is_mmio e = false -> erase_inf T T' -> erase_inf (Econsinf e T) (Econsinf e T')
  | erase_inf_drop: forall e T T',
      is_mmio e = true -> erase_inf T T' -> erase_inf (Econsinf e T) T'.
(* Note: [erase_inf_drop] can only be applied finitely often between two
   kept events in a productive derivation of [erase_inf T T']; the case of
   an eventually-all-MMIO trace is [erases_to_finite] below. *)

Definition erases_to_finite (T: traceinf) (t: trace) : Prop :=
  exists t0 T', T = t0 *** T' /\ erase t0 = t /\
    (forall t1 T1, T' = t1 *** T1 -> erase t1 = E0).

(** * System behaviors *)

Inductive erase_behavior : program_behavior -> program_behavior -> Prop :=
  | erase_terminates: forall t r,
      erase_behavior (Terminates t r) (Terminates (erase t) r)
  | erase_diverges: forall t,
      erase_behavior (Diverges t) (Diverges (erase t))
  | erase_goes_wrong: forall t,
      erase_behavior (Goes_wrong t) (Goes_wrong (erase t))
  | erase_reacts: forall T T',
      erase_inf T T' -> erase_behavior (Reacts T) (Reacts T')
  | erase_reacts_silently: forall T t,
      erases_to_finite T t -> erase_behavior (Reacts T) (Diverges t).

Definition behavior_device_consistent (U: units) (beh: program_behavior) : Prop :=
  match beh with
  | Terminates t _ | Diverges t | Goes_wrong t => device_consistent U t
  | Reacts T => device_consistent_inf U T
  end.

(** The behaviors of the CPU running [L] (e.g. [Asm.semantics asm])
    connected to the units [U]. *)
Definition sys_behaves (L: Smallstep.semantics) (U: units) (beh: program_behavior) : Prop :=
  exists beh', program_behaves L beh'
            /\ behavior_device_consistent U beh'
            /\ erase_behavior beh' beh.

(** * Basic properties *)

Lemma dev_read_deterministic:
  forall U ds u i v1 v2 ds1 ds2,
  dev_step U ds (Some (MRead u i v1)) ds1 ->
  dev_step U ds (Some (MRead u i v2)) ds2 ->
  v1 = v2 /\ ds1 = ds2.
Proof.
  intros. inv H. inv H0. split; [congruence | auto].
Qed.

Lemma dev_tick_unit_deterministic:
  forall (U: units) ds u d st1 st2,
  U u = Some d ->
  kcycle (kreg_width d) d.(kd_rule) (ds u) = Some st1 ->
  kcycle (kreg_width d) d.(kd_rule) (ds u) = Some st2 ->
  st1 = st2.
Proof. intros. congruence. Qed.
