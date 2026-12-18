(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Correctness of the HW/SW split at RTL (draft).                     *)
(*                                                                     *)
(*  Source: RTL program p1 (hardware functions are ordinary RTL).      *)
(*  Target: the *product* of the RTL program p2 (hardware functions    *)
(*  replaced by stubs) with the device LTS of the generated units, in  *)
(*  which calls to __ursa_mmio_* are served by the devices, silently.  *)
(*  See docs/correctness.md, section 3.                                *)
(*                                                                     *)
(* *********************************************************************)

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
Require Import Smallstep.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import KIR.
Require Import RTLtoKIR.
Require Import HWStub.
Require Import Device.
Require Import RTLtoKIRproof.
Require Import UrsaCompiler.

Local Open Scope Z_scope.

(** * The product semantics RTL ⊗ devices *)

Definition val_of_bits (k: mmio_kind) (z: Z) : val :=
  match k with
  | MK_i32 => Vint (Int.repr z)
  | MK_i64 => Vlong (Int64.repr z)
  | MK_f32 => Vsingle (Float32.of_bits (Int.repr z))
  | MK_f64 => Vfloat (Float.of_bits (Int64.repr z))
  end.

Definition bits_of_val (k: mmio_kind) (v: val) : option Z :=
  match k, v with
  | MK_i32, Vint n => Some (Int.unsigned n)
  | MK_i64, Vlong n => Some (Int64.unsigned n)
  | MK_f32, Vsingle f => Some (Int.unsigned (Float32.to_bits f))
  | MK_f64, Vfloat f => Some (Int64.unsigned (Float.to_bits f))
  | _, _ => None
  end.

Definition is_mmio_fundef (fd: fundef) : bool :=
  match fd with
  | External (EF_external name _) =>
      match kind_of_read_name name, kind_of_write_name name with
      | None, None => false
      | _, _ => true
      end
  | _ => false
  end.

Definition pstate : Type := (RTL.state * dstate)%type.

Section PRODUCT.

Variable U: units.
Variable ge: genv.

Definition unit_pending (st: kstate) : Prop :=
  st KRstatus = st_busy \/ st KRcmd <> cmd_none.

Definition index_reg (i: Z) : kreg :=
  match reg_of_index i with Some r => r | None => KRcmd end.

(** Clock ticks happen exactly where the simulation bus performs them: when
    the CPU reads a register of a unit that is BUSY or has a pending
    command, the unit first runs until it is neither.  This makes the
    product deterministic. *)
Inductive pstep : pstate -> trace -> pstate -> Prop :=
  | pstep_rtl: forall s t s' ds,
      (forall stk fd args m, s = Callstate stk fd args m -> is_mmio_fundef fd = false) ->
      RTL.step ge s t s' ->
      pstep (s, ds) t (s', ds)
  | pstep_mmio_tick: forall stk name sg u i m ds k d st',
      kind_of_read_name name = Some k ->
      U (Int.signed u) = Some d ->
      unit_pending (ds (Int.signed u)) ->
      kcycle (kreg_width d) d.(kd_rule) (ds (Int.signed u)) = Some st' ->
      pstep (Callstate stk (External (EF_external name sg)) (Vint u :: Vint i :: nil) m, ds)
         E0 (Callstate stk (External (EF_external name sg)) (Vint u :: Vint i :: nil) m,
             dupd ds (Int.signed u) st')
  | pstep_mmio_read: forall stk name sg u i m ds k,
      kind_of_read_name name = Some k ->
      ~ unit_pending (ds (Int.signed u)) ->
      dev_step U ds (Some (MRead (Int.signed u) (Int.signed i)
                                 (ds (Int.signed u) (index_reg (Int.signed i))))) ds ->
      pstep (Callstate stk (External (EF_external name sg)) (Vint u :: Vint i :: nil) m, ds)
         E0 (Returnstate stk (val_of_bits k (ds (Int.signed u) (index_reg (Int.signed i)))) m, ds)
  | pstep_mmio_write: forall stk name sg u i v z m ds k ds',
      kind_of_write_name name = Some k ->
      bits_of_val k v = Some z ->
      dev_step U ds (Some (MWrite (Int.signed u) (Int.signed i) z)) ds' ->
      pstep (Callstate stk (External (EF_external name sg)) (Vint u :: Vint i :: v :: nil) m, ds)
         E0 (Returnstate stk Vundef m, ds').

End PRODUCT.

Definition product_semantics (p: RTL.program) (U: units) : Smallstep.semantics :=
  Semantics (fun ge => pstep U ge)
            (fun s => exists s0, RTL.initial_state p s0 /\ s = (s0, dev_initial))
            (fun s r => RTL.final_state (fst s) r)
            (Genv.globalenv p).

(** * Simulation relation (draft) *)

(** The device of unit [f] is in sync with a source state inside the
    hardware function [f] (correctness.md §3). *)
Definition dev_matches (ptr_enc: block -> ptrofs -> Z -> Prop)
           (f: function) (kd: kdesign) (pc: node) (rs: regset) (st: kstate) : Prop :=
     st KRstatus = st_busy
  /\ st KRpc = Zpos pc
  /\ regs_encode ptr_enc rs st (used_regs f).

(** [match_states] relates
    - source states outside hardware functions to identical target RTL
      states (with any device states in which no unit is BUSY);
    - a source [State] inside hardware function [f] at [pc] to a target
      where the caller's frames match, the stub of [f] is at its polling
      loop with the same [sp] and memory, and the unit of [f] matches.
    The full definition is the next step of the proof development. *)
Parameter match_states: forall (p1 p2: RTL.program) (designs: list kdesign), RTL.state -> pstate -> Prop.

(** * Main lemma of the split *)

Theorem ursa_split_correct:
  forall p1 p2 hw,
  ursa_split p1 = OK (p2, hw) ->
  forward_simulation (RTL.semantics p1)
                     (product_semantics p2 (units_of (List.map fst hw))).
Proof.
  (* Plan (correctness.md §3):
     - non-hardware functions: lock-step, identical states;
     - native instructions of a hardware function: one source step =
       one device tick (pstep_mmio_tick, during the stub's next status poll), by tr_operation_correct /
       tr_condition_correct and kcycle_write_once;
     - upcall instructions: one source step = device stops (UPCALL),
       then the stub's MMIO reads (pstep_mmio_read) recover the argument
       registers (by dev_matches), the stub executes the *same* RTL
       instruction (pstep_rtl, same trace), MMIO writes put back the
       results and the successor pc, RESUME;
     - stuttering measure: remaining stub instructions of the current
       service block + remaining device cycles to the next node. *)
Admitted.

(** Determinism of the product (needed to turn the forward simulation into
    a backward one, as CompCert does): RTL is determinate; MMIO reads are
    answered by the (deterministic) devices; ticks are scheduled
    deterministically by [pstep_mmio_tick]. *)
Theorem product_determinate:
  forall p U, determinate (product_semantics p U).
Proof.
Admitted.
