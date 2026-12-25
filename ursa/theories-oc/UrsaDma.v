(** * Ursa Major: a DMA engine, as a device on bits

    A second instance of [UrsaAnyDevice.device], which has nothing to do with
    this compiler.  Definitions only: there is no driver for it here, and no
    good strategy.

    The CPU writes a source, a target and a length to three registers, and
    then the command.  The engine puts the job in its queue and copies some
    bytes at each step.  When a job is done, a read of [COMPLETE] gives the
    address of its target; 0 says that no job is done.

    The address that comes back is one that the CPU has written, as a bare
    word.  The driver uses it as a pointer, so for CompCert's semantics it
    has to be one: the strategy matters. *)

Require Import Coqlib Integers List.
Require Import UrsaCircuit UrsaFlat UrsaAnyDevice.
Import ListNotations.

Local Open Scope Z_scope.

(** The numbers of its registers. *)
Definition SRC : Z := 0.
Definition DST : Z := 1.
Definition LEN : Z := 2.
Definition SUBMIT : Z := 3.
Definition COMPLETE : Z := 4.

(** [j_done] of the [j_len] bytes at [j_src] are at [j_dst]. *)
Record job : Type := mkjob { j_src: Z; j_dst: Z; j_len: Z; j_done: Z }.

Record engine : Type := mkengine {
  e_src: Z; e_dst: Z; e_len: Z;
  (** the jobs that are not done, the oldest first *)
  e_queue: list job;
  (** the targets of those that are, not yet read by the CPU *)
  e_complete: list Z
}.

Section DMA.

(** The number of the device, the size of its queue, and the most bytes that
    it copies in one step. *)
Variable me: int.
Variable depth: nat.
Variable burst: Z.

(** [n] bytes, the lowest first. *)
Definition copied (pm: Z -> Z) (src dst n: Z) : Z -> Z := flat_write pm dst n (flat pm src (Z.to_nat n)).

(** A step copies the next [n] bytes of the oldest job, or says that it is
    done.  The engine does not look at what the CPU waits for. *)
Inductive engine_step : engine -> (Z -> Z) -> engine -> (Z -> Z) -> Prop :=
  | e_copy a b c s d l k n q ok pm:
      0 < n <= burst -> k + n <= l ->
      engine_step (mkengine a b c (mkjob s d l k :: q) ok) pm (mkengine a b c (mkjob s d l (k + n) :: q) ok) (copied pm (s + k) (d + k) n)
  | e_finish a b c s d l q ok pm:
      engine_step (mkengine a b c (mkjob s d l l :: q) ok) pm (mkengine a b c q (ok ++ [d])) pm.

Definition engine_read (r: Z) (e: engine) : Z * engine :=
  if Z.eqb r COMPLETE then
    match e_complete e with
    | [] => (0, e)
    | d :: ok => (d, mkengine (e_src e) (e_dst e) (e_len e) (e_queue e) ok)
    end
  else (0, e).

(** A command that finds the queue full waits on the bus. *)
Definition engine_write (r z: Z) (e: engine) : option engine :=
  if Z.eqb r SRC then Some (mkengine z (e_dst e) (e_len e) (e_queue e) (e_complete e))
  else if Z.eqb r DST then Some (mkengine (e_src e) z (e_len e) (e_queue e) (e_complete e))
  else if Z.eqb r LEN then Some (mkengine (e_src e) (e_dst e) z (e_queue e) (e_complete e))
  else if Z.eqb r SUBMIT then
    if Nat.ltb (length (e_queue e)) depth
    then Some (mkengine (e_src e) (e_dst e) (e_len e) (e_queue e ++ [mkjob (e_src e) (e_dst e) (e_len e) 0]) (e_complete e))
    else None
  else Some e.

Definition dma : device :=
  {| dv_state := engine;
     dv_init e := e_queue e = [] /\ e_complete e = [];
     dv_act := unit;
     dv_run _ _ e pm e' pm' := engine_step e pm e' pm';
     dv_read r e pm z e' pm' := fst r = me /\ engine_read (Int.unsigned (snd r)) e = (z, e') /\ pm' = pm;
     dv_write r z e pm e' pm' := fst r = me /\ engine_write (Int.unsigned (snd r)) z e = Some e' /\ pm' = pm |}.

End DMA.
