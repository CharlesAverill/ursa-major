(** * Ursa Major: a DMA engine, as a device on bits

    A second instance of [UrsaAnyDevice.device], which has nothing to do with
    this compiler.  Definitions only; [UrsaDmaCopy] has a good strategy for
    it, and [UrsaDmaDriver] a driver and the theorem.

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

(** The registers and the queue.  In the engine they hold words ([W] is [Z]);
    the strategy has a copy with CompCert's values ([UrsaDmaCopy.shadow]). *)
Section REGISTERS.

Variable W: Type.
Variable zero: W.

(** [j_done] of the [j_len] bytes at [j_src] are at [j_dst]. *)
Record job : Type := mkjob { j_src: W; j_dst: W; j_len: W; j_done: Z }.

Record engine : Type := mkengine {
  e_src: W; e_dst: W; e_len: W;
  (** the jobs that are not done, the oldest first *)
  e_queue: list job;
  (** the targets of those that are, not yet read by the CPU *)
  e_complete: list W
}.

Definition engine_read (r: Z) (e: engine) : W * engine :=
  if Z.eqb r COMPLETE then
    match e_complete e with
    | [] => (zero, e)
    | d :: ok => (d, mkengine (e_src e) (e_dst e) (e_len e) (e_queue e) ok)
    end
  else (zero, e).

(** A command that finds [depth] jobs in the queue waits on the bus. *)
Definition engine_write (depth: nat) (r: Z) (z: W) (e: engine) : option engine :=
  if Z.eqb r SRC then Some (mkengine z (e_dst e) (e_len e) (e_queue e) (e_complete e))
  else if Z.eqb r DST then Some (mkengine (e_src e) z (e_len e) (e_queue e) (e_complete e))
  else if Z.eqb r LEN then Some (mkengine (e_src e) (e_dst e) z (e_queue e) (e_complete e))
  else if Z.eqb r SUBMIT then
    if Nat.ltb (length (e_queue e)) depth
    then Some (mkengine (e_src e) (e_dst e) (e_len e) (e_queue e ++ [mkjob (e_src e) (e_dst e) (e_len e) 0]) (e_complete e))
    else None
  else Some e.

End REGISTERS.
Arguments mkjob {W}. Arguments mkengine {W}.
Arguments j_src {W}. Arguments j_dst {W}. Arguments j_len {W}. Arguments j_done {W}.
Arguments e_src {W}. Arguments e_dst {W}. Arguments e_len {W}. Arguments e_queue {W}. Arguments e_complete {W}.
Arguments engine_read {W}. Arguments engine_write {W}.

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
Inductive engine_step : engine Z -> (Z -> Z) -> engine Z -> (Z -> Z) -> Prop :=
  | e_copy a b c s d l k n q ok pm:
      0 < n <= burst -> k + n <= l ->
      engine_step (mkengine a b c (mkjob s d l k :: q) ok) pm (mkengine a b c (mkjob s d l (k + n) :: q) ok) (copied pm (s + k) (d + k) n)
  | e_finish a b c s d l q ok pm:
      engine_step (mkengine a b c (mkjob s d l l :: q) ok) pm (mkengine a b c q (ok ++ [d])) pm.

Definition dma : device :=
  {| dv_state := engine Z;
     dv_init e := e_queue e = [] /\ e_complete e = [];
     dv_act := unit;
     dv_run _ _ e pm e' pm' := engine_step e pm e' pm';
     dv_read r e pm z e' pm' := fst r = me /\ engine_read 0 (Int.unsigned (snd r)) e = (z, e') /\ pm' = pm;
     dv_write r z e pm e' pm' := fst r = me /\ engine_write depth (Int.unsigned (snd r)) z e = Some e' /\ pm' = pm |}.

End DMA.
