(** Ursa Major: the adapter of a hardware unit: the memory and the
    floating-point unit that answer the requests of its circuit
    ([KIR.KEext]), within the cycle that makes them (in hardware, the
    unit's clock is stopped until the answers are there).

    The adapter is not part of the compiler: [adapter base m] is any
    function.  The circuits are only constrained in cycles where it is
    right about the memory [m] ([adapter_ok]), like the pointer encoding
    [base] ([UrsaCircuit.realizes]). *)

Require Import Coqlib Maps AST Integers Values Memory Globalenvs Op Registers RTL.
Require Import KIR RTLtoKIR RTLtoKIRproof UrsaCircuit HWFast.

Local Open Scope Z_scope.

(** The answer, in a cycle with memory [m], to a request with two
    operands.  Everything about the circuits is stated for any adapter
    (a class, so that it need not be written each time). *)
Class Adapter : Type := adapter: (Values.block -> Z) -> mem -> Z -> Z -> Z -> Z.

(** The sign extension that a load does itself ([HWFast.load_ext]). *)
Definition load_val (ch: memory_chunk) (z: Z) : Z :=
  snd (eval_kexpr (fun _ => 64%nat) (fun _ => z) (load_ext ch (KEread KRret))).

Record adapter_ok (base: Values.block -> Z) (m: mem) (xt: Z -> Z -> Z -> Z) : Prop := {
  (** a load request answers the bytes at the address, zero-extended:
      extended as the chunk says, they encode the value loaded *)
  ao_load: forall ch b o v z,
    Mem.loadv ch m (Vptr b o) = Some v -> penc base b o z ->
    encodes (penc base) v (load_val ch (mask 64 (xt (load_code ch) z 0)));
  (** a floating-point request answers the result of the operation *)
  ao_fpu: forall op args code a b rs v za zb,
    fpu_op op args = Some (code, a, b) ->
    eval_operation empty_ge Vundef op rs##args m = Some v ->
    encodes (penc base) rs#a za -> encodes (penc base) rs#b zb ->
    encodes (penc base) v (mask 64 (xt code za zb))
}.
