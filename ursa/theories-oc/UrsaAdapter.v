(** Ursa Major: the adapter of a hardware unit: the memory and the
    floating-point unit that answer the requests of its circuit
    ([KIR.KEext]), within the cycle that makes them (in hardware, the
    unit's clock is stopped until the answers are there).

    The adapter is not part of the compiler.  In a cycle with memory [m] it
    can give any answers [xt] that are right about [m] ([adapter_ok]):
    undefined bytes can be anything, and differ from one cycle to the next.
    There always are such answers ([UrsaAdapterRef.adapter_ref_ok]), and
    those of a flat memory that holds [m] are among them
    ([UrsaFlat.flat_adapter_ok]). *)

Require Import Coqlib Maps AST Integers Values Memory Globalenvs Op Registers RTL.
Require Import KIR RTLtoKIR RTLtoKIRproof UrsaCircuit HWFast.

Local Open Scope Z_scope.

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
