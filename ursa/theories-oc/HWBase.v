(** Ursa Major: what the CPU-specific files ([HWArch], one per CPU in
    ursa/arch) build on: hardware expressions over the registers of a
    unit, and facts about addresses. *)

Require Import Coqlib Maps AST Integers Op Registers RTL KIR.

Local Open Scope Z_scope.

(** * Expression helpers *)

Definition rd (r: reg) : kexpr := KEread (KRpseudo r).
Definition lo32 (e: kexpr) : kexpr := KEunop (KSlice 0 32) e.
Definition hi32 (e: kexpr) : kexpr := KEunop (KSlice 32 32) e.
Definition z64 (e: kexpr) : kexpr := KEunop (KZExt 64) e.
Definition s64 (e: kexpr) : kexpr := KEunop (KSExt 64) e.
Definition c32 (n: int) : kexpr := KEconst 32 (Int.unsigned n).
Definition c64 (n: int64) : kexpr := KEconst 64 (Int64.unsigned n).
Definition z32c (z: Z) : kexpr := KEconst 32 (Int.unsigned (Int.repr z)).
Definition z64c (z: Z) : kexpr := KEconst 64 (Int64.unsigned (Int64.repr z)).
Definition bin (op: kbinop) (a b: kexpr) : kexpr := KEbinop op a b.

(** 32-bit operation on two 64-bit registers, result zero-extended. *)
Definition op32 (op: kbinop) (a b: kexpr) : kexpr := z64 (bin op (lo32 a) (lo32 b)).
Definition op32i (op: kbinop) (a: kexpr) (n: int) : kexpr := z64 (bin op (lo32 a) (c32 n)).
Definition op64i (op: kbinop) (a: kexpr) (n: int64) : kexpr := bin op a (c64 n).

(** * Conditions (1-bit results) *)

Definition tr_cmp (s: bool) (c: comparison) (a b: kexpr) : kexpr :=
  match c with
  | Ceq => bin KEq a b
  | Cne => bin KNe a b
  | Clt => bin (KLt s) a b
  | Cle => bin (KLe s) a b
  | Cgt => bin (KGt s) a b
  | Cge => bin (KGe s) a b
  end.

(** * Operations (64-bit result, in the representation described above) *)

Definition shrx32 (x: kexpr) (n: int) : kexpr :=
  (* signed division by 2^n rounding towards zero: add 2^n - 1 to
     negative operands (the sign mask shifted right by 32 - n), then
     shift arithmetically (Int.shrx_shr_2) *)
  z64 (bin KAsr (bin KPlus x (bin KLsr (bin KAsr x (KEconst 32 31))
                                       (z32c (32 - Int.unsigned n))))
            (c32 n)).

Definition shrx64 (x: kexpr) (n: int) : kexpr :=
  bin KAsr (bin KPlus x (bin KLsr (bin KAsr x (KEconst 64 63))
                                  (z32c (64 - Int.unsigned n))))
      (c32 n).

Definition sign64 : Z := two_p 63.
Definition sign32 : Z := two_p 31.

(** * Address facts

    What is known of a register that holds an address: the block (a
    symbol's or the stack frame's) and, maybe, the offset. *)

Inductive pbase : Type := Psym (id: ident) | Pstk.
Definition fact : Type := (pbase * option Z)%type.
Definition facts : Type := PTree.t fact.
