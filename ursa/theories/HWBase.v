(** Ursa Major: what the CPU-specific files ([HWArch], one per CPU in
    ursa/arch) build on: hardware expressions over the registers of a
    unit, and facts about addresses. *)

Require Import Coqlib Maps AST Integers Values Op Registers RTL KIR.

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

(** The high half of a 64-bit product.  Notations, so that a translation
    stays a term over the helpers above.  Signed high part = unsigned high
    part - (a1 < 0 ? a2 : 0) - (a2 < 0 ? a1 : 0)  (mod 2^64). *)
Notation mullhu_expr a1 a2 :=
  (KEunop (KSlice 64 64) (bin KMulFull (rd a1) (rd a2))) (only parsing).
Notation mullhs_expr a1 a2 :=
  (let hu := KEunop (KSlice 64 64) (bin KMulFull (rd a1) (rd a2)) in
   let neg (r: reg) := bin (KLt true) (rd r) (KEconst 64 0) in
   bin KMinus (bin KMinus hu (KEmux (neg a1) (rd a2) (KEconst 64 0)))
              (KEmux (neg a2) (rd a1) (KEconst 64 0))) (only parsing).

Definition sign64 : Z := two_p 63.
Definition sign32 : Z := two_p 31.

(** * Conditions on constants ([HWKnown])

    The integer comparisons, which every CPU's [condition] has. *)

Definition ccond (c: condition) (vl: list val) : option bool :=
  match c, vl with
  | Ccomp c, Vint a :: Vint b :: nil => Some (Int.cmp c a b)
  | Ccompu c, Vint a :: Vint b :: nil => Some (Int.cmpu c a b)
  | Ccompimm c n, Vint a :: nil => Some (Int.cmp c a n)
  | Ccompuimm c n, Vint a :: nil => Some (Int.cmpu c a n)
  | Ccompl c, Vlong a :: Vlong b :: nil => Some (Int64.cmp c a b)
  | Ccomplu c, Vlong a :: Vlong b :: nil => Some (Int64.cmpu c a b)
  | Ccomplimm c n, Vlong a :: nil => Some (Int64.cmp c a n)
  | Ccompluimm c n, Vlong a :: nil => Some (Int64.cmpu c a n)
  | _, _ => None
  end.

(** * Comparison codes of the FPU ([HWFast]) *)

Definition cmp_code (c: comparison) : Z :=
  match c with Ceq => 0 | Cne => 1 | Clt => 2 | Cle => 3 | Cgt => 4 | Cge => 5 end.

(** * Address facts

    What is known of a register that holds an address: the block (a
    symbol's or the stack frame's) and, maybe, the offset. *)

Inductive pbase : Type := Psym (id: ident) | Pstk.
Definition fact : Type := (pbase * option Z)%type.
Definition facts : Type := PTree.t fact.
