(** Ursa Major: the operations and addressing modes of RISC-V, as the
    hardware passes see them (64-bit only: pointers are 64 bits wide).  See ursa/arch/x86/HWArch.v for what a CPU
    has to provide.

    No proof covers this file yet: the end-to-end theorems are about
    x86-64. *)

Require Import Coqlib Maps AST Integers Floats Values Op Registers RTL KIR.
Require Export HWBase.

Local Open Scope Z_scope.

Notation Oaddr_stack ofs := (Oaddrstack ofs) (only parsing).
Notation Oaddr_global id ofs := (Oaddrsymbol id ofs) (only parsing).
Notation Oaddr_plus c := (Oaddlimm c) (only parsing).
Notation Aplus c := (Aindexed c) (only parsing).
Notation of_off c := (Int64.signed c) (only parsing).
Notation to_off z := (Int64.repr z) (only parsing).
Notation to_aoff z := (Ptrofs.repr z) (only parsing).

(** The addressing mode that an operation computes the address of. *)
Definition op_addr (op: operation) : option addressing :=
  match op with
  | Oaddrstack ofs => Some (Ainstack ofs)
  | Oaddrsymbol id ofs => Some (Aglobal id ofs)
  | Oaddlimm n => Some (Aindexed (Ptrofs.of_int64 n))
  | _ => None
  end.

(** * Conditions (1-bit results) *)

Definition tr_condition (cond: condition) (args: list reg) : option kexpr :=
  match cond, args with
  | Ccomp c, a1 :: a2 :: nil => Some (tr_cmp true c (lo32 (rd a1)) (lo32 (rd a2)))
  | Ccompu c, a1 :: a2 :: nil => Some (tr_cmp false c (lo32 (rd a1)) (lo32 (rd a2)))
  | Ccompimm c n, a1 :: nil => Some (tr_cmp true c (lo32 (rd a1)) (c32 n))
  | Ccompuimm c n, a1 :: nil => Some (tr_cmp false c (lo32 (rd a1)) (c32 n))
  | Ccompl c, a1 :: a2 :: nil => Some (tr_cmp true c (rd a1) (rd a2))
  | Ccomplu c, a1 :: a2 :: nil => Some (tr_cmp false c (rd a1) (rd a2))
  | Ccomplimm c n, a1 :: nil => Some (tr_cmp true c (rd a1) (c64 n))
  | Ccompluimm c n, a1 :: nil => Some (tr_cmp false c (rd a1) (c64 n))
  | _, _ => None   (**r floating-point comparisons: upcall *)
  end.

(** * Addressing modes that do not mention symbols or the stack pointer *)

Definition tr_addressing64 (addr: addressing) (args: list reg) : option kexpr :=
  match addr, args with
  | Aindexed n, a1 :: nil => Some (bin KPlus (rd a1) (z64c (Ptrofs.unsigned n)))
  | _, _ => None
  end.

(** * Operations *)

Definition tr_operation (op: operation) (args: list reg) : option kexpr :=
  match op, args with
  | Omove, a1 :: nil => Some (rd a1)
  | Ointconst n, nil => Some (z64 (c32 n))
  | Olongconst n, nil => Some (c64 n)
  | Ofloatconst f, nil => Some (c64 (Float.to_bits f))
  | Osingleconst f, nil => Some (z64 (c32 (Float32.to_bits f)))
  | Ocast8signed, a1 :: nil => Some (z64 (KEunop (KSExt 32) (KEunop (KSlice 0 8) (rd a1))))
  | Ocast16signed, a1 :: nil => Some (z64 (KEunop (KSExt 32) (KEunop (KSlice 0 16) (rd a1))))
  | Oadd, a1 :: a2 :: nil => Some (op32 KPlus (rd a1) (rd a2))
  | Oaddimm n, a1 :: nil => Some (op32i KPlus (rd a1) n)
  | Osub, a1 :: a2 :: nil => Some (op32 KMinus (rd a1) (rd a2))
  | Omul, a1 :: a2 :: nil => Some (op32 KMul (rd a1) (rd a2))
  | Oand, a1 :: a2 :: nil => Some (op32 KAnd (rd a1) (rd a2))
  | Oandimm n, a1 :: nil => Some (op32i KAnd (rd a1) n)
  | Oor, a1 :: a2 :: nil => Some (op32 KOr (rd a1) (rd a2))
  | Oorimm n, a1 :: nil => Some (op32i KOr (rd a1) n)
  | Oxor, a1 :: a2 :: nil => Some (op32 KXor (rd a1) (rd a2))
  | Oxorimm n, a1 :: nil => Some (op32i KXor (rd a1) n)
  | Oneg, a1 :: nil => Some (z64 (bin KMinus (KEconst 32 0) (lo32 (rd a1))))
  | Oshl, a1 :: a2 :: nil => Some (op32 KLsl (rd a1) (rd a2))
  | Oshlimm n, a1 :: nil => Some (op32i KLsl (rd a1) n)
  | Oshr, a1 :: a2 :: nil => Some (op32 KAsr (rd a1) (rd a2))
  | Oshrimm n, a1 :: nil => Some (op32i KAsr (rd a1) n)
  | Oshru, a1 :: a2 :: nil => Some (op32 KLsr (rd a1) (rd a2))
  | Oshruimm n, a1 :: nil => Some (op32i KLsr (rd a1) n)
  | Oshrximm n, a1 :: nil => Some (shrx32 (lo32 (rd a1)) n)
  | Oaddl, a1 :: a2 :: nil => Some (bin KPlus (rd a1) (rd a2))
  | Oaddlimm n, a1 :: nil => Some (op64i KPlus (rd a1) n)
  | Osubl, a1 :: a2 :: nil => Some (bin KMinus (rd a1) (rd a2))
  | Omull, a1 :: a2 :: nil => Some (bin KMul (rd a1) (rd a2))
  | Oandl, a1 :: a2 :: nil => Some (bin KAnd (rd a1) (rd a2))
  | Oandlimm n, a1 :: nil => Some (op64i KAnd (rd a1) n)
  | Oorl, a1 :: a2 :: nil => Some (bin KOr (rd a1) (rd a2))
  | Oorlimm n, a1 :: nil => Some (op64i KOr (rd a1) n)
  | Oxorl, a1 :: a2 :: nil => Some (bin KXor (rd a1) (rd a2))
  | Oxorlimm n, a1 :: nil => Some (op64i KXor (rd a1) n)
  | Onegl, a1 :: nil => Some (bin KMinus (KEconst 64 0) (rd a1))
  | Oshll, a1 :: a2 :: nil => Some (bin KLsl (rd a1) (lo32 (rd a2)))
  | Oshllimm n, a1 :: nil => Some (bin KLsl (rd a1) (c32 n))
  | Oshrl, a1 :: a2 :: nil => Some (bin KAsr (rd a1) (lo32 (rd a2)))
  | Oshrlimm n, a1 :: nil => Some (bin KAsr (rd a1) (c32 n))
  | Oshrlu, a1 :: a2 :: nil => Some (bin KLsr (rd a1) (lo32 (rd a2)))
  | Oshrluimm n, a1 :: nil => Some (bin KLsr (rd a1) (c32 n))
  | Oshrxlimm n, a1 :: nil => Some (shrx64 (rd a1) n)
  | Omakelong, a1 :: a2 :: nil => Some (bin KConcat (lo32 (rd a1)) (lo32 (rd a2)))
  | Olowlong, a1 :: nil => Some (z64 (lo32 (rd a1)))
  | Ohighlong, a1 :: nil => Some (z64 (hi32 (rd a1)))
  | Ocast32signed, a1 :: nil => Some (s64 (lo32 (rd a1)))
  | Ocast32unsigned, a1 :: nil => Some (z64 (lo32 (rd a1)))
  | Omulhs, a1 :: a2 :: nil =>
      Some (z64 (hi32 (bin KMul (s64 (lo32 (rd a1))) (s64 (lo32 (rd a2))))))
  | Omulhu, a1 :: a2 :: nil =>
      Some (z64 (hi32 (bin KMulFull (lo32 (rd a1)) (lo32 (rd a2)))))
  | Omullhs, a1 :: a2 :: nil =>
      (* signed high part = unsigned high part
                            - (a1 < 0 ? a2 : 0) - (a2 < 0 ? a1 : 0)  (mod 2^64) *)
      let hu := KEunop (KSlice 64 64) (bin KMulFull (rd a1) (rd a2)) in
      let neg (r: reg) := bin (KLt true) (rd r) (KEconst 64 0) in
      Some (bin KMinus (bin KMinus hu (KEmux (neg a1) (rd a2) (KEconst 64 0)))
                       (KEmux (neg a2) (rd a1) (KEconst 64 0)))
  | Omullhu, a1 :: a2 :: nil =>
      Some (KEunop (KSlice 64 64) (bin KMulFull (rd a1) (rd a2)))
  | Ocmp c, _ =>
      match tr_condition c args with
      | Some e => Some (z64 e)
      | None => None
      end
  | Osel c ty, a1 :: a2 :: cargs =>
      match tr_condition c cargs with
      | Some e => Some (KEmux e (rd a1) (rd a2))
      | None => None
      end
  | _, _ => None
    (* addresses of symbols and stack slots, division, floating-point
       arithmetic and conversions: upcall. *)
  end.

(** * On constants ([HWKnown]) *)

Definition cop (op: operation) (vl: list val) : option val :=
  match op, vl with
  | Omove, v1 :: nil => Some (v1)
  | Ointconst n, nil => Some (Vint n)
  | Olongconst n, nil => Some (Vlong n)
  | Ocast8signed, v1 :: nil => Some (Val.sign_ext 8 v1)
  | Ocast16signed, v1 :: nil => Some (Val.sign_ext 16 v1)
  | Oadd, v1 :: v2 :: nil => Some (Val.add v1 v2)
  | Oaddimm n, v1 :: nil => Some (Val.add v1 (Vint n))
  | Osub, v1 :: v2 :: nil => Some (Val.sub v1 v2)
  | Omul, v1 :: v2 :: nil => Some (Val.mul v1 v2)
  | Oand, v1 :: v2 :: nil => Some (Val.and v1 v2)
  | Oandimm n, v1 :: nil => Some (Val.and v1 (Vint n))
  | Oor, v1 :: v2 :: nil => Some (Val.or v1 v2)
  | Oorimm n, v1 :: nil => Some (Val.or v1 (Vint n))
  | Oxor, v1 :: v2 :: nil => Some (Val.xor v1 v2)
  | Oxorimm n, v1 :: nil => Some (Val.xor v1 (Vint n))
  | Oneg, v1 :: nil => Some (Val.neg v1)
  | Oshl, v1 :: v2 :: nil => Some (Val.shl v1 v2)
  | Oshlimm n, v1 :: nil => Some (Val.shl v1 (Vint n))
  | Oshr, v1 :: v2 :: nil => Some (Val.shr v1 v2)
  | Oshrimm n, v1 :: nil => Some (Val.shr v1 (Vint n))
  | Oshru, v1 :: v2 :: nil => Some (Val.shru v1 v2)
  | Oshruimm n, v1 :: nil => Some (Val.shru v1 (Vint n))
  | Oaddl, v1 :: v2 :: nil => Some (Val.addl v1 v2)
  | Oaddlimm n, v1 :: nil => Some (Val.addl v1 (Vlong n))
  | Osubl, v1 :: v2 :: nil => Some (Val.subl v1 v2)
  | Omull, v1 :: v2 :: nil => Some (Val.mull v1 v2)
  | Oandl, v1 :: v2 :: nil => Some (Val.andl v1 v2)
  | Oandlimm n, v1 :: nil => Some (Val.andl v1 (Vlong n))
  | Oorl, v1 :: v2 :: nil => Some (Val.orl v1 v2)
  | Oorlimm n, v1 :: nil => Some (Val.orl v1 (Vlong n))
  | Oxorl, v1 :: v2 :: nil => Some (Val.xorl v1 v2)
  | Oxorlimm n, v1 :: nil => Some (Val.xorl v1 (Vlong n))
  | Onegl, v1 :: nil => Some (Val.negl v1)
  | Oshll, v1 :: v2 :: nil => Some (Val.shll v1 v2)
  | Oshllimm n, v1 :: nil => Some (Val.shll v1 (Vint n))
  | Oshrl, v1 :: v2 :: nil => Some (Val.shrl v1 v2)
  | Oshrlimm n, v1 :: nil => Some (Val.shrl v1 (Vint n))
  | Oshrlu, v1 :: v2 :: nil => Some (Val.shrlu v1 v2)
  | Oshrluimm n, v1 :: nil => Some (Val.shrlu v1 (Vint n))
  | Omakelong, v1 :: v2 :: nil => Some (Val.longofwords v1 v2)
  | Olowlong, v1 :: nil => Some (Val.loword v1)
  | Ohighlong, v1 :: nil => Some (Val.hiword v1)
  | Ocast32signed, v1 :: nil => Some (Val.longofint v1)
  | Ocast32unsigned, v1 :: nil => Some (Val.longofintu v1)
  | _, _ => None
  end.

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

(** * Addresses ([HWSchedCheck]) *)

(** The address computed by [a args]. *)
Definition resolve (k: facts) (a: addressing) (args: list reg) : option fact :=
  match a, args with
  | Aglobal id ofs, nil => Some (Psym id, Some (Ptrofs.unsigned ofs))
  | Ainstack ofs, nil => Some (Pstk, Some (Ptrofs.unsigned ofs))
  | Aindexed n, r :: nil =>
      match k!r with
      | Some (b, Some o) => Some (b, Some (o + Ptrofs.unsigned n))
      | x => x
      end
  | _, _ => None
  end.

(** The offset of an addressing mode, apart from the rest. *)
Definition aoffset (a: addressing) : option (Z * addressing) :=
  match a with
  | Aindexed n => Some (Ptrofs.unsigned n, Aindexed Ptrofs.zero)
  | _ => None
  end.

(** * Floating point ([HWFast]) *)

Definition cmp_code (c: comparison) : Z :=
  match c with Ceq => 0 | Cne => 1 | Clt => 2 | Cle => 3 | Cgt => 4 | Cge => 5 end.

(** The operation codes of the FPU (ursa/hwgen/hwgen.ml implements them),
    and the operands. *)
Definition fpu_op (op: operation) (args: list reg) : option (Z * reg * reg) :=
  match op, args with
  | Oaddf, a :: b :: nil => Some (1, a, b)
  | Osubf, a :: b :: nil => Some (2, a, b)
  | Omulf, a :: b :: nil => Some (3, a, b)
  | Odivf, a :: b :: nil => Some (4, a, b)
  | Oaddfs, a :: b :: nil => Some (5, a, b)
  | Osubfs, a :: b :: nil => Some (6, a, b)
  | Omulfs, a :: b :: nil => Some (7, a, b)
  | Odivfs, a :: b :: nil => Some (8, a, b)
  | Osingleoffloat, a :: nil => Some (9, a, a)
  | Ofloatofsingle, a :: nil => Some (10, a, a)
  | Ointoffloat, a :: nil => Some (11, a, a)
  | Ofloatofint, a :: nil => Some (12, a, a)
  | Ointofsingle, a :: nil => Some (13, a, a)
  | Osingleofint, a :: nil => Some (14, a, a)
  | Olongoffloat, a :: nil => Some (15, a, a)
  | Ofloatoflong, a :: nil => Some (16, a, a)
  | Olongofsingle, a :: nil => Some (17, a, a)
  | Osingleoflong, a :: nil => Some (18, a, a)
  | Onegf, a :: nil => Some (19, a, a)
  | Oabsf, a :: nil => Some (20, a, a)
  | Onegfs, a :: nil => Some (21, a, a)
  | Oabsfs, a :: nil => Some (22, a, a)
  | Ocmp (Ccompf c), a :: b :: nil => Some (32 + cmp_code c, a, b)
  | Ocmp (Cnotcompf c), a :: b :: nil => Some (40 + cmp_code c, a, b)
  | Ocmp (Ccompfs c), a :: b :: nil => Some (48 + cmp_code c, a, b)
  | Ocmp (Cnotcompfs c), a :: b :: nil => Some (56 + cmp_code c, a, b)
  | _, _ => None
  end.

(** * Accesses to a partitioned frame ([-fhw-partition]) *)

(** The frame slot of an access, if it is one: [Some (inl j)] for a
    constant slot, [Some (inr e)] for slot [e] (an expression of the
    other address argument). *)
Definition frame_index (al: PTree.t Z) (s lg: Z) (a: addressing) (args: list reg)
  : option (Z + kexpr) :=
  match a, args with
  | Ainstack ofs, nil =>
      let o := Ptrofs.signed ofs in
      if Z.eqb (Z.modulo o s) 0 then Some (inl (Z.div o s)) else None
  | Aindexed n, r :: nil =>
      let ofs := Ptrofs.signed n in
      match al!r with
      | Some o => if Z.eqb (Z.modulo (o + ofs) s) 0 then Some (inl (Z.div (o + ofs) s)) else None
      | None => None
      end
  | _, _ => None
  end.
