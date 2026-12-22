(** Ursa Major: the operations and addressing modes of x86, as the
    hardware passes see them.

    The rest of Ursa Major is independent of the CPU.  A CPU is a file
    like this one, in ursa/arch: the same names, for its [Op].

    The forms that the passes recognize are notations, so that they can be
    used in patterns: the address of a stack slot ([Oaddr_stack]) or of a
    global ([Oaddr_global]), an address plus a constant ([Oaddr_plus],
    [Aplus]), whose offset is a [Z] through [of_off] and [to_off]. *)

Require Import Coqlib Maps AST Integers Floats Values Op Registers RTL KIR.
Require Export HWBase.

Local Open Scope Z_scope.

Notation Oaddr_stack ofs := (Oleal (Ainstack ofs)) (only parsing).
Notation Oaddr_global id ofs := (Oleal (Aglobal id ofs)) (only parsing).
Notation Oaddr_plus c := (Oleal (Aindexed c)) (only parsing).
Notation Aplus c := (Aindexed c) (only parsing).
Notation of_off c := (c) (only parsing).
Notation to_off z := (z) (only parsing).
Notation to_aoff z := (z) (only parsing).

(** The addressing mode that an operation computes the address of. *)
Definition op_addr (op: operation) : option addressing :=
  match op with
  | Oleal a => Some a
  | _ => None
  end.

(** * To hardware: conditions (1-bit results) *)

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
  | Cmaskzero n, a1 :: nil =>
      Some (bin KEq (bin KAnd (lo32 (rd a1)) (c32 n)) (KEconst 32 0))
  | Cmasknotzero n, a1 :: nil =>
      Some (bin KNe (bin KAnd (lo32 (rd a1)) (c32 n)) (KEconst 32 0))
  | _, _ => None   (**r floating-point comparisons: upcall *)
  end.

(** * Addressing modes that do not mention symbols or the stack pointer.
    Modes that do ([Aglobal], [Abased], [Abasedscaled], [Ainstack]) are
    evaluated by the CPU (upcall): the hardware never needs to know
    symbol addresses or the stack pointer. *)

Definition tr_addressing64 (addr: addressing) (args: list reg) : option kexpr :=
  match addr, args with
  | Aindexed n, a1 :: nil => Some (bin KPlus (rd a1) (z64c n))
  | Aindexed2 n, a1 :: a2 :: nil => Some (bin KPlus (bin KPlus (rd a1) (rd a2)) (z64c n))
  | Ascaled sc n, a1 :: nil => Some (bin KPlus (bin KMul (rd a1) (z64c sc)) (z64c n))
  | Aindexed2scaled sc n, a1 :: a2 :: nil =>
      Some (bin KPlus (rd a1) (bin KPlus (bin KMul (rd a2) (z64c sc)) (z64c n)))
  | _, _ => None
  end.

Definition tr_addressing32 (addr: addressing) (args: list reg) : option kexpr :=
  match addr, args with
  | Aindexed n, a1 :: nil => Some (z64 (bin KPlus (lo32 (rd a1)) (z32c n)))
  | Aindexed2 n, a1 :: a2 :: nil =>
      Some (z64 (bin KPlus (bin KPlus (lo32 (rd a1)) (lo32 (rd a2))) (z32c n)))
  | Ascaled sc n, a1 :: nil =>
      Some (z64 (bin KPlus (bin KMul (lo32 (rd a1)) (z32c sc)) (z32c n)))
  | Aindexed2scaled sc n, a1 :: a2 :: nil =>
      Some (z64 (bin KPlus (lo32 (rd a1)) (bin KPlus (bin KMul (lo32 (rd a2)) (z32c sc)) (z32c n))))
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
  | Ocast8signed, a1 :: nil =>
      Some (z64 (KEunop (KSExt 32) (KEunop (KSlice 0 8) (rd a1))))
  | Ocast8unsigned, a1 :: nil => Some (z64 (KEunop (KSlice 0 8) (rd a1)))
  | Ocast16signed, a1 :: nil =>
      Some (z64 (KEunop (KSExt 32) (KEunop (KSlice 0 16) (rd a1))))
  | Ocast16unsigned, a1 :: nil => Some (z64 (KEunop (KSlice 0 16) (rd a1)))
  | Oneg, a1 :: nil => Some (z64 (bin KMinus (KEconst 32 0) (lo32 (rd a1))))
  | Osub, a1 :: a2 :: nil => Some (op32 KMinus (rd a1) (rd a2))
  | Omul, a1 :: a2 :: nil => Some (op32 KMul (rd a1) (rd a2))
  | Omulimm n, a1 :: nil => Some (op32i KMul (rd a1) n)
  | Omulhs, a1 :: a2 :: nil =>
      Some (z64 (hi32 (bin KMul (s64 (lo32 (rd a1))) (s64 (lo32 (rd a2))))))
  | Omulhu, a1 :: a2 :: nil =>
      Some (z64 (hi32 (bin KMulFull (lo32 (rd a1)) (lo32 (rd a2)))))
  | Oand, a1 :: a2 :: nil => Some (op32 KAnd (rd a1) (rd a2))
  | Oandimm n, a1 :: nil => Some (op32i KAnd (rd a1) n)
  | Oor, a1 :: a2 :: nil => Some (op32 KOr (rd a1) (rd a2))
  | Oorimm n, a1 :: nil => Some (op32i KOr (rd a1) n)
  | Oxor, a1 :: a2 :: nil => Some (op32 KXor (rd a1) (rd a2))
  | Oxorimm n, a1 :: nil => Some (op32i KXor (rd a1) n)
  | Onot, a1 :: nil => Some (z64 (KEunop KNot (lo32 (rd a1))))
  | Oshl, a1 :: a2 :: nil => Some (op32 KLsl (rd a1) (rd a2))
  | Oshlimm n, a1 :: nil => Some (op32i KLsl (rd a1) n)
  | Oshr, a1 :: a2 :: nil => Some (op32 KAsr (rd a1) (rd a2))
  | Oshrimm n, a1 :: nil => Some (op32i KAsr (rd a1) n)
  | Oshrximm n, a1 :: nil => Some (shrx32 (lo32 (rd a1)) n)
  | Oshru, a1 :: a2 :: nil => Some (op32 KLsr (rd a1) (rd a2))
  | Oshruimm n, a1 :: nil => Some (op32i KLsr (rd a1) n)
  | Ororimm n, a1 :: nil =>
      let k := Int.unsigned n mod 32 in
      Some (z64 (bin KOr (bin KLsr (lo32 (rd a1)) (z32c k))
                         (bin KLsl (lo32 (rd a1)) (z32c (32 - k)))))
  | Oshldimm n, a1 :: a2 :: nil =>
      Some (z64 (bin KOr (bin KLsl (lo32 (rd a1)) (c32 n))
                         (bin KLsr (lo32 (rd a2)) (z32c (32 - Int.unsigned n)))))
  | Olea addr, _ => tr_addressing32 addr args
  | Omakelong, a1 :: a2 :: nil => Some (bin KConcat (lo32 (rd a1)) (lo32 (rd a2)))
  | Olowlong, a1 :: nil => Some (z64 (lo32 (rd a1)))
  | Ohighlong, a1 :: nil => Some (z64 (hi32 (rd a1)))
  | Ocast32signed, a1 :: nil => Some (s64 (lo32 (rd a1)))
  | Ocast32unsigned, a1 :: nil => Some (z64 (lo32 (rd a1)))
  | Onegl, a1 :: nil => Some (bin KMinus (KEconst 64 0) (rd a1))
  | Oaddlimm n, a1 :: nil => Some (op64i KPlus (rd a1) n)
  | Osubl, a1 :: a2 :: nil => Some (bin KMinus (rd a1) (rd a2))
  | Omull, a1 :: a2 :: nil => Some (bin KMul (rd a1) (rd a2))
  | Omullimm n, a1 :: nil => Some (op64i KMul (rd a1) n)
  | Omullhs, a1 :: a2 :: nil =>
      (* signed high part = unsigned high part
                            - (a1 < 0 ? a2 : 0) - (a2 < 0 ? a1 : 0)  (mod 2^64) *)
      let hu := KEunop (KSlice 64 64) (bin KMulFull (rd a1) (rd a2)) in
      let neg (r: reg) := bin (KLt true) (rd r) (KEconst 64 0) in
      Some (bin KMinus (bin KMinus hu (KEmux (neg a1) (rd a2) (KEconst 64 0)))
                       (KEmux (neg a2) (rd a1) (KEconst 64 0)))
  | Omullhu, a1 :: a2 :: nil =>
      Some (KEunop (KSlice 64 64) (bin KMulFull (rd a1) (rd a2)))
  | Oandl, a1 :: a2 :: nil => Some (bin KAnd (rd a1) (rd a2))
  | Oandlimm n, a1 :: nil => Some (op64i KAnd (rd a1) n)
  | Oorl, a1 :: a2 :: nil => Some (bin KOr (rd a1) (rd a2))
  | Oorlimm n, a1 :: nil => Some (op64i KOr (rd a1) n)
  | Oxorl, a1 :: a2 :: nil => Some (bin KXor (rd a1) (rd a2))
  | Oxorlimm n, a1 :: nil => Some (op64i KXor (rd a1) n)
  | Onotl, a1 :: nil => Some (KEunop KNot (rd a1))
  | Oshll, a1 :: a2 :: nil => Some (bin KLsl (rd a1) (lo32 (rd a2)))
  | Oshllimm n, a1 :: nil => Some (bin KLsl (rd a1) (c32 n))
  | Oshrl, a1 :: a2 :: nil => Some (bin KAsr (rd a1) (lo32 (rd a2)))
  | Oshrlimm n, a1 :: nil => Some (bin KAsr (rd a1) (c32 n))
  | Oshrxlimm n, a1 :: nil => Some (shrx64 (rd a1) n)
  | Oshrlu, a1 :: a2 :: nil => Some (bin KLsr (rd a1) (lo32 (rd a2)))
  | Oshrluimm n, a1 :: nil => Some (bin KLsr (rd a1) (c32 n))
  | Ororlimm n, a1 :: nil =>
      let k := Int.unsigned n mod 64 in
      Some (bin KOr (bin KLsr (rd a1) (z32c k)) (bin KLsl (rd a1) (z32c (64 - k))))
  | Oleal addr, _ => tr_addressing64 addr args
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
    (* Oindirectsymbol, Olea/Oleal with symbols or stack, division and
       modulus, floating-point arithmetic, negation, absolute value and
       conversions: upcall. *)
  end.

(** * On constants ([HWKnown])

    [cop] and [ccond] evaluate the integer operations and conditions on
    constants, without a global environment, stack pointer or memory. *)

Definition caddr32 (a: addressing) (vl: list val) : option val :=
  match a, vl with
  | Aindexed n, v1 :: nil => Some (Val.add v1 (Vint (Int.repr n)))
  | Aindexed2 n, v1 :: v2 :: nil => Some (Val.add (Val.add v1 v2) (Vint (Int.repr n)))
  | Ascaled sc ofs, v1 :: nil => Some (Val.add (Val.mul v1 (Vint (Int.repr sc))) (Vint (Int.repr ofs)))
  | Aindexed2scaled sc ofs, v1 :: v2 :: nil =>
      Some (Val.add v1 (Val.add (Val.mul v2 (Vint (Int.repr sc))) (Vint (Int.repr ofs))))
  | _, _ => None
  end.

Definition caddr64 (a: addressing) (vl: list val) : option val :=
  match a, vl with
  | Aindexed n, v1 :: nil => Some (Val.addl v1 (Vlong (Int64.repr n)))
  | Aindexed2 n, v1 :: v2 :: nil => Some (Val.addl (Val.addl v1 v2) (Vlong (Int64.repr n)))
  | Ascaled sc ofs, v1 :: nil => Some (Val.addl (Val.mull v1 (Vlong (Int64.repr sc))) (Vlong (Int64.repr ofs)))
  | Aindexed2scaled sc ofs, v1 :: v2 :: nil =>
      Some (Val.addl v1 (Val.addl (Val.mull v2 (Vlong (Int64.repr sc))) (Vlong (Int64.repr ofs))))
  | _, _ => None
  end.

Definition cop (op: operation) (vl: list val) : option val :=
  match op, vl with
  | Omove, v1 :: nil => Some v1
  | Ointconst n, nil => Some (Vint n)
  | Olongconst n, nil => Some (Vlong n)
  | Ocast8signed, v1 :: nil => Some (Val.sign_ext 8 v1)
  | Ocast8unsigned, v1 :: nil => Some (Val.zero_ext 8 v1)
  | Ocast16signed, v1 :: nil => Some (Val.sign_ext 16 v1)
  | Ocast16unsigned, v1 :: nil => Some (Val.zero_ext 16 v1)
  | Oneg, v1 :: nil => Some (Val.neg v1)
  | Osub, v1 :: v2 :: nil => Some (Val.sub v1 v2)
  | Omul, v1 :: v2 :: nil => Some (Val.mul v1 v2)
  | Omulimm n, v1 :: nil => Some (Val.mul v1 (Vint n))
  | Oand, v1 :: v2 :: nil => Some (Val.and v1 v2)
  | Oandimm n, v1 :: nil => Some (Val.and v1 (Vint n))
  | Oor, v1 :: v2 :: nil => Some (Val.or v1 v2)
  | Oorimm n, v1 :: nil => Some (Val.or v1 (Vint n))
  | Oxor, v1 :: v2 :: nil => Some (Val.xor v1 v2)
  | Oxorimm n, v1 :: nil => Some (Val.xor v1 (Vint n))
  | Onot, v1 :: nil => Some (Val.notint v1)
  | Oshl, v1 :: v2 :: nil => Some (Val.shl v1 v2)
  | Oshlimm n, v1 :: nil => Some (Val.shl v1 (Vint n))
  | Oshr, v1 :: v2 :: nil => Some (Val.shr v1 v2)
  | Oshrimm n, v1 :: nil => Some (Val.shr v1 (Vint n))
  | Oshru, v1 :: v2 :: nil => Some (Val.shru v1 v2)
  | Oshruimm n, v1 :: nil => Some (Val.shru v1 (Vint n))
  | Olea a, _ => caddr32 a vl
  | Olowlong, v1 :: nil => Some (Val.loword v1)
  | Ocast32signed, v1 :: nil => Some (Val.longofint v1)
  | Ocast32unsigned, v1 :: nil => Some (Val.longofintu v1)
  | Onegl, v1 :: nil => Some (Val.negl v1)
  | Oaddlimm n, v1 :: nil => Some (Val.addl v1 (Vlong n))
  | Osubl, v1 :: v2 :: nil => Some (Val.subl v1 v2)
  | Omull, v1 :: v2 :: nil => Some (Val.mull v1 v2)
  | Omullimm n, v1 :: nil => Some (Val.mull v1 (Vlong n))
  | Oandl, v1 :: v2 :: nil => Some (Val.andl v1 v2)
  | Oandlimm n, v1 :: nil => Some (Val.andl v1 (Vlong n))
  | Oorl, v1 :: v2 :: nil => Some (Val.orl v1 v2)
  | Oorlimm n, v1 :: nil => Some (Val.orl v1 (Vlong n))
  | Oxorl, v1 :: v2 :: nil => Some (Val.xorl v1 v2)
  | Oxorlimm n, v1 :: nil => Some (Val.xorl v1 (Vlong n))
  | Oshllimm n, v1 :: nil => Some (Val.shll v1 (Vint n))
  | Oshrlimm n, v1 :: nil => Some (Val.shrl v1 (Vint n))
  | Oshrluimm n, v1 :: nil => Some (Val.shrlu v1 (Vint n))
  | Oleal a, _ => caddr64 a vl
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
      | Some (b, Some o) => Some (b, Some (o + n))
      | x => x
      end
  | Aindexed2 _, r1 :: r2 :: nil =>
      match k!r1, k!r2 with
      | Some (b, _), _ => Some (b, None)
      | None, Some (b, _) => Some (b, None)
      | None, None => None
      end
  | Aindexed2scaled _ _, r1 :: r2 :: nil =>
      match k!r1 with
      | Some (b, _) => Some (b, None)
      | None => None
      end
  | _, _ => None
  end.

(** The offset of an addressing mode, apart from the rest. *)
Definition aoffset (a: addressing) : option (Z * addressing) :=
  match a with
  | Aindexed n => Some (n, Aindexed 0)
  | Aindexed2 n => Some (n, Aindexed2 0)
  | Ascaled sc n => Some (n, Ascaled sc 0)
  | Aindexed2scaled sc n => Some (n, Aindexed2scaled sc 0)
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
  | Omaxf, a :: b :: nil => Some (23, a, b)
  | Ominf, a :: b :: nil => Some (24, a, b)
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
  | Aindexed ofs, r :: nil =>
      match al!r with
      | Some o => if Z.eqb (Z.modulo (o + ofs) s) 0 then Some (inl (Z.div (o + ofs) s)) else None
      | None => None
      end
  | Aindexed2scaled sc ofs, r :: ri :: nil =>
      match al!r with
      | Some o =>
          if Z.eqb sc s && Z.eqb (Z.modulo (o + ofs) s) 0
          then Some (inr (bin KPlus (rd ri) (z64c (Z.div (o + ofs) s)))) else None
      | None => None
      end
  | Aindexed2 ofs, r :: ri :: nil =>
      match al!r with
      | Some o =>
          if Z.eqb (Z.modulo (o + ofs) s) 0
          then Some (inr (bin KPlus (bin KLsr (rd ri) (z64c lg)) (z64c (Z.div (o + ofs) s)))) else None
      | None => None
      end
  | _, _ => None
  end.
