(** Ursa Major: the operations and addressing modes of AArch64, as the
    hardware passes see them.  See ursa/arch/x86/HWArch.v for what a CPU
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
Notation to_aoff z := (Int64.repr z) (only parsing).

(** The addressing mode that an operation computes the address of. *)
Definition op_addr (op: operation) : option addressing :=
  match op with
  | Oaddrstack ofs => Some (Ainstack ofs)
  | Oaddrsymbol id ofs => Some (Aglobal id ofs)
  | Oaddlimm n => Some (Aindexed n)
  | Oaddl => Some Aindexed2
  | Oaddlshift Slsl a => Some (Aindexed2shift a)
  | Oaddlext x a => Some (Aindexed2ext x a)
  | _ => None
  end.

(** * To hardware: shifted and extended operands *)

(** [e] is 32 bits wide in [sh32], 64 bits wide in [sh64]. *)
Definition ror (w: Z) (e: kexpr) (n: Z) : kexpr :=
  bin KOr (bin KLsr e (z32c n)) (bin KLsl e (z32c (w - n))).

Definition sh32 (s: shift) (a: amount32) (e: kexpr) : kexpr :=
  match s with
  | Slsl => bin KLsl e (c32 a)
  | Slsr => bin KLsr e (c32 a)
  | Sasr => bin KAsr e (c32 a)
  | Sror => ror 32 e (Int.unsigned a)
  end.

Definition sh64 (s: shift) (a: amount64) (e: kexpr) : kexpr :=
  match s with
  | Slsl => bin KLsl e (c32 a)
  | Slsr => bin KLsr e (c32 a)
  | Sasr => bin KAsr e (c32 a)
  | Sror => ror 64 e (Int.unsigned a)
  end.

(** A 32-bit integer in the 64-bit register [e], converted and shifted. *)
Definition ext64 (x: extension) (a: amount64) (e: kexpr) : kexpr :=
  bin KLsl (match x with Xsgn32 => s64 (lo32 e) | Xuns32 => z64 (lo32 e) end) (c32 a).

(** The low [s] bits of [e], extended to [w] bits. *)
Definition width_ok (w s: Z) : bool := Z.ltb 0 s && Z.leb s w.
Definition zext (w: nat) (s: Z) (e: kexpr) : kexpr := KEunop (KZExt w) (KEunop (KSlice 0 (Z.to_nat s)) e).
Definition sext (w: nat) (s: Z) (e: kexpr) : kexpr := KEunop (KSExt w) (KEunop (KSlice 0 (Z.to_nat s)) e).

(** * Conditions (1-bit results) *)

Definition tr_condition (cond: condition) (args: list reg) : option kexpr :=
  match cond, args with
  | Ccomp c, a1 :: a2 :: nil => Some (tr_cmp true c (lo32 (rd a1)) (lo32 (rd a2)))
  | Ccompu c, a1 :: a2 :: nil => Some (tr_cmp false c (lo32 (rd a1)) (lo32 (rd a2)))
  | Ccompimm c n, a1 :: nil => Some (tr_cmp true c (lo32 (rd a1)) (c32 n))
  | Ccompuimm c n, a1 :: nil => Some (tr_cmp false c (lo32 (rd a1)) (c32 n))
  | Ccompshift c s a, a1 :: a2 :: nil => Some (tr_cmp true c (lo32 (rd a1)) (sh32 s a (lo32 (rd a2))))
  | Ccompushift c s a, a1 :: a2 :: nil => Some (tr_cmp false c (lo32 (rd a1)) (sh32 s a (lo32 (rd a2))))
  | Cmaskzero n, a1 :: nil =>
      Some (bin KEq (bin KAnd (lo32 (rd a1)) (c32 n)) (KEconst 32 0))
  | Cmasknotzero n, a1 :: nil =>
      Some (bin KNe (bin KAnd (lo32 (rd a1)) (c32 n)) (KEconst 32 0))
  | Ccompl c, a1 :: a2 :: nil => Some (tr_cmp true c (rd a1) (rd a2))
  | Ccomplu c, a1 :: a2 :: nil => Some (tr_cmp false c (rd a1) (rd a2))
  | Ccomplimm c n, a1 :: nil => Some (tr_cmp true c (rd a1) (c64 n))
  | Ccompluimm c n, a1 :: nil => Some (tr_cmp false c (rd a1) (c64 n))
  | Ccomplshift c s a, a1 :: a2 :: nil => Some (tr_cmp true c (rd a1) (sh64 s a (rd a2)))
  | Ccomplushift c s a, a1 :: a2 :: nil => Some (tr_cmp false c (rd a1) (sh64 s a (rd a2)))
  | Cmasklzero n, a1 :: nil => Some (bin KEq (bin KAnd (rd a1) (c64 n)) (KEconst 64 0))
  | Cmasklnotzero n, a1 :: nil => Some (bin KNe (bin KAnd (rd a1) (c64 n)) (KEconst 64 0))
  | _, _ => None   (**r floating-point comparisons: upcall *)
  end.

(** * Addressing modes that do not mention symbols or the stack pointer *)

Definition tr_addressing64 (addr: addressing) (args: list reg) : option kexpr :=
  match addr, args with
  | Aindexed n, a1 :: nil => Some (bin KPlus (rd a1) (c64 n))
  | Aindexed2, a1 :: a2 :: nil => Some (bin KPlus (rd a1) (rd a2))
  | Aindexed2shift a, a1 :: a2 :: nil => Some (bin KPlus (rd a1) (bin KLsl (rd a2) (c32 a)))
  | Aindexed2ext x a, a1 :: a2 :: nil => Some (bin KPlus (rd a1) (ext64 x a (rd a2)))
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
  | Oshift s a, a1 :: nil => Some (z64 (sh32 s a (lo32 (rd a1))))
  | Oadd, a1 :: a2 :: nil => Some (z64 (bin KPlus (lo32 (rd a1)) (lo32 (rd a2))))
  | Oaddshift s a, a1 :: a2 :: nil => Some (z64 (bin KPlus (lo32 (rd a1)) (sh32 s a (lo32 (rd a2)))))
  | Osub, a1 :: a2 :: nil => Some (z64 (bin KMinus (lo32 (rd a1)) (lo32 (rd a2))))
  | Osubshift s a, a1 :: a2 :: nil => Some (z64 (bin KMinus (lo32 (rd a1)) (sh32 s a (lo32 (rd a2)))))
  | Oaddimm n, a1 :: nil => Some (z64 (bin KPlus (lo32 (rd a1)) (c32 n)))
  | Oneg, a1 :: nil => Some (z64 (bin KMinus (KEconst 32 0) (lo32 (rd a1))))
  | Onegshift s a, a1 :: nil => Some (z64 (bin KMinus (KEconst 32 0) (sh32 s a (lo32 (rd a1)))))
  | Omul, a1 :: a2 :: nil => Some (z64 (bin KMul (lo32 (rd a1)) (lo32 (rd a2))))
  | Omuladd, a1 :: a2 :: a3 :: nil => Some (z64 (bin KPlus (lo32 (rd a1)) (bin KMul (lo32 (rd a2)) (lo32 (rd a3)))))
  | Omulsub, a1 :: a2 :: a3 :: nil => Some (z64 (bin KMinus (lo32 (rd a1)) (bin KMul (lo32 (rd a2)) (lo32 (rd a3)))))
  | Oand, a1 :: a2 :: nil => Some (z64 (bin KAnd (lo32 (rd a1)) (lo32 (rd a2))))
  | Oandshift s a, a1 :: a2 :: nil => Some (z64 (bin KAnd (lo32 (rd a1)) (sh32 s a (lo32 (rd a2)))))
  | Oandimm n, a1 :: nil => Some (z64 (bin KAnd (lo32 (rd a1)) (c32 n)))
  | Oor, a1 :: a2 :: nil => Some (z64 (bin KOr (lo32 (rd a1)) (lo32 (rd a2))))
  | Oorshift s a, a1 :: a2 :: nil => Some (z64 (bin KOr (lo32 (rd a1)) (sh32 s a (lo32 (rd a2)))))
  | Oorimm n, a1 :: nil => Some (z64 (bin KOr (lo32 (rd a1)) (c32 n)))
  | Oxor, a1 :: a2 :: nil => Some (z64 (bin KXor (lo32 (rd a1)) (lo32 (rd a2))))
  | Oxorshift s a, a1 :: a2 :: nil => Some (z64 (bin KXor (lo32 (rd a1)) (sh32 s a (lo32 (rd a2)))))
  | Oxorimm n, a1 :: nil => Some (z64 (bin KXor (lo32 (rd a1)) (c32 n)))
  | Onot, a1 :: nil => Some (z64 (KEunop KNot (lo32 (rd a1))))
  | Onotshift s a, a1 :: nil => Some (z64 (KEunop KNot (sh32 s a (lo32 (rd a1)))))
  | Obic, a1 :: a2 :: nil => Some (z64 (bin KAnd (lo32 (rd a1)) (KEunop KNot (lo32 (rd a2)))))
  | Obicshift s a, a1 :: a2 :: nil => Some (z64 (bin KAnd (lo32 (rd a1)) (KEunop KNot (sh32 s a (lo32 (rd a2))))))
  | Oorn, a1 :: a2 :: nil => Some (z64 (bin KOr (lo32 (rd a1)) (KEunop KNot (lo32 (rd a2)))))
  | Oornshift s a, a1 :: a2 :: nil => Some (z64 (bin KOr (lo32 (rd a1)) (KEunop KNot (sh32 s a (lo32 (rd a2))))))
  | Oeqv, a1 :: a2 :: nil => Some (z64 (bin KXor (lo32 (rd a1)) (KEunop KNot (lo32 (rd a2)))))
  | Oeqvshift s a, a1 :: a2 :: nil => Some (z64 (bin KXor (lo32 (rd a1)) (KEunop KNot (sh32 s a (lo32 (rd a2))))))
  | Oshl, a1 :: a2 :: nil => Some (z64 (bin KLsl (lo32 (rd a1)) (lo32 (rd a2))))
  | Oshr, a1 :: a2 :: nil => Some (z64 (bin KAsr (lo32 (rd a1)) (lo32 (rd a2))))
  | Oshru, a1 :: a2 :: nil => Some (z64 (bin KLsr (lo32 (rd a1)) (lo32 (rd a2))))
  | Oshrximm n, a1 :: nil => Some (shrx32 (lo32 (rd a1)) n)
  | Ozext s, a1 :: nil => if width_ok 32 s then Some (z64 (zext 32 s (lo32 (rd a1)))) else None
  | Osext s, a1 :: nil => if width_ok 32 s then Some (z64 (sext 32 s (lo32 (rd a1)))) else None
  | Oshlzext s a, a1 :: nil => if width_ok 32 s then Some (z64 (bin KLsl (zext 32 s (lo32 (rd a1))) (c32 a))) else None
  | Oshlsext s a, a1 :: nil => if width_ok 32 s then Some (z64 (bin KLsl (sext 32 s (lo32 (rd a1))) (c32 a))) else None
  | Ozextshr a s, a1 :: nil => if width_ok 32 s then Some (z64 (zext 32 s (bin KLsr (lo32 (rd a1)) (c32 a)))) else None
  | Osextshr a s, a1 :: nil => if width_ok 32 s then Some (z64 (sext 32 s (bin KAsr (lo32 (rd a1)) (c32 a)))) else None
  | Oshiftl s a, a1 :: nil => Some (sh64 s a (rd a1))
  | Oaddl, a1 :: a2 :: nil => Some (bin KPlus (rd a1) (rd a2))
  | Oaddlshift s a, a1 :: a2 :: nil => Some (bin KPlus (rd a1) (sh64 s a (rd a2)))
  | Osubl, a1 :: a2 :: nil => Some (bin KMinus (rd a1) (rd a2))
  | Osublshift s a, a1 :: a2 :: nil => Some (bin KMinus (rd a1) (sh64 s a (rd a2)))
  | Oaddlimm n, a1 :: nil => Some (bin KPlus (rd a1) (c64 n))
  | Onegl, a1 :: nil => Some (bin KMinus (KEconst 64 0) (rd a1))
  | Oneglshift s a, a1 :: nil => Some (bin KMinus (KEconst 64 0) (sh64 s a (rd a1)))
  | Omull, a1 :: a2 :: nil => Some (bin KMul (rd a1) (rd a2))
  | Omulladd, a1 :: a2 :: a3 :: nil => Some (bin KPlus (rd a1) (bin KMul (rd a2) (rd a3)))
  | Omullsub, a1 :: a2 :: a3 :: nil => Some (bin KMinus (rd a1) (bin KMul (rd a2) (rd a3)))
  | Oandl, a1 :: a2 :: nil => Some (bin KAnd (rd a1) (rd a2))
  | Oandlshift s a, a1 :: a2 :: nil => Some (bin KAnd (rd a1) (sh64 s a (rd a2)))
  | Oandlimm n, a1 :: nil => Some (bin KAnd (rd a1) (c64 n))
  | Oorl, a1 :: a2 :: nil => Some (bin KOr (rd a1) (rd a2))
  | Oorlshift s a, a1 :: a2 :: nil => Some (bin KOr (rd a1) (sh64 s a (rd a2)))
  | Oorlimm n, a1 :: nil => Some (bin KOr (rd a1) (c64 n))
  | Oxorl, a1 :: a2 :: nil => Some (bin KXor (rd a1) (rd a2))
  | Oxorlshift s a, a1 :: a2 :: nil => Some (bin KXor (rd a1) (sh64 s a (rd a2)))
  | Oxorlimm n, a1 :: nil => Some (bin KXor (rd a1) (c64 n))
  | Onotl, a1 :: nil => Some (KEunop KNot (rd a1))
  | Onotlshift s a, a1 :: nil => Some (KEunop KNot (sh64 s a (rd a1)))
  | Obicl, a1 :: a2 :: nil => Some (bin KAnd (rd a1) (KEunop KNot (rd a2)))
  | Obiclshift s a, a1 :: a2 :: nil => Some (bin KAnd (rd a1) (KEunop KNot (sh64 s a (rd a2))))
  | Oornl, a1 :: a2 :: nil => Some (bin KOr (rd a1) (KEunop KNot (rd a2)))
  | Oornlshift s a, a1 :: a2 :: nil => Some (bin KOr (rd a1) (KEunop KNot (sh64 s a (rd a2))))
  | Oeqvl, a1 :: a2 :: nil => Some (bin KXor (rd a1) (KEunop KNot (rd a2)))
  | Oeqvlshift s a, a1 :: a2 :: nil => Some (bin KXor (rd a1) (KEunop KNot (sh64 s a (rd a2))))
  | Oshll, a1 :: a2 :: nil => Some (bin KLsl (rd a1) (lo32 (rd a2)))
  | Oshrl, a1 :: a2 :: nil => Some (bin KAsr (rd a1) (lo32 (rd a2)))
  | Oshrlu, a1 :: a2 :: nil => Some (bin KLsr (rd a1) (lo32 (rd a2)))
  | Oshrlximm n, a1 :: nil => Some (shrx64 (rd a1) n)
  | Ozextl s, a1 :: nil => if width_ok 64 s then Some (zext 64 s (rd a1)) else None
  | Osextl s, a1 :: nil => if width_ok 64 s then Some (sext 64 s (rd a1)) else None
  | Oshllzext s a, a1 :: nil => if width_ok 64 s then Some (bin KLsl (zext 64 s (rd a1)) (c32 a)) else None
  | Oshllsext s a, a1 :: nil => if width_ok 64 s then Some (bin KLsl (sext 64 s (rd a1)) (c32 a)) else None
  | Ozextshrl a s, a1 :: nil => if width_ok 64 s then Some (zext 64 s (bin KLsr (rd a1) (c32 a))) else None
  | Osextshrl a s, a1 :: nil => if width_ok 64 s then Some (sext 64 s (bin KAsr (rd a1) (c32 a))) else None
  | Oextend x a, a1 :: nil => Some (ext64 x a (rd a1))
  | Oaddlext x a, a1 :: a2 :: nil => Some (bin KPlus (rd a1) (ext64 x a (rd a2)))
  | Osublext x a, a1 :: a2 :: nil => Some (bin KMinus (rd a1) (ext64 x a (rd a2)))
  | Omakelong, a1 :: a2 :: nil => Some (bin KConcat (lo32 (rd a1)) (lo32 (rd a2)))
  | Olowlong, a1 :: nil => Some (z64 (lo32 (rd a1)))
  | Ohighlong, a1 :: nil => Some (z64 (hi32 (rd a1)))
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
  | Oshift s a, v1 :: nil => Some (eval_shift s v1 a)
  | Oadd, v1 :: v2 :: nil => Some (Val.add v1 v2)
  | Oaddshift s a, v1 :: v2 :: nil => Some (Val.add v1 (eval_shift s v2 a))
  | Osub, v1 :: v2 :: nil => Some (Val.sub v1 v2)
  | Osubshift s a, v1 :: v2 :: nil => Some (Val.sub v1 (eval_shift s v2 a))
  | Oaddimm n, v1 :: nil => Some (Val.add v1 (Vint n))
  | Oneg, v1 :: nil => Some (Val.neg v1)
  | Onegshift s a, v1 :: nil => Some (Val.neg (eval_shift s v1 a))
  | Omul, v1 :: v2 :: nil => Some (Val.mul v1 v2)
  | Omuladd, v1 :: v2 :: v3 :: nil => Some (Val.add v1 (Val.mul v2 v3))
  | Omulsub, v1 :: v2 :: v3 :: nil => Some (Val.sub v1 (Val.mul v2 v3))
  | Oand, v1 :: v2 :: nil => Some (Val.and v1 v2)
  | Oandshift s a, v1 :: v2 :: nil => Some (Val.and v1 (eval_shift s v2 a))
  | Oandimm n, v1 :: nil => Some (Val.and v1 (Vint n))
  | Oor, v1 :: v2 :: nil => Some (Val.or v1 v2)
  | Oorshift s a, v1 :: v2 :: nil => Some (Val.or v1 (eval_shift s v2 a))
  | Oorimm n, v1 :: nil => Some (Val.or v1 (Vint n))
  | Oxor, v1 :: v2 :: nil => Some (Val.xor v1 v2)
  | Oxorshift s a, v1 :: v2 :: nil => Some (Val.xor v1 (eval_shift s v2 a))
  | Oxorimm n, v1 :: nil => Some (Val.xor v1 (Vint n))
  | Onot, v1 :: nil => Some (Val.notint v1)
  | Onotshift s a, v1 :: nil => Some (Val.notint (eval_shift s v1 a))
  | Obic, v1 :: v2 :: nil => Some (Val.and v1 (Val.notint v2))
  | Obicshift s a, v1 :: v2 :: nil => Some (Val.and v1 (Val.notint (eval_shift s v2 a)))
  | Oorn, v1 :: v2 :: nil => Some (Val.or v1 (Val.notint v2))
  | Oornshift s a, v1 :: v2 :: nil => Some (Val.or v1 (Val.notint (eval_shift s v2 a)))
  | Oeqv, v1 :: v2 :: nil => Some (Val.xor v1 (Val.notint v2))
  | Oeqvshift s a, v1 :: v2 :: nil => Some (Val.xor v1 (Val.notint (eval_shift s v2 a)))
  | Oshl, v1 :: v2 :: nil => Some (Val.shl v1 v2)
  | Oshr, v1 :: v2 :: nil => Some (Val.shr v1 v2)
  | Oshru, v1 :: v2 :: nil => Some (Val.shru v1 v2)
  | Ozext s, v1 :: nil => Some (Val.zero_ext s v1)
  | Osext s, v1 :: nil => Some (Val.sign_ext s v1)
  | Oshlzext s a, v1 :: nil => Some (Val.shl (Val.zero_ext s v1) (Vint a))
  | Oshlsext s a, v1 :: nil => Some (Val.shl (Val.sign_ext s v1) (Vint a))
  | Ozextshr a s, v1 :: nil => Some (Val.zero_ext s (Val.shru v1 (Vint a)))
  | Osextshr a s, v1 :: nil => Some (Val.sign_ext s (Val.shr v1 (Vint a)))
  | Oshiftl s a, v1 :: nil => Some (eval_shiftl s v1 a)
  | Oaddl, v1 :: v2 :: nil => Some (Val.addl v1 v2)
  | Oaddlshift s a, v1 :: v2 :: nil => Some (Val.addl v1 (eval_shiftl s v2 a))
  | Osubl, v1 :: v2 :: nil => Some (Val.subl v1 v2)
  | Osublshift s a, v1 :: v2 :: nil => Some (Val.subl v1 (eval_shiftl s v2 a))
  | Oaddlimm n, v1 :: nil => Some (Val.addl v1 (Vlong n))
  | Onegl, v1 :: nil => Some (Val.negl v1)
  | Oneglshift s a, v1 :: nil => Some (Val.negl (eval_shiftl s v1 a))
  | Omull, v1 :: v2 :: nil => Some (Val.mull v1 v2)
  | Omulladd, v1 :: v2 :: v3 :: nil => Some (Val.addl v1 (Val.mull v2 v3))
  | Omullsub, v1 :: v2 :: v3 :: nil => Some (Val.subl v1 (Val.mull v2 v3))
  | Oandl, v1 :: v2 :: nil => Some (Val.andl v1 v2)
  | Oandlshift s a, v1 :: v2 :: nil => Some (Val.andl v1 (eval_shiftl s v2 a))
  | Oandlimm n, v1 :: nil => Some (Val.andl v1 (Vlong n))
  | Oorl, v1 :: v2 :: nil => Some (Val.orl v1 v2)
  | Oorlshift s a, v1 :: v2 :: nil => Some (Val.orl v1 (eval_shiftl s v2 a))
  | Oorlimm n, v1 :: nil => Some (Val.orl v1 (Vlong n))
  | Oxorl, v1 :: v2 :: nil => Some (Val.xorl v1 v2)
  | Oxorlshift s a, v1 :: v2 :: nil => Some (Val.xorl v1 (eval_shiftl s v2 a))
  | Oxorlimm n, v1 :: nil => Some (Val.xorl v1 (Vlong n))
  | Onotl, v1 :: nil => Some (Val.notl v1)
  | Onotlshift s a, v1 :: nil => Some (Val.notl (eval_shiftl s v1 a))
  | Obicl, v1 :: v2 :: nil => Some (Val.andl v1 (Val.notl v2))
  | Obiclshift s a, v1 :: v2 :: nil => Some (Val.andl v1 (Val.notl (eval_shiftl s v2 a)))
  | Oornl, v1 :: v2 :: nil => Some (Val.orl v1 (Val.notl v2))
  | Oornlshift s a, v1 :: v2 :: nil => Some (Val.orl v1 (Val.notl (eval_shiftl s v2 a)))
  | Oeqvl, v1 :: v2 :: nil => Some (Val.xorl v1 (Val.notl v2))
  | Oeqvlshift s a, v1 :: v2 :: nil => Some (Val.xorl v1 (Val.notl (eval_shiftl s v2 a)))
  | Oshll, v1 :: v2 :: nil => Some (Val.shll v1 v2)
  | Oshrl, v1 :: v2 :: nil => Some (Val.shrl v1 v2)
  | Oshrlu, v1 :: v2 :: nil => Some (Val.shrlu v1 v2)
  | Ozextl s, v1 :: nil => Some (Val.zero_ext_l s v1)
  | Osextl s, v1 :: nil => Some (Val.sign_ext_l s v1)
  | Oshllzext s a, v1 :: nil => Some (Val.shll (Val.zero_ext_l s v1) (Vint a))
  | Oshllsext s a, v1 :: nil => Some (Val.shll (Val.sign_ext_l s v1) (Vint a))
  | Ozextshrl a s, v1 :: nil => Some (Val.zero_ext_l s (Val.shrlu v1 (Vint a)))
  | Osextshrl a s, v1 :: nil => Some (Val.sign_ext_l s (Val.shrl v1 (Vint a)))
  | Oextend x a, v1 :: nil => Some (eval_extend x v1 a)
  | Oaddlext x a, v1 :: v2 :: nil => Some (Val.addl v1 (eval_extend x v2 a))
  | Osublext x a, v1 :: v2 :: nil => Some (Val.subl v1 (eval_extend x v2 a))
  | Omakelong, v1 :: v2 :: nil => Some (Val.longofwords v1 v2)
  | Olowlong, v1 :: nil => Some (Val.loword v1)
  | Ohighlong, v1 :: nil => Some (Val.hiword v1)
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
      | Some (b, Some o) => Some (b, Some (o + Int64.unsigned n))
      | x => x
      end
  | Aindexed2, r1 :: r2 :: nil =>
      match k!r1, k!r2 with
      | Some (b, _), _ => Some (b, None)
      | None, Some (b, _) => Some (b, None)
      | None, None => None
      end
  | Aindexed2shift _, r1 :: _ :: nil | Aindexed2ext _ _, r1 :: _ :: nil =>
      match k!r1 with
      | Some (b, _) => Some (b, None)
      | None => None
      end
  | _, _ => None
  end.

(** The offset of an addressing mode, apart from the rest. *)
Definition aoffset (a: addressing) : option (Z * addressing) :=
  match a with
  | Aindexed n => Some (Int64.unsigned n, Aindexed Int64.zero)
  | Aindexed2 | Aindexed2shift _ | Aindexed2ext _ _ => Some (0, a)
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
      let ofs := Int64.signed n in
      match al!r with
      | Some o => if Z.eqb (Z.modulo (o + ofs) s) 0 then Some (inl (Z.div (o + ofs) s)) else None
      | None => None
      end
  | Aindexed2, r :: ri :: nil =>
      match al!r with
      | Some o => if Z.eqb (Z.modulo o s) 0
                  then Some (inr (bin KPlus (bin KLsr (rd ri) (z64c lg)) (z64c (Z.div o s)))) else None
      | None => None
      end
  | Aindexed2shift a, r :: ri :: nil =>
      match al!r with
      | Some o => if Z.eqb (Int.unsigned a) lg && Z.eqb (Z.modulo o s) 0
                  then Some (inr (bin KPlus (rd ri) (z64c (Z.div o s)))) else None
      | None => None
      end
  | Aindexed2ext x a, r :: ri :: nil =>
      match al!r with
      | Some o =>
          if Z.eqb (Int.unsigned a) lg && Z.eqb (Z.modulo o s) 0
          then Some (inr (bin KPlus (match x with Xsgn32 => s64 (lo32 (rd ri)) | Xuns32 => z64 (lo32 (rd ri)) end)
                                    (z64c (Z.div o s)))) else None
      | None => None
      end
  | _, _ => None
  end.
