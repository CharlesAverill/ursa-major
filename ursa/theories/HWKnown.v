(** Ursa Major: constants known at the nodes of an RTL function, for the
    validator of loop unrolling ([HWUnroll]).

    [cop] and [ccond] evaluate the integer operations and conditions on
    constants, without a global environment, stack pointer or memory;
    [HWUnrollproof] shows that they agree with RTL's evaluation. *)

Require Import Coqlib Maps AST Integers Values Op Registers RTL.

(** Known constants: registers that hold a given [Vint] or [Vlong]. *)
Definition known : Type := PTree.t val.

Definition is_const (v: val) : bool :=
  match v with Vint _ | Vlong _ => true | _ => false end.

Definition ceq (v1 v2: val) : bool :=
  match v1, v2 with
  | Vint a, Vint b => Int.eq a b
  | Vlong a, Vlong b => Int64.eq a b
  | _, _ => false
  end.

Fixpoint kargs (k: known) (args: list reg) : option (list val) :=
  match args with
  | nil => Some nil
  | r :: l =>
      match k!r, kargs k l with
      | Some v, Some vl => Some (v :: vl)
      | _, _ => None
      end
  end.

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

(** The constants known after an instruction. *)
Definition kill_res (res: builtin_res reg) (k: known) : known :=
  match res with
  | BR r => PTree.remove r k
  | _ => k
  end.

Definition transfer (k: known) (i: instruction) : known :=
  match i with
  | Iop op args res _ =>
      match kargs k args with
      | Some vl =>
          match cop op vl with
          | Some v => if is_const v then PTree.set res v k else PTree.remove res k
          | None => PTree.remove res k
          end
      | None => PTree.remove res k
      end
  | Iload _ _ _ dst _ => PTree.remove dst k
  | Icall _ _ _ res _ => PTree.remove res k
  | Ibuiltin _ _ res _ => kill_res res k
  | _ => k
  end.

Definition decide (k: known) (c: condition) (args: list reg) : option bool :=
  match kargs k args with
  | Some vl => ccond c vl
  | None => None
  end.

(** [k'] claims no more than [k]. *)
Definition weaker (k' k: known) : bool :=
  PTree_Properties.for_all k' (fun r v => match k!r with Some v' => ceq v v' | None => false end).
