(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  KIR: a tiny first-order hardware IR.                               *)
(*                                                                     *)
(*  KIR is, constructor for constructor, a fragment of Koika's        *)
(*  untyped syntax ([Koika.Syntax.uaction]) restricted to what the     *)
(*  RTL-to-hardware translation needs: registers holding bit vectors,  *)
(*  pure bit-vector expressions, register writes, conditionals and     *)
(*  sequencing.  It lives in the CompCert tree so that it can be       *)
(*  extracted together with CompCert; the (trivial) conversion to      *)
(*  Koika is done in OCaml for the compiler binary and mirrored in     *)
(*  Rocq in [ursa/proofs] where Koika and CompCert are both loaded.    *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.

(** * Registers of a generated hardware unit *)

Inductive kreg : Type :=
  | KRcmd                       (**r command from the CPU: 0 none, 1 START, 2 RESUME *)
  | KRstatus                    (**r 0 IDLE, 1 BUSY, 2 UPCALL, 3 DONE *)
  | KRpc                        (**r current RTL node *)
  | KRret                       (**r return value *)
  | KRpseudo (r: positive)      (**r RTL pseudo-register [r] *)
  | KRext (f a b: Z).           (**r not a register: the answer in this cycle of
                                     the adapter (memory, floating-point unit) to
                                     the request [f] with operands [a], [b] *)

Definition kreg_eq (x y: kreg) : {x = y} + {x <> y}.
Proof. decide equality; first [apply peq | apply Z.eq_dec]. Defined.

(** MMIO register index of each hardware register (in 64-bit words).
    The CPU-side stub and the simulation bus both use this map. *)
Definition kreg_index (r: kreg) : Z :=
  match r with
  | KRcmd => 0
  | KRstatus => 1
  | KRpc => 2
  | KRret => 3
  | KRpseudo p => 16 + Zpos p
  | KRext _ _ _ => -1
  end.

(** Status and command encodings *)
Definition st_idle   : Z := 0.
Definition st_busy   : Z := 1.
Definition st_upcall : Z := 2.
Definition st_done   : Z := 3.
Definition cmd_none   : Z := 0.
Definition cmd_start  : Z := 1.
Definition cmd_resume : Z := 2.

Definition ctl_width : nat := 2%nat.       (**r width of [cmd] and [status] *)
Definition data_width : nat := 64%nat.     (**r width of [ret] and pseudo-registers *)

(** * Expressions *)

Inductive kunop : Type :=
  | KNot
  | KSExt (width: nat)          (**r sign-extend to [width] bits *)
  | KZExt (width: nat)          (**r zero-extend (on the left) to [width] bits *)
  | KSlice (ofs width: nat).    (**r bits [ofs, ofs+width) *)

Inductive kbinop : Type :=
  | KAnd | KOr | KXor
  | KLsl | KLsr | KAsr          (**r shift amount: second operand, any width *)
  | KPlus | KMinus | KMul       (**r modular, same width *)
  | KMulFull                    (**r full product: width w1 + w2 (Koika's [Mul]) *)
  | KConcat                     (**r [KConcat hi lo] *)
  | KEq | KNe                   (**r result: 1 bit *)
  | KLt (signed: bool) | KLe (signed: bool)
  | KGt (signed: bool) | KGe (signed: bool).

Inductive kexpr : Type :=
  | KEconst (width: nat) (v: Z)
  | KEread (r: kreg)
  | KEunop (op: kunop) (e: kexpr)
  | KEbinop (op: kbinop) (e1 e2: kexpr)
  | KEmux (c e1 e2: kexpr)
  | KEext (f: Z) (e1 e2: kexpr).  (**r request [f] to the adapter, answered within the cycle *)

(** * Actions *)

(** Koika semantics: all reads (port 0) see the value of the register at
    the beginning of the cycle, and a register may be written at most once
    per cycle.  The translation guarantees the latter syntactically. *)
Inductive kaction : Type :=
  | KAskip
  | KAwrite (r: kreg) (e: kexpr)
  | KAseq (a1 a2: kaction)
  | KAif (c: kexpr) (a1 a2: kaction).

(** * Designs *)

Record kdesign : Type := mkkdesign {
  kd_name: ident;               (**r the C function implemented *)
  kd_pc_width: nat;             (**r width of [KRpc] *)
  kd_regs: list positive;       (**r pseudo-registers present in hardware *)
  kd_entry: positive;           (**r RTL entry node *)
  kd_rule: kaction;             (**r the single rule, run every cycle *)
  kd_upcalls: list positive;    (**r RTL nodes serviced by the CPU *)
  kd_stores: list (positive * (memory_chunk * positive * positive));
                                (**r RTL nodes serviced by the adapter: stores of a
                                     chunk, from a register, and the next node *)
  kd_port: list positive        (**r the pseudo-registers that the CPU reads or writes *)
}.

Definition kreg_width (d: kdesign) (r: kreg) : nat :=
  match r with
  | KRcmd | KRstatus => ctl_width
  | KRpc => kd_pc_width d
  | KRret | KRpseudo _ | KRext _ _ _ => data_width
  end.

(** * Reference semantics of KIR (bit vectors as integers modulo 2^w). *)

Section SEMANTICS.

Definition mask (w: nat) (v: Z) : Z := Z.modulo v (two_power_nat w).

Definition signed_of (w: nat) (v: Z) : Z :=
  if zlt (mask w v) (two_power_nat (Nat.pred w)) then mask w v
  else mask w v - two_power_nat w.

(** A valuation of registers: register -> unsigned value. *)
Definition kstate := kreg -> Z.

(** Expressions are evaluated together with their width. *)
Definition kval : Type := (nat * Z)%type.

Definition eval_unop (op: kunop) (v: kval) : kval :=
  let (w, x) := v in
  match op with
  | KNot => (w, mask w (Z.lnot x))
  | KSExt w' => (w', mask w' (signed_of w x))
  | KZExt w' => (w', mask w' x)
  | KSlice ofs wd => (wd, mask wd (Z.shiftr x (Z.of_nat ofs)))
  end.

Definition bool_val (b: bool) : kval := (1%nat, if b then 1 else 0).

Definition cmp_val (signed: bool) (w: nat) (x y: Z) (c: Z -> Z -> bool) : kval :=
  if signed then bool_val (c (signed_of w x) (signed_of w y))
  else bool_val (c x y).

Definition eval_binop (op: kbinop) (v1 v2: kval) : kval :=
  let (w, x) := v1 in
  let (w2, y) := v2 in
  match op with
  | KAnd => (w, mask w (Z.land x y))
  | KOr => (w, mask w (Z.lor x y))
  | KXor => (w, mask w (Z.lxor x y))
  | KLsl => (w, mask w (Z.shiftl x y))
  | KLsr => (w, mask w (Z.shiftr x y))
  | KAsr => (w, mask w (Z.shiftr (signed_of w x) y))
  | KPlus => (w, mask w (x + y))
  | KMinus => (w, mask w (x - y))
  | KMul => (w, mask w (x * y))
  | KMulFull => ((w + w2)%nat, x * y)
  | KConcat => ((w + w2)%nat, Z.lor (Z.shiftl x (Z.of_nat w2)) y)
  | KEq => bool_val (Z.eqb x y)
  | KNe => bool_val (negb (Z.eqb x y))
  | KLt s => cmp_val s w x y Z.ltb
  | KLe s => cmp_val s w x y Z.leb
  | KGt s => cmp_val s w x y Z.gtb
  | KGe s => cmp_val s w x y Z.geb
  end.

Variable width_of: kreg -> nat.

Fixpoint eval_kexpr (st: kstate) (e: kexpr) : kval :=
  match e with
  | KEconst w v => (w, mask w v)
  | KEread r => (width_of r, st r)
  | KEunop op e1 => eval_unop op (eval_kexpr st e1)
  | KEbinop op e1 e2 => eval_binop op (eval_kexpr st e1) (eval_kexpr st e2)
  | KEmux c e1 e2 =>
      if Z.eqb (snd (eval_kexpr st c)) 0 then eval_kexpr st e2 else eval_kexpr st e1
  | KEext f e1 e2 =>
      (data_width, mask data_width (st (KRext f (snd (eval_kexpr st e1)) (snd (eval_kexpr st e2)))))
  end.

(** One cycle: reads see [st] (beginning of cycle); writes go to [st'].
    [None] means two writes to the same register (Koika would abort the
    rule; the translation never generates this). *)
Fixpoint exec_kaction (st: kstate) (written: list kreg) (st': kstate) (a: kaction)
  : option (list kreg * kstate) :=
  match a with
  | KAskip => Some (written, st')
  | KAwrite r e =>
      if In_dec kreg_eq r written then None
      else Some (r :: written,
                 fun r' => if kreg_eq r' r then mask (width_of r) (snd (eval_kexpr st e)) else st' r')
  | KAseq a1 a2 =>
      match exec_kaction st written st' a1 with
      | Some (w1, s1) => exec_kaction st w1 s1 a2
      | None => None
      end
  | KAif c a1 a2 =>
      if Z.eqb (snd (eval_kexpr st c)) 0
      then exec_kaction st written st' a2
      else exec_kaction st written st' a1
  end.

Definition kcycle (rule: kaction) (st: kstate) : option kstate :=
  match exec_kaction st nil st rule with
  | Some (_, st') => Some st'
  | None => None
  end.

End SEMANTICS.
