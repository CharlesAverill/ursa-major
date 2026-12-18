(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Translation of an RTL function into a KIR hardware unit.           *)
(*                                                                     *)
(*  Scheme (after Vericert's RTL -> HTL): the unit is a finite state   *)
(*  machine with datapath.  The FSM state is the RTL program point     *)
(*  [pc]; every RTL pseudo-register is a 64-bit hardware register;     *)
(*  one RTL instruction executes per cycle.                            *)
(*                                                                     *)
(*  Instructions that the hardware cannot execute on its own (memory   *)
(*  accesses, calls, builtins, and operations without a hardware       *)
(*  implementation yet: division, floating point) are *upcalls*: the   *)
(*  unit sets [status := UPCALL] and stalls; the CPU-side stub         *)
(*  (HWStub.v) executes that very RTL instruction on the unit's        *)
(*  memory-mapped register file, writes the next [pc], and resumes.    *)
(*                                                                     *)
(*  Value representation in a 64-bit hardware register:                *)
(*    Vint n      : zero-extended 32-bit [n]                           *)
(*    Vlong n     : [n]                                                *)
(*    Vptr b ofs  : the concrete address of (b, ofs)                   *)
(*    Vfloat f    : IEEE-754 bits of [f]                               *)
(*    Vsingle f   : zero-extended IEEE-754 bits of [f]                 *)
(*    Vundef      : anything                                           *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import KIR.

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

(** * Operations (64-bit result, in the representation described above) *)

Definition shrx32 (x: kexpr) (n: int) : kexpr :=
  (* signed division by 2^n rounding towards zero *)
  let bias := KEconst 32 (two_p (Int.unsigned n) - 1) in
  z64 (KEmux (bin (KLt true) x (KEconst 32 0))
             (bin KAsr (bin KPlus x bias) (c32 n))
             (bin KAsr x (c32 n))).

Definition shrx64 (x: kexpr) (n: int) : kexpr :=
  let bias := KEconst 64 (two_p (Int.unsigned n) - 1) in
  KEmux (bin (KLt true) x (KEconst 64 0))
        (bin KAsr (bin KPlus x bias) (c32 n))
        (bin KAsr x (c32 n)).

Definition sign64 : Z := two_p 63.
Definition sign32 : Z := two_p 31.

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
  (* sign-bit manipulations of IEEE floats are exact bit operations *)
  | Onegf, a1 :: nil => Some (bin KXor (rd a1) (KEconst 64 sign64))
  | Oabsf, a1 :: nil => Some (bin KAnd (rd a1) (KEconst 64 (sign64 - 1)))
  | Onegfs, a1 :: nil => Some (z64 (bin KXor (lo32 (rd a1)) (KEconst 32 sign32)))
  | Oabsfs, a1 :: nil => Some (z64 (bin KAnd (lo32 (rd a1)) (KEconst 32 (sign32 - 1))))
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
       modulus, floating-point arithmetic and conversions: upcall. *)
  end.

(** * Instructions *)

(** Which RTL instructions are executed by the CPU on behalf of the unit. *)
Definition needs_upcall (i: instruction) : bool :=
  match i with
  | Inop _ | Ijumptable _ _ | Ireturn _ => false
  | Iop op args _ _ => match tr_operation op args with Some _ => false | None => true end
  | Icond c args _ _ => match tr_condition c args with Some _ => false | None => true end
  | Iload _ _ _ _ _ | Istore _ _ _ _ _
  | Icall _ _ _ _ _ | Itailcall _ _ _ | Ibuiltin _ _ _ _ => true
  end.

Section INSTR.

Variable pcw: nat.

Definition pc_const (n: node) : kexpr := KEconst pcw (Zpos n).
Definition set_pc (n: node) : kaction := KAwrite KRpc (pc_const n).
Definition set_status (s: Z) : kaction := KAwrite KRstatus (KEconst ctl_width s).

Fixpoint jumptable (idx: kexpr) (tbl: list node) (i: Z) : kexpr :=
  match tbl with
  | nil => KEread KRpc          (**r out of range: undefined behavior in RTL *)
  | n :: tbl' => KEmux (bin KEq idx (KEconst 32 i)) (pc_const n) (jumptable idx tbl' (i + 1))
  end.

Definition tr_instr (i: instruction) : kaction :=
  match i with
  | Inop s => set_pc s
  | Iop op args res s =>
      match tr_operation op args with
      | Some e => KAseq (KAwrite (KRpseudo res) e) (set_pc s)
      | None => set_status st_upcall
      end
  | Icond c args s1 s2 =>
      match tr_condition c args with
      | Some e => KAwrite KRpc (KEmux e (pc_const s1) (pc_const s2))
      | None => set_status st_upcall
      end
  | Ijumptable r tbl => KAwrite KRpc (jumptable (lo32 (rd r)) tbl 0)
  | Ireturn (Some r) => KAseq (KAwrite KRret (rd r)) (set_status st_done)
  | Ireturn None => KAseq (KAwrite KRret (KEconst 64 0)) (set_status st_done)
  | _ => set_status st_upcall
  end.

(** Dispatch on [pc]: a balanced decision tree (binary search on the
    range [lo, hi) of [pc] values), so the depth -- and the mux depth of
    the circuit -- is logarithmic in the number of RTL nodes.  [fuel] is
    the number of range halvings left; with [fuel = pcw + 1] and the range
    [0, 2^pcw) a leaf holds at most one node, so the fallback (a linear
    chain) is not reached. *)
Definition tr_leaf (n: node) (i: instruction) (rest: kaction) : kaction :=
  KAif (bin KEq (KEread KRpc) (pc_const n)) (tr_instr i) rest.

Fixpoint tr_range (fuel: nat) (lo hi: Z) (l: list (node * instruction)) : kaction :=
  match l with
  | nil => KAskip
  | (n, i) :: nil => tr_leaf n i KAskip
  | _ =>
      match fuel with
      | O => List.fold_right (fun ni acc => tr_leaf (fst ni) (snd ni) acc) KAskip l
      | S fuel' =>
          let mid := (lo + hi) / 2 in
          KAif (bin (KLt false) (KEread KRpc) (KEconst pcw mid))
               (tr_range fuel' lo mid (List.filter (fun ni => Z.ltb (Zpos (fst ni)) mid) l))
               (tr_range fuel' mid hi (List.filter (fun ni => negb (Z.ltb (Zpos (fst ni)) mid)) l))
      end
  end.

Definition tr_code (c: code) : kaction :=
  tr_range (S pcw) 0 (two_power_nat pcw) (PTree.elements c).

Definition cmd_is (c: Z) : kexpr := bin KEq (KEread KRcmd) (KEconst ctl_width c).
Definition clear_cmd : kaction := KAwrite KRcmd (KEconst ctl_width cmd_none).

Definition unit_rule (entry: node) (c: code) : kaction :=
  KAif (bin KEq (KEread KRstatus) (KEconst ctl_width st_busy))
       (tr_code c)
       (KAif (cmd_is cmd_start)
             (KAseq (set_pc entry) (KAseq (set_status st_busy) clear_cmd))
             (KAif (cmd_is cmd_resume)
                   (KAseq (set_status st_busy) clear_cmd)
                   KAskip)).

End INSTR.

(** * Whole function *)

Definition add_reg (s: PTree.t unit) (r: reg) : PTree.t unit := PTree.set r tt s.

Definition regs_of_instr (s: PTree.t unit) (i: instruction) : PTree.t unit :=
  let s1 := fold_left add_reg (instr_uses i) s in
  match instr_defs i with
  | Some r => add_reg s1 r
  | None => s1
  end.

Definition used_regs (f: function) : list reg :=
  let s0 := fold_left add_reg f.(fn_params) (PTree.empty unit) in
  let s := PTree.fold (fun s _ i => regs_of_instr s i) f.(fn_code) s0 in
  List.map fst (PTree.elements s).

Definition upcall_nodes (f: function) : list node :=
  PTree.fold (fun l n i => if needs_upcall i then n :: l else l) f.(fn_code) nil.

Definition pc_width (f: function) : nat :=
  Z.to_nat (Z.log2 (Zpos (max_pc_function f))) + 1.

Definition transl_function (id: ident) (f: function) : kdesign :=
  let pcw := pc_width f in
  {| kd_name := id;
     kd_pc_width := pcw;
     kd_regs := used_regs f;
     kd_entry := f.(fn_entrypoint);
     kd_rule := unit_rule pcw f.(fn_entrypoint) f.(fn_code);
     kd_upcalls := upcall_nodes f |}.
