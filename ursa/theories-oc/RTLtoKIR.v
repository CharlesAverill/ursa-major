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
Require Export HWArch.

Local Open Scope Z_scope.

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
     kd_upcalls := upcall_nodes f;
     kd_stores := nil;
     kd_port := used_regs f |}.
