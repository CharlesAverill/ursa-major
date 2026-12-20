(** * Address hoisting for hardware functions

    A hardware unit cannot compute the address of its stack frame
    ([Oleal (Ainstack ofs)]) or of a global ([Oleal (Aglobal s ofs)]):
    only the CPU knows them, so each such instruction is an upcall.
    CompCert recomputes these constants inside loops (it has no
    loop-invariant code motion), so a loop over a local array pays an
    upcall per iteration.

    This pass computes each base address once, in a prologue at the
    function's entry, into a fresh register, and rewrites every such
    instruction into [Oleal (Aindexed ofs) [base]], an addition the unit
    performs itself.  (Definitions only in this CompCert 3.18 copy; the
    proof is ursa/theories-oc/HWAddrproof.v.)  On x86-64, [Val.addl (Vptr b 0) (Vlong ofs)] is
    [Vptr b ofs]: HWAddrproof.v proves the pass correct.

    The fresh registers and nodes are checked (they must be above the
    function's maximum and distinct), and the function is left unchanged
    if the check fails. *)

Require Import Coqlib Maps AST Integers Op Registers RTL.

(** ** The plan: which base addresses go into which registers *)

Record plan : Type := mkplan {
  p_sp: option reg;                    (**r the stack frame, if used *)
  p_globs: list (ident * reg)          (**r the globals used *)
}.

Definition empty_plan : plan := mkplan None nil.

Fixpoint gfind (s: ident) (l: list (ident * reg)) : option reg :=
  match l with
  | nil => None
  | (s', r) :: l' => if peq s s' then Some r else gfind s l'
  end.

Section MEM.

(** With [mem], loads and stores whose addressing mode mentions the stack
    pointer or a symbol are rewritten too (onto the base registers), so
    that a unit with a memory port (HWFast) can compute their address.
    The verified pipeline uses [mem = false]. *)
Variable mem: bool.

Definition hoist_addr (pl: plan) (a: addressing) (args: list reg) : option (addressing * list reg) :=
  match a, args with
  | Ainstack ofs, nil =>
      match p_sp pl with Some r => Some (Aindexed (Ptrofs.unsigned ofs), r :: nil) | None => None end
  | Aglobal id ofs, nil =>
      match gfind id (p_globs pl) with Some r => Some (Aindexed (Ptrofs.unsigned ofs), r :: nil) | None => None end
  | Abased id ofs, a1 :: nil =>
      match gfind id (p_globs pl) with Some r => Some (Aindexed2 (Ptrofs.unsigned ofs), r :: a1 :: nil) | None => None end
  | Abasedscaled sc id ofs, a1 :: nil =>
      match gfind id (p_globs pl) with Some r => Some (Aindexed2scaled sc (Ptrofs.unsigned ofs), r :: a1 :: nil) | None => None end
  | _, _ => None
  end.

Definition hoist (pl: plan) (i: instruction) : instruction :=
  match i with
  | Iop (Oleal (Ainstack ofs)) nil d s =>
      match p_sp pl with
      | Some r => Iop (Oleal (Aindexed (Ptrofs.unsigned ofs))) (r :: nil) d s
      | None => i
      end
  | Iop (Oleal (Aglobal id ofs)) nil d s =>
      match gfind id (p_globs pl) with
      | Some r => Iop (Oleal (Aindexed (Ptrofs.unsigned ofs))) (r :: nil) d s
      | None => i
      end
  | Iload ch a args d s =>
      if mem then
        match hoist_addr pl a args with Some (a', args') => Iload ch a' args' d s | None => i end
      else i
  | Istore ch a args src s =>
      if mem then
        match hoist_addr pl a args with Some (a', args') => Istore ch a' args' src s | None => i end
      else i
  | _ => i
  end.

(** The prologue: one [Iop] per base address. *)
Definition items (pl: plan) : list (reg * operation) :=
  match p_sp pl with Some r => (r, Oleal (Ainstack Ptrofs.zero)) :: nil | None => nil end
  ++ map (fun sr => (snd sr, Oleal (Aglobal (fst sr) Ptrofs.zero))) (p_globs pl).

Definition item_regs (pl: plan) : list reg := map fst (items pl).

(** [place its n exit c] puts the prologue at nodes [n], [n+1], ...;
    the last one continues at [exit]. *)
Fixpoint place (its: list (reg * operation)) (n exit: node) (c: code) : code :=
  match its with
  | nil => c
  | (r, op) :: rest =>
      PTree.set n (Iop op nil r (match rest with nil => exit | _ => Pos.succ n end))
                (place rest (Pos.succ n) exit c)
  end.

(** ** Building the plan *)

Definition uses_sp (c: code) : bool :=
  PTree.fold (fun b _ i => b || match i with
                               | Iop (Oleal (Ainstack _)) nil _ _ => true
                               | Iload _ (Ainstack _) _ _ _ | Istore _ (Ainstack _) _ _ _ => mem
                               | _ => false end)
             c false.

Definition globals_used (c: code) : list ident :=
  map fst (PTree.elements
    (PTree.fold (fun s _ i => match i with
                              | Iop (Oleal (Aglobal id _)) nil _ _ => PTree.set id tt s
                              | Iload _ (Aglobal id _ | Abased id _ | Abasedscaled _ id _) _ _ _
                              | Istore _ (Aglobal id _ | Abased id _ | Abasedscaled _ id _) _ _ _ =>
                                  if mem then PTree.set id tt s else s
                              | _ => s end) c (PTree.empty unit))).

Fixpoint number (l: list ident) (r: reg) : list (ident * reg) :=
  match l with
  | nil => nil
  | s :: l' => (s, r) :: number l' (Pos.succ r)
  end.

Definition make_plan (f: function) : plan :=
  let r0 := Pos.succ (max_reg_function f) in
  mkplan (if uses_sp f.(fn_code) then Some r0 else None)
         (number (globals_used f.(fn_code)) (Pos.succ r0)).

Definition plan_ok (f: function) (pl: plan) : bool :=
  forallb (fun r => Pos.ltb (max_reg_function f) r) (item_regs pl)
  && (if list_norepet_dec peq (item_regs pl) then true else false).

Definition build (f: function) (pl: plan) : function :=
  let n0 := Pos.succ (max_pc_function f) in
  let its := items pl in
  mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize)
    (place its n0 f.(fn_entrypoint) (PTree.map1 (hoist pl) f.(fn_code)))
    (match its with nil => f.(fn_entrypoint) | _ => n0 end).

Definition transf_function (f: function) : function :=
  let pl := make_plan f in
  match items pl with
  | nil => f
  | _ => if plan_ok f pl then build f pl else f
  end.

Definition transf_fundef (fd: fundef) : fundef :=
  AST.transf_fundef transf_function fd.

Section PROGRAM.

Variable is_hw: ident -> bool.

Definition transf_program_gen (p: program) : Errors.res program :=
  transform_partial_program2
    (fun id fd => Errors.OK (if is_hw id then transf_fundef fd else fd))
    (fun id v => Errors.OK v) p.

End PROGRAM.

End MEM.

(** The verified pass (HWAddrproof). *)
Definition transf_program (is_hw: ident -> bool) := transf_program_gen false is_hw.
