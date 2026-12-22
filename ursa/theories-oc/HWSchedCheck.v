(** Ursa Major: the certificates of scheduling ([HWSched]) and their
    check.  Apart from the oracle, so that the oracle can use them.

    The code of a function is divided into runs: straight-line sequences
    of nodes ([Inop], [Iop], [Iload], [Istore]) entered only at their
    head, and single nodes for the other instructions.  Within a run the
    certificate removes dead stores and reorders the instructions.  Each
    instruction of the new order is moved to the front of the remaining
    ones, past instructions that are independent of it ([indep]). *)

Require Import Coqlib Maps AST Integers Memdata Op Registers RTL.

(** * Address facts

    What is known of a register that holds an address: the block (a
    symbol's or the stack frame's) and, maybe, the offset. *)

Inductive pbase : Type := Psym (id: ident) | Pstk.
Definition fact : Type := (pbase * option Z)%type.
Definition facts : Type := PTree.t fact.

Definition pbase_eq (a b: pbase) : bool :=
  match a, b with
  | Psym i, Psym j => Pos.eqb i j
  | Pstk, Pstk => true
  | _, _ => false
  end.

(** [p] claims no more than [q]. *)
Definition fact_le (p q: fact) : bool :=
  pbase_eq (fst p) (fst q) &&
  match snd p, snd q with
  | None, _ => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Definition weaker (k' k: facts) : bool :=
  PTree_Properties.for_all k' (fun r p => match k!r with Some q => fact_le p q | None => false end).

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

Definition setk (r: reg) (p: option fact) (k: facts) : facts :=
  match p with Some p => PTree.set r p k | None => PTree.remove r k end.

Definition transfer (k: facts) (i: instruction) : facts :=
  match i with
  | Iop (Oleal a) args res _ => setk res (resolve k a args) k
  | Iop Omove (r :: nil) res _ => setk res (k!r) k
  | Iop _ _ res _ => PTree.remove res k
  | Iload _ _ _ dst _ => PTree.remove dst k
  | Icall _ _ _ res _ => PTree.remove res k
  | Ibuiltin _ _ (BR res) _ => PTree.remove res k
  | _ => k
  end.

(** * Independence *)

(** The offset of an addressing mode, apart from the rest. *)
Definition aoffset (a: addressing) : option (Z * addressing) :=
  match a with
  | Aindexed n => Some (n, Aindexed 0)
  | Aindexed2 n => Some (n, Aindexed2 0)
  | Ascaled sc n => Some (n, Ascaled sc 0)
  | Aindexed2scaled sc n => Some (n, Aindexed2scaled sc 0)
  | _ => None
  end.

(** Accesses of [s1] and [s2] bytes at offsets [o1] and [o2] from the
    same address do not overlap (offsets are modulo 2^64). *)
Definition apart (o1 s1 o2 s2: Z) : bool :=
  let d := (o2 - o1) mod Ptrofs.modulus in
  Z.leb s1 d && Z.leb d (Ptrofs.modulus - s2).

Definition disjoint (k: facts) (a1: addressing) (args1: list reg) (s1: Z)
                                (a2: addressing) (args2: list reg) (s2: Z) : bool :=
  match aoffset a1, aoffset a2 with
  | Some (o1, b1), Some (o2, b2) =>
      if eq_addressing b1 b2 then
        if list_eq_dec peq args1 args2 then apart o1 s1 o2 s2 else false
      else false
  | _, _ => false
  end ||
  match resolve k a1 args1, resolve k a2 args2 with
  | Some (b1, o1), Some (b2, o2) =>
      match b1, b2 with
      | Psym i, Psym j =>
          if Pos.eqb i j then
            match o1, o2 with Some o1, Some o2 => apart o1 s1 o2 s2 | _, _ => false end
          else true
      | Pstk, Pstk =>
          match o1, o2 with Some o1, Some o2 => apart o1 s1 o2 s2 | _, _ => false end
      | _, _ => false
      end
  | _, _ => false
  end.

Definition suses (i: instruction) : list reg :=
  match i with
  | Iop _ args _ _ | Iload _ _ args _ _ => args
  | Istore _ _ args src _ => src :: args
  | _ => nil
  end.

Definition sdefs (i: instruction) : list reg :=
  match i with Iop _ _ r _ | Iload _ _ _ r _ => r :: nil | _ => nil end.

Definition nomeet (l1 l2: list reg) : bool :=
  forallb (fun r => negb (if in_dec peq r l2 then true else false)) l1.

Definition indep_mem (k: facts) (j i: instruction) : bool :=
  match j, i with
  | Istore c1 a1 args1 _ _, (Istore c2 a2 args2 _ _ | Iload c2 a2 args2 _ _)
  | Iload c1 a1 args1 _ _, Istore c2 a2 args2 _ _ =>
      disjoint k a1 args1 (size_chunk c1) a2 args2 (size_chunk c2)
  | Istore _ _ _ _ _, Iop op _ _ _ | Iop op _ _ _, Istore _ _ _ _ _ => negb (op_depends_on_memory op)
  | _, _ => true
  end.

(** [j; i] can be swapped, where [k] holds. *)
Definition indep (k: facts) (j i: instruction) : bool :=
  nomeet (sdefs j) (suses i) && nomeet (sdefs j) (sdefs i) && nomeet (suses j) (sdefs i) &&
  indep_mem k j i.

(** * Runs *)

Definition straight (i: instruction) : option node :=
  match i with
  | Inop s | Iop _ _ _ s | Iload _ _ _ _ s | Istore _ _ _ _ s => Some s
  | _ => None
  end.

Definition with_succ (i: instruction) (s: node) : instruction :=
  match i with
  | Inop _ => Inop s
  | Iop op args r _ => Iop op args r s
  | Iload c a args r _ => Iload c a args r s
  | Istore c a args r _ => Istore c a args r s
  | i => i
  end.

(** The [n]-th instruction, moved past the [n] first ones. *)
Fixpoint pick (k: facts) (l: list instruction) (n: nat) : option (instruction * list instruction) :=
  match l, n with
  | nil, _ => None
  | i :: l', O => Some (i, l')
  | j :: l', S n' =>
      match pick (transfer k j) l' n' with
      | Some (i, l'') => if indep k j i then Some (i, j :: l'') else None
      | None => None
      end
  end.

Fixpoint reorder (k: facts) (l: list instruction) (order: list nat) : option (list instruction) :=
  match order with
  | nil => match l with nil => Some nil | _ => None end
  | n :: order' =>
      match pick k l n with
      | Some (i, l') =>
          match reorder (transfer k i) l' order' with
          | Some r => Some (i :: r)
          | None => None
          end
      | None => None
      end
  end.

(** The store [i] is overwritten by a later one, past instructions that
    are independent of it. *)
Definition same_store (i j: instruction) : bool :=
  match i, j with
  | Istore c1 a1 args1 _ _, Istore c2 a2 args2 _ _ =>
      (if chunk_eq c1 c2 then true else false) && (if eq_addressing a1 a2 then true else false) &&
      (if list_eq_dec peq args1 args2 then true else false)
  | _, _ => false
  end.

Fixpoint dead (k: facts) (i: instruction) (l: list instruction) : bool :=
  match l with
  | nil => false
  | j :: l' => if same_store i j then true else if indep k i j then dead (transfer k j) i l' else false
  end.

(** Remove the flagged instructions: no-ops and dead stores. *)
Fixpoint prune (k: facts) (l: list instruction) (flags: list bool) : option (list instruction) :=
  match l, flags with
  | nil, _ => Some nil
  | i :: l', true :: fl =>
      match i with
      | Inop _ => prune k l' fl
      | Istore _ _ _ _ _ => if dead k i l' then prune k l' fl else None
      | _ => None
      end
  | i :: l', _ =>
      match prune (transfer k i) l' (tl flags) with Some r => Some (i :: r) | None => None end
  end.

(** A run: its nodes after the head, the instructions to remove, the new
    order of the others, and the facts at the head. *)
Definition run : Type := (list node * list bool * list nat * facts)%type.
Definition cert : Type := PTree.t run.

(** The instructions of the nodes [n :: l], which follow each other, and
    the node after them. *)
Fixpoint walk (c: code) (n: node) (l: list node) : option (list instruction * node) :=
  match c!n with
  | None => None
  | Some i =>
      match straight i, l with
      | Some s, nil => Some (i :: nil, s)
      | Some s, n' :: l' =>
          if Pos.eqb s n' then
            match walk c n' l' with Some (li, e) => Some (i :: li, e) | None => None end
          else None
      | None, _ => None
      end
  end.

(** Place [li], then no-ops, at the nodes [n :: l]; then go to [e]. *)
Fixpoint place (n: node) (l: list node) (li: list instruction) (e: node) : option (list (node * instruction)) :=
  let i := match li with i :: _ => i | nil => Inop e end in
  match l with
  | nil => match li with _ :: _ :: _ => None | _ => Some ((n, with_succ i e) :: nil) end
  | n' :: l' =>
      match place n' l' (tl li) e with Some r => Some ((n, with_succ i n') :: r) | None => None end
  end.

Definition is_head (ct: cert) (k: facts) (s: node) : bool :=
  match ct!s with Some (_, _, _, k') => weaker k' k | None => false end.

Definition do_run (f: function) (ct: cert) (h: node) (r: run) : option (list (node * instruction)) :=
  let '(l, flags, order, k) := r in
  match l with
  | nil =>
      match f.(fn_code)!h with
      | Some i => if forallb (is_head ct (transfer k i)) (successors_instr i) then Some ((h, i) :: nil) else None
      | None => None
      end
  | _ :: _ =>
      match walk f.(fn_code) h l with
      | Some (li, e) =>
          if is_head ct (fold_left transfer li k) e then
            match prune k li flags with
            | Some li1 =>
                match reorder k li1 order with
                | Some li2 => place h l li2 e
                | None => None
                end
            | None => None
            end
          else None
      | None => None
      end
  end.

Fixpoint do_runs (f: function) (ct: cert) (l: list (node * run)) : option (list (node * instruction)) :=
  match l with
  | nil => Some nil
  | (h, r) :: l' =>
      match do_run f ct h r, do_runs f ct l' with
      | Some a, Some b => Some (a ++ b)
      | _, _ => None
      end
  end.

(** No node is placed twice. *)
Fixpoint norep (l: list (node * instruction)) (seen: PTree.t unit) : bool :=
  match l with
  | nil => true
  | (n, _) :: l' => match seen!n with Some _ => false | None => norep l' (PTree.set n tt seen) end
  end.

Definition scheduled (f: function) (ct: cert) : option function :=
  match do_runs f ct (PTree.elements ct) with
  | Some l =>
      if norep l (PTree.empty _) && is_head ct (PTree.empty _) f.(fn_entrypoint) then
        Some (mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize)
                         (PTree_Properties.of_list l) f.(fn_entrypoint))
      else None
  | None => None
  end.
