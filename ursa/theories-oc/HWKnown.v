(** Ursa Major: constants known at the nodes of an RTL function, for the
    validator of loop unrolling ([HWUnroll]).

    [cop] and [ccond] evaluate the integer operations and conditions on
    constants, without a global environment, stack pointer or memory;
    [HWUnrollproof] shows that they agree with RTL's evaluation. *)

Require Import Coqlib Maps AST Integers Values Op Registers RTL.
Require Export HWArch.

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
