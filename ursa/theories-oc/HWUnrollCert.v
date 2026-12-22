(** Ursa Major: the certificates of loop unrolling ([HWUnroll]): the
    unrolled code that a certificate describes, and its check.  Apart
    from the oracle, so that the oracle can use them. *)

Require Import Coqlib Maps Errors AST Registers RTL.
Require Import HWKnown.

(** A node of the unrolled function: the node it copies, its successors
    (one per successor of the copied instruction, or the only one taken
    for a decided test), and the constants known before it. *)
Definition cnode : Type := (node * list node * known)%type.
Definition cert : Type := PTree.t cnode.

Definition build (f: function) (c: cnode) : option instruction :=
  let '(pc, ss, k) := c in
  match f.(fn_code)!pc, ss with
  | Some (Inop _), s :: nil => Some (Inop s)
  | Some (Iop op args res _), s :: nil => Some (Iop op args res s)
  | Some (Iload ch a args dst _), s :: nil => Some (Iload ch a args dst s)
  | Some (Istore ch a args src _), s :: nil => Some (Istore ch a args src s)
  | Some (Icall sg ros args res _), s :: nil => Some (Icall sg ros args res s)
  | Some (Itailcall sg ros args), nil => Some (Itailcall sg ros args)
  | Some (Ibuiltin ef args res _), s :: nil => Some (Ibuiltin ef args res s)
  | Some (Icond c args _ _), s1 :: s2 :: nil => Some (Icond c args s1 s2)
  | Some (Icond c args _ _), s :: nil => Some (Inop s)
  | Some (Ijumptable r _), tbl => Some (Ijumptable r tbl)
  | Some (Ireturn or), nil => Some (Ireturn or)
  | _, _ => None
  end.

(** The node [s'] copies [s], and claims only constants of [k]. *)
Definition edge (ct: cert) (k: known) (s s': node) : bool :=
  match ct!s' with
  | Some (s0, _, k') => Pos.eqb s0 s && weaker k' k
  | None => false
  end.

Fixpoint edges (ct: cert) (k: known) (ss ss': list node) : bool :=
  match ss, ss' with
  | nil, nil => true
  | s :: l, s' :: l' => edge ct k s s' && edges ct k l l'
  | _, _ => false
  end.

Definition check_node (f: function) (ct: cert) (c: cnode) : bool :=
  let '(pc, ss, k) := c in
  match f.(fn_code)!pc with
  | None => false
  | Some i =>
      let k1 := transfer k i in
      match i, ss with
      | Icond c args s1 s2, s' :: nil =>
          match decide k c args with
          | Some b => edge ct k (if b then s1 else s2) s'
          | None => false
          end
      | _, _ => edges ct k1 (successors_instr i) ss
      end
  end.

Definition check (f: function) (ct: cert) (entry: node) : bool :=
  PTree_Properties.for_all ct (fun _ c => check_node f ct c) &&
  match ct!entry with
  | Some (e, _, k) => Pos.eqb e f.(fn_entrypoint) && weaker k (PTree.empty _)
  | None => false
  end.

Definition unrolled (f: function) (ct: cert) (entry: node) : function :=
  mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize) (PTree.map_filter1 (build f) ct) entry.
