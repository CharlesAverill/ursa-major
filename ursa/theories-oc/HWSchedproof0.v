(** * Correctness of scheduling ([HWSchedCheck]), within a run

    A run is a function on the registers and the memory ([estep],
    [exec]).  First its definition, and the facts about addresses. *)

Require Import Coqlib Maps AST Integers Values Memory Memdata Globalenvs.
Require Import Op Registers RTL.
Require Import HWSchedCheck HWMemComm.

Local Open Scope Z_scope.

Section RUN.

Variable ge: Genv.symtbl.
Variable sp: val.

Definition rstate : Type := (regset * mem)%type.

Definition estep (i: instruction) (s: rstate) : option rstate :=
  let (rs, m) := s in
  match i with
  | Inop _ => Some (rs, m)
  | Iop op args res _ =>
      match eval_operation ge sp op rs##args m with
      | Some v => Some (rs#res <- v, m)
      | None => None
      end
  | Iload ch a args dst _ =>
      match eval_addressing ge sp a rs##args with
      | Some va => match Mem.loadv ch m va with
                   | Some v => Some (rs#dst <- v, m)
                   | None => None
                   end
      | None => None
      end
  | Istore ch a args src _ =>
      match eval_addressing ge sp a rs##args with
      | Some va => match Mem.storev ch m va rs#src with
                   | Some m' => Some (rs, m')
                   | None => None
                   end
      | None => None
      end
  | _ => None
  end.

Fixpoint exec (l: list instruction) (s: rstate) : option rstate :=
  match l with
  | nil => Some s
  | i :: l' => match estep i s with Some s' => exec l' s' | None => None end
  end.

Lemma exec_app l1 l2 s:
  exec (l1 ++ l2) s = match exec l1 s with Some s' => exec l2 s' | None => None end.
Proof.
  revert s. induction l1 as [|i l IH]; intros s; cbn; auto. destruct (estep i s); auto.
Qed.

(** ** Address facts *)

Definition pblock (b: pbase) (blk: block) : Prop :=
  match b with
  | Psym id => Genv.find_symbol ge id = Some blk
  | Pstk => exists o, sp = Vptr blk o
  end.

Definition pval (b: pbase) (o: Z) : val :=
  match b with
  | Psym id => Genv.symbol_address ge id (Ptrofs.repr o)
  | Pstk => Val.offset_ptr sp (Ptrofs.repr o)
  end.

Definition pok (p: fact) (v: val) : Prop :=
  match p with
  | (b, Some o) => v = pval b o
  | (b, None) => v = Vundef \/ exists blk o, v = Vptr blk o /\ pblock b blk
  end.

Definition holds (k: facts) (rs: regset) : Prop := forall r p, k!r = Some p -> pok p rs#r.

Lemma pval_cases b o: pval b o = Vundef \/ exists blk o', pval b o = Vptr blk o' /\ pblock b blk.
Proof.
  destruct b; cbn.
  - unfold Genv.symbol_address. destruct (Genv.find_symbol ge id) eqn:F; eauto.
  - destruct sp eqn:E; cbn; eauto. right. eauto.
Qed.

Lemma pok_none b o v: pok (b, o) v -> pok (b, None) v.
Proof. destruct o; auto. cbn. intros ->. apply pval_cases. Qed.

Lemma pok_block b o blk x: pok (b, o) (Vptr blk x) -> pblock b blk.
Proof. intros P. apply pok_none in P. destruct P as [|(? & ? & E & B)]; [discriminate|]. inv E; auto. Qed.

Lemma ofs_add x o n:
  Ptrofs.add (Ptrofs.add x (Ptrofs.repr o)) (Ptrofs.of_int64 (Int64.repr n)) = Ptrofs.add x (Ptrofs.repr (o + n)).
Proof.
  rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.of_int64.
  apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add.
  - apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
  - apply Ptrofs.eqm_trans with (Int64.unsigned (Int64.repr n)).
    apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
    change (Int64.eqm (Int64.unsigned (Int64.repr n)) n). apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma pval_add b o n: Val.addl (pval b o) (Vlong (Int64.repr n)) = pval b (o + n).
Proof.
  destruct b; cbn.
  - unfold Genv.symbol_address. destruct (Genv.find_symbol ge id); auto. cbn.
    change Archi.ptr64 with true. cbn. f_equal.
    rewrite <- (Ptrofs.add_zero_l (Ptrofs.repr o)), ofs_add, Ptrofs.add_zero_l. auto.
  - destruct sp; auto. cbn. change Archi.ptr64 with true. cbn. f_equal. apply ofs_add.
Qed.

Lemma pok_addl b v v2: pok (b, None) v -> pok (b, None) (Val.addl v v2).
Proof.
  intros [->|(blk & o & -> & B)]; cbn; auto. change Archi.ptr64 with true. cbn.
  destruct v2; auto. right; eauto.
Qed.

End RUN.
