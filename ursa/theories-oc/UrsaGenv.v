(** * Global environments of two programs over the same symbol table

    In CompCertO a component's global environment is
    [Genv.globalenv se p]: the symbol table [se] is shared by all
    components, and [p] only supplies the definitions.  These lemmas are
    the shapes the Ursa Major proofs use. *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Globalenvs.

Notation genv_of := Genv.globalenv.

Lemma genv_of_find_symbol {F V} se (p: AST.program F V) id:
  Genv.find_symbol (genv_of se p) id = Genv.find_symbol se id.
Proof. reflexivity. Qed.

Lemma genv_of_find_def {F V} se (p: AST.program F V) b g:
  Genv.find_def (genv_of se p) b = Some g <->
  exists id, (prog_defmap p) ! id = Some g /\ Genv.find_symbol se id = Some b.
Proof.
  rewrite Genv.find_def_spec. split.
  - destruct (Genv.invert_symbol se b) as [id|] eqn:INV; [|discriminate].
    intros. exists id. split; auto. apply Genv.invert_find_symbol; auto.
  - intros (id & DM & FS). erewrite Genv.find_invert_symbol by exact FS. auto.
Qed.

Section MATCH.

Context {F1 V1 F2 V2: Type} (R: globdef F1 V1 -> globdef F2 V2 -> Prop).
Context (p1: AST.program F1 V1) (p2: AST.program F2 V2).
Hypothesis DEFMAP: forall id, option_rel R ((prog_defmap p1) ! id) ((prog_defmap p2) ! id).
Context (se: Genv.symtbl).

Lemma genv_of_match_symbol id:
  Genv.find_symbol (genv_of se p2) id = Genv.find_symbol (genv_of se p1) id.
Proof. reflexivity. Qed.

Lemma genv_of_match_def b:
  option_rel R (Genv.find_def (genv_of se p1) b) (Genv.find_def (genv_of se p2) b).
Proof.
  rewrite !Genv.find_def_spec.
  destruct (Genv.invert_symbol se b) as [id|]; [apply DEFMAP | constructor].
Qed.

End MATCH.
