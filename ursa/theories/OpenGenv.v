(** * Global environments built from a symbol table (CompCertO style)

    In CompCertO an open component is activated with a symbol table [se]
    shared by all components, and its global environment maps the
    symbols of its own definitions to the blocks that [se] assigns them.
    CompCert master builds global environments only from a whole program
    ([Genv.globalenv]); this file builds [genv_of se p] from a symbol
    table and a program, and proves the properties used by the open
    semantics of RTL (RTLopen.v). *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Values.
Require Import Globalenvs.
Require Import Linking.
Require Import LanguageInterface.

Section GENV.

Context {F V: Type}.

(** Symbols: the identifiers defined by the program, at the block
    given by the symbol table. *)

Definition symb_of (se: symtbl) (p: AST.program F V) : PTree.t block :=
  PTree.map_filter1 (fun x => x)
    (PTree.map (fun id (_: globdef F V) => Senv.find_symbol se id) (prog_defmap p)).

Lemma symb_of_spec se p id:
  (symb_of se p) ! id =
  match (prog_defmap p) ! id with Some _ => Senv.find_symbol se id | None => None end.
Proof.
  unfold symb_of. rewrite PTree.gmap_filter1, PTree.gmap.
  destruct ((prog_defmap p) ! id); reflexivity.
Qed.

(** Definitions, indexed by block. *)

Definition add_def (se: symtbl) (acc: PTree.t (globdef F V)) (idg: ident * globdef F V) :=
  match Senv.find_symbol se (fst idg) with
  | Some b => PTree.set b (snd idg) acc
  | None => acc
  end.

Definition defs_of (se: symtbl) (p: AST.program F V) : PTree.t (globdef F V) :=
  List.fold_left (add_def se) (PTree.elements (prog_defmap p)) (PTree.empty _).

Lemma fold_add_def_spec se:
  forall l acc b g,
  list_norepet (List.map fst l) ->
  (List.fold_left (add_def se) l acc) ! b = Some g <->
  (exists id, In (id, g) l /\ Senv.find_symbol se id = Some b) \/
  (acc ! b = Some g /\ forall id g', In (id, g') l -> Senv.find_symbol se id <> Some b).
Proof.
  induction l as [|[id g0] l IH]; intros acc b g NR; cbn.
  - split; intros H. right; split; auto. destruct H as [(id & [] & _) | [H _]]; auto.
  - inv NR. rewrite IH by auto. unfold add_def; cbn.
    destruct (Senv.find_symbol se id) as [b0|] eqn:FS.
    + rewrite PTree.gsspec. destruct (peq b b0).
      * subst b0. split.
        -- intros [(id' & IN & FS') | [EQ NOT]].
           ++ left. exists id'; auto.
           ++ inv EQ. left. exists id; auto.
        -- intros [(id' & [EQ | IN] & FS') | [EQ NOT]].
           ++ inv EQ. right. split; auto. intros i2 g2 IN2 FS2.
              assert (i2 = id') by (eapply Senv.find_symbol_injective; eauto). subst i2.
              elim H1. change id' with (fst (id', g2)). apply in_map; auto.
           ++ left. exists id'; auto.
           ++ elim (NOT id g0); auto.
      * split.
        -- intros [(id' & IN & FS') | [EQ NOT]].
           ++ left. exists id'; auto.
           ++ right. split; auto. intros id' g' [E | IN] FS'.
              ** inv E. congruence.
              ** eapply NOT; eauto.
        -- intros [(id' & [E | IN] & FS') | [EQ NOT]].
           ++ inv E. congruence.
           ++ left. exists id'; auto.
           ++ right. split; auto. intros i2 g2 IN2. apply NOT with g2; auto.
    + split.
      * intros [(id' & IN & FS') | [EQ NOT]].
        -- left. exists id'; auto.
        -- right. split; auto. intros id' g' [E | IN] FS'.
           ++ inv E. congruence.
           ++ eapply NOT; eauto.
      * intros [(id' & [E | IN] & FS') | [EQ NOT]].
        -- inv E. congruence.
        -- left. exists id'; auto.
        -- right. split; auto. intros i2 g2 IN2. apply NOT with g2; auto.
Qed.

Lemma defs_of_spec se p b g:
  (defs_of se p) ! b = Some g <->
  exists id, (prog_defmap p) ! id = Some g /\ Senv.find_symbol se id = Some b.
Proof.
  unfold defs_of. rewrite fold_add_def_spec by apply PTree.elements_keys_norepet.
  rewrite PTree.gempty. split.
  - intros [(id & IN & FS) | [E _]]; [|discriminate].
    exists id. split; auto. apply PTree.elements_complete; auto.
  - intros (id & DM & FS). left. exists id. split; auto. apply PTree.elements_correct; auto.
Qed.

Program Definition genv_of (se: symtbl) (p: AST.program F V) : Genv.t F V :=
  {| Genv.genv_public := prog_public p;
     Genv.genv_symb := symb_of se p;
     Genv.genv_defs := defs_of se p;
     Genv.genv_next := Senv.nextblock se |}.
Next Obligation.
  rewrite symb_of_spec in H. destruct ((prog_defmap p) ! id); try discriminate.
  eapply Senv.find_symbol_below; eauto.
Qed.
Next Obligation.
  apply defs_of_spec in H. destruct H as (id & _ & FS).
  eapply Senv.find_symbol_below; eauto.
Qed.
Next Obligation.
  rewrite symb_of_spec in H, H0.
  destruct ((prog_defmap p) ! id1), ((prog_defmap p) ! id2); try discriminate.
  eapply Senv.find_symbol_injective; eauto.
Qed.

Lemma genv_of_find_symbol se p id:
  Genv.find_symbol (genv_of se p) id =
  match (prog_defmap p) ! id with Some _ => Senv.find_symbol se id | None => None end.
Proof.
  unfold Genv.find_symbol; cbn. apply symb_of_spec.
Qed.

Lemma genv_of_find_def se p b g:
  Genv.find_def (genv_of se p) b = Some g <->
  exists id, (prog_defmap p) ! id = Some g /\ Senv.find_symbol se id = Some b.
Proof.
  unfold Genv.find_def; cbn. apply defs_of_spec.
Qed.

End GENV.

(** ** Two programs with the same identifiers *)

(** [Genv.find_funct_ptr] and [Genv.find_funct] on [genv_of] of two
    programs whose definitions are related identifier by identifier. *)

Section MATCH.

Context {F1 V1 F2 V2: Type} (R: globdef F1 V1 -> globdef F2 V2 -> Prop).
Context (p1: AST.program F1 V1) (p2: AST.program F2 V2).
Hypothesis DEFMAP: forall id, option_rel R ((prog_defmap p1) ! id) ((prog_defmap p2) ! id).
Context (se: symtbl).

Lemma genv_of_match_symbol id:
  Genv.find_symbol (genv_of se p2) id = Genv.find_symbol (genv_of se p1) id.
Proof.
  rewrite !genv_of_find_symbol. specialize (DEFMAP id). inv DEFMAP; auto.
Qed.

Lemma genv_of_match_def b:
  option_rel R (Genv.find_def (genv_of se p1) b) (Genv.find_def (genv_of se p2) b).
Proof.
  destruct (Genv.find_def (genv_of se p1) b) as [g1|] eqn:D1.
  - apply genv_of_find_def in D1. destruct D1 as (id & DM1 & FS).
    specialize (DEFMAP id). rewrite DM1 in DEFMAP. inv DEFMAP.
    assert (Genv.find_def (genv_of se p2) b = Some y).
    { apply genv_of_find_def. exists id; auto. }
    rewrite H. constructor; auto.
  - destruct (Genv.find_def (genv_of se p2) b) as [g2|] eqn:D2; [|constructor].
    apply genv_of_find_def in D2. destruct D2 as (id & DM2 & FS).
    specialize (DEFMAP id). rewrite DM2 in DEFMAP. inv DEFMAP.
    assert (Genv.find_def (genv_of se p1) b = Some x).
    { apply genv_of_find_def. exists id; auto. }
    congruence.
Qed.

Lemma genv_of_match_public id:
  Genv.public_symbol (genv_of se p2) id = Genv.public_symbol (genv_of se p1) id ->
  True.
Proof. auto. Qed.

End MATCH.
