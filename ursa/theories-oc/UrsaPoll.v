(** * Ursa Major: where the CPU waits for a unit

    In [UrsaDevice.product] a unit's clock ticks while the CPU waits for
    the answer to a read of its status register.  The compiled programs
    only wait there in the polling loop of a stub, which reads the status
    again while the unit is busy.  [gproduct] is the product that ticks
    only at states [G]; with [polling] for [G], the split's simulation
    says that the program waits in such a loop.  [UrsaBus] uses it to
    replace the waiting read by one that answers BUSY. *)

Require Import Coqlib Maps AST Integers Values Memory Globalenvs Events.
Require Import Op Registers RTL LanguageInterface Smallstep.
Require Import KIR RTLtoKIR HWStub UrsaDevice.

(** ** The product with guarded clock ticks *)

Section GUARDED.

Context {liB: language_interface}.
Context (DS: Type)
        (dev_tick: symtbl -> DS -> c_query -> DS -> Prop)
        (dev_answer: symtbl -> DS -> c_query -> c_reply -> DS -> Prop).
Context (L: semantics li_c liB).
Variable G: symtbl -> state L -> Prop.

Inductive gpstep (se: symtbl) : pstate DS L -> trace -> pstate DS L -> Prop :=
  | gpstep_internal s t s' ds:
      Step (L se) s t s' ->
      gpstep se (s, ds) t (s', ds)
  | gpstep_tick s q ds ds':
      at_external (L se) s q ->
      mmio_query se q ->
      dev_tick se ds q ds' ->
      G se s ->
      gpstep se (s, ds) E0 (s, ds')
  | gpstep_mmio s q r s' ds ds':
      at_external (L se) s q ->
      mmio_query se q ->
      dev_answer se ds q r ds' ->
      after_external (L se) s r s' ->
      gpstep se (s, ds) E0 (s', ds').

Definition gproduct : semantics (li_dev li_c DS) (li_dev liB DS) :=
  {| skel := skel L;
     state := pstate DS L;
     activate se :=
       {| genvtype := unit;
          step _ := gpstep se;
          valid_query (q: query (li_dev liB DS)) := valid_query (L se) (fst q);
          initial_state := pinitial DS L se;
          at_external := pat_external DS L se;
          after_external := pafter_external DS L se;
          final_state := pfinal DS L se;
          globalenv := tt |} |}.

Lemma gpstep_pstep se s t s': gpstep se s t s' -> pstep DS dev_tick dev_answer L se s t s'.
Proof. intros ST. inv ST; [eapply pstep_internal | eapply pstep_tick | eapply pstep_mmio]; eauto. Qed.

Lemma gproduct_star se s t s': Star (gproduct se) s t s' -> Star (product DS dev_tick dev_answer L se) s t s'.
Proof.
  induction 1; [apply star_refl|]. eapply star_step; eauto. cbn. apply gpstep_pstep; auto.
Qed.

Lemma gproduct_plus se s t s': Plus (gproduct se) s t s' -> Plus (product DS dev_tick dev_answer L se) s t s'.
Proof.
  intros P. inversion P as [s1 t1 s2 t2 s3 t3 H1 H2 E]; subst.
  eapply plus_left; [cbn; apply gpstep_pstep; exact H1 | apply gproduct_star; exact H2 | reflexivity].
Qed.

(** The guard can be forgotten. *)
Lemma gproduct_weaken {liA1 liA2} (ccA: callconv liA1 (li_dev li_c DS)) (ccB: callconv liA2 (li_dev liB DS)) S:
  forward_simulation ccA ccB S gproduct ->
  forward_simulation ccA ccB S (product DS dev_tick dev_answer L).
Proof.
  intros [FS]. constructor. destruct FS as [ind ord ms SK LTS WF].
  eapply Forward_simulation with (fsim_order := ord) (fsim_match_states := (ms: symtbl -> symtbl -> ccworld ccB -> ind -> state S -> state (product DS dev_tick dev_answer L) -> Prop)); auto.
  intros se1 se2 w SE V. destruct (LTS se1 se2 w SE V) as [A B C D E]. constructor; auto.
  intros s1 t s1' ST i s2 M. destruct (E s1 t s1' ST i s2 M) as (i' & s2' & [P | [P O]] & M').
  - exists i', s2'. split; auto. left. apply gproduct_plus; auto.
  - exists i', s2'. split; auto. right. split; auto. apply gproduct_star; auto.
Qed.

End GUARDED.

(** ** The polling loop of a stub *)

(** [s] is the call that reads the status register at the head of a loop
    that reads it again unless the status is DONE or UPCALL. *)
Inductive polling (ge: RTL.genv) : RTL.state -> Prop :=
  | polling_intro stk f sp rs dst r1 r2 i1 i2 n0 n1 n2 nd nu loop a b m ef:
      f.(fn_code)!nd = Some (Icond (Ccompluimm Ceq (Int64.repr st_done)) (dst :: nil) a nu) ->
      f.(fn_code)!nu = Some (Icond (Ccompluimm Ceq (Int64.repr st_upcall)) (dst :: nil) b loop) ->
      f.(fn_code)!loop = Some (Inop n0) ->
      f.(fn_code)!n0 = Some (Iop (Ointconst i1) nil r1 n1) ->
      f.(fn_code)!n1 = Some (Iop (Ointconst i2) nil r2 n2) ->
      f.(fn_code)!n2 = Some (Icall (mmio_read_sig MK_i64) (inr (mmio_read_ident MK_i64)) (r1 :: r2 :: nil) dst nd) ->
      r1 <> r2 -> dst <> r1 -> dst <> r2 ->
      Genv.find_funct ge (Genv.symbol_address ge (mmio_read_ident MK_i64) Ptrofs.zero) = Some (External ef) ->
      ef_sig ef = mmio_read_sig MK_i64 ->
      polling ge
        (Callstate (Stackframe dst f sp nd ((rs # r1 <- (Vint i1)) # r2 <- (Vint i2)) :: stk)
                   (Genv.symbol_address ge (mmio_read_ident MK_i64) Ptrofs.zero)
                   (Vint i1 :: Vint i2 :: nil) m).

(** The value-level units next to a program that waits in polling loops. *)
Definition vproduct_tp (H: int -> option function) (tp: RTL.program) :=
  gproduct vdev (vtick_q H) (vanswer_t H) (RTL.semantics tp)
           (fun se s => polling (Genv.globalenv se tp) s).
