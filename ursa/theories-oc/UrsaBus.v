(** * Ursa Major: a bus that does not wait

    In [UrsaDevice.product] a read of a unit's status is answered when the
    unit is ready: the CPU waits.  A real bus answers at once, with BUSY
    while the unit runs, and the stub reads again.  Here is that bus
    ([nbproduct]).  Between two clock cycles of a unit, the CPU's reads of
    its status get BUSY any number of times.  A sequence of numbers says
    how many ([timing]); everything below holds for every sequence.

    [nb_fsim]: if a program simulates the source next to waiting units,
    and waits only in polling loops ([UrsaPoll.polling]), it also
    simulates the source next to this bus.

    A unit is BUSY from the write of the command on, not only once it has
    taken it ([vready]): with the status of the previous run, the stub
    would go on too early. *)

Require Import Coqlib Maps AST Integers Values Memory Globalenvs Events.
Require Import Op Registers RTL LanguageInterface Smallstep.
Require Import KIR RTLtoKIR HWStub UrsaDevice UrsaPoll.

Local Open Scope Z_scope.

(** ** Timing *)

Definition timing : Type := nat -> nat.

(** [o O] reads get BUSY before the next clock cycle. *)
Definition tnext (o: timing) : timing := fun n => o (S n).
Definition tless (o: timing) : timing := fun n => match n with O => Nat.pred (o O) | S _ => o n end.

Definition busy_reply : val := Vlong (Int64.repr st_busy).

Inductive vbusy (H: int -> option function) (se: Genv.symtbl) : vdev -> c_query -> c_reply -> Prop :=
  | vbusy_intro d b sg u i m f:
      Genv.find_symbol se (mmio_read_ident MK_i64) = Some b ->
      H u = Some f ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ vready (d u) ->
      vbusy H se d (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (cr busy_reply m).

(** ** The program next to the bus *)

Section NB.

Variable H: int -> option function.
Variable tick: symtbl -> vdev -> c_query -> vdev -> Prop.
Variable ans: symtbl -> vdev -> c_query -> c_reply -> vdev -> Prop.

Section PRODUCT.

Variable L: semantics li_c li_c.

Definition nbstate : Type := (state L * vdev * timing)%type.

Inductive nbstep (se: symtbl) : nbstate -> trace -> nbstate -> Prop :=
  | nbstep_internal s t s' d o:
      Step (L se) s t s' ->
      nbstep se (s, d, o) t (s', d, o)
  | nbstep_tick s q d d' o:
      at_external (L se) s q -> mmio_query se q ->
      o O = O -> tick se d q d' ->
      nbstep se (s, d, o) E0 (s, d', tnext o)
  | nbstep_busy s q r s' d o n:
      at_external (L se) s q -> mmio_query se q ->
      o O = S n -> vbusy H se d q r -> after_external (L se) s r s' ->
      nbstep se (s, d, o) E0 (s', d, tless o)
  | nbstep_mmio s q r s' d d' o:
      at_external (L se) s q -> mmio_query se q ->
      ans se d q r d' -> after_external (L se) s r s' ->
      nbstep se (s, d, o) E0 (s', d', o).

(** The timing [o] is that of the bus during the activation: it does not
    show at the interface. *)
Variable o: timing.

Definition nbproduct : semantics (li_dev li_c vdev) (li_dev li_c vdev) :=
  {| skel := skel L;
     state := nbstate;
     activate se :=
       {| genvtype := unit;
          step _ := nbstep se;
          valid_query (q: query (li_dev li_c vdev)) := valid_query (L se) (fst q);
          initial_state q (s: nbstate) := pinitial vdev L se q (fst s) /\ snd s = o;
          at_external (s: nbstate) q := pat_external vdev L se (fst s) q;
          after_external (s: nbstate) r (s': nbstate) := pafter_external vdev L se (fst s) r (fst s') /\ snd s' = snd s;
          final_state (s: nbstate) r := pfinal vdev L se (fst s) r;
          globalenv := tt |} |}.

End PRODUCT.

(** ** The registers that a pending call will overwrite do not matter *)

Definition eqx (dst: reg) (rs rs': regset) : Prop :=
  fst rs' = fst rs /\ forall r, r <> dst -> PTree.get r (snd rs') = PTree.get r (snd rs).

Inductive framex : stackframe -> stackframe -> Prop :=
  | framex_intro dst f sp pc rs rs':
      eqx dst rs rs' -> framex (Stackframe dst f sp pc rs) (Stackframe dst f sp pc rs').

Definition stackx := list_forall2 framex.

Inductive statex : RTL.state -> RTL.state -> Prop :=
  | statex_state stk stk' f sp pc rs m: stackx stk stk' -> statex (State stk f sp pc rs m) (State stk' f sp pc rs m)
  | statex_call stk stk' vf args m: stackx stk stk' -> statex (Callstate stk vf args m) (Callstate stk' vf args m)
  | statex_return stk stk' v m: stackx stk stk' -> statex (Returnstate stk v m) (Returnstate stk' v m).

Lemma eqx_refl dst rs: eqx dst rs rs.
Proof. split; auto. Qed.

Lemma eqx_set dst rs rs' v: eqx dst rs rs' -> rs' # dst <- v = rs # dst <- v.
Proof.
  intros [F E]. unfold Regmap.set, PMap.set. rewrite F. f_equal.
  apply PTree.extensionality. intros i. rewrite !PTree.gsspec. destruct (peq i dst); auto.
Qed.

(** One more turn of the loop. *)
Lemma eqx_turn dst r1 r2 v1 v2 v rs rs2:
  dst <> r1 -> dst <> r2 ->
  eqx dst ((rs # r1 <- v1) # r2 <- v2) rs2 ->
  eqx dst ((rs # r1 <- v1) # r2 <- v2) (((rs2 # dst <- v) # r1 <- v1) # r2 <- v2).
Proof.
  intros N1 N2 [F E]. cbn in F. split; [exact F|]. intros r N.
  cbn. rewrite !PTree.gsspec. destruct (peq r r2); auto. destruct (peq r r1); auto.
  destruct (peq r dst); [contradiction|]. rewrite (E r N). cbn.
  rewrite !PTree.gso by auto. auto.
Qed.

Section WITH_GE.

Variable ge: RTL.genv.

Lemma statex_step s1 t s1' s2:
  RTL.step ge s1 t s1' -> statex s1 s2 -> exists s2', RTL.step ge s2 t s2' /\ statex s1' s2'.
Proof.
  intros ST X. inv ST; inv X.
  all: try (eexists; split; [econstructor; eauto; fail | constructor; auto; fail]).
  - eexists; split. eapply exec_Icall; eauto. constructor. constructor; auto. constructor. apply eqx_refl.
  - match goal with S: stackx (_ :: _) _ |- _ => inv S end.
    match goal with F: framex _ _ |- _ => inv F end.
    match goal with E: eqx _ _ _ |- _ => pose proof (eqx_set _ _ _ vres E) as EQ end.
    eexists; split. apply exec_return. rewrite EQ. constructor; auto.
Qed.

Lemma statex_at s1 s2 q: RTL.at_external ge s1 q -> statex s1 s2 -> RTL.at_external ge s2 q.
Proof. intros A X. inv A. inv X. econstructor; eauto. Qed.

Lemma statex_after s1 r s1' s2:
  RTL.after_external s1 r s1' -> statex s1 s2 -> exists s2', RTL.after_external s2 r s2' /\ statex s1' s2'.
Proof. intros A X. inv A. inv X. eexists; split; [constructor | constructor; auto]. Qed.

Lemma statex_final s1 s2 r: RTL.final_state s1 r -> statex s1 s2 -> RTL.final_state s2 r.
Proof. intros A X. inv A. inv X. match goal with S: stackx nil _ |- _ => inv S end. constructor. Qed.

Lemma statex_refl s: statex s s.
Proof.
  assert (R: forall stk, stackx stk stk).
  { induction stk as [|[dst f sp pc rs] stk IH]; constructor; auto. constructor. apply eqx_refl. }
  destruct s; constructor; auto.
Qed.

End WITH_GE.

(** ** The polling loop runs *)

Section POLLRUN.

Variable tp: RTL.program.
Variable o0: timing.
Variable se: Genv.symtbl.
Notation ge := (Genv.globalenv se tp).
Notation NBL := (nbproduct (RTL.semantics tp) o0 se).

Lemma nb_rtl s t s' d o: RTL.step ge s t s' -> Step NBL (s, d, o) t (s', d, o).
Proof. intros. apply nbstep_internal. auto. Qed.

(** A BUSY answer, and the way back to the read. *)
Lemma poll_turn s1 s2 q d d' o n:
  polling ge s1 -> statex s1 s2 -> RTL.at_external ge s1 q -> mmio_query se q ->
  (forall r, cq_mem q = cr_mem r -> cr_retval r = busy_reply -> vbusy H se d q r) ->
  o O = S n -> tick se d q d' ->
  exists s2', Plus NBL (s2, d, o) E0 (s2', d, tless o) /\ statex s1 s2'.
Proof.
  intros P X AT MQ BUSY O _. pose proof (statex_at ge _ _ _ AT X) as AT2. inv P. inv AT. inv X.
  match goal with S: stackx (_ :: _) _ |- _ => inv S end. match goal with F: framex _ _ |- _ => inv F end.
  match goal with E: eqx _ _ ?r |- _ => rename E into EQ; rename r into rs2 end.
  eexists. split.
  - eapply plus_left.
    { eapply nbstep_busy; [exact AT2 | exact MQ | exact O | apply (BUSY (cr busy_reply m)); reflexivity | constructor]. }
    eapply star_step. apply nb_rtl. apply exec_return.
    eapply star_step. apply nb_rtl. eapply exec_Icond; [eassumption | cbn [map]; rewrite Regmap.gss; reflexivity | reflexivity].
    change (Int64.eq (Int64.repr st_busy) (Int64.repr st_done)) with false. cbv iota.
    eapply star_step. apply nb_rtl. eapply exec_Icond; [eassumption | cbn [map]; rewrite Regmap.gss; reflexivity | reflexivity].
    change (Int64.eq (Int64.repr st_busy) (Int64.repr st_upcall)) with false. cbv iota.
    eapply star_step. apply nb_rtl. eapply exec_Inop; eassumption.
    eapply star_step. apply nb_rtl. eapply exec_Iop; [eassumption | reflexivity].
    eapply star_step. apply nb_rtl. eapply exec_Iop; [eassumption | reflexivity].
    eapply star_step. apply nb_rtl. eapply exec_Icall with (fd := External ef); [eassumption | assumption | cbn [funsig]; assumption].
    apply star_refl.
    all: reflexivity.
  - cbn [map ros_address]. rewrite Regmap.gss, Regmap.gso, Regmap.gss by auto.
    constructor. constructor; auto. constructor. apply eqx_turn; auto.
Qed.

(** The reads that get BUSY, then the clock cycle. *)
Lemma poll_ticks s1 q d d': forall n o s2,
  polling ge s1 -> statex s1 s2 -> RTL.at_external ge s1 q -> mmio_query se q ->
  (forall r, cq_mem q = cr_mem r -> cr_retval r = busy_reply -> vbusy H se d q r) ->
  o O = n -> tick se d q d' ->
  exists s2' o', Plus NBL (s2, d, o) E0 (s2', d', o') /\ statex s1 s2'.
Proof.
  induction n; intros o s2 P X AT MQ BUSY O T.
  - exists s2, (tnext o). split; auto. apply plus_one. eapply nbstep_tick; eauto. eapply statex_at; eauto.
  - destruct (poll_turn s1 s2 q d d' o n P X AT MQ BUSY O T) as (s3 & P3 & X3).
    destruct (IHn (tless o) s3 P X3 AT MQ BUSY) as (s4 & o4 & P4 & X4); auto.
    { cbn. rewrite O. auto. }
    exists s4, o4. split; auto. eapply plus_trans; eauto.
Qed.

End POLLRUN.

(** ** The simulation *)

Section FSIM.

Variable tp: RTL.program.
Hypothesis tick_busy: forall se d q d' r,
  tick se d q d' -> cq_vf q = Genv.symbol_address se (mmio_read_ident MK_i64) Ptrofs.zero ->
  cq_mem q = cr_mem r -> cr_retval r = busy_reply -> vbusy H se d q r.

Notation GP := (gproduct vdev tick ans (RTL.semantics tp) (fun se s => polling (Genv.globalenv se tp) s)).

Lemma nb_step o0 se s d t s' d' s2 o:
  Step (GP se) (s, d) t (s', d') -> statex s s2 ->
  exists s2' o', Plus (nbproduct (RTL.semantics tp) o0 se) (s2, d, o) t (s2', d', o') /\ statex s' s2'.
Proof.
  intros ST X. inv ST.
  - match goal with ST: Step _ s t s' |- _ => destruct (statex_step _ _ _ _ _ ST X) as (s2' & ST2 & X2) end.
    exists s2', o. split; auto. apply plus_one. apply nbstep_internal. auto.
  - eapply poll_ticks; eauto. intros r MM RV. eapply tick_busy; eauto.
    match goal with P: polling _ _ |- _ => inv P end.
    match goal with A: at_external _ _ _ |- _ => inv A end. reflexivity.
  - match goal with A: after_external _ s ?r s' |- _ => destruct (statex_after _ _ _ _ A X) as (s2' & A2 & X2) end.
    exists s2', o. split; auto. apply plus_one. eapply nbstep_mmio; eauto. eapply statex_at; eauto.
Qed.

Lemma nb_star o0 se p1 t p2: Star (GP se) p1 t p2 -> forall s2 o, statex (fst p1) s2 ->
  exists s2' o', Star (nbproduct (RTL.semantics tp) o0 se) (s2, snd p1, o) t (s2', snd p2, o') /\ statex (fst p2) s2'.
Proof.
  induction 1 as [|p1 t1 p2 t2 p3 t H1 H2 IH E]; intros s2 o X.
  - exists s2, o. split; auto. apply star_refl.
  - destruct p1 as [s d], p2 as [s' d']. destruct (nb_step o0 se _ _ _ _ _ _ o H1 X) as (s3 & o3 & P3 & X3).
    destruct (IH s3 o3 X3) as (s4 & o4 & P4 & X4). exists s4, o4. split; auto.
    eapply star_trans; [apply plus_star; exact P3 | exact P4 | exact E].
Qed.

Lemma nb_plus o0 se p1 t p2 s2 o: Plus (GP se) p1 t p2 -> statex (fst p1) s2 ->
  exists s2' o', Plus (nbproduct (RTL.semantics tp) o0 se) (s2, snd p1, o) t (s2', snd p2, o') /\ statex (fst p2) s2'.
Proof.
  intros P X. inversion P as [a t1 b t2 c t3 H1 H2 E]; subst. destruct p1 as [s d], b as [s' d'].
  destruct (nb_step o0 se _ _ _ _ _ _ o H1 X) as (s3 & o3 & P3 & X3).
  destruct (nb_star o0 se _ _ _ H2 s3 o3 X3) as (s4 & o4 & P4 & X4). exists s4, o4. split; auto.
  eapply plus_star_trans; eauto.
Qed.

Theorem nb_fsim {liA1 liA2} (ccA: callconv liA1 (li_dev li_c vdev)) (ccB: callconv liA2 (li_dev li_c vdev)) S o0:
  forward_simulation ccA ccB S GP ->
  forward_simulation ccA ccB S (nbproduct (RTL.semantics tp) o0).
Proof.
  intros [FS]. constructor. destruct FS as [ind ord ms SK LTS WF].
  eapply Forward_simulation with (fsim_order := ord)
    (fsim_match_states := fun se1 se2 w i s1 (s3: state (nbproduct (RTL.semantics tp) o0)) =>
       exists s2, ms se1 se2 w i s1 (s2, snd (fst s3)) /\ statex s2 (fst (fst s3))); auto.
  intros se1 se2 w SE V. destruct (LTS se1 se2 w SE V) as [A B C D E]. constructor.
  - exact A.
  - intros q1 q2 s1 MQ I1. destruct (B q1 q2 s1 MQ I1) as (i & [s2 d] & I2 & M).
    exists i, (s2, d, o0). split; [split; [exact I2 | reflexivity]|]. exists s2. split; [exact M | apply statex_refl].
  - intros i s1 [[s3 d] o] r1 (s2 & M & X) F1. cbn [fst snd] in *.
    destruct (C i s1 (s2, d) r1 M F1) as (r2 & F2 & MR). exists r2. split; auto.
    inv F2. cbn. constructor. eapply statex_final; eauto.
  - intros i s1 [[s3 d] o] q1 (s2 & M & X) AT1. cbn [fst snd] in *.
    destruct (D i s1 (s2, d) q1 M AT1) as (wa & q2 & AT2 & MQ & MS & CONT).
    exists wa, q2. split; [|split; [exact MQ | split; [exact MS|]]].
    { inv AT2. cbn. constructor; auto. eapply statex_at; eauto. }
    intros r1 r2 s1' MR AF1. destruct (CONT r1 r2 s1' MR AF1) as (i' & [s2' d'] & AF2 & M').
    inv AF2. match goal with A: after_external _ s2 _ s2' |- _ => destruct (statex_after _ _ _ _ A X) as (s3' & AF3 & X') end.
    exists i', (s3', d', o). split; [split; [cbn; constructor; exact AF3 | reflexivity]|].
    exists s2'. split; auto.
  - intros s1 t s1' ST i [[s3 d] o] (s2 & M & X). cbn [fst snd] in *.
    destruct (E s1 t s1' ST i (s2, d) M) as (i' & [s2' d'] & [P | [P O]] & M').
    + destruct (nb_plus o0 se2 _ _ _ s3 o P X) as (s4 & o4 & P4 & X4).
      exists i', (s4, d', o4). split; [left; exact P4|]. exists s2'. auto.
    + destruct (nb_star o0 se2 _ _ _ P s3 o X) as (s4 & o4 & P4 & X4).
      exists i', (s4, d', o4). split; [right; split; [exact P4 | exact O]|]. exists s2'. auto.
Qed.

End FSIM.
End NB.
