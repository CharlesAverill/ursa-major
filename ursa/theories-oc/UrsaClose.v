(** * Ursa Major: closing an open simulation

    The compiler's theorems are about open components.  Here a component
    is run as a whole program: it is started on its [main] in the initial
    memory, and its outgoing calls to library functions are performed by
    an environment, with CompCert's semantics of external functions
    ([external_call]), so that they are events of the trace.

    An open simulation closes ([close_forward]) if its convention lets the
    environment act on both sides ([ecompat]) and relates the initial
    calls and the final results ([icompat]).  Both hold of a composite
    convention if they hold of its parts. *)

Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig.
Require Import ClosedSmallstep.

(** ** Closed systems *)

Definition env_sem (li: language_interface) : Type :=
  Genv.symtbl -> query li -> trace -> reply li -> Prop.

Section CLOSE.

Context {li: language_interface}.
Variable L: Smallstep.semantics li li.
Variable env: env_sem li.
Variable start: query li -> Prop.          (* the initial call *)
Variable finish: reply li -> int -> Prop.  (* its results that are exit codes *)
Variable se: Genv.symtbl.

Inductive cstep (ge: unit) : Smallstep.state L -> trace -> Smallstep.state L -> Prop :=
  | cstep_prog s t s': Step (L se) s t s' -> cstep ge s t s'
  | cstep_env s q t r s':
      Smallstep.at_external (L se) s q -> env se q t r -> Smallstep.after_external (L se) s r s' ->
      cstep ge s t s'.

Definition closed : Closed.semantics :=
  {| Closed.state := Smallstep.state L;
     Closed.genvtype := unit;
     Closed.step := cstep;
     Closed.initial_state s := exists q, start q /\ Smallstep.initial_state (L se) q s;
     Closed.final_state s i := exists r, finish r i /\ Smallstep.final_state (L se) s r;
     Closed.globalenv := tt;
     Closed.symbolenv := se |}.

Lemma closed_star s t s': Star (L se) s t s' -> star cstep tt s t s'.
Proof.
  induction 1; [apply star_refl|]. eapply star_step; [apply cstep_prog; eassumption | eassumption | assumption].
Qed.

Lemma closed_plus s t s': Plus (L se) s t s' -> plus cstep tt s t s'.
Proof. intros P. inv P. eapply plus_left; [apply cstep_prog; eassumption | apply closed_star; eassumption | reflexivity]. Qed.

(** What makes a closed system receptive, or deterministic. *)
Hypothesis env_receptive: forall q t1 r1 t2,
  env se q t1 r1 -> match_traces se t1 t2 -> exists r2, env se q t2 r2.
Hypothesis env_length: forall q t r, env se q t r -> (length t <= 1)%nat.

Lemma closed_receptive:
  lts_receptive (L se) se ->
  (forall s q r, Smallstep.at_external (L se) s q -> exists s', Smallstep.after_external (L se) s r s') ->
  Closed.receptive closed.
Proof.
  intros [R1 R2] AFT. constructor; cbn.
  - intros s t1 s1 t2 ST M. inv ST.
    + destruct (R1 _ _ _ _ H M) as (s2 & S2). exists s2. apply cstep_prog; auto.
    + destruct (env_receptive _ _ _ _ H0 M) as (r2 & E2).
      destruct (AFT _ _ r2 H) as (s2 & A2). exists s2. eapply cstep_env; eauto.
  - intros s t s' ST. inv ST; [eapply R2; eassumption | eapply env_length; eassumption].
Qed.

Hypothesis env_determ: forall q t1 r1 t2 r2,
  env se q t1 r1 -> env se q t2 r2 -> match_traces se t1 t2 /\ (t1 = t2 -> r1 = r2).
Hypothesis start_det: forall q1 q2, start q1 -> start q2 -> q1 = q2.
Hypothesis finish_det: forall r i1 i2, finish r i1 -> finish r i2 -> i1 = i2.

Lemma closed_determinate: lts_determinate (L se) se -> Closed.determinate closed.
Proof.
  intros [D1 D2 D3 D4 D5 D6 D7 D8 D9].
  constructor; cbn.
  - intros s t1 s1 t2 s2 S1 S2. inv S1; inv S2.
    + eapply D1; eassumption.
    + exfalso. eapply D4; eassumption.
    + exfalso. eapply D4; eassumption.
    + match goal with A: Smallstep.at_external _ s ?a, B: Smallstep.at_external _ s ?b |- _ =>
        tryif constr_eq A B then fail else assert (b = a) by (eapply D5; eassumption); subst b end.
      match goal with A: env _ _ _ _, B: env _ _ _ _ |- _ =>
        tryif constr_eq A B then fail else destruct (env_determ _ _ _ _ _ A B) as [M E] end.
      split; [exact M|]. intros EQ. specialize (E EQ). subst. eapply D6; eassumption.
  - intros s t s' ST. inv ST; [eapply D2; eassumption | eapply env_length; eassumption].
  - intros s1 s2 (q1 & Q1 & I1) (q2 & Q2 & I2).
    assert (q1 = q2) by (apply start_det; assumption). subst. eapply D3; eassumption.
  - intros s i (r & F & FS) t s' ST. inv ST; [eapply D7; eassumption | eapply D8; eassumption].
  - intros s i1 i2 (r1 & F1 & FS1) (r2 & F2 & FS2).
    assert (r1 = r2) by (eapply D9; eassumption). subst. eapply finish_det; eassumption.
Qed.

End CLOSE.

(** ** Conventions that let the environment act *)

Definition ecompat {li1 li2} (cc: GS.callconv li1 li2) (e1: env_sem li1) (e2: env_sem li2) : Prop :=
  forall w se1 se2 q1 q2 t r1,
  GS.match_senv cc w se1 se2 -> GS.match_query cc w q1 q2 -> e1 se1 q1 t r1 ->
  exists r2 (gw: GS.gworld cc), get w o-> gw /\ e2 se2 q2 t r2 /\ GS.match_reply cc (set w gw) r1 r2.

Definition icompat {li1 li2} (cc: GS.callconv li1 li2) (se: Genv.symtbl)
    (start1: query li1 -> Prop) (finish1: reply li1 -> int -> Prop)
    (start2: query li2 -> Prop) (finish2: reply li2 -> int -> Prop) : Prop :=
  forall q1, start1 q1 ->
  exists w q2, GS.match_senv cc w se se /\ GS.match_query cc w q1 q2 /\ start2 q2 /\
    forall (gw: GS.gworld cc) r1 r2 i, GS.match_reply cc (set w gw) r1 r2 -> finish1 r1 i -> finish2 r2 i.

Lemma ecompat_compose {li1 li2 li3} (cc12: GS.callconv li1 li2) (cc23: GS.callconv li2 li3) e1 e2 e3:
  ecompat cc12 e1 e2 -> ecompat cc23 e2 e3 -> ecompat (GS.cc_compose cc12 cc23) e1 e3.
Proof.
  intros E12 E23 (se2 & w12 & w23) se1 se3 q1 q3 t r1 (S12 & S23) (q2 & Q12 & Q23) X.
  destruct (E12 _ _ _ _ _ _ _ S12 Q12 X) as (r2 & g12 & A12 & X2 & R12).
  destruct (E23 _ _ _ _ _ _ _ S23 Q23 X2) as (r3 & g23 & A23 & X3 & R23).
  exists r3, (g12, g23).
  split; [split; [exact A12 | exact A23]|].
  split; [exact X3|]. exists r2. split; [exact R12 | exact R23].
Qed.

Lemma icompat_compose {li1 li2 li3} (cc12: GS.callconv li1 li2) (cc23: GS.callconv li2 li3) se s1 f1 s2 f2 s3 f3:
  icompat cc12 se s1 f1 s2 f2 -> icompat cc23 se s2 f2 s3 f3 -> icompat (GS.cc_compose cc12 cc23) se s1 f1 s3 f3.
Proof.
  intros I12 I23 q1 Q1. destruct (I12 _ Q1) as (w12 & q2 & S12 & M12 & Q2 & F12).
  destruct (I23 _ Q2) as (w23 & q3 & S23 & M23 & Q3 & F23).
  exists (se, (w12, w23)), q3.
  split; [split; [exact S12 | exact S23]|].
  split; [exists q2; split; [exact M12 | exact M23]|].
  split; [exact Q3|].
  intros [g12 g23] r1 r3 i (r2 & R12 & R23) F.
  exact (F23 g23 r2 r3 i R23 (F12 g12 r1 r2 i R12 F)).
Qed.

(** ** Closing a simulation *)

Theorem close_forward {li1 li2} (cc: GS.callconv li1 li2) L1 L2 e1 e2 s1 f1 s2 f2 se:
  GS.forward_simulation cc L1 L2 -> Genv.valid_for (skel L1) se ->
  ecompat cc e1 e2 -> icompat cc se s1 f1 s2 f2 ->
  Closed.forward_simulation (closed L1 e1 s1 f1 se) (closed L2 e2 s2 f2 se).
Proof.
  intros [FS] VALID EC IC. destruct FS as [ind ord ms SK LTS WF].
  apply (@Closed.Forward_simulation (closed L1 e1 s1 f1 se) (closed L2 e2 s2 f2 se) ind ord
           (fun i st1 st2 => exists (w: GS.ccworld cc) (gw: GS.gworld cc), GS.match_senv cc w se se /\ ms se se w gw i st1 st2 /\
              forall (gw: GS.gworld cc) r1 r2 i, GS.match_reply cc (set w gw) r1 r2 -> f1 r1 i -> f2 r2 i)).
  constructor; cbn; auto.
  - intros st1 (q1 & Q1 & I1). destruct (IC _ Q1) as (w & q2 & SE & MQ & Q2 & FIN).
    destruct (GS.fsim_match_initial_states (LTS se se w SE VALID) _ _ _ MQ I1 SE) as (i & st2 & I2 & M).
    exists i, st2. split; [exists q2; split; assumption|].
    exists w, (get w). split; [exact SE|]. split; [exact M|exact FIN].
  - intros i st1 st2 r (w & gw & SE & M & FIN) (r1 & F1 & FS1).
    destruct (GS.fsim_match_final_states (LTS se se w SE VALID) _ _ _ _ _ M FS1) as (r2 & gw' & FS2 & _ & _ & MR).
    exists r2. split; [|exact FS2]. exact (FIN _ _ _ _ MR F1).
  - intros st1 t st1' ST i st2 (w & gw & SE & M & FIN). inv ST.
    + destruct (GS.fsim_simulation (LTS se se w SE VALID) _ _ _ H _ _ _ M) as (i' & st2' & STEPS & M').
      exists i', st2'. split; [|exists w, gw; split; [exact SE|]; split; [exact M'|exact FIN]].
      destruct STEPS as [P | [S O]]; [left; apply closed_plus; auto | right; split; auto; apply closed_star; auto].
    + destruct (GS.fsim_match_external (LTS se se w SE VALID) _ _ _ _ _ M H) as (wa & q2 & AT2 & _ & MQ & SE' & CONT).
      destruct (EC _ _ _ _ _ _ _ SE' MQ H0) as (r2 & gw' & ACC & E2 & MR).
      destruct (CONT _ _ _ _ ACC MR H1) as (i' & st2' & AFT2 & M').
      exists i', st2'. split; [|exists w, gw'; split; [exact SE|]; split; [exact M'|exact FIN]].
      left. apply plus_one. eapply cstep_env; eassumption.
Qed.
