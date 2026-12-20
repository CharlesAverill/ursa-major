(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Layer 2, product level: the device product of the generated        *)
(*  circuits (KIR rules, one cycle per tick, 64-bit registers on the   *)
(*  bus) simulates the device product of the value-level units, and so *)
(*  (with Layer 1) the source program.                                 *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Maps.
Require Import Errors.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Events.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import LanguageInterface.
Require Import Smallstep.
Require Import KIR.
Require Import RTLtoKIR.
Require Import RTLtoKIRproof.
Require Import HWStub.
Require Import UrsaCompiler.
Require Import UrsaDevice.
Require Import UrsaCircuit.
Require Import UrsaUnit.
Require Import UrsaSplitproof.
Require Invariant.

From Stdlib Require Import Classical.

Local Open Scope Z_scope.

(** * The units of a split program *)

Definition dunit_of (designs: list (kdesign * function)) (u: int) : option (kdesign * function) :=
  List.find (fun d => Int.eq (Int.repr (unit_id_of (kd_name (fst d)))) u) designs.

Lemma units_of_dunit designs u f:
  units_of designs u = Some f -> exists kd, dunit_of designs u = Some (kd, f).
Proof.
  unfold units_of, dunit_of. destruct (List.find _ designs) as [[kd f']|]; intros E; inv E.
  eauto.
Qed.

Lemma dunit_of_in designs u kd f: dunit_of designs u = Some (kd, f) -> In (kd, f) designs.
Proof. unfold dunit_of. intros E. eapply find_some; eauto. Qed.

(** What the compiler guarantees about every design it emits. *)
Definition designs_ok (designs: list (kdesign * function)) : Prop :=
  forall kd f, In (kd, f) designs -> kd = transl_function (kd_name kd) f /\ stub_bounds_ok f = true.

Lemma transl_stub_bounds id f ups stub: transl_stub id f ups = OK stub -> stub_bounds_ok f = true.
Proof. unfold transl_stub. destruct (stub_bounds_ok f); auto. discriminate. Qed.

Lemma transl_stub_wf id f ups stub: transl_stub id f ups = OK stub -> KIRwf.kd_wf (transl_function id f) = true.
Proof.
  unfold transl_stub. destruct (stub_bounds_ok f); [|discriminate].
  destruct (KIRwf.kd_wf (transl_function id f)); auto. discriminate.
Qed.

Lemma split_def_designs d d' ds kd f:
  split_def d = OK (d', ds) -> In (kd, f) ds -> kd = transl_function (kd_name kd) f /\ stub_bounds_ok f = true.
Proof.
  unfold split_def. destruct d as [id [[fd|ef]|v]]; intros S IN; try (inv S; contradiction).
  destruct (is_hardware_function id); [|inv S; contradiction].
  destruct (transl_stub id fd _) eqn:TS; inv S.
  destruct IN as [E|[]]. inv E. split; [reflexivity|]. eapply transl_stub_bounds; eauto.
Qed.

Theorem ursa_split_designs_ok p tp designs:
  ursa_split p = OK (tp, designs) -> designs_ok designs.
Proof.
  unfold ursa_split. intros H.
  destruct (mmap split_def (prog_defs p)) as [l|] eqn:M; cbn [bind] in H; [|discriminate].
  apply mmap_inversion in M.
  assert (D: designs = List.concat (List.map snd l)).
  { destruct (List.concat (List.map snd l)); [inv H; auto|].
    destruct (negb (mmio_decls_ok p)); [discriminate|].
    destruct (negb (uids_distinct _)); [discriminate|]. inv H; auto. }
  subst designs. intros kd f IN.
  apply in_concat in IN. destruct IN as (ds & IN1 & IN2).
  apply list_in_map_inv in IN1. destruct IN1 as ([d' ds'] & E & IN1). cbn in E; subst ds'.
  clear H. induction M as [|d0 b0 l1 l2 S0 M IH].
  - contradiction.
  - destruct IN1 as [E|IN1]; auto. inv E. eapply split_def_designs; eauto.
Qed.

(** * Canonical encodings *)

Section CANON.

Variable base: block -> Z.
Notation enc := (encodes (penc base)).

Definition bits_of (v: val) : Z :=
  match v with
  | Vundef => 0
  | Vint n => Int.unsigned n
  | Vlong n => Int64.unsigned n
  | Vfloat f => Int64.unsigned (Float.to_bits f)
  | Vsingle f => Int.unsigned (Float32.to_bits f)
  | Vptr b o => (base b + Ptrofs.unsigned o) mod M64
  end.

Lemma bits_of_enc v: enc v (bits_of v).
Proof. destruct v; cbn; auto. unfold penc. reflexivity. Qed.

Definition canon (x: vunit) : kstate :=
  fun r => match r with
           | KRstatus => vu_status x
           | KRcmd => vu_cmd x
           | KRpc => Zpos (vu_pc x)
           | KRret => bits_of (vu_ret x)
           | KRpseudo r => bits_of (vu_regs x)#r
           end.

Definition vranges (f: function) (x: vunit) : Prop :=
  0 <= vu_status x < 4 /\ 0 <= vu_cmd x < 4 /\ Ple (vu_pc x) (max_pc_function f).

Lemma canon_enc f x: vranges f x -> unit_enc base f x (canon x).
Proof.
  intros (A & B & C). constructor; cbn; auto using bits_of_enc.
Qed.

Lemma unit_enc_ranges f x st: unit_enc base f x st -> vranges f x.
Proof.
  intros E. split; [apply (ue_status_rng _ _ _ _ E)|]. split; [apply (ue_cmd_rng _ _ _ _ E)|].
  apply (ue_pc_rng _ _ _ _ E).
Qed.

Lemma vtick_ranges f m x x':
  stub_bounds_ok f = true -> vtick f m x x' -> vranges f x -> vranges f x'.
Proof.
  intros B T (RS & RC & RP).
  inversion T; subst; unfold vranges; cbn [vu_status vu_cmd vu_pc];
    unfold st_busy, st_upcall, st_done, cmd_none; (split; [lia|]); (split; [lia|]); auto.
  - apply bounds_entry; auto.
  - eapply bounds_succ; eauto. cbn; auto.
  - eapply bounds_succ; eauto. cbn; auto.
  - eapply bounds_succ; eauto. destruct b; cbn; auto.
  - eapply bounds_succ; eauto. cbn. eapply list_nth_z_in; eauto.
Qed.

End CANON.

(** * The circuit device *)

Section CDEVICE.

Variable base: block -> Z.
Notation enc := (encodes (penc base)).
Variable designs: list (kdesign * function).

Definition cdev := int -> kstate.

Definition cupd (c: cdev) (u: int) (st: kstate) : cdev :=
  fun u' => if Int.eq_dec u' u then st else c u'.

Definition cready (st: kstate) : Prop := st KRstatus <> st_busy /\ st KRcmd = cmd_none.

(** At reset every circuit is in [kinit]. *)
Definition cinit (c: cdev) : Prop := forall u, c u = kinit.

(** A clock cycle of the unit polled by the CPU: one execution of its
    rule.  The circuit computes on addresses; its cycle is specified only
    when the memory is realized by [base] (the machine assumption of
    UrsaCircuit.v), and is unconstrained otherwise. *)
Inductive ctick (se: symtbl) : cdev -> c_query -> cdev -> Prop :=
  | ctick_intro c k b sg u i m kd f st':
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      Int.unsigned i = kreg_index KRstatus ->
      ~ cready (c u) ->
      (realizes base m -> kcycle (kreg_width kd) (kd_rule kd) (c u) = Some st') ->
      ctick se c (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (cupd c u st').

(** Bus accesses: a read returns a value encoded by the register's bits; a
    write stores the bits of the value written (masked to the register's
    width). *)
Inductive canswer (se: symtbl) : cdev -> c_query -> c_reply -> cdev -> Prop :=
  | canswer_read c k b sg u i m kd f v:
      Genv.find_symbol se (mmio_read_ident k) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      (Int.unsigned i = kreg_index KRstatus -> cready (c u)) ->
      enc v (kread (c u) (Int.unsigned i)) ->
      canswer se c (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: nil) m) (cr v m) c
  | canswer_write c k b sg u i v z m kd f:
      Genv.find_symbol se (mmio_write_ident k) = Some b ->
      dunit_of designs u = Some (kd, f) ->
      enc v z ->
      canswer se c (cq (Vptr b Ptrofs.zero) sg (Vint u :: Vint i :: v :: nil) m)
                   (cr Vundef m) (cupd c u (kwrite (kreg_width kd) (c u) (Int.unsigned i) z)).

Definition cproduct {liB} (L: semantics li_c liB) : semantics li_c liB :=
  product cdev cinit ctick canswer L.

(** * The circuit device simulates the value-level device *)

Hypothesis OK: designs_ok designs.

Definition dev_rel (d: vdev) (c: cdev) : Prop :=
  forall u kd f, dunit_of designs u = Some (kd, f) -> unit_enc base f (d u) (c u).

Lemma ready_iff f x st: unit_enc base f x st -> (vready x <-> cready st).
Proof.
  intros E. unfold vready, cready. rewrite (ue_status _ _ _ _ E), (ue_cmd _ _ _ _ E). tauto.
Qed.

Lemma dev_rel_upd d c u kd f x st:
  dev_rel d c -> dunit_of designs u = Some (kd, f) -> unit_enc base f x st ->
  dev_rel (vupd d u x) (cupd c u st).
Proof.
  intros R D E u' kd' f' D'. unfold vupd, cupd. destruct (Int.eq_dec u' u).
  - subst u'. rewrite D in D'. inv D'. auto.
  - eapply R; eauto.
Qed.

Lemma tick_sim se d q d' c:
  vtick_q (units_of designs) se d q d' -> dev_rel d c ->
  exists c', ctick se c q c' /\ dev_rel d' c'.
Proof.
  intros T R. inv T.
  destruct (units_of_dunit _ _ _ H0) as (kd & D).
  destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
  assert (E := R u kd f D).
  assert (E': exists st', unit_enc base f x' st' /\
                         (realizes base m -> kcycle (kreg_width kd) (kd_rule kd) (c u) = Some st')).
  { destruct (classic (realizes base m)) as [REAL|NREAL].
    - rewrite KD. destruct (unit_tick base (kd_name kd) f B m (d u) x' (c u) REAL H3 E) as (s & K & E2).
      exists s. auto.
    - exists (canon base x'). split; [|contradiction]. apply canon_enc.
      eapply vtick_ranges; eauto. eapply unit_enc_ranges; eauto. }
  destruct E' as (st' & E1 & E2).
  exists (cupd c u st'). split.
  - econstructor; eauto. rewrite <- (ready_iff _ _ _ E). auto.
  - eapply dev_rel_upd; eauto.
Qed.

Lemma answer_sim se d q r d' c:
  vanswer (units_of designs) se d q r d' -> dev_rel d c ->
  exists c', canswer se c q r c' /\ dev_rel d' c'.
Proof.
  intros A R. inv A.
  - destruct (units_of_dunit _ _ _ H0) as (kd & D).
    destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
    assert (E := R u kd f D).
    exists c. split; auto. econstructor; eauto.
    + intros I. rewrite <- (ready_iff _ _ _ E). auto.
    + eapply kread_correct; eauto.
  - destruct (units_of_dunit _ _ _ H0) as (kd & D).
    destruct (OK kd f (dunit_of_in _ _ _ _ D)) as (KD & B).
    assert (E := R u kd f D).
    eexists. split.
    + econstructor; eauto. apply (bits_of_enc base).
    + eapply dev_rel_upd; eauto. rewrite KD.
      eapply kwrite_correct; eauto. apply bits_of_enc.
Qed.

Theorem circuit_fsim {liB} (L: semantics li_c liB):
  forward_simulation cc_id cc_id (vproduct (units_of designs) L) (cproduct L).
Proof.
  constructor.
  eapply Forward_simulation with (fsim_order := fun (_ _: unit) => False)
    (fsim_match_states := fun _ _ _ (_: unit) (s1: pstate vdev L) (s2: pstate cdev L) =>
       fst s1 = fst s2 /\ dev_rel (snd s1) (snd s2)).
  - reflexivity.
  - intros se1 se2 w Hse _. cbn in Hse. subst se2. constructor.
    + intros q1 q2 Hq. cbn in Hq. subst. reflexivity.
    + intros q1 q2 [s1 d] Hq INIT. cbn in Hq. subst q2. inv INIT.
      exists tt, (s1, fun _ => kinit). split.
      * constructor; auto. intros u; reflexivity.
      * split; auto. intros u kd f _. cbn [snd]. rewrite (H2 u). apply kinit_enc.
    + intros i [s1 d] [s2 c] r [E R] F. cbn in E; subst s2. inv F.
      exists r. split; [constructor; auto | reflexivity].
    + intros i [s1 d] [s2 c] q [E R] X. cbn in E; subst s2. inv X.
      exists tt, q. split; [constructor; auto|]. split; [reflexivity|]. split; [reflexivity|].
      intros r1 r2 [s1' d'] Hr AFT. cbn in Hr; subst r2. inv AFT.
      exists tt, (s1', c). split; [constructor; auto|]. split; auto.
    + intros [s1 d] t [s1' d'] STEP i [s2 c] [E R]. cbn in E, R; subst s2.
      inv STEP.
      * exists tt, (s1', c). split; [left; apply plus_one; constructor; auto|]. split; auto.
      * match goal with HT: vtick_q _ _ _ _ _ |- _ => destruct (tick_sim _ _ _ _ _ HT R) as (c' & T & R') end.
        eexists tt, (_, c'). split; [left; apply plus_one; eapply pstep_tick; eauto|]. split; auto.
      * match goal with HA: vanswer _ _ _ _ _ _ |- _ => destruct (answer_sim _ _ _ _ _ _ HA R) as (c' & A & R') end.
        exists tt, (s1', c'). split; [left; apply plus_one; eapply pstep_mmio; eauto|]. split; auto.
  - constructor. intros [] ; constructor; intros [] [].
Qed.

End CDEVICE.

(** * The two layers together *)

(** The source program (with the MMIO functions reserved) is simulated by
    the split program running next to the generated circuits. *)
Theorem ursa_split_circuits_correct base p tp designs:
  ursa_split p = OK (tp, designs) ->
  RTLtyping.wt_program p ->
  forward_simulation ((Invariant.cc_inv Invariant.wt_c @ cc_id) @ cc_id) ((Invariant.cc_inv Invariant.wt_c @ cc_id) @ cc_id)
    (reserve_mmio (RTL.semantics p))
    (cproduct base designs (RTL.semantics tp)).
Proof.
  intros S WT.
  eapply compose_forward_simulations.
  - eapply ursa_split_correct; eauto.
  - apply circuit_fsim. eapply ursa_split_designs_ok; eauto.
Qed.
