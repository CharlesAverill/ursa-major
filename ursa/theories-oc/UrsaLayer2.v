(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Layer 2: the designs of a split program, and the canonical         *)
(*  encoding of value-level units as circuit states (used by Layer 3   *)
(*  and by the assembly-level lifting, UrsaKAsmProof).                 *)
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
           | KRext _ _ _ => 0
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
