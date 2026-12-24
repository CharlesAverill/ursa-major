(** * Ursa Major: the public registers, from the public parameters

    The user names parameters; [UrsaCT.ct_check] is about registers.  The
    name of a parameter becomes its position in the C function (OCaml, and
    printed); the rest is here: the register of the parameter at a position
    is that of the RTL function ([fn_params]; the ".kir" has this list).
    [UrsaStubArgs]: this register gets that argument of a call. *)

Require Import Coqlib.
Require Import List.
Import ListNotations.

(** The registers of the parameters at the positions [ks] (from 0). *)
Fixpoint param_regs (params: list positive) (ks: list nat) : option (list positive) :=
  match ks with
  | nil => Some nil
  | k :: ks =>
      match nth_error params k, param_regs params ks with
      | Some r, Some l => Some (r :: l)
      | _, _ => None
      end
  end.

(** With those that the CPU sets to addresses of the stack frame and of
    globals. *)
Definition public_regs (params: list positive) (ks: list nat) (bases: list positive) : option (list positive) :=
  match param_regs params ks with Some l => Some (l ++ bases) | None => None end.

Lemma param_regs_spec params ks l: param_regs params ks = Some l ->
  map Some l = map (nth_error params) ks.
Proof.
  revert l. induction ks as [|k ks IH]; intros l H; cbn [param_regs] in H; [inv H; reflexivity|].
  destruct (nth_error params k) as [r|] eqn:N; [|discriminate]. destruct (param_regs params ks) as [l'|]; [|discriminate]. inv H.
  cbn [map]. rewrite N, (IH _ eq_refl). reflexivity.
Qed.

Lemma public_regs_in params ks bases l r: public_regs params ks bases = Some l -> In r l ->
  (exists k, In k ks /\ nth_error params k = Some r) \/ In r bases.
Proof.
  unfold public_regs. destruct (param_regs params ks) as [l0|] eqn:P; [|discriminate]. intros H IN. inv H.
  apply in_app_or in IN. destruct IN as [IN|IN]; [left|right; exact IN]. apply (in_map Some) in IN. rewrite (param_regs_spec _ _ _ P) in IN.
  apply in_map_iff in IN. destruct IN as (k & N & IN). eauto.
Qed.
