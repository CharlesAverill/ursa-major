(** * Ursa Major: down to the netlist

    [KoikaUnit.kcyc], the clock cycle of a unit in the theorems, is
    Koika's semantics of the unit's rule.  Koika compiles the rule to a
    netlist of gates, and proves that compiler
    ([Koika.CompilerCorrectness]).  Here the two meet: a clock cycle is
    what the gates of the unit's netlist compute from its registers
    ([kcyc_netlist]).  ursa-hwgen prints this netlist as Verilog; the
    printer is trusted. *)

From Stdlib Require Import ZArith List String.
From Koika Require Import Vect Show FiniteType IndexUtils Environments Types TypedSyntax TypedSemantics Logs.
From Koika Require Import Lowering CircuitGeneration CircuitOptimization CircuitSemantics Compiler.
From Koika.CompilerCorrectness Require Correctness.
From compcert.ursa Require Import KIR KIRwf KIRtoKoika KoikaUnit.

Section NETLIST.

Variable d: kdesign.
Variable b: TypedSyntax.rule unit string unit (R (kn d) (krw d)) Sigma.

Notation CR := (lower_R (R (kn d) (krw d))).
Notation CS := (lower_Sigma Sigma).

#[local] Instance show_rule : Show unit := {| show := fun _ => "rule"%string |}.

(** The netlist of the unit's next state, one circuit per register,
    simplified by any of Koika's verified optimizers. *)
Definition netlist (opt: forall sz, circuit (rule_name_t := unit) (rwdata := rwdata (rule_name_t := unit) CR CS) CR CS sz ->
                                    circuit (rule_name_t := unit) (rwdata := rwdata (rule_name_t := unit) CR CS) CR CS sz) :=
  compile_scheduler (Show_var_t := Show_string) opt (krules (kn d) (krw d) b) (fun _ => false) ksched.

Theorem cycle_netlist xt (lco: local_circuit_optimizer (rwdata := rwdata (rule_name_t := unit) CR CS) (lower_sigma (sigma xt))) (e: kenv d) i:
  getenv (REnv (kn d)) (interp_cycle (sigma xt) (krules (kn d) (krw d) b) ksched e) i =
  interp_circuit (lower_r e) (lower_sigma (sigma xt)) (getenv ContextEnv (netlist (@lco_fn _ _ _ _ _ _ _ lco)) i).
Proof.
  symmetry. exact (Correctness.compiler_correct e (sigma xt) lco ksched (krules (kn d) (krw d) b) (fun _ => false) i).
Qed.

End NETLIST.

(** ** A clock cycle, computed by the gates *)

(** The registers take the values that the netlist computes from them,
    where the requests to the adapter are answered by [xt].  The
    optimizer is the simplest one; any of Koika's gives the same values
    ([ncyc_any]). *)
Definition ncyc (d: kdesign) (xt: Z -> Z -> Z -> Z) (e: kenv d) : kenv d :=
  match krule d with
  | Some b =>
      create (REnv (kn d)) (fun i =>
        interp_circuit (lower_r e) (lower_sigma (sigma xt))
          (getenv ContextEnv (netlist d b (@lco_fn _ _ _ _ _ _ _ (lco_unannot (csigma := lower_sigma (sigma xt))))) i))
  | None => e
  end.

Theorem kcyc_ncyc d xt e: kcyc d xt e = ncyc d xt e.
Proof.
  unfold kcyc, ncyc. destruct (krule d) as [b|]; [|reflexivity].
  apply equiv_eq. intros i. rewrite getenv_create. apply cycle_netlist.
Qed.

Theorem ncyc_any d xt b (lco: local_circuit_optimizer
      (rwdata := rwdata (rule_name_t := unit) (lower_R (R (kn d) (krw d))) (lower_Sigma Sigma)) (lower_sigma (sigma xt))) e i:
  krule d = Some b ->
  getenv (REnv (kn d)) (ncyc d xt e) i =
  interp_circuit (lower_r e) (lower_sigma (sigma xt)) (getenv ContextEnv (netlist d b (@lco_fn _ _ _ _ _ _ _ lco)) i).
Proof.
  intros B. rewrite <- kcyc_ncyc. unfold kcyc. rewrite B. apply cycle_netlist.
Qed.
