(** * Ursa Major: the circuit of the board wrapper

    The Kôika package of [UrsaWrapper.wrap], which ursa-hwgen hands to
    Kôika's compiler and printer, and a clock cycle of its netlist
    ([wcyc]).  It is KoikaPackage and UrsaNetlist again, without KIRopt:
    that rewrites products, which the wrapper does not have, and puts
    multiplexers in front of every request, which would be all its inputs. *)

From Stdlib Require Import ZArith List String.
From Koika Require Import Vect Show FiniteType IndexUtils Environments Types TypedSyntax TypedSemantics.
From Koika Require Import Lowering CircuitGeneration CircuitOptimization CircuitSemantics.
From compcert.ursa Require Import KIR KIRwf KIRtoKoika KoikaUnit KoikaPackage UrsaBits UrsaNetlist UrsaWrapper.

Definition wrule (d: kdesign) := conva (kn d) (kmap d) (krw d) (kd_rule d).

(** The registers after a clock cycle are what the gates compute. *)
Definition wcyc (d: kdesign) (xt: Z -> Z -> Z -> Z) (e: kenv d) : kenv d :=
  match wrule d with
  | Some b =>
      create (REnv (kn d)) (fun i =>
        interp_circuit (lower_r e) (lower_sigma (sigma xt))
          (getenv ContextEnv (netlist d b (@lco_fn _ _ _ _ _ _ _ (lco_unannot (csigma := lower_sigma (sigma xt))))) i))
  | None => e
  end.

(** Any of Kôika's optimizers gives the same. *)
Theorem wcyc_any d xt b (lco: local_circuit_optimizer
      (rwdata := rwdata (rule_name_t := unit) (lower_R (R (kn d) (krw d))) (lower_Sigma Sigma)) (lower_sigma (sigma xt))) e i:
  wrule d = Some b ->
  getenv (REnv (kn d)) (wcyc d xt e) i =
  interp_circuit (lower_r e) (lower_sigma (sigma xt)) (getenv ContextEnv (netlist d b (@lco_fn _ _ _ _ _ _ _ lco)) i).
Proof. intros B. unfold wcyc. rewrite B, getenv_create, <- !cycle_netlist. reflexivity. Qed.

(** It is a cycle of the design. *)
Theorem wcyc_krel d xt st st' e:
  kd_wf d = true -> kcycle (kreg_width d) (kd_rule d) st = Some st' ->
  (forall f a b, st (KRext f a b) = xt f a b) ->
  krel d st e -> krel d st' (wcyc d xt e).
Proof.
  intros WF K XT REL r i M.
  destruct (conva_wf (kn d) (kmap d) (krw d) (kreg_width d) (kmap_rw d) (kd_mapped d) (kmap_mapped d) _ WF) as [b B].
  unfold wcyc, wrule. rewrite B, getenv_create, <- cycle_netlist.
  eapply cycle_ok; eauto. apply kmap_rw. apply kmap_inj.
Qed.

(** The package.  [None] only if [kd_wf] fails, which [wrap_ok] excludes. *)
Definition wrapper_package (name: string) (codes: list Z) stores hold reread waits single :=
  let d := wrap codes stores hold reread waits single in
  match wrule d with Some b => Some (kpackage_of name d b) | None => None end.
