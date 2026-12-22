(** * The Kôika package of a hardware unit

    What ursa-hwgen hands to Kôika's backends (Cuttlesim C++ and
    Verilog), built from the circuit the proofs are about: the rule is
    [KoikaUnit.krule] (the design's rule, with 64-bit products from
    32-bit multipliers, converted by KIRtoKoika), the registers are
    [index kn] with widths [krw], their reset values are
    [KoikaUnit.kreset], and the scheduler is [ksched], so that one cycle
    of the generated model is [interp_cycle sigma (krules b) ksched]:
    [KoikaUnit.kcyc], which [krel_cycle] relates to KIR's [kcycle].

    hwgen is linked with the extraction of [kpackage] (ursa/hwgen), so
    the only code between ccomp's KIR and Kôika's backends that is not
    extracted from here is the .kir printer and reader, and hwgen
    checks that those two agree (it prints the design it read again and
    compares). *)

From Stdlib Require Import String List.
From Koika Require Import Vect Show FiniteType IndexUtils Environments Types TypedSyntax Syntax.
From compcert.ursa Require Import KIR KIRwf KIRtoKoika KoikaUnit.

Local Open Scope string_scope.

(** Kôika's package records (koika/coq/Interop.v), field for field.
    Interop.v itself is not required here: it loads Kôika's extraction
    settings, which extract [Z] to OCaml's [int], and KIR's 64-bit
    values do not fit.  ursa-hwgen passes these records to Kôika's
    backends with [Obj.magic], as Kôika's own interop does; the two
    extractions agree on everything the records contain (no [Z]). *)
Record ext_fn_rtl_spec := { efr_name: string; efr_internal: bool }.
Record ext_fn_sim_spec := { efs_name: string; efs_method: bool }.

Section Packages.
  Context {pos_t var_t fn_name_t rule_name_t reg_t ext_fn_t: Type}.

  Record koika_package_t :=
    { koika_var_names: Show var_t;
      koika_fn_names: Show fn_name_t;
      koika_reg_names: Show reg_t;
      koika_reg_types: reg_t -> type;
      koika_reg_init: forall r: reg_t, koika_reg_types r;
      koika_reg_finite: FiniteType reg_t;
      koika_ext_fn_types: forall fn: ext_fn_t, ExternalSignature;
      koika_rules: forall _: rule_name_t,
          TypedSyntax.rule pos_t var_t fn_name_t koika_reg_types koika_ext_fn_types;
      koika_rule_external: rule_name_t -> bool;
      koika_rule_names: Show rule_name_t;
      koika_scheduler: Syntax.scheduler pos_t rule_name_t;
      koika_module_name: string }.

  Record verilog_package_t := { vp_ext_fn_specs: forall fn: ext_fn_t, ext_fn_rtl_spec }.

  Record sim_package_t :=
    { sp_ext_fn_specs: forall fn: ext_fn_t, ext_fn_sim_spec;
      sp_prelude: option string }.
End Packages.

Section PKG.

Variable modname: string.
Variable d: kdesign.

(** Register names: the bus (ursa-hwgen) reads and writes these fields of
    the C++ model. *)
Definition kreg_name (i: index (kn d)) : string :=
  match index_to_nat i with
  | 0 => "cmd" | 1 => "status" | 2 => "pc" | 3 => "ret"
  | S (S (S (S k))) => "x" ++ show (Pos.to_nat (nth k (kd_regs d) xH))
  end.

Definition kpackage_of (b: TypedSyntax.rule unit string unit (R (kn d) (krw d)) Sigma)
  : @koika_package_t unit string unit unit (index (kn d)) Z :=
  {| koika_var_names := {| show := fun s => s |};
     koika_fn_names := {| show := fun _ => "fn" |};
     koika_reg_names := {| show := kreg_name |};
     koika_reg_types := R (kn d) (krw d);
     koika_reg_init := fun i => getenv (REnv (kn d)) (kreset d) i;
     koika_reg_finite := FiniteType_index;
     koika_ext_fn_types := Sigma;
     koika_rules := krules (kn d) (krw d) b;
     koika_rule_external := fun _ => false;
     koika_rule_names := {| show := fun _ => "step" |};
     koika_scheduler := ksched;
     koika_module_name := modname |}.

(** The external functions: requests to the adapter, named by code. *)
Definition ext_name (f: Z) : string := "ext_" ++ show (BinInt.Z.to_nat f).

Definition ksim : @sim_package_t Z :=
  {| sp_ext_fn_specs := fun f => {| efs_name := ext_name f; efs_method := false |};
     sp_prelude := None |}.

(** In Verilog, every call is an instance of the module [ext_f]: calls
    of the same function in one rule would share the ports otherwise. *)
Definition kverilog : @verilog_package_t Z :=
  {| vp_ext_fn_specs := fun f => {| efr_name := ext_name f; efr_internal := true |} |}.

(** [None] only if [kd_wf d] fails (KoikaUnit: a well-sized design
    converts); ccomp refuses such designs. *)
Definition kpackage
  : option (@koika_package_t unit string unit unit (index (kn d)) Z) :=
  match krule d with
  | Some b => Some (kpackage_of b)
  | None => None
  end.

(** The package's rule is [krule]'s, so its cycle is [KoikaUnit.kcyc]
    (with [krules], [ksched] and the reset state [kreset], by definition
    of [kpackage_of]). *)
Lemma kpackage_rule b: krule d = Some b -> kpackage = Some (kpackage_of b).
Proof. intros K. unfold kpackage. rewrite K. reflexivity. Qed.

End PKG.
