(** * Ursa Major: AArch64 is an instance of [UrsaCpu.cpu]

    CompCertOC is configured for AArch64 here, and its back end, its assembly
    language and its calling conventions have what [cpu] and [cpu_run] ask
    for. *)

Require Import Coqlib Errors AST Integers Values Memory Globalenvs Events.
Require Import LanguageInterface Smallstep.
Require Import CallconvBig VCompBig CallConvLibs Composition Invariant.
Require SimplExpr Csyntax Clight Asm.
Require Import KIR HWStub UrsaCompiler UrsaDevice UrsaCircuit UrsaUnits UrsaSplitproof UrsaLayer2 UrsaLayer3 UrsaFrontOC HWFast UrsaFastLift UrsaSplitFastproof.
Require Import UrsaKAsm UrsaKAsmProof UrsaValues UrsaValuesDev UrsaBus UrsaBusAsm UrsaBusWhole UrsaBackward UrsaFastEnd UrsaCircuitsWhole.
Require Import ClosedSmallstep ClosedBehaviors UrsaClose UrsaCloseCC UrsaCloseInit UrsaClosed UrsaFromC UrsaTheorem UrsaOpen UrsaCpuFront UrsaCpu UrsaCpuWhole.
Import LanguageInterface Smallstep CallconvBig.

Definition aarch64 : cpu := configured.
Definition aarch64_run : cpu_run aarch64 := configured_run.

Corollary ursa_open_aarch64 fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base o, let H := units_of designs in
    GS.backward_simulation (cc_front @ cc_unit_world (wt_c @ cc_ready)%cc @ cpu_conv_g aarch64 base designs)
      (reserve_mmio (Clight.semantics1 p1))
      (gopen_c aarch64 base designs (spec_tick fast H) (spec_answer fast H) asm o).
Proof. exact (ursa_open_configured fast p asm designs). Qed.

Corollary ursa_circuits_aarch64 fast p asm designs:
  proved fast -> compile fast p = OK (asm, designs) ->
  exists p1,
    SimplExpr.transl_program p = OK p1 /\
    forall base lib o, let H := units_of designs in
      only_source_behaviors (source_c lib p) (circuits_c aarch64 aarch64_run lib base designs (spec_tick fast H) (spec_answer fast H) asm p1 o).
Proof. exact (ursa_circuits_configured fast p asm designs). Qed.
