(** Ursa Major, [-fhw-fast] prototype: the callees that [-fhw-inline]
    chooses (Inliningaux.hw_inline_analysis) are inlined into the
    hardware functions only, by CompCert's own inliner run before the RTL
    optimizations; the standard inlining pass then leaves them alone, so
    the CPU code does not grow.  (The verified pipeline inlines them in
    every caller: its inlining decision depends on the callee alone.)
    Unverified: [hw_funenv] is an OCaml function, though the transformation
    is [Inlining.transf_function], whose proof holds for any [fenv]
    compatible with the program. *)

Require Import Coqlib Errors AST RTL.
Require Inlining.

(** [Inlining.funenv_program] with Inliningaux's decision set to the
    hardware inlining set. *)
Parameter hw_funenv : program -> Inlining.funenv.

Definition transf_program (ishw: ident -> bool) (p: program) : res program :=
  let fenv := hw_funenv p in
  AST.transform_partial_program2
    (fun id fd => if ishw id then Inlining.transf_fundef fenv fd else OK fd)
    (fun _ v => OK v) p.
