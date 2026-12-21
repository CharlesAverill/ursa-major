(** Ursa Major, [-fhw-inline]: the callees that the hardware inlining
    analysis chooses (an untrusted OCaml oracle, [hw_inline_set]:
    Inliningaux.hw_inline_analysis) are inlined into the hardware
    functions only, by CompCert's own inliner, run before the RTL
    optimizations; the standard inlining pass then leaves them alone, so
    the CPU code does not grow.  The function environment is built here,
    the way [Inlining.funenv_program] builds it, so that it is compatible
    with the program whatever the oracle answers: the pass is proved
    (HWInlineproof), for any answers.  The other functions go through
    the inliner with the empty environment. *)
Require Import Coqlib Maps Errors AST RTL.
Require Inlining.

(** The oracle: the functions to inline into hardware functions. *)
Parameter hw_inline_set : program -> ident -> bool.

Definition hw_add_globdef (sel: ident -> bool) (fenv: Inlining.funenv)
                          (idg: ident * globdef fundef unit) : Inlining.funenv :=
  match idg with
  | (id, Gfun (Internal f)) => if sel id then PTree.set id f fenv else PTree.remove id fenv
  | (id, _) => PTree.remove id fenv
  end.

Definition hw_funenv (p: program) : Inlining.funenv :=
  let sel := hw_inline_set p in
  List.fold_left (hw_add_globdef sel) p.(prog_defs) (PTree.empty function).

Definition transf_program (ishw: ident -> bool) (p: program) : res program :=
  let fenv := hw_funenv p in
  AST.transform_partial_program2
    (fun id fd => Inlining.transf_fundef (if ishw id then fenv else PTree.empty function) fd)
    (fun _ v => OK v) p.
