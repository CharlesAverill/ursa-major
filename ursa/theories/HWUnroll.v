(** Ursa Major, [-fhw-fast] prototype: full unrolling of the loops of a
    hardware function whose trip count is a compile-time constant (an
    untrusted OCaml oracle, [ursa/ocaml/Ursunroll.ml]), before CompCert's
    RTL optimizations, which then fold each copy's induction variable to
    constants.  The oracle returns the function unchanged unless
    [-fhw-unroll] is on.  A future proof would validate the result
    against the original loop (a translation validator for unrolling). *)

Require Import Coqlib AST RTL.

Parameter unroll : function -> function.

Definition transf_program (ishw: ident -> bool) (p: program) : program :=
  {| prog_defs := List.map (fun d =>
       match d with
       | (id, Gfun (Internal f)) => if ishw id then (id, Gfun (Internal (unroll f))) else d
       | _ => d
       end) p.(prog_defs);
     prog_public := p.(prog_public);
     prog_main := p.(prog_main) |}.
