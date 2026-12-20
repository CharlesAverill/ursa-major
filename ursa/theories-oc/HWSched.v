(** Ursa Major, [-fhw-fast] prototype: list scheduling of the
    straight-line code of a hardware function (an untrusted OCaml oracle,
    [ursa/ocaml/Urssched.ml]), so that loads issue early and several are
    in flight at once (as in Bambu's and LegUp's schedulers).  Used only
    on the unverified [-fhw-fast] path; the oracle returns the function
    unchanged unless [-fhw-sched] is on.  A future proof would validate
    the result (a permutation of independent instructions within each
    straight-line run). *)

Require Import Coqlib AST RTL.

Parameter schedule : function -> function.

(** Applied to the hardware functions, before register coalescing (which
    would add false dependences by reusing registers). *)
Definition transf_program (ishw: ident -> bool) (p: program) : program :=
  {| prog_defs := List.map (fun d =>
       match d with
       | (id, Gfun (Internal f)) => if ishw id then (id, Gfun (Internal (schedule f))) else d
       | _ => d
       end) p.(prog_defs);
     prog_public := p.(prog_public);
     prog_main := p.(prog_main) |}.
