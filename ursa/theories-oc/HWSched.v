(** Ursa Major, [-fhw-sched]: scheduling of the straight-line code of a
    hardware function, so that loads issue early and several are in
    flight at once (as in Bambu's and LegUp's schedulers): register
    renaming within runs ([HWRename]), dead-store elimination and
    reordering ([HWSchedCheck]).

    An untrusted OCaml oracle ([ursa/ocaml/Urssched.ml]) returns a
    certificate, from which the code is built and checked here.
    [HWSchedproof] proves the result correct for any certificate; the
    function is kept when the check fails. *)

Require Import Coqlib Maps Errors AST RTL.
Require Export HWSchedCheck.

Parameter schedule : function -> option cert.

Definition transf_function (f: function) : function :=
  match schedule f with
  | Some ct => match scheduled f ct with Some tf => tf | None => f end
  | None => f
  end.

Definition transf_fundef (fd: fundef) : fundef := AST.transf_fundef transf_function fd.

(** Applied to the hardware functions, before register coalescing (which
    would add false dependences by reusing registers). *)
Definition transf_program (is_hw: ident -> bool) (p: program) : res program :=
  transform_partial_program2
    (fun id fd => OK (if is_hw id then transf_fundef fd else fd))
    (fun id v => OK v) p.
