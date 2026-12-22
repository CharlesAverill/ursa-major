(** Ursa Major, [-fhw-unroll]: full unrolling of the loops of a hardware
    function whose trip count is a compile-time constant, before
    CompCert's RTL optimizations, which then fold the constants of each
    copy.

    An untrusted OCaml oracle ([ursa/ocaml/Ursunroll.ml]) returns a
    certificate: the nodes of the unrolled function, and for each the
    node of [f] that it copies, its successors, and the constants known
    there ([HWKnown]).  The unrolled code is built here, from the
    instructions of [f]; the loop's test becomes a jump when the known
    constants decide it.  The check makes the result correct for any
    certificate (HWUnrollproof); the function is kept when it fails. *)

Require Import Coqlib Maps Errors AST Registers RTL.
Require Export HWKnown HWUnrollCert.

(** The oracle: a certificate and the entry of the unrolled function. *)
Parameter unroll : function -> option (cert * node).

Definition transf_function (f: function) : function :=
  match unroll f with
  | None => f
  | Some (ct, entry) => if check f ct entry then unrolled f ct entry else f
  end.

Definition transf_fundef (fd: fundef) : fundef := AST.transf_fundef transf_function fd.

Definition transf_program (is_hw: ident -> bool) (p: program) : res program :=
  transform_partial_program2
    (fun id fd => OK (if is_hw id then transf_fundef fd else fd))
    (fun id v => OK v) p.
