# CompCertOC, ported to Rocq 9.3 for Ursa Major

Source: SJTU-PLV, *compcertoc-pldi25-artifact* (commit `5aa7325`),
directory `CompCertOC`: CompCertOC (Zhang, Wang, Liang, Shao, PLDI 2025),
CompCertO with direct refinements, extended with big-step ("GS")
simulations whose worlds are accessible from one external call to the
next (`concur/CallconvBig.v`).

Ursa Major uses `GS.forward_simulation cc_compcert` for the back end
(`ursa/theories-oc/UrsaBackOC.v`): the accessibility lets the hardware
units' state, which holds pointers, persist across MMIO calls under the
current memory injection (docs/correctness.md).

Changes for Rocq 9.3, beyond the artifact:
* the Rocq 9.3 fixes of our earlier port of Direct-CompCertO v3.13
  (formerly `compcerto/` in this repository, see git history), applied
  as a patch (CompCertOC's `CompCertO` directory is that same code base):
  the `rocq` driver in the Makefile, `intuition_solver` as before Coq
  8.17 (lib/Coqlib.v), renamed automatic hypothesis names, notation
  levels, the fixed `size_arguments` axiom;
* `elimtype False` replaced by `exfalso`; the identifier `is` renamed
  (now a keyword) in concur/CminorgenproofC.v; hypothesis names in
  common/Memory.v, common/Separation.v, cfrontend/SimplLocalsproof.v;
* not built: the other architectures, the multi-threaded linking
  (`concur/ThreadLinking*.v`, `CMulti.v`, `AsmMulti.v`, `MultiLibs.v`)
  and the `cdemo` examples, which Ursa Major does not use.

`Print Assumptions Compiler.clight_semantic_preservation` lists only
CompCert's parameters and standard classical axioms.

Changes for Ursa Major's `ccomp` (built by `ursa/build/build-ccomp-oc.sh`
into `dist`, the default compiler, extracted from the same definitions as
the proof):
* `extraction/extraction.v`: extracts `UrsaCompiler.transf_c_program_hw`
  and implements Ursa Major's four parameters and the register
  coalescing oracle (`HWCoalesce.coalesce`), as in `compcert/`;
* `driver/Driver.ml`, `cfrontend/C2C.ml`: the `hardware` attribute, the
  MMIO declarations, hardware generation and simulator linking, ported
  from `compcert/` to CompCert 3.13's API;
* `Makefile`, `Makefile.extr`: hooks `URSA_COQINCLUDES` and
  `URSA_OCAMLDIRS` for Ursa Major's theories and OCaml glue;
* `cparser/Lexer.mll`, `cfrontend/CPragmas.ml`: unknown pragmas are
  dropped by the lexer, as in CompCert 3.18, so `_Pragma` inside a
  declaration is accepted;
* `runtime/Makefile`: installs `ursa.h` with the standard headers;
* `cparser/ErrorReports.ml`: CompCert 3.18's version, for the current
  Menhir library (which no longer has `MenhirLib.General`).
