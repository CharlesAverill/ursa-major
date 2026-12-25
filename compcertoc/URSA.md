# CompCertOC, on CompCert 3.18 and Rocq 9.3, for Ursa Major

Source: SJTU-PLV, *compcertoc-pldi25-artifact* (commit `5aa7325`),
directory `CompCertOC`: CompCertOC (Zhang, Wang, Liang, Shao, PLDI 2025),
CompCertO with direct refinements, extended with big-step ("GS")
simulations whose worlds are accessible from one external call to the
next (`concur/CallconvBig.v`).

Ursa Major uses `GS.forward_simulation cc_compcert` for the back end
(`ursa/theories-oc/UrsaBackOC.v`): the accessibility lets the hardware
units' state, which holds pointers, persist across MMIO calls under the
current memory injection (docs/correctness.md).

The artifact is based on CompCert 3.13. This copy is moved to CompCert
master after 3.18, by a three-way merge
followed by repairs to the proofs.

What the new base changed in CompCertOC's part:
* **Memory accesses do not wrap around.** `loadv` and `storev` fail past
  the end of the address space. `cklr/CKLR.v` proves that this is
  preserved by every memory relation (`cklr_address_below`).
* **Metadata offsets.** An injection keeps the offset of a block with
  live bytes at negative offsets (`mi_metadata`), which `free` needs. The
  relations have a new axiom for it, `cklr_metadata`, proved for each
  instance and for composition. The interpolation of injections
  (`concur/InjpAccoComp.v`, `InjpExtAccoComp.v`) preserves it.
* **Alignment** of injections is stated with `min_safe_alignment`.
* **Argument types.** A function is entered only with arguments of its
  signature's types (`Val.has_argtype_list`), in every language.
* **Neededness of 64-bit integers** (`backend/NeedDomain.v`), restated
  under memory injections.
* **CSE and dead code elimination of builtins and known runtime
  functions**, proved with CompCertOC's "eventually" simulations. As
  before here, these passes use the analysis of the whole program instead
  of a linked unit.

Changed in the semantics of CompCert C and Clight:
* **Results of foreign functions.** A reply of the environment to a call of a
  function that returns a `char`, a `short` or a `_Bool` may have any upper
  bits. The program gets the low bits, extended (`foreign_result` in
  `cfrontend/Cop.v`, `after_external` in `Csem.v` and `Clight.v`). With this,
  `Cshmgen` normalizes such results after the call again, as in CompCert.
  CompCertO had disabled it, since its proof needs a well-typed reply. Unlike
  CompCert, it does so for every ABI.

Not in this copy:
* the other architectures, except AArch64 (`aarch64/`, ported to open
  simulations for Ursa Major; see `docs/arm.md`) and RISC-V, 64 bits
  (`riscV/`, below);
* the multi-threaded linking (`concur/ThreadLinking*.v`, `CMulti.v`,
  `AsmMulti.v`, `MultiLibs.v`) and the `cdemo` examples: not built, and
  not ported to 3.18;
* the front- and back-end proofs that CompCertOC replaces by those in
  `concur/` (`SimplLocalsproof.v`, `Cminorgenproof.v`, `Selectionproof.v`,
  `RTLgenproof.v`, `Tailcallproof.v`, `Inliningproof.v`,
  `Tunnelingproof.v`): removed;
* the pass `Unusedglob`, as upstream.

Rocq 9.3 needed: the `rocq` driver in the Makefile, `intuition_solver` as
before Coq 8.17 (lib/Coqlib.v), renamed automatic hypothesis names,
notation levels, and the fixed `size_arguments` axiom.

`driver/Compiler.v` has the compiler, and `driver/Compilerproof.v` its proof
(upstream has both in `Compiler.v`), so that the compiler for RISC-V can be
extracted without the proof.

**RISC-V** (`riscV/`). From CompCert, with `Op.v` and `Asm.v` on symbol tables
and open semantics, as for AArch64. In `Asm.v`, `jr ra` is a return and a
jump to any other register a tail call. The two halves of a symbol's address
are opaque functions instead of parameters with an axiom, and `Archi.ptr64`
is `true` instead of a parameter (no RV32). The Makefile leaves out what is
not ported: `Asmgenproof.v`, `AsmgenproofC.v`, `Asmrel.v`, `AsmLinking.v`,
`Asmselfsim.v`, and so `Composition.v` and `Compilerproof.v`.

`Print Assumptions Compilerproof.clight_semantic_preservation` lists only
CompCert's parameters and standard classical axioms.

Changes for Ursa Major's `ccomp` (built by `ursa/build/build-ccomp-oc.sh`
into `dist`, the default compiler, extracted from the same definitions as
the proof):
* `extraction/extraction.v`: extracts `UrsaCompiler.transf_c_program_hw`
  and implements Ursa Major's four parameters and the register
  coalescing oracle (`HWCoalesce.coalesce`);
* `driver/Driver.ml`, `cfrontend/C2C.ml`: the `hardware` attribute, the
  MMIO declarations, hardware generation and simulator linking;
* `Makefile`, `Makefile.extr`: hooks `URSA_COQINCLUDES` and
  `URSA_OCAMLDIRS` for Ursa Major's theories and OCaml glue;
* `runtime/Makefile`: installs `ursa.h` with the standard headers.
