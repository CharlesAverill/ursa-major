# compcerto/: CompCertO for Ursa Major

This directory holds the CPU-side base for Ursa Major's end-to-end
correctness proof: **Direct-CompCertO**, from SJTU-PLV/CompCert, branch
`Direct-CompCertv3.13`, commit `c896372`. It is CompCert 3.13 extended
with open semantics (`LanguageInterface`, `Smallstep` over
`li_c`/`li_asm`) and the injection-based simulation conventions
(`cc_compcert = ro @ wt_c @ cc_c_asm_injp @ cc_asm injp`). The
convention is *direct*: it has a single world and no indirect
composition. `coqrel/` is CertiKOS/coqrel at commit `4e450c9`, which
CompCertO requires.

CompCertO is needed because pointers cross the CPU/hardware boundary:
hardware arguments and results can be addresses. CompCert's closed
`transf_c_program_correct` cannot account for a separately-compiled
party that reads and writes memory. CompCertO's conventions can. See
`docs/correctness.md`.

`dune build` checks the proofs (`ursa/build/build-compcerto.sh`, in
`_build/ursa-compcerto`; about 7 minutes at `-j4`).

## Changes from upstream

### Porting to Rocq 9.3.1

- `lib/` (except `Maps.v`), `flocq/` and `MenhirLib/` are CompCert
  3.18's versions. CompCertO does not modify them, and 3.18's versions
  build with Rocq 9.
- `lib/Coqlib.v` restores the pre-8.17 behaviour of `intuition`: it
  falls back to `auto with *`. Many 3.13-era proofs depend on it.
- The rest are local proof fixes:
  - `Program` obligations whose hypothesis names changed;
  - `is` is now a keyword;
  - `elimtype` was removed;
  - `eauto using (term)` silently ignores non-reference terms;
  - the levels of the `#1`/`#2` and `@@` notations;
  - a `forallr - @ R` binder that clashed with the `R` constructor;
  - `Demo.v` gets a local copy of 3.13's `Intv.fold_rec`.
- The `Makefile` uses the `rocq` driver.
- `configure` predates Rocq 9 and OCaml 5, so the configuration is
  fixed in `ursa/build/compcerto-Makefile.config`.

### Two unsound axioms removed

`Print Assumptions Compiler.transf_c_program_correct` upstream lists
two axioms beyond CompCert's usual parameters. Both are unjustified.

1. **`CallConv.size_arguments_always_64 : forall sg, (2 | size_arguments sg)`
   is false.** On x86-64 SysV, a seventh `int` argument is passed in
   `Outgoing` slot 0, which has size 1, so `size_arguments` is 1.
   `False` is derivable from the axiom. Fix:
   `Conventions.size_arguments` is now
   `align (size_arguments_raw s) 2`. This rounds the outgoing-argument
   area up to whole 8-byte slots and only enlarges the reserved area.
   With that change the statement is the lemma `size_arguments_even`.
2. **`Unusedglobproof.inj_preserved`** states that every symbol of the
   target symbol table is kept by the pass. That is false whenever the
   linked program's symbol table names a global that the pass removed.
   Fix: `Compiler.v` gates `Unusedglob` behind the constant-false flag
   `unusedglob_enabled`, so in the verified pipeline the pass is the
   identity. The step is still simulated under `cc_c inj`, by
   `RTLrel.semantics_rel inj`, so the convention algebra is unchanged.
   The only cost is that unused globals are kept, which affects code
   size.

After the fixes, `transf_c_program_correct` assumes only CompCert's
usual parameters:
- compiler options;
- external functions, plus their CKLR compatibility
  (`Eventsrel.*_sem_rel`);
- `Archi.win64`;
- heuristics such as `regalloc`;
- classical logic, functional extensionality and proof irrelevance.

### Version note

The latest CompCertO is based on CompCert 3.13, while `compcert/` is
the 3.18 fork that `ccomp` is currently built from. The end-to-end
theorem is stated over this 3.13-based development (see
`docs/correctness.md`).
