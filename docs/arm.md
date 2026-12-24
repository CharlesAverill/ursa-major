# An AArch64 back end for the open theorems

Goal: an instance `aarch64 : cpu` (`ursa/theories-oc/UrsaCpu.v`), like
`x86_64`. This needs CompCert's AArch64 back end in CompCertOC's open form.
`compcertoc/aarch64/` is that port. It is configured with `ARCH=aarch64` in
`Makefile.config`; the build scripts of this repository still use x86-64.

**Not finished. There is no AArch64 theorem yet.**

## State

| Stage | State |
|---|---|
| 0. What depends on x86 | done (below) |
| 1. Open semantics, determinism | `aarch64/Asm.v` compiles: `li_asm`, `semantics`, `semantics_determinate`, `cc_mach_asm`, `cc_asm`. |
| 2. RTL part | In progress. Compile: operations, selection, value analysis, constant propagation, CSE, dead code. Not yet: `StackingproofC.v`, `SimplLocalsproofC.v` (changed, being checked), and what depends on them. |
| 3. Asmgen | `aarch64/Asmgenproof1.v` and `Asmgenproof.v` compile. `aarch64/AsmgenproofC.v` is written and does not compile yet. |
| 4. Conventions, self-simulation | `aarch64/AsmLinking.v` and `Conventions2.v` compile. `aarch64/Asmselfsim.v` is a draft with an `Admitted`. `CA.v` and `CallConvLibs.v` are changed, not yet checked. |
| 5. The `cpu` instance | not started |

x86-64 has not been rebuilt with the changes to the shared files.

## What depended on x86

* `cklr/RTLrel.v`: the operations. Now in `<arch>/Oprel.v`.
* `driver/CallConv.v`, `concur/CallConvLibs.v`: the list of registers and
  the locations of arguments. Now in `<arch>/PregClass.v` and
  `<arch>/Conventions2.v`. Also names that AArch64 uses for registers
  (`R1`, `RA`, `S`).
* `concur/AsmgenproofC.v`, `concur/Asmselfsim.v`: one per CPU, moved to
  `x86/`.
* `concur/SimplLocalsproofC.v`: assumed that parameters are not normalized.
* `concur/StackingproofC.v`: assumed that `Lsetstack` destroys a register.
* `backend/SelectDivproof.v`: the premises of the selection lemmas.

## What each field of `cpu` needs

1. `cpu_li`, `cpu_program`, `cpu_sem`, `cpu_det`: `aarch64/Asm.v`. There.
2. `cpu_smem`, `cpu_rmem`, `cpu_shrinks`, ...: facts about one step of
   `aarch64/Asm.v`. To write, as for x86-64.
3. `cpu_back`, `cpu_cc`, `cpu_correct`, `cpu_typed`: stages 2 to 4, and
   `Composition.v`.
4. `cpu_calls`, `cpu_args`, `cpu_ret`, `cpu_call`, `cpu_reflect`,
   `cpu_store`: from `CAnew.v`, as for x86-64.

## Next

Make the files of stages 2 to 4 compile, prove `exec_instr_lessdef` in
`aarch64/Asmselfsim.v`, rebuild x86-64, then stage 5.

`Asmrel.v` for AArch64 has only what is needed: a simulation of assembly by
itself under an injection would need axioms relating `symbol_low` and
`symbol_high` in two environments. Under extension it does not.
