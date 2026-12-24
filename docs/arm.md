# The theorems for AArch64

`dune build @aarch64-proof` builds CompCertOC and all of `ursa/theories-oc`
for AArch64 (some 15 minutes from scratch, with two jobs; not part of the
default build). The theorems are the ones of x86-64, with the same text:

* `aarch64 : cpu` and `aarch64_run : cpu_run aarch64`
  (`ursa/arch/aarch64/UrsaCpuName.v`), with `ursa_open_aarch64` (an open
  program next to its circuits, in an environment that can call back) and
  `ursa_circuits_aarch64` (whole programs, from the C source);
* `ursa_open`, `ursa_linked`, `ursa_program`, `ursa_circuits`,
  `ursa_timing`, `ursa_hardware`, `ursa_words`, `ursa_board`,
  `ursa_one_memory`, and constant time (`ursa_board_ct`,
  `ursa_board_erase`).

## What they are about

The compiler of the theorems is the one in CompCertOC, on AArch64. **It is
not extracted yet.** The compiler that `dune build @aarch64` installs is the
same passes on plain CompCert 3.18, and the theorems are not about it.

The CPU is CompCert's: one instruction after the other, on a memory where
every load sees the last store. Arm's weak memory order, the attributes of
device memory, and the barriers that MMIO needs on a board are not in the
model. They are trusted, as on x86-64, but Arm promises less there.

Axioms: those of x86-64, except that `Archi.win64` is replaced by two
parameters of CompCert for AArch64: `Archi.abi` (the standard ABI or Apple's)
and `Asmgen.symbol_is_aligned` (an oracle, for addressing modes).

## The assembly semantics (`compcertoc/aarch64/Asm.v`)

CompCert's, with the changes that `x86/Asm.v` has:

* a module is entered with the registers and the memory, at a function's
  symbol, with `SP` and `X30` defined;
* `Pret` returns to the environment if `SP` points to a block that was there
  at the entry, and is a jump otherwise;
* `Pfreeframe` frees from the offset of `SP`, and frees nothing if the frame
  is empty;
* `semantics_determinate`.

CompCert has `symbol_low` and `symbol_high` (the two parts of a symbol's
address) as parameters, with an axiom about their sum. Here they are defined,
opaquely, so nothing more is known of them.

## Files

| File | What |
|---|---|
| `compcertoc/aarch64/Asm.v` | the semantics |
| `compcertoc/aarch64/Asmgenproof.v`, `AsmgenproofC.v` | code generation (`transf_program_correct`) |
| `compcertoc/aarch64/Asmselfsim.v` | assembly simulates itself under memory extension |
| `compcertoc/aarch64/AsmLinking.v` | linking |
| `compcertoc/<cpu>/Oprel.v` | operations and memory relations; was in `cklr/RTLrel.v` |
| `compcertoc/<cpu>/PregClass.v`, `Conventions2.v` | kinds of registers, locations of arguments; were in `CallConv.v`, `CallConvLibs.v` |
| `ursa/arch/<cpu>/HWArchproof.v`, `HWArchaddr.v` | operations in the circuits; addresses and constants |
| `ursa/arch/<cpu>/UrsaCpuName.v` | the instance |

`ursa/theories-oc` has the x86-64 copies of the files of `ursa/arch`
(`dune test` compares them). `UrsaCpu.configured` is the instance for the CPU
that CompCert is configured for; its proof is the same text on both.

`aarch64/Asmrel.v` lacks the simulation of assembly by itself under any
memory relation, which `x86/Asmrel.v` has. It would need `symbol_low` and
`symbol_high` to respect the relation. No theorem uses it: under memory
extension, which they need, `Asmselfsim.v` has it.

## Next

1. Extract the compiler for AArch64 from CompCertOC, as
   `build-ccomp-oc.sh` does for x86-64, and run the tests with it. Then the
   theorems are about the compiler that is used.
2. RV64: the same steps. CompCert's `riscV` has no counterpart here.
