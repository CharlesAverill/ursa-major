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

The compiler of the theorems is the one in CompCertOC, on AArch64.
`dune build @aarch64` extracts it, in the work tree of the proof
(`ursa/build/build-ccomp-oc.sh`), and installs it as `dist-aarch64`, with
`ursa-hwgen` and its constant-time check. `dune build @test-aarch64` runs the
unit tests, the constant-time tests and the fuzzer's smoke test with it, under
QEMU. No board has run it.

Until 2026-12-24 `dist-aarch64` was the same passes on plain CompCert. One
thing is lost, as in the default compiler: the pass that removes unused static
globals.

The CPU is CompCert's: one instruction after the other, on a memory where
every load sees the last store. Arm's weak memory order, the attributes of
device memory, and the barriers that MMIO needs on a board are not in the
model. They are trusted, as on x86-64, but Arm promises less there.

Axioms: those of x86-64, except that `Archi.win64` is replaced by two
parameters of CompCert for AArch64: `Archi.abi` (the standard ABI or Apple's)
and `Asmgen.symbol_is_aligned` (an oracle, for addressing modes).

## The assembly semantics

A reader has to believe `compcertoc/aarch64/Asm.v`. The instructions, the
registers and what each instruction computes are CompCert's
(`aarch64/Asm.v` of CompCert 3.18), except for the points below. `diff` shows them,
and nothing else.

1. **The two parts of a symbol's address.** `adrp` gives the high part, and
   `add` or an addressing mode adds the low 12 bits. CompCert has two unknown
   functions, `symbol_high` and `symbol_low`, and an axiom that they add up to
   the address. Here they are defined, behind an opaque proof that such
   functions exist, so again only the sum is known, and the axiom is gone. In
   both, this says that the assembler and the linker compute the parts of
   `sym+ofs` right, and that the symbol is within 4 GB. That is trusted. A
   scaled load also needs an aligned low part, which neither semantics
   checks. The compiler uses that mode only for symbols that
   `symbol_is_aligned` accepts. The compiler never computes the two parts:
   it prints `adrp x, sym+ofs` and `#:lo12:sym+ofs`, and the extracted code
   has no reference to either function.
2. **Return** (`Pret`). In CompCert it is a jump to the register, and the
   program ends when the PC is null. Here a module can be called by code
   outside it, so the semantics must say when it returns to that code: when
   `SP` is back in a block that was there at the call. The registers and the
   memory are the same as after the jump, and the caller gets them as they
   are. In a whole program the caller also requires a null PC and the result
   in `X0`, as CompCert does (`finish_asm`). `Pret` with an `SP` that is not
   a pointer gets stuck, and in CompCert it doesn't. Compiled code never gets
   there: that is part of what is proved, since a stuck state is a behavior
   that goes wrong.
3. **Freeing a frame** (`Pfreeframe`). CompCert frees bytes 0 to `sz` of the
   block that `SP` points to. Here they are counted from `SP`'s offset, which
   is 0 in compiled code, and an empty frame is not freed, which changes
   nothing: there is no byte to free. On the machine it is an addition to
   `SP` in both.
4. **Calls out of the program.** In CompCert, a step runs a library function
   by its specification. Here only the runtime functions and builtins are
   such steps. A call of an external function (`EF_external`) hands the
   registers and the memory to the environment, and gets them back. The
   units answer their MMIO functions there. In whole programs the environment
   does for library functions what CompCert's step does: the result in its
   register, the caller-save registers undefined, a jump to `X30`
   (`env_asm`).
5. **Entry.** A module is entered at a function of its own, with any
   registers in which `SP` and `X30` are defined. A whole program starts as in
   CompCert (null `X30`), except that `SP` points to an empty block instead
   of being null (`start_asm`), because of point 2.

Points 2 to 5 are the changes that CompCertO made to `x86/Asm.v`, word for
word where the CPUs agree. `Asmgen.v` is CompCert's, up to the names of two
variables.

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
| `ursa/arch/<cpu>/UrsaReadInstr.v` | an instruction depends on the bits of its operands (for `ursa_any_strategy`) |
| `ursa/arch/<cpu>/UrsaCpuName.v` | the instance |

`ursa/theories-oc` has the x86-64 copies of the files of `ursa/arch`
(`dune test` compares them). `UrsaCpu.configured` is the instance for the CPU
that CompCert is configured for; its proof is the same text on both.

`aarch64/Asmrel.v` lacks the simulation of assembly by itself under any
memory relation, which `x86/Asmrel.v` has. It would need `symbol_low` and
`symbol_high` to respect the relation. No theorem uses it: under memory
extension, which they need, `Asmselfsim.v` has it.

## Barriers

`ursa_processor` assumes that the memory behind the units' port is what the CPU sees when the CPU is at a register of a unit, and that
the CPU sees that memory after a read ([correctness.md](correctness.md) §6b). An ARM CPU can reorder, so the MMIO
functions of a board ([ursa_mmio.c](../ursa/board/ursa_mmio.c)) need barriers
([ursa_barriers.h](../ursa/board/ursa_barriers.h)):

| where | AArch64 | RV64 | why |
|---|---|---|---|
| before a write; needed for START and RESUME | `dmb osh` | `fence rw,o` | the unit sees what the CPU stored, and what the CPU loaded before doesn't come from the unit |
| before a read | `dmb osh` | `fence rw,i` | what the CPU stored since the last write is there, too. No unit uses it (it is the frame of the function that reads), but the theorem's rule is about the whole memory |
| after the read of the status | `dmb oshld` | `fence i,rw` | the CPU sees what the unit stored, and doesn't store over what the unit still reads |

The first is stronger than Linux' `writel()`, which orders only the CPU's stores
(`dmb oshst`): the CPU can then still be loading a word that the unit writes.

[litmus.py](../ursa/tests/litmus.py) asks herd7, with the CPUs' own memory models: the six
ways in which an access of the CPU and one of the unit can cross are impossible with these
barriers, and each weaker barrier lets one through. In it the unit is a second
observer that does its accesses in order, and the registers are ordinary memory, which has less
order than device memory. The barrier before a read is not in it. It says nothing about caches: the unit's port has to be
coherent. No theorem is about this: that these six shapes are all that can go wrong is an argument, and not
proved. The functions have not run on a board.
