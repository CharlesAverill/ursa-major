# CompCert's assembly next to a real instruction set

`ursa_processor` is about any processor that implements CompCert's assembly semantics (`implements`, [correctness.md](correctness.md) §6b). That a real CPU does is assumed.
This is a test of it for RISC-V: the assembly semantics and [RISC-V's official simulator](https://github.com/riscv/sail-riscv) run the same program, step by step.

**What is compared.** [IsaCheck.ml](../ursa/isa/IsaCheck.ml) runs `Asm.exec_instr`, the function that the theorems are about, extracted from Rocq. The compiler puts a label before each instruction of
the assembly program, since CompCert's last pass makes several machine instructions of some. After each step it compares with the simulator's log:

- the pc;
- each register that has a value, with the word that stands for it;
- each word that the machine wrote to memory; at the end, all of the memory in use.

These are points 1 and 2 of `implements`. Points 3 and 4 are about accesses to units, and are not tested here.

## What came out (2026-12-29, simulator 0.17.1)

**One thing differs: saved return addresses.** In the semantics a return address is a function and a number of instructions, and on the machine it is the address of a byte. `implements` asked for
the first in memory, so no real CPU met it. `ursa_processor_real` is the repair ([correctness.md](correctness.md) §6b). The check translates these addresses, and counts them.

With that, all is the same:

| program | steps | registers compared | writes compared |
|---|---|---|---|
| [boot.c](../ursa/isa/boot.c), one signature of the [boot loader](boot.md), all in software | 23,323,060, to the end | 722,922,578 | 921,361 |
| 31 of the 34 programs of tacle-bench's `kernel` and `sequential` that are one file | 34,044,860; two stop at 12 million instructions of the machine | 1,045,339,925 | 1,511,102 |

In the other three the semantics stops, which means that the program does something that C leaves undefined. `iir` reads a `volatile` array through an ordinary pointer. `huff_enc` reads through a null pointer that
it loaded. `epic` stops at a load; we did not find out why. The theorems say nothing about such programs.

The check notices errors: six changes of the machine code of a small program (a wrong operation, a wrong branch, a return address saved in the wrong place...) were all found.

**What it doesn't say.** It is a test, of these runs, on one of the three CPUs. The value of a load of a `volatile` variable is taken from the machine. Floating-point registers are not compared, only
what is stored from them. A symbol's address in two halves is compared when it is complete.

## A proof, begun

[riscv-coq](https://github.com/mit-plv/riscv-coq) is a model of RISC-V in Rocq, by MIT. [Instr.v](../ursa/isa/riscv-coq/Instr.v) relates it to CompCert's semantics, instruction by instruction (2026-12-30):

`alu_ok`: if the registers of the two agree and `exec_instr` makes a step, then `execute` of riscv-coq makes one, and the registers agree again. *Agree* means that a word is the number, with its
sign if it has 32 bits, or the address of the pointer.

It is proved for 36 forms: moves, and 32 and 64-bit add, subtract, and, or, xor, shifts and 32-bit set-less-than. In the assembly of `boot.c` they are 1,066 of 1,586 instructions.

This is **not** yet a proof that a RISC-V processor meets `implements`. Missing: loads and stores, branches, jumps and calls, the pc and how instructions lie in memory, 64-bit comparisons, multiplication, the assembler's
encoding, and the accesses to units. `sh ursa/isa/riscv-coq/build.sh DIR` checks what there is. It needs clones of riscv-coq and coqutil in DIR.

## How to run it

```
dune build @riscv64                          # needs riscv64-linux-gnu-gcc
sh ursa/isa/build.sh DIR                     # a copy of the compiler with the check
SAIL=.../sail_riscv_sim sh ursa/isa/run.sh DIR/compcertoc/ccomp ursa/isa/boot.c
```

The simulator does about 80,000 instructions a second, so `boot.c` takes ten minutes. Without a limit on the instructions (`LIMIT`, 12 million by default) it runs to the end: `LIMIT=30000000`.
