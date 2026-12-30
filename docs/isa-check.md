# CompCert's assembly next to a real instruction set

`ursa_processor` is about any processor that implements CompCert's assembly semantics (`implements`, [correctness.md](correctness.md) §6b). That a real CPU does is assumed.
This is a test of it for RISC-V: the assembly semantics and [RISC-V's official simulator](https://github.com/riscv/sail-riscv) run the same program, step by step.

**What is compared.** [IsaCheck.ml](../ursa/isa/IsaCheck.ml) runs `Asm.exec_instr`, the function that the theorems are about, extracted from Rocq. The compiler puts a label before each instruction of
the assembly program, since CompCert's last pass makes several machine instructions of some. After each step it compares with the simulator's log:

- the pc;
- each register that has a value, with the word that stands for it (a 32-bit number with its sign);
- each word that the machine wrote to memory, byte by byte; at the end, all of the memory in use.

These are points 1 and 2 of `implements`. Points 3 and 4 are about accesses to units, and are not tested here.

## What came out (2026-12-30, simulator 0.17.1)

**Two things differ in what functions save on the stack.** *Return addresses:* in the semantics a return address is a function and a number of instructions, and on the machine it is the address of a byte. `implements` asked for
the first in memory, so no real CPU met it. `ursa_processor_real` is the repair ([correctness.md](correctness.md) §6b). The check translates these addresses, and counts them.

*Numbers of 32 bits:* a RISC-V register that holds one has its sign in the upper half, and a function that saves the register writes all 64 bits. The image of `implements` has zeros there. For a negative
number, four bytes differ. `ursa_processor_real` covers this as well, since the two memories may differ in any set of bytes.

This second one was found on 2026-12-30 by the proof below. The first version of this page said that only return addresses differ. The check had compared only the lower half of 32-bit numbers, so it could not see it. It now compares
all bits of the registers, and memory byte by byte, and counts these cases. All runs in the table are with the new check.

With that, all is the same:

| program | steps | registers compared | writes compared |
|---|---|---|---|
| [boot.c](../ursa/isa/boot.c), one signature of the [boot loader](boot.md), all in software | 23,323,060, to the end | 722,001,531 | 921,361 |
| 31 of the 34 programs of tacle-bench's `kernel` and `sequential` that are one file | 33,912,193; `md5` and `mpeg2` are cut off after about 6 million | 1,039,860,466 | 1,492,812 |

Saved negative numbers of 32 bits are in one of these programs, with 7,548 bytes in all.

In the other three the semantics stops, which means that the program does something that C leaves undefined. `iir` reads a `volatile` array through an ordinary pointer. `huff_enc` reads through a null pointer that
it loaded. `epic` stops at a load; we did not find out why. The theorems say nothing about such programs.

The check notices errors: six changes of the machine code of a small program (a wrong operation, a wrong branch, a return address saved in the wrong place...) were all found.

**What it doesn't say.** It is a test, of these runs, on one of the three CPUs. The value of a load of a `volatile` variable is taken from the machine. Floating-point registers are not compared, only
what is stored from them. A symbol's address in two halves is compared when it is complete.

## A proof, begun

[riscv-coq](https://github.com/mit-plv/riscv-coq) is a model of RISC-V in Rocq, by MIT. [Instr.v](../ursa/isa/riscv-coq/Instr.v) relates it to CompCert's semantics, instruction by instruction (2026-12-30):

**Arithmetic,** `alu_ok`: if the registers of the two agree and `exec_instr` makes a step, then `execute` of riscv-coq makes one, and the registers agree again. *Agree* means that a word is the number, with its
sign if it has 32 bits, or the address of the pointer. There must be no addition to a pointer to code.

It is proved for 36 forms: moves, and 32 and 64-bit add, subtract, and, or, xor, shifts and 32-bit set-less-than. 

**Loads and stores,** `mem_instr_ok` ([MemInstr.v](../ursa/isa/riscv-coq/MemInstr.v)): the 14 integer forms, with an offset as a number. If the bytes of the machine are the *real image* of CompCert's memory ([Real.v](../ursa/isa/riscv-coq/Real.v)), they are again after the instruction. The
real image has saved numbers with their sign and return addresses as addresses of bytes, so it is what a RISC-V machine has. The addresses in use must have memory, and blocks of functions can't be read or written.

Together these are 50 forms. About 90% of the lines in the assembly of `boot.c` (1,434 of 1,586) are such instructions. Some of these lines are parts of larger forms, like the one that makes a stack frame, and those are still to do.

This is **not** yet a proof that a RISC-V processor meets `implements`. Missing: branches, jumps and calls, the pc and how instructions lie in memory, 64-bit comparisons, multiplication, the assembler's
encoding, and the accesses to units. `sh ursa/isa/riscv-coq/build.sh DIR` checks what there is. It needs clones of riscv-coq and coqutil in DIR.

## How to run it

```
dune build @riscv64                          # needs riscv64-linux-gnu-gcc
sh ursa/isa/build.sh DIR                     # a copy of the compiler with the check
SAIL=.../sail_riscv_sim sh ursa/isa/run.sh DIR/compcertoc/ccomp ursa/isa/boot.c
```

The simulator does about 80,000 instructions a second, so `boot.c` takes ten minutes. Without a limit on the instructions (`LIMIT`, 12 million by default) it runs to the end: `LIMIT=30000000`.
