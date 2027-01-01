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

**Comparisons and branches,** `cmp_ok` and `branch_ok` ([Branch.v](../ursa/isa/riscv-coq/Branch.v)): 4 forms of 64-bit set-less-than, the 12 conditional branches and the jump to a label. Two addresses compare as their pointers do.

**A clock cycle,** `step_ok` ([Step.v](../ursa/isa/riscv-coq/Step.v)): the machine fetches the word at its pc from its own memory, decodes it and executes it, and is again where CompCert's semantics is: registers, memory, pc, and
the code still in its place. This is for all 67 forms above.

**Calls, frames and constants** ([Call.v](../ursa/isa/riscv-coq/Call.v), [Frame.v](../ursa/isa/riscv-coq/Frame.v), [Rest.v](../ursa/isa/riscv-coq/Rest.v)): the return address that a call leaves is the address of a byte, and that is what
the real image has. A new frame is three cycles, the address of a variable and a constant are two, and a label is none.

**Runs,** `run_ok` ([Program.v](../ursa/isa/riscv-coq/Program.v)): if CompCert's semantics runs instructions of the program from one state to another, then the machine gets from a state that matches the first to one that matches the second,
in some number of cycles. This is for 86 forms of instructions, which are all that the software of the boot loader uses.

Next to circuits a pointer to code can have a second form: a word from a unit that is read as one is the function's address and a number, and not the address of a byte. The proofs allow both forms, and `run_ok` is for software alone, where the second doesn't occur (`calc`).

What `run_ok` assumes:

- *The assembler and the linker* (`laid_program`): the words in memory decode to the instructions, and the addresses in them are right. This is checked for a binary, see below.
- *Each state of the run* (`ok_state`): a new block is below the stack pointer, in memory that the machine has, and apart from the code. There is no arithmetic with pointers to code, and calls go to code. The pointer that a frame has saved is still that of the caller when the
  frame ends. CompCert's semantics loads this pointer, but the instruction that is printed is an addition. In CompCert nothing proves that these are the same, since the last pass (`Asmexpand`) is not verified. The runs on the simulator compare the stack pointer after each step.
- *No compressed instructions,* which riscv-coq doesn't have. The programs of the simulator runs above have them.

**The layout of a binary,** `check_ok` ([Check.v](../ursa/isa/riscv-coq/Check.v)): a function that looks at the words of a binary and the addresses of its instructions. If it says yes, then `laid_program` holds. The proof uses no axioms.
Extracted and run on the software of the boot loader ([laid.sh](../ursa/isa/laid.sh)), it says yes for all 1,664 instructions of its 11 functions, in 0.1 seconds. Of 150 binaries with one bit of the code changed at random, it refused all.

It also says yes for the boot loader with its hash chains as a circuit (`UNITS=1`, 2026-12-31), next to the functions of [ursa_mmio.c](../ursa/board/ursa_mmio.c): 1,486 instructions by default, 1,301 with `-fhw-fast`. For these functions it checks what `placed_in` asks: their addresses are apart from each other and from the program's code, multiples of 4, and not 0. That part is a few lines of OCaml and not proved. Again it refused 150 of 150 changed binaries, and two where the addresses of these functions were wrong.
Trusted are the extraction, and the few lines that read the binary and the table of symbols.
This same binary, which has no compressed instructions, also ran on the official simulator to the end: 23,323,060 steps, all the same.

## How far the conditions hold

With the check of `build.sh` (MIT and RVP set) the comparison with the official simulator also tests the conditions of `ok_state` at each state (2026-12-31). For the boot loader's software, all 23,323,060 steps of it, and 32 of the 34 programs of tacle-bench, up to 3 million instructions each, none fails. The other two, `iir` and `huff_enc`, stop at undefined behavior before that.
(One condition is about the return from `main`: here `main` returns to the start code, and in the theorem to address 0.)

What is missing is proofs for instructions. Of the 28,638 instructions in the boot loader and the 34 programs, compiled with `-fpic`, 94% have one (without it, 87%: then CompCert splits the address of a global variable into two halves, which has no proof). Five programs have it for every instruction: the boot loader's software, `bsort`, `jfdctint`, `bitonic` and `md5`.
Nine more need only built-in functions (a `volatile` access is one). The rest is mostly floating point.

This is about software. Next to circuits only the accesses to saved registers are tested, on x86-64 (below).

**Does a C program touch saved registers?** `ursa_processor_real` and `riscv_runs` stop if a circuit does, and that it can't happen is not proved: CompCert's theorem doesn't say where saved registers are, and a proof would go through its whole back end. A circuit makes the accesses that its C function would make.
So the check looks at each load and store of the C program's own, in software, and at what is in memory there (2026-12-31). In the same runs there are 5,761,441, of which 2,792,394 are the boot loader's, and none is to a byte of a saved register, as [View.v](../ursa/isa/riscv-coq/View.v) defines them.
The compiler's own code loaded saved registers 61,733 times in these runs, and a wrong program that reads its return address through a pointer is found. This is a test: it says something about these runs.

**Does a circuit?** (2027-01-01) On x86-64 [saved.h](../ursa/tests/saved.h) looks at the accesses of the circuits themselves, while the software runs as machine code. When the CPU is at a unit, it goes through the stack up to `main`, and lists each slot with a return address, a saved register or the
link to the caller's frame. Each access of the circuit is compared with the list.

| runs | accesses of circuits | on the stack | to such a slot |
|---|---|---|---|
| the corpus (docs/fuzzing.md), one function as a circuit, 1,743 configurations, `-fhw-fast`, C++ model of the circuits | 2,730,497,638 | 500,177,623 | 0 |
| the boot loader, its hash chains as a circuit | 1,248 | 1,248 | 0 |
| the same on the printed Verilog with the wrapper, in Verilator: the 1,727 configurations that finished | 2,577,910,639 | 310,372,626 | 0 |
| all of Monocypher in hardware, on the printed Verilog ([evaluation.md](evaluation.md), 12) | 9,658,795 | 9,231,966 | 0 |

On the Verilog the wrapper's bus is watched: there a load is one or two words of 8 bytes, and each byte of a store counts as an access. So the two numbers for the corpus can't be compared.

The control is a program in which a circuit goes past the ends of its caller's array: all reads and writes of a slot are found. `ursa/tests/saved.sh` runs the control and the unit tests, as part of `dune test`. Limits: in 455 of the 1,743 configurations the program never gets to a unit, and in 295 more the unit makes no access to memory; 1% of the walks stop early, at a function of the C library
that calls back (`qsort`), which the theorems exclude anyway; and it is x86-64, not RISC-V. Again this is a test, and no proof.

## Next to the circuits

`riscv_runs` ([Choose.v](../ursa/isa/riscv-coq/Choose.v), 2026-12-31) is about a C program that is compiled for RISC-V with some functions as circuits. riscv-coq's machine runs the software, one cycle at a time, next to the netlists of the units and their wrappers.
The units read and write the machine's own memory. The clocks of the machine and of the units go in any order, and the bus answers when it wants.

If the machine returns from `main`, the C program can end with the same number and the same events. Until then the C program can have the events so far, and the machine always has a next cycle, or it is at an access to a unit or at a function of the C library.
Events are calls of library functions, such as `printf`, with arguments and results (2027-01-01; before, the theorem stopped at the first such call). If the C program shows a pointer to a global variable, the machine shows its address (`same_trace`).
If the machine runs for ever, the C program can run for ever, too (2026-12-31). This is for fair runs (`rv_fair`, [Follow.v](../ursa/isa/riscv-coq/Follow.v)): again and again the CPU has a cycle if it is not at a read of a unit, a read is accepted, no write waits for the response to the last one,
a wrapper that has accepted a read has a clock cycle, and the memory's bus has done what a wrapper wants. So a program that can only end doesn't hang in a fair run. That each start has a fair run is proved for the main theorem's system, and not for this one.

This holds up to the first state at which one of these is so (`stop`, [Follow.v](../ursa/isa/riscv-coq/Follow.v)):

- the program is at an instruction without a proof, or `ok_state` above doesn't hold;
- a unit has an access to a byte where a function has saved a register: a return address, or a number of 32 bits in 64. 64-bit numbers and pointers to data don't count, since the machine has them as the theorem's memory does
  (`plain` in [View.v](../ursa/isa/riscv-coq/View.v)). Until 2026-12-31 every pointer in memory did, and this page did not say so: the theorem stopped at the first pointer that a circuit loaded;
- there is no room for a block of memory: under the stack pointer the machine has no memory, or it is in use.

The state is that of the machine, and it is one that the program's own run gets to. That none of these happens is not proved.

**Where the blocks are.** CompCert's memory has blocks, and the theorems have a map from blocks to addresses that is there before the run. A machine puts a new frame where its stack pointer is, during the run. Here this is proved, too: which blocks are made, and when, depends only on the run of the machine
(`blocks_at`, [Follow.v](../ursa/isa/riscv-coq/Follow.v)), so each run has a map that puts every frame where the stack pointer is, less the frame's size (`chosen`). The theorem says that there is a map, with the linker's addresses for what is there at the start, and is about the run with this one.
For `ursa_processor` the same step is an argument in prose.

The proof doesn't go through `implements`. That definition asks a processor to go along with every way to read a word from a unit, as a number or as a pointer, and a machine has one word. Instead the machine goes along with the one run that the proof of
`ursa_processor` constructs for the hardware, and that run says how each word was read and what each unit stored.

What is assumed besides `laid_program`, which now is about the software around the units:

- *What an access does* (`back_read`, `back_write` in [Board.v](../ursa/isa/riscv-coq/Board.v)). It is one step here: the function for it returns with the word, the memory is the one behind the units' port, and the stack pointer and s0 to s11 are as they were, as the calling convention says. Of the other registers nothing is assumed. In reality it is a small C function with a load or
  a store and barriers, and it also writes to the stack below the stack pointer, which `back_write` leaves out.
- *Where things are* (`placed_in`, [Riscv.v](../ursa/isa/riscv-coq/Riscv.v)): the functions for the accesses are apart from each other and from the program's code, and where a frame is made there is no other instruction, and no second or third word of one. `laid.sh` checks this for a binary; the boot loader passes.
- *What the C library does* (`lib_right` in [Board.v](../ursa/isa/riscv-coq/Board.v), 2027-01-01). A call of a library function is one step, from its entry to its return. Where CompCert's semantics has a result for the call, the machine's registers, memory and events after it are those of one that the semantics has,
  and the function makes no new block of memory that the program sees. So `malloc` is not covered. `ursa_processor` assumes the same of the library, in the definition of a processor. The functions of the library are apart from the program's code, which `laid.sh` checks, for those that are in the binary.
- *The start* (`rv_start`): the program is in memory, the machine is at `main`, and the netlists are after a reset.

Not covered are division, jump tables, built-in functions (also `volatile` accesses), floating point, library functions that make new memory or call back, and the circuit for several reads in flight.

`sh ursa/isa/riscv-coq/build.sh DIR` checks all of this, in a few minutes. It needs clones of riscv-coq and coqutil in DIR. The axioms are those that the build allows for `ursa_processor`.

## How to run it

```
dune build @riscv64                          # needs riscv64-linux-gnu-gcc
sh ursa/isa/build.sh DIR                     # a copy of the compiler with the check
SAIL=.../sail_riscv_sim sh ursa/isa/run.sh DIR/compcertoc/ccomp ursa/isa/boot.c
```

The simulator does about 80,000 instructions a second, so `boot.c` takes ten minutes. Without a limit on the instructions (`LIMIT`, 12 million by default) it runs to the end: `LIMIT=30000000`.
