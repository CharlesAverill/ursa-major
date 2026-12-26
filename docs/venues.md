# Publication venues for Ursa Major

Ursa Major sits between verified compilation (PL/formal methods),
hardware/software co-design (architecture), and hardware design
automation (EDA). Each venue below has a note on fit and on what a paper
there would need to emphasize. Submission months are typical and shift
from year to year: check each call for papers.

## What a paper can claim (2026-12-25)

**The thesis: a compiler can move functions of a C program into hardware, and
prove that the whole program still does what its source does.** The whole program
is the CPU's code, the circuits, and what passes between them: arguments, memory,
calls back to the CPU. The theorems hold for three CPUs and go down to netlists.
That the functions don't have to be rewritten is a property of the compiler, and
follows from the calls back. It isn't a claim about speed: unchanged code gets slower.

Until 2026-12-25 the thesis was "without rewriting". Thirteen reviews in the
style of a program committee asked what such a circuit is good for, and
measuring gave no answer (below, "The position"). [models.md](models.md) says
which system each theorem is about.

### Contributions

1. **A theorem about the whole program next to its generated circuits.**
   `ursa_processor` ([UrsaProcessor.v](../ursa/theories-oc/UrsaProcessor.v)): on any processor that implements
   CompCert's assembly (x86-64, AArch64 or RV64), next to the netlists of the program's units and of their wrappers
   and the memory that they load from and store to as bytes, the compiled program does what the
   CompCert C source does, in finite runs, and in infinite ones if the bus answers. It joins
   CompCert's compiler on open programs (CompCertOC), a verified HLS pass and
   Kôika's verified compiler to netlists. No step alone is new in kind. The processor has
   words in its registers and its own view of the memory, and what is asked of both is a definition in Rocq
   (below, "What a real CPU has to do"). `ursa_main` is the same with CompCert's assembly semantics as the CPU: there a
   strategy says which words are addresses, one exists with which nothing gets stuck, and a run under any
   other does only what the source does. What it leaves out: floating point in a unit,
   the default setting, programs built in parts, libraries that call back, and a CPU that polls. For each there is a
   theorem that says less (the table under "What it does not claim").
2. **A proof of upcalls, with re-entry.** The idea is not new: Comrade (2007)
   and Nymble (2013) call it software services
   ([related-work.md](related-work.md)). A hardware function can stop
   anywhere, have the CPU execute an instruction for it, and go on. The
   instruction can be a call that comes back into the same unit.
   - `ursa_split_correct` and `ursa_split_fast_correct` prove the stub and
     the unit; `ursa_open` carries that to assembly and circuits, with an
     environment that calls back.
   - That it is needed: the first version was wrong. The fuzzer found it on
     CompCert's `fib.c` ([fuzzing.md](fuzzing.md)).
   - How often it is needed: 20 of the 1230 functions that ran entered their own unit again, all by recursion
     ([evaluation.md](evaluation.md) §10.2). 670 needed the CPU to do a call.
   - `ursa_hardware` covers recursion, but not a library function that calls
     back: there, library functions return without doing so.
3. **How the CPU may read a device's words, without a change to the compiler.** `any_strategy`: for any
   device on bits, if one way to read its words as numbers or addresses is right, then under every other the program does
   only what its source does. Our units are one instance. A DMA engine with a driver, for any
   program that calls it, is another (`dma_any_strategy`, on x86-64, from assembly). CompCertCast solves the
   problem inside the compiler; this is a way around it (below).
4. **An evaluation: how much C it holds for, whether it is right, and what it costs.**
   - How much C moves unchanged: 1571 of a corpus's 1573 functions compile in the time limit; with
     inlining, 48% never need the CPU, and the rest call it. Vericert accepts
     118. Bambu refuses 103. With a script that passes global variables as pointers, it keeps the
     meaning of 1344 (85%), and 123 (8%) mean something else next to software: `printf`,
     the heap, function pointers. (Without the script, 599.) Of 350 that were run
     call by call against the C, Bambu's circuits agree on 315 with the script,
     and Ursa Major's on 349 (the other is undefined behaviour in the C). Four of
     Bambu's are wrong code. The other differences are how Bambu is meant to work
     ([evaluation.md](evaluation.md) §8, §9).
   - How much of the work moves: with inlining, half of the 1236 functions that were
     run do at least 99% of it in the unit, two thirds at least half. And whether it pays:
     no unchanged function beats a Cortex-A53, by an order of magnitude, and SHA-3 did not
     get there in five small steps ([evaluation.md](evaluation.md) §10).
   - Testing of what is trusted: 1743 configurations of 96 programs, on the
     Cuttlesim models and on the generated Verilog, with no wrong output.
     It found errors in Kôika's Verilog printer and in our bus wrapper
     ([correctness.md](correctness.md) §6).
   - Against Vericert on its own 27 programs, and Bambu
     ([comparison](../comparison/README.md)).
   - One kernel, written to suit a unit, that wins by estimate
     ([performance.md](performance.md)).

**An extension, not a contribution of its own weight.** The same model has
clock cycles, so timing can be stated in it: `ursa_board_ct` says that a call
of a unit that a proved checker accepts looks the same on the bus for all
secrets. It is about units that never call the CPU, and about the unit's side
of one call ([constant-time.md](constant-time.md)). A section of the paper at
most.

### What doesn't follow from composing known parts

Take CompCertOC, a verified HLS and an interface for software services, and compose their
theorems. Two things are missing, and they are the technical center of the paper:

- **One unit, many activations.** The unit's registers are the state of a device, and not of a
  call. While a call waits for the CPU, the CPU can start the same unit again. So the stub's
  frame and the unit's registers together stand for the frame of the source function, and which part
  is where changes at each upcall. The invariant is about a stack of activations over one register file
  (`UrsaSplitproof.v`, `UrsaSplitFastproof.v`), and a simulation of the unit alone, as
  Vericert's, has no place for it.
- **Bits against values.** The next section. An HLS that is proved without a CPU never gives a pointer back
  to code that has a block memory model.

The rest is composition: a lot of proof, and not new in kind.

### Bits against values: the idea that others could use

A verified compiler reasons about values: a pointer is a block and an offset. A
circuit has bits. Where the two meet, somebody has to say which words are
pointers. Two known ways out are to rebuild the compiler's memory model so that
integers can be pointers, or to assume that the bus knows. Ours leaves the compiler's
proofs alone:

1. The hardware computes on bits only. The CPU's model reads a word from it with a
   *strategy* that says whether it is a number or an address, and of what.
2. Prove that one strategy exists with which the whole system does what the source
   does and is never stuck for a wrong reading (`ursa_words`, `ursa_board`).
3. Prove that two readings of the same bits make the same step, for each
   instruction of the CPU (`exec_same`, `move_same`). So the strategy
   can't steer the program: under any other, a run does only what the source does,
   until the assembly semantics is stuck for a wrong reading, which no processor is
   (`ursa_any_strategy`; `ursa_any_strategy_endless` for fair infinite runs, in which it isn't stuck).

Step 3 needs that undefined values keep their bits. In the obvious model, where an
undefined value stands for any word, it is false (`lost_write`). It costs about 2,500
lines, 170 to 190 of them for each CPU, and changes nothing in CompCert's passes.
It works for any device that is handed addresses by code from a
compiler with a block memory model (`any_strategy`), and our units are an
instance. A DMA engine with a driver in assembly is another
(`dma_any_strategy`), for any program that calls the driver; its source is
assembly and not C ([devices.md](devices.md)). 1,353 of the lines are about the CPU only.

**The closest work is CompCertCast** (POPL 2025; [related-work.md](related-work.md)). It takes the first way out: it
replaces CompCert's memory model, and its assembly has only integers in registers and memory. There
a word from a device needs no reading at all. It also has the observation that two readings of one word can't
give two different results, for binary operators. So this section can't claim the problem or that observation. It can claim
a proof that comes after an unchanged compiler, and the theorem for any device. That is why it is a contribution
of the paper and not its thesis.

What is not new either: to pick the reading of an integer that makes the program defined is how
the C and C++ committees want to treat casts (PNVI-ae-udi;
[related-work.md](related-work.md)), and concrete addresses under a block model
are CompCertS's and the quasi-concrete model's.

### Not contributions

A reviewer will say these, so the paper should say them first.

- **Upcalls as an idea.** They are the software services of Comrade and Nymble.
  So is the reason for them: a program that always runs, while it moves to
  hardware piece by piece ([heterogeneous-compilers.md](heterogeneous-compilers.md)).

- **The free clock of default units.** Their cycles can come at any moment
  between the CPU's steps (`ursa_free_clock` in
  [UrsaClock.v](../ursa/theories-oc/UrsaClock.v)). But such a unit shares
  nothing with the CPU while it runs, so its cycles commute with the CPU's
  steps (`ncyc_noext`). Units that share memory run only while the CPU waits.
  Silver Oak's machine also runs a device for any number of cycles per
  instruction ([related-work.md](related-work.md)).
- **`device_lift` is a small theorem.** It passes a device's state in
  queries and replies, as CompCertO passes memory, and its proof is short.
  CompCertO's paper already sketches a driver and a network card as
  components. `ursa_hardware` does not use it; `ursa_open` does.
- **The theorems over all settings are case splits** over two proofs, one
  for each way to make a unit. They make the claims easier to read.
- **The HLS scheme is Vericert's**: a state machine with a datapath from
  CompCert's RTL. So is checking a schedule by validation.
- **Kôika's compiler to netlists and CompCertOC are used**, not made here.

### What it does not claim

- **A setting that is both proved and useful.** This is the main gap:

  | setting | proved | useful |
  |---|---|---|
  | default | yes, on its own clock | no: by estimate it loses to software on every workload of the suite |
  | `-fhw-fast` with its verified options | yes, clocked while the CPU waits | estimates: SHA-3 chains 3.6× faster than a Cortex-A53 core (median seed; the clock is that of another FPGA than the A53's), and 2.0 to 2.9× with 16 or more hashes per record loaded from memory |
  | the same, with calls to the CPU | yes | one estimate: pays off from about 7 hashes per call. A unit that returns at each checkpoint was not compared |
  | `-fhw-memport` | no | faster than the others, and still behind software |

  The theorems hold for AArch64, the A53's instruction set, but its caches
  and memory order are not in them ([arm.md](arm.md)). Against an
  i7-9700K the SHA-3 unit is still slower (0.37 µs against 0.28).
- **Speed close to other HLS.** On 136 functions without calls to the CPU,
  Bambu needs half the cycles, with a slower memory. For the same SHA-3 source
  its circuit was 2.3× faster, with 40% of the LUTs. With `-fhw-simp
  -fhw-cut-loops` it is about 1.1× faster, with 67% of the LUTs, but ours then only
  routes with other settings of the router ([performance.md](performance.md)). Vericert takes 2.07× the
  cycles of Ursa and 1.39× the time, but only if Ursa's memory answers four
  loads in one cycle, and Ursa needs 3.7× the LUTs. Of the 27 PolyBench
  designs, 5 don't route; with the two options above and the other router
  settings they do.
- **A benefit from upcalls or shared memory**, other than accepting more
  programs (counted below).
- **The strongest theorem for every program.** `ursa_board` is about whole
  programs, without floating point in the units, and whose library functions don't
  call back. A program of several files has to be compiled at once
  (`-fwhole-program`). That covers 76% of the corpus's functions; 13% have floating point,
  and 11% are OpenSSL's, which is built file by file
  ([evaluation.md](evaluation.md) §8).
- **A verified system on a board.** The CPU is CompCert's assembly
  semantics. The bus, the memory system, the FPU and the Verilog printer are
  trusted. The boards have ARM or RISC-V cores. The theorems cover
  both, without their memory orders ([arm.md](arm.md), [riscv.md](riscv.md)).
- **Concurrency.** While a `-fhw-fast` unit runs, the CPU waits: for a held
  read of the unit's status, up to 70 µs at 60 MHz, without interrupts. With `ursa-hwgen -poll` it
  makes short reads instead, and can take interrupts between them (`ursa_board_polling`; infinite runs: `ursa_polling_runs`;
  [polling.md](polling.md)). In both a unit is a synchronous
  coprocessor, and the CPU is its server for calls and I/O. A CPU and an
  accelerator that work on the same memory at once, which other heterogeneous
  systems are built for, are not covered. The proof forces this: C has one
  thread, and the source says in which order memory is used. A unit that
  overlaps with the CPU needs an argument that they touch different memory.
- **Overlap, on-chip memory or pipelines.** No verified unit has a memory of its own, or a pipeline.

What each of the main theorems asks for, beyond a source that doesn't go wrong:

| theorem | runs | setting and program | assumes |
|---|---|---|---|
| **`ursa_processor`** | finite; infinite, if the CPU, the clocks and the bus go on and there is room | `-fhw-fast` without floating point; whole programs | library functions return without calling back; the checks that `ursa-hwgen` makes; `implements`, and that the memories are the same at the CPU's accesses to a unit |
| **`ursa_main`** | finite; infinite, if the CPU, the clocks and the bus go on | `-fhw-fast` without floating point; whole programs | library functions return without calling back; the checks that `ursa-hwgen` makes (`bus_ok`, `reqs_ok`, `no_fpu`, `wrap_ok`, `single_ok`); `code_apart` and `respects` |
| `ursa_hardware` | finite | every proved setting; whole programs | library functions return without calling back |
| `ursa_board` | finite | `-fhw-fast` without floating point; whole programs | the same, and three checks of the design that `ursa-hwgen` makes (`bus_ok`, `reqs_ok`, `no_fpu`) |
| `ursa_board_endless` | infinite | the same | the same, and that the CPU, the clocks and the bus go on |
| `ursa_any_strategy` | finite | the same | the same, and `code_apart` and `respects` |
| `ursa_any_strategy_endless` | infinite, fair | the same | the same, and `code_apart` and `respects` |
| `ursa_open`, `ursa_open_backward` | | open programs: a library may call back, as `qsort` does with a comparator in hardware | no wrapper and no flat memory in the model |

`code_apart` (instructions and functions have different addresses, and not 0) is for the linker to keep.
`respects` (what a function does depends on the bits of its arguments) is proved for `memcpy`, `malloc`, `free` and
the compiler's built-in functions (`defined_respects`). For other library functions, inline assembly and volatile
accesses the integrator has to believe it.
"The hardware" in all of them is a model: CompCert's assembly and Kôika's netlists. In `ursa_processor` and `ursa_main` the wrapper is a netlist, too, and in the
other theorems of the table a state machine or not there. `ursa_board_polling_net` is `ursa_board_polling`
with the netlists of the wrapper and the poller (finite runs). `ursa_main` is for every order of the loads that the Verilog can have;
that the text is connected as in the theorem is trusted ([correctness.md](correctness.md) §6a).

**The memory.** In `bstep` (`UrsaBoard.v`) and in `ursa_main`, a step of the CPU puts its memory into the flat one: a rule of the model, and an
assumption about the board. `ursa_processor` has two memories, the CPU's view and the one behind the units' port, and assumes that they are the same when the CPU is
at a register of a unit, and that the CPU sees the port's memory after a read. At other times the port's memory can be anything. The
runtime's barriers and a coherent port are for that. It is still an assumption: there is no model of a cache, and address translation is that both have the same addresses.
What is proved is what goes on in between: that a unit's stores through its wrapper leave the port's memory equal to
what the CPU's memory is after them, and that its loads get the right bytes.

**What a real CPU has to do.** CompCert's assembly has values, and a processor has bits. `ursa_processor` is about any
processor that `implements` the assembly semantics, a condition in Rocq ([correctness.md](correctness.md) §6b): *in each step that
the assembly defines, under any reading of the words that came from a device, the processor ends with bits that fit the
result.* This is what CompCert's users assume already, except for "under any reading". `exec_same` proves that if two readings both
define a step, there are bits that fit both results, and `bits_cpu_implements` that a processor like that exists. That a given
core is one is not proved, and nobody has proved it of CompCert's assembly for a core.

| what holds | theorem |
|---|---|
| any processor that implements the assembly semantics, the netlists of the units and of their wrappers, and the memory behind their port, which is the CPU's only at its accesses to a unit: correct, finite and infinite runs; `-fhw-fast`, no floating point | **`ursa_processor`** |
| the CPU (with memory in blocks and bits in its registers), the netlists of the units and of their wrappers, and the flat image of that memory: correct, for every reading of the words, finite and infinite runs; `-fhw-fast`, no floating point | **`ursa_main`** |
| the CPU (with memory in blocks), the netlists in their wrappers and the flat image of that memory: correct, and accepted units have the same bus trace for all secrets; `-fhw-fast`, no floating point, finite runs | **`ursa_board_ct`** |
| the same system, infinite runs if the bus answers and the clocks go on: a unit that never ends, where the source does, is ruled out | `ursa_board_endless`, `ursa_board_runs` |
| the CPU and the netlists with ports and clock, reads decode bits, whole programs compiled at once | **`ursa_words`** |
| the same with recorded values, finite runs | **`ursa_hardware`** |
| the same, infinite runs with fair clocks | **`ursa_hardware_endless`** |
| circuits clocked while the CPU waits, whole programs compiled at once, all behaviors | `ursa_circuits` |
| open programs, forward | `ursa_open` |
| two linked files, forward | `ursa_linked` |

## The position (decided 2026-12-25)

**The integration is what is proved.** Tools that put a C function on an FPGA
leave a seam: glue code, copies of arguments and globals, a protocol, a memory that
two sides see. Whoever integrates the circuit writes the glue and tests it. Here the
compiler makes both sides of the seam from one source, and one theorem covers them.

- *The seam is left to tests.* Two errors of our own were in it, and testing found both: the first
  protocol lost a unit's state when a call came back into it (`fib.c`), and the bus
  wrapper let the CPU read the status of the run before
  ([correctness.md](correctness.md) §6).
  For other people's integrations we counted ([seam-bugs.md](seam-bugs.md)): nine projects' trackers, with 3029 issues, have 67 defects
  at the seam, 12 of them silent. So generated interfaces do fail. But our theorems would exclude 2 of the 67. 15 are in parts that we
  trust (caches, address translation, the bus, register addresses), and 50 in DMA, runtimes, drivers and streams, which we don't have. The paper
  can say that the seam fails in practice. It can't say that the proof is about the failures that people report.
- *Bambu's errors are not evidence for this.* Its 4 wrong circuits in 350 are errors inside an HLS
  compiler, and speak for proving that part too, as Vericert does. The 123 functions (8%) that
  change their meaning next to software use what it documents that it doesn't support.
- *What of the seam is proved*: the protocol, the arguments, calls that come back, loads and stores through
  the wrapper's state machine, and the code on both sides. *What is trusted*: coherence with the CPU's caches,
  address translation, memory order and barriers, the bus, and the connections in the wrapper's Verilog.
- *Others prove one side, or a machine for all programs.* Vericert proves the circuit,
  without a CPU. Lightbulb, CakeML on Silver and Silver Oak prove software next to hardware
  that somebody wrote. Here the hardware is made from the program. They have a
  concrete machine below, and we have CompCert's model of one
  ([related-work.md](related-work.md) §0).
- *Unchanged code is a consequence.* The CPU does what the circuit can't, so
  nearly any function can be marked. People ask heterogeneous compilers for that: no hardware
  expertise, and a program that always runs
  ([heterogeneous-compilers.md](heterogeneous-compilers.md), "Why people build and use them").

**What the position gives up.** 0 of 1236 unchanged functions beat a Cortex-A53, by
estimate. We then kept small arrays and constant tables inside the unit, in a prototype:
the cycles of AES's decryption went from 3,278 to 126, and by the same estimate it is still 8.5 times slower than
software, and no FPGA tool made a circuit of it ([local-memory.md](local-memory.md)). What is left is mostly the arguments
in the CPU's memory, one access at a time. So the paper doesn't offer the
compiler as a way to make C faster. It offers a proved integration, which someone with a function
worth the hardware can start from.

| question of a reader | answer |
|---|---|
| Why a proof, and not tests? | Tests find what they run. The error in our first protocol needed a hardware function that is called again while it waits, and one program of the corpus did that. For the circuits themselves: Bambu, a mature tool, has 4 wrong ones in 350 on ordinary C ([evaluation.md](evaluation.md) §9). Those are errors of the HLS compiler and not of the integration |
| Isn't "accepted" easy, if the CPU does what the circuit can't? | Yes. Being accepted says that nothing breaks, not that it runs in hardware: of the 1236 functions that were run, half do at least 99% of their work in the unit, two thirds at least half, and 15% practically nothing. A compiler that asks the CPU for everything is accepted as often, and scores 0 ([evaluation.md](evaluation.md) §10) |
| Isn't that Lightbulb, or CakeML on Silver? | They prove more of the machine: a processor, and memory as bytes. Their hardware is written by hand and fixed. Ours is made by the compiler for each program, and shares memory and calls with it |
| Isn't that Vericert? | Vericert compiles whole programs to hardware, without a CPU, calls or I/O, and accepts 118 of the 1573 functions. Most of what it refuses is addresses and operations |
| Aren't upcalls known? | Yes, from Comrade and Nymble. New are the proof, and that a call can come back into the same unit |
| Which CPUs? | x86-64, AArch64 and RV64. We ported CompCert's AArch64 and RISC-V back ends to CompCertOC's open simulations, and all the theorems hold for all three ([arm.md](arm.md), [riscv.md](riscv.md)). Each compiler is extracted from the proof |
| Is it fast? | No, not for unchanged code: 0 of 1236 functions win, by estimate ([evaluation.md](evaluation.md) §10). Moving is not gaining: the gain needs code written for the unit. By estimate, a chain of SHA-3 hashes beats a Cortex-A53 core by 3.6×, and by 2.0 to 2.9× when it loads its data and computes 16 or more hashes for each record. Units that stream a buffer lose. Bambu's circuit for the chain is about 1.1× faster than our best one ([performance.md](performance.md)) |
| Then why hardware? | People put functions into hardware anyway, and test the integration. The theorem is about that step. Whether a function is worth it is decided before: by estimate one of ours is, and it was written for the unit. Energy is not measured |

What speaks against it:

- **A unit that needs the CPU needs it in nearly every call**, and is slower
  than software. The fallback makes a program right, not fast.
- **Compiling is not fitting.** ML-KEM's decryption compiles unchanged and
  does not route; BearSSL's AES takes 20 minutes to.
- **No unit is both proved and clearly worth having**, but the SHA-3 chain.
  Small data inside the unit doesn't change that for unchanged code.
- **The seam is proved on models.** The bus, the memory system and the CPU's
  memory order are trusted, and those are parts of an integration too. The port has to be
  coherent with the CPU's caches.
- **The failures that others report are elsewhere.** Of 67 defects at generated interfaces, the theorems would
  exclude 2 ([seam-bugs.md](seam-bugs.md)). The largest groups that have a counterpart here are caches and address translation, which
  we assume.
- **The strongest theorem needs the whole program at once.** Integration is often about
  parts that are built apart; for those there are `ursa_open` and `ursa_linked`, which are weaker.
- The corpus is partly made of tests for C compilers, CompCert's among them.

### Evidence for the fallback

What there is:

- **The compiler accepts what it is given.** In mode `each`, all 1743
  configurations of the corpus build and pass, with floating point,
  recursion and pointers, and so do 177 functions of OpenSSL's libcrypto
  ([fuzzing.md](fuzzing.md)). Variadic functions and `main` stay in
  software.
- **Of the 12 hardware functions in the performance suite that have
  results**, counted from the upcalls recorded in `ursa/perf/results`
  (`local-sim-2026-12-20-fast.json` and `-inline.json`; these runs have the
  memory ports):

  | configuration | functions that need the CPU | for |
  |---|---|---|
  | default | 12 of 12 | loads and stores (11), calls (9), volatile accesses (1), operations without a datapath (12) |
  | `-fhw-fast` | 10 of 12 | calls (9), volatile accesses (1), floating point (2) |
  | `-fhw-fast -fhw-inline -fhw-inline-loops` | 7 of 12 | calls (6), volatile accesses (1), floating point (2) |

  Verified units do floating point themselves since then.
- **Vericert compiles none of the 8 unmodified kernels** in
  [comparison](../comparison/README.md). For the 4 from TACLeBench the reason
  is globals; it is not calls to software for any of the 8.

- **The count over the corpus** ([evaluation.md](evaluation.md) §8): 1573
  functions, one at a time. With `-fhw-fast` and inlining, 750 (48%) run in
  hardware completely. If every call could be inlined, 598 (38%) would still
  stop for the CPU, and 223 (14%) for something that needs software: input
  and output, recursion, function pointers, `malloc`. Vericert accepts 118.

What speaks against it:

- Bambu compiles all 8 kernels without a CPU.
- Most of what Vericert refuses is addresses and operations, not calls. So the
  count supports "accepts nearly any C function" more than it supports the
  upcalls as such.
- A function that needs the CPU needs it in nearly every call (96 of 103
  functions that were run). The fallback makes such a function correct, not
  fast.

## Tier 1: best fit

| venue | area | fit | the paper's emphasis |
|---|---|---|---|
| **PLDI** (ACM SIGPLAN Conf. on Programming Language Design and Implementation; deadline ≈ Nov) | PL | ★★★ | A verified compiler with an end-to-end theorem, and an evaluation on real code (crypto, flight software). Vericert's scheduling and CompCertO and CompCertOC appeared here. The open objections are a setting that is both proved and useful, and a theorem as strong for programs that are built in parts. |
| **POPL** (ACM SIGPLAN Symp. on Principles of Programming Languages; deadline ≈ Jul) | PL theory | ★★★ (if proof-heavy) | The semantic contribution: joining CompCert's semantics with the cycles of a circuit; devices whose state is in the interface; the free clock and fairness. The CompComp / CompCertOC lineage is published here and at PLDI. The semantic part is small (see above), so this is the hardest fit. |
| **OOPSLA** (SPLASH; deadlines ≈ Oct and Apr) | PL / SE | ★★★ | The systems + PL story with a strong evaluation: the differential fuzzing campaign over real projects, bugs found (e.g. re-entrancy), usability of the attribute-based workflow. |
| **ASPLOS** (ACM Conf. on Architectural Support for Programming Languages and Operating Systems; several deadlines a year) | arch / PL / OS | ★★ | Heterogeneous compilation with correctness guarantees, but no gain in speed to show; the upcall protocol (greedy event forwarding vs. buffering); performance and area of the generated units; MMIO interface design. |
| **CAV** (Computer Aided Verification; deadline ≈ Jan) | formal methods | ★★ | The verification methodology (product semantics, simulation with device stuttering) and tool paper option (Ursa Major as an artifact). |
| **FMCAD** (Formal Methods in Computer-Aided Design; deadline ≈ May) | FM + EDA | ★★★ | A natural home: formal hardware/software co-verification; HLS correctness; Kôika as a verified backend. Smaller and very receptive to this topic. |

## Tier 1–2: strong fit for specific angles

| venue | area | angle |
|---|---|---|
| **CPP** (Certified Programs and Proofs, with POPL; deadline ≈ Sep) | ITP | the Rocq development: UrsaDevice.v, RTLtoKIRproof.v, the KIR ⇔ Kôika bridge; reusing CompCert's back-end proofs unchanged |
| **ITP** (Interactive Theorem Proving; deadline ≈ Feb) | ITP | same as CPP; proof engineering for joining two large Rocq developments (CompCert + Kôika) |
| **ESOP** / **ETAPS** (deadline ≈ Oct) | PL semantics | the trace-level composition theorem; comparison with CompCertM / CompCertO interfaces |
| **ICFP** | functional PL | weaker fit, unless the KIR / Kôika semantics side is developed |
| **DAC** (Design Automation Conf.; deadline ≈ Nov) | EDA | verified HLS from C to a rule-based HDL; QoR of the generated hardware |
| **ICCAD** (deadline ≈ Apr) | EDA | same as DAC, more technical depth |
| **FPGA** (ACM/SIGDA Int. Symp. on FPGAs; deadline ≈ Sep) | FPGA / HLS | Vericert appeared here: an HLS + verification story evaluated on an FPGA (needs synthesis numbers) |
| **FCCM** / **FPL** | FPGA | the hardware evaluation: latency, area, the upcall overhead |
| **EMSOFT** (ESWEEK; deadline ≈ Apr) | embedded | flight-software / real-time case studies (ROSACE, DEBIE); certification arguments (DO-178C / DO-254 credit from verified compilation) |
| **LCTES** (with PLDI) | embedded compilers | a shorter paper on the compiler + embedded evaluation |
| **MICRO** / **ISCA** | architecture | only with a significant architectural contribution (e.g. hardware event queues, coherent accelerator interface) |
| **CCS** / **IEEE S&P** / **USENIX Security** | security | verified crypto accelerators: constant-time hardware, a trusted computing base that excludes the HLS tool; needs a security model |
| **CHES** (TCHES journal model) | crypto hardware | verified C → hardware for cryptographic kernels |

## Journals

* **TOPLAS** (ACM Trans. on Programming Languages and Systems): extended PLDI/POPL version.
* **JAR** (Journal of Automated Reasoning): the full mechanization.
* **TCAD** (IEEE Trans. on Computer-Aided Design): the EDA angle.
* **TECS** (ACM Trans. on Embedded Computing Systems): the embedded / flight-software angle (ESWEEK journal track).
* **PACMPL**: POPL/PLDI/OOPSLA/ICFP are published there.

## Workshops (early feedback, low cost)

* **CoqPL / Rocq Workshop** (with POPL / ITP): the proof architecture.
* **LATTE** (Languages, Tools, and Techniques for Accelerator Design, with ASPLOS).
* **PLARCH** (Programming Languages for Architecture, with FCRC/PLDI).
* **WOSET** (Workshop on Open-Source EDA Technology, with ICCAD).
* **VSTTE**, **HCVS**: verification-focused.

## Suggested plan

1. **Workshop first** (LATTE or CoqPL): the design, the upcall protocol,
   the fuzzing results.
2. **Main paper: PLDI**, or POPL if the semantics carries it. ASPLOS wants a gain in speed or energy, which
   there isn't.
3. **CPP, or JAR for the long version:** the mechanization.
4. **FMCAD or FPGA:** the hardware evaluation (area, frequency, routing) and
   the comparison with Vericert, on a board.
