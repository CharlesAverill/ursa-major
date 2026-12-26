# Ursa Major among heterogeneous (CPU + accelerator) compilers

How other compilers split a C program between a CPU and generated
hardware, how they compile the hardware part, and how their published
performance compares with ours. Companion to [related-work.md](related-work.md)
(which is about the verification side) and [performance.md](performance.md)
(our measurements).

*Status of the numbers:* published figures are quoted from the papers or
their abstracts and are **not** comparable one-to-one with ours: other
benchmarks (CHStone, PolyBench), other CPUs (mostly slow soft processors
or microcontrollers, where we compare against a 4.7 GHz x86 core or a
scaled estimate of a Cortex-A53), and synthesized FPGA designs where we
count simulated cycles. Figures marked *(abstract)* were not checked
against the full paper.

## 1. The systems

| system | partitioning | CPU ↔ accelerator interface | accelerator memory | scheduling of the hardware | verified |
|---|---|---|---|---|---|
| **LegUp** hybrid flow (Canis et al., FPGA 2011, TECS 2013; Toronto) | whole functions, chosen by the user (config file) | soft MIPS on an Avalon bus; wrapper per accelerator, CPU stalls or polls | local arrays in on-chip block RAM, global memory shared through the bus / the processor's cache | static: list scheduling with operation chaining in a state, loop pipelining (modulo scheduling) | no |
| **Twill** (Gallatin et al., IPDPSW 2014) | long-running *threads* extracted from single-threaded C, some to hardware (on LegUp) | runtime communication system on a microcontroller + FPGA SoC | as LegUp | as LegUp | no |
| **Nios II C2H** (Altera, 2006–2009) | whole functions, chosen by the user | Avalon slave (arguments, start, done) | **an Avalon master per pointer**: the accelerator reads and writes system memory itself, concurrently | pipelined loops, depth set by memory latency | no |
| **SDSoC / Vitis HLS** (Xilinx/AMD) | whole functions (`sds++` / Vitis kernels) | AXI4-Lite control registers (args, `ap_start`, `ap_done`) | arrays **copied** by generated DMA data movers, or `zero_copy`/`m_axi` masters on shared DDR with bursts; local arrays in BRAM, partitioned | static, pragmas: pipeline II, unroll, array partition, dataflow | no |
| **Bambu / PandA** (Polimi) | whole functions, research platform for HW/SW co-design | minimal memory interface, AXI4-Lite/AXI4-Master, handshake (mostly Vitis-compatible) | external or local memories | static, chaining, pipelining | no |
| **Comrade**, **Nymble** (TU Darmstadt, 2007, 2013) | *sub-function*: marked regions, and parts of them back to software | registers and an interrupt; **software services**: the accelerator halts, the CPU runs a call or an operation for it, and it goes on | shared, through caches; local arrays in block RAM | Nymble: static, pipelined loops | no |
| **Dynamatic** (EPFL, FPGA 2018+) | whole kernel | — | load-store queues for unpredictable accesses | **dynamic**: elastic (dataflow) circuits, no central FSM | no |
| **Calyx** (ASPLOS 2021) | IR for accelerator generators (not a C partitioner) | — | — | structural groups + a control language lowered to FSMs | no |
| **Vericert** (OOPSLA 2021; Herklotz PhD 2024, PLDI 2024) | **whole program**: `main` is hardware; no external calls, no I/O | none (no CPU) | stack frame in one on-chip RAM | FSMD from CompCert RTL, one instruction per state; later **hyperblock scheduling** (if-conversion + list scheduling, translation-validated) | **yes** (Coq) |
| **Ursa Major** (this repo) | whole functions (`__attribute((hardware))` or `-fhardware-functions=`) | MMIO registers; **upcalls**: the unit stops, the CPU runs one instruction for it (call, printf, unsupported op), resumes | default: every memory access is an upcall. `-fhw-fast`: loads and stores on CPU memory, through an adapter | default: one RTL instruction per cycle. `-fhw-fast`: blocks chained into one cycle, branches if-converted (depth budget) | **yes** for both on x86-64 (`ursa_hardware`, on CompCertOC), but not `-fhw-memport`'s port registers |

## Why people build and use them

From the papers' own introductions (read 2026-12-24).

| reason | who says it | does Ursa Major give it? |
|---|---|---|
| **Speed** of hot loops, while the rest stays software | LegUp, Garp, Nymble, Twill, warp processing | hardly: one kernel, by estimate |
| **Energy**, also where nothing gets faster | conservation cores (ASPLOS 2010): up to 16× less for a function, 2.1× for a program, on irregular code that is a poor candidate for acceleration; LegUp | not measured |
| **No hardware expertise**: C in, interfaces generated | all of them | yes |
| **The program always runs.** What does not fit or can't be compiled stays on the CPU, and one moves code piece by piece | Comrade, Nymble, LegUp | yes, and proved |
| **Libraries and the operating system** from hardware | Nymble; hthreads, ReconOS, BORPH | yes, by upcalls |
| **Hardware for the common case only**, the CPU for the rest | Garp (rare paths), HeteroRefactor (ICSE 2020: inputs outside of the observed range) | no |
| **Moving a task** between hardware and CPU, against faults or to share an FPGA | France-Pillois et al. 2026 | no |

What they leave open is that the result is right. HLS tools reject recursion and
some reject `malloc` and pointers, so people rewrite the code by hand. That
depends on the tool: Bambu refuses only 7% of 1573 functions. As they are, 38% mean
something else next to software, mostly because the circuit has its own copy of
global variables. A script can pass those as pointers, and then it is 8%: `printf`,
the heap, function pointers ([evaluation.md](evaluation.md), section 9).
HeteroGen (ASPLOS 2022) repairs it automatically and tests the result,
"as opposed to static verification": no compiler "guarantees semantic
equivalence between C programs and HLS-C versions". HeteroRefactor counts 185
more lines for a recursive program of 175. Ursa Major needs no rewriting
and no glue (it takes 1571 of the 1573) and has the proof. That is where it adds something to this list, and not in
speed or in the fallback as such.

## 2. Strategies compared

**Partitioning and the boundary.** LegUp, C2H, SDSoC/Vitis and Bambu all
offload whole functions, as we do, and all use the same protocol shape:
arguments into control registers, start, wait for done. The differences
are in what a hardware function may do. LegUp-derived flows reject
recursion and function pointers *(Twill abstract: "the same limitations on
the input C files as LegUp")*; HLS kernels may not call software at all.
Comrade and Nymble let them, by halting as we do.
Ursa Major accepts any function CompCert accepts: what the unit cannot
do it upcalls, including calls back into software (printf, callbacks,
recursion through the CPU). That generality has a price measured below:
an upcall costs several MMIO round trips.

**Memory.** This is the main difference in performance. Every
production flow gives the accelerator its own memory path. LegUp puts
local arrays in block RAM; C2H gives every pointer an Avalon master;
Vitis uses `m_axi` masters with bursts and partitions local arrays into
many BRAMs, so a pipelined loop can read several words per cycle. A
default Ursa Major unit reaches memory only through the CPU, with
several MMIO accesses per load. `-fhw-fast` units load and store in
CPU memory themselves, which is C2H's design with a single master.
There are no local memories, no bursts and no array partitioning yet.

**Scheduling.** Vericert started exactly where the default Ursa Major
translation is: one CompCert RTL instruction per FSM state, which is
an order of magnitude slower than LegUp on PolyBench/C. With hyperblock
scheduling (if-conversion plus list scheduling) it became 2.1× faster,
within 1.6× of unoptimized Bambu and 3.6× of optimized Bambu. `-fhw-fast`
does a comparable step: operations chained into one cycle under a depth
budget, branches if-converted (`-fhw-branches`), the pc existing only
at block heads. This is proved, and its scheduler is validated, as
Vericert's is. Production
flows additionally *pipeline loops* (LegUp, C2H, Vitis, Bambu), which
neither Vericert nor we do. Dynamatic replaces the FSM altogether with
elastic dataflow circuits; that is the paradigm the user asked for in
the long run. Its cost is area and clock frequency (several times the
resources and a longer critical path than static HLS, per its own
follow-up papers).

## 3. Performance, side by side

Published speedups of hybrid flows over software:

| system | benchmark | CPU baseline | reported |
|---|---|---|---|
| Twill | CHStone | microcontroller (pure software) | 22.2× over pure software, 1.63× over pure hardware *(abstract)* |
| C2H | image processing | Nios II soft CPU | 6–10× after code transformations; > 2× for loops with a recurrence |
| Vericert + hyperblock scheduling | PolyBench/C | none (hardware vs hardware) | 1.6× slower than unoptimized Bambu, 3.6× slower than optimized Bambu |
| Vericert (2021) | PolyBench/C | none | ~10× slower than LegUp (~2× without division) |

Ursa Major, from [the perf suite](performance.md) (simulated cycles,
`ursa/perf/results/local-sim-2026-12-20-fast.json`; per call of the
hardware function):

| workload | cycles/call: verified → `-fhw-fast` | MMIO accesses/call | est. speedup on a KV260 (A53 + 200 MHz fabric) |
|---|---|---|---|
| sha256_transform | 6611 → 465 (14×) | 3294 → 6 | 0.0036 → 0.031 |
| md5_transform | 713 → 106 (6.7×) | 189 → 33 | 0.065 → 0.20 |
| matrix1 | 17352 → 3112 (5.6×) | 24617 → 5 | 0.25 → 0.43 |
| adpcm_enc_encode | 828 → 166 (5.0×) | 1283 → 176 | 0.49 → 0.52 |
| ClassifyEvent (debie) | 115 → 35 (3.3×) | 261 → 116 | 0.56 → 0.71 |

The KV260 column is an estimate (`ursa/perf/platforms.json`
`kv260-est`): the CPU is assumed 6× slower than the measuring i7-9700K,
an AXI4-Lite access costs 150 ns and a memory-port load 40 fabric
cycles. It is not a measurement.

**This table is out of date, and too kind.** No unit of ours has got near 200 MHz: they route at 36 to 71 MHz, on another FPGA. The estimates since then use the
clock that each unit has ([performance.md](performance.md), [evaluation.md](evaluation.md) §10), and are the ones to quote. The
options have improved, too.

**Where we stand.** Ursa Major's verified units are where Vericert's
2021 units were: one instruction per cycle. They are slower still,
because they own no memory and every access crosses MMIO. `-fhw-fast` is
the analogue of Vericert's scheduling work, plus C2H's memory master.
It cuts cycles 3–14× and nearly eliminates MMIO traffic on kernels
without calls, but none of these workloads beats software, even on the
estimated A53 board. The gap has three causes, each addressed by a
technique the systems above use:

1. **Calls still upcall** (aes, tiny-aes, md5, debie: every remaining
   upcall is a call). LegUp and Vitis inline callees into the
   accelerator. In CompCert this is the inlining heuristic
   (`Inlining.should_inline`, unverified by design: the inlining proof
   holds for any choice), so inlining the callees of hardware functions
   **keeps the compiler verified**. *Done since* (`-fhw-inline`, opt-in): with
   callees that loop, tiny-aes improves 25×, but md5 loses to DDR
   latency, so the choice needs profiles or local memories.
2. **Memory latency and bandwidth.** sha256 issues 472 memory accesses
   per call. At 40 cycles per DDR load they dominate (1.3 s estimated,
   against 41 ms with a single-cycle memory). The cures are LegUp-style
   local memories (the stack frame of a unit that never passes its
   addresses to the CPU belongs in BRAM), ROMs for constant tables
   (sha256's `k[64]`, AES S-boxes), Vitis-style several ports and bursts.
3. **No loop pipelining.** One iteration at a time; modulo scheduling
   (LegUp, C2H, Vitis, Bambu) overlaps iterations, which is what lets
   a 200 MHz fabric beat a GHz CPU on loops.

Our distinguishing point remains the guarantee. Vericert is verified, and
compiles whole programs with no CPU, no external calls and no I/O. Silver
Oak has a proof about a compiled driver next to a circuit, one
handwritten pair at a time, and there is older work on algebraic
hardware/software partitioning ([related-work.md](related-work.md)). We
know of no other verified compiler that makes both sides from one C
program, with hardware functions that call software and share its memory.

## 4. Against plain hardware (rough)

These are cycles per call of `-fhw-fast`, set against textbook
designs: one round or step per cycle, or a loop pipelined at one
iteration per cycle. They are rules of thumb, not measurements.

| kernel | Ursa Major `-fhw-fast` | textbook design | gap |
|---|---|---|---|
| md5 block | 106 | ~64–70 | ~1.6× |
| matrix1 (10×10, 1000 MACs) | 3112 | ~1000 (II = 1) | ~3× (10×+ against unrolled designs) |
| sha256 block | 465 | ~65–70 | ~7× |
| aes block | 630 | ~11–14 | ~50× |
| tiny-aes block | 3858 (1805 with `-fhw-inline-loops`) | ~11–14 | ~150–300× |

On compute the gap is a few times, the same band as Vericert's
1.6–3.6× behind Bambu. On table lookups it is one to two orders of
magnitude: every lookup is a 40-cycle DDR load, where real designs
keep their tables in on-chip memory. LegUp, Bambu and Vitis pipeline
loops and use local memories, so they come close to the textbook
column.

End to end, the gap is larger still: a hand-built accelerator beats
the A53, and ours does not on these programs (best KV260 estimate: 0.72× of software, at a clock that it doesn't have).
The per-call interface costs it: MMIO arguments, calls that upcall, and
DDR latency. Twill's 22× and C2H's 6–10× were measured against slow
soft cores. Against a GHz-class A53 and a 200 MHz fabric, the hardware
needs more than 6× fewer cycles than the CPU just to break even.

## Sources

* LegUp: Canis et al., "LegUp: High-Level Synthesis for FPGA-Based
  Processor/Accelerator Systems", FPGA 2011
  (<https://janders.eecg.utoronto.ca/pdfs/legup.pdf>); journal version
  (<https://janders.eecg.utoronto.ca/pdfs/legup_journal.pdf>).
* Twill: Gallatin, Keen, Lupo, Oliver, IPDPSW 2014, doi:10.1109/IPDPSW.2014.17
  (<https://digitalcommons.calpoly.edu/csse_fac/260>,
  <https://researchr.org/publication/GallatinKLO14>).
* Nymble: <https://www.esa.informatik.tu-darmstadt.de/assets/publications/materials/2013/02_Hardwaresoftwareco-compilationwiththeNymblesystem.pdf>.
* Nios II C2H: <https://www.eejournal.com/article/20060404_nios/>;
  Alias et al., ASAP 2010 (<https://perso.ens-lyon.fr/christophe.alias/mp/2010/asap2010.pdf>);
  <https://eng.famu.fsu.edu/~umb/C2HonDE2.htm>.
* SDSoC: UG1027 (<https://users.ece.utexas.edu/~mcdermot/arch/articles/Zynq/ug1027-sdsoc-user-guide.pdf>).
* Bambu: <https://github.com/ferrandi/PandA-bambu/>,
  <https://panda.deib.polimi.it/wp-content/uploads/CGO_2026_v1.pdf>,
  <https://panda.deib.polimi.it/?p=1152>.
* Dynamatic and dynamic/static hybrids:
  <https://www.cl.cam.ac.uk/~jpw48/papers/dss_fpga20.pdf>,
  <https://www.cl.cam.ac.uk/~jpw48/papers/jianyi_TRETS23.pdf>,
  <https://arxiv.org/pdf/2308.15120>.
* Calyx: <https://arxiv.org/abs/2102.09713>.
* Vericert: <https://www.cl.cam.ac.uk/~jpw48/papers/vericert_oopsla21.pdf>;
  hyperblock scheduling, PLDI 2024, doi:10.1145/3656455; Herklotz PhD
  thesis (<https://spiral.imperial.ac.uk/handle/10044/1/111968>).
