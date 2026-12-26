# Roadmap

## Phase 1: correctness — done (December 2026)

Proof of concept, differential testing and fuzzing on real code, and the
mechanized correctness proof ([correctness.md](correctness.md)):

* `ursa_correct` (`ursa/theories-oc/UrsaEnd.v`) is proved with no
  admits, on CompCertOC; the build checks its axioms against an
  allowlist.
* The default `ccomp` (`dune build` → `_build/default/dist`) is extracted
  from exactly the proved definitions.
* Hardware register allocation (`HWCoalesce`, validated) and the KIR →
  Kôika conversion run by `ursa-hwgen` (`KoikaPackage`, extracted) are
  proved; so is the 64-bit multiplier rewrite (`KIRopt`).
* Fuzzing with the final compiler: [fuzzing.md](fuzzing.md).

The gaps left, easiest to hardest (2026-12-22):

- [x] a memory adapter in Verilog, for boards (`ursa/hwgen/board.ml`)
- [x] tests of the trusted printers: the generated Verilog runs the test
  programs (`ursa/tests/verilog.sh`)
- [x] the closed theorem, about a whole program and its traces
  (`ursa/theories-oc/UrsaClosed.v`)
- [x] the memory-layout assumption (`realizes`): it follows from
  allocations being apart (`ursa/theories-oc/UrsaLayout.v`)
- [x] CompCert 3.18 under the end-to-end theorems: CompCertOC and all
  the proofs are on the 3.18 base (`compcertoc/URSA.md`)

CPUs: AArch64 and RV64 work (`dune build @aarch64 @riscv64`, `ursa/arch`).
The end-to-end theorems hold for both too ([arm.md](arm.md),
[riscv.md](riscv.md)), and all compilers are extracted from the proof.

From an outside review of the design (2026-12-22):

- [x] a whole-program theorem next to the circuits, not the value-level
  units (`ursa/theories-oc/UrsaCircuitsWhole.v`)
- [x] the datapath of AArch64 and RV64 (`ursa/arch/*/HWArchproof.v`)
- [x] an adapter that satisfies `adapter_ok`
  (`ursa/theories-oc/UrsaAdapterRef.v`)
- [x] a bus that answers BUSY and a stub that polls, for any timing,
  instead of a status read that waits (`ursa/theories-oc/UrsaBus*.v`)
- [x] a workload that is faster than software, on one core of the KV260's
  CPU (performance.md, chains of SHA-3 hashes; estimated, not on a board)

What stays trusted is listed in correctness.md §6. Verification work
that could still shrink it, not scheduled:

* a proved printer/reader pair for the `.kir` file, or `ccomp` calling
  Kôika's backends itself (one process, no text interface);
* a model of the bus fabric of a real SoC (evaluation.md).

## Phase 2: performance (next)

**Goal: once the compiler is correct, measure the performance of the
generated HW/SW systems and optimize it as much as possible.**

### Measurement

*Framework done:* `ursa/perf` ([performance.md](performance.md)): the
suite, the `ursa-stats-1` counters, simulator and board targets, cost
models, reports.

* Cost model per hardware call: cycles in the unit, number of upcalls,
  MMIO transactions per upcall, CPU time in the stub. Cuttlesim already
  counts cycles (`URSA_TRACE`), so extend it into a summary report.
* Hardware cost from the Verilog: synthesize with Yosys (+ nextpnr for an
  FPGA target) for area (LUTs/FFs) and maximum clock frequency.
* End-to-end speedup versus the all-software build, on the fuzzing corpus
  (crypto, flight, DSP), with a realistic MMIO latency model (bus
  transaction ≈ 10s–100s of CPU cycles), not the free calls of the
  simulator.

### Optimizations, roughly by expected payoff

*Status (2026-12-20): address hoisting done and proved; `-fhw-fast`
(chaining, if-conversion, memory ports) prototyped, 3–14× fewer cycles
(performance.md, First results). Since then all of it is proved but
`-fhw-memport` ([correctness.md](correctness.md) §3c). Comparison with other
heterogeneous compilers: [heterogeneous-compilers.md](heterogeneous-compilers.md).*

0. **Inline the callees of hardware functions.** *Done* (`-fhw-inline`,
   opt-in, verified for free). The default rule (loop-free callees) is about
   neutral; with loops, tiny-aes gets 25× better and md5 worse
   (performance.md). Choosing per call site needs profiles (phase 2b).
1. **Local memory.** Keep non-escaping stack slots and arrays in on-chip
   registers/BRAM (as Vericert does), and constant tables in ROM. With
   the memory port this is now the dominant cost (DDR latency).
2. **DMA / shared memory.** *Prototyped:* `-fhw-fast` memory ports (a
   load port and a store port on CPU memory). Remaining: more ports,
   bursts, the coherence story on a board, and the proof.
3. **Hardware register allocation.** *Done and proved (design.md §5b):*
   validated coalescing in `ccomp` (`HWCoalesce`). Remaining: use it to
   also reduce MMIO saves around calls.
4. **More than one RTL instruction per cycle.** *Prototyped:*
   `-fhw-fast` chaining and if-conversion (design.md §5c). Remaining:
   prove it (translation validation, as Vericert does for its
   scheduling), calibrate the depth budget against synthesis, and
   pipeline loops.
5. **Native datapaths for division and floating point** (multi-cycle units)
   instead of upcalls.
6. **Posted upcalls / event queue** for output-only calls such as `printf`
   (design.md §4): the unit continues while the CPU drains the queue.
7. **Fewer MMIO transactions per upcall:** batch register reads/writes,
   transfer only live registers (done for calls), and use an MMIO
   "argument block".

Every optimization must keep the differential tests and fuzzing green
and, as far as possible, come with its proof obligation in
correctness.md.

The real-hardware evaluation plan (boards, timing, energy) is in
[evaluation.md](evaluation.md).

## Phase 2b: hot-path analysis (suggesting hardware functions)

**Goal: profile a program and suggest which functions would be sped up
by moving them to hardware.**

* **Profile.** Function-level time (`perf` or gprof-style sampling) and
  call counts from a representative run of the all-software build.
* **Static analysis of each candidate**, on its RTL (the same
  representation Ursa Major compiles):
  * fraction of *native* instructions (computable in hardware) versus
    upcalls (memory, calls, division, floating point), weighted by
    estimated execution frequency (loop nesting / profile counts);
  * memory behaviour: loads/stores per iteration, whether the data is
    local (could live on-chip after optimization 1);
  * calls out of the function (each one is an upcall round trip);
  * parallelism available (independent operations per basic block).
* **Cost model:** predicted cycles in hardware + upcall/MMIO overhead
  versus measured CPU time; rank functions by predicted saved time
  (Amdahl: hot × speedup).
* **Output:** `ccomp -fhardware-suggest` (or a separate `ursa-profile`
  tool) printing a ranked list with reasons ("hot loop, 94% native,
  no calls"), and optionally emitting the `-fhardware-functions=` list.
* **Validation:** compare predictions with measured speedups (phase 2
  measurement) on the corpus, and use the fuzzer's `--mode each` runs
  as ground truth for which functions are *supported* in hardware.

Related work to review for this phase: HLS partitioning and HW/SW
co-design (e.g. LegUp's profiling-driven hybrid flow, COSYMA,
Vulcan), profile-guided accelerator selection.

## Units that don't route

Of the 27 PolyBench programs, compiled as one unit each, 12 don't finish
place and route on an ECP5, with a fifth of the FPGA in use
([comparison](../comparison/README.md)). Done: with `-fhw-fast`, only the
registers that the stub uses are on the port to the CPU (`stub_regs` in
[HWFast.v](../ursa/theories-oc/HWFast.v): those it sends before the start,
and what it reads and writes at each upcall), often 1 instead of 20. The
value-level device refuses other accesses, so the proof of the split shows
that the stub makes none. Next, for what still doesn't route: sharing
operators (binding), or splitting a unit.

## After the change of thesis (2026-12-25)

The paper is about the proof of the integration ([venues.md](venues.md)). From two more
reviews of that day:

- [x] The barriers that a board with an ARM CPU needs around the start and the end of a unit
- [x] The wrapper through Kôika, proved to be its state machine, and not a transcription in OCaml
  (`UrsaWrapperNet.v`; not with floating point)
- [x] `ursa_any_strategy` for infinite runs (`ursa_any_strategy_endless`), if they are fair as in
  `ursa_board_endless`
- [ ] The same for the DMA engine and its driver: that the loop ends if the engine keeps running
  ([devices.md](devices.md))
- [x] The strategy technique for any device on bits (`any_strategy`), with the units as an
  instance ([devices.md](devices.md))
- [x] A driver and a good strategy for a second device, the DMA engine of `UrsaDma.v`
  (`dma_any_strategy`, x86-64, with assembly as the source), and one program that meets its hypotheses
- [ ] The same from C; and a driver that lets the program run while the engine copies
- [ ] `goes_through` in `UrsaRoom.v`, which is assumed
- [x] The wrapper's netlist in the theorem about the board (`ursa_board_net`, `UrsaBoardNet.v`), for wrappers with an
  answer per load and with one, and for every order of the loads
- [x] The poller as a netlist, and the theorem about the board with it (`ursa_board_polling_net`)
- [x] Infinite runs and every strategy for the board of netlists, in one theorem (`ursa_main`, `UrsaBoardNetAny.v`)
- [x] The CPU as any processor that implements CompCert's assembly, with words in its registers (`ursa_processor`)
- [ ] The same for a CPU that polls: the units run while it computes, so the rule for the memory is another one
- [ ] A model of a CPU's caches and order of accesses, in which the runtime's barriers give the rule for the memory
- [ ] Constant time for the board of netlists, and infinite runs for the one with the poller: each step is a step of
  the board of state machines, but these theorems are not carried over
- [x] A count of how often generated interfaces between a CPU and a circuit go wrong, in other projects:
  they do, but mostly in parts that we don't have or trust ([seam-bugs.md](seam-bugs.md))
- [x] (`ursa_processor`, `UrsaProcessor.v`) From that count: what a board needs of coherence and address translation as a hypothesis of the theorem, and
  not as a rule of the model
- [x] `-fhw-fast` units that run while the CPU polls, and not under a held read (`ursa-hwgen -poll`,
  `ursa_board_polling`, `ursa_polling_endless`; [polling.md](polling.md))
- [ ] The same for every strategy
- [ ] The theorem on the board for programs that are built in parts (now only
  `ursa_open` and `ursa_linked`)

Not planned: proofs of arrays of the frame in registers (`-fhw-frame-regs`), of constant tables as
logic (`-fhw-tables`), or block RAM. The prototype didn't make unchanged code pay, and the tables
that are simple to prove make much worse circuits ([local-memory.md](local-memory.md)). For speed, a wider
or pipelined port to the CPU's memory comes first.

## Beyond the theorem

`ursa_processor` is the theorem of this project, and its statement does not change unless it is wrong. What it does not cover:

- *Trusted or assumed.* That a real core implements CompCert's assembly, that a board's caches and barriers keep the memory's rule, that Kôika's
  printer is right, and that `board.ml` connects the circuits as the theorem does. Each would take a verified core, a model of caches or a
  verified printer: projects of their own.
- *Not covered.* Floating point in a unit, programs whose parts are compiled apart, libraries that call back, a CPU that polls while the units run, and
  units with memory of their own or that overlap with the CPU. Weaker theorems cover the first four. They would be extensions.
