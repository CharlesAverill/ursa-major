# Publication venues for Ursa Major

Ursa Major sits between verified compilation (PL/formal methods),
hardware/software co-design (architecture), and hardware design
automation (EDA). Each venue below has a note on fit and on what a paper
there would need to emphasize. Submission months are typical and shift
from year to year: check each call for papers.

## What a paper can claim (2026-12-24)

Ten reviews in the style of a program committee pushed the claims to
these. [models.md](models.md) says which system each theorem is about.

### Contributions

1. **One theorem for correctness and timing of generated hardware.**
   `ursa_board_ct` ([UrsaBoardCT.v](../ursa/theories-oc/UrsaBoardCT.v)): the
   compiled program (x86-64 or AArch64), next to its units' netlists, their wrappers and
   one flat memory, does what the CompCert C source does; and in the same
   system each call of an accepted unit looks the same on the bus in every
   clock cycle, whatever its secrets, and whatever ran before. This is about
   one call and the unit's side of it: not the CPU's code before START and
   after DONE. It joins
   CompCert's compiler on open programs (CompCertOC), a verified HLS pass and
   Kôika's verified compiler to netlists. `ursa_board_erase` adds that after
   the call only the returned value can depend on a secret.
   It assumes that memory and the CPU's status reads have the same timing in
   both runs. The CPU works on CompCert's memory blocks, and the flat memory
   is their image under a map from blocks to addresses. Which words are
   addresses is said by a strategy that the theorem says exists. No step
   alone is new in kind.
2. **A proved check, tried on real code.** `ct_check` runs on each design, so
   no pass of the compiler has to preserve anything. Of 80 functions of real
   libraries that are constant time by design, it accepts 42 as they are, 62
   with changes to the source, and 11 more under an assumption about memory.
   X25519, ML-KEM decryption and bitsliced AES are accepted whole. This measures how much it accepts. It does not show
   that checking the circuit is needed: in none of the 80 did the compiler make
   the timing variable. No false accept was found among 112 functions, which
   tests the unproved code around the checker. It accepts two divisions by a
   constant that the compiler makes multiplications, and rejects one that
   stays (KyberSlash). ([constant-time.md](constant-time.md), "On real code")
3. **A proof of upcalls, with re-entry.** The idea is not new: Comrade (2007)
   and Nymble (2013) call it software services
   ([related-work.md](related-work.md)). A hardware function can stop
   anywhere, have the CPU execute an instruction for it, and go on. The
   instruction can be a call that comes back into the same unit.
   - `ursa_split_correct` and `ursa_split_fast_correct` prove the stub and
     the unit; `ursa_open` carries that to assembly and circuits, with an
     environment that calls back.
   - That it is needed: the first version was wrong. The fuzzer found it on
     CompCert's `fib.c` ([fuzzing.md](fuzzing.md)).
   - `ursa_hardware` covers recursion, but not a library function that calls
     back: there, library functions return without doing so.
4. **An evaluation that says where it loses.**
   - Testing of what is trusted: 1743 configurations of 96 programs, on the
     Cuttlesim models and on the generated Verilog, with no wrong output.
     It found errors in Kôika's Verilog printer and in our bus wrapper
     ([correctness.md](correctness.md) §6).
   - Against Vericert on its own 27 programs, and Bambu
     ([comparison](../comparison/README.md)).
   - One kernel, written to suit a unit, that wins by estimate
     ([performance.md](performance.md)).

### Not contributions

A reviewer will say these, so the paper should say them first.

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
  | `-fhw-fast` with its verified options | yes, clocked while the CPU waits | one estimate: SHA-3 chains, 1.63× faster than a Cortex-A53 core |
  | the same, with calls to the CPU | yes | one estimate: pays off from about 7 hashes per call. A unit that returns at each checkpoint was not compared |
  | `-fhw-memport` | no | faster than the others, and still behind software |

  The theorems hold for AArch64, the A53's instruction set, but its caches
  and memory order are not in them ([arm.md](arm.md)). Against an
  i7-9700K the SHA-3 unit is 3× slower.
- **Speed close to other HLS.** For the same SHA-3 source, Bambu's circuit
  is 2.3× faster, with 40% of the LUTs. Vericert takes 2.07× the
  cycles of Ursa and 1.39× the time, but only if Ursa's memory answers four
  loads in one cycle, and Ursa needs 3.7× the LUTs. Of the 27 PolyBench
  designs, 5 don't route.
- **A benefit from upcalls or shared memory**, other than accepting more
  programs (counted below).
- **A verified system on a board.** The CPU is CompCert's assembly
  semantics. The bus, the memory system, the FPU and the Verilog printer are
  trusted. The boards have ARM or RISC-V cores. The theorems cover AArch64,
  without its memory order ([arm.md](arm.md)), and not RISC-V.
- **Overlap, on-chip memory or pipelines.** While a unit runs, the CPU only
  polls. No verified unit has a memory of its own, or a pipeline.

| what holds | theorem |
|---|---|
| the CPU, the netlists in their wrappers and one flat memory: correct, and accepted units have the same bus trace for all secrets; `-fhw-fast`, no floating point, finite runs | **`ursa_board_ct`** |
| the same system, infinite runs if the bus answers and the clocks go on: a unit that never ends, where the source does, is ruled out | `ursa_board_endless`, `ursa_board_runs` |
| the CPU and the netlists with ports and clock, reads decode bits, whole one-file programs | **`ursa_words`** |
| the same with recorded values, finite runs | **`ursa_hardware`** |
| the same, infinite runs with fair clocks | **`ursa_hardware_endless`** |
| circuits clocked while the CPU waits, whole one-file programs, all behaviors | `ursa_circuits` |
| open programs, forward | `ursa_open` |
| two linked files, forward | `ursa_linked` |

## The position (decided 2026-12-23)

**On-demand verified hardware, with the CPU as a sound fallback.** Mark nearly
any C function, and it becomes a circuit that is proved to do what the C
does. What the circuit can't do, the CPU does. The main use is code whose
timing must not depend on secrets, and not speed.

| question of a reader | answer |
|---|---|
| Why put a function in hardware, if not for speed? | Its timing can be proved, cycle by cycle, in the netlist ([constant-time.md](constant-time.md)). For a CPU, a proof about assembly says nothing about caches and predictors. There are proofs down to the circuit for small processors (Parfait, Granite), and none that we know of for an application core |
| What does an HLS compiler do with a call to `printf`? | It refuses the program. Here the CPU does the call. All 1573 functions of the corpus compile; Vericert takes 118, though most of what it refuses is addresses and operations, not calls |
| Isn't constant-time hardware known? | Yes: Iodine and Xenon check a similar property on Verilog, an HLS compiler of 2018 enforces one, and Parfait and Granite prove one for a processor with its program ([related-work.md](related-work.md)). New, as far as we found, is a proved checker on the output of a proved compiler, for a circuit that is proved correct against the same C |
| Which CPUs? | x86-64 and AArch64. We ported CompCert's AArch64 back end to CompCertOC's open simulations, and all the theorems hold for both, `ursa_board_ct` included ([arm.md](arm.md)). Both compilers are extracted from the proof. RV64 is supported without an end-to-end theorem |
| Is it fast? | Mostly not. By estimate, a chain of SHA-3 hashes beats a Cortex-A53 core by 1.6×, also when it calls the CPU between long computations, and by 1.2× when it loads its data. Units that stream a buffer lose, and the units for AES and X25519 are 35 times slower than software or more. Bambu's circuit for the chain is 2.3× faster than ours ([performance.md](performance.md)) |

Other uses of the same theorems, none of them built: running a function in
both software and hardware and comparing, where a difference means a fault and
not a miscompilation; and exact cycle counts for real-time code.

What speaks against it: the fallback and the timing do not meet. A unit is
constant time only if it never stops for the CPU, so the main use has no use
for the fallback. What they share is the compiler, its correctness, and that
the rest of the program can stay C. The CPU's side of the secret is outside
of the theorem ([threat-model.md](threat-model.md)).

And the price. On an ECP5, by estimate, X25519 is 35 times slower than
constant-time software on a Cortex-A53, and AES 46 to 150 times, both with
their source rewritten to fit. BearSSL's AES as it is routes in 20 minutes and
is 600 times slower or more; ML-KEM does not route. So a unit is for someone
who needs timing that is proved to the clock cycle, and not for someone who
trusts constant-time software on their CPU
([constant-time.md](constant-time.md), "Primitives, end to end").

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
| **PLDI** (ACM SIGPLAN Conf. on Programming Language Design and Implementation; deadline ≈ Nov) | PL | ★★★ | A verified compiler with an end-to-end theorem, and an evaluation on real code (crypto, flight software). Vericert's scheduling and CompCertO and CompCertOC appeared here. The open objection is a setting that is both proved and useful. |
| **POPL** (ACM SIGPLAN Symp. on Principles of Programming Languages; deadline ≈ Jul) | PL theory | ★★★ (if proof-heavy) | The semantic contribution: joining CompCert's semantics with the cycles of a circuit; devices whose state is in the interface; the free clock and fairness. The CompComp / CompCertOC lineage is published here and at PLDI. The semantic part is small (see above), so this is the hardest fit. |
| **OOPSLA** (SPLASH; deadlines ≈ Oct and Apr) | PL / SE | ★★★ | The systems + PL story with a strong evaluation: the differential fuzzing campaign over real projects, bugs found (e.g. re-entrancy), usability of the attribute-based workflow. |
| **ASPLOS** (ACM Conf. on Architectural Support for Programming Languages and Operating Systems; several deadlines a year) | arch / PL / OS | ★★★ | Heterogeneous compilation with correctness guarantees; the upcall protocol (greedy event forwarding vs. buffering); performance and area of the generated units; MMIO interface design. Its explicit cross-cutting scope suits this project well. |
| **CAV** (Computer Aided Verification; deadline ≈ Jan) | formal methods | ★★ | The verification methodology (product semantics, simulation with device stuttering) and tool paper option (Ursa Major as an artifact). |
| **FMCAD** (Formal Methods in Computer-Aided Design; deadline ≈ May) | FM + EDA | ★★★ | A natural home: formal hardware/software co-verification; HLS correctness; Kôika as a verified backend. Smaller and very receptive to this topic. |

## Tier 1–2: strong fit for specific angles

| venue | area | angle |
|---|---|---|
| **CPP** (Certified Programs and Proofs, with POPL; deadline ≈ Sep) | ITP | the Rocq development: Device.v, RTLtoKIRproof.v, the KIR ⇔ Kôika bridge; reusing CompCert's back-end proofs unchanged |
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
2. **Main paper: PLDI or ASPLOS**, after the choice of positioning above
   and the experiment that it needs.
3. **CPP, or JAR for the long version:** the mechanization.
4. **FMCAD or FPGA:** the hardware evaluation (area, frequency, routing) and
   the comparison with Vericert, on a board.
