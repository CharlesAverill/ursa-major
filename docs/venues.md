# Publication venues for Ursa Major

Ursa Major sits between verified compilation (PL/formal methods),
hardware/software co-design (architecture), and hardware design
automation (EDA). Each venue below has a note on fit and on what a paper
there would need to emphasize. Submission months are typical and shift
from year to year: check each call for papers.

## What a paper can claim (2026-12-23)

Seven reviews in the style of a program committee pushed the claims to
these. [models.md](models.md) says which system each theorem is about.

### Contributions

1. **One theorem from CompCert C to a program next to its circuits.**
   `ursa_hardware` and `ursa_hardware_endless`
   ([UrsaMain.v](../ursa/theories-oc/UrsaMain.v)) join three
   developments: CompCert's compiler on open programs
   (CompCertOC), a verified HLS pass, and Kôika's verified compiler to
   netlists. The target is the CPU's assembly program next to the generated
   netlists, with their bus port and clock. The contribution is that it is
   one statement about one system, for generated hardware. No step alone is
   new in kind.
2. **An upcall protocol, proved re-entrant.** A hardware function can stop
   anywhere, have the CPU execute an instruction for it, and go on. The
   instruction can be a call that comes back into the same unit.
   - `ursa_split_correct` and `ursa_split_fast_correct` prove the stub and
     the unit; `ursa_open` carries that to assembly and circuits, with an
     environment that calls back.
   - That it is needed: the first version was wrong. The fuzzer found it on
     CompCert's `fib.c` ([fuzzing.md](fuzzing.md)).
   - `ursa_hardware` covers recursion, but not a library function that calls
     back: there, library functions return without doing so.
3. **Default units run on their own clock.** Their cycles can come at any
   moment between the CPU's steps. The proof puts them off until the CPU
   looks (`fstep_match`, `ursa_free_clock` in
   [UrsaClock.v](../ursa/theories-oc/UrsaClock.v)), because a cycle does
   not depend on memory (`ncyc_noext`) and the stubs don't touch a running
   unit. With fair clocks, an infinite run is one behavior of the source.
   This is for default units only: those of `-fhw-fast` run while the CPU
   waits.
   Silver Oak's machine also runs a device for any number of cycles per
   instruction, for one handwritten driver at a time
   ([related-work.md](related-work.md)). New here are the compiler, the
   events and the infinite runs, not the free clock as such.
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

  The A53 is not the CPU of the theorems, which is x86-64. Against an
  i7-9700K the SHA-3 unit is 3× slower.
- **Speed close to other HLS.** For the same SHA-3 source, Bambu's circuit
  is 2.3× faster, with 40% of the LUTs. Vericert takes 2.07× the
  cycles of Ursa, but only if Ursa's memory answers four loads in one
  cycle, and Ursa needs 4.1× the LUTs. Of the
  27 PolyBench designs, 6 still don't route.
- **A benefit from upcalls or shared memory**, other than accepting more
  programs. How many more is not measured (below).
- **A verified system on a board.** The CPU is CompCert's assembly
  semantics. The bus, the memory system, the FPU and the Verilog printer are
  trusted, and the boards have ARM or RISC-V cores.
- **Overlap, on-chip memory or pipelines.** While a unit runs, the CPU only
  polls. No verified unit has a memory of its own, or a pipeline.
- **That the CPU is never stuck, from the statements alone.** For default
  units, `ursa_hardware` says that a run can go on, and a clock cycle is
  enough for that ([models.md](models.md)).

| what holds | theorem |
|---|---|
| netlists with ports and clock, whole one-file programs, finite runs | **`ursa_hardware`** |
| the same, infinite runs with fair clocks | **`ursa_hardware_endless`** |
| circuits clocked while the CPU waits, whole one-file programs, all behaviors | `ursa_circuits` |
| open programs, forward | `ursa_open` |
| two linked files, forward | `ursa_linked` |

## Two ways to position it

This is a choice for the author. The theorems are the same in both.

| | **Present: verified heterogeneous compilation** | **ALTERNATIVE: verified HLS with a sound software fallback** |
|---|---|---|
| Claim | A C program is split between a CPU and circuits, and the whole does what the source does | Any C function can be given to a verified HLS compiler. What the circuit can't do, the CPU does, and the result is still correct |
| Compared with | Lightbulb, CakeML on Silver, CertiKOS drivers | Vericert first, then Bambu and LegUp |
| What carries it | Contributions 1 and 3 | Contribution 2, then 1 |
| Rejection that the reader has in mind | "Why split a program?" | "What does an HLS compiler do with a call to `printf`?" It refuses the program |
| Objections it answers | "It is only another HLS" | "Upcalls only accept more programs": that is the claim. "No workload wins": a fallback has to be correct, and cheap when it is not used |
| Objections it does not answer | No proved setting is shown to be useful. The CPU isn't verified. ARM and RISC-V aren't covered end to end | The hardware is compared as HLS: Bambu is 2.3× faster on SHA-3, and Vericert's memory is in its theorem. Inlining removes many calls, so the need for a fallback has to be shown |
| What it still needs | A workload where the split pays, on a board; best with the CPU of the theorem | The count below. The cost of a fallback as a function of how often it is used (the checkpoint table in [performance.md](performance.md) is a start, by estimate). Units that route and are not 4× larger |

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

What speaks against it: Bambu compiles all 8 kernels without a CPU. With
enough inlining only volatile accesses and a few calls are left. And 12
functions chosen to suit hardware are not a sample of C.

**What is missing** is the count over the corpus: how many of its functions
a compiler without upcalls would refuse, and for what. The fuzzing results
record only whether the output was right. But the compiler writes the
answer: a unit's `.kir` file has an `upcall-kind` for each instruction that
the CPU does. No simulator is needed, so it is one compilation per source
file (or per function, see below), with the include paths of `corpus.py`:

```sh
# writes FILE.kir; URSA_HWGEN=/bin/true skips the simulation model
URSA_HWGEN=/bin/true ccomp -S -fall '-fhardware-functions=*' FLAGS FILE.c
grep -E '^ ?\((name|upcall-kind|store) ' FILE.kir
```

- With `FLAGS` = `-fhw-fast`, a function with no `upcall-kind` line runs in
  hardware completely. The others need the CPU: `call`, `builtin` (volatile
  accesses among them), or `op`. Leave out an `op` that is the address of a
  global or of the frame, which another compiler would have as a constant
  (the `upcall-desc` line shows it).
- An HLS compiler inlines calls, so that count is too high. Hardware
  functions are never inlined, so the fair count takes one function at a
  time, not `*`, with `-fhw-fast -fhw-inline -fhw-inline-loops
  -fhw-inline-size=2000`. What is left is recursion, function pointers,
  library functions and what is too large.
- With no `FLAGS`, `load` and `store` show the functions that touch memory
  other than through the stack pointer. This is an upper bound for shared
  memory: an array in the frame is accessed through a register.
- Weigh the count by function and by program, and say how many upcalls are
  executed (`URSA_STATS`): a function whose only call is an error path is
  the best case for a fallback.

The commands were tried on `ursa/tests/unit/calls.c` only.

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
