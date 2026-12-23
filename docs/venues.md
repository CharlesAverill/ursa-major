# Publication venues for Ursa Major

Ursa Major sits between verified compilation (PL/formal methods),
hardware/software co-design (architecture), and hardware design
automation (EDA). Each venue below has a note on fit and on what a paper
there would need to emphasize. Submission months are typical and shift
from year to year: check each call for papers.

## What a paper can claim (2026-12-23)

Six reviews in the style of a program committee pushed the claim to this:

1. **A way to verify a compiler for a CPU and synchronous coprocessors**,
   which it calls and waits for:
   any simulation of a CPU compiler, in CompCertO's style, lifts to
   programs next to a device that answers their calls and whose state is
   part of the interface (`device_lift`). Calls from hardware into software
   and back are sound. The compiler for the CPU is reused as it is.
2. **An instance**: CompCert C to x86-64 assembly next to Kôika netlists.
   The circuits refine value-level units cycle for cycle, under CompCert's
   assembly semantics; what the CPU reads is the value of that unit, which
   the circuit's bits encode.
3. **Optimizations** checked by translation validation.
4. **A feasibility study**, not a performance result: one kernel, written
   to suit a unit, that wins by estimate; the others lose. And a comparison
   with Vericert on its own programs, with the differences in memory stated.

What it should not claim:

* speed in general, or a workload where calls between hardware and software
  pay off in practice;
* a verified system on a board: the boards have ARM or RISC-V cores, where
  only the split and the units are proved;
* hardware that works at the same time as the program, on-chip memory, or
  pipelines: none of these is verified;
* that a board's memory is coherent.
* that the program ends if the source does, for `ursa_hardware`: it is about
  what happens in finite runs, and a unit that hangs does not contradict it.
  (`ursa_circuits_whole` does say it, for units that are clocked while the
  CPU waits.)

`ursa_hardware` has the most in one statement, for the default units: from
CompCert C to the netlists with their ports, on their own clock. No theorem
covers all of that for `-fhw-fast`, or for linked files. What holds where:

| | default units | `-fhw-fast` |
|---|---|---|
| open programs, forward | `ursa_correct` | `ursa_fast_correct` |
| two linked files, forward | `ursa_correct_linked` | `ursa_fast_correct_linked` |
| whole one-file programs, all behaviors, next to the circuits | `ursa_circuits_whole` | `ursa_fast_circuits_whole_flat`, for a coherent memory |
| the circuits' states are reached by netlists with a bus port | `ursa_ports` | `ursa_fast_ports` |
| netlists with ports, on their own clock, finite runs | **`ursa_hardware`** | no |

## Tier 1: best fit

| venue | area | fit | the paper's emphasis |
|---|---|---|---|
| **PLDI** (ACM SIGPLAN Conf. on Programming Language Design and Implementation; deadline ≈ Nov) | PL | ★★★ | A verified (or verification-ready) compiler for heterogeneous C, with a working implementation and an evaluation on real code (crypto, flight software). Vericert-style HLS and CompCert extensions have appeared here. Needs the end-to-end theorem at least for a well-defined fragment. |
| **POPL** (ACM SIGPLAN Symp. on Principles of Programming Languages; deadline ≈ Jul) | PL theory | ★★★ (if proof-heavy) | The semantic contribution: joining CompCert's trace semantics with a rule-based HDL's cycle semantics; the device LTS and MMIO-trace erasure; compositional correctness (the CompComp / CompCertO lineage was published here). Needs substantial mechanized proofs. |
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
   the proof plan, the fuzzing results.
2. **Main paper: PLDI or ASPLOS.** Implementation + evaluation on real
   code + the split-correctness theorem proved (the KIR datapath lemmas
   and the stub simulation), with the Kôika bridge at least stated.
3. **Follow-up: POPL or CPP.** The full end-to-end mechanized theorem,
   including pointers (the memory-model question of correctness.md §4).
4. **FMCAD / FPGA:** the hardware evaluation (synthesized Verilog, area and
   frequency), the optimizations (posted upcalls, multi-instruction
   states, local memories), and the verified-HLS comparison with Vericert.
