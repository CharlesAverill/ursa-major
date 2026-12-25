# Evaluating Ursa Major on real hardware

This document plans how to measure, on physical boards, whether
heterogeneous (CPU + FPGA) execution of Ursa Major programs beats
homogeneous (CPU only) execution in **execution time** and **energy**.

## 1. Hypothesis, stated so it can be tested

> For compute-heavy kernels (crypto, DSP, control laws), the HW/SW
> program produced by Ursa Major completes the task in less time **and**
> with less energy than the same program compiled entirely for the CPU.

Two precise points:

* **Energy, not power.** Energy per task = ∫ P(t) dt over the run
  (joules). The heterogeneous system will usually draw *more* power while
  running, since the CPU and the FPGA fabric are both on, plus the
  fabric's static power. It wins on energy only if it finishes enough
  sooner. We report average power too, but energy per task and the
  energy-delay product (EDP = energy × time) are the headline metrics.
* **Expected outcome: it depends on the program.** With the default
  options a unit executes one RTL instruction per cycle, and sends every
  memory access back to the CPU as an upcall over the bus: it loses to
  the CPU. With the verified optimizations (`-fhw-fast` and others) a unit
  does several operations per cycle and reads memory itself. Then we
  estimate a win of 1.63× on long chains of hashes, and none on the
  workloads of §4 ([performance.md](performance.md)). The evaluation is
  designed to show that progression (§6), so it is informative also where
  the hypothesis fails.

**What the theorems say about these boards.** The boards below have ARM or
RISC-V cores. The end-to-end theorems are for x86-64 and AArch64, and the
compiler for AArch64 is extracted from the proof ([arm.md](arm.md)). The
theorems don't cover a board's bus and memory order, nor RISC-V.

## 2. Boards

Ursa Major's split happens at CompCert's RTL. That is after instruction
selection, so the operations a unit has to implement are those of the CPU
(`ursa/arch/<cpu>/HWArch.v`), but before register allocation. The CPU side
can be any CompCert target for which that file is written, with a back
end in `compcertoc/`. The end-to-end theorems are for x86-64 and AArch64, on CompCertOC; for RV64
the units and the split are proved, and the CPU's back end next to them is
not ([correctness.md](correctness.md)). A board needs: a hard CPU
that CompCert targets, FPGA fabric on the same chip (MMIO latency of tens
of cycles, not the ≈1 µs of PCIe), Linux or bare-metal support, and a way
to measure power.

| board | CPU (CompCert target) | FPGA | approx. price | role |
|---|---|---|---|---|
| **AMD Kria KV260** (Zynq UltraScale+ K26 SOM) | 4× Cortex-A53, 1.3 GHz (`aarch64`) | 256K logic cells | ≈ $250 | **primary**: cheap, modern, Ubuntu support, AXI interconnect |
| **AMD ZCU104 / ZCU102** (Zynq UltraScale+) | 4× Cortex-A53 (`aarch64`) | 504K / 600K cells | ≈ $1.7k / $3.2k | **power-accurate**: on-board INA226 monitors per supply rail (CPU vs. fabric), readable from Linux |
| **Microchip PolarFire SoC Icicle Kit** | 4× RV64GC U54, 600 MHz (`riscV`, 64-bit) | 254K LEs, low-power flash FPGA | ≈ $500 | **RISC-V / low-power**: low static FPGA power favours the energy claim; RISC-V matches the Kôika ecosystem |
| Digilent Zybo Z7 / TUL PYNQ-Z2 (Zynq-7000) | 2× Cortex-A9, 650 MHz (`arm`) | 53K–85K cells | ≈ $150–300 | budget option; older 32-bit CPU |

Recommendation: start on the **Kria KV260**. Add a **ZCU104** if per-rail
power attribution matters for the paper. Use the **Icicle Kit** for the
RISC-V and low-power angle. Avoid x86 + PCIe FPGA cards (e.g. Alveo) for
this design: per-upcall PCIe latency would dominate.

Prices are approximate, and board details should be checked against
current vendor documentation before purchase, especially which supply
rails have on-board monitors.

## 3. Engineering needed to run on a board

1. **CPU side.** *AArch64 and RV64: done, tested under QEMU.*
   `dune build @aarch64` and `@riscv64` build cross compilers
   (`_build/default/dist-aarch64`, `dist-riscv64`) with the
   `aarch64-linux-gnu-` and `riscv64-linux-gnu-` tools. Another CPU needs CompCert configured for
   it, and its own `ursa/arch/<cpu>/HWArch.v` and `Ursaarch.ml` (its
   operations, as hardware); the stubs need no change: they are RTL.
2. **MMIO.** Replace the simulated bus (`ursa_sim.cpp`) with real accesses.
   `__ursa_mmio_read/write` become `volatile` loads and stores to the
   unit's window (`base + idx*8`). The window is mapped through a Linux
   UIO driver (or `/dev/mem` for experiments), or physically on bare
   metal. These are the same external functions, so the trace-level
   correctness story is unchanged.
3. **Hardware side.** Wrap each Kôika-generated Verilog module in an
   **AXI4-Lite slave**. Register index *i* sits at offset `8*i`; 64-bit
   registers are split into two 32-bit halves where needed. Add a cycle
   counter register to the wrapper for the hardware-side timing in §4.
   Generate this wrapper from `ursa-hwgen`, next to the Cuttlesim model.
4. **Build flow.** Vivado (AMD) or Libero (Microchip) project from a
   script: Kôika Verilog + wrapper + the vendor's processing-system block
   gives a bitstream. Record utilization (LUT/FF/DSP/BRAM) and the timing
   (Fmax) report for every design.
5. **Correctness on board.** Run the differential tests and the fuzzer's
   `--mode each` on the board: identical output to the CPU-only build is a
   precondition for any timing or energy number.

## 4. Measuring execution time

* **Clock source.** Use the CPU's architectural counter: `CNTVCT_EL0` on
  AArch64 (fixed frequency, readable from user space) or `rdcycle`/`rdtime`
  on RISC-V. `clock_gettime(CLOCK_MONOTONIC_RAW)` is the portable fallback.
  The AXI wrapper's cycle counter gives the time spent inside the unit.
* **What is timed.** The whole task (e.g. hash a 1 MiB buffer 100 times),
  including every MMIO transaction and upcall. Bitstream loading and
  program start-up are excluded and reported separately, since the FPGA
  is configured once per deployment, not per task.
* **Breakdown** (from counters in the stub and the wrapper):
  `T_total = T_cpu-only-code + T_hw-cycles + T_upcalls + T_mmio`. This tells
  which optimization pays off.
* **Hygiene.**
  * Fix the CPU frequency (`performance` governor or a pinned frequency)
    and pin to one core (`taskset`).
  * Warm up, then repeat at least 30 times in randomized configuration
    order.
  * Report the median and a bootstrap 95% confidence interval.
  * Check the output of every run.
* **Workloads** (from the fuzzing corpus, so correctness is already
  established):
  * SHA-256, AES-128, ChaCha20-Poly1305 (crypto-algorithms, Monocypher,
    OpenSSL libcrypto);
  * the ROSACE flight-control step function;
  * FIR, FFT and ADPCM (DSP);
  * one control-dominated program as a negative control (e.g. DEBIE
    telecommand handling), where hardware is *not* expected to help.

## 5. Measuring energy

Energy is measured at three levels, in order of accuracy.

1. **Board input power (primary, reported number).** Put a high-rate
   power analyzer in series with the board's DC input:
   * a **Joulescope JS220** (≈ $1k, 2 Msps, ±0.5 %), or
   * a bench DC power analyzer / SMU (e.g. Keysight N6705C).

   A budget option is an INA228 shunt monitor read by a microcontroller at
   ≥ 1 kHz. A USB power meter is too slow and coarse. Mark the task
   boundaries with a GPIO toggled by the program at start and end, wired
   to the meter's trigger input. Then
   `E_task = ∫_{start}^{end} V·I dt`.
2. **Per-rail attribution (ZCU102/104).** Read the on-board INA226 rail
   monitors (CPU cluster, fabric core voltage, DDR) through Linux `hwmon`
   during the same runs. This separates CPU energy from FPGA energy.
3. **Estimates (before a board is available).** Vivado's power
   estimator on the implemented design, with switching activity from
   simulation (SAIF/VCD from Cuttlesim or Verilator). Treat these as
   predictions to be checked against §5.1.

* **Idle baselines.** Measure board idle power with (a) the FPGA
  unconfigured or its fabric powered down, and (b) the bitstream loaded
  but idle. Report total energy (the honest number) and dynamic energy
  (total minus idle × time).
* **Fairness.** The homogeneous baseline must not pay for an idle
  configured FPGA. Configuration (a) is the baseline for CPU-only runs;
  configuration (b) is reported as well, to show what the fabric's static
  power costs.

## 6. Experimental matrix

| configuration | compiler | what it shows |
|---|---|---|
| SW-gcc | `gcc -O2` (CPU only) | realistic homogeneous baseline |
| SW-ccomp | CompCert (CPU only) | the verified homogeneous baseline |
| HW-v0 | Ursa Major today | cost of the current design (upcall per memory access) |
| HW-v1 | + local on-chip memory | effect of the largest optimization |
| HW-v2 | + DMA, several ops/cycle, pipelining | the target design |
| HLS reference | vendor HLS (Vitis HLS) on the same kernel | unverified upper bound |

For each workload × configuration, report:
* time (median, 95% CI) and energy per task (median, 95% CI);
* average power, EDP, and speedup / energy ratio versus SW-gcc and
  SW-ccomp;
* LUT/FF/DSP/BRAM and Fmax for the hardware configurations.

**The hypothesis is supported** for a workload when HW-vN is
significantly faster *and* uses significantly less energy than both
software baselines (non-overlapping 95% CIs). Report all workloads,
including those where it fails; the negative control should fail.

## 7. A first estimate without a board

Before buying hardware, a back-of-the-envelope model from the simulator:

```
T_hw  ≈ cycles(Cuttlesim) / Fmax  +  upcalls × (T_upcall_cpu + k × T_mmio)
E_hw  ≈ T_hw × (P_cpu_active_or_waiting + P_fpga_static + P_fpga_dynamic)
E_sw  ≈ T_sw × P_cpu_active
```

* `cycles` and `upcalls` come from `URSA_TRACE` (to be extended into a
  summary counter);
* `T_mmio` ≈ 100–300 ns per AXI-Lite access on Zynq UltraScale+ (to be
  measured);
* `k` is the number of MMIO transactions per upcall;
* the power figures come from data sheets and the Vivado estimator.

This model tells, for each corpus kernel, how far HW-v0 is from break-even
and which optimization closes the gap. It is the quantitative bridge from
the fuzzing campaign to the hot-path analysis in roadmap.md.

## 8. How often a unit needs the CPU (2026-12-23)

A unit stops for what it can't do, and the CPU does it (an upcall). An HLS
compiler without that has to inline it or refuse the function. How often does
it matter? `ursa/perf/fallback.py` counts, on the fuzzing corpora and
OpenSSL's libcrypto: 1573 distinct functions, each compiled alone as
hardware. `main` and variadic functions are not among them. Results:
`ursa/perf/results/fallback-2026-12-23.json`.

**By function.** Functions that run in hardware completely:

| setting | functions |
|---|---|
| default | 93 (6%) |
| `-fhw-fast` | 587 (37%) |
| `-fhw-fast -fhw-inline -fhw-inline-loops` | 750 (48%) |
| if every call to a function with known source were inlined | 975 (62%) |

What the other 598 (38%) need, by the strongest reason:

| | functions |
|---|---|
| input and output, `exit`, time | 118 |
| function pointers, recursion, variadic calls | 87 |
| `malloc`, `free` | 18 |
| volatile accesses and builtins | 198 |
| operations that our units don't have (some comparisons and divisions) | 126 |
| library functions that only compute (`memcpy`, `strlen`, `sin`) | 51 |

The first three rows, 223 functions (14%), need software. The last two are
work that a better compiler, or the library's source, would save.

**Vericert** accepts 118 of the 1573 (7%), half of them with at most 5 RTL
instructions. All of them are among the 975. Its first error is mostly an
address that it doesn't support (655) and only for 108 functions a call. So
most of the difference is not the fallback, but memory shared with the
program and operations. It is also not what Vericert is for: it takes whole
programs whose arrays are local.

**By call.** 209 functions of 31 programs that their tests call, in 627 runs of
the Cuttlesim models, all with the right output. With inlining:

| | functions |
|---|---|
| no call makes an upcall | 106 |
| some calls do | 7 |
| every call does | 96 |

So the fallback is rarely a rare path here: a function that needs the CPU
needs it in nearly every call (a median of 16 upcalls per call by default,
and 1 with `-fhw-fast`). It makes the function correct, not fast.

**Which theorem covers them** (counted again on 2026-12-24, with
`-fhw-fast -fhw-inline -fhw-inline-loops`; 1575 distinct circuits with that day's
compiler). The theorems are not equally strong ([correctness.md](correctness.md) §0),
and it depends on the program that the function is in:

| the program | the unit | functions | strongest theorem |
|---|---|---|---|
| one file | no floating point | 344 (22%) | `ursa_board`: netlists, wrappers, memory as bytes |
| several files, with `-fwhole-program` | no floating point | 856 (54%) | the same |
| one file, or several with `-fwhole-program` | floating point | 200 (13%) | `ursa_words`: netlists with their bus ports, no wrappers |
| libcrypto (OpenSSL) | no floating point | 175 (11%) | `ursa_open_backward`: each file as an open program, next to the units' specification |

So the strongest theorem covers 1200 functions (76%), each as the only hardware of its
program, if the program's files are compiled together. `-fwhole-program` links
them with CompCert's own linker for source programs before the proved part
([correctness.md](correctness.md) §6). Without it, a program of several files has only
the theorem of the last row, and for two files `ursa_linked`, forward. All 38 programs with several files link that way and
behave the same in software. With each of their functions in hardware, one at a time, all 1354
runs are right (with `sha256`, which has one file). OpenSSL's makefiles compile file by
file, so it was not tried. The units were counted from files compiled alone; with
`-fwhole-program`, inlining can cross files. Library functions that call back into the program
(`qsort`) are not in `ursa_board`; a search found no such call in the 38.

## 9. The same functions, unchanged, given to Bambu (2026-12-24)

The claim to test: C functions move into hardware without rewriting them and
without breaking the program. Bambu (PandA 2026.11) is a mature open-source HLS
compiler. How much of section 8's corpus does it take as it is, and is what it
makes right? `ursa/perf/unchanged.py` measures; results in
`ursa/perf/results/unchanged-2026-12-24.json`.

### 9.1 Protocol (written before the measurement)

**Input.** The 1573 distinct functions of section 8, one at a time, as the top
function. Every tool gets the same source, preprocessed by our compiler.

**Accepted unchanged** means: exit status 0, a netlist for the function, and a
definition in it for every module that it instantiates.

**Every reasonable chance for Bambu.** A function counts as accepted if one of
these works. `-O2 -m64`, a 64-bit address bus, Bambu's libm where it is needed;
soft floating point is its default.

1. *plain*: the file of the function. Bambu has no CPU to call, so the other
   files of the program (or of libcrypto) that define functions and variables
   that it uses are added.
2. *wrapper*: if it can't take the interface (`void *`, a structure by value, a
   pointer as the result), a top function that the script writes, with
   `unsigned char *` for each pointer.
3. *slice*: the files without the functions that this one doesn't reach. Bambu
   crashes on some files because of another function in them.
4. *O1*: `-O1 --memory-allocation-policy=NO_BRAM`.
5. If its C front end complains: the original source, with Bambu's own headers.

The function itself is never changed. Ursa Major gets two tries: `-fhw-fast
-fhw-inline -fhw-inline-loops`, and `-fhw-fast`. Limits: 120 s for each run (and
6 GB of address space).

**Accepted, meaning changed.** Bambu makes whole-hardware circuits. Some of
what it accepts means something else in a program that stays software around the
circuit. These are not miscompilations, and are counted apart:

* *dropped*: a call whose hardware does nothing. `printf`, `exit`, `abort` and
  `assert` become modules whose effect is between `synthesis translate_off` and
  `translate_on`: it exists in simulation only;
* *own heap*: `malloc` and `free` work on a pool inside of the circuit;
* *own globals*: a global variable that the function reads and other code
  writes, or the reverse. The circuit has a copy, with the initial value
  of the C source. Someone has to write the code that keeps the two equal.

**With glue** (defined 2026-12-24, after the first results and before measuring
it). Own globals are a matter of configuration as much as of meaning: whoever
puts Bambu's circuit next to a CPU gives it pointers to the shared memory. So a
second round lets a script write what an integrator would, without looking at the
function:

* each global variable that can change and that the function reaches becomes a
  parameter of the top function, a pointer to it; constant tables that contain the
  address of such a variable too;
* in the circuit's C, `x` becomes `(*pointer_to_x)`. Clang's syntax tree gives the
  places. The top function sets the pointers;
* in the program, the call gives the addresses.

This is Bambu's usual interface for shared data (a pointer parameter, memory
outside of the circuit). `--expose-globals` would need copies in and out, whose
extent somebody has to choose. The glue leaves alone: static variables inside of a
function, variables of libc, the texts of string literals, `malloc`, `printf` and
function pointers. The first 350 functions, the harness, the limits and the
classes stay the same; `-O1` is the second try.

**Right or wrong.** The programs' own calls are the test. The program runs as
Bambu's testbench (`--simulate`, Verilator, `--tb-memory-mapping=SHARED`), and
the calls of the function go to the circuit. Around each call, up to a limit,
the harness saves the program's memory, calls the C function, saves what it did,
restores, calls the circuit, and compares the result and all of that memory.
The same harness runs Ursa Major's units.

**Refused** functions are classified by the reason.

**Changed after the pilot** (40 functions, read by hand): the slices, which let
Bambu take more; and the wrappers, which first passed pointers as integers. That
is legal C, but Bambu's circuits then lost stores, so those results were thrown
away and measured again.

### 9.2 What is accepted

| tool | accepted unchanged | accepted, meaning changed | refused | timeout |
|---|---|---|---|---|
| Ursa Major | 1571 | 0 | 0 | 2 |
| Bambu, the function as it is | 868 (55%) | 599 (38%) | 103 (7%) | 3 |
| Bambu, with a script's glue for global variables | 1344 (85%) | 123 (8%) | 103 (7%) | 3 |
| Vericert (section 8; 60 s, one try) | 118 | not examined | 1379 | 76 |

**The 38% were mostly configuration.** 488 of the 599 have their own copy of global
variables, and a script removes that for all but 12. What is left, 8%, is of
another kind (below). So the number to quote for Bambu next to a CPU is 85% kept,
8% changed, 7% refused, and not 38%.

**Bambu refuses little.** 93% go through, most of them (1146) in the plain way.
186 needed a wrapper, 83 a slice, 49 both, 3 a slice and `-O1`. "HLS rejects most
C" isn't true of it.

**Accepted is not the same as done in hardware.** Ursa Major takes nearly
everything because a unit can call the CPU; 48% never need it (section 8).

**The two timeouts of Ursa Major** are the compiler's: `blake2b_compress` of
Monocypher takes 3 minutes, `ammunition_arithm_test` more than 2.

**Accepted, meaning changed** (by the strongest; a function can have several):

| | as it is | with glue |
|---|---|---|
| dropped: `printf` (50), with `putchar` (4), `exit` (1) | 50 | 50 |
| own heap | 15 | 15 |
| calls a function pointer | 46 | 46 |
| own globals | 488 | 12 |

* *Dropped.* By default Bambu defines `printf(...)` as nothing (`bambu --help`,
  `--experimental-setup`). It gives no message.
* *Function pointers.* The circuit writes the arguments to the pointer's address
  and waits for a hardware module there to answer. With a C function behind the
  pointer it doesn't end.
* *Globals* are most of it, and the corpus is a reason: TACLeBench programs keep
  their data in global variables. It isn't an error of Bambu, whose circuits are
  meant to own their data. In a small test, without glue, the circuit saw neither the program's
  writes nor the reverse, also with `--expose-globals`,
  `--memory-allocation-policy=NO_BRAM` or `--tb-memory-mapping=SHARED`. The first
  gives a port, with which one can write the copies by hand.

**The glue** (9.1) concerns 622 functions, those that reach a variable that can
change. Bambu takes 618 of them with it. For a function it is 14 lines (median; 90%
need at most 109, the longest 573), 2 variables and 11 changed places in the C. No
one has to understand the function, but the C does change: "without rewriting" holds
for the programmer, not for the text.

* 4 are refused with the glue: 3 for recursion or a crash that comes with it, 1 for a
  call through a pointer. They count above as they are without it (3 with own
  globals). `anagram_main` was accepted before probably because its private globals
  never change, so that the code with the recursion could be removed.
* 9 still share a static variable inside of a function, which the script leaves
  alone. One could move it out by script too.
* What no such script does: `printf`, a shared heap, function pointers, recursion.
  These are 123 changed and at least 45 refused functions (11% together).

**Refused**, by the reason:

| | functions |
|---|---|
| a function that it calls returns a structure by value (crash of the front end) | 36 |
| recursion | 30 |
| OpenSSL's big numbers and what they reach: error handling, pointers to incomplete structures (crash) | 17 |
| `fprintf`, `perror`, `fwrite` | 14 |
| internal error | 3 |
| other crash of the tool | 2 |
| function pointer | 1 |

The first row is Monocypher's test functions, nearly one pattern. Bambu's
[documentation](https://panda.dei.polimi.it/wp-content/uploads/M04.2Bambu.pdf)
names recursion and structures returned by copy as not supported.

### 9.3 Is it right?

350 functions: the first ones, in a random order with a fixed seed, of the 1116
that Bambu accepts, that a program outside of OpenSSL calls, and that the harness
can compare. (304 plain, 44 with a wrapper, 2 slices. For 33 of them Bambu's
testbench, which compiles the source as C++, needed a wrapper too.) Both tools run
the same functions; up to 21 calls of each, about 2600 in all.

| | Ursa Major | Bambu, as it is | Bambu, with glue |
|---|---|---|---|
| functions | 350 | 350 | 350 |
| right | 349 | 203 | 315 |
| **wrong circuit** | 0 | **2** | **4** |
| own globals | 0 | 113 | 4 |
| own globals, not confirmed | 0 | 5 | 0 |
| own heap | 0 | 3 | 3 |
| a call does nothing | 0 | 8 | 8 |
| function pointer | 0 | 7 | 7 |
| libm: the last bit differs from glibc's | 0 | 2 | 2 |
| undefined behaviour in the C | 1 | 1 | 0 |
| Bambu's testbench can't pass a null pointer | 0 | 4 | 4 |
| no end | 0 | 2 | 1 |
| refused with the glue | 0 | 0 | 2 |

The glue applies to 159 of the 350; the others were not run again.

**What the glue does.** Of the 113 + 5 with own globals, 110 become right, 2 turn out
to be wrong circuits, 2 are refused and 4 stay. The two that didn't end were waiting
for a variable, and are right. One that was right by accident no longer ends in 400 s
(`Acquisition_Tests`, DEBIE's whole test loop). The 4 that stay: static variables
inside of functions (3), and one that stores the address of a constant table of the
circuit. Of the 320 functions whose meaning the glue keeps, by the analysis of 9.2,
308 are right.

**How the causes are known**, without glue (the 147 that are not right):

* *Own globals.* The C code that Bambu got was also compiled by clang into a
  library with global variables of its own, and put in the place of the circuit.
  For 113 functions exactly the same calls differ, in the same places and by the
  same values. For 5 the library itself dies at a pointer that nobody set. The glue
  confirms it, and the same check was made with it.
* *libm.* Bambu's `sin` and `sinf` differ from glibc's by one unit in the last
  place in a few percent of the calls. C allows that.
* *Undefined behaviour.* `epic_build_pyr` reads past the end of an array
  (AddressSanitizer). Bambu is not to blame. With the glue it reads the same bytes
  as the C program.

**Ursa Major's one difference** is `base64_test`, which compares a buffer that it
never set. The C program fails too when the stack isn't clean before the call.
With `buf = {0}` the unit is right. On all 1197 functions that are called and
that the harness can compare, 1196 are right.

**Bambu's wrong circuits** (4 of 350). The last two were hidden behind the private
globals:

* `aes_key_setup` (crypto-algorithms): every S-box access reads 0, so all round
  keys are wrong, also from the unmodified file. Reduced to 15 lines without
  undefined behaviour: `ursa/perf/repro/bambu_rom.c`. On it, Bambu's own testbench
  reports the difference with default options. In the Verilog the outputs of the
  memory with the table are connected to nothing. `-O0`, `-O1`,
  `--rom-duplication`, `--disable-function-proxy` and a larger
  `--distram-threshold` don't help. `aes_encrypt_ccm` and `aes_decrypt_ccm`, which
  use it and are not in the sample, are wrong for the same reason.
* `aes_ccm_test` returns 0 instead of 1. It contains the same key setup; without
  that defect it is still wrong. The second cause was not found.
* `setup_bodies` (compcert/nbody): two multiplications of doubles by different
  constants give results 2^1024 too small. Reduced to two lines, without glue:
  `ursa/perf/repro/bambu_mul.c`. It needs `-m64`, which these runs use because a
  64-bit CPU's pointers need it; without it the circuit is right. Bambu's own testbench
  reports it.
* `Convert_AD` (DEBIE): the result of the conversion is stored as 0. With
  `--serialize-memory-accesses`, which ignores the alias analysis, it is right. The
  plain C code of the glue, compiled by clang, is right too. Not reduced.

### 9.4 What rewriting the refused ones would take

| function | why refused | by hand |
|---|---|---|
| `quicksort` (compcert/qsort) | recursion | a stack in an array, with a bound on its depth |
| `BottomUpTree` (binarytrees) | recursion, `malloc` | the same, with the partial results on it; and a pool that the software shares |
| `alloc` (Monocypher's tests) | `fprintf`, `exit` in an assertion | an error code, and a check in each caller |
| `chacha20` (Monocypher's tests) | `next_input` returns a structure | an output parameter, in `next_input` and at each of its calls |
| `BN_mod_word` (OpenSSL) | reaches the error handling: variadic, recursive, 5 files | cut it out, and give errors back as a number |

This is an estimate from reading; nothing was rewritten.

### 9.5 The other side

* **Bambu's circuits are faster.** On the 136 functions that both get right and
  where Ursa Major makes no upcall, Bambu needs half the cycles (ratio 2.13,
  geometric mean; Ursa Major needs fewer for 19). And Ursa Major's memory answers
  without a wait here, while Bambu's external memory takes 2 cycles for a read.
  With the glue, Bambu's data are in the shared memory too: its circuits then need
  twice their cycles (25 functions), and the ratio is 1.87 over 182 functions.
  Cycles for one call, without glue:

  | | Ursa Major | Bambu |
  |---|---|---|
  | `maj` (Monocypher, SHA-512) | 2 | 1 |
  | `MixColumns` (AES) | 351 | 22 |
  | `sha_transform` (TACLeBench) | 896 | 521 |
  | `rijndael_dec_decrypt` | 683 | 127 |
  | `des_key_setup` | 5530 | 2480 |
  | `susan_thin` (floating point) | 17837 | 29756 |

* **A function that calls the CPU is right and slow.** The unit's cycles don't
  contain the CPU's work: `aes_decrypt_ctr` takes 2 cycles, because the CPU does
  all of it. So there is no ratio for the 59 functions with upcalls.
* Clock and area were not measured here (see `comparison/README.md`).

### 9.6 Limits

* Vitis HLS and SmartHLS were not run. Nothing here is about them.
* LegUp 4.0 has a hybrid flow for a CPU and accelerators, the closest relative. It
  can't be run here: its server doesn't answer, the archived
  [download page](https://web.archive.org/web/20171225170411/http://legup.eecg.utoronto.ca/download.php)
  asks for a name and a licence that forbids passing it on, and its
  [manual](https://web.archive.org/web/2016/http://legup.eecg.utoronto.ca/docs/4.0/legup-4.0-doc.pdf)
  needs Altera's `sopc_builder` and ModelSim to simulate the hybrid system.
* The glue is ours. An integrator might write better glue (copies in bursts, fewer
  pointers), or put the pointers in registers behind a bus. It was checked in simulation only.
* The corpus is a compiler's: CompCert's and TACLeBench's programs, crypto,
  libcrypto. It was collected for CompCert, so our front end takes all of it, and
  it has many small functions. Code written for HLS would suit Bambu better.
* Taking functions one at a time suits a tool with a CPU. Bambu's users give it a
  whole kernel with its data. Then its own globals are an advantage: they are faster.
* The harness leaves out 81 functions: 70 with static local variables, 11 with
  structures by value. It doesn't run OpenSSL (175 functions), and 120 are never called.
* "Meaning changed" is a static analysis of the LLVM code, checked by the runs of 9.3 only.
* It compares simulations. No board, no synthesis.
* The programs' inputs are few. "Right" means right on up to 21 calls.
