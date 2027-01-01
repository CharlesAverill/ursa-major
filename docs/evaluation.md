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
RISC-V cores. The end-to-end theorems are for x86-64, AArch64
([arm.md](arm.md)) and RV64 ([riscv.md](riscv.md)), and all compilers are
extracted from the proof. The theorems don't cover a board's bus and memory
order.

## 2. Boards

Ursa Major's split happens at CompCert's RTL. That is after instruction
selection, so the operations a unit has to implement are those of the CPU
(`ursa/arch/<cpu>/HWArch.v`), but before register allocation. The CPU side
can be any CompCert target for which that file is written, with a back
end in `compcertoc/`. The end-to-end theorems are for x86-64, AArch64 and RV64,
on CompCertOC ([correctness.md](correctness.md)). A board needs: a hard CPU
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
power attribution matters. Use the **Icicle Kit** for the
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
   unit's window (`base + idx*8`), with two barriers: written, in
   [ursa_mmio.c](../ursa/board/ursa_mmio.c), and not run on a board. The window is mapped through a Linux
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

## 10. How much of the work moves, and does it pay? (2026-12-24)

"Accepted" (section 9) is not "moved into hardware": a compiler whose circuits
ask the CPU for everything would be accepted as often. This section measures how
much of a function's work its unit does, whether any unchanged function would
beat the CPU, and what it takes to get one there. `ursa/perf/share.py` measures;
results in `ursa/perf/results/share-2026-12-24.json`.

### 10.1 Protocol (written before the measurement)

**Work** is counted in executed CPU instructions, by a plugin for QEMU's user
emulation, on x86-64. The same run gives the same count.

* *W* = the instructions of all calls of the function in the software build
  (`ccomp -fno-hardware`), with everything that it calls, libc too.
* *C* = the part of it that the CPU still does in the build with the unit: the
  instructions of the functions that the unit calls, with everything that they
  call, plus what each upcall is for: 1 instruction for a load, a store, an
  address, an operation or the call itself, 2 for a comparison with its branch,
  and 2 for every 8 bytes of a copied structure.
* The **share in hardware** is 1 − *C*/*W*, and 0 if that is negative. (It can
  be: a function that software inlines has a call and a frame when a unit calls
  it.) One number for a function: the sum over all its calls in the program's run.
  If a callee calls the function again, that call's unit counts as hardware too.
* **Overhead** is counted apart, and not in the share: the instructions of the
  stub (saving registers, the arguments, asking for the status, choosing the
  service), and the accesses to the unit over the bus. The simulator's own
  instructions are in neither. What the stub does for an upcall is in *C* and also in
  the overhead: the two can't be told apart there.
* **Relief**: the instructions that the CPU executes for the call in the build
  with the unit (stub and callees), against *W*. Below 1, the CPU has less to do.
  A function can have a share of 90% and a relief above 1.

**Settings.** `default`; `fast` (`-fhw-fast`); `inline` (`-fhw-fast -fhw-inline
-fhw-inline-loops`); and `tuned` for 10.4: `inline` with `-fhw-load-ports=1
-fhw-sched -fhw-simp -fhw-cut-loops -fhw-chain=12`, the options of
`performance.md` that gave the fastest unit. The theorems cover all of them.

**Functions.** The 209 of section 8, and all others outside of OpenSSL that their
program calls. One function at a time is hardware. The program's output has
to be right.

**The baseline.** A "compiler" that upcalls everything accepts every function
too. It is made with the same compiler: the unit of `f` only calls the software
`f`, and returns what it returns. It runs through the same measurement, on the 209.

**Does it pay?** The estimate of `performance.md` for a Cortex-A53 at 1.33 GHz
next to the unit:

* *software*: the instructions of `gcc -O3` for AArch64, counted in QEMU, at
  two per cycle, the most that an A53 can issue. That is the best case for software;
  one per cycle is given too.
* *unit*: (cycles + (loads + stores) × (L + 6)) / clock + 150 ns × (bus accesses +
  stores) + the CPU's instructions, at two per cycle. L is the memory's latency,
  2, 10 or 20 cycles.
* First every function with a clock that flatters the unit: 71 MHz, the best that
  any of our units has reached. What survives, or comes close, is placed
  and routed, and gets its own clock.

**The walk (10.5).** The function: the public function of the corpus' SHA-3,
`keccak` of CompCert's tests (after Saarinen's "readable" code). Why this one:
a chain of SHA-3 hashes, written for the unit, is the only kernel that we know to win.
So the walk tests the rewriting, not the choice of the algorithm; and it is the most
favourable choice that we know, not a typical one.

**Changed after the first runs.** (1) Software calls some functions nowhere, because the
compiler inlines them everywhere, which it does not do with a hardware function. For
these, *W* is from a software build with `-fno-inline`. (2) In the first
version of the baseline the compiler inlined some small functions into the forwarding unit, so
that it did their work. They are no longer static. (3) In the walk the
flags also have `-fhw-inline-size=5000` and `-fhw-unroll`: without the first, `keccakf` is not inlined.

### 10.2 The share

1398 functions outside of OpenSSL; 1236 are called by their program. Every one that ran to its end gave the
right output: 4927 programs in the four settings. 17 runs did not end in 300 s of emulation (11 in
`default`, 6 in `fast`); all ended in `inline` and `tuned`, with a limit of 40 minutes.

Functions by the share of their work that the unit does:

| setting | functions | ≥ 99% | 90 to 99% | 50 to 90% | 1 to 50% | < 1% | mean | median |
|---|---|---|---|---|---|---|---|---|
| `default` | 1225 | 75 | 59 | 467 | 375 | 249 | 45% | 48% |
| `fast` | 1230 | 471 | 62 | 140 | 320 | 237 | 56% | 70% |
| `inline` | 1236 | **618 (50%)** | 81 | 116 | 239 | **182 (15%)** | 66% | 99% |
| `tuned` | 1236 | 618 | 81 | 116 | 239 | 182 | 66% | 99% |
| *baseline: upcalls everything* | 198 | 0 | 0 | 0 | 3 | 195 | 0% | 0% |

* **The measure separates them.** The baseline accepts these functions too, and has a share of 0
  (3 functions get 1 to 3%: the simulator uses the same `malloc` as the program, which changes the
  path through it. That is the noise of the measure.) It was made for the functions of
  section 8; 4 of 202 failed to build, since they have parameters of an anonymous structure type.
* **"Accepted" overstates what moves.** Of the functions that Ursa Major accepts and that are called, a
  third does less than half of its work in the unit, and one in seven nearly nothing.
* Section 8's functions alone (202 different ones; 7 of the 209 share their code with others) are
  a little better: 105 of 196 at ≥ 99%, 26 below 1%, mean 70%.

**The larger the function, the smaller the share** (`inline`):

| instructions per call, callees included | functions | ≥ 99% | < 1% | mean share |
|---|---|---|---|---|
| less than 100 | 474 | 346 | 0 | 91% |
| 100 to 1,000 | 242 | 139 | 1 | 74% |
| 1,000 to 10,000 | 180 | 67 | 21 | 59% |
| 10,000 and more | 340 | 66 | 160 | 31% |

Large functions mostly call others, and calls that are not inlined go to the CPU. So the count
of functions flatters the compiler: what moves completely is mostly small.

**How many units are entered again?** With `fast`, the unit of 20 of the 1230 functions was started again while the CPU did a call for it
(more starts than calls of the function in [the results](../ursa/perf/results/share-2026-12-24.json)). All 20 call themselves: tree walks, quicksorts,
`fib`. 670 functions had the CPU do some call for them. One function at a time is in hardware here, so two units that call each other are not in this
count. So re-entry is what recursion needs, and recursion is rare in these programs. A compiler
that refused it would lose 1.6% of the functions.

By domain (`inline`):

| domain | functions | ≥ 99% | 90 to 99% | 50 to 90% | 1 to 50% | < 1% | mean |
|---|---|---|---|---|---|---|---|
| crypto | 362 | 157 | 15 | 15 | 72 | 103 | 53% |
| dsp | 180 | 129 | 8 | 14 | 15 | 14 | 84% |
| space | 169 | 72 | 14 | 19 | 51 | 13 | 64% |
| kernel | 142 | 67 | 18 | 27 | 21 | 9 | 77% |
| general | 98 | 59 | 1 | 9 | 24 | 5 | 73% |
| multimedia | 96 | 62 | 8 | 6 | 7 | 13 | 78% |
| compcert | 70 | 33 | 5 | 8 | 18 | 6 | 66% |
| automotive | 69 | 28 | 10 | 2 | 21 | 8 | 61% |
| flight | 41 | 7 | 0 | 14 | 10 | 10 | 45% |
| networking | 7 | 4 | 1 | 1 | 0 | 1 | 83% |
| control | 2 | 0 | 1 | 1 | 0 | 0 | 80% |

### 10.3 What the CPU pays for it

| setting | functions | stub: instructions per call, median | bus accesses per call, median | relief below 1 | below 0.1 | median relief | share ≥ 90%, but relief ≥ 1 |
|---|---|---|---|---|---|---|---|
| `default` | 1225 | 509 | 81 | 20 | 2 | 3.95 | 123 |
| `fast` | 1230 | 70 | 12 | 319 | 113 | 1.21 | 271 |
| `inline` | 1236 | 53 | 8 | 501 (41%) | 192 | 1.01 | 289 |
| *baseline* | 198 | 29 | 4 | 7 | 0 | 1.08 | 0 |

**A high share does not mean that the CPU has less to do.** For 59% of the functions it executes as many
instructions as before, or more, only to talk to the unit. `fib` is 94% in hardware, and costs the CPU
4 times the instructions of the software: the unit asks for each recursive call. In the `default`
setting that holds for nearly all. The instructions say nothing about time: a bus access is one
instruction, and takes about 150 ns.

### 10.4 Does an unchanged function win?

**No. 0 of 1236**, in the best of the four settings for each function, at 71 MHz, for L = 2, 10 and 20.

* **It is not close.** The best function of which the unit does at least half reaches 0.09 of the speed of
  the CPU; the median of all is 0.005. At one instruction per cycle for the software, none wins either.
* Some functions get up to 0.83, but there the CPU does the work, and the unit nothing. They are not in this table:

| program | function | speedup, L=2 | L=20 | software, µs | unit, µs | of it logic | memory | bus | cycles |
|---|---|---|---|---|---|---|---|---|---|
| bitcount | `bitcount_bit_shifter` | 0.09 | 0.09 | 0.08 | 0.93 | 0.32 | 0 | 0.60 | 23 |
| audiobeam, quicksort | `__ieee754_sqrtf` | 0.06 | 0.04 | 0.11 | 1.91 | 0.39 | 0.45 | 1.05 | 28 |
| Monocypher | `chacha20_rounds` | 0.04 | 0.02 | 0.38 | 8.80 | 2.18 | 3.61 | 3.00 | 155 |
| gsm_enc | `gsm_enc_div` | 0.04 | 0.04 | 0.03 | 0.98 | 0.22 | 0 | 0.75 | 16 |
| susan | `susan_thin` | 0.03 | 0.01 | 24.7 | 836 | 168 | 667 | 1.4 | 11,921 |

What stops them, one cost at a time (a function can have several):

* the 4 bus accesses of an empty call (0.6 µs) take longer than the whole function in software: 835 of 1236;
* all its bus accesses do: 1097;
* its loads and stores do, one at a time, at L = 2: 800;
* **the logic itself.** With a free bus, a free memory and a free stub, still none of the 815 functions of
  which a unit does at least half would win; the best gets 0.28. At 71 MHz a unit has to do the work of 37 CPU
  instructions in each cycle to be even, and ordinary C gives it far less.

So for unchanged code a better bus is not enough. Nothing was placed and routed here, because nothing came
close, and 71 MHz is already the best that any unit has reached.

**With small data in the unit?** Also no (2026-12-25, [local-memory.md](local-memory.md), "Measured before
proving"): 0 of 205 functions with 1,000 instructions per call and a share of at least 90%. Arrays of the frame in registers and
const tables as logic (`-fhw-frame-regs`, `-fhw-tables`, not proved) make some functions up to 23 times
faster, but the best then has 0.12 of the CPU's speed (it was 0.043 before, for the same functions).

### 10.5 From unchanged to useful: one walk

`keccak` hashes a message (the function of the corpus' SHA-3 program that others call; 10.1 says
why this one). The program calls it 29 times, 25 of them with 100,000 bytes. The patches are in
`ursa/perf/walk/`; `share.py walk` applies them.

* **0.** The file as it is, setting `inline`.
* **1.** Flags only: all calls inlined, loops unrolled, scheduling (all proved).
* **2.** The state of the permutation in 25 variables instead of an array; positions as constants instead of a table.
* **3.** The round constants computed instead of read from a table.
* **4.** The state stays in variables from block to block: the permutation is written into `keccak`'s loop.
* **5.** The message is read, and the hash written, in words instead of bytes. Now the message has to be aligned to 8 bytes:
  the function's interface has changed.

| step | lines (− +) | share | cycles per call | loads | stores | upcalls | LUTs | clock | speedup, L=2 | L=10 | L=20 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 0 | 2.7% | 119,980 | 97,017 | 10,845 | 1,202 | 12,852 | 36.4 MHz | 0.044 | 0.027 | 0.018 |
| 1 | 0 | 100% | 6,005,956 | 1,562,821 | 1,591,613 | 4 | 68,934 | none | (0.002) | (0.002) | (0.001) |
| 2 | −36 +37 | 100% | 318,767 | 155,697 | 40,783 | 4 | 50,001 | none | (0.050) | (0.030) | (0.020) |
| 3 | −1 +6 | 100% | 290,026 | 126,956 | 40,783 | 4 | 47,480 | none | (0.056) | (0.034) | (0.023) |
| 4 | −55 +47 | 100% | 119,968 | 86,231 | 66 | 3 | 55,074 | none | (0.14) | (0.077) | (0.049) |
| 5 | −6 +4 | 100% | 44,349 | 10,780 | 10 | 3 | 21,892 | none | (0.87) | (0.53) | (0.35) |

Means over the 29 calls; cycles without the memory's stalls. The software is `gcc -O3` on the unchanged file (or on step 2,
the same within 0.1%; it is slower on the later steps). *None*: it did not route
within 25 minutes, on an ECP5-85k with the options of `performance.md`: seeds 1, 9 and 5 for step 5, seed 1 for the others.
In parentheses: at 71 MHz, a clock that it does not have.

* **It never becomes useful.** The only step that has a clock is step 0, and it is 23 times slower than software.
* **Flags alone make it worse.** The share goes from 3% to 100%, and the time up 18 times, even at twice the clock: the
  permutation now runs in the unit, with its state in the CPU's memory. *A high share is not a merit in itself.*
* **Step 5 on paper.** The generated Verilog in Verilator, with the stalls, takes 126,680 cycles for 100,000 bytes at L = 2, less than the
  estimate (an access costs L + 4 cycles there, not L + 6). It would be even with software at 68 MHz for L = 2, 122 MHz
  for L = 10, 190 MHz for L = 20. The one unit with loads that did route, `sha3log`, has 44 MHz.
  There, step 5 would reach 0.65 at L = 2.
* **Why.** SHA-3 costs the CPU 1.4 µs per 72-byte block here. The unit needs 9 loads for one, one after the other, with its clock stopped, and
  that alone takes 0.8 µs at L = 2 and 1.8 µs at L = 10. `performance.md` predicts it: a unit that streams from memory loses. The chain wins since it reads
  no message. No small change to `keccak` gives that; it needs another problem, or a wider memory port in the wrapper.
* **Why it doesn't route** was not found. The chain's unit has the same rounds in 6,864 LUTs. Fewer branches in a cycle
  (`-fhw-branches=0`) give 17,155 LUTs and 76,434 instead of 51,432 cycles for 100,000 bytes, and that doesn't route either (three seeds).
* **The walk is a rewriting.** 98 lines go and 94 come, in a function and its callee that have 89, tables and helpers
  not counted. It is mechanical, but steps 2 and 4 have to be made by someone who knows why.
* **Right at each step**: the program's output, and 800 messages of 0 to 499 bytes with the four lengths of the
  hash, against the unchanged code. Step 5 also in Verilog, with random timing.

### 10.6 What it means for the claim

"C functions move into hardware without rewriting and without breaking": this section confirms the second half
again. The first half holds for half of the functions completely, for two thirds by half or more, and by name only for one in seven.
**Moving is not the same as gaining**: no unchanged function gains time, by a wide margin, and the one function that we
tried to bring there by small steps did not arrive. What is known to win was written for the unit
(`performance.md`).

### 10.7 Limits

* The share counts x86-64 instructions of CompCert's code. An instruction is not a unit of time: a load that misses the cache counts
  like an addition. The stub's instructions in 10.4 are those of x86-64 too, not of AArch64.
* In 10.4 the functions that the unit calls are CompCert's code, and the software is `gcc -O3`'s. That is a handicap for units with a small share, not for
  the ones in the table.
* The settings are four. Other flags (`-fhw-unroll`, more loads per cycle) were tried only in the walk, and
  the unverified ones (`-fhw-memport`, on-chip memories) not at all. `-fhw-frame-regs` and `-fhw-tables`, not proved either, were measured later
  (local-memory.md), on a part of the functions.
* All times are estimates; no board. The clock is of an ECP5, and the CPU of another chip (`performance.md`). On a fabric three times faster,
  the best unchanged unit would still lose with a free bus (0.28 × 3 < 1).
* OpenSSL (175 functions) is left out: its functions were not run. 162 functions are never called.
* One program's inputs per function. With longer inputs, a call's fixed cost would matter less.
* `lms_calc` prints another result on AArch64 with `gcc -O3` (floating point; not examined). Its count was used.
* The routing ran next to other jobs, with a limit in seconds.
* The compiler is the one of commit `d8de7475`, before `compcert/` was removed. It was not measured again after that.

## 11. Do the tests notice a wrong wrapper? (2026-12-27)

The wrapper (`UrsaWrapper.v`) is proved, but its last step to Verilog text is
only checked, by tests and by `ursa/tests/netlist.sh`. So: are the tests good
enough to notice a mistake there? `ursa/tests/mutants` makes 376 variants of
the wrapper, each with one small fault (another operator, a dropped operand, a
constant off by one, ...), and runs the tests on each.

First each variant went through a bounded model checker (yosys-smtbmc) on one
small unit with one load and one store. It asks whether the bus and the results
can ever differ from what the call has to do, for any timing of the bus:

| | faults |
|---|---|
| can go wrong | 137 |
| nothing wrong found in 60 cycles | 56 |
| nothing wrong found in 43 cycles or more, then the 10-minute limit | 183 |

**The tests catch all 137.** They did not at first: six faults needed a bus
that sends address and data apart, answers late, and puts garbage on the wires
while `valid` is low, and two made a needless second access to the next
word, which the test bus did not notice. The test bus does all this now (it
rejects a store that enables no bytes). It was changed after seeing which
faults it missed, so the 137 are not an independent sample.

**The other 239** (2026-12-29). The tests ran on 91 of them and catch 51. Each of the remaining 188 was put next to the right wrapper, on two other units with loads and stores of
different sizes. Both copies make the same calls, each at its own speed, for any timing of the faulty one's bus. What has to be the same: each access to memory, and each answer
that the driver uses. A status other than 2 and 3 makes the driver ask again, so an early "busy" is no error. The rules for the surroundings are those of real calls: aligned
addresses other than 0, all arguments sent, and a bus that keeps an answer until it is taken.

| of the 239 | faults |
|---|---|
| caught by the tests | 69 |
| go wrong, and passed all tests until there was one for it | 1 |
| no wrong access or answer found | 169 |

The first line has the 51, 10 more that the check finds (it finds one that the tests missed), and 8 from the correction below.

**The one that got past the tests** (101.0): the size of some loads gets one too large, so the wrapper reads the next word, too. The data that the unit gets is right, so no output changes. On a
board the word could lie outside of the program's memory, or in a device. The test bus could not know which reads are wanted. Now `verilog.sh` compares the number of
accesses with that of the C++ model, on aligned data: 48 reads instead of 32 in `memory.c`. In the proof this fault is excluded by the step from the netlist to the machine
(`UrsaWrapperNet.wrapper_step`), which has these reads and no others. The statement of `ursa_processor` itself is about events, and says nothing about extra reads.

**Correction** (2027-01-01). This table said 177 for the last line. For 16 of these the Verilog of the two units is the same with the fault and without it, because units this small do not have
the part with the fault, so the comparison said nothing. Most need a unit that makes several loads at a time. The tests ran on all 16:

| of the 16 | faults |
|---|---|
| caught by the tests (`reentrant.c`) | 8 |
| pass all 92 tests, and occur in some units | 2 |
| pass all 92 tests, and in none of the 60 units where we looked for them | 6 |

The two (108.0, 109.0) leave an old answer, or a 1, in the register of a load where the wrapper puts 0. On two units that have them, the pins were the same as those of the right wrapper for 18 and 7
cycles, then the time was up. So nothing is known about them for longer runs.

**What is known about the 169.** 31 have the same pins as the right wrapper on both units, for runs of any length (ABC, by induction). That is for these two units: 102.0 has this property, too, and the
tests catch it with another unit. For 130, no wrong access or answer was found in 32 cycles or more, on both units. The other 8 are the two and the six above. So most of the 169 are not proved harmless.
The theorem is for all units and runs of any length. The wrapper without a fault passes everything.

`mutants.py` now sets up the simulation of the Verilog itself, and a fault that breaks every load has to fail before it starts. Without that setting the programs run on the C++ model, which has no wrapper, and every fault passes.
Eight of the 92 tests are programs of the corpus, and `fuzz.py` ran these on the C++ model in spite of the setting (found later the same day, [fuzzing.md](fuzzing.md)). So for the wrapper the other 84 did the work, and the eight could only have caught more.

## 12. A whole library: Monocypher (2026-12-28)

[Monocypher](https://monocypher.org) (3,514 lines of C, unchanged) with its test driver `tis-ci.c`, compiled as one program with
`-fwhole-program -fhw-fast` and all of its functions in `-fhardware-functions`. This is the setting of `ursa_processor`: no floating point, all files at once.

| | |
|---|---|
| functions of the library | 147, of which 146 are circuits. `hash_reduce` is static in both files, and the option by name takes one |
| test vectors | all pass, with the output of the software build |
| circuits that the vectors reach | 137; 31 of them never need the CPU, `fe_mul` and `fe_sq` among them |
| starts in this run | 487,103 |
| cycles | 75.8 million on the printed Verilog with its wrappers, in Verilator, with a memory that answers after 2 cycles and random stalls (2027-01-01). 11.9 million in the C++ model, which has no wrapper |
| loads and stores by circuits | 2,433,740 and 1,539,098 |
| calls back to the CPU | 925,284: 496,464 calls of functions, 428,648 volatile accesses, 172 divisions |
| printed Verilog | 291 of 292 modules were the same as in the theorems, and `sha512_compress` was not decided. That one was wrong, see below. Corrected, it is the same, too. The wires are right in all 146 |
| size with the wrapper (yosys, ECP5) | 311 to 82,512 LUTs, median 1,713. An ECP5-85k has 84,000 |

Until 2027-01-01 the vectors had run on the C++ model only, and this page did not say so. On the printed Verilog they failed at SHA-512: a constant was wrong, because of an error in how Kôika is extracted ([fuzzing.md](fuzzing.md), "Bugs found"). With that corrected, all vectors pass on the Verilog,
with the same numbers of starts, loads, stores and calls back.

With every verified optimization on, the vectors pass on the C++ model, too: 11.0 million cycles, 915,434 calls back, and 35 circuits that never need the CPU.

Volatile accesses are events in C, so the CPU makes them. Monocypher uses them to wipe secrets, and in `fe_ccopy` and `fe_cswap`.

What the theorem says beyond the vectors: in every run, the system does what this C program does, under the assumptions in [overview.md](overview.md). It
does not say that the C is right. Others prove algorithms right, and then need a verified way to hardware:
[Hardin](https://arxiv.org/abs/2205.11709) writes a part of Monocypher in a subset of Rust for that purpose.

## 13. A boot loader (2026-12-29)

A program for which the proved setting fits: [boot.md](boot.md).

## 14. Programs on a whole system (2026-12-31)

In the other tests the software runs as a process on the PC. Here it runs on a CPU that is not ours, VexiiRiscv, in a simulation of its Verilog, with our driver, wrapper and circuit and one memory ([boot.md](boot.md) has the system). [corpus.py](../ursa/tests/boot/system/corpus.py) takes the programs of tacle-bench in one file without floating point, which this CPU
doesn't have, and functions of each chosen at random, one at a time as a circuit, with 0 to 12 wait cycles of the memory. Each program runs twice on the same system: all in software, and with the circuit. What `main` returns and all global variables at the end have to be the same.

| 22 programs, 135 functions in the first two lines | same | wrong | the circuit was never started | the software didn't end in 2 minutes |
|---|---|---|---|---|
| `-fhw-fast` | 117 | 0 | 1 | 6 |
| default settings | 65 | 0 | 1 | 3 |
| one operator of the circuit or its wrapper changed | 37 | 28 | 1 | 3 |

The last line says how much the test notices: 28 of 65 changes, and not more. We did not look at the other 37. From the study of the wrapper in section 11 many such changes are harmless, but not all have to be.
The first version of the test called 17 results wrong. They were pointers in global variables: the two binaries have things at different addresses. Now it compares what they point to.

Most of these circuits are slower than the software. They are not chosen for speed.
