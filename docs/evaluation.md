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
can be any CompCert target for which that file is written, with the plain
CompCert build (`compcert/`). The end-to-end theorems are for x86-64 and AArch64, on CompCertOC; for RV64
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
these works. `-O2 -m64 -lm` (its libm) and a 64-bit address bus always; soft
floating point is its default.

1. The file of the function. Bambu has no CPU to call, so the other files of the
   program (or of libcrypto) that define the functions it calls are added.
2. If it can't take the interface (`void *`, a structure by value): a wrapper
   that the script writes, with the pointers as 64-bit integers. The function
   itself is unchanged. These are counted apart.
3. If it fails otherwise: `-O1 --memory-allocation-policy=NO_BRAM`.
4. If its C front end complains: the original source, with Bambu's own headers.

Limits: 120 s and 6 GB of address space for each run.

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

**Right or wrong.** The programs' own calls are the test. The program runs as
Bambu's testbench (`--simulate`, Verilator, `--tb-memory-mapping=SHARED`), and
the calls of the function go to the circuit. Around each call, up to a limit,
the harness saves the program's memory, calls the C function, saves what it did,
restores, calls the circuit, and compares the result and all of that memory.
The same harness runs Ursa Major's units.

**Refused** functions are classified by the reason.
