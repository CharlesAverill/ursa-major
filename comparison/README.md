# Ursa Major against other HLS compilers: real runs

This directory runs Ursa Major and other C-to-hardware compilers on the
**same C code**, and measures each with the tools' own simulators and a
common synthesis flow. `docs/heterogeneous-compilers.md` compares the
compilers' strategies and published numbers; this directory produces
numbers of our own.

## What is compared

Each kernel in `kernels/<name>/` is two files:

* `kernel.c` includes the corpus source **unchanged** (from
  `ursa/tests/fuzz/corpora`; TACLeBench's `main` is renamed);
* `driver.c` calls the top function `NCALLS` times (default 8) on
  fixed inputs, then prints a checksum (`common.h`).

The top function is the one the perf suite moves to hardware
(`kernels.json`). Every tool's checksum must equal gcc's.

| tool | what runs | cycles per call from |
|---|---|---|
| `ursa-hw` | verified Ursa Major (default flags) | the unit's cycle counter (`URSA_STATS`) |
| `ursa-fast` | `-fhw-fast -fhw-load-ports=1`: chaining, if-conversion, one memory port | same |
| `ursa-ver` | `-fhw-fast -fhw-sched -fhw-load-ports=4 -fhw-unroll -fhw-narrow` (all verified) | same |
| `ursa-opt` | `-fhw-fast -fhw-sched -fhw-load-ports=4 -fhw-store-ports=2 -fhw-local-mem -fhw-partition=64 -fhw-fpu` | same |
| `ursa-opt-inl` | `ursa-opt` with `-fhw-inline -fhw-inline-loops -fhw-inline-size=2000` | same |
| `ursa-opt-glob[-inl]` | `ursa-opt[-inl]` with `-fhw-local-globals` | same |
| `bambu` | PandA Bambu 2026.11, `-O2`, default memories | Verilator co-simulation, start/end of each call |
| `bambu-ext` | Bambu with every object in external memory (`--memory-allocation-policy=NO_BRAM`), as Ursa's units have it | same |
| `vericert` | Vericert (master), whole program | Icarus simulation: (cycles with NCALLS calls − cycles with none) / NCALLS |

**Memory.** Ursa's units run with `URSA_MEM_LATENCY=2`, Bambu's
default external read latency (writes: 1). In both, a load issued in
cycle t has its data in cycle t+2. On-chip memories (`-fhw-local-mem`)
answer in one cycle, two accesses per memory per cycle (dual-port
BRAM). The floating-point unit (`-fhw-fpu`) has the latencies of
pipelined FloPoCo/HardFloat operators: 3 cycles for add, sub and mul;
10 or 20 for div; 2 for conversions; 1 for the rest.

**What the simulated memory allows.** All the loads of a cycle are
answered together, whatever their number: `-fhw-load-ports=4` is a memory
with four ports. The wrapper that `ursa-hwgen` generates for boards has
one AXI4-Lite master and serves them one after the other, so a board
would need more cycles than these.

**What the cycle counts leave out.** Ursa's unit cycles do not include
the CPU's side of an upcall (calls, float operations), nor the MMIO
transfers of arguments and results: the tables count them separately
(upcalls and MMIO accesses per call). Bambu's and Vericert's counts
are of the accelerator alone, with arguments on ports. A system using
them would also pay for an interface to the CPU.

**Synthesis** (`--synth`) uses the same open flow for every tool:
Yosys `synth_ecp5` and nextpnr-ecp5 (Lattice ECP5-85k), giving Fmax,
LUTs, flip-flops, DSPs and block RAMs. An Ursa unit has only a clock
and a reset (the simulator reaches its registers directly), so
`ursa_bus.py` first adds the register bus a board would use, with the
CPU stubs' register map. Without it, synthesis would remove the whole
unit.

## Running

Tools are not vendored. Download them into a directory of your choice:

* OSS CAD Suite (Verilator, Icarus, Yosys, nextpnr):
  `https://github.com/YosysHQ/oss-cad-suite-build/releases` (linux-x64 tarball);
* Bambu: `https://release.bambuhls.eu/bambu-2026.11.AppImage`, then
  `./bambu-2026.11.AppImage --appimage-extract` (no FUSE needed);
* Vericert: `https://github.com/ymherklotz/vericert`, built in its
  own opam switch: OCaml 4.14, Coq 8.17.1, menhir 20230608, ocamlgraph,
  num. Then `make` (the man page needs emacs; skip `make install`, copy
  `_build/default/driver/VericertDriver.exe`, and copy `compcert.ini`
  next to it with `arch=verilog` replaced by `arch=x86`).

```
export OSS_CAD=.../oss-cad-suite BAMBU_HLS=.../squashfs-root/usr VERICERT=.../vericert
python3 compare.py run [--tools ursa-fast,bambu] [--kernels sha256,md5] [--synth]
python3 compare.py report results/<date>.json
```

Results are written to `results/`.

## Results (2026-12-20, `results/2026-12-20.json`)

Cycles per call of the top function. All runs are correct (checksum =
gcc's) unless marked *fails*. Upcalls are CPU work that the cycle
counts do not include.

| kernel | ursa-hw (verified) | ursa-fast | ursa-opt | ursa-opt-inl | ursa-opt-glob | bambu | bambu-ext | vericert |
|---|---|---|---|---|---|---|---|---|
| sha256 | 6611 (474 upcalls) | 865 | **373** | 373 | 373 | 384 | 660 | fails |
| md5 | 1026 (109 upcalls) | 254 | 127 | 127 | 127 | **100** | 158 | fails |
| aes | 295 (105 upcalls) | 146 (40 upcalls) | 146 (40 upcalls) | **355** | 146 (40 upcalls) | 393 | 1122 | fails |
| tiny-aes | 2 (1 upcall: all of it) | 2 (1 upcall) | 2 (1 upcall) | 2075 | 2 (1 upcall) | **1650** | 2288 | fails |
| matrix1 | 17352 (4103 upcalls) | 6112 | 2112 | 2112 | 1316 | **1112** | 4522 | fails |
| adpcm-enc | 830 (208 upcalls) | 291 (16 upcalls) | 166 (16 upcalls) | 259 | 166 (16 upcalls) | **194** | fails | fails |
| fir2dim | 2947 (893 upcalls) | 1476 (293 upcalls) | **1186 (2 upcalls)** | 1186 (2 upcalls) | 1186 (2 upcalls) | 2082 | 2572 | fails |
| iir | 252 (87 upcalls) | 172 (84 upcalls) | 208 (48 volatile) | 208 (48 volatile) | 208 (48 volatile) | **119** | 178 | fails |

Bold marks the fastest configuration that runs entirely in hardware. A
configuration with upcalls is not counted as all-hardware, except for
iir's volatile accesses, which are observable events and must stay on
the CPU.

**The verified optimizations (2026-12-22, `results/2026-12-22-verified.json`).**
`ursa-ver` is covered by `ursa_fast_correct`; `ursa-opt` is not
verified. Both need the same upcalls.

| kernel | ursa-hw | ursa-ver | ursa-opt |
|---|---|---|---|
| sha256 | 6611 (474 upcalls) | 724 | 363 |
| md5 | 1026 (109) | 205 | 117 |
| aes | 295 (105) | 274 (40) | 146 (40) |
| matrix1 | 17352 (4103) | 2002 | 2112 |
| adpcm-enc | 830 (208) | 311 (16) | 149 (16) |
| fir2dim | 2947 (893) | 1432 (2) | 1186 (2) |
| iir | 252 (87) | 207 (48) | 208 (48) |

`bambu-ext` keeps every object in external memory. The Ursa column
below is the fastest all-hardware configuration of each kernel, and none
of them is verified. Except on md5, they use on-chip memories
(`-fhw-local-mem`, `-fhw-local-globals`) or keep the frame in registers
(`-fhw-partition`), which `bambu-ext` is not allowed to. So this table
does not compare the compilers on equal terms; the fair comparison is
with Bambu's default, below it.

| kernel | Ursa, best | bambu-ext |
|---|---|---|
| sha256 | 373 | 660 |
| md5 | 127 | 158 |
| aes | 355 | 1122 |
| tiny-aes | 2075 | 2288 |
| matrix1 | 1316 | 4522 |
| fir2dim | 1186 | 2572 |

On adpcm-enc, bambu-ext fails. Against Bambu's default (frame arrays,
tables and globals in BRAMs it owns), unverified Ursa wins on sha256, aes and
fir2dim. It is 1.2–1.3× slower on md5, tiny-aes, matrix1 and
adpcm-enc. On iir, the 48 volatile upcalls stay on the CPU. Bambu's
default never pays for moving its globals in and out: they live in the
accelerator for good. `-fhw-local-globals` charges both copies on
every call.

### The optimizations, one at a time

Every flag is opt-in. `-fhw-load-ports`, `-fhw-sched`, `-fhw-inline-size`
and `-fhw-narrow` are verified (they were not when this was written); the
others are not. Each idea comes from an HLS compiler:

| flag | what it does | from | effect (cycles per call) |
|---|---|---|---|
| `-fhw-load-ports=N` | keeps chaining after a load and issues up to N loads at once; a block waits only where it needs a value in flight | Bambu and LegUp (memory-level parallelism) | matrix1 6112 → 2112; fir2dim 1476 → 898 |
| `-fhw-sched` | list-schedules straight-line code before register coalescing, so that loads and their addresses come first | Bambu and LegUp (list scheduling) | sha256 853 → 389; md5 216 → 135; adpcm-enc 249 → 171 |
| `-fhw-local-mem` | on-chip memories selected by address: the frame (when its address never reaches the CPU) and read-only tables (ROMs) | Bambu (memory allocation into BRAMs) | sha256 389 → 373; aes and tiny-aes S-boxes |
| `-fhw-local-globals` | in units without upcalls, also writable globals, copied in at START and written back if dirty (both charged in cycles) | Vitis-style local buffers | matrix1 2112 → 1316 |
| `-fhw-fpu[=N]` | float operations go to an FPU through ports, like loads | Bambu (FloPoCo units), Vitis (FP cores) | fir2dim: 293 upcalls → 2 |
| `-fhw-inline-size=N` | raises the size limit of `-fhw-inline` | | aes: everything in hardware, 648 |
| `-fhw-store-ports=N` | several stores per cycle, performed in program order | Bambu (multiple memory channels) | aes (inlined) 648 → 489 |
| `-fhw-partition=N` | a small frame whose address stays in the unit becomes registers (N slots, N/4 with variable indices) | Vitis (`array_partition complete`), LLVM SROA | aes (inlined) 489 → 355; md5 135 → 127 |
| `-fhw-narrow` | 32-bit registers for 32-bit values | Bambu (bit-value analysis) | md5's unit: −11% LUTs, −19% FFs |

### What is left

1. **Loop pipelining or unrolling.** In tiny-aes and aes, small loops
   (4 iterations) chain dependent loads: a state byte, then an S-box
   entry. Overlap has to come from across iterations, as LegUp's
   modulo scheduling or Vitis's `unroll`/`pipeline` provide.
2. **Area and clock.** Every value is 64 bits wide (`zext 64` around
   32-bit operations), and chaining duplicates logic. Bambu's
   bit-value analysis narrows datapaths. Synthesis numbers are below.
3. **Copy costs.** The copies of `-fhw-local-globals` cost more than
   they save when there are many small globals (adpcm-enc). A per-global
   choice, from profiles or access counts, would fix this.

**Vericert** compiled none of the unmodified kernels:
- sha256 and tiny-aes: "translate_arr_access unsupported addressing";
- aes: an exception in `transf_globdefs`;
- md5: still compiling after an hour;
- the TACLeBench kernels: "check_present_blocks failed". Vericert
  handles only data in `main`'s own frame, not globals.

Its published results use PolyBench rewritten to fit these
restrictions; those programs are [below](#vericerts-own-benchmarks-2026-12-23-results2026-12-23-polybenchjson).

**bambu-ext** failed on adpcm-enc (a Bambu error with every object in
external memory).

### History

The first run (commit ad37f574, before the optimizations above) found
four things:
- `-fhw-fast` loads were serialized (cycles ≈ 3 × loads);
- Bambu's lead came from on-chip memories;
- floating point went through upcalls;
- datapaths were wide.

The flags above come from that list. The first three are done; the
fourth is open. In that run, memory latency was also counted one cycle
later than Bambu counts it.

## Vericert's own benchmarks (2026-12-23, `results/2026-12-23-polybench.json`)

Vericert compiles none of the kernels above, so this is the comparison on
its ground: the 27 PolyBench/C programs that its authors adapted (integers,
small arrays, division by a software loop). Vericert puts the whole
program in hardware, so Ursa does too: `main` is the hardware function,
with everything inlined and no upcalls. `polybench.py` runs it:

```
export VERICERT=... VERICERT_SRC=.../vericert OSS_CAD=... BAMBU_HLS=...
python3 polybench.py --out results/FILE.json [--synth]
```

Both compilers run with verified options only. Vericert always schedules;
`-fif-conv` makes hyperblocks, and is its best setting. Ursa's are
`-fhw-fast -fhw-load-ports=4 -fhw-chain=7 -fhw-sched -fhw-narrow` and
inlining.

Clock cycles of the whole program, and the time at the clock that the design
reaches on a Lattice ECP5 (no time: place and route did not finish, or
for Bambu, was not run):

| program | Ursa | Ursa, 1 port | Vericert | Vericert `-fif-conv` | Bambu |
|---|---|---|---|---|---|
| 2mm | 108,766 | 135,263 | 212,626 (4,083 µs) | 204,531 (3,587 µs) | 30,552 |
| 3mm | 165,857 | 202,721 | 304,735 (5,955 µs) | 295,018 (5,741 µs) | 41,792 |
| adi | 310,443 | 362,283 | 677,786 (14,956 µs) | 662,590 (13,162 µs) | 95,219 |
| atas | 30,776 (756 µs) | 33,968 (835 µs) | 60,531 (1,189 µs) | 59,046 (1,085 µs) | 16,279 |
| bicg | 34,059 (884 µs) | 38,847 (1,009 µs) | 77,514 (1,390 µs) | 68,254 (1,328 µs) | 21,880 |
| cholesky | 398,521 (18,197 µs) | 547,841 (25,016 µs) | 958,250 (22,958 µs) | 953,649 (24,841 µs) | 381,623 |
| covariance | 103,864 (2,952 µs) | 130,744 (3,716 µs) | 217,602 (4,254 µs) | 202,426 (3,340 µs) | 28,858 |
| doitgen | 96,802 (2,391 µs) | 108,322 (2,675 µs) | 174,110 (3,655 µs) | 169,021 (3,288 µs) | 26,080 |
| durbin | 11,439 (309 µs) | 12,219 (330 µs) | 21,350 (387 µs) | 18,853 (346 µs) | 3,088 |
| fdtd-2d | 245,192 | 324,252 | 559,996 (10,465 µs) | 530,661 (9,229 µs) | 108,462 |
| floyd-warshall | 1,380,479 (38,347 µs) | 1,812,479 (50,347 µs) | 3,313,732 (52,582 µs) | 3,106,396 (52,323 µs) | 970,862 |
| gemm | 124,406 (3,574 µs) | 154,407 (4,436 µs) | 247,251 (4,450 µs) | 237,951 (4,476 µs) | 78,762 |
| gemver | 44,583 | 55,785 | 111,122 (1,935 µs) | 101,976 (1,890 µs) | 25,158 |
| gesummv | 24,549 | 28,150 | 63,779 (1,109 µs) | 54,045 (915 µs) | 15,766 |
| heat-3d | 83,442 | 103,922 | 149,470 (2,901 µs) | 148,109 (2,829 µs) | 22,567 |
| jacobi-1d | 10,343 (247 µs) | 12,583 (301 µs) | 16,155 (289 µs) | 14,650 (290 µs) | 2,383 |
| jacobi-2d | 100,827 | 124,347 | 202,488 (3,262 µs) | 185,018 (3,115 µs) | 18,987 |
| lu | 450,010 (24,378 µs) | 619,870 (33,579 µs) | 1,093,348 (27,191 µs) | 1,085,727 (26,105 µs) | 445,302 |
| ludcmp | 391,822 | 543,482 | 1,022,659 (27,395 µs) | 1,011,855 (27,281 µs) | 368,965 |
| mvt | 29,696 | 36,096 | 79,719 (1,326 µs) | 70,557 (1,104 µs) | 17,439 |
| nussinov | 257,463 (7,651 µs) | 332,924 (9,894 µs) | 626,832 (11,776 µs) | 598,016 (10,616 µs) | 157,029 |
| seidel-2d | 114,103 | 157,423 | 377,684 (6,873 µs) | 302,420 (5,458 µs) | 99,268 |
| symm | 65,359 | 83,660 | 154,225 (2,810 µs) | 158,194 (3,111 µs) | 33,582 |
| syr2k | 115,556 (3,035 µs) | 143,457 (3,767 µs) | 246,427 (5,643 µs) | 236,055 (5,405 µs) | 67,348 |
| syrk | 83,776 (2,131 µs) | 102,377 (2,604 µs) | 178,993 (3,883 µs) | 167,340 (3,447 µs) | 54,098 |
| trisolv | 7,902 (202 µs) | 9,502 (243 µs) | 19,917 (340 µs) | 17,690 (306 µs) | 4,396 |
| trmm | 43,616 (1,096 µs) | 55,016 (1,383 µs) | 93,280 (1,724 µs) | 92,810 (1,955 µs) | 29,812 |

* All four configurations give the right result on all 27 programs. The
  result is one number, and for 13 of them it is 0, so this checks little;
  the fuzzing ([docs/fuzzing.md](../docs/fuzzing.md)) is the test.
* **Vericert** takes 2.07× the cycles of Ursa at its best setting
  (geometric mean; 1.42 to 2.65), and 1.67× (1.16 to 1.95) if Ursa's
  memory serves one load at a time.
* **Bambu**, which is not verified, takes 0.48× the cycles of Ursa
  (0.19 to 0.99), so about half.
* **The memories differ.** Vericert's and Bambu's arrays are on the chip.
  Ursa's are in the CPU's memory, which here answers in one cycle, as
  Vericert's does. Four loads at once need a memory with four ports, which
  a board doesn't have; the "1 port" column has them one after the other.
  A real memory shared with a CPU is slower than either.
* **So the lead over Vericert is a lead only with a fast memory.** With
  one port, if a load takes L cycles (computed from the number of loads;
  Vericert's memory stays on the chip):

  | L | Vericert `-fif-conv` / Ursa, cycles | programs where Ursa needs fewer |
  |---|---|---|
  | 1 | 1.67 | 27 of 27 |
  | 2 | 1.26 | 26 |
  | 4 | 0.84 | 4 |
  | 8 | 0.51 | 0 |
  | 20 | 0.23 | 0 |

  Vericert's theorem also covers its memory. Ursa's assumes one
  (correctness.md §3b). These programs show the datapath and the
  scheduling, not a use for a CPU next to the hardware: nothing is left
  for the CPU to do.
* **Cycles are not time.** Ursa does more in a cycle, so its clock is
  slower: 35 MHz against Vericert's 51 (geometric means). On the 15
  programs where both designs were placed and routed, Vericert's best
  setting takes 1.37× the time of Ursa (1.07 to 1.78), and 1.12×
  (0.78 to 1.43) if Ursa's memory has one port: Ursa is then slower on 4
  of the 15.
* **Ursa's designs are larger**: 4.1× the LUTs, with the bus wrapper, which
  Vericert's do not have.
* **12 of Ursa's 27 designs did not route in 30 minutes** (2mm, 3mm, adi,
  fdtd-2d, gemver, gesummv, heat-3d, jacobi-2d, ludcmp, mvt, seidel-2d,
  symm). All of Vericert's did, adi with a second run. So the times above
  are of the programs that suit Ursa better.

  This is not bad luck with the placement. 2mm, 3mm, adi and jacobi-2d were
  tried again with the proved bus port and six seeds, 12 minutes each, and
  none routed. gesummv routed with the third seed tried, at 29 MHz. Nor is
  the FPGA full: gesummv takes 22% of it. The router gets down to some
  hundreds of conflicts in a few rounds and stays there, so the wires are
  too dense in places.

  A part of the reason was the port to the CPU, through which every
  register could be read and written, though these programs use only a few
  of them that way. Since then the compiler puts only those on it (often 1
  instead of 20 or 30), and proves that it is enough. Trying the 12 again:
  - six now route, all with the first seed: 2mm (34 MHz), gesummv (38),
    heat-3d (35), mvt (35), seidel-2d (41) and symm (34);
  - six don't: 3mm (three seeds), adi, fdtd-2d, gemver, jacobi-2d and ludcmp
    (two seeds each, 12 minutes per seed).

  The table and the averages above are from before this change.

## Synthesis

The designs are synthesized for a Lattice ECP5 (LFE5U-85F) with the open
flow (Yosys `synth_ecp5`, then nextpnr-ecp5, placed out of context;
`compare.py run --synth`, `PNR_TIMEOUT=5400`). Ursa's units are wrapped
the way a board would wire them (`ursa_bus.py`):
- the CPU's register bus reaches only the unit's own registers;
- the memory, FPU and store ports become direct ports;
- partition slots are internal.

Ursa runs with `ursa-opt-n` (the all-hardware flags plus
`-fhw-narrow`), using the compiler from before `-fhw-unroll` and
memory disambiguation. Time is cycles per call divided by Fmax.

| kernel | Ursa cycles | Ursa MHz | Ursa LUT4 | Ursa µs | Bambu µs (MHz, LUT4) | Bambu-ext µs (MHz, LUT4) |
|---|---|---|---|---|---|---|
| sha256 | 373 | 63.7 | 8.6k | **5.9** | 9.0 (42.6, 20.5k) | 6.7 (98.7, 4.2k) |
| md5 | 121 | (place-and-route timeout) | | | 2.0 (50.8, 20.2k) | 3.3 (47.6, 17.2k) |
| aes | 146 + 40 upcalls | 71.3 | 17.1k | 2.0 + upcalls | 9.6 (40.9, 27.2k) | 25.9 (43.3, 27.1k) |
| tiny-aes (`-inl`) | 2075 | 75.2 | 8.2k | 27.6 | 17.5 (94.1, 5.7k) | 26.1 (87.7, 6.1k) |
| matrix1 | 2112 | 68.7 | 3.2k | 30.7 | 4.9 (logic folded away) | 50.5 (89.6, 0.8k) |
| adpcm-enc | 166 + 16 upcalls | (timeout) | | | 3.3 (59.2, 10.1k) | (fails) |
| fir2dim | 1186 + 2 upcalls | 71.0 | 5.5k | **16.7** | 23.6 (88.2, 0.5k) | 40.0 (64.3, 8.0k) |
| iir | 208 + 48 upcalls | 94.1 | 2.9k | 2.2 + upcalls | 1.4 (86.5, 0.3k) | 2.7 (67.2, 3.2k) |

Findings:
- **Clock speed.** Ursa's units run at 64–94 MHz, close to Bambu's
  external-memory designs (43–99 MHz). sha256's critical path is
  mostly routing: 11.4 ns of 15.7 ns. It runs from a chain of adds and a
  compare through the `pc` next-state logic to the enables of every
  register. Letting Yosys re-encode `pc` one-hot gives 64 → 69 MHz.
  That needs the CPU to stop writing `pc` when it resumes the unit (a
  stub protocol change). A smaller chaining budget (`-fhw-chain=4`)
  costs cycles and gains no Fmax on sha256. On matrix1 it gives
  65 → 81 MHz, but 2112 → 3512 cycles.
- **Area.** Fixing the wrapper took matrix1's unit from 8.9k to 3.2k
  LUT4. Ursa is smaller than Bambu on sha256 and aes, and 2–10× larger
  on the small kernels: Bambu shares functional units and registers
  (binding), and Ursa does not yet.
- **Limits.** Inlining can produce units too large for the device: aes
  with `-inl` needs 124k LUT4, more than the 85k the device has. md5
  and adpcm-enc did not finish place-and-route within 90 minutes.
