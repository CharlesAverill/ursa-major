# What is guaranteed, without the proof

For readers who design hardware and don't read Rocq. The details are in [correctness.md](correctness.md).

**In one sentence:** for any C program with well-defined behavior, the system of software and generated
hardware behaves as the source program specifies, if the processor and the memory behave as described
below ("What is assumed").

## What the tool does

You mark a function in a C program. The compiler makes three things from it: a circuit, a small driver in
place of the function, and the interface that connects the circuit to the CPU's bus and memory. The rest of the program is compiled
as usual. If the circuit meets something that it can't do, like `printf`, `malloc` or a recursive call, it stops, has the CPU
do it, and goes on.

HLS tools give you the first of the three. The other two are usually written by hand or made by a script, and then tested.

## What the guarantee covers

Take a function that sums an array and logs the result:

```c
__attribute((hardware))
long total(const long *a, int n) {
    long s = 0;
    for (int i = 0; i < n; i++) s += a[i];
    printf("%ld\n", s);
    return s;
}
```

These can go wrong when it moves into hardware. The theorem rules out each:

| what could go wrong | |
|---|---|
| the circuit computes something else than the C | excluded |
| an argument or the result is cut off, swapped or read too early | excluded |
| a load gets the wrong bytes: alignment, byte order, a word that crosses a boundary | excluded |
| the circuit reads `a[i]` before the CPU's stores have arrived | excluded, if the memory keeps the rule below |
| the call to `printf` loses the circuit's state, or comes back into the same circuit | excluded |
| the circuit never finishes although the C does | excluded, if the bus always answers |
| any of these, only for some timing of the bus | excluded: the theorem is for every timing |

It is one theorem about the whole program, for all inputs. Nothing has to be checked again for a new program: what is
proved is the compiler.

## What it doesn't cover

| | |
|---|---|
| **Speed, area, power** | nothing is promised |
| **The C code itself** | if it has undefined behavior or does the wrong thing, so does the hardware |
| **Floating point in the circuit** | compiled and tested, and covered by weaker theorems only |
| **Files compiled apart** | give all C files at once; weaker theorems cover the rest |
| **Running out of memory** | the guarantee holds up to there |

## What is assumed, and what stands behind it

The guarantee is a theorem about netlists, a processor and a memory. Each line is something that has to be true of the real system.

| assumption | what stands behind it | if it is false |
|---|---|---|
| The compiler's passes, the driver, the circuit's netlist, the netlist of the bus wrapper and the protocol between them are right | **proved**, once for all programs | |
| A given circuit meets the conditions of the proof (ports, widths, no floating point) | **checked** by the tool for each circuit, which it refuses otherwise | |
| The program is well-defined C, compiled as one program | the programmer | the program can do anything, as with any C compiler |
| The processor does what CompCert says its instructions do | **assumed**, as by every user of CompCert. No real core is proved to do so | the software part can be wrong |
| When the CPU reads or writes a register of a circuit, both see the same memory | **assumed**. The driver has the barriers, tested against the ARM and RISC-V memory models; the port has to be coherent | a circuit can work on old data, or the CPU can. The theorem says nothing about such a run |
| Circuit and CPU use the same addresses | **assumed**: no virtual memory, or an IOMMU with the process's page tables | loads and stores go to wrong places |
| The Verilog text of the circuit and of the wrapper is what the theorem is about | **checked for each circuit**, if you ask for it: a second, independent translation is compared with the text by an equivalence checker, for all inputs. Of 2,676 modules from the fuzzing corpus, 2,670 were proved the same, none was shown to differ, and 6 were too hard for it | the circuit can be wrong |
| The wrapper keeps the rules of AXI4-Lite | **proved** ([UrsaAxi.v](../ursa/theories-oc/UrsaAxi.v)), for a memory without errors; the printed Verilog is checked too ([axi.sh](../ursa/tests/axi.sh)) | the bus can stop |
| The two are connected as in the theorem | **checked for each circuit**: every wire is followed to its source. All 1,338 circuits of the corpus are right | the circuit can be wrong |
| Synthesis, place and route, the bus between the chip's parts | **trusted** | anything |
| CompCert's parser, the assembler, the linker, and Rocq | **trusted** | anything |

The tests run the generated Verilog with random bus timing and compare programs with their software versions
([fuzzing.md](fuzzing.md)).

## Where it can run

- *Bare metal, or an operating system that gives the circuit the program's addresses.* Nothing has run on a board yet.
- *A cache-coherent port* for the circuits, such as the HPC or ACP ports of a Zynq UltraScale+.
- *One thread* uses a circuit at a time. A lock is the programmer's job.
- *The CPU waits.* In the setting of the theorem it waits in a single bus read, for up to 4096 clock cycles of the circuit (70 µs at 60 MHz), and most cores take
  no interrupt in that time. Where that is too long, `-poll` answers within 32 cycles. It has a theorem of its own
  (`ursa_polling_net_runs`), down to the netlists, which trusts the polling loop in the driver ([polling.md](polling.md)).
- *A memory that takes several reads at a time* can be used with `ursa-hwgen -ahead`, or `URSA_AHEAD=1` for `ccomp`. This is proved too (`ursa_processor_ahead`), and off by default.

## What a board has to do

`ursa_processor` is about any processor and memory that keep these rules. For an UltraScale+ (four Cortex-A53 and an FPGA), which is the board that
[evaluation.md](evaluation.md) plans for, this is what should keep them. **None of it has been tried.**

| rule in the theorem | on the board |
|---|---|
| the processor does what CompCert's assembly says (`implements`, points 1 and 2; for RISC-V tested against its official simulator, and proved in part for a model of it, [isa-check.md](isa-check.md)) | the A53, one core, the program not moved to another one |
| a read or write of a register of a circuit is one transaction, in the program's order (point 3) | the registers are mapped as device memory (nGnRE), 64-bit accesses |
| when the CPU is at such an access, the circuit sees the CPU's stores | the driver's barrier before the access (`dmb osh`, [ursa_barriers.h](../ursa/board/ursa_barriers.h)), and the circuit's port on HPC or ACP, coherent with the caches (its `AxCACHE` and `AxPROT` set for that) |
| after it, the CPU sees the circuit's stores | the driver's barrier after the read of the status (`dmb oshld`), and the same port |
| the circuit uses the CPU's addresses | bare metal with an identity map; under an operating system, the SMMU with the page tables of the process, and pages that stay |
| nothing else writes the program's memory while a circuit runs | one thread; interrupt handlers that leave this memory alone |
| each transfer is answered once, without an error; the clocks run | the interconnect, which also crosses the clock domains |

## Why not only test?

Because of when the errors show. The first version of this project's own protocol lost the circuit's state if a call came back
into it, and one program in the test corpus did that. In the issue trackers of nine projects that generate such interfaces, we counted 67 errors
at the boundary, 12 of them silent. Most of those are in parts that this project doesn't have or
trusts, like caches and DMA: the theorem would have excluded 2 ([seam-bugs.md](seam-bugs.md)).

The part of an interface that is proved here does fail elsewhere. An engineer who wrote formal properties for AXI4-Lite found
[several errors](https://zipcpu.com/formal/2019/09/06/axi-story.html) in the slave that Xilinx's Vivado generates (a blog, not a paper; we have not repeated it).

## Why not check each design?

C-to-RTL equivalence checkers and property checkers are what industry uses, and they handle what this compiler can't make, like
pipelines from vendor tools. They work on one design at a time, and can run out of time on a large one. They compare a circuit with
its C function. The driver, a circuit that calls back into software, and runs that never end are not part of that question. Here nothing is checked per design but simple
conditions, and the theorem includes the software. [related-work.md](related-work.md) §2a has the comparison.

## What it costs

Performance. Of 1236 unchanged C functions, none beats an ARM Cortex-A53, by estimate ([evaluation.md](evaluation.md) §10). Code that is
written for the hardware can ([performance.md](performance.md)).
