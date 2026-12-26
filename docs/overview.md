# What is guaranteed, without the proof

For readers who design hardware and don't read Rocq. The details are in [correctness.md](correctness.md).

**In one sentence:** for any C program with well-defined behavior, the system of software and generated
hardware behaves as the source program specifies, if the processor and the memory behave as described below.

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

## What is trusted

The guarantee is about netlists and a described CPU. A real system needs these to be right, too:

- *The processor* does what CompCert says its instructions do. Every user of CompCert assumes this.
- *The memory*: when the CPU reads or writes a register of a circuit, the circuit sees all that the CPU has stored, and the
  other way round. In practice: a coherent port, and memory barriers, which the driver has.
- *Printing.* A netlist is written out as Verilog by Kôika's printer, and about 120 lines of ours connect the
  modules. Neither is proved.
- *What comes after*: synthesis, place and route, the board's bus.
- *CompCert's own trusted parts*: its C parser, the assembler and the linker.
- *Rocq*, which checks the proof.

These parts are tested: on generated Verilog with random bus timing, and by comparing programs with their software versions
([fuzzing.md](fuzzing.md)). That testing found an error in Kôika's Verilog printer, one in its simulator, and one in our own bus wrapper before
that was proved.

## Why not only test?

Because of when the errors show. The first version of this project's own protocol lost the circuit's state if a call came back
into it, and one program in the test corpus did that. In the issue trackers of nine projects that generate such interfaces, we counted 67 errors
at the boundary, 12 of them silent. Most of those are in parts that this project doesn't have or
trusts, like caches and DMA: the theorem would have excluded 2 ([seam-bugs.md](seam-bugs.md)).

## What it costs

Performance. Of 1236 unchanged C functions, none beats an ARM Cortex-A53, by estimate ([evaluation.md](evaluation.md) §10). Code that is
written for the hardware can ([performance.md](performance.md)).
