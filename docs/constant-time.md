# Constant-time units

A unit is a circuit with its own state machine: it has no cache, no branch
predictor and no other program on it. How long it runs, and where it reads
and writes memory, is decided by its design alone. This can be checked for
each design. `-fhw-constant-time` does it; a checker proved sound in Rocq
decides, on the design that is made into the netlist.

No pass of the compiler is involved. Simulations do not preserve properties
of two runs, so nothing is claimed about the C code, or about how constant
time gets from C to the circuit. If a pass breaks it, the check fails.

## The notion

Two runs of the same netlist, one step per clock cycle
(`ursa/theories-oc/UrsaCTNet.v`).

**What is observed** of each cycle (`leak`), from the state at its beginning:
- `cmd`, `status` and `pc`, the state of the unit. A real observer sees less;
  this makes the claim stronger, and some rejections unnecessary;
- the wires of every request: its code (the size of a load) and both
  operands (a load's address, 0 if the load is not made; the operands of a
  floating-point operation);
- the address and the size of a posted store, not its data.

**What may differ** between the runs: every register that is not listed as
public (secret parameters, and what earlier calls have left: units are not
reset between calls), and every answer to a load, in every cycle.

**What must be the same** (`started`): the public parameters, and `cmd`,
`status` and `pc` when the CPU has just written START.

**Theorems.** All are about any design `d`, certificate `c` and list `pub` of
public registers with `ct_check d c pub = true`.

| theorem | says |
|---|---|
| `ct_sound` | for two units that are `started`, and any answers, the leakage of cycle n is the same, for every n |
| `ct_same_end` | so the units have the same status in every cycle: both stop in the same one, or neither stops |
| `ct_no_cpu` | with `no_cpu c = true`, the unit never asks the CPU for anything |
| `ct_calls` | after two sequences of calls from reset with equal public inputs, and any secrets, the next call with equal public inputs leaks the same. `status` and `pc` are no assumption any more, nor are leftovers |
| `ct_wrapper` (`UrsaCTPort.v`) | the unit with its bus port, in its wrapper: if the bus has the same timing in both runs, the wires of the bus are the same in every clock cycle, but for data |

`ct_sound` and `ct_calls` use no axioms, `ct_wrapper` only functional
extensionality.

### On the bus

The wrapper stops the unit's clock while it makes loads, and makes the
posted stores. `ct_wrapper` assumes that in each clock cycle the bus is
ready, and answers, in both runs or in neither (`same_timing`), and that the
CPU only reads while the unit works. The data on the bus and the contents of
the memory may differ. Then these are the same in each clock cycle (`seen`):
the unit's clock enable, the valid and ready signals that the wrapper
drives, the addresses, the byte strobes, when a read of the CPU is answered,
and the answer, if it is a read of `status`.

So a CPU that polls `status` sees when each of its reads is answered: after
each posted store (with status 0), after a fixed waiting time, and when the
unit stops. The number of these answers and their clock cycles do not depend
on secrets. The answers to reads of `ret` and of other registers do.

It is about one call, with the units given. It is for designs that pass
`bus_ok` and `reqs_ok`, which `ursa-hwgen` checks when it prints Verilog, and
without floating point (`no_fpu`, not checked by the tool).

## How to use it

```
ccomp -fhw-fast -fhw-constant-time=FUNC:public=1,3 prog.c
```

- The parameters are given by position, from 1. All others are secret.
  Addresses of globals and of the stack frame, which the CPU sends before
  START, are public.
- The build fails if the check fails, or if the file has no unit `FUNC`. The
  message has the state and a register that made it fail. The message is a
  guess at the reason; the verdict is not.
- A unit that can stop for the CPU is rejected, because the theorem says
  nothing of what follows. `FUNC:public=...:upto-cpu` accepts it, for the
  cycles up to the first stop.
- `-fhw-memport` is refused: its adapter writes registers while the unit runs.
- `ursa-hwgen -constant-time SPEC` is the same on a `.kir` file.

The tool finds, for each state of the machine, the registers that are public
there (registers are reused, so this differs from state to state). This
certificate is computed in OCaml and not trusted. The extracted `ct_errors`
checks it.

Trusted, beyond the proofs: the extraction of the checker, and the few lines
that map positions of parameters to registers and pass the design to it
(`ursa/hwgen/ct.ml`, `hwgen.ml`, `PrintKIR.ml`).

## Verdicts

`ursa/tests/run-ct.sh` (part of `dune test`) expects these.

| unit | public | verdict |
|---|---|---|
| SHA-3 chain, with the flags of [performance.md](performance.md) | count, pointer | accepted, 16 states; also with its round constants in a table |
| the same | pointer only | rejected: the count decides when it ends |
| SHA-3 with checkpoints | all but the message | rejected: it calls the CPU; accepted with `upto-cpu` |
| x^e with a mask (`select.c`) | number of bits | accepted |
| swap of two arrays (`cswap.c`) | pointers, length | accepted |
| x^e with a branch on a bit of e (`power.c`) | number of bits | accepted: CompCert makes the branch a conditional move |
| the same with two statements under the branch (`branch.c`) | number of bits | rejected: the branch stays, and one side needs more cycles |
| multiplication in GF(2^64) with a branch (`gf.c`) | number of bits | accepted with `-fhw-fast -fhw-branches=1`; rejected with the default |
| comparison that stops at a difference (`compare.c`) | pointers, length | rejected |
| S-box in memory (`sbox.c`) | none | rejected: the address of the load |
| loop bound that is not initialized (`leftover.c`) | its only parameter | rejected: the register holds what the last call left |

**If-conversion.** `-fhw-fast` computes both sides of a branch in one cycle
if they fit. Then the branch is a multiplexer and takes no time. This is not
enough by itself: the two sides must also end the cycle in the same state. In
`gf.c`, with up to one branch per cycle, each cycle ends with the test of the
loop, on both sides. With two, some cycle goes on to the next bit of the
secret, and ends with a branch on it. In 2000 runs of the rejected circuit
there are calls of 65 and of 66 cycles. So a source with a branch on a secret
can pass, but whether it does depends on the flags. Code without such
branches is the safer way, and the check is needed in both cases.

**Runs.** `ursa/tests/ct/sample.py` runs a unit's Cuttlesim model with random
secrets and random values in all other registers, and compares status, state
and store addresses in each cycle (not load addresses). SHA-3 chain, 100,000
runs for each length: one trace each; 65, 161 and 977 cycles for 1, 3 and 20
hashes. The rejected `branch.c` takes 47 to 57 cycles, and `leftover.c` 6 to
254 with the same input.

## Precision

The check is sound, not complete. Rejected although nothing leaks, or
nothing that matters:

- **All loaded data is secret.** A loop bound or a pointer that is loaded
  from memory is rejected, even if it is public. Pass it as a parameter.
- **Secrets that cancel**: `(s ^ t ^ s ^ t) + n` is secret. There is no
  algebra; only constants are computed.
- **The same address on both sides of a secret branch.** Each load has its
  own wires, and which of them is used depends on the secret. On the bus the
  two may look the same.
- **Two loops of equal length on the sides of a secret branch.** They have
  different states, and the state is observed.
- **Floating point** on secrets, because the operands are observed. Whether a
  floating-point unit takes the same time for all operands is not known here.
- **What two sides of a secret branch write** stays public only if it is the
  same constant or the same expression.

## What it does not say

- **The CPU's side.** Before START, the CPU computes and sends the
  parameters; after DONE, it uses the result. That code can leak like any
  other, and has to be constant time by itself.
- **Upcalls.** Nothing is said from the first stop for the CPU on. The CPU
  reads registers of the unit there, and executes an instruction on them.
- **Memory whose latency depends on data**, or on what else uses it, such as
  a cache or DRAM that others share. `ct_wrapper` assumes equal timing. The
  addresses are the same in both runs, so a memory whose latency depends on
  the addresses and times of all accesses is fine if the other accesses are
  the same too.
- **Registers on the port.** Software that can access the unit's bus window
  can read `ret`, `pc` and the registers of `kd_port`, with what a call has
  left in them. Nothing is erased after a call. Access has to be restricted,
  by the MMU or on the bus.
- **Physical observation**: power, electromagnetic emission, temperature,
  glitches within a clock cycle, and faults.
- **Below the netlist**: the Verilog printer, synthesis, and place and route
  are trusted, as they are for correctness. The board's wrapper is proved as
  a state machine (`UrsaAdapterFsm.v`); its Verilog text is printed by hand.
- **Values.** It is no statement that the result, or the data of loads and
  stores, does not reveal the secret.
- **The public inputs.** The time may depend on them in any way.

## Related work

- **Constant-time preservation in CompCert** (Barthe, Blazy, Grégoire, Hutin,
  Laporte, Pichardie, Trieu, "Formal Verification of a Constant-Time
  Preserving C Compiler", POPL 2020, doi:10.1145/3371075). They prove, with a
  simulation technique for two runs, that a version of CompCert keeps
  constant time: a source that is constant time gives assembly that is. That
  is a theorem about all programs, and the programmer can reason about C.
  Ours is a check of each circuit after compilation, and can fail for a good
  source. Their observations are branches and addresses in the assembly;
  what a processor makes of them in cycles is outside. Ours are the cycles
  of the netlist, for the part of the program that is in the unit. The rest
  of the program is compiled without any such guarantee here.
- **Iodine and Xenon** check the same kind of property on Verilog, and an HLS
  compiler of 2018 enforces it (Jiang et al., ICCAD; see
  [related-work.md](related-work.md) for these and others). So the property,
  and checking it for circuits made from C, are not new. New is that the
  checker is proved, about the output of a proved compiler, for a circuit
  whose correctness is proved from the same C.
- **Knox and Parfait** (see [related-work.md](related-work.md)) prove more:
  that a whole security module, software and processor, reveals nothing on
  its wires beyond its specification. This includes the processor's code and
  the result. We have no such specification: the leakage of a unit is only
  said not to depend on what is marked secret, and the CPU is left out. On
  the other hand, the check here needs no proof for each program.
