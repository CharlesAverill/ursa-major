# The models, and which one is the real system

The proof goes through several systems made of a program and its hardware
units. One of them is the system that the main theorems are about:
`hardware`, in [UrsaMain.v](../ursa/theories-oc/UrsaMain.v). The others are
steps of the proof, or weaker systems for theorems about open programs.
To judge what is claimed, read `hardware` and `source_c`
([UrsaFromC.v](../ursa/theories-oc/UrsaFromC.v)), and skip the rest.

## The real system: `hardware`

It has one CPU, one thread, and one unit for each hardware function.

**A state** (`hstate`) has three parts:

| part | what it is |
|---|---|
| CPU | a state of CompCert's assembly semantics, of x86-64, AArch64 ([arm.md](arm.md)) or RV64 ([riscv.md](riscv.md)): registers that hold CompCert values, and memory made of blocks |
| units | for each unit, the registers of its netlist, with those of its bus port (`pdev`) |
| record | for the proofs only: each unit's registers when the CPU last dealt with it, as bits and as the values that they stand for (`gdev`) |

The record is not hardware. CompCert's assembly semantics works on values
and a circuit on bits, and the bits of a pointer are also those of an
integer. `words` ([UrsaWords.v](../ursa/theories-oc/UrsaWords.v)) is the same
system without it: its state is the CPU and the netlists. A read decodes
the latched bits, and a strategy says of a 64-bit word whether it is a number
or an address, and of which block. `ursa_words` says of it what
`ursa_hardware` and `ursa_hardware_endless` say of `hardware`.

**A step** (`hstep`) is one of these:

| step | what happens |
|---|---|
| `h_prog` | the CPU executes an instruction |
| `h_lib` | the CPU calls a library function, which can make an event |
| `h_clock` | default units: any unit has a clock cycle, at any moment, working or not |
| `h_clock_wait` | `-fhw-fast` units: a unit has a clock cycle while the CPU waits for its status. It can load from the CPU's memory in it |
| `h_busy` | the CPU reads the status of a unit, and the port shows BUSY |
| `h_read` | the CPU reads a register. The unit has a cycle in which its port latches that register, and the CPU gets the value |
| `h_write` | the CPU writes a register: a cycle of the unit with the bits on its port |
| `h_store` | `-fhw-fast` units: the CPU reads the status of a unit that has stopped at a store. The adapter stores, and resumes the unit with two writes on its port |

A clock cycle is what the gates of the unit's netlist compute from its
registers and its inputs (`pcyc`, `UrsaNetlist.ncyc`). The netlist is the
output of Kôika's verified compiler for the design with its port.

Memory blocks have addresses, given by a map `base`, because the circuits
compute on addresses. A step that adds a block needs room for it at its
address (`placed`). If there is none, the run stops there. Blocks that are
no longer in use don't need theirs, so `base` can be where the linker, the stack
pointer and `malloc` put them. For a given run there is a `base` with room
for all its blocks, if what is in use at a time is bounded (`room_in_use`,
[UrsaRoom.v](../ursa/theories-oc/UrsaRoom.v)).

At the start, `main` is called in the initial memory, and every unit is in
its reset state.

**The events** are those of the source: library calls and volatile
accesses. The traffic between the CPU and the units is not an event.

**What is proved about it.** `ursa_hardware` is about finite runs and
`ursa_hardware_endless` about infinite runs with fair clocks
([correctness.md](correctness.md) §0).

**What it leaves out:**

- The CPU is CompCert's assembly semantics, not a processor. There is no
  machine code, cache, interrupt or second core.
- The bus is a step. How a bus transaction becomes words on the port is
  trusted, and so is Kôika's Verilog printer.
- With `-fhw-fast`, the memory and the FPU answer within the cycle, and
  their answers are right about the CPU's memory at that moment
  (`adapter_ok`). One flat array of bytes that both sides use is enough for
  that: `ursa_one_memory`
  ([UrsaOneMemory.v](../ursa/theories-oc/UrsaOneMemory.v)). That a board's
  memory is one is trusted.
- The CPU's accesses are steps only when the unit's specification allows
  them. A stub that wrote to a running unit would be stuck here, and on a
  board it would do something. That the stubs never do so comes from the
  proof of the split.

## The way to it

Each arrow has the theorems that connect the system above it to the one
below.

```
 CompCert C            source_c                       no units
     │  SimplExpr (UrsaFromC), front end, RTL passes (UrsaFrontOC, HW*proof)
     ▼
 RTL                   RTL.semantics                  no units
     │  the split: ursa_split_correct_polling, ursa_split_fast_correct_polling
     ▼
 RTL stubs + units     gproduct                       units on values
     │  the bus answers BUSY: nb_fsim
     ▼
 RTL stubs + units     nbproduct                      units on values
     │  the back end: nbasm_fsim
     ▼
 assembly + units      nbproduct_asm                  units on values
     │  as whole programs, backward, for any timing: ursa_timing
     │  the netlists do what these units do: safe_run
     ▼
 assembly + circuits   circuits_placed                netlists, no port
     │  default: hrun, through circuits_free (ursa_free_clock)
     │  -fhw-fast: wrun
     ▼
 assembly + circuits   hardware                       netlists with port
```

The proofs of `ursa_hardware` and `ursa_hardware_endless` use these and no
others. In particular they don't use `device_lift` or `kproduct_asm`.

| system | where | what it adds or removes | when a unit has a clock cycle |
|---|---|---|---|
| `source_c` | [UrsaFromC.v](../ursa/theories-oc/UrsaFromC.v) | CompCert C, as a whole program. A direct call to an MMIO function goes wrong | no units |
| `gproduct` | [UrsaPoll.v](../ursa/theories-oc/UrsaPoll.v) | adds the units: machines that run the function's RTL on CompCert values. Bodies of hardware functions become stubs | while the CPU waits for a read of the status, in the polling loop of a stub. The read is answered when the unit is ready |
| `nbproduct` | [UrsaBus.v](../ursa/theories-oc/UrsaBus.v) | a read of the status is answered at once, with BUSY if the unit runs | while a read of the status waits. A list of numbers (`timing`) says how many reads get BUSY first |
| `nbproduct_asm` | [UrsaBusAsm.v](../ursa/theories-oc/UrsaBusAsm.v) | the program is now assembly | the same |
| `circuits_placed` | [UrsaCircuitsWhole.v](../ursa/theories-oc/UrsaCircuitsWhole.v) | adds the netlists next to the units on values, which become the record. Adds addresses. It is `gproduct_asm`, as a whole program (`circuits_whole`), with room for new blocks | the same |
| `circuits_free` | [UrsaClock.v](../ursa/theories-oc/UrsaClock.v) | default units only. Removes the timing; adds the units as they are now, which can be ahead of what the CPU has seen | a running unit, at any moment |
| `hardware` | [UrsaMain.v](../ursa/theories-oc/UrsaMain.v) | adds the bus port | default: any unit, at any moment. `-fhw-fast`: while the CPU waits for the unit's status |
| `board` | [UrsaBoard.v](../ursa/theories-oc/UrsaBoard.v) | `-fhw-fast` only. Adds the wrappers' state machines and one flat memory; a step is one clock cycle of one wrapper, or of the CPU. `ursa_board`; `ursa_board_endless` for infinite runs with fair clocks and buses | any wrapper, at any moment; the unit inside when its loads are answered |
| `net_board`, `poll_net_board` | [UrsaBoardNet.v](../ursa/theories-oc/UrsaBoardNet.v), [UrsaBoardPollNet.v](../ursa/theories-oc/UrsaBoardPollNet.v) | `board`, and the board of [polling.md](polling.md), with the netlists of the wrappers and the poller in place of the state machines. The CPU's side is the wires of AXI4-Lite. `ursa_board_net`, `ursa_board_net_runs`, `ursa_board_polling_net`. With bits in the CPU's registers (`net_bits_board`): `ursa_main` |
| `pr_system` | [UrsaProcessor.v](../ursa/theories-oc/UrsaProcessor.v) | `net_board` with any processor that implements the assembly semantics in place of it, and the memory behind the units' port apart from the CPU's view. No values and no strategy. `ursa_processor` ([correctness.md](correctness.md) §6b) | as in `net_board` |
| `words` | [UrsaWords.v](../ursa/theories-oc/UrsaWords.v) | removes the record. The CPU's registers and memory may be more defined than in `hardware` | as in `hardware` |

The timing does not matter: a program does the same for every one
(`ursa_timing`). So it is a device of the proof, and `hardware` has none.

## Beside the way

These systems are for other theorems. None is stronger than `hardware`
about whole programs that are compiled at once: one file, or several with
`-fwhole-program`.

| system | where | for |
|---|---|---|
| `kproduct_asm` | [UrsaKAsm.v](../ursa/theories-oc/UrsaKAsm.v) | `ursa_open` and `ursa_linked`: open programs and linked files, next to the circuits. A read gives any value that the bits encode, so it has forward simulations only. A clock cycle happens while a read waits. This is where `device_lift` is used |
| `product` (as `vproduct_t`, `vproduct_f`) | [UrsaDevice.v](../ursa/theories-oc/UrsaDevice.v), [UrsaFastLift.v](../ursa/theories-oc/UrsaFastLift.v) | `gproduct` without the condition that the CPU waits in a polling loop. The source side of `device_lift` |
| `vproduct_asm` | [UrsaValues.v](../ursa/theories-oc/UrsaValues.v) | `ursa_backward` and `ursa_program`: assembly next to units on values. Deterministic, so the simulation can be turned around |
| `kproduct` | [UrsaSplitKoika.v](../ursa/theories-oc/UrsaSplitKoika.v) | `ursa_split_koika_correct`: the split program next to the Kôika circuits, on RTL and not assembly. It holds for every CPU |
| `gopen` | [UrsaOpen.v](../ursa/theories-oc/UrsaOpen.v) | `ursa_open_backward`: every behavior of an open program next to the circuits, with recorded values |

`ursa_board_ct` and `ursa_board_erase` are about `board` too: two runs of it, for
timing and for what is left in the registers ([constant-time.md](constant-time.md)).

What the open theorems have that `hardware` doesn't: other files, and an
environment that calls back into the program. In `hardware` a library
function returns without calling back, so `qsort` with a comparator in
hardware is covered by `ursa_open_backward` and not by `ursa_hardware`.
Recursion is covered by both.
