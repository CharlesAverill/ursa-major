# Bits against values, for devices that this compiler didn't make

A design note. Nothing here is proved yet. `ursa_any_strategy`
([UrsaAnyStrategy.v](../ursa/theories-oc/UrsaAnyStrategy.v)) says that it doesn't matter how the
CPU's model reads the words of a unit, as numbers or as addresses. Does the
technique work for another device? [venues.md](venues.md) says that it should. This says how to find out.

## What depends on the units now

| file | lines | about |
|---|---|---|
| `UrsaReadings.v`, `UrsaReadStep.v`, `UrsaReadInstr.v`, `UrsaReadCpu.v` | 1,353 | the CPU: two readings of the same bits make the same step (`exec_same`, `move_same`). No unit in it |
| `UrsaBitsBoard.v`, `UrsaAnyStrategy.v` | 745 | the board: the steps of the wrappers, and the run next to the run of the good strategy |

So two thirds are for any device. The rest uses little of a wrapper:

1. A step of the device by itself depends on its state and the bytes of the memory, and not on
   the CPU's values. It writes only where it is allowed to.
2. An answer to the CPU is a word that the device's state fixes.
3. A write of the CPU gives the device the word in the register.

## The general theorem

A *device on bits* is a state `D`, a step `D * bytes -> D * bytes` with inputs from outside, `read : D -> index ->
option word` and `write : D -> index -> word -> D`. The board has the CPU on one side and such a device on the other.

> If there is one strategy with which every run of the board does what the
> source does and is never stuck for a wrong reading, then under every strategy a finite run does
> only what the source does, until the assembly semantics is stuck.

That is `every_strategy`, whose hypothesis `GOOD` is this already, with the wrappers replaced by `D`.
`code_apart` and `respects` stay. The units should then be an instance, and the 745 lines should
go away rather than be there twice.

## The second device

It has to give addresses *back*, or the reading never matters. A DMA engine that only takes a
source, a target and a length doesn't. One with a queue does:

- `submit`: the CPU writes a source, a target and a length to three registers, and a command.
- The engine copies bytes in the flat memory, some at each step.
- `complete`: the CPU reads the address of a buffer that is finished, or 0, and uses it as a pointer.

That is how drivers of network cards and disks work: the completion has the address of the buffer, or
something that the driver turns into one. In CompCert the word that comes back has to be a pointer
to the right block, and nothing in the bits says which.

The source is a program that calls a function `copy_next` with the effect of `memcpy`, which returns
the target. The driver's assembly and the engine are written by hand. To prove: with the strategy that remembers what was
submitted, the board does what the source does. While the engine runs the driver only polls, as with
our units, so concurrency isn't in it.

## Size and order

| step | lines, estimated |
|---|---|
| 1. The theorem over a device on bits, and the units as an instance | 700 new or changed, and most of the 745 replaced |
| 2. The engine and the driver, as definitions | 200 |
| 3. The good strategy for them | 700 to 1,000 |

Step 1 decides. If the units don't fit without a condition that only they meet, the technique
is about our wrapper, and the paper should say so and not make it its center. Step 1 also cleans up what is there, and is worth doing in any case.

## What it would not show

- A device that runs while the CPU works on other memory. The board has one flat image of the CPU's
  memory after each step, and a concurrent engine needs ownership of buffers.
- Infinite runs. `every_strategy` is about finite ones, for every device.
- That the engine is a real one. It is a model of ours, small enough to read.
