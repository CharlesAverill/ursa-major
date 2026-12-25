# Bits against values, for devices that this compiler didn't make

`ursa_any_strategy`
([UrsaAnyStrategy.v](../ursa/theories-oc/UrsaAnyStrategy.v)) says that it doesn't matter how the
CPU's model reads the words of a unit, as numbers or as addresses. Does the
technique work for another device?

Step 1 below is done. The theorem holds for any device on bits
(`any_strategy` in [UrsaAnyDevice.v](../ursa/theories-oc/UrsaAnyDevice.v)), and
our units are an instance. A DMA engine fits the interface
([UrsaDma.v](../ursa/theories-oc/UrsaDma.v)), but only as a definition: it has
no driver and no good strategy yet, so nothing is proved about it.

## The interface

A `device` has a state, a predicate for the state at the start, and three
kinds of steps. Each is a relation on the state and the flat bytes of the memory:

| step | what it is | our units | the DMA engine |
|---|---|---|---|
| `dv_run` | a step by itself. The bus shows it which register the CPU waits to read, if any | a clock cycle of a wrapper; it looks at the request | copies up to `burst` bytes, or finishes a job; it ignores the request |
| `dv_read` | the CPU reads a register and gets a word | the word that the port has latched | the address of a finished target, or 0 |
| `dv_write` | the CPU writes the word in its register | a cycle with a write on the bus | sets a register, or puts a job in the queue |

The device has no other condition to meet. The steps
may be nondeterministic, and a device may refuse an access, which stalls the CPU. That the
steps are on bits is the type, and the proof needs nothing else: both
runs have the same bits, so the device can do the same in both.

The board (`device_board`) has the CPU on the other side, with bits in its registers. A
*strategy* says, from what has happened, how the CPU may read a word, and how
it may read the bytes of the memory. The value has to stand for the word, and
the memory for the bytes, with the blocks and permissions as they were.

> `any_strategy`: if with one strategy every finite run is `good`, then with
> every strategy every finite run is `only_source`.

- `good`: the events so far are the source's; if the program has ended, the
  source ends so; if not, the CPU has a step or is at an access; an access
  names a register and can return; and if the device answers, the strategy has a reading of
  the answer.
- `only_source`: the events are the source's, up to `same_trace`; if the program has
  ended, the source ends so; and the bits stop no step of the CPU.
- `code_apart` and `respects` are assumed as before.

## What turned out different from the plan

- **The memory is read anew at each step of the CPU**, not only at an answer.
  A driver that polls runs instructions while the engine copies, so the CPU's memory
  has to follow the bytes. The units don't need this: their strategy keeps the memory
  that the CPU has. The DMA engine does need it.
- **"Writes only where it is allowed to" is not a condition.** If a device writes
  elsewhere, no strategy is good, or the program doesn't care.
- **An answer need not be fixed by the state.** Any word that the relation allows will do.
- **The store on its way** (`b_own`), which `UrsaBoard.v` has in the board's state, is
  a part of the units' state here. The general proof doesn't know about it.
- **The instance is not short.** `UrsaBoard.v` states its own board, and
  `ursa_any_strategy` is about that one. Most of the instance translates between the two.

| file | lines before | lines now |
|---|---|---|
| `UrsaAnyDevice.v` | | 466 |
| `UrsaBitsBoard.v` | 242 | 211 |
| `UrsaAnyStrategy.v` | 503 | 478 |
| `UrsaDma.v` | | 87 |

The two old files had 745 lines. They have 689 now, and the general file comes on top. The specific proof about two
runs of the wrappers is gone.

## What the theorem doesn't say of a device

- **All the work is in `good`.** That the driver and the device do what the source
  says, with a strategy of one's choice, is a proof for each device. For the
  units it is `ursa_board`, which is most of this project. The theorem removes one
  thing: that the choice of the strategy mattered.
- **Accesses go through `mmio_read` and `mmio_write`,** functions with the number of a
  device and of a register. A driver that uses volatile loads and stores
  has to be changed to call them; the model has volatile accesses as events of the CPU.
- **No interrupts, no caches, no weak memory.** The CPU and the device take turns, one
  instruction or one device step at a time, on one array of bytes.
- **The device allocates nothing,** and a device that overwrites the program's code is
  not seen: CompCert's code is not in the memory.
- **Finite runs only.** A device that never answers is good, too.

## The second device: what is left

`copy_next` is a function with the effect of `memcpy` that returns the target. The
source calls it. The assembly has a driver there, which
writes the three registers and the command, polls `COMPLETE` until it is not 0, and returns
that word.

The good strategy, on paper:

- A completion is read as the pointer that the CPU had in its register when it wrote `DST`
  for that job. The history has it: the CPU's state before each write, and the
  number of jobs finished since. 0 is read as a number.
- The memory is the CPU's memory with the first bytes of each job copied as CompCert's
  `memval`s, so that pointers in the buffer stay pointers.

To prove that it is `good`:

| part | lines, estimated |
|---|---|
| The driver in assembly (x86-64 first; each CPU has its own) | 50 |
| The engine: after enough steps the bytes are copied; the queue has the one job that the driver submitted; `image` of a partial copy | 250 to 400 |
| The driver: its instructions one by one, and the loop, next to a call that has not returned | 300 to 500 |
| The rest of the program: assembly with the driver next to assembly where `copy_next` is a call that leaves the program. Registers that the driver changes are undefined after such a call, so this is up to `Val.lessdef` | 400 to 700 |
| The source: `UrsaCloseCC.env_c` has library functions with unknown effects only; `copy_next` needs its own rule there and through CompCert's closed theorem | 200 to 400 |

That is 1,200 to 2,000 lines, more than the 700 to 1,000 of the first plan, which left out the last two rows.
A smaller first proof has the assembly with the call as its source, and leaves the last row out.

The buffers must not overlap, the target must not wrap around the address space, and its
address must not be 0. The first is a condition on the source, as for `memcpy`. `layout` gives the
others if the length is not 0.
