# Bits against values, for devices that this compiler didn't make

`ursa_any_strategy`
([UrsaAnyStrategy.v](../ursa/theories-oc/UrsaAnyStrategy.v)) says that it doesn't matter how the
CPU's model reads the words of a unit, as numbers or as addresses. Does the
technique work for another device?

Step 1 below is done. The theorem holds for any device on bits
(`any_strategy` in [UrsaAnyDevice.v](../ursa/theories-oc/UrsaAnyDevice.v)), and
our units are an instance. The second one is a DMA engine
([UrsaDma.v](../ursa/theories-oc/UrsaDma.v)) with a driver for x86-64: for
any assembly program that calls the driver, `dma_any_strategy`
([UrsaDmaDriver.v](../ursa/arch/x86/UrsaDmaDriver.v)) says that every strategy does only what
the program with an external call in the driver's place does. It is proved, without admits.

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
| `UrsaDma.v` | | 100 |
| `UrsaDmaCopy.v`: the call, the strategy, the engine's steps; for every CPU | | 456 |
| `UrsaDmaDriver.v` in `ursa/arch/x86`: the driver, and the theorem | | 833 |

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

## The second device: what is proved about the DMA engine

This statement and the points under it were written before the proof, which
needed no change to them (`dma_any_strategy`):

> Take an assembly program that calls an external function `copy_next(src, dst, n)`. Put a
> driver for the engine in its place. If the program with the external call doesn't go wrong,
> then with every strategy each finite run of program, driver and engine does only
> what the program with the external call does.

What makes this say something:

- **The program is any assembly program.** It may call `copy_next` as often as it likes, from anywhere,
  with any arguments, and by a pointer or a tail call. The theorem has a program as a
  variable. The proof doesn't look at its code: outside the driver both
  programs do the same step in the same state.
- **The conditions of a copy are the source's.** The external call has an outcome only if the
  source can be read, the target written, the two don't overlap, the length isn't 0, and
  the return address is a 64-bit word. Without that the source program is stuck, so it goes
  wrong. No hypothesis speaks of the runs of the board.
- **What the external call does** (`copy_next` in `UrsaDmaCopy.v`): the bytes are copied, the target
  is the result, and the stack pointer and the callee-save registers are as before. Two things are left
  open, as a calling convention does: the other registers can have _any_ values, and
  blocks that the call has allocated and freed may be left. The source can thus have more than one
  behavior. That it doesn't go wrong means: for no such values.
  CompCert's rule makes these registers undefined instead. For a program that is safe under
  that rule the two should agree, because less defined registers can only do less. That is not proved here.
- **The loop runs while the engine copies.** The memory between two steps of the driver is
  that of the call with the first `k` bytes copied, for each `k`. The strategy says so,
  and the invariant has this `k`. The driver's own frame is in that memory.
- **The strategy is the engine once more, on values** (`shadow` in `UrsaDmaCopy.v`): the same registers and
  queue, with the values that the CPU wrote and not their words, and CompCert's memory
  in place of the bytes. A completion is read as the value that was submitted.
- **If the engine never runs,** the driver polls for ever. The runs are finite, so nothing is claimed.
  The same goes for an engine whose queue has no place, where the driver waits at the command.

It is for x86-64 with the ABI of Linux (`Archi.win64 = false`). The driver doesn't need the accessor
functions to keep the caller-save registers, which the board's rule would give it: it keeps the target and the length
in its frame.

What the program has to declare is in `drives`: `copy_next` and the two accessor functions as external
functions with different names, which are not in the library `lib`. The other hypotheses are those of
`ursa_any_strategy`: the source doesn't go wrong, `code_apart` and `respects`.

### What the proof used of the interface

The strategy reads the memory anew at every step of the loop, which our units never need. The engine ignores the
bus's request. The general theorem and the interface didn't change for the second device.

### What it doesn't say

- **The source is assembly, not C.** To start from C, `copy_next` needs a rule in the environment of
  `UrsaCloseCC.env_c`, and CompCert's theorem for closed programs has to hold for it. Our estimate is 200 to 400
  lines, and more to go from the undefined registers of CompCert's rule to the arbitrary ones here.
- **One job at a time.** This driver waits for its copy. The engine and the strategy have a queue,
  and the proof never has two jobs in it. A pair of functions, `submit` and `complete`, would let the
  program run while the engine copies. The source would then need a rule for who may use
  the buffers in between.
- **It is a model.** The engine is ours, and neither it nor the driver has run on hardware. No concrete program was put through the theorem.
- **x86-64 only.** `UrsaDmaCopy.v` compiles for all three CPUs. Another CPU needs a driver and its proof, which is
  833 lines here; about 350 of them are about x86's instructions.
