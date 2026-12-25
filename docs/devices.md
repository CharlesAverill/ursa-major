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

The infinite runs came later: 301 lines for any device (`UrsaAnyDeviceEndless.v`) and 470 for the
units (`UrsaAnyStrategyEndless.v`). The example (`UrsaDmaExample.v`) has 442.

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
- **`any_strategy` is about finite runs.** A device that never answers is good, too. For infinite
  runs see the next section.

## Infinite runs

`any_strategy_endless` ([UrsaAnyDeviceEndless.v](../ursa/theories-oc/UrsaAnyDeviceEndless.v)):

> Take a condition `F` on what can be seen from outside: the bits in the CPU's registers, the
> device's state, the bytes of the memory, the register that the CPU waits to read, and whose step
> it is. If with the one strategy each infinite run that is fair does what a behavior of the source does, then
> so does each fair infinite run with any strategy. Fair is: `F`, and the CPU doesn't stop for ever
> (`goes_on`: again and again it has a step, or waits to read the device).

The events are compared up to `same_trace`, each finite part of an infinite trace with
the part of the same length (`same_behavior`).

The proof keeps a run of the good strategy next to the given one, for ever
(`run_beside`). Both have the same labels, bits and device states, so `F` holds of both or of none.
This is so even when the given strategy has made the CPU's model stuck: then only the
device goes on, in both runs. But `goes_on` is false of such a run, and the theorem says nothing of it.

**The units.** `ursa_any_strategy_endless`
([UrsaAnyStrategyEndless.v](../ursa/theories-oc/UrsaAnyStrategyEndless.v)) is the instance, with the
fairness of `ursa_board_endless` (`fair_board`): what waits for the clock, for the CPU's bus or for the
memory's bus doesn't wait for ever. It also says that in a fair run the CPU makes steps for ever.
So no fair run has a CPU that is stuck for a wrong reading.

Which strategies have fair runs? `ursa_any_strategy_fair`: from the start there is, with every strategy, a fair
infinite run or a finite run to a state where the CPU can't go on. With the strategy
of `ursa_board` that is only where the program has ended or a block has no room. With another strategy it can also be a
wrong reading. We have no simple test for which strategies never get there. This theorem assumes
that the program uses the units' registers within their window, as `ursa_board_runs` does.

What isn't covered:

- A run in which the assembly semantics is stuck, after that point. Up to there it is `ursa_any_strategy`'s.
  No processor is stuck there. A real run goes on, and the theorem for the one strategy is about it, as far as the model fits.
- A board that isn't fair: the memory's bus never answers, or a wrapper that has a request gets
  no more clock cycles. These are faults of a real board.
- The end of the program. The wrappers can have clock cycles after it, and such an infinite
  run isn't fair.

**The DMA engine.** The general theorem holds for it, but its hypothesis, that the fair infinite runs of the one strategy do
what the source does, isn't proved for the engine and its driver. What fair has to be:

- the CPU makes steps for ever. `goes_on` isn't enough, as it lets the CPU wait at a read for ever. This excludes also
  that the command waits for ever for a place in the queue;
- an engine with a job makes a step again and again.

Then the driver's loop ends: each step of the engine copies at least one byte or finishes the job,
and the next read of `COMPLETE` after that isn't 0. So the CPU is outside the driver again and
again, and there each of its steps is one of the source. A proof needs a measure on the driver's
instructions and the bytes left, and a version of the invariant that links the
source's states of neighbouring steps, where now each one is linked to the start. Our estimate is 250 to 300 lines.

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
- **If the engine never runs,** the driver polls for ever. The theorem is about finite runs, so nothing is claimed.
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

### One program

[UrsaDmaExample.v](../ursa/arch/x86/UrsaDmaExample.v) has a program that meets the hypotheses. Its `main` copies 16
bytes from one global to another with `copy_next`, reads the byte 3 through the pointer that comes back, and
returns it.

- `copies_drives` and `copies_ends`: it declares what it has to, and with the external call each run ends, without an event, with the
  right byte. So it doesn't go wrong.
- `copies_any_strategy`: with the driver and the engine, under every strategy, a finite run has no event, and if the
  program has ended it has returned that byte. The only hypothesis left on the run is `code_apart`.
- `copies_start`: there are addresses for the blocks with which `code_apart` holds and the
  board has a start.

The names of the accessor functions are parameters in Coq, so all this is for any names that are different
from each other. That a run gets to the end isn't proved: it needs the fairness above.

### What it doesn't say

- **The source is assembly, not C.** To start from C, `copy_next` needs a rule in the environment of
  `UrsaCloseCC.env_c`, and CompCert's theorem for closed programs has to hold for it. Our estimate is 200 to 400
  lines, and more to go from the undefined registers of CompCert's rule to the arbitrary ones here.
- **One job at a time.** This driver waits for its copy. The engine and the strategy have a queue,
  and the proof never has two jobs in it. A pair of functions, `submit` and `complete`, would let the
  program run while the engine copies. The source would then need a rule for who may use
  the buffers in between.
- **It is a model.** The engine is ours, and neither it nor the driver has run on hardware. One small program was put through the theorem, in Coq.
- **x86-64 only.** `UrsaDmaCopy.v` compiles for all three CPUs. Another CPU needs a driver and its proof, which is
  833 lines here; about 350 of them are about x86's instructions.
