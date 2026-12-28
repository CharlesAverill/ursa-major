# Units that run while the CPU polls

With `-fhw-fast` a unit loads and stores by itself. In `ursa_board` it has its clock
only while the wrapper holds a read of its status by the CPU, up to 4096 cycles.
So the CPU is stopped in one bus read, and most cores take no interrupt in it.

`ursa-hwgen -poll` is the option without that. A read of the status is answered
within 32 cycles, the unit runs between the reads, and the CPU can take interrupts
there. `ursa_board_polling` ([UrsaBoardPoll.v](../ursa/theories-oc/UrsaBoardPoll.v))
says of that system what `ursa_board` says of the present one, for finite runs, on
the three CPUs, and `ursa_polling_endless` what `ursa_board_endless` says for infinite ones. The present wrapper stays the default, and no older theorem changed.

## The system

Two things are new.

**The loop is in the MMIO function.** The compiled stub calls
`__ursa_mmio_read_i64(unit, STATUS)`, a function outside the compiled program
(`ursa/board/ursa_mmio.c`). With `-DURSA_POLL` it reads the status again while it gets
BUSY, and returns only something else. For CompCert's semantics the CPU is at this
one external call the whole time, as it is under a held read. On the processor these
are many short reads with instructions between them.

This is the idea that makes the proof short. The compiled loop never runs while a
unit does, so nothing has to be known about it.

**The poller.** It stands between the CPU's bus and the wrapper, which is unchanged,
netlist and proof included. For the model it is one register, `on`, and some gates; the answer that it keeps is in
the wrapper's own response registers.

| | |
|---|---|
| the CPU reads the status, `on` is 0 | `on` := 1. From now on the poller has its own read of the status at the wrapper, so the unit runs |
| the wrapper answers the poller with BUSY (after 4096 cycles) | dropped; the poller reads again |
| it answers with anything else | kept, and the unit does not run on |
| the CPU reads the status, nothing is kept | BUSY |
| the CPU reads the status, an answer is kept | it gets it, and `on` := 0 |
| any other read | goes through (`on` is 0 then) |

With BUSY the function's loop goes on as if it had not read. So the hardware may
keep the read for some cycles first. The poller does so for up to `grace` = 32
cycles: a unit that stops or stores sooner needs one read, not two. This is also
the longest that a read of the status is held; it does not depend on the memory.

**Stores.** The unit still stops at a store, until the CPU has got status 0. The
wrapper makes the store at once, without waiting for a read. The model keeps it in
`c_own`, and the CPU's CompCert memory gets it together with the 0. That is honest because
the CPU is at the external call in between, and its program neither loads nor stores.
Then the compiled stub runs a few instructions, and its next call starts the unit again.

**From when to when the unit runs.** From the first read of the status after START or
RESUME, not from START itself, until it stops or stores. In the few instructions from START to that read the
compiled code runs, and the unit does not. This is the one difference from
what was asked for, and it costs a few CPU instructions per call.

## The theorem

`ursa_board_polling` has the premises of `ursa_board`: the settings are proved ones, `compile` gives
`asm` and `designs`, every design passes `bus_ok`, `reqs_ok` and `no_fpu`, and the source
never goes wrong. Then for all placements of blocks, library functions and `hold` there is a strategy,
such that in every finite run (`faithful_polling`):

- `fp_events`, `fp_end`: the events are the source's, and if the program ends, so does the source, with that code;
- `fp_cpu`: the CPU is at the end, or can go on, or is at a read of a unit, or has no room for a block;
- `fp_clock`: each wrapper with its poller can have its next cycle, for every input
  of the memory's bus, and whether the CPU reads in it or not. So a read of the
  status can come in any cycle, and is answered in it (`p_answer`);
- `fp_memory`: with no store on its way, the flat memory holds the CPU's.

Its axioms are those of `ursa_board`.

`polling_step` ([UrsaPollNet.v](../ursa/theories-oc/UrsaPollNet.v)): a cycle of the wrapper's *netlist*, with
the poller's gates (`to_wrapper`, `cpu_reads`) on its CPU side, is the cycle of the wrapper in
that system, and `on` with the wrapper's response registers is the poller (`p_next`).

## As netlists

The poller is a KIR design ([UrsaPoller.v](../ursa/theories-oc/UrsaPoller.v)), and its Verilog comes out of Kôika's compiler and printer, as
the unit's and the wrapper's do. It has four registers: `on`; that the CPU has not taken its last answer (`av`); that this was BUSY;
and how many cycles a read has waited. `poller_ok`: its netlist is the machine `g_next`, with the outputs `g_out`.

`ursa_board_polling_net` ([UrsaBoardPollNet.v](../ursa/theories-oc/UrsaBoardPollNet.v)) is `ursa_board_polling` for a board where each unit
has three netlists, connected as in `board.ml` (`poll_net_cycle`). Its premises are those of `ursa_board_polling` and `wrap_ok`. The CPU's read is
over with the cycle that raises `s_rvalid`, and gets `s_rdata`. If it was a read of the status and that is
BUSY, the CPU reads again: this is the loop, and a rule of the system. So the up to 32 cycles that a read waits are in this model as they are. Each
of its steps is a step of `polling` (`poll_net_follows`). Infinite runs are below. What is trusted is in [correctness.md](correctness.md) §6a.

## Infinite runs

[UrsaBoardPollEndless.v](../ursa/theories-oc/UrsaBoardPollEndless.v), with the premises above and `0 < hold`. A run is fair
(`fair_polling`) if again and again

- `fp_moves`: the CPU has a step, if it is not at a read of a unit;
- `fp_polls`: if the CPU wants the status of a unit, and the poller is off or has the answer, it reads it, in *some* cycle. A loop does so, also with interrupts
  between its reads. Nothing is said about how often, or in which cycle;
- `fp_reads`: a read of another register is accepted;
- `fp_clocks`: a wrapper or poller that has something to do has a clock cycle;
- `fp_bus`: the memory's bus has done what the wrapper wants.

| theorem | |
|---|---|
| `ursa_polling_endless` | what a fair infinite run does is a behavior of the source: the same events for ever, or the same last event and then none, for ever |
| `ursa_polling_ends` | if the source always ends, no infinite run is fair, and from the start there is a run to the end of the program, or to a block without room |
| `cpu_or_silent` | in a fair infinite run the CPU makes steps for ever, so it gets each answer; or the source goes on for ever without an event |
| `ursa_polling_runs` | one strategy for all of this and for the finite runs; there are fair runs, so the premise is not empty; and `fp_bus` follows if the ready and valid signals of the bus come often enough |

The second case of `cpu_or_silent` has to be there. If the function of a unit never returns, the CPU stays at its one call and reads BUSY for ever. The
present board gives BUSY to the compiled loop, so there the CPU makes steps for ever. `ursa_polling_runs` and `ursa_polling_ends`
need, for the runs to exist, that the registers which the program uses are in the wrappers' 16-bit window, as `ursa_board_runs` does.

The proof: `words` never reads BUSY here (`poll_follows_step`). It has steps for ever (`words_often`): if it had none from some point on, then
no unit has a cycle, and a wrapper that does not answer would be a run of the present board that waits for ever, which `UrsaBoardEndless`
excludes (`cpu_often_held`). So it answers. The first answer may be BUSY, but the second can't be without a cycle of the unit
(`not_busy_cycle`), and any other answer the CPU takes. For runs of `words` in which the CPU makes no step for ever we needed the older theorem with a
weaker premise (`ursa_hardware_endless_busy`): its proof had never used that the CPU goes on, for `-fhw-fast`.

**A read that is held for up to `grace` cycles** is in the model a read in one cycle: the last one, in which it is taken from the bus. If it finds
`on` off, it also counts in the first one, as a read that gets BUSY, after which the CPU reads again. The cycles between are cycles without a
read. So `fp_polls` holds of a CPU whose loop reads again and again: each read counts within `grace` cycles of the wrapper's clock.

### With the netlists

`ursa_polling_net_runs` ([UrsaBoardPollNetEndless.v](../ursa/theories-oc/UrsaBoardPollNetEndless.v), 2026-12-28) is `ursa_polling_runs` for the board with three netlists
for each unit: finite runs, fair infinite runs, and that there are such. `ursa_polling_net_ends`: if the source always ends, no infinite run is fair.
Here "fair" (`fair_poll_net`) says something about the surroundings of the circuits only. Again and again

- `pf_cpu`, `pf_response`: the CPU has a step, if it is not at an access to a unit that waits; and a write does not wait for ever for the response to the last one;
- `pf_ask`: while the CPU wants a register, its side of the bus offers the read (`arvalid`, with the address) in some clock cycle of the unit;
- `pf_take`: it takes an answer that is there (`rready`);
- `pf_bus`: the memory's bus has done what the wrapper wants.

`fp_polls`, `fp_reads` and `fp_clocks` are not premises any more. They follow (`asked_is_heard`): suppose that the CPU's offers are never heard. Then the poller stays off, or
has the answer. The wrapper gives no new answer to a read of the CPU. The last one is taken, and nothing sets the poller's `av` or the wrapper's `rvalid` again. The next offer finds both low, and is heard.
The loop in the driver is a rule of this board: a read of the status that gets BUSY is made again.

## The proof for finite runs

The relation (`crel`) is between a state of `words` and one of the new board:

1. no poller is on: the state without its pollers is related as in `ursa_board` (`brel`);
2. the poller of `u` is on and has no answer: the same, and the CPU is at a read of `u`'s status;
3. it has an answer (`kept`): `words` has not made the read yet. The unit has stopped with
   that status, or it is at a store, which the flat memory has already.

In 1 and 2 a cycle is one of `UrsaBoard` (`cycle_follows`), where the poller's read is
taken for the CPU's. When the wrapper answers: BUSY changes nothing in `words`, and
other answers lead to 3 (`heard`). When the CPU takes the answer, `words` makes its
`n_read` or `n_store` (`take_poll`).

The proof has 823 lines, and `UrsaPollNet.v` 89. (This page was written after it. The estimate before was 800.) The infinite runs took
about 1,100 more, 992 of them in their own file, and those of the netlists 760. The estimate was 500 to 800.

## The questions, and what we found

- **Does the compiled loop touch memory?** Not in what we looked at. On x86-64 it is
  `mov; mov; call; cmp; je; cmp; jne`; the constants are made anew in each turn. In CompCert's semantics
  `call` writes only a register; the processor pushes the return address. But this is no theorem.
- **Is there an invariant for it?** At the level of RTL, yes (`UrsaPoll.v`: the program waits for a
  unit only in a stub's loop; `UrsaBus.v`: a turn changes only registers that the
  pending read overwrites). In assembly, no: the backward theorems relate the calls and what the
  units are asked, and say nothing about writes to the stack frame between two calls.
- **How is BUSY treated already?** `words` lets a read give BUSY, but then the
  compiled loop runs, and the CPU's state has changed at the next read. That is why the new
  function, and not the compiled loop, has to swallow BUSY.
- **Interrupts.** A handler is not in CompCert's model, so nothing is proved about one. If
  it leaves the program's memory and registers and the units alone, it is time that passes
  between two reads, which the system has. A handler that calls a hardware function
  breaks the protocol, as before.
- **Constant time.** `ursa_board_ct` is about the present wrapper. Nothing is claimed for this
  one. How many reads the CPU makes depends on the unit's time, as the length of the held read did.

## What is not proved

| | estimate, lines |
|---|---|
| every strategy (`UrsaAnyStrategy.v`), finite and infinite runs: instances of `any_strategy` and `any_strategy_endless` | 700 to 1,000 |
| infinite runs with the wrapper that keeps one answer (`UrsaOneAnswer.v`). `-poll` prints the wrapper with one answer per load | 150 |
| infinite runs of the board of netlists (`ursa_board_polling_net` is for finite ones) | 300 |
| the loop of the MMIO function in assembly, for each CPU | 200 for one |

These are guesses. Trusted, in addition to what `ursa_board` trusts:

- the loop in `ursa_mmio.c`: it reads until the answer is not BUSY, and touches no memory of the program
  ("the CPU reads again" is a rule of the system, and a premise for infinite runs, not derived from code);
- the connections of the poller in `board.ml` (`poller_conn`, 5 lines), and Kôika's printer.

Units with floating point keep the present wrapper. Default units have run on their own clock before
(`ursa_free_clock`); with `-poll` they get the poller too, and that combination is only tested.

If the program dies while a unit runs, the unit goes on: it loads until it stops, and makes at most one more
store. With the held read it stops when the CPU stops reading. An operating system would
have to reset the unit before it gives the memory to someone else.

## Costs

Verilog in Verilator, memory latency 2; clock cycles until the CPU has the result. *Gap*: cycles that the CPU lets pass
before each access, also before each write.

| program | gap | held read | `-poll` |
|---|---|---|---|
| `fill`, 1000 stores | 0 | 16,550 | 18,552 |
| | 100 | 117,050 | 119,052 |
| `dot`, 4000 loads | 0 | 42,054 | 42,056 |
| | 100 | 43,654 | 42,693 |
| `steps`, 524 cycles without memory | 0 | 540 | 542 |
| | 400 | 2,140 | 2,481 |
| 100 calls of 5 cycles | 0 | 1,702 | 1,902 |
| | 100 | 41,702 | 41,902 |

- 2 cycles more per call and per store.
- A unit that stops between two reads waits for the next one: up to one turn of the loop.
- Long runs get a little faster: with the held read the unit stands still while the stub handles BUSY every 4096 cycles.
- Bus traffic: one read per turn of the loop, each up to 32 cycles long, instead of one per 4096 cycles.
- Without `grace` each store needs two turns of the loop: `fill` with a gap of 100 took 204,614 cycles.
- Logic (yosys, ECP5, not placed): 11 flip-flops and 117 to 130 LUTs more for `steps` and `fill`. `dot`: 77 and 177, as it also gets two
  answer registers in place of one. That was with the poller as text; as a netlist, `steps` and `fill` take 2 flip-flops less, and 37 and 1 LUTs less.

Tests: `URSA_POLL=1 ursa/tests/verilog.sh` runs programs with the poller in Verilator. `ursa/tests/poller.sh` runs the poller's Verilog with
random inputs, and Rocq compares its registers and outputs in every cycle with `g_next` and `g_out`.

## Rejected

- **The compiled loop polls, and the unit runs.** The CPU's steps in the loop would have to commute with
  the unit's loads, so the loop must not write memory. This needs either an invariant carried through the back end
  to assembly for the stub's frame, or a verified checker on the final assembly for three CPUs. The checker is not local:
  which call is a read of the status depends on constants in registers, so it needs an invariant about where
  returns go. We guess 1,500 to 3,000 lines. All that it would add is that the BUSY loop is compiled code.
- **Only cycles without loads run between the reads.** They commute with everything, so no invariant is needed, but units that
  load in most states would hardly run.
- **A small `hold` in the present wrapper.** `ursa_board` allows it already. The CPU is free between the reads, but the unit stands still then.
- **The unit goes on after a store without the CPU's 0.** `words` makes a store in the read that gets the 0, so its CPU would be
  ahead of the real one by a turn of the loop for each store.
- **The unit runs from START.** The first case again, for the instructions between START and the first read.
