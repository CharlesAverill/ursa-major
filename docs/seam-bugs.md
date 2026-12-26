# Do generated interfaces go wrong? A study of public issue trackers

**Status: protocol. Written and committed before any issue was read** (2026-12-25).
Only the number of issues of each repository was looked at, to choose the repositories.

## 1. The question

The compiler proves that what passes between CPU and circuit is right
([venues.md](venues.md), "The position"). Other flows generate this seam too. How often is
it wrong there, in which part, and would our theorems exclude the error?
The study can come out either way. "Rarely, and mostly in parts that we trust" is a result.

## 2. Protocol

### 2.1 Sources

A tracker qualifies if it is public and can be downloaded completely, and if the project makes
the CPU's side or the interface of an accelerator, or is the runtime for it. Two groups:

| group | repository | what it makes | issues on 2026-12-25 |
|---|---|---|---|
| A: generates circuit or wrapper, and an interface | `ferrandi/PandA-bambu` | HLS from C; the interfaces of the top function | 122 |
| | `UCLA-VAST/tapa` | HLS of task-parallel C++; host interface | 200 |
| | `fastmachinelearning/hls4ml` | HLS of neural networks; wrappers and drivers of some back ends | 531 |
| | `Xilinx/finn` | the same; generated driver for PYNQ | 333 |
| | `esa-tu-darmstadt/tapasco` | composes systems around HLS cores; driver and runtime | 196 |
| | `sld-columbia/esp` | SoCs with generated sockets and drivers | 120 |
| | `spcl/dace` | host code and FPGA kernels from one program | 494 |
| B: runtime used by generated interfaces | `Xilinx/XRT` | runtime and drivers for Vitis | 512 |
| | `Xilinx/PYNQ` | drivers made from the hardware's description | 521 |

Not used, and why:

- Gemmini, Chipyard, LiteX: the hardware is written by hand, so the seam is not made from a program.
- CIRCT (ESI is a small part of 2765 issues), `aws/aws-fpga` (a platform): most issues are about something else.
- `Xilinx/Vitis_Libraries`: GitHub's search gives no issues for it.
- Vitis HLS, Intel's OpenCL, LegUp: no public tracker that can be downloaded. Release notes name
  only errors that the vendor chose to publish, and have no denominator. They aren't counted.
- Pull requests aren't counted: an error that was fixed without an issue is missed.

Changelogs are not counted either, for the same reason: no denominator, and lines too short to classify.

### 2.2 Search

All issues (not pull requests) of each repository are downloaded, with title, text, labels, date
and state. The search runs on the download, so it is complete and can be repeated. An issue *matches* if
its title or text has an interface term **and** (a symptom term **or** a label containing "bug").
Upper and lower case are the same; terms are matched at the beginning of a word.

- interface: `host`, `driver`, `runtime`, `axi`, `s_axi`, `m_axi`, `mmio`, `csr`, `register`, `dma`, `buffer`,
  `interrupt`, `irq`, `cache`, `coheren`, `flush`, `address`, `pointer`, `struct`, `argument`, `handshake`, `protocol`,
  `ap_start`, `ap_done`, `ap_ctrl`, `ap_idle`, `endian`, `alignment`, `iommu`, `smmu`, `ioctl`, `wrapper`
- symptom: `wrong`, `incorrect`, `mismatch`, `hang`, `hung`, `stuck`, `deadlock`, `timeout`, `time out`, `timed out`,
  `corrupt`, `garbage`, `stale`, `segfault`, `segmentation`, `crash`, `race`, `zeros`, `unexpected`, `inconsisten`,
  `overwrit`, `lost`, `never`, `not work`, `doesn't work`, `different result`, `invalid`, `misalign`, `freez`

### 2.3 Reading

1. *Screening.* Title and the beginning of the text of each match. An issue is dropped if it is plainly
   about installing, building the tool, documentation, a feature that is asked for, synthesis,
   timing, area, or a crash of the compiler itself.
2. *Full reading.* The rest is read with its comments, and then decided.

### 2.4 Inclusion

Included is a **defect of the flow** (its generator, templates, wrapper, runtime or driver) that makes the
integration behave wrongly, hang, or fail when it runs, or makes an interface that is wrong or can't be
used. Excluded, and counted apart:

- *user*: an error of the user, or behaviour that is documented
- *undetermined*: a symptom at the seam, but nobody says what the cause is
- *other*: questions, features, performance, builds, versions, boards and shells, compiler crashes, duplicates

A defect that shows only as a compile error of generated code counts, with the effect `build`: a user
can't miss it. Effects: `silent` (wrong data without a message), `hang`, `error` (a crash or message when it
runs), `build`.

State: `fixed` (a commit, pull request or maintainer says so), `confirmed` (a maintainer agrees that it is a
defect), `reported` (only the reporter; included only if the report itself shows the defect's cause).

### 2.5 Categories

One for each issue, by the cause and not by the symptom:

| | |
|---|---|
| a | protocol: start, done, status, handshakes, re-entry |
| b | arguments and results: widths, order, layout, register map |
| c | shared data: copies, stale data, cache coherence |
| d | memory order and barriers |
| e | address translation, placement of buffers |
| f | resources in driver or runtime |
| g | bus logic in the generated wrapper |
| h | the circuit itself computes wrong |
| i | other |

The *seam* is a to g. h is counted, but isn't evidence about the seam.

### 2.6 Would our theorems exclude it?

- `proved`: what fails has a counterpart in our system, and a theorem covers it: the protocol, arguments and
  results, calls that come back, loads and stores through the wrapper's state machine, the wrapper's netlist,
  and what an integer unit computes.
- `trusted`: it has a counterpart, and that is in the trusted base ([correctness.md](correctness.md) §6, §6a): coherence, memory
  order and barriers, address translation, the bus outside of the wrapper, errors from the bus, the
  Verilog printer, `board.ml`, floating-point units, the build around it.
- `out`: we have no counterpart: DMA and copies, streams, several units or threads at once, loading of
  bitstreams, kernel drivers, buffers in the card's memory, tensors' layouts.

In doubt it is not `proved`. That a design such as ours doesn't have the mechanism that failed doesn't count as
proved: it is `out`.

### 2.7 Counting

For each repository: issues, matches, read in full, included, user errors, undetermined. For the included
ones: category by verdict, effect, state.

### 2.8 Second classification

A random 20% of the issues that were read in full (Python's `random.Random(20261225).sample` on the sorted
list) is decided and classified again from the text, without the first labels. Reported: raw agreement
and Cohen's kappa for inclusion, category and verdict. It is the same reader, so this measures how stable the
labels are, not whether they are right.

### 2.9 Changes to the protocol

None so far.
