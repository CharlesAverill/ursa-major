# Do generated interfaces go wrong? A study of public issue trackers

**Result (2026-12-25).** In nine trackers with 3029 issues we found 67 defects at the seam between CPU and
circuit. So generated interfaces do go wrong in practice. Our theorems would exclude 2 of them (3%). 15 are in
parts that we have too and trust: caches, address translation, the bus, addresses of registers. 50 are in things that we
don't have: DMA and buffers, runtimes and kernel drivers, interrupts, streams.

The protocol (§2) was committed before any issue was read. Until then only the number of issues of
each repository was looked at, to choose the repositories. Changes are in §2.9. The data is in
[seam-bugs.json](../ursa/perf/results/seam-bugs.json), with a URL for each row.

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

Made while reading, before anything was counted:

1. **`build` is never `proved`.** A theorem about a compiler says nothing about a run in which it gives no output.
   This moves defects from `proved` to `out`.
2. **DaCe: only its FPGA part.** Most of its issues are about CPUs, GPUs and the front end.
3. **Converting a neural network's model** (hls4ml, FINN) counts as the compiler's front end: *other*. The search needs an
   interface term, so h is not complete either way. The number of h says nothing about how often circuits are wrong.
4. **How much was read.** Included and undetermined issues: text and comments, except code blocks, logs, and what is
   beyond about 2000 characters of the text or 1000 of a comment. The others: the first 1000 characters of the text and
   400 of each comment, and with more than seven comments not all of the middle ones. One issue (TaPaSCo 362) has two comments that weren't loaded.
5. **Two samples were added** to see what search and screening miss (§5).
6. The second classification led to three changes in the final labels (§4). Reading the rest of the comments (change 4) moved
   XRT 6104 from *undetermined* to *included*, and made XRT 6787 its duplicate.

## 3. Results

| repository | issues | matched | read | defects at the seam | h, i | user | undetermined | other |
|---|---|---|---|---|---|---|---|---|
| PandA-Bambu | 122 | 32 | 11 | 4 | 0 | 3 | 1 | 3 |
| TAPA | 200 | 17 | 3 | 3 | 0 | 0 | 0 | 0 |
| hls4ml | 531 | 103 | 16 | 2 | 1 | 2 | 5 | 6 |
| FINN | 333 | 70 | 22 | 3 | 4 | 4 | 8 | 3 |
| TaPaSCo | 196 | 40 | 18 | 11 | 0 | 1 | 1 | 5 |
| ESP | 120 | 25 | 20 | 10 | 0 | 1 | 2 | 7 |
| DaCe | 494 | 83 | 12 | 5 | 2 | 0 | 1 | 4 |
| XRT | 512 | 94 | 46 | 16 | 0 | 8 | 14 | 8 |
| PYNQ | 521 | 55 | 25 | 13 | 0 | 1 | 5 | 6 |
| **all** | **3029** | **519** | **173** | **67** | **7** | **20** | **37** | **42** |

| category | defects | proved | trusted | out |
|---|---|---|---|---|
| a protocol | 3 | 0 | 0 | 3 |
| b arguments and results, register map | 21 | 2 | 3 | 16 |
| c shared data | 8 | 0 | 6 | 2 |
| d memory order | 0 | 0 | 0 | 0 |
| e address translation, placement | 7 | 0 | 3 | 4 |
| f resources in driver or runtime | 20 | 0 | 0 | 20 |
| g bus logic in the wrapper | 8 | 0 | 3 | 5 |
| **the seam** | **67** | **2** | **15** | **50** |
| h the circuit computes wrong | 6 | 4 | 0 | 2 |
| i other | 1 | 0 | 0 | 1 |

Of the 67, 38 are in flows that generate something (group A; 1 proved, 11 trusted, 26 out), and 29 in the runtimes
(group B; 1, 4, 24). 43 are fixed, 15 confirmed, 9 only reported. Without the 9: 2 proved, 14 trusted, 42 out.
Effects: 33 a crash or message, 12 a hang, 12 wrong data without a message, 10 a failed build. None of the 12
silent ones would be excluded by the theorems: 4 are trusted, 8 out.

**What this says**

- *Interfaces do go wrong*, in every one of the nine projects, and also in ways that nobody is told about.
- *It is not evidence for our theorems.* Where a defect has a counterpart in our system (17), we trust that part in 15 cases. The
  proof covers what rarely fails elsewhere, by this count: start, done and results.
- *A call that comes back into a unit* doesn't occur. No flow in the study has one, so our own error of that kind
  ([fuzzing.md](fuzzing.md)) has no parallel here.
- *Most of the 50 come with mechanisms that a unit of ours doesn't have.* It has no DMA, buffers, interrupts or kernel
  driver. That is a property of the design and not of the proof, and it has a price: these flows have those
  mechanisms for speed.
- *Trackers may not show all of it.* An engineer who ran formal properties on the AXI4-Lite slave that Xilinx's Vivado generates found
  [several errors](https://zipcpu.com/formal/2019/09/06/axi-story.html) in it. That is the part that is proved here. It was found by looking and not
  by a user's report, so a study of reports would miss it. It is one blog, not counted above, and not repeated by us.
- *What it suggests:* caches and coherence (6) and address translation (3) are the parts of our trusted base that fail elsewhere. A proof there
  would be worth more than another one about the protocol.

### Cases

| | what happened | verdict |
|---|---|---|
| [TaPaSCo 362](https://github.com/esa-tu-darmstadt/tapasco/issues/362) | a new version of the HLS tool changed the layout of the control register. The runtime used the old one, and the second run never ended | proved: both sides come from one source |
| [PYNQ 1018](https://github.com/Xilinx/PYNQ/issues/1018) | registers of 64 bits can't be read through the generated register map | proved |
| [ESP 35](https://github.com/sld-columbia/esp/issues/35) | the accelerator's cache was flushed before its last requests were served, which breaks coherence | trusted |
| [TaPaSCo 341](https://github.com/esa-tu-darmstadt/tapasco/issues/341) | a buffer that the unit only writes was never mapped in the SMMU, and the results didn't arrive | trusted |
| [XRT 5255](https://github.com/Xilinx/XRT/issues/5255) | results in a sub-buffer were never copied to the host's memory: zeros | out: a copy |
| [PYNQ 1392](https://github.com/Xilinx/PYNQ/issues/1392) | scatter-gather DMA ignored the start offset, and data went to a wrong address | out: DMA |
| [XRT 9952](https://github.com/Xilinx/XRT/issues/9952) | a sub-buffer of a sub-buffer has a wrong device address: the unit writes one region, the host reads another (only reported) | out: buffers |

## 4. Second classification

35 of the 173 issues. The first and the second labels agree on the decision (included, user, undetermined,
other) for 33 of 35 (94%, kappa 0.92), and on included or not for 34 (97%, kappa 0.94). Category and verdict agree for all
11 that were included both times. The effect differs once.

The disagreements: PYNQ 1435 (*other*, then *included*), XRT 6139 (*other*, then *undetermined*), and the effect of
PYNQ 110. The final data has the second label for the three.

This agreement is too good to mean much. The same reader, a language model, did both passes in one session, an hour or less
apart, with the first labels out of sight but not forgotten. It is an upper bound for how stable the labels are. A second
person should do it again.

## 5. Threats to validity

- **One reader.** All labels, and the line between `trusted` and `out`, are one reader's, who belongs to this project. The line between
  `proved` and the rest was drawn against us on purpose. Labels that are more generous would add the driver's writes of arguments (XRT 4516
  and 10267), and not many more.
- **Trackers aren't failure rates.** 67 in 3029 (2.2%) is a share of issues, and not of designs or runs. Users with an own integration
  report to nobody, or to a forum: PYNQ sends them to one.
- **37 undetermined.** More than half as many as the defects. They are hangs, wrong results and failing DMA for which nobody
  found the cause. Those would be the interesting ones, and they could change the shares.
- **What the search misses.** Of 60 random issues without a match, 2 may belong to the seam, by title and first line
  (ESP 26, PYNQ 841). If that rate holds, there are some 80 more. Of 30 that were dropped at screening, none did.
- **Pull requests and commits aren't searched.** Most of an active project's errors never become an issue.
- **The vendors' tools are missing**: Vitis HLS, Intel's OpenCL and LegUp have no public tracker. XRT is only the runtime.
- **The flows aren't like ours.** They use DMA, streams and cards with their own memory. None is a coprocessor that
  shares memory and calls back into C. So a low share of `proved` says partly that the systems differ. It still means that this
  body of defects can't be cited for our proof.
- **No category d.** An error of memory order shows as rare wrong data, which nobody would diagnose in a tracker. Its absence says little.
- **Three projects make models of neural networks or data flow into circuits**, where a wrong result is often one of the model.

## 6. Related work

- Herklotz, Du, Ramanathan and Wickerson, *An Empirical Study of the Reliability of High-Level Synthesis Tools* (FCCM 2021;
  [paper](https://www.cl.cam.ac.uk/~jpw48/papers/fuzzingHLS.pdf)): of 6700 random programs, 1191 failed in at least one of four tools, from
  at least 8 different errors: 918 in Bambu 0.9.7, 167 in LegUp, 83 in Vivado HLS, 26 in Intel's i++. A development version of Bambu
  with one error fixed failed on 17. This is our category h, without a CPU.
- *Insights From Bugs in FPGA High-Level Synthesis Tools: An Empirical Study of Bambu Bugs* (IEEE Transactions on Reliability, 2025;
  [doi](https://doi.org/10.1109/tr.2025.3547739)): 349 bugs of Bambu and 95 of Vitis HLS, by root cause and stage of the compiler. Most come from
  the processing of the intermediate representation (22.1%). **Only the abstract was read**; the paper isn't open. Its number is larger than Bambu's 122
  issues, so it has other sources than this study.
- Ma et al., *Debugging in the Brave New World of Reconfigurable Hardware* (ASPLOS 2022;
  [paper](https://par.nsf.gov/servlets/purl/10355397)): 68 bugs in FPGA designs that people wrote, in 13 classes. 3 are protocol violations,
  3 deadlocks, 1 a mismatch of byte order, 12 cut-off bits. They searched commit
  histories and issues. It fits what we see: the protocol is not where most errors are.

We know of no count of errors at generated interfaces between CPU and accelerator, after three searches; that isn't a claim that
there is none.
