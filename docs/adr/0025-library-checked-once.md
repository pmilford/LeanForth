# ADR 0025: an imported constant is checked once in a run

Approval status: proposed 2026-12-22 (slice S4 of "Mathlib at scale", branch tr-s4-adr; nothing is built); gate: kernel (one new way to extend a visible set) and import (what a file's verdict rests on)

It builds on [ADR 0012](0012-checked-environment.md) Amendment 3 (visible sets), [ADR 0020](0020-checked-snapshot.md) (rule I1, saved
results) and [ADR 0024](0024-two-checks-of-a-module-file.md) (the second check of a file with a `module` header).

## For the owner, in plain words

**The problem.** To check one Mathlib file, LeanForth first checks every library theorem that the file uses, down to the bottom. The next
file uses mostly the same theorems, and they are checked again. In a trial of 10 files this was 80% of all processor time. All 8,423 files
would take about 890 processor hours, or more, since three of the ten stopped before their end.

**What changes.** One LeanForth process reads Lean's library files and checks their theorems, each once. For every Mathlib file it makes a copy of
itself (Unix `fork`: the copy starts with the same memory, which is really copied only where one of the two writes). The copy elaborates the
file and checks the file's own declarations, and finds the library's theorems already checked in its memory. When it is done it sends its result
back and ends. Nothing a file does can reach the first process or another file.

**What you can rely on afterwards.** The same as today: every theorem was checked by the same kernel, in the same run, from the same files. The
report says where: "checked in this run, before the file". Nothing is read from an earlier day.

**What could go wrong.**

- *The wrong theorem is taken for the right one.* A theorem is recognised by being the very same object in memory, never by its name, and the kernel
  asks again, for each one, whether every name it used still means the same. A mistake here would be serious, so it gets most of the tests.
- *A file's own code writes into memory it should not touch.* That risk exists today. It gets smaller: the library's files are write-protected,
  and a copy can only damage itself.
- *The first process dies* after hours: the library must be checked again. The results of finished files stay.
- *Memory.* The first process needs an estimated 17 GB, so a full run needs the machine to itself.

**What is recommended.** Build this (four slices). The full pass then takes an estimated 170 processor hours, about 2 days with four files side by
side; with the fourth slice about 135 hours. Do not build a stored form of the checks now: it would be slower for the full run, needs more trusted code and is
only a convenience while developing. The questions are at the end.

## Context

Lean is 4.35.0. M = measured on 2026-12-22 for this record unless another source is named, E = estimate, R = read in the source.

1. **The trial** (survey 92e623e05e9a, 10 files, processor seconds, M): seeds 78, imports 164, Lean's code 214, imported constants of the first
   check 193, own 54, **imported constants of the second check 3,010**, own 66, rest 3; together 3,783. The second check took 134,681 constants, 22 ms each on
   average (4 to 32 by file; the median file 12).
2. **Where those milliseconds go** (M, `Matrix/SesquilinearForm`, 16,811 steps): the kernel's check 13.7 ms a step; writing the constant and feeding it
   2.5 ms; making its visible set 1.1 ms. `Order/Filter`, 2,116 steps: 3.3, 1.0 and 0.25 ms.
   `Integrability/PosLog`, 46,051 steps: 20.1, 3.1 and 2.9 ms.
3. **Making the set grows with the session**: about 0.13 µs for each slot already there, at every step (M). For 800,000 constants that alone would be
   E 12 h.
4. **A copied process** (M, `SesquilinearForm`, copied after the second check): the copy of a 3.85 GB process had 0.07 MB of its own; after checking the
   file's 179 declarations again, 16.8 MB. (`Filter`: 2.75 GB, 0.07 MB, and 1.6 MB for 4 declarations; `PosLog`: 4.8 GB, 0.07 and 11.7 MB.) So Gforth's dictionary, the kernel's stores and the
   objects of module files stay shared.
5. **Rule (iv) of the visible sets asked again** (each recorded lookup of a slot, ADR 0012 Amendment 3): 58 µs a slot for 2,117 slots, 97 µs for
   15,762, 165 µs for 44,042 (M). All three sets were admitted.
6. **The session's room** is 2^22 expressions (`feed-session-room`, src/import/feed.fs). Two files of the trial stopped there ("kernel memory") at 40,024 and 41,953 constants.
   With room for 2^25 one of them, `Integrability/PosLog`, ends with status 0 (M): 44,049 imported constants, its 3 declarations and 2 helpers accepted,
   4.8 GB (`--compare` not run). So a session that lasts for the whole library needs the larger room, and those two files need it now.
7. Lean's module files of Mathlib and all it imports are 7.6 GB: `.olean` 2.23, `.olean.server` 0.14, `.olean.private` 5.23 (M). Our reader reads
   and relocates them anew in each process (R, src/rt/region.fs); it uses no `mmap`.
8. Mathlib's 729,263 constants took 53,563 s to check from an export (M, 2026-11-20); loading a snapshot of them 425 s and 9.5 GB (M, 2026-11).
9. The review of the first design (2026-12-22) found that the library cannot be the session's *base*: rules (ii) and (iii) give the whole base to every
   declaration and refuse any name it has, and a Mathlib file declares names that the library has.

## Decision

- **D1 One run, one library process.** The *library process* loads the seeds, reads module files, and checks constants with
  the kernel's session. It runs our source, the seeds and Lean's import code for nothing else: no file's code and no `[init]` of an import.
  For each file it makes a copy, the *file process*, which runs `elab` as today.
- **D2 The library's constants are session slots, not the base.** The base stays small (Eq and the quotient). A file process goes on in the same
  kernel session, and each declaration is checked over a set of slots that `kss-set` admits under rules (i)-(iv), as today. So no rule of the kernel
  changes, and rule (iv), which is ADR 0020's I1.3, is asked for every library slot that a file uses.
- **D3 A constant is recognised by its address.** The library process reads each module file once and keeps the objects (*regions*); Lean's import in a
  file process gets the same regions. A constant is *known* when the ConstantInfo that ADR 0024 R4 finds for its name is the very object
  whose slot the library process published (for a block, each member's own object; today a block's slots have no owner). Equal name, equal hash or equal type is not enough. What it rests on needs no comparison of its own: a slot's
  type and value name slots, and rule (iv) asks what each name means in the file's set.
- **D4 Which library slots a file sees.** Only those its declarations reach: the slots of the constants they name, and, from each slot, every slot
  that one of its recorded lookups answered with. Dependencies are not enough, as lookups made aside record none. A library slot that no
  declaration reaches is not in the set, so later files' constants, and Lean's own version of the file's constants, cannot be used.
- **D5 In doubt, check.** A constant that is not known, or of a region the library process did not read, is checked in the file process. If a set with library slots is not
  admitted, the file is checked again from the start in a new session without any: slower, the same as today, and counted.
- **D6 Twins** (ADR 0024 R7, two equal theorems with two proofs). The library process keeps the first slot. It stands for the name in a file only if the file imports
  the module of that very object too. Else the file's twin, and what rests on it, is checked in the file process.
- **D7 Order.** The files run in import order. Before a file is copied off, the library process has checked what the file's own built module file reaches
  (read only to know what to prepare). What is missing is checked in the file process. Copying goes on beside the checking of later
  constants; the copy is made only between two steps.
- **D8 The copy's conditions**, tested by one word before each copy; the run stops when one fails: no step, set or lookup is half done and every slot is
  final; no other thread exists (a copy has only the calling one); no task is queued and no output waits in a buffer. The copy opens the seed files anew, as
  copies share a file's position.
- **D9 The verdict's way back** is one record of fixed form on a pipe of its own, sent last: a length, the report, a SHA-256, an end mark. The
  library process alone writes the results file. No complete record means "died", never accepted.
- **D10 Regions are write-protected** (`mprotect`) once read. A write then stops the file process.
- **D11 Growing a set.** The kernel gets one word, `kss-set-grow ( set first n -- set' outcome )`: the set with the slots of one step added. Rules (i)-(iv) are asked
  for the new slots only, by the argument of ADR 0012 Amendment 3. The old number is retired. It makes fact 3's cost constant.
- **D12 No stored results.** Nothing written by an earlier process is read. A stored form is a later slice, for development only, and
  needs its own amendment (see "The two ways").

### What an attacker can try

| Controls | Tries | Stopped by |
|---|---|---|
| a module file | a false theorem with a wrong proof | the kernel's check in the library process |
| | an exported part that differs from the private one | ADR 0024 R6, asked once for each constant, in the library process |
| | two modules with one name and other contents | ADR 0024 R7; rule (i): one slot a name in a set; D6 |
| | other contents the second time it is read | there is no second reading: D3. The files' SHA-256 are taken from the bytes in memory; at the end of the run the files are hashed again, and a difference is reported |
| | a well-formed other library | nothing: it is accepted for what it says, as today. `--compare` and the printed hashes show it |
| a stored file | a forged verdict | there is none (D12) |
| the file being elaborated | a constant of an import's name with other contents, put into Lean's environment | it is another object: not known, then ADR 0024 R5 (refused) |
| | to rest on Lean's own copy of its theorem | D4: that slot is in no set, and rule (i) refuses a second slot of the name |
| | a printed report, an early exit, a kill half way | D9 |
| | to write the results file or a module file on disk | the results file is written by the library process and checked against what it wrote; the module files are already in memory |
| | to write into memory by unsafe code | its own process only: the library process and other files are safe. The regions are protected (D10). The kernel's stores in its own process are not, as today: said in the documentation |

### What is trusted

As today: the kernel, the reader of its records, and "which constant a name means" (src/bridge/recheck.fs, session.fs). New, E 100 lines:

- `kss-set-grow` (kernel, E 25 lines). A fault here could admit two slots of one name, the fault that made the first version unsound (ADR 0012 Amendment 3, B1).
- address to slot, and the walk of D4 (bridge, E 45 lines). A fault in the walk is caught by rule (iv). A fault in "address to slot" is not: the
  theorem would be proved, but about another constant than the file means. So the word also compares the slot's name with the constant's.
- the conditions of D8 and the record of D9 (E 30 lines), and the operating system's `fork`, which must give an exact copy.

In words: *a declaration is accepted when this kernel accepted it in this run over constants that this kernel accepted in this run.* That sentence
does not change. What is no longer true is "in this process".

### What the report says

- Each declaration: `uses 1433 imported constants: 1402 checked before the file, 31 with it`. In JSON the summary gets `importedCheckedBefore`
  beside `importedChecked` (which stays the sum), and `libraryRun`: the run's number, the commit, the kernel's verdict version.
- A run has one of the values `with-file`, `in-this-run` and, reserved for a later stored form, `earlier-run`. `elab --all --final` refuses to start with a stored
  result and refuses to count a line that has `earlier-run`, so the final Mathlib run cannot use one by mistake.
- **Axioms** come from the slots, whose sets are computed by the kernel as each is published, so they reach through library slots unchanged. `--strict-axioms`
  gives status 6 as today, also for an axiom deep in the library. A library slot that is NOT PROVED is named.
- **Relaxed marks** ([ADR 0023](0023-relaxed-mode.md)): no imported constant gets a relaxed slot, as today. A file's own are its process's.

### Files with a `module` header

- The *second* check, which alone gives verdicts, uses the library's slots: they are of the private parts, the real constants.
- The *first* check answers Lean's code over the exported view, where a theorem is an axiom. Those are other constants, so the real slots must
  not answer it. It stays as it is in slices 1 to 3. Slice 4 gives the library process a second session with the exported constants, known by address in the same way;
  no verdict rests on it. The two sessions live in two contexts (src/lib/context.fs), as one context holds one session.
- *Constants of a file elaborated earlier in the run:* later files import Lean's built module file, not ours. The file process compares its constants with
  that file (`--compare`: name, universe parameters, type, value), and the run's summary says "what later files imported was Lean's file; it equals ours
  for N of M files". When LeanForth writes module files itself, the same reading word can take a module from memory.

### Failure

| Case | What happens |
|---|---|
| a library constant is refused, not supported, or out of fuel | remembered with its reason. A file that needs it is refused naming it, as today; other files go on. Not tried again: the same check with the same fuel ends the same way |
| memory is full in the library process | the run stops: files in work end, the results stay, `--resume` goes on with the others |
| memory is full, or the time is over, in a file process | that file: "limit". The library's outcome is not touched |
| the library process dies | file processes in work are not counted; `--resume` checks the library again, only as far as the remaining files need it |
| a module file changes during the run | the run uses what it read; the hashes at the end differ; the run is marked "files changed" and is not final |
| `fork` is refused | tried again after a pause (scripts/start-limit.sh's rule), then the run stops; no file is reported |
| Gforth without the prebuilt `fork` | `elab --all` says so and runs one process a file, as today |

Ended copies: Gforth has no `waitpid` without a C compiler, and an ended child counts against the process limit until it is collected. With `trap '' CHLD` in the
launcher the system collects them at once (M: 0 of 5 left; without it 5 of 5), so the middle processes of the first design are not needed. `create_pipe`,
`poll`, `mmap` and `mprotect` work without a C compiler (M, except `poll`: R). Each process has one thread, so `ulimit -u 1200` is no limit here.

## The two ways, with costs

| For each file (mean of the trial: 13,500 constants) | Checked with the file (today) | Copy of the library process | Stored result |
|---|---|---|---|
| for each constant | 22 ms (M) | 0.1 ms: rule (iv) (M) | 2.8 ms: written and fed 2.5 (M), hashed 0.2 (E: 9.8 kB of records (M) at 60 MB/s), rule (iv) 0.1 |
| for each file | 301 s | E 2 s | E 38 s, and the seeds' 8 s |
| all 8,423 files | 704 h | E 5 h, and the library once: E 15-20 h | E 107 h |
| new trusted code | - | E 100 lines | E 250 lines: a reader, a fixed way of numbering a constant for its hash, publishing without a check |
| memory | 2.6-4.9 GB a process (M) | E 17 GB once, and E 1.5-2.5 GB a file | 2.6-4.9 GB a process |

A whole snapshot in each process (425 s, 9.5 GB) is out of the question. **So the copy comes first, and the full run does not need a stored result at all.** A stored result would help
only one who works on a few files on different days: for 10 files the library process first spends E 20-50 minutes. Decide after slice 3, with the measured time.

## Slices

| Slice | Command | Lines (tests) | New words; words that exist | Decides about the next |
|---|---|---|---|---|
| **1 A library that lasts** | `bin/leanforth elab F.lean` for a file that stops today (`PosLog.lean`) | 60 (200) | `kss-set-grow`, a larger room; `kss-set`, `stage-session` | the set's time a step at 1,000 and 40,000 slots: must be equal within a factor 2 |
| **2 Copies** | `bin/leanforth elab --all LIST --jobs 4 --results F` | 260 (450) | the copy and its conditions, the record, the pipe loop, regions read once; `create_pipe`, `poll`, `json-write.fs`, `mp-read`, `sha256.fs` | the survey's 10 files: same verdicts and constants as one process each; own memory of a copy. Above 3 GB: stop and look |
| **3 Checked once** | the same command | 180 (450) | address to slot, the walk of D4, twins, the report's fields; `ks-over!`, `cl-hold`, `ks-deps`, `lf-slot-look` | the same 10, then 100 files: seconds a file, share of constants known. Below 90% known: find out why before slice 4 |
| **4 The first check too** | the same command | 90 (150) | the exported view's session; `exported-pass`, `context-new` | built only if the first check's imported constants are still above 15% of the time |

Slices 1 and 2 may be built side by side. Each has its Forth review; 1 and 3 also the independent kernel review and the owner's summary.

**Tests, by class.** *Pass and fail:* the survey's files with and without `--all`, verdict, axioms, fuel of each declaration and constants equal. *Attacks:* each row of the
table above has a case, with a right twin that must be accepted. *Sets:* `tests/core/session-sets.fs` with every set also reached by growing. *Malformed:* a record cut at each
byte, with a wrong hash, twice. *State:* one file alone, first, last, and after a file that fails, dies, adds an axiom, or writes to its output. *Resources:* memory refused at each
request in the set word, the copy and the reader; `fork` refused; a time limit. *Comparison with Lean:* the 10 files, then 100.

**Planted faults:** `kss-set-grow` without rule (i), without rule (iv), and asking only the first member of a block; address to slot off by one, and by name; the walk along
dependencies only; all library slots visible; a twin taken without its module; each condition of D8 left out; a cut record read as accepted; the results line written by the copy;
the write protection left out; `earlier-run` let through by `--final`.

## Expected hours for all 8,423 files

Mean of the trial, processor seconds a file; hours = seconds x 8,423 / 3,600.

| | Seeds | Imports | Lean's code | 1st check: imported, own | 2nd check: imported, own | Rest | A file | Files, h | Library, h | **All, h** |
|---|---|---|---|---|---|---|---|---|---|---|
| today (M) | 7.8 | 16.4 | 21.4 | 19.3, 5.4 | 301.0, 6.6 | 0.3 | 378 | 885 | - | **885** |
| copies alone | 0 | 16.4 | 21.4 | 19.3, 5.4 | 301.0, 6.6 | 0.3 | 370 | 867 | - | **867** |
| slices 1-3 | 0 | E 11 | 21.4 | 19.3, 5.4 | E 2, 6.6 | 0.3 | 66 | 154 | E 15-20 | **E 170** |
| slice 4 | 0 | E 11 | 21.4 | E 2, 5.4 | E 2, 6.6 | 0.3 | 49 | 114 | E 18-25 | **E 135** |

At four side by side: E 43 hours after slice 3, E 34 after slice 4, if the library process keeps ahead (it needs E 15-20 h of one processor, during which the files need E 38 h of four).

This assumes: (a) ten files stand for all; three of them stopped, and two of these hold 60% of all time, so the error is a factor of 2 (100 to 300 h); (b) reading and relocating is a third of an
import, not measured; (c) the library's constants cost what they cost from an export, 73 ms each on average, not the 22 ms of those that these files reach;
(d) nothing else runs on the machine: memory E 17 GB (7.6 of regions, M; 9.5 of the kernel's stores, M from a snapshot, not from a session) and 4 x 2.5 GB, of 39;
(e) files that stop today for other reasons cost what the others cost.

## Consequences

- The largest cost of a run becomes Lean's code and the first check; the next gain is there.
- A run is one family of processes on one machine. It cannot be spread over several without a stored form.
- ADR 0024 R1 reads from then on: checked "in the same run", in this process or in the one it was copied from.
- The verdict version does not change: no check gives another answer.

## Rejected alternatives

- **The library as the session's base.** It could be checked with `--jobs`, but rules (ii) and (iii) would have to go, for every caller (fact 9).
- **Recognise by name**, or by name and type: a theorem about another constant would pass.
- **Recognise by comparing contents** with the stored records: right, but each constant must be written again in each file, 2.5 ms instead of none. It stays the
  way for a stored form.
- **A table of hashes** instead of the copy: 25 MB instead of 17 GB, but the constants must still be written and fed, since the kernel unfolds them: E 107 h.
- **Let the kernel trust imports, as Lean does:** Lean's speed, but not our promise.
- **All library slots visible to every file:** a file could rest on Lean's copy of its own theorem.
- **Threads instead of copies:** Lean's runtime state here is one for the process, and a file's code could reach the others.
- **One long process that takes a file back:** nothing lists what a file changed in Lean's memory.

## Questions for the owner

1. **May a file's verdict rest on library constants that the same run checked before the file, in the process it was copied from?** Recommendation: yes. The same kernel, the
   same run, the same files; the report says it. You see the evidence of slice 3 before it merges.
2. **Shall we leave out stored checks from an earlier day for now?** Recommendation: yes. The full run does not need them. If slice 3 shows that waiting for the library slows
   development, they come later, labelled in every line, and `--final` refuses them.
3. **May the full run have the machine to itself for about two days?** Recommendation: yes, but decide after slice 3's 100 files, when the hours are measured.

## How the numbers were measured

`gforth-fast` 1.0, tr-s2 at 36912551, a copy of its source outside the repository with clock reads around the set, the lines and the check of each step, a
second `kss-set` over all library slots with nothing to grow from, and a `fork()` after the second check, whose memory is read from `/proc/PID/smaps_rollup`. Processor time; the machine had a load
of 15 to 23. One run a file, three files; `PosLog` with the larger room of fact 6. The copies were made at the end of a whole `elab`, not in a process that only holds a library: the memory of an import in a copy is not measured.
