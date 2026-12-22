# ADR 0025: an imported constant is checked once in a run

Approval status: proposed 2026-12-22, revised the same day after its [design review](../development/design-reviews/2026-12-22-library-checked-once.md) (slice S4 of "Mathlib at scale", branch tr-s4-adr; nothing is built); gate: kernel (one new way to extend a visible set) and import (what a file's verdict rests on)

It builds on [ADR 0012](0012-checked-environment.md) Amendment 3 (visible sets), [ADR 0020](0020-checked-snapshot.md) (rule I1, saved
results) and [ADR 0024](0024-two-checks-of-a-module-file.md) (the second check of a file with a `module` header).

## For the owner, in plain words

**The problem.** To check one Mathlib file, LeanForth first checks every library theorem that the file uses, down to the bottom. The next
file uses mostly the same theorems, and they are checked again. In a trial of 10 files this was 80% of all processor time. All 8,423 files
would take about 890 processor hours, or more, since three of the ten stopped before their end.

**What changes.** One LeanForth process, the *library process*, reads Lean's library files and checks their theorems, each once. For every Mathlib file it makes two
copies of itself (Unix `fork`: a copy starts with the same memory, which is really copied only where one of the two writes). The first copy runs Lean's code on
the file and hands over the declarations it made. The second, fresh copy has never run anything from the file. It checks those declarations with our kernel,
finds the library's theorems already checked in its memory, and gives the verdict.

**What you can rely on afterwards.** Every theorem was checked by the same kernel, in the same run. The report says where: "checked in this run, before the
file". Nothing is read from an earlier day. A file's own code never runs in a process that gives a verdict; today it does.

**What could go wrong.**

- *The wrong theorem is taken for the right one.* The review found that the first text of this record allowed it: two library files may define one name
  differently, and a file's theorem could be checked against the wrong one. Now every library constant that a file rests on is compared, not only those it
  names itself. This gets most of the tests.
- *It does not fit in memory.* An estimated 20 GB for the library process and up to 30 GB in all, of 39. So this is measured first, before anything else is built. If it does
  not fit, the library process is split by branches of Mathlib.
- *The library process dies* after hours. A waiting copy, renewed now and then, goes on from its last state.

**What is recommended.** Measure first (slice 1), then build. The full pass then takes an estimated 175 to 195 processor hours, about 2 days with four files side by
side, instead of 885. Do not build a stored form of the checks now: it would be slower for the full run and needs more trusted code. The questions are at the end.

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

10. **What a file's ordinary code can write to** (M; no `unsafe` needed). Its own result pipe, by opening `/proc/self/fd/N` (the review). *Another*
    process's pipe, by `/proc/PID/fd/N`, when both are the same user's. A read-only page of its own process, by `/proc/self/mem`. It cannot open a socket so ("No such device or
    address"), nor another process's memory while the system's `ptrace_scope` is 1 or more (this machine: 1).
11. Memory in one growing session (the review, M): 8.8 kB a slot, 102 bytes an expression, and one jump of 240 MB that is not explained.

## Decision

- **D1 One run, one library process.** It loads the seeds, reads module files with our own reader (`mp-read`), and checks constants with
  the kernel's session. No code of a file or of a module runs in it. For each file it makes two copies, one after the other:
  - the *elaborating copy* runs Lean's code on the file, with the first check of ADR 0024 in a session and context of its own. It then writes its *units*: each declaration as the export lines of
    today (`bx-cinfo`), their order, and for each imported name the address of the object it meant;
  - the *checking copy* is made from the library process after the elaborating copy has ended. It reads the units as untrusted input, does the second check, compares with Lean's built module, and alone gives the record.
- **D2 The library's constants are session slots, not the base.** The base stays small (Eq and the quotient). The checking copy goes on in the library's
  session, and each declaration is checked over a set that `kss-set` admits under rules (i)-(iv), as today. No rule of the kernel changes.
- **D3 The invariant: *a library slot is in a file's set only if, for it and for every other library or base slot in that set, the constant that this file's imports give for the
  slot's name (ADR 0024 R4) is the very object the slot was made from.*** Compared by address: all module files are read once, by the library process, and all copies have the same addresses. Equal name, hash or type is not
  enough. It is asked for each slot of D4's walk, each member of a block (each gets its owner; today a block's slots have none) and the base's five constants. A slot that fails is not known, nor is any slot that rests on it (D5); if one of the
  base's fails, the file gets no library slot at all. "This file's imports" are those that the library process read from the source's header, not what the elaborating copy says.
- **D4 Which library slots a file sees.** Only those its declarations reach: the slots of the constants they name, and, from each slot, every slot
  that one of its recorded lookups answered with (dependencies are not enough, as lookups made aside record none). The walk is made once for all the file's declarations and gives a list; then one set is made, then the missing constants are
  checked, then the file's own. Each declaration's set is made from that list and never by asking all 800,000 slots.
- **D5 In doubt, check.** A constant that is not known is checked in the checking copy. If a set with library slots is not
  admitted, the file is checked from the start in a new session without any: slower, the same as today, and counted.
- **D6 Names in the library process** go by module: a name in a constant of module M is looked up among the modules that M reaches (a table of bits, E 17 MB), never in one
  index of everything. The first constant of a name gets the slot. A second one, a *twin* (an equal theorem with another proof) or a different constant, is "not in the library", and so is what rests on it; it is not "refused". By D3 the
  first one serves only files that import its module. How many constants rest on twins is counted before slice 2; if it is more than a few per cent, twins get slots of their own.
- **D7 Order.** The files run in import order. Before a file is copied off, the library process has checked what the file's own built module
  reaches, read only to plan: if it is missing or wrong, that costs time and nothing else.
- **D8 Before each copy** one word tests, and the run stops if one fails: no step, set or lookup is half done and every slot is final; no other thread
  exists; no task is queued and no output waits; every table has room for a file (the tables are sized for the whole library at the start, so that no copy doubles one). Each copy first closes what is not its own (results file, other channels), opens the
  seed files anew, raises its own `oom_score_adj`, so that the system's memory killer never takes the library process first, and sets its own memory and time limits. Gforth has `getrlimit` but not `setrlimit`: the copy calls the system's `prlimit` and reads the limits back.
  So a file that takes too long is ended by the system, and no process number is ever used for a `kill`.
- **D9 The verdict's way back.** Only a checking copy has a channel for a record: a socket pair of its own, not a pipe, as another file's code could open a pipe by `/proc` (fact 10). One record of fixed form, sent last; none, a cut one or two mean "died", never accepted. The run
  refuses to start when `ptrace_scope` is 0. The library process keeps the records in memory and writes the final report from there after the last file's code has ended.
  The results file on disk only shows progress: a file's code can write to it. `--resume` believes that file, so it is for development, and `--final` refuses it.
- **D10 Nothing read is let go.** `mp-free` and Lean's `CompactedRegion.free` do nothing for a region of the library process, in every process: an address would else come to mean another object. The module files are hashed before the first file's code
  runs, and the bytes read must have that hash.
- **D11 Growing a set.** The kernel gets one word, `kss-set-grow ( set first n -- set' outcome )`: the set with the slots of the last step added. It refuses
  unless `first` is at or above the length the old set covers: only then does the argument of ADR 0012 Amendment 3 let it ask rules (i)-(iv) of the new slots alone. The old number is retired. It makes fact 3's cost constant for the library process; a file's sets do not use it.
- **D12 A waiting copy.** At intervals the library process makes a copy that goes on in its place, and waits. If that one dies (a check that throws, no memory), the waiting one goes on from its state, marks the constant that was being checked "limit", and runs again the files whose records it
  does not have.
- **D13 No stored results.** Nothing written by an earlier process is read. A stored form is a later slice, for development only, and
  needs its own amendment (see "The two ways").

### The attack that the first text allowed

Two modules that no file imports together: A has `def n := 2`; B has `def n := 1`, `def X := n`. The library process kept A's `n` for both. B's `X` was then checked over A's `n` and known by B's object. A file that imports B and
states `theorem foo : X = 2 := rfl` names only `X`; the walk added A's `n`, and rule (iv) found every lookup answered as before. A theorem that is false in the file would have been accepted. (Not a proof of `False`: the set was consistent, but it was not the file's.)

*The test:* these two modules, built by pinned Lean, with a theorem about `n` and `X` in each; a file over each. The units are given to the checking copy directly, as Lean's own elaborator refuses `X = 2` in an honest file. `X = 2` over B is refused and `X = 1` accepted; over A `n = 2` accepted. The same with the difference inside a block, in the base (a module with its own `Eq`), and two
levels deep. *The planted faults:* only the constants that the file names are compared; one index for all modules; a block's members not compared; the base not compared.

### What an attacker can try

| Controls | Tries | Stopped by |
|---|---|---|
| a module file | a false theorem with a wrong proof | the kernel's check in the library process |
| | an exported part that differs from the private one | ADR 0024 R6, asked in the library process for each constant. The checking copy gets the object that the file saw by address: it must be the exported one R6 compared |
| | two modules with one name and other contents | D3 and D6; ADR 0024 R7 when a file imports both |
| | other contents when it is read | D10: the hash of before the run |
| | a well-formed other library | nothing: it is accepted for what it says, as today. `--compare` and the printed hashes show it |
| a stored file | a forged verdict or result | none is read (D13); `--final` refuses `--resume` (D9) |
| the file being elaborated | a constant of an import's name with other contents, put into Lean's environment | the units say which object was meant: another address than D3's is refused (ADR 0024 R5) |
| | to rest on Lean's own copy of its theorem | D3: that module is not among the file's imports |
| | a printed report, a forged record, an early exit, a kill half way | D9: the process that runs its code has no channel, and no channel can be opened by name |
| | to write into memory, by unsafe code or `/proc/self/mem` | only its own process, which gives no verdict |
| | to hand over other declarations than the file has | the comparison with Lean's built module, in the checking copy. Without a built module the report says "as the file's code handed them over" |
| | to change our source, the seeds or the launcher on disk | they are loaded before; a seed body is checked by its hash. The next run is not protected, as today: the run compares their hashes at its end and says so |

### What is trusted

As today: the kernel, the reader of its records, and "which constant a name means" (src/bridge/recheck.fs, session.fs). New, E 160 lines:

- `kss-set-grow` (kernel, E 25). A fault could admit two slots of one name, as the first version of the sets did (ADR 0012 Amendment 3, B1).
- D3's comparison, D6's names by module, the owners by address (bridge, E 75). A fault in the walk is caught by rule (iv); one here is not.
- D8, D9 and D12 (E 60), and the operating system: an exact copy, separate memory, private sockets.

What leaves it: the memory of a process that ran a file's code, which today holds the kernel that gives the verdict.

In words: *a declaration is accepted when this kernel accepted it in this run over constants that this kernel accepted in this run, each the one that the file's imports give for its name.*

### What the report says

- Each declaration: `uses 1433 imported constants: 1402 checked before the file, 31 with it`. In JSON the summary gets `importedCheckedBefore`
  beside `importedChecked` (which stays the sum), and `libraryRun`: the run's number, the commit, the kernel's verdict version.
- A run has one of the values `with-file`, `in-this-run` and, reserved for a later stored form, `earlier-run`. `elab --all --final` refuses `--resume` and any stored
  result, so the final Mathlib run cannot use one by mistake.
- **Axioms** come from the slots, whose sets are computed by the kernel as each is published, so they reach through library slots unchanged. `--strict-axioms`
  gives status 6 as today, also for an axiom deep in the library.
- **Relaxed marks** ([ADR 0023](0023-relaxed-mode.md)): no imported constant gets a relaxed slot, as today. A file's own are its checking copy's.
- The summary adds: "a file may rest on Lean's constant although our own, made from the source, was refused", with the names.

### Files with a `module` header

- The *second* check, which alone gives verdicts, runs in the checking copy over the library's slots: the private parts, the real constants. All 8,624 files of Mathlib have the header (the review, M).
- The *first* check answers Lean's code over the exported view, where a theorem is an axiom. It runs in the elaborating copy, as today, until slice 3 gives the library process a second session with the exported constants.
  No verdict rests on it.
- *Constants of a file elaborated earlier in the run:* later files import Lean's built module file, not ours. The checking copy compares the file's constants with
  that module, and the run's summary says "what later files imported was Lean's file; it equals ours for N of M files".

### Failure

| Case | What happens |
|---|---|
| a library constant is refused, not supported, or out of fuel | remembered with its reason. A file that needs it is refused naming it, as today; other files go on. Not tried again: the same check with the same fuel ends the same way |
| a library check throws, or memory is full in it | D12: the waiting copy goes on and marks the constant "limit" |
| memory is full, or the time is over, in a copy | that file: "limit". The library process is not touched |
| the library does not fit | *a tree of copies*: the process with the common part makes a copy for each branch of Mathlib, which checks that branch's constants, serves its files and ends. Same words, no new trust |
| a module file changes during the run | refused when it is read (D10) |
| `fork` is refused | tried again after a pause (scripts/start-limit.sh's rule), then the run stops |
| Gforth without the prebuilt `fork`, or a system without `/proc` | `elab --all` says so and runs one process a file, as today |

Ended copies: Gforth has no `waitpid` without a C compiler, and an ended child counts against the process limit until it is collected. With `trap '' CHLD` in the
launcher the system collects them at once (M: 0 of 5 left; without it 5 of 5). Gforth's prebuilt library has sockets but no `socketpair` (R): the library process connects to itself over the loopback once for each place, before any file's code runs, and
closes the listening end. Each process has one thread, so `ulimit -u 1200` is no limit here.

### What the review changed

| Finding | Taken as |
|---|---|
| 1 only the first layer of constants compared (critical) | D3, D6, the section on the attack |
| 2 a file can forge its record | D1, D9. Going further than the review: a pipe can be forged from *another* file's process too, so a socket, and the results file proves nothing |
| 3 verdict tables beside a file's code | D1's two copies; D10; "that risk gets smaller" is gone |
| 4 memory | slice 1 measures it; the tree of copies as the way out |
| 5 the memory killer | D8. By `prlimit`, as Gforth has no `setrlimit` |
| 6 a check that throws | D12 |
| 7 where a set may grow, and a file's sets | D11's condition, D4's list |
| 8 twins | D6; counted before slice 2, which now holds what was slice 3 |
| 9 copies while a table grows | D8 |
| 10 write protection needs its own memory | left out: a file's code gets past it by `/proc/self/mem` (fact 10), and with two copies nothing rests on it |
| 11 text | D1, D7, D10, the failure table |

## The two ways, with costs

| For each file (mean of the trial: 13,500 constants) | Checked with the file (today) | Copy of the library process | Stored result |
|---|---|---|---|
| for each constant | 22 ms (M) | 0.1 ms: rule (iv) (M) | 2.8 ms: written and fed 2.5 (M), hashed 0.2 (E: 9.8 kB of records (M) at 60 MB/s), rule (iv) 0.1 |
| for each file | 301 s | E 3-4 s, the second copy included | E 38 s, and the seeds' 8 s |
| all 8,423 files | 704 h | E 7-10 h, and the library once: E 15-20 h | E 107 h |
| new trusted code | - | E 160 lines | E 250 lines: a reader, a fixed way of numbering a constant for its hash, publishing without a check |
| memory | 2.6-4.9 GB a process (M) | E 20 GB once, and E 1.5-2.5 GB a file | 2.6-4.9 GB a process |

A whole snapshot in each process (425 s, 9.5 GB) is out of the question. **So the copy comes first, and the full run does not need a stored result at all.** A stored result would help
only one who works on a few files on different days: for 10 files the library process first spends E 20-50 minutes. Decide after slice 2, with the measured time.

## Slices

| Slice | Command | Lines (tests) | New words; words that exist | Decides about the next |
|---|---|---|---|---|
| **1 The measurement** | `bin/leanforth check --olean MODULE --lean-path DIR --session` | 90 (250) | `kss-set-grow`, the library checked in one session, a line every 10,000 constants; `mp-read`, `cl-dump`, `kss-add`, the room of 2^28 | GB, milliseconds a step, throws and refusals over the first 100,000 constants, and the number of twins. More than 28 GB foreseen for the whole: the tree of copies first |
| **2 Copies, and checked once** | `bin/leanforth elab --all LIST --jobs 4 --results F` | 560 (900) | the two copies and their conditions, the units and their reader, the record, the walk and D3's comparison, names by module, the waiting copy; `bx-cinfo`, `ks-over!`, `lf-slot-look`, `json-write.fs`, `compare-with`, `mp-home` | the survey's 10 files, then 100: same verdicts and constants as one process each; seconds and GB a file; share of constants known. Below 90%: find out why first |
| **3 The first check too** | the same command | 90 (150) | the exported view's session; `exported-pass`, `context-new` | built only if the first check's imported constants are still above 15% of the time |

Copies alone would save 2% and be built twice, so they come with "checked once". Each slice has its Forth review; 1 and 2 also the independent kernel review and the owner's summary.

**Tests, by class.** *Pass and fail:* the survey's files with and without `--all`, verdict, axioms, fuel of each declaration and constants equal. *Attacks:* each row of the
table above has a case, with a right twin that must be accepted. *Sets:* `tests/core/session-sets.fs` with every set also reached by growing. *Malformed:* a record cut at each
byte, with a wrong hash, twice. *State:* one file alone, first, last, and after a file that fails, dies, adds an axiom, or writes to its output. *Resources:* memory refused at each
request in the set word, the copy and the reader; `fork` refused; a time limit. *Comparison with Lean:* the 10 files, then 100.

**Planted faults:** those of the attack above; `kss-set-grow` without rule (i), without rule (iv), asking only the first member of a block, and adding a slot in the middle; the walk along
dependencies only; all library slots visible; each condition of D8 left out; a cut, a second or a foreign record read as accepted; the record sent by the elaborating copy; a region let go; a throw at library constant k that is not marked; `--final` with `--resume`.

## Expected hours for all 8,423 files

Mean of the trial, processor seconds a file; hours = seconds x 8,423 / 3,600.

| | Seeds | Imports | Lean's code | 1st check: imported, own | 2nd check: imported, own | Rest | A file | Files, h | Library, h | **All, h** |
|---|---|---|---|---|---|---|---|---|---|---|
| today (M) | 7.8 | 16.4 | 21.4 | 19.3, 5.4 | 301.0, 6.6 | 0.3 | 378 | 885 | - | **885** |
| copies alone | 0 | 16.4 | 21.4 | 19.3, 5.4 | 301.0, 6.6 | 0.3 | 370 | 867 | - | **867** |
| slices 1-2 | 0 | E 11 | 21.4 | 19.3, 5.4 | E 3-7, 6.6 | 0.3 | 67-71 | 157-166 | E 15-25 | **E 175-195** |
| slice 3 | 0 | E 11 | 21.4 | E 2, 5.4 | E 3-7, 6.6 | 0.3 | 50-54 | 117-126 | E 20-30 | **E 140-155** |

At four side by side: E 44-49 hours after slice 2, E 35-39 after slice 3, if the library process keeps ahead (it needs E 15-25 h of one processor, during which the files need E 40 h of four).

This assumes: (a) ten files stand for all; three of them stopped, and two of these hold 60% of all time, so the error is a factor of 2 (100 to 350 h); (b) reading and relocating is a third of an
import, not measured; (c) the library's constants cost what they cost from an export, 73 ms each on average, not the 22 ms of those that these files reach;
(d) nothing else runs on the machine, and it all fits: E 20 GB (7.6 of regions, M; E 11 of the kernel's stores by fact 11; 1 with the seeds) and 4 x 2.5 GB, of 39;
(e) files that stop today for other reasons cost what the others cost.

## Consequences

- The largest cost of a run becomes Lean's code and the first check; the next gain is there.
- A run is one family of processes on one machine. It cannot be spread over several without a stored form.
- ADR 0024 R1 reads from then on: checked "in the same run", in this process or in the one it was copied from; and the two checks are made in two processes.
- The verdict version does not change: no check gives another answer.

## Rejected alternatives

- **The library as the session's base.** It could be checked with `--jobs`, but rules (ii) and (iii) would have to go, for every caller (fact 9).
- **Recognise by name**, or by name and type: a theorem about another constant would pass.
- **Recognise by comparing contents** with the stored records: right, but each constant must be written again in each file, 2.5 ms instead of none. It stays the
  way for a stored form.
- **A table of hashes** instead of the copy: 25 MB instead of 20 GB, but the constants must still be written and fed, since the kernel unfolds them: E 107 h.
- **Let the kernel trust imports, as Lean does:** Lean's speed, but not our promise.
- **All library slots visible to every file:** a file could rest on Lean's copy of its own theorem.
- **One copy a file, which checks what it elaborated:** the file's code could write its own verdict (findings 2 and 3).
- **Threads instead of copies:** Lean's runtime state here is one for the process, and a file's code could reach the others.
- **One long process that takes a file back:** nothing lists what a file changed in Lean's memory.

## Questions for the owner

1. **May a file's verdict rest on library constants that the same run checked before the file, in the process it was copied from?** Recommendation: yes. The same kernel, the
   same run, the same files; the report says it. You see the evidence of slice 2 before it merges.
2. **Shall we leave out stored checks from an earlier day for now?** Recommendation: yes. The full run does not need them. If slice 2 shows that waiting for the library slows
   development, they come later, labelled in every line, and `--final` refuses them.
3. **May the full run have the machine to itself for about two days?** Recommendation: yes, but decide after slice 2's 100 files, when the hours are measured.

## How the numbers were measured

`gforth-fast` 1.0, tr-s2 at 36912551, a copy of its source outside the repository with clock reads around the set, the lines and the check of each step, a
second `kss-set` over all library slots with nothing to grow from, and a `fork()` after the second check, whose memory is read from `/proc/PID/smaps_rollup`. Processor time; the machine had a load
of 15 to 23. One run a file, three files; `PosLog` with the larger room of fact 6. The copies were made at the end of a whole `elab`, not in a process that only holds a library: the memory of an import in a copy is not measured.
