# ADR 0025: an imported constant is checked once in a run

Approval status: proposed 2026-12-22, **accepted for building** by the owner the same day ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md): questions 1 and 2 answered yes, D16 added at the owner's wish; the merge approved by the owner on 2026-12-24, "Four parts of `elab`: the merge approved"). Revised the same day after its [design review](../development/design-reviews/2026-12-22-library-checked-once.md) and again after the review's second look and slice 1's measurement (slice S4 of "Mathlib at scale", branch tr-s4-adr); gate: kernel (one new way to extend a visible set) and import (what a file's verdict rests on)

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
- *It does not fit in memory.* An estimated 12 to 20 GB for the library process and up to 30 GB in all, of 39. The first 100,000 of some 800,000 constants were measured: 1.5 GB, and no slower at the end than before. If the whole does
  not fit, the library process is split by branches of Mathlib.
- *The library process dies* after hours. A waiting copy, renewed now and then, goes on from its last state.

**What is recommended.** The first measurement (slice 1) is made and found nothing against the plan: build it. The full pass then takes an estimated 175 to 195 processor hours, about 2 days with four files side by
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
6. **The session's room** was 2^22 expressions when this was measured (`feed-session-room`, src/import/feed.fs); on tr-lib1 it is 2^28. Two files of the trial stopped there ("kernel memory") at 40,024 and 41,953 constants.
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
    **After `prctl(PR_SET_DUMPABLE, 0)`** another process of the same user is refused `/proc/PID/fd/N`, `/proc/PID/mem` and `/proc/PID/environ` (M), and a
    copy made by `fork` begins with the same setting (M). In that state a process cannot raise its own `oom_score_adj` (M: refused); after setting 1 it can, and then sets 0
    again (M). Gforth's prebuilt library has no `prctl`, but a machine-code word of 9 instructions (`abi-code`, Gforth's own assembler, no C compiler) makes the call on
    `gforth` and `gforth-fast` (M, x86-64, `ptrace_scope` 1). The word is for one processor type: ARM needs its own (not written).
11. Memory in one growing session (the review, M): 8.8 kB a slot, 102 bytes an expression, and one jump of 240 MB (see the measurement below).

## What slice 1 measured (M, 2026-12-22)

`bin/leanforth check --olean Mathlib --lean-path ... --session --constants 100000` on tr-lib1 at 6eedf093 (later commits there changed style and tests, not the path): Mathlib's import order from the start, in one session of the kernel, with `kss-set-grow`; one run, `gforth-fast`, load 21 to 27.
100,001 constants of 875 modules accepted, none refused, no throw, status 0; 1 rests on an axiom outside the allowlist; 171 theorems stand in two modules (0.2%). 38 processor minutes, 60 by the clock.

| Constants | Memory, MB | Written and fed, ms a step | Set, ms | Kernel's check, ms |
|---|---|---|---|---|
| 10,000 | 134 | 1.1 | 0.0 | 2.9 |
| 20,000 | 314 | 2.5 | 0.1 | 13.8 |
| 30,000 | 511 | 4.0 | 0.3 | 38.6 |
| 40,000 | 657 | 2.7 | 0.2 | 18.2 |
| 50,000 | 768 | 2.9 | 0.2 | 16.7 |
| 60,000 | 901 | 4.0 | 0.2 | 24.6 |
| 70,000 | 1,251 | 4.5 | 0.2 | 26.1 |
| 80,000 | 1,353 | 4.5 | 0.2 | 24.6 |
| 90,000 | 1,400 | 3.0 | 0.2 | 15.6 |
| 100,000 | 1,485 | 3.0 | 0.2 | 14.4 |

- **Time does not grow with the session.** The cost follows what the modules hold (the third line is Lean's own lemmas on arrays and machine words). The set stays at 0.1-0.3 ms, where making it anew cost 2.9 ms at 46,000 slots (fact 3). On average 23 ms a step.
- **Memory** is 15 kB a constant, the module files read so far included. A straight line gives E 12 GB for 800,000 constants. Mathlib's later constants are larger than these, so the design keeps E 20 GB as its upper figure. That is below the 28 GB at which the tree of copies would come first. *These 100,000 constants are Lean's own library and the start of what Mathlib rests on, not Mathlib's body: this is the weakest point of the estimate.*
- **Hours for the library once:** a straight line gives E 5 h; at the 73 ms a constant of the export run (fact 8), E 16 h. The table of hours keeps E 15-25.
- **The jumps of memory.** The largest at one constant was 134 MB, at constant 61,833; before it 33 and 67 MB, each a power of two. The cause (M: every heap request above 30 MB traced to its caller, up to the 67 MB one; the 134 MB one is the next doubling, by its size): `lf-pool-grow`
  (src/kernel/environment.fs), the pool in which the environment keeps each slot's dependencies or recorded lookups. When it is full, a block twice as large is made and wholly written, and the old block stays until the environment is freed, since a parallel check might still read it. It is not one heavy check: the same constant checked with its own module only
  shows no such jump. The review's 240 MB were not run again; one or two such doublings explain them (E). For the whole library this is E 1-2 GB at one constant, and as much again in old blocks. A session has no parallel checks, so the old block can be freed at once: built on tr-lib1 after its review (`lf-pool-alone`, 5 lines, kernel; ADR 0012 Amendment 3). A doubling after a copy was made is paid again in that copy: D8 already asks for the room beforehand, and this pool
  belongs to its list. The other tables (the expressions' records, their hash table) double too, 33 MB at most so far, and free the old block.

**After the review's fixes** (M, 2026-12-22, one run each, one after the other, `gforth-fast`, load 27 to 37, `--constants 26000`): tr-lib1 at 3d4348ed beside its former head b1cc2b61.

| | Former head | With the fixes |
|---|---|---|
| Accepted, refused, modules, in two modules | 26,000, 0, 180, 39 | the same |
| Not proved | 1, no name | 1, `sorryAx` |
| Left out, not checked | not said | 356 unsafe or partial |
| Memory at 10,000 / 20,000 / 26,000, MB | 133 / 314 / 491 | 128 / 289 / 467 |
| Largest memory of the process, MB | 480 | 456 |
| Kernel's check, ms a step (the three lines) | 2.6 / 12.6 / 37.2 | 2.9 / 12.5 / 35.4 |
| Processor time; by the clock | 441 s; 7 min 50 s | 432 s; 7 min 50 s |

The two times differ by no more than such runs may under this load. The memory is less as a pool's old blocks are freed. A script on pinned Lean that reads the same files in the same order also finds 26,000 safe constants and 356 others in the first 180 modules; the 26,000th is the last of its module, so the report's "0 constants of the modules read" not checked is right.

**Where the 23 ms go** (M, 55,000 samples over the first 45,000 constants). Putting values in for bound variables 31% (beta steps 17, type inference 14); **putting universe levels into a constant's type or value 19%** (recursor rules 9, types 5, unfolding 4); writing, feeding and the set 14%; the rest is spread over inference, conversion and their caches.
The largest part is needed: it is the reduction itself. Much of the second is not: of 642,750 such substitutions for recursor rules and unfolding in the first 26,000 constants, 95.5% had been made before with the same term and the same levels, 71% in the same step (M; calls, not weighted by their size). *Proposal, not built:* a table from (term, levels) to the
result, in `lf-mixed-level-substitute`, first for one step, then for the session if the results may stay in its store. It changes no conversion rule; the fuel charged and the derivation log must stay as they are, so the table keeps the fuel of the first time. It can save at most 18% of a check, E 10-15%, for E 60 lines. Lean keeps such a table for
unfolding only, within one declaration (`m_unfold`, type_checker.cpp 574), and we have that one.

## Decision

- **D1 One run, one library process.** It loads the seeds, reads module files with our own reader (`mp-read`), and checks constants with
  the kernel's session. No code of a file or of a module runs in it. For each file it makes two copies, one after the other:
  - the *elaborating copy* runs Lean's code on the file, with the first check of ADR 0024 in a session and context of its own. It then hands over its *units* (D14);
  - the *checking copy* is made from the library process after the elaborating copy has ended. It reads the units as untrusted input, does the second check, compares with Lean's built module (D15), and alone gives the record.
- **D2 The library's constants are session slots, not the base.** The base stays small (Eq and the quotient). The checking copy goes on in the library's
  session, and each declaration is checked over a set that `kss-set` admits under rules (i)-(iv), as today. No rule of the kernel changes.
- **D3 The invariant: *a library slot is in a file's set only if, for it and for every other library or base slot in that set, the very object the slot was made from is one of the
  constants that the modules among this file's imports have for the slot's name, and all of those are one theorem by ADR 0024 R7 or there is only one.*** Compared by address: all module files are read once, by the library process, and all copies have the same addresses. Equal name, hash or type is not
  enough. It is asked for each slot of D4's walk, each member of a block (each gets its owner; today a block's slots have none) and the base's five constants. A slot that fails is not known, nor is any slot that rests on it (D5); if one of the
  base's fails, the file gets no library slot at all. If two of them differ, none is known. "This file's imports" are those of the source's header (D14), not what the elaborating copy says.
  **The file's own names:** no unit may declare a name that any module among the file's imports has, except the equal theorem of ADR 0024 R7. The checking copy asks it over *all* those modules, by D6's
  names, before the first check. Else a file could hand over its own `def X := 2` beside the library's `X := 1` and be accepted with a theorem about "X"; in Lean's process Lean refuses that, in the checking copy nothing else does.
- **D4 Which library slots a file sees.** Only those its declarations reach: the slots of the constants they name, and, from each slot, every slot
  that one of its recorded lookups answered with (dependencies are not enough, as lookups made aside record none). The walk is made once for all the file's declarations and gives a list; then one set is made, then the missing constants are
  checked, then the file's own. Each declaration's set is made from that list and never by asking all 800,000 slots.
- **D5 In doubt, check.** A constant that is not known is checked in the checking copy. If a set with library slots is not
  admitted, the file is checked from the start in a new session without any: slower, the same as today, and counted.
- **D6 Names in the library process** go by module: a name in a constant of module M is looked up among the modules that M reaches (a table of bits, E 17 MB), never in one
  index of everything. The first constant of a name gets the slot. A second one, a *twin* (an equal theorem with another proof) or a different constant, is "not in the library", and so is what rests on it; it is not "refused". By D3 the
  first twin serves every file that imports its module, also one that imports the other too; a file that imports only the other finds it unknown and checks its own. The checking copy looks names up in the same way (D5), never in one index. In the first 100,000 constants 171 theorems have a twin (M); how many constants rest on one is counted at the start of slice 2, and if it is more than a few per cent, twins get slots of their own.
- **D7 Order.** The files run in import order. Before a file is copied off, the library process has checked what the file's own built module
  reaches, read only to plan: if it is missing or wrong, that costs time and nothing else.
- **D8 Before each copy** one word tests, and the run stops if one fails: no step, set or lookup is half done and every slot is final; no other thread
  exists; no task is queued and no output waits; every table has room for a file (the tables are sized for the whole library at the start, so that no copy doubles one). The library process sets dumpable 0 (fact 10) before anything else; where that fails, `elab --all` does not start. Each copy, before any code of the file: closes what is not its own (results file, other channels), opens the
  seed files anew, sets dumpable 1, raises its own `oom_score_adj`, so that the system's memory killer never takes the library process first, sets 0 again and reads it back, and sets its limits: memory (its size when copied plus the allowance, as the shared pages count), processor time (the hard limit
  above the soft one, as Gforth may catch the soft one's signal) and time by the clock, as a file that sleeps uses no processor time. Gforth has `getrlimit` but not `setrlimit`: the copy calls the system's `prlimit` and reads the limits back.
  So a file that takes too long is ended by the system, and no process number is ever used for a `kill`.
- **D9 The channels.** Plain pipes. The library process makes a new pipe just before each copy; the copy closes the reading end, the library process the writing end, and no copy inherits another's: a waiting copy closes all of them. So
  the end of a pipe is seen as soon as its one writer is gone, however it died. (Channels made beforehand would be held open by the waiting copy, and the reader would wait for ever: M, second look.) Each message has one form: a mark, the run's number, the file,
  the copy's serial number, the length, the contents, their count and an end mark, once, and then the end of the pipe. Anything else (none, cut, two, another run's, file's or number's, too long) means "died", never accepted. The checking copy's record is sent last. The
  library process keeps the records in memory and writes the final report after the last file's code has ended. The results file on disk only shows progress: a file's code can write to it. `--resume` believes that file, so it is for development, and `--final` refuses it.
  *What a copy still shares with the process that made it* (added 2026-12-23, after the re-check of stage A). The rule: a copy holds no descriptor that the library process reads or acts on, but the writing end of its own message, which is checked.

  | Descriptor | In the copy, before the file's code runs | Why harmless |
  |---|---|---|
  | 0, standard input | empty (`/dev/null`) *(changed 2026-12-28; before, the same as the library process's)* | not there. (`bin/leanforth` gives its own process an empty one already; so this holds for whoever starts `src/load/elab.fs` in another way.) |
  | 1 and 2 | replaced by the copy's own pipe | the library process shows that text; it takes no decision from it |
  | 3 and 4, Gforth's event pipe (`epiper`, `epipew` of its unix/pthread.fs; what is read from it is *executed*) | the numbers of a new pipe, made in the first words after the fork (`events-anew`, process.fs); a copy that cannot make it ends | nobody but the copy has it. Until this change the pipe was shared: the library process called Gforth's `ms`, which reads it, when the system refused it a process (elab-all.fs); it now waits by `poll` on nothing |
  | the message's pipe | the writing end alone | the hand-over: read as D9 says |
  | the other copies' pipes, the list, the results file, the seeds | closed | not there |
  | what the caller of `bin/leanforth` had open | closed *(changed 2026-12-28; before, as it was)* | not there. A copy asks the system which descriptors it has (`fds-open`) and closes all but 0 to 2, its message's pipe and Gforth's event pipe; one that gets no answer ends. A run without copies (`--no-kept` with one file) closes the same at its start, but for a descriptor that the command line names, `/dev/fd/N` |

  The numbers of the library process's own descriptors are out of reach through `/proc/PID/fd` (fact 10; not for the superuser, whom dumpable 0 does not stop: do not run files of others as root).
- **D10 Nothing read is let go.** `mp-free` and Lean's `CompactedRegion.free` do nothing for a region of the library process, in every process: an address would else come to mean another object. The bytes of a module are read once, by the
  library process, before the first file's code runs, and hashed in memory as they are read; nothing is read from the disk again, so a file's code cannot change what a later file rests on. (Changed on building; the first text hashed all files before
  the run and compared later.) A module file *made* during the run, by a later slice that builds LeanForth's own, can only be read and hashed when it is made: what an earlier file's code could do to it is that slice's to answer.
- **D11 Growing a set.** The kernel gets one word, `kss-set-grow ( set first n -- set' outcome )`: the set with the slots of the last step added. It refuses
  unless `first` is at or above the length the old set covers: only then does the argument of ADR 0012 Amendment 3 let it ask rules (i)-(iv) of the new slots alone. The old number is retired. It makes fact 3's cost constant for the library process; a file's sets do not use it.
- **D12 A waiting copy.** At intervals the library process makes a copy that goes on in its place, and waits. If that one dies (a check that throws, no memory), the waiting one goes on from its state, marks the constant that was being checked "limit", and runs again the files whose records it
  does not have.
  Before each check the library process sends the constant's number to the waiting copy, which reads it at once, so that it knows which one. When a new waiting copy stands, one byte tells the old one to end. A signal that Gforth turns into a throw ends the library process; it is never one check's result.
- **D13 No stored results.** Nothing written by an earlier process is read. A stored form is a later slice, for development only, and
  needs its own amendment (see "The two ways").
- **D14 What is handed over.** The library process reads the source file once, before the first copy, and both copies use those bytes: the file's code can change its source on disk. Lean's header parser runs in the checking copy, not in the library process. The elaborating copy sends one message in D9's form:
  the declarations in their order as export lines (`bx-cinfo`), for each imported name the address of the object it meant, Lean's error messages, the refusals of the first check, and the end audit (constants put into Lean's map without our kernel). The library process holds it, at most 256 MB (E; a longer one is "limit"), and
  the checking copy finds it in its memory. A message without its end is "died": a copy that stops half way never leaves a shorter file that is accepted. Errors, refusals and the audit are *what the file's process says*. Nothing is accepted that the checking copy's kernel refused, whatever is
  said; but a file whose code leaves a refusal or a line of the audit out of the message gets a better *status* than it deserves (corrected 2026-12-23: this text said "worse, never better"). So the report says "as the file's code handed them over" of every file that was not compared with Lean's built module.
  Since the review of stage A (2026-12-23) the message names each import that the finished file has otherwise than its module, however the file's declarations reach it; what rests on one is refused as by `elab FILE.lean`.
  Since the join with ADR 0024's rule R9 (2026-12-23) the message also has the names that the public part of the file's module shows otherwise than they were checked, and nothing is
  handed over when the file's code changed what its header says of `module`: the elaborating copy asks both, as only it can call Lean's `mkModuleData` on the finished environment.
- **D15 Comparing without objects.** `compare-with` and `same-theorem?` compare Lean's objects; the checking copy has export lines. The session's stage gives equal expressions one number, binder names included. So the built module's constant is written with `bx-cinfo` into the same stage, the numbers of type, value and the other
  fields are compared, and the stage is taken back; a twin's type the same way. Comparing the lines as text does not work: they are numbered by pointer, and a module file shares more than a fresh file. Metadata and a `let`'s nondep mark are not in the lines and are not compared here; `--compare` in the elaborating copy still does it, as that copy's word.
  E 110 lines, and 2.5 ms a declaration. Not tried: slice 2 begins with it.
  The built module is optional: a file whose module nobody has built is checked in the same way, and its record says that there was nothing to compare with. No verdict on a declaration rests on the comparison.
- **D17 The hand-over is behind two words** (wish of the design of LeanForth's own build, 2026-12-22), one that writes the elaborating copy's message and one that reads it; no other code knows its form, so that a module file could take its place. What
  is read is believed no more than before: every declaration goes through this kernel, and every name through D3.
- **D16 The conservative way stays** (the owner, 2026-12-22: "we should have the option of forcing the more conservative approach too"). `elab --all LIST --separate` checks
  every file from nothing: one process of its own for each file, started anew, which loads the seeds, reads the module files, checks every constant the file rests on and gives the verdict, exactly as `elab FILE.lean` typed by hand. It makes no
  copies, and nothing one file's process learned reaches another's. A plain `elab FILE.lean` always works this way. Both ways must give the same verdict, axioms (B-k) and
  constants for each file; a test and slice 2's evidence compare them. The switch is part of the finished product, not a development aid. The report of each run names its way: `with-file` (separate) or `in-this-run`.
  What the separate way does not give: a file's code runs in the process that gives its verdict, as with `elab FILE.lean` today (fact 10); it shares nothing, but it is not the stronger guard against a hostile file.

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
| | other contents when it is read | D10: every module is read before the first file's code runs |
| | a well-formed other library | nothing: it is accepted for what it says, as today. `--compare` and the printed hashes show it |
| a stored file | a forged verdict or result | none is read (D13); `--final` refuses `--resume` (D9) |
| the file being elaborated | a constant of an import's name with other contents, put into Lean's environment | the units say which object was meant: another address than D3's is refused (ADR 0024 R5) |
| | to rest on Lean's own copy of its theorem | D3: that module is not among the file's imports |
| | to declare a name that an import has, with other contents | D3, the file's own names |
| | a printed report, a forged record, an early exit, a kill half way | D9: its process has only the pipe of its own units; dumpable 0 closes the others to `/proc` |
| | to write into memory, by unsafe code or `/proc` | only its own process, which gives no verdict |
| | to hand over other declarations than the file has | the comparison with Lean's built module, in the checking copy. Without a built module the report says "as the file's code handed them over" |
| | to change our source, the seeds or the launcher on disk | they are loaded before, the seeds' texts into memory, and no file of ours is open while a file's code runs. The next run is not protected, as today: the run compares their hashes at its end and says so |

**What a hostile file can still do.** Machine code made by unsafe memory writes can send signals to any process of the same user, change another process's limits, write any file of the user (our source, the seeds, Gforth, the shell's start files) and leave a process behind. Signals and limits only stop
a run (D12). The files on disk cannot be defended from the same user. Pinned Lean has the same exposure. So `elab` guards against mistakes, in the file, in Lean's code and in ours, and against much of what a file can do on purpose, but not all. The advice, in the documentation: a file you do not trust is built and
checked in a separate account or a container. We build no container of our own.

### What is trusted

As today: the kernel, the reader of its records, and "which constant a name means" (src/bridge/recheck.fs, session.fs). New, E 290 lines:

- `kss-set-grow` (kernel, E 25). A fault could admit two slots of one name, as the first version of the sets did (ADR 0012 Amendment 3, B1).
- D3's comparison and the file's own names, D6's names by module, the owners by address (bridge, E 85); D15's comparison (E 110), on which "equals Lean's module" rests, not "accepted". A fault in the walk is caught by rule (iv); one here is not.
- D8, D9, D12 and D14's reader (E 70, the `prctl` word included), and the operating system: an exact copy, separate memory, dumpable 0.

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
- The *first* check answers Lean's code over the exported view, where a theorem is an axiom. It runs in the elaborating copy, which checks the imported constants that it needs itself. Slice 3 would have had the library process check them; it was built, measured and left out ("Slice 3: built, measured, left out").
  No verdict rests on it.
  (2026-12-26, proposed with the last amendment of [ADR 0024](0024-two-checks-of-a-module-file.md)) That copy alone holds *assumed* imports; the library process and the checking copies never assume one, so none reaches another file.
- *Constants of a file elaborated earlier in the run:* later files import Lean's built module file, not ours. The checking copy compares the file's constants with
  that module, and the run's summary says "what later files imported was Lean's file; it equals ours for N of M files".

### Failure

| Case | What happens |
|---|---|
| a library constant is refused, not supported, or out of fuel | remembered with its reason. A file that needs it is refused naming it, as today; other files go on. Not tried again: the same check with the same fuel ends the same way |
| a library check throws, or memory is full in it | D12: the waiting copy goes on and marks the constant "limit" |
| memory is full, or the time is over, in a copy | that file: "limit". The library process is not touched |
| the library does not fit | *a tree of copies*: the process with the common part makes a copy for each branch of Mathlib, which checks that branch's constants, serves its files and ends. Same words, no new trust |
| a module file changes during the run | not seen: it was read before (D10) |
| `fork` is refused | tried again after a pause (scripts/start-limit.sh's rule), then the run stops |
| Gforth without the prebuilt `fork`, or a system without `/proc` | `elab --all` says so and runs one process a file, as today |

Ended copies: an ended child counts against the process limit until it is collected. (Changed on building: the design had `trap '' CHLD` in the launcher, as Gforth has no `waitpid` without a C compiler. `src/lib/process.fs` makes the system's calls itself,
`wait4` among them, and so also learns by what each copy ended, which `trap` would hide.) Each process has one thread, so `ulimit -u 1200` is no limit here.

**Lean's code compiled before the copies** (added on building, 2026-12-22). A body of Lean's code is compiled when it is first called, so each copy would compile the same ones again. From 12 files on the library process
compiles all of them once (`load-all`). M, `Mathlib/Order/MinMax.lean` and `Mathlib/Order/Nat.lean`, processor time, load 34 to 39: 24 s more in the library process (14.9 to 38.9), 2.9 and 1.7 s less in the elaborating copies
(13.6 to 10.8, 6.5 to 4.8), nothing in the checking ones. So it pays from about 11 files, and saves E 5 h over Mathlib. It costs memory: the process had 3.3 GB in place of 1.6. **This is 1.7 GB more than the 1 GB counted above
with the seeds**, so for the whole library E 22 GB in place of 20, still under the 28 GB limit named above; the copies share it.

**A long run and a restart of the machine.** `--final` refuses `--resume`, so a restart loses the run. The way out needs no code: several final runs over separate parts of the list, each with its own complete report; the sum names the runs.

### What the review changed

| Finding | Taken as |
|---|---|
| 1 only the first layer of constants compared (critical) | D3, D6, the section on the attack |
| 2 a file can forge its record | D1, D9. A pipe can be forged from *another* file's process too: dumpable 0 closes that; the results file proves nothing |
| 3 verdict tables beside a file's code | D1's two copies; D10; "that risk gets smaller" is gone |
| 4 memory | slice 1 measures it; the tree of copies as the way out |
| 5 the memory killer | D8. By `prlimit`, as Gforth has no `setrlimit` |
| 6 a check that throws | D12 |
| 7 where a set may grow, and a file's sets | D11's condition, D4's list |
| 8 twins | D6; counted before slice 2, which now holds what was slice 3 |
| 9 copies while a table grows | D8 |
| 10 write protection needs its own memory | left out: a file's code gets past it by `/proc/self/mem` (fact 10), and with two copies nothing rests on it |
| 11 text | D1, D7, D10, the failure table |

The second look, on that text:

| Point | Taken as |
|---|---|
| A a file's own name that an import has; D3 and D6 differ on twins | D3, D6 |
| B the units have no channel, no end, no reader for half of it | D14, D15 |
| C `prctl` instead of sockets and the `ptrace_scope` refusal | fact 10, D8, D9; tried from Gforth |
| D the waiting copy holds channels made beforehand; a time limit by the clock; parts of a final run | D8, D9, D12, "Failure" |

## Stage B as designed for building (2026-12-24)

It settles what the review of stage A left open (loops over all slots, an index from a name to all its modules, a session that lives on, what "not in the library" means).
Where it departs from D3 to D7 and D12, this section holds. No kernel rule changes; `kss-set-grow` (D11) is the only kernel word, built in slice 1.

- **B-a The rule for a file, the simplest that can be trusted.** *Only a report of status 0 (or 7: accepted, but not as Lean's module) is ever given over the library's slots.* If anything else comes out of such a check - a refusal of any kind,
  a set not admitted, a name with two meanings, a module that could not be used, an end without a whole message - that report is thrown away, and the library process makes a new checking copy that first closes the library's session and then
  works as today, from nothing (`again`, counted, with the reason in the record). (Status 6 of `--strict-axioms`, something NOT PROVED, is not among the two, so such a file is checked twice, all its imports included: right, and dear for a file that reaches 13,000.) So every refusal is worded and judged as by `--separate`, nothing has to be undone inside a process, and a mistake that refuses too much costs time only.
  A copy ended by its limits is not tried again: today's way takes longer.
- **B-b What is checked beforehand: what the list's files reach, not all they import.** (A file imports E 300,000 constants and reaches 13,500; for ten files all of them would cost more than today.) Before the checking copy of a file is made, the
  library process goes through the file's own built module, when LEAN_PATH has one (it was read with the others before any file's code ran), and checks every constant that its declarations use, each with what it needs,
  if it has no slot yet. This is D7's plan: a missing or wrong built module costs time and nothing else. A file without one is checked over what the library happens to have, the rest with it.
- **B-c One index, and a view of it** (`module-view.fs`). `mp-index-all` indexes all modules read once; a name in several modules keeps all its places (`mp-more`).
  `mp-view ( imports -- flag )` walks the imports depth first, in the order in which `mp-read` reads, and gives each module it meets its rank: the number it would have had. From then on `mp-find`, `mp-home`, `mp-find-in` and the names of modules answer for these alone, of two equal theorems with the one of the
  higher rank, and the clash hook runs for each name whose visible constants are not one theorem (ADR 0024 R7; which names have two such constants anywhere is judged once, when all is indexed). The view is what `mp-read` of the same imports, alone, would have given; so `recheck.fs` and `units-check.fs` keep their words.
  A module can be in no view, nor can one that reaches it, when it could not be read or indexed, when a part disagrees with its private one, or when what its exported part shows of one of its constants is not that constant (R6, judged once a module, not once a file): then `false`, and B-a.
- **B-d The library's own steps.** Same words as `check --olean --session`: `library-step` over `library-set`, grown. The find hook answers from the view of the file being planned, and refuses a constant that its module's exported part shows otherwise (R6, once a constant).
  A name has one library slot, the first that was accepted. Another object of the name, unless it is equal by `one-constant?` (as in a session today), is refused there, and so is what rests on it: that is "not in the library", a mark on objects, no verdict, told to nobody.
  So are constants the kernel refused, did not support or found too costly: a file that needs one checks it itself, and gives today's answer. (D's "not tried again" is dropped: it saves time only for a library with refused constants, and Mathlib has very few: "The run of all files".)
- **B-e The checking copy goes on in the library's session.** `ks-go-on` keeps the kernel's session, its slots and their owners, and begins anew what belongs to one closure: the marks of objects met, constants by name, last sets, the first slot of its own.
  *Which library slots it takes* (`taken.fs`), by whole steps (a declaration or a block). A step may be taken only when each of its slots was made from **the very object that `handed-real` gives this file for its name** - the question that a name in the file's own declarations is asked too: what the view has, the exported part, and what the
  file's process said it has otherwise - or from a theorem equal to that object in all, *its proof too* (`one-declared?`), and when every step that a dependency or a recorded lookup of any of them leads to may be taken. The base (`Eq`, the quotient) is one step, asked first: if it fails, B-a.
  *Twins.* Lean makes `f.eq_1`, `f.congr_simp` and the like in each module that needs them. In all of Mathlib (10,976 modules, 797,294 names; M 2026-12-24) 1,017 theorems stand in a further module: 988 with the very same proof, 29 with another (`eq_def`, `induct_unfolding`), and no name has two different constants.
  One slot serves the 988: the kernel would be given the same declaration, and all that it used is asked of this file in the same way, so its check is that of the file's object. A theorem with *another* proof is not served, as nobody checked that proof and it can rest on other axioms: a file whose imports find that one checks it, and what rests on it, itself.
  Before this rule 625 of the 51,919 imported constants of the ten files of the measurement (1.2 %, all in one file, which had 5 % of its own) were checked again; since, none. (Of the first 60,000 slots 12 % rest on one of the 1,017, so without it the cost would have grown.) Slots of their own for twins (D6) would need a set for each file's plan, for 29 names: not built.
  The answer for a step is kept, so each is asked once a file. Nothing here trusts how the library looked a name up.
- **B-f Two passes over the needs, one set.** First pass: the closure (closure.fs) runs over the names the units use, with an emit hook that writes nothing; a constant whose library step may be taken is taken with all it rests on and not gone into, any other is gone into as today.
  Then the list of steps taken is complete, in slot order, and one set is made of it (rules (i) to (iv); not admitted: B-a). Second pass: the same closure with the real emit hook checks what is missing, over that set grown by each step. Then the file's declarations.
  A list that is too short is caught by rule (iv) or by the kernel's "unknown constant"; one that holds a wrong slot is caught by nothing else than B-e, which gets the most faults.
- **B-g Loops.** Everything that ran over all slots runs over the *file's slots*: the base, the steps taken, and the slots from the first of its own (`ks-slots-each`): picking a set, settling, `library#`, the twin's marks. Still over all slots, and small so far: the marks that `imported#` clears for each declaration, and closing the library's session in a copy that needs none.
- **B-h Copies while the library works.** After each step the kernel's session is at rest, and there (`ks-after!`) the library process looks after its copies without waiting (`copies-now`): takes ended ones, starts the next. `?at-rest` asks for a session that is closed or ready.
  A copy's clock ends with its work: the wait until its message is read is the library's time, not the file's. The elaborating copy closes the library's session before it does anything else, so no slot of it can reach the first check. At most `2 x jobs` files are on their way, as each holds its message in memory.
- **B-i A check that throws** spends the kernel's context for good (found by the review: `lf-env-worker` is never made again in a process). So the library process makes no further check, and no copy of it could; what has no report by then is checked file by file as `--separate` does, by processes of their own, and each line's `way`
  says so, the last line `libraryFault`. The waiting copy of D12 would save this, and is not built: no throw has been seen in the library's constants.
  So does **any other throw of the plan** (no memory for a view, the closure or a table; review M1): `library-plan` catches it, and the library counts as broken from then on. What the caller's own word throws between two steps (the system refuses a copy) is no fault of the library: it is thrown on, and ends the run as before; so is Ctrl-C (re-check, R3), also one that came in a check of the kernel, which notes its code and breaks the session. Files whose copy runs at that moment still get their report from it.
- **B-j The report.** The summary of a file has `importedCheckedBefore` beside `importedChecked`: how many of these the library process had checked. A file checked again has `checkedAgain`, the reason. The run's last line has `libraryConstants`, `libraryNotTaken` (refused, or two constants of one name), `filesCheckedAgain` and `libraryFault`.
  `importedChecked` counts every slot of the imports that the file was checked over: the steps taken, with what their constants name and what the kernel only looked up for them, the base's seven too; and those it checked itself. In the ten files below both ways count the same.
- **B-k Two proofs of one theorem: the environment's counts** (review M5; decided 2026-12-24). `finalizeImport` keeps the theorem read last, but the number of the module that had the name first (Environment.lean 2338-2345). Until now the second check went by that number, and a plain `elab FILE.lean` of a file without a `module` header by the object: two answers on axioms for one file. Now each goes by the object: `real-module`
  (`recheck.fs`) asks for the module that holds the very object that the file's environment has under the name, first the one named, then the one `mp-find` finds, then any that the file's imports reach; its private part gives the constant that is checked and whose axioms are reported. Nothing is accepted that was not before: each of the proofs is an import's and is checked before it is used. Lean's own `#print axioms` goes by the number and can differ ([BI-32](../project/BEYOND_LEAN.md#the-improvement-list), [ELAB.md](../user/ELAB.md#two-proofs-of-one-theorem)).
  **Where the view cannot know which proof Lean has, it is not asked** (re-check, R1). For a file with a `module` header Lean leaves out what is imported only privately further down (Environment.lean 2181), but a view ranks every module that the imports reach, so with a proof behind such an import the two ways named other axioms. So a file whose view has two modules with proofs of one theorem that rest on *different* axioms (`mp-two-proofs?`)
  is answered by a process of its own, whatever its header (`set-apart`; `checkedAgain` says why). Which theorems these are is found once a run, by a walk over all that such proofs rest on (`mp-proofs-compared`); a theorem of two proofs met on the way counts as an axiom, as it is judged for itself; so does a name of several constants that are not one theorem; a proof that cannot be followed counts as different. Each constant of a name is compared with every earlier one: another file of the list may bring in an unlike one first, and what a file is told may not depend on that (second re-check, R4). The axioms must be compared, not the proofs alone: in all of Mathlib 18 names have
  two proofs (`List.take.eq_def`, `Nat.factorial.eq_def`), which nearly every file reaches, and in all 18 the axioms are the same (pinned Lean, 2026-12-24); no name has two constants that are not one theorem, so the lists of such names are short and searched one by one, and the whole comparison takes 5 s of the 34 s that reading and indexing all of Mathlib take. The other repair, a view that ranks as Lean does for such a file, would save the second check, and has nothing to save in Mathlib.

**Measured, 2026-12-24** (gforth-fast, load 13 to 16 on 10 processors, `--jobs 1 --compare-all`): ten files of the Mathlib survey, one from each tenth of those that took under 700 s. Processor time 1,035 s against 1,229 s with `--separate`, largest process 4.4 GB against 3.9 GB; all 623 report lines the same. The library process took about 460 s of it, for
26,126 constants, which more files would share; a file's second copy took 0.1 to 7 s in eight files, 15 and 45 s in two (its own declarations). In that copy, taking the slots costs 0.1 to 2.8 s, and closing the library in the first copy 0.1 s. What of this grew with the library is gone or small since (below, "The run of all files").
Memory of one session over Mathlib's first constants (nothing refused, no throw): 129 MB at 10,000, 692 at 50,000, 1,159 at 100,000, 1,359 at 120,000, 1,280 at 140,000 (then ended): no worse than a straight line, so E at most 9.5 GB at 800,000; all module files read are 7.3 GB more (M). The waiting copy (D12) is not built: no check threw.

**Measured on 100 files, 2026-12-24** (90a624ed8, gforth-fast, `--jobs 2 --compare-all`, load 2.5 to 3.5 on 10 processors, a few small runs beside it):
the set `size` of `tests/elab/mathlib-sample.txt`, the same 100 files as the survey of 2026-12-22. All 100 have status 0; 7,064 constants are equal to those of
Lean's module files, none differs. 7,794 processor seconds in all: 4,166 for the library (113,174 constants checked once, each kind of reading included) and
3,627 for the files, so 36 s a file, where the survey took 320 s a file with every import checked again. 72 minutes by the clock, 9.9 GB at most (estimated from
the processes' own pages). No file was checked again. If the other files are like these and the library's cost grows with its constants (about 800,000), all
8,423 files take about 85 + 8 = 93 processor hours (E), against about 750 before.

### The run of all files (designed 2026-12-24, read once by an independent agent; branch tr-all)

**What a file pays for the size of the library.** Three costs grew with it and are gone: the kernel's table of every slot's axioms, made again in each copy (3.5 µs a slot, 0.39 s at 111,000), is not used by `elab` any more: a
declaration's axioms are those met on one walk of the slots it reaches, and must agree with the bits that the kernel itself recorded, or there is no report; marks for each declaration have a pass number in place of a clearing
(`src/lib/marks.fs`); the first copy forgets the library without counting its objects down (`library-left`, 12 ms in place of 0.27 s; nothing of it can be found or used). Left, by the size of the library (M at 203,000 slots, 10.1 GB): 13 ms for all passes over the slots, 37 ms for `library-left`,
and 0.30 s to make and end each of the two copies (0.22 s at 8.1 GB: it goes by the memory in use), 0.11 s of which stops the library's process. E at all of Mathlib, 14 GB: 0.15 s and 0.85 s, so **about 1 s a file**, 2.3 h in all. What goes by the file's own needs is as before: 0.03 to 0.1 ms for each slot it takes
(M: 34 ms for 939, 1.8 s for 18,973, nearly all of it the kernel's rule (iv)).

**How much there is.** 8,625 source files, each with a module file; 8,423 have a declaration by their text, but some of the others make constants too, so a run of all takes them all. Mathlib's modules have 584,000 constants of their own and rest on 623,468 in all, Lean's included (counted in the
module files by pinned Lean, unsafe ones left out). The library's process: E 13 to 14 GB (10.1 GB at 203,000 slots, 7.3 of them the module files, which reading does not write to).

**Side by side.** A copy's own pages: 0.6 GB in the middle and 1.3 GB at most among 72 checking copies of Physlib's files (M; `ownMB` now tells it of each file), so 14 + 8 x 1.3 = 25 GB: **8 copies fit** in 34 GB. `--free MB` begins no copy beside others while the machine has less left; those that run go on. (The first design ended the
whole run then, and with it hours of the library. The system, if it comes to that, ends a copy first: they have the higher score.) A copy that signal 9 ends is told as a failure of the machine and run again; until now it counted as over its own limit.

**The order: each file after those that it imports.** Then the library grows with the files. M: the first 2,192 modules in that order need 116,798 slots and 2,237 s; 100 files spread over Mathlib needed 113,174 and 4,166 s before the last of them could end. So the copies do not wait for the library, and a run that stops
early has checked little that its files did not need.

**Hours** (E). Files: 84 processor hours by the 100 files, and 2.3 for the copies. But the 10 processors are 5 cores with two threads each, and with 8 at work a second of processor time does less (1.34 times as many are needed, COMMAND_LINE.md): 115 and the library 11. By the clock **16 hours with 8 copies**, pinned Lean's own answers
(11 to 14 processor hours, once, kept) apart. The library's 11 are uncertain, and more so than the reading of this text supposed: its first 215,000 constants took 2.8 hours, 47 ms each, but the last 5,000 of them 0.27 s each (category theory); the measurement has ended since: all 383,293 constants in 18,349 processor seconds, 5.1 hours in place of the 11, 12.6 GB. Weak, too, is the mean of the files: 5 of the 100 took a quarter of the time (95 % interval 34 to 56 s for what does not depend on the library, by the older survey). A file checked again with all its imports costs about 220 s: none of 100 was, which still allows 3 in 100, E 15 hours.

**What Mathlib has that is not taken into the library.** What the built modules of Mathlib and its packages use of their imports went once through the kernel (M, 2026-12-24: one process, 18,365 s by the clock, 12.6 GB resident, no fault of the library): 383,293 constants were accepted. Three theorems, `PresheafOfModules.freeObj._proof_2`, `Polynomial.iterate_derivative_derivative_mul_X` and `CategoryTheory.instIsIsoIndCoimageImageComparison`, run out of fuel: they need more than the 100,000,000 units of work that a check gets (188, 167 and 226 million, ADR 0014, which names others such). What rests on them is not in the library either. They are right, and accepted with more;
but a file that reached one stopped, in either way of the command, and each file or module that needed one tried it again, E 15 s a time. **Since 2026-12-25 the limit is 1,000,000,000, and all three are under it.** `Mathlib/CategoryTheory/Abelian/Indization.lean`, which has the third, then ended with status 0, its 5 constants equal to Lean's; `Polynomial/Derivative.lean` and `ModuleCat/Presheaf/Free.lean` end with status 0 too, 142 and 31 constants equal to Lean's (2026-12-25). A fourth, `List.foldl.eq_def`, is one of the 18 theorems with two proofs (`Init.Data.List.MinMaxOn` and `Init.Data.List.Perm`): the library has one of them, and what needs the other is checked for its file. Run on three files that import the one, the other and both, in two orders and alone: status 0 each, equal to Lean's, one constant checked by the file itself where the library had the other proof. Everything else that was refused is `unsafe`, and is needed by `unsafe` definitions alone.

**A stop in the middle** (power, memory, a limit) loses the files under way and the library: the next run checks again what the files that remain need, at most E 11 hours of one processor, beside which the copies go on. Results of files that are done are kept, each with what it depends on;
that a *constant* was checked is written nowhere and believed by no later run. Keeping it would need a trusted stored form ("Rejected alternatives", and the third way of the table below) and is the owner's decision; it is not proposed.
Results of a run that did not come to its end were read from a file that a surveyed file's own code could have written to: the report says beside the equal ones how many are such. The end itself is taken only from the run's output, a file without a name that every process writes at its end, and only when it is of all the files of the list and its status is the exit status of the run's process: what a file's code writes there stands before the run's own words. No sandbox is claimed: a process that a file's code left running outside the run's group can still write after them, and code that runs as the user can change any file of theirs, the survey's records as well. The survey measures files that are trusted not to; a file that may want to deceive is judged by `elab` alone, on it.

**The cut.** What the parts rest on, together, against 623,468 for one run: in two (algebra and the rest; analysis, topology, geometry, probability) 755,000, 21 % more; in four by subject 953,000, 53 % more (E 4 to 6 hours of the library); by the 32 top folders 2,148,000, 3.4 times as many, as small folders rest on nearly all that large ones do.
**Recommended: no cut by subject, but planned ends in the order of imports:** `--every --limit 3000`, then `--limit 6000 --resume`, then all. Each part ends by itself, so its results are confirmed, and fits a night; it pays the library again for what its files need (E 3 to 8 hours of one processor, beside the copies). One run without a cut is the shortest if the machine can be left alone for a day.

**The command** (from a checkout of its own: a change of LeanForth's code, or of Mathlib's commit, ends the run):
`python3 scripts/mathlib-survey.py --mathlib DIR --out DIR --seeds DIR --lean LEAN --gforth GFORTH --one-run --every --jobs 8 --free 5500 [--limit N] [--resume]`.
**Set `size` of Mathlib by it** (M, 2026-12-24, 381a7629a, `--jobs 4`): 100 of 100 files equal, each declaration's line as in the run of 90a624ed8; 8,069 processor seconds (library 4,161, files 39 each), 71 minutes, E 11.0 GB at most, the largest copy 1.0 GB of its own. In that spread order 4 copies are hardly quicker than 2 (72 minutes): they wait for the library.
**Physlib, tried with it** (M, 2026-12-24, 261e1ab4a, `--jobs 2`, set `size` of `tests/elab/physlib-sample.txt`, another run beside it): 99 of 100 files equal to Lean's, one stopped with status 2 (an `unsafe` instance over an imported `unsafe` one, not supported yet). 10,698 processor seconds: 3,779 for the library (90,374 constants), 69 a file;
89 minutes by the clock, E 10.3 GB at most. Of the 68 files that the survey with a process for each file had done, the 62 equal ones are equal again (3,199 s in place of 32,747, the library apart) and the 6 that had passed 1,800 s are now equal too.
**Files checked again for a told status 2** (review point J3): that one, of 212 files of Physlib and Mathlib (100, 12 and the 100 of set `size`), so under one in a hundred; its elaboration and both its checks took 11 s together. No shorter way is needed.

The report says how many of all files have a result, and that it is not a survey of all as long as one has none; it gives no interval and no estimate, as the first files in that order are no sample.

**What is trusted, new**, as built (lines of code without comments; the estimate was 140): the view (B-c, `module-view.fs`, 147), the taking of a step (B-e, `taken.fs`, 57), and `ks-go-on` with what serves them in `session.fs`, `units-check.fs` and `recheck.fs`; the done check of 2026-12-24 counts about 250 in all. Not trusted: the plan, the library's lookups, the closure's passes, `again`.

**Attacks, each a case with its right twin:** the section "The attack that the first text allowed" one and two steps deep, in a block, and in the base; the same reached by a lookup alone; an own `X := 2` beside the library's `X := 1`; two modules no file imports together, in both orders; a replaced import met only below a taken constant; an exported part that differs below one; a file that
imports a module that cannot be read. **Planted faults:** only the first step asked; dependencies alone; members of a block not asked; the base not asked; the view ignored in D3; a second visible constant ignored; line `v` ignored below; R6 not asked; status 1 or 2 given over the library; the library's session left open in the elaborating copy; a copy made in the middle of a step; the list from all library slots.

## Slice 3: built, measured, left out (2026-12-26)

The slice let a file's *first* check, too, go on over constants that the library process had checked: that process held them a second time, as files with a `module` header are shown them (a hidden proof is an axiom), and a file's first copy took from there what was the very same object. It was built and reviewed (Forth and trust), and it is right as far as it was tested: status, axioms and messages were equal in every comparison. It is not in the product, because it gains too little where it makes nobody wait. It stays unmerged on the branch **`tr-next3-fix`** (38e1854dd), whose copy of this record has the design, the attack table and all figures.

- *First order of the work:* that second form was made before a file's first copy began. It saved work, but files waited for it, and a short list took longer by the clock.
- *Second order:* nobody waits; the form is made only while the library process has nothing more urgent to do. Then it is seldom ready in time.

Measured (M, 2026-12-25 and 26, gforth-fast, other work beside; instructions of all processes; main is 191d3baf9; `--jobs 3`, the hundred files `--jobs 4`):

| Files of Mathlib in one run | main | first order | second order |
|---|---|---|---|
| seven of RingTheory: instructions | 5,180 G | 4,693 G (-9.4 %) | 5,182 G (0 %) |
| the same, seconds at a like load | 387 | 455 | 385 |
| 28 of Algebra/Polynomial: instructions | 5,204 G | 4,576 G (-12.1 %) | 5,007 G (-3.8 %) |
| those 28 twice in one list: instructions | 8,912 G | 7,427 G (-16.7 %) | 7,981 and 7,946 G (-10.4, -10.8 %) |
| 100 files: files whose first check took anything | - | - | 6 of 100 (10,684 constants; all 100 with status 0) |

A list that names each file once is what a user has, and there the second order gains under 4 %; a step that gains less than 10 % is not taken up. For the hundred files the run of main to compare with was stopped, so their saving in instructions is not known. What would change the answer: the second form made by a process of its own, beside the library process, at the cost of a second set of its memory. Not designed.

## The two ways, with costs

| For each file (mean of the trial: 13,500 constants) | Checked with the file (today) | Copy of the library process | Stored result |
|---|---|---|---|
| for each constant | 22 ms (M) | 0.1 ms: rule (iv) (M) | 2.8 ms: written and fed 2.5 (M), hashed 0.2 (E: 9.8 kB of records (M) at 60 MB/s), rule (iv) 0.1 |
| for each file | 301 s | E 3-4 s, the second copy included | E 38 s, and the seeds' 8 s |
| all 8,423 files | 704 h | E 7-10 h, and the library once: E 15-20 h | E 107 h |
| new trusted code | - | E 290 lines | E 250 lines: a reader, a fixed way of numbering a constant for its hash, publishing without a check |
| memory | 2.6-4.9 GB a process (M) | E 20 GB once, and E 1.5-2.5 GB a file | 2.6-4.9 GB a process |

A whole snapshot in each process (425 s, 9.5 GB) is out of the question. **So the copy comes first, and the full run does not need a stored result at all.** A stored result would help
only one who works on a few files on different days: for 10 files the library process first spends E 20-50 minutes. Decide after slice 2, with the measured time.

## Slices

| Slice | Command | Lines (tests) | New words; words that exist | Decides about the next |
|---|---|---|---|---|
| **1 The measurement** | `bin/leanforth check --olean MODULE --lean-path DIR --session` | 90 (250); built: see tr-lib1 | `kss-set-grow`, the library checked in one session, a line every 10,000 constants; `mp-read`, `cl-dump`, `kss-add`, the room of 2^28 | GB, milliseconds a step, throws and refusals over the first 100,000 constants, and the number of twins. More than 28 GB foreseen for the whole: the tree of copies first |
| **2 Copies, and checked once** | `bin/leanforth elab --all LIST --jobs 4 --results F`; with `--separate`, D16's way | 710 (1,050) | the two copies and their conditions, D15's comparison first, the units and their reader, the record, the walk and D3's comparison, names by module, the waiting copy; `bx-cinfo`, `ks-over!`, `lf-slot-look`, `json-write.fs`, `compare-with`, `mp-home` | the survey's 10 files, then 100: same verdicts and constants as one process each; seconds and GB a file; share of constants known. Below 90%: find out why first |
| **3 The first check too** (built, left out: see above) | the same command | 90 (150) | the exported view's session; `exported-pass`, `context-new` | built only if the first check's imported constants are still above 15% of the time |

Copies alone would save 2% and be built twice, so they come with "checked once". Each slice has its Forth review; 1 and 2 also the independent kernel review and the owner's summary.

**Tests, by class.** *Pass and fail:* the survey's files with and without `--all`, verdict, axioms, fuel of each declaration and constants equal. *Attacks:* each row of the
table above has a case, with a right twin that must be accepted. *Sets:* `tests/core/session-sets.fs` with every set also reached by growing. *Malformed:* a record cut at each
byte, with a wrong hash, twice. *State:* one file alone, first, last, and after a file that fails, dies, adds an axiom, or writes to its output. *Resources:* memory refused at each
request in the set word, the copy and the reader; `fork` refused; a time limit. *Comparison with Lean:* the 10 files, then 100.

**Planted faults:** those of the attack above; `kss-set-grow` without rule (i), without rule (iv), asking only the first member of a block, and adding a slot in the middle; the walk along
dependencies only; all library slots visible; each condition of D8 left out; a cut, a second or a foreign record read as accepted; the record sent by the elaborating copy; a region let go; a unit with an import's name let through; units without their end accepted; errors or the audit not handed over; a pipe's writing end kept by the waiting copy; dumpable left at 1; a throw at library constant k that is not marked; `--final` with `--resume`.

## Expected hours for all 8,423 files

Mean of the trial, processor seconds a file; hours = seconds x 8,423 / 3,600.

| | Seeds | Imports | Lean's code | 1st check: imported, own | 2nd check: imported, own | Rest | A file | Files, h | Library, h | **All, h** |
|---|---|---|---|---|---|---|---|---|---|---|
| today (M) | 7.8 | 16.4 | 21.4 | 19.3, 5.4 | 301.0, 6.6 | 0.3 | 378 | 885 | - | **885** |
| copies alone | 0 | 16.4 | 21.4 | 19.3, 5.4 | 301.0, 6.6 | 0.3 | 370 | 867 | - | **867** |
| slices 1-2 | 0 | E 11 | 21.4 | 19.3, 5.4 | E 3-7, 6.6 | 0.3 | 67-71 | 157-166 | E 15-25 | **E 175-195** |
| slice 3 (left out) | 0 | E 11 | 21.4 | E 2, 5.4 | E 3-7, 6.6 | 0.3 | 50-54 | 117-126 | E 20-30 | **E 140-155** |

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

## Amendment (2026-12-27): the first process takes over written module files

Approval status: proposed 2026-12-27, **accepted** with the merge of 2026-12-28 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Kept proofs, module files, the converter and faster runs merged (2026-12-28)"); gate: none of its own, since no check accepts or refuses anything else by it.

With `elab --all LIST -o DIR` ([ELAB.md](../user/ELAB.md#writing-the-module-file)) the copy that runs a file's code also writes the parts of its module file, under names of this run (`NAME.N.partial`),
and ends. The first process, which runs no file's code, puts them into place or deletes them when the file's verdict is there.
So for the first time it handles files that hostile code may have made or changed. What holds:

- It never uses what they hold. It asks for their length and reads the first byte, only to know that each is a file that can be read; then it renames or deletes it. Nothing in them can reach a verdict or another file's check, and the report has only their names and lengths.
- It places only a set of names that Lean writes: `.olean` alone, the first three, or all five, as many as the partials' names say, none empty.
- A file's status is settled before its parts are touched. Placing can make a status worse (3, 4 or 5), never better.
- No verdict of the run rests on them: every import comes from `--lean-path`, and `DIR`, or a file's own folder below it, may not be one of those folders or lie in one. Whoever imports such a file later has it checked again.
- What stays possible, as with everything a file's code can reach with the user's rights: it can replace its own parts or another file's before they are placed. They are then other data than Lean wrote, and prove nothing in LeanForth.
  Pinned Lean believes them, as it does every module file; ELAB.md says so to the user.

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

The answers of 2026-12-22: **1 yes**, a verdict may rest on library constants that the same run checked earlier, and the report says so; **2 yes**, no stored checks from an earlier day for now. The owner added D16. Question 3 stays open until slice 2's 100 files.

1. **May a file's verdict rest on library constants that the same run checked before the file, in the process it was copied from?** Recommendation: yes. The same kernel, the
   same run, the same files; the report says it. You see the evidence of slice 2 before it merges.
2. **Shall we leave out stored checks from an earlier day for now?** Recommendation: yes. The full run does not need them. If slice 2 shows that waiting for the library slows
   development, they come later, labelled in every line, and `--final` refuses them.
3. **May the full run have the machine to itself for about two days?** Recommendation: yes, but decide after slice 2's 100 files, when the hours are measured.

## How the numbers were measured

`gforth-fast` 1.0, tr-s2 at 36912551, a copy of its source outside the repository with clock reads around the set, the lines and the check of each step, a
second `kss-set` over all library slots with nothing to grow from, and a `fork()` after the second check, whose memory is read from `/proc/PID/smaps_rollup`. Processor time; the machine had a load
of 15 to 23. One run a file, three files; `PosLog` with the larger room of fact 6. The copies were made at the end of a whole `elab`, not in a process that only holds a library: the memory of an import in a copy is not measured.

## Amendment (2026-12-27): a copy is closed to others from its first moment

Approval status: proposed 2026-12-27, **accepted** with the merge of 2026-12-28 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Kept proofs, module files, the converter and faster runs merged (2026-12-28)"); gate: none of its own, since no check accepts or refuses anything else by it.

D9 and risk 2 say that dumpable 0 closes a copy's pipes to other programs of the same user. As built, each copy opened itself again for a moment, to raise its `oom_score_adj`, which Linux lets a process do only while it is dumpable; it ran the caller's set-up in that time too. The trust reviewer of ADR 0029 opened the message pipe of
four copies of one list so, from a program that did nothing but look (it wrote nothing; whether a forged message would have got through was not tried). Now the library process opens its own `/proc/self/oom_score_adj` once, before there is a pipe or a copy, closes itself, and raises its score by that open file just before each `fork` and lowers it after. The copy begins with the raised score and is never dumpable; it asks for
both before its work and ends without a message if either is not so. *What remains:* the library process itself is dumpable from its start until the first copy is made, as every process is; a program of the same user that opened its memory in that time keeps it. And the superuser is not stopped.

## Amendment (2026-12-30): a module file written in the run is the message

Approval status: proposed 2026-12-30; an independent AI trust review the same day (`.claude/work/own/REVIEW-build-trust.md`: slice 3b-1 may be built with H1, H2 and M1 to M4 in the text; all its findings are worked in below); **accepted** with the merges: the owner's yes of 2026-12-30 is to batch six with `leanforth build` in it, that of 2026-12-31 to batch seven with all of `Init` and going on from an earlier build ([OWNER_DECISIONS](../project/OWNER_DECISIONS.md), "Batch six" and "Batch seven"); he was not asked about this amendment by itself; slice 3b-1 is built (2026-12-30), *As built* at the end says where; gate: import (from which bytes a module's constants are checked, and which module later files import); slices 3b-1 to 3b-4 of [OWN_BUILD](../design/OWN_BUILD.md#6-slices), plan row 9.4.9e What came after that (several libraries and `--packages`, `--as-stage0`, what a file's code sees in W7, `asked` and `gone` in W9): **accepted** 2027-01-01, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batches nine and ten; a margin on the limit of work (2027-01-01)".

It is for `bin/leanforth build` alone, which builds a library from its sources. `elab --all` stays as it is. In a build there is no module of Lean's to plan by (D7), to compare with (D15) or to import: what later files import was made by a process in which a file's own code ran.

**The rule.** *Only the library process, in which no file's code ever runs, accepts a module: it takes the module's bytes once, from the pipe of the copy that elaborated the file, keeps them in its memory with their SHA-256, and has the kernel check every constant from exactly those bytes; only after that are the bytes, and
last the record, written to the disk, and later files given the module, which they get from that same memory.*

- **W1 The message.** The elaborating copy writes no file. Its message, in D9's form, has two parts: what the file's process says (Lean's errors, the refusals of the first check, operations refused; `units-write` without a kernel environment writes these already), and the parts of the module, each with its ending, its length and its bytes as Lean's `writeModule` made them
  (`saves-held-each`). D9's limit of 256 MB is far away: the largest module of Init, Std and Lean has 15.2 MB in all five parts (M). No unfinished file lies in `DIR`, so none can be changed there; the amendment of 2026-12-27 (`NAME.N.partial`) is not used.
- **W2 Reading.** `region.fs` gets one more way in: the bytes from memory, under the name that the module will have on the disk. All else is today's reader, which checks each offset, size and tag. The SHA-256 is made where the reader hands over a file's bytes today, before it changes a pointer (`told-it`, ADR 0029 K14).
  The message itself is not changed and is what W8 writes. *Reading keeps nothing* (M3): the regions are not known by their names until W7. Each constant's name, and each import's, must have the hash that Lean gives a name of that text (L7), as the index goes by it.
  `regions-only-kept` is on in the library process too, from its start, so that memory is the only way in and the reader can never fall back to the disk. *First a copy reads it:* made for this from the library process, it runs no file's code, does the whole of W2 to W4 and ends. If it dies, the file is "died" and the library process never looks at those bytes. This guards the run against a fault of the reader; no verdict rests on it.
- **W3 The module is the file's.** Its imports are those of the source's header, with their marks (`public`, `meta`, `all`), in order. The headers were read by one copy before any file's code ran, from the texts that the library process had read (D14). The endings must be a set that Lean writes (one part, or all five), as the header asks, and each part's flag `isModule` must say the same: with it false Lean reads one part and leaves the rest.
  **The two parts of intermediate code are asked too** (H2), as Lean takes a module that is needed for its code alone from `.ir`: imports, flag *and constants*. `.ir` must have the header's imports and flag, no constant and no constant's name; `.ir.sig` must be Lean's empty one. (M, the review: pinned Lean accepts `theorem bad : False` over an `.ir` into which a constant was put. All 2,374 of Lean's own pass this test.)
- **W4 Its names.** No constant may have a name that a module below it has, but for ADR 0024's equal theorem (D3, "the file's own names"). Exported and private part must agree for each constant (ADR 0024 R6, `module-agrees`). Names inside its constants are looked up among the modules that it reaches (D6), never in the index of everything.
  **Every name that a constant uses, and every slot that the kernel looked up for it (`ks-looked`), must be the one that the view of this module, itself included, has** (M1); else the module is refused. The planning hook of `elab --all`, by which a name that the view lacks is passed over as the file's own, is not used in a build: with it a module could rest on a constant of one that it does not import, if that one happened to be checked before.
- **W5 The check.** Every constant of the private part is a step of the library's session, once: `unsafe` and `partial` ones as groups and blocks in their mode (Amendment 1 of [ADR 0023](0023-relaxed-mode.md#amendment-1-unsafe-inductive-types-and-imported-mutual-groups), I10, I11), the quotient's four as [ADR 0037](0037-quotient-in-the-session.md) Q8 has them.
  The session is begun before the first module, without `Eq` and the quotient. If a single constant is refused, not supported or out of fuel, the module is not accepted.
  **Its slots and names are then taken back** (M2): no slot of it stays in the library's set, and its names are free, so that a bad file cannot make a good one fail. The index, the views and the session change only between two modules: what runs between two steps of a check stores a message that has come, and does no more (M3); no copy is made there.
- **W5a Two modules with one theorem** (H1). Lean allows it, and 129 names in Lean's libraries are in more than one module; the kernel's set has one slot a name.
  1. Equal in type *and* proof: the slot stands for it. Its own uses are looked up in this module's view first (W4). It is counted as the same theorem as in the first module.
  2. An equal theorem with another proof: that proof is a step of its own, under a number for a name, which no file can write, over the library's slots; no later step finds that slot. By the kernel's record of what each step used, no way may lead from it, within its module, back to its own name.
     Its axioms are told with its module, not the first one's. (`src/bridge/second-proofs.fs`, which `check --olean ... --session` uses too since 2026-12-30; before, it told such a module as accepted with a proof unseen. In all of Init 16 second proofs, all accepted, M.)
  3. Any other second constant of a name: the module is not accepted, status 2, both modules named.
- **W5b One order.** The modules are judged one after another in an order made from the sources alone before the start: the order in which four processes would finish them if a file took time by its length, the longest chain first. A message that comes early waits.
  So which of two theorems is the first, every axiom list and every refusal are the same in each run, whatever `--jobs` is. It costs little by the clock: simulated, 0.56 for 0.53 hours for the three libraries with 4 jobs (E); judging in the depth-first order would cost 1.4.
- **W6 What the module does not hold:** `example`s (about 270 lines in the three libraries, M) and constants that the file made and dropped. Nothing can import them. They stay units of D14 in the message, checked by a checking copy as today, and a refusal there refuses the file. How many there are is that process's word too, so the report says "the file's process says that it judged N examples" (L1). Until slice 3b-2 nobody else judges them, and the summary counts such files apart.
- **W7 Giving out.** When the last constant is accepted, and the parts are on the disk (W8), all five regions are kept (D10) under their names there, in one act, which is an error when one of the names has a region (M3). The regions of a module that is not accepted are never kept. Old parts (W9) are bytes until then, not regions. In every copy, the elaborating one too, `regions-only-kept` is on: Lean's `import`, and a file's own code that reads a module, get the kept region or an error; the disk is not looked at. All five parts are kept, the intermediate code (`.ir.sig`, `.ir`) too: today's library process does not read those two, and the elaborating copy takes them from the disk, as `regions-only-kept` is on in the checking copy only. A build has no `--lean-path`.
  **A question whether a file or folder below `DIR` is there is answered in such a copy from the kept names, never by the disk** (M4): Lean's `findOLean` asks it, and `readIRPartsOfMod` goes on without a word when `.ir.sig` is not there, so a program that removes a file during the build could change what later files are. *(2026-12-31: "the kept names" are those of the modules that the file imports, directly or not. Another module that is already there is not there for it: that would hang on `--jobs`, and the answer is in no record. Reading a module by its path, `readModuleData`, asks the same question first: `code-has?` in `src/rt/region.fs`.)*
  So a module from outside `DIR`, or one of `DIR` that this run did not check, cannot be imported. Nothing kept is let go or read again (D10).
- **W8 The disk.** The library process itself writes the parts from the bytes of W1, and the record last, each as a new file renamed into place (`src/lib/partial.fs`); an old record is deleted before its parts are replaced. Not written is not built (L5): on a full disk the parts that were placed are deleted, the module is not given out, status 3. A link among the folders below `DIR` is refused when they are made and before each rename (L6). The runtime's file words refuse a file's code every name in `DIR`, by whatever path or link (`io-closed!`, as for kept proofs, ADR 0029 K10); this is part of 3b-1.
  At the end the parts are read again and their SHA-256 compared with the run's. A file that differs is named, and the status is 4. (From slice 3b-3; the reports of 3b-1 and 3b-2 do not claim it, L2.)
- **W9 The record** (`NAME.json`) holds the SHA-256 of the source, of the parts, of the seeds, of each import's parts, of LeanForth's own source (its version text does not change with each commit) and of each other file that the elaborator read (`include_str`; `bytes-wanted!` tells them), the options, the package, and the counts and axioms *as that run told them*. It is believed for one thing: that Lean's code need not run again, when all its inputs are the same and the parts have the SHA-256 that it names.
  **It is never believed for a constant:** such a module goes through W2 to W5 like a new one. But its `example`s, what the file made and dropped, and "Lean reported no error" are the earlier run's word (M5), as nothing of them is in a module. Records and old parts are read into memory before the first file's code runs. The report gives the two numbers apart: "elaborated in this run", and "taken from an earlier run: every constant checked again; their examples and messages are that run's". `--final` believes no record.
- **W10 One build in a folder.** The library process holds the system's lock (`flock`) on `DIR/.lock` from before it reads there until it ends, however it ends; no copy keeps the descriptor (D8). A second build gets status 4 and looks at nothing. A build that was killed leaves no lock. Slice 3b-1 has no lock: it makes `DIR` itself, and refuses one that exists. After it has the lock, and before each record, it asks that the name still leads to the file that is open (L4).
  From 3b-3 on `DIR` may exist. It is refused when it holds a module's part without a record of ours, when it is, holds or lies in the source folder, or when it holds the running toolchain (L3).
- **W11 A module not accepted** is neither given out nor written. Each file that imports it, directly or not, is "not built", its code is never run, and the build ends with the worst status.
- **W12 What "accepted" means** (M6). *A module is accepted when the kernel, in this run, took every constant of its private part: safe ones by the full check over the constants that its imports give, a second proof by itself (W5a), `unsafe` and `partial` ones by Lean's relaxed check, which proves nothing.*
  It does not say that the module is what the text means, that its intermediate code is right, or that its code ends. No report of `build` uses the word in another sense. For the build and for each module it gives: the axioms declared other than Lean's three, by name; the theorems that rest on any such axiom, those on `sorryAx` apart; the relaxed constants; the examples.
  Axioms are always this run's own. `--strict-axioms` is as in `elab`.

**As built in slice 3b-1** (`src/cli/build.fs`, `src/bridge/built.fs`; `region-from` and `regions-kept-all` of `src/rt/region.fs`; `io-answers!` of `src/rt/io.fs`). Where it differs from the rules above, or they were not exact:
- W3: one copy reads the headers *and* the texts and hands both over, checked field by field, and ends; the library process parses no text of a file. (The rule had the texts read by the library process first.) Module names whose parts are empty, or have a blank, a dot or a slash, are refused, as they name other files.
- W2: that a copy reads the bytes first came with 3b-2 (below).
- W5b: the order is the one in which the headers were met, a module after all that it imports, and is the same for every `--jobs`. The longest chain first came with 3b-2 (below).
- W8: the SHA-256 of each part is made of the bytes just before they are judged, and compared at the end with the file read again, as the rule says (built here after the review below, not in 3b-3); the record is 3b-3's. A folder on the way to a file, `DIR` too, that is a link is refused after the folders are made and again when the unfinished files are complete, before the first rename, not before each.
- W4: one module may not hold two constants of one name, and the status that a file's process gives must be one that this command has.
- W8, after the trust review of the code (2026-12-30, H1): `DIR` was closed to a file's code by comparing names, so one with `..` from above `DIR` got in, and the folder above `DIR` could be moved away. Now it is known by its identity (device and inode), as the kept proofs are (`src/cli/folder-closed.fs`): closed is every name that goes by it, and each folder and link through which it is reached. Before and after each module is written, and at the end, `-o`'s name and the real path must still lead to it; else the build stops, status 4. `elab --all -o` and `convert --all -o`, which had no such closing, use the same word.
- Each file's process begins with no status and no count of the files before it (H2): before, a refused file could make files that do not import it be refused.
- In the text report each line that a file printed stands behind `| ` (M1), and the end names `MODULE`, the options, and whether `--limit` left `MODULE` out (M3).
- W12: a module's own axioms are named. (The constants on `sorryAx` are told apart since slice 3b-3.)
- `Eq` and the quotient's four come as steps of `Init.Prelude` like any other constant (ADR 0037 Q8).

**As built in slices 3b-2 and 3b-3** (`src/lib/work-order.fs`, `src/cli/build-lock.fs`, `src/cli/build-record.fs`). Where it differs from the rules, or they were not exact:
- W2: the copy that reads first goes through the same reader (`built-looked`) and answers `ok`; only then the library process reads the same bytes. It decides nothing else.
- W5b: the order is the one in which four copies would end if a file took time by the length of its text, the file with the longest chain of files behind it first. It is made from the texts and the imports alone, before any file is begun, and is the same for every `--jobs`.
- W6: examples are checked by a second copy over the modules accepted so far, from the text of `bridge/units.fs` that the file's process sends, and only for a module whose process declared an `example`. That process says whether it did: one that hides an example hides it as it can hide it from `elab`.
  **This is less than W6 says:** a constant that a file made and dropped again (an attempt at a recursive definition: in `Init.Prelude`, `Nat.add` five times) does not cause a second check, as no report of `build` or `elab` names it, no module holds it and nothing can use it. A module that has an example has all its declarations checked again, those too. A module without imports is checked there from nothing; one that itself declares `Char.ofNat` and has an example is refused (status 2), as that check takes the name for one put there by Lean code. No file of Lean's libraries is of that kind.
- W9: a record is `NAME.json` beside `NAME.olean`. It fits when it *begins with the very bytes* that this run would write for what goes in (LeanForth with its seeds and Gforth, module, source, options, imports with their marks and keys), so no part of that is parsed; the rest is read strictly. The key of a module is a sum over its files' sums and its imports' keys. A module that is taken over goes the way of one that was just made: the first reading, the header, every constant.
- W9, files that a module's code opened (after the trust review of the code, 2026-12-30, M1 and M2): the file's process takes the SHA-256 as it opens the file, and notes size and times by the system's word. The library process writes the sum into the record only when these are still the same; else the record has `gone`, which fits nothing. A name below the folder of the sources stands as its place there and is asked below the folder of the run that reads the record; another whole name as it is; a relative one gets no sum. (Before, the library process took the sum when the module's turn came, and asked the old folder.) Still that process's own word.
- W9, files that a module's code only asked about (after the second look at slices A to C, 2026-12-31, N1 and N3): the runtime tells each name that code asks about (`io-asks!`), before the answer. The file's process notes what is there: nothing, a folder, a link, something else, a file with its length, or the system's error. The record has the names under `asked`, relative ones as those of the opened files, and fits only when each question, asked again, has the same answer. Not noted: what lies below `DIR` (the file's imports alone answer there), a file's times and number of links (each reading of a file asks for them, and a copied folder has others), a folder's length, the environment, the clock, random numbers, the process's number. A name that leads through `/proc` means another thing to each process: opened or asked about, it says nothing for a later run, and its module is made again. *What code does to the disk is never believed later:* a name that it writes, saves a module to, removes, renames or gives rights has `gone`, whether that went well or not (fourth look, U1), so the module is made again and the act done again. A record without `asked` is of an older LeanForth and fits no build. Every way is in [FILE_WORDS.md](../development/FILE_WORDS.md), which is checked against the source.
- W9: when LeanForth's own files could not all be read, or one of them changed while it was starting, no record is written, and the report says why. When a record cannot be written the module's files are deleted and the module is refused (status 3 or 4): without it no later run would know them.
- W10: what tells a build's folder from another is the text of its `.lock`, not "a part without a record of ours": after `kill -9` between the files and their record such a part is there and is ours. A folder that holds something and no such `.lock` is refused and not touched. The lock is the system's (`flock`) and ends with the process; no copy keeps it. That `.lock` is still the file that was locked is asked before and after each module and at the end.

**Why one process for the checks, and not copies** (ADR 0031's way, or proofs told by copies as in ADR 0029): because it is cheap enough. All 208,149 constants take the kernel E 0.1 to 0.2 hours of a build of 2 to 2.7 processor hours (1 ms a constant in Init and Lean, 3.7 in Std, M), and with four copies the library process is busy about half of the time.
A verdict told by a copy would be one more thing to trust, and with four jobs it would save little by the clock. If a later library (Mathlib) needs it, it is a change of its own.

### What must be impossible

| | Stopped by |
|---|---|
| a module accepted with a constant that was not checked | W5, W5a; W12 says what the word means |
| a module that rests on one that it does not import, or on a refused one | W4, W5 |
| a file's own code changes its module after the check | its process has sent the bytes, and has no way to the library process's memory (separate memory, dumpable 0). The disk is not read again before the end (W1, W7, W8) |
| ... or an earlier module | the regions in its memory are its own copy; `DIR` is closed to it (W8), and later files neither read there nor ask what is there (W7) |
| a process that the file's code left running | it can keep the pipe open: the time limit ends the file as "died". It can change `DIR` by machine code of its own: W8's comparison at the end names the file, and the next run finds another SHA-256 |
| a record that claims a check nobody made | no constant's check is left out because of a record; what else a record is believed for is said in the report (W9) |
| a module from outside `DIR` | W7; and W3, for a file whose module names other imports than its text |
| two builds at once | W10 |
| a half-written module | in the run: a message without its end is "died" (D9). On the disk: the record comes last and names each part's SHA-256; without it the module does not exist |
| two modules of one name, or a name that an import has | the order is made from distinct module names; W4 |

**What stays possible.** (1) A file's code decides what its module says, as in Lean: a true theorem of another meaning than the text's. The report says "as the file's code wrote it"; the comparison with Lean's SHA-256 list is the answer for Lean's own libraries.
**More than that (H2): the code in `.ir`, and the initialisers, instances and notations in the other parts, come unchecked from the file's process and run in the elaborating copy of every later file that imports the module.** So a bad file decides not only what its own module says, but what every later module says. It cannot decide what is accepted: that code never runs in the library process. (2) A record *and* parts forged between two runs by someone with the user's rights: the constants
are checked, but the module need not be what the source gives, and a forged `.ir` runs as in (1). `--final` elaborates again. (3) A check that throws ends the run (D12's waiting copy is not built); the modules written until then stand, and the next run goes on from them. (4) Seeds made from a build (slice 4) *are* its files' code, and they are loaded in the library process: they are used only when they are equal to the seeds that made them, or are trusted as a program is (L9).

**Not exactly Lean** (L8; `BEYOND_LEAN.md`, BI-38): the view has all modules reached, also one that Lean hides from this module (a private import of an import). So a name that Lean would allow twice is refused, unless it is the same theorem (no such pair in Lean's files, M), and a constant that names a hidden module's constant is taken, where Lean would not know the name.
Also (review L1): when two modules prove one theorem and a file imports only the second, the slot is the first one's, so the report gives the axioms of the first proof, where Lean's `#print axioms` gives those of the second. The statement is proved from the axioms that the report names.

**Newly trusted**, on "which constant a name means": modules added to the index and to the views *in the middle of a run* (today `mp-index-all` runs once, before the first file); the reader's way in from memory, by which "the bytes checked" and "the bytes imported" are one region; W3's comparison. **No longer needed in a build:** D7's plan by Lean's module, D14's form for constants, and D15.
**The second, independent way** (D16) exists: `bin/leanforth check --olean Init --lean-path DIR --session` checks a finished `DIR` from nothing in another process, second proofs included since 2026-12-30 (M7). It does not look at `.ir`.
