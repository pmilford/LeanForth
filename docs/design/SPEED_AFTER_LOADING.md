# What is left of the seconds, and what to do about it

**Status: a design with trials, 2026-12-31, branch `tr-speed-10`.** Built so far: steps 1 to 4. The owner said yes to 2, 3 and 5 on 2026-12-31 ([OWNER_DECISIONS](../project/OWNER_DECISIONS.md)), with the conditions of the trust review, which stand in ADR [0036](../adr/0036-seed-index.md), [0029](../adr/0029-kept-results.md) and [0035](../adr/0035-warm.md) (amendments). Seconds marked *busy* were taken on a machine with other work (load 16 to 22) and rank the steps only; *quiet* ones are those of the table below. A figure without either word is an estimate and says so. Steps marked **OWNER** change what the checker reads or what a result rests on, and need the owner's yes.

## Where we are
Seconds by the clock, quiet, 2026-12-31, four loaders, before branch `tr-speed-9` (which took 4 to 5 s more off a run over Mathlib, busy):

| | `--kept`, second run | `--final` | Lean 4.35.0 |
|---|---|---|---|
| `import Mathlib`, one theorem by `ring` | 9.9 | 13.7 | 4.6 |
| `import Mathlib`, one theorem by `omega` | 9.8 | 13.9 | 4.4 |
| Mathlib's `CategoryTheory/Core` | 6.4 | 8.7 | 1.3 |
| `import Lean`, one theorem | 4.0 | 6.5 | 0.7 |

A run is a line of steps, nearly all of one thread: LeanForth's own start (1.0 s), Lean's functions made ready (0.85 s; `--final` 2.5 to 3), the module files (several threads), then the *elaborating* process (Lean's code on the file) with the first process's index of the modules beside it, then the *judging* process (our checker, which ran none of the file's code), then the end.

**After steps 1 to 4 (2027-01-01).** Before is 9816b0ec9 (batch 8, `tr-speed-9` in it), after is ddb23bd8d; in turns, six pairs of `--final` and five of `warm`; median and spread, seconds by the clock. Nothing of ours ran beside it, another project's tests used one or two processors; load 2.8 to 6.5 with these runs in it.

| | before | after |
|---|---|---|
| `--final`, `import Lean`, one theorem by `omega` | 6.7 (6.4 to 6.8) | 4.9 (4.8 to 5.1) |
| `--final`, `CategoryTheory/Core` | 8.9 (8.7 to 9.6) | 7.2 (7.0 to 7.8) |
| `--final`, `import Mathlib`, one theorem by `ring` | 12.7 (12.7 to 13.4) | 10.1 (9.9 to 10.4) |
| `warm`, `omega`, each attempt from the third on | 0.68 (0.64 to 0.79) | 0.38 (0.34 to 0.43) |
| `warm`, `ring`, each attempt from the third on | 1.08 (1.00 to 1.15) | 0.84 (0.75 to 0.88) |

The attempts of `warm` were the same text six times; the first is as slow as before (0.7 and 1.1 s), as nothing has been learned yet.

## The steps, by what they give

| # | Step | For | Gives | Risk | Changes what is read or rested on? |
|---|---|---|---|---|---|
| 1 | The files that the file's code opened are read for the list of `--rested-on` **beside the judge**, not after it (built) | `--final` | 1.8 s over Mathlib, 0.4 `Core` (busy: the time of the step, which is now covered by the judge's) | very low: the same bytes at a time when the file's process has ended, as before | no |
| 2 | **`--final` uses the index of the seeds**, as other runs do | `--final` | about 1.7 s, every file (busy, difference of the step between the two switches) | low: LeanForth's source has the one right SHA-256 of the index, as it has those of the seeds ([ADR 0040](../adr/0040-pinned-seeds.md)); all seeds are still hashed whole. It takes back a decision: [ADR 0036](../adr/0036-seed-index.md) and 0040 keep the index out of `--final` on purpose, so that a final run rests on as little as possible. That the known index says what the seeds hold is checked by a second reader (`tests/elab/seed_index_rows.py`) | **OWNER**: yes; built |
| 3 | **`--final`: the judge goes on with the index of the modules** that the first process made of the same bytes, in place of making its own | `--final` | up to 1.3 s over Mathlib, 0.3 `Core` (busy, difference between the switches) | low: every `--kept` run and every list does it; the first process runs no code of a file. It also ends a question that the judge asked the disk after the file's code had run | **OWNER**: yes; built |
| 4 | **`warm`: the waiting process learns** which of Lean's functions and which library statements the last attempt needed, and has them ready for the next | each attempt | elaboration 0.31 s in place of 0.7 to 0.9 (`omega`, `import Lean`), 0.60 in place of 1.1 (`ring`, Mathlib); busy | low: only the side that is never believed is touched | no; built |
| 5 | **`warm`: a checker that stays loaded** (below) | each accepted attempt | at most 0.05 s (`omega`, `import Lean`) and 0.28 s (`ring`, Mathlib), busy | middle | **OWNER**: yes, if it saves 0.3 s. **Left out**: it does not |
| 6 | **The files named in the header are read while Lean's functions are made ready.** The header is looked at by a small reader of our own, as a guess; what is needed is decided by Lean's parser as today. In place of the list of the last run ([LOADING_LIST.md](LOADING_LIST.md)): nothing on the disk is believed or kept, and `--final` can have it too | every run | 0.3 to 0.5 s for a small file and `Core` (trial of 2026-12-31, quiet) | middle to high: the loader asks Lean's own search path, which comes out of the seeds, and leads its threads itself | no; **not built**: it is under the bar of 1 s that [LOADING_LIST.md](LOADING_LIST.md) set for such a change. Reading and hashing the seeds beside our own start would give less, about 0.17 s: four fifths of that step are Lean's initialisers |
| 7 | **One waiting LeanForth for all files** (`leanforth try FILE`, slice 6 of [ADR 0035](../adr/0035-warm.md)): start, seeds and imports are paid once | `--kept` runs, by hand or by a tool | all but the attempt itself: 9.8 to about 2 s over Mathlib (estimate from `warm`) | middle: a socket that the file's code can use too | **OWNER**, later |
| 8 | **The judge's checks of library facts shared by several processors by default**, as `--jobs N` does today | files with many of them | `--jobs 4`, `--final`: 29.3 to 20.0 s for two theorems that need 13,644 library facts (three pairs, load 5 to 6, reports equal, about 20 % more processor time); nothing or up to 0.2 s for the small files of the table above, nothing with `--kept` | low: built and accepted, only the default changes; no more memory that could be measured, a helper has at most 44 MB of its own (ADR 0031); it is slice 4 of ADR 0031, which says that the owner decides it | **OWNER**: measured 2027-01-01; recommended for one file, 4 processors or as many as there are; lists of files stay as they are |
| 9 | The checker's own steps made cheaper | all | about 0.1 s, see "The checker" | kernel | not proposed |

**Not proposed: a saved image of the started program.** It would give 1.3 s of each run (trial of 2026-12-30), but our checker's own code would come out of a file in a folder that any program of the user can write. Step 7 gives more and reads nothing.

## `warm`: a checker that stays loaded
**Left out after its measurement** of 2026-12-31: K given beforehand *exactly* what the attempts rest on, the best case, against none, medians of attempts 2 to 8 in two turns each, with the file of kept proofs in use, busy (load 15 to 17): the check of an attempt 0.60 s in place of 0.88 with `ring` over Mathlib (722 constants, which K checked in 0.27 s), 0.28 in place of 0.33 with `omega` over `import Lean` (398 constants, 0.10 s). The judge's other 0.6 s is its start, the text's own declarations and the report, which K would not take away. The design stays below as it was reviewed.

**Now.** Each attempt is run by a new copy of the process that holds the imports, and judged by a new copy of the first process, which never ran any attempt's code. The judge begins with nothing but the index, so it checks the same library facts again for each attempt. Of a `ring` attempt that is 961 constants and about 0.8 s (busy).

    P0 first process, clean --- P1 imports loaded --- A   one attempt (its code runs here)
     |
     +--- K  clean, waits, holds library facts that it checked itself
           +--- C  the judge of one attempt, a copy of K; ends with its answer

**The change.** Between P0 and the judges C stands one more waiting process, K, a copy of P0. When an attempt is answered, the *names* of the library constants that its judge had to check go to K; K looks each up in its own index of the module files and checks it with its own kernel, as a judge does. The next judge is a copy of K and finds them checked.

**What an `accepted` rests on then:** the module files as P0 read and hashed them, our kernel, and processes that never ran an attempt's code: as today. **New is only when the library part was checked: perhaps for an earlier attempt, not in this one.** `elab --all` has worked so since it exists (its first process checks each library constant once for all files; [ADR 0025](../adr/0025-library-checked-once.md)), and so does one file whose module Lean has built. The answer says how many constants were *checked before*, in a count of its own. `elab --final` never uses K.

**Why no attempt can reach it.**
1. K runs no code of Lean's, takes no declaration, statement or verdict from anyone, and is closed to other processes before its pipes exist.
2. It gets names, and only from C, which ran no attempt's code. A name can select a constant of the module files and cost time; it cannot define or change one. At most 5,000 names and 2 s for each attempt, between attempts; the next question goes first.
3. A constant that K's kernel does not accept is dropped with all that rests on it, and nobody is told: the judge meets it as today and says what it says today.
4. K never writes into the file of kept proofs. After any fault, 200 attempts or its limit of memory it is ended and made again from P0. A dead or stopped K costs time: P0 makes the judge itself, as today.

**What holds before this section** is Amendment 1a of ADR 0035: the first slice, no rows made of what K checked, three counts that do not overlap, only a full yes may stand on K, no late answer. And two sentences to put right: K does not read what an attempt hands over, but it *carries* it, as C is its copy; and part of "checked for an earlier attempt" is so today, since the second attempt believes the *proofs* that the first one's judge checked and P0 filed (72 of them for a small text with an empty store).

**The step beside it (4) needs no yes:** the other waiting process, P1, whose word is never believed, learns in the same way, from names, what the last attempt used: Lean's functions that had to be compiled, and the statements of library constants that Lean's side of the kernel was given.

**What is tested:** the answers of 50 attempts with a K that is new for each and one that saw them all are the same but for times and the three counts; K ended or stopped in each of its states; constants that it refuses, does not support or cannot finish; hostile names; the kept file with and without it; 1,000 attempts without growth; planted faults for each rule above.

**Alternatives.** (a) P0 itself checks them, as in `elab --all`: less code, but a fault or a full memory in one check ends the whole `warm`. (b) Definitions kept in the file of proofs, too: helps every `--kept` run by the same time, but the owner chose proofs alone on 2026-12-27, for a good reason: more would rest on that file.

## The checker
**No single dear difference is left.** Trials on private copies, `check --jobs 1` with machine code, processor instructions without the program's start, 2026-12-31. The three inputs are `tests/front/omega-slice.ndjson`, `tests/front/simp-slice.ndjson` and the first 24 MB of `Init`'s export (10.8, 11.6 and 76.0 G).

| Trial | Instructions | What it leaves out |
|---|---|---|
| Putting terms in (`mixed-open.fs`) as one recursive word with a plain table | -11, -11, -12 % | the count of steps, the refusal of dead variables, the stack on the heap (deep terms); a real one gains less |
| The search for an equal node written out, without the table's hooks | -1, -1, -1 % | nothing |
| All the safety questions taken away, one at a time: the audit before a comparison, "are its variables alive", the check of a new node's two children, the check of the store's header | -4, -4, -3, -6 % (the two slices, four trials apart; at most about -17 % together) | the questions. **Not proposed**: they are what finds a mistake of our own |

The verdicts were the same in all of them. Counted on the `simp` slice: 3.0 million nodes met while putting terms in, at about 1,400 instructions each, and 2.0 million nodes made, at about 960.

The judge's whole time in the four files is 1.2 to 2.8 s (busy), so a real version of the first trial would give about 0.1 s. **Not built.** What does help here is to share the judge's work among processors, which `--jobs` already does ([ADR 0031](../adr/0031-import-checks-in-parallel.md)): whether it becomes the default for one file is step 8, measured and with the owner.

## Order
1 to 4 are built. 5 is measured and left out. 8 when it is measured and the owner has said yes; 7 as a design of its own. 6 and 9 are left.
