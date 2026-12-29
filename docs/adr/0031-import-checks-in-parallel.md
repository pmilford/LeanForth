# ADR 0031: the imports' checks on several processors, in copies of the process that writes them

Approval status: accepted 2026-12-28, gate: kernel, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Library facts passed directly, checks on several processors, cheaper checker steps and new spellings (2026-12-28)": the merge of slices 1 and 3, once the full tests of the batch are clean; slice 2 (lists) and slice 4 (another default than one processor) are not covered. The design was reviewed the same day by an independent AI agent: build with changes (`.claude/work/speed/REVIEW-adr-0031.md` below the main checkout, findings F1 to F6, all worked in below). Built for one file (slices 1 and 3) on branch `tr-parallel`, the exact change reviewed twice ([Forth](../development/forth-reviews/2026-12-28-parallel-forth.md), [trust](../development/forth-reviews/2026-12-28-parallel-trust.md)); lists (slice 2) are a design only. It adds words to the kernel that publish a verdict found in a copy of the process, so all four review gates apply (Lean's rules, comparison with Lean, independent review of the exact change, the owner's yes).

M = measured 2026-12-28 with a trial on a private copy, E = estimate, R = read in an earlier record. It extends D8 of [ADR 0025](0025-library-checked-once.md) and leaves the kernel's rules as they are.

## For the owner, in plain words

**Today** `--jobs N` runs the *files* of a list side by side. The theorems that they import are checked by one process, whatever N is. For one file, or a short list, that is most of the waiting.

**What you would get.** `bin/leanforth elab --final --jobs 4 FILE.lean`, and the same with `--kept`, checks the imports on 4 processors as well. (For lists it is only designed: they gain least.) Your small theorem over Mathlib (`New2.lean`): the imports' checks took 132 s before, 60 s with two helpers and 41 s with four; the whole run 223, 124 and 99 s, on a machine with other work on it (M).
More than four helpers bring little (E 35 s with six, not run). Over all of Mathlib it brings next to nothing, as there the files themselves keep all processors busy.

**How.** The process forks copies of itself, as it does already for files. A copy checks a few hundred theorems with the same kernel and sends its findings through a pipe. The first process enters them in the old order.

**The risk.** "Accepted" then rests on what a copy of our own process said, as it does today for the file itself. A copy that dies, stops at a limit, or answers for another theorem never counts as a yes. The trial also found a real hole: a message that left out what a proof rests on gave a report with one axiom too few. The design closes it (D5), with a test of its own.
The part that must be right for a yes to be right grows. It gains: the words that write and read a finding; constants that are written but not yet checked; the order in which findings are entered; the way back after a refused import; and two repairs in the library that forks copies.

**Recommendation.** Build it, with one processor as the default. Decide on a default of four after the review of the code.

## What was measured

**As built** (2026-12-28, load 7 to 10, one run each, whole run by the clock, N = 1, 2, 4 with `--jobs N`): `New2.lean` with `--final` 119, 80, 63 s (865, 896, 917 G instructions); with `--kept` 124, 80, 69 s in the first run and 44, 44, 46 s in the next ones; `New5.lean` with `--final` 40, 35, 32 s. Reports and kept stores were equal byte for byte. The rest of this part is the trial before the build.

Trial: `.claude/work/speed/parallel/` below the main checkout (`t1`: the code, all timings; `t2`: with planted faults; `t3`: a count; `t4`: `t2` with the fingerprint of D5; `log`, `matrix1.txt`, `faults.txt`, `kept.txt`, `lists1.txt`). gforth-fast, 10 processors (5 cores with two threads each), load 14 to 17 from other work, so seconds are rough and instructions are the better figure. Chunks of 400 steps. One run each.

`--final` of one file; "steps" are the imported constants written and checked, a block of several counted once:

| File | helpers | imports' checks, clock | whole run, clock | processor | instructions |
|---|---|---|---|---|---|
| `New5.lean`, 3,530 steps | none (today) | 26.0 s | 79 s | 43 s | 251 G |
| | 1 | 21.5 s | 72 s | 45 s | 254 G |
| | 2 | 18.0 s | 68 s | 45 s | 257 G |
| | 4 | 13.4 s | 53 s | 45 s | 261 G |
| `New2.lean`, 12,592 steps | none (today) | 131.9 s | 223 s | 150 s | 865 G |
| | 1 | 122.7 s | 201 s | 155 s | 883 G |
| | 2 | 59.6 s | 124 s | 145 s | 897 G |
| | 4 | 40.6 s | 99 s | 147 s | 918 G |

Three files of Mathlib as a list (`--all --jobs 1 --compare-all`, 16,141 steps):

| helpers | whole run, clock | processor | instructions |
|---|---|---|---|
| none (today) | 216 s | 205 s | 1,186 G |
| 2 | 118 s | 218 s | 1,224 G |
| 4 | 118 s | 224 s | 1,255 G |

In the list the largest import part took 96 s with two helpers and 75 s with four; that the whole took the same is the load, or the files' own part. One run each does not tell.

- **The same answers.** Every report for one file is byte for byte that of the run without helpers; the list's results are equal in all but times and memory.
- **Memory.** A helper had at most 29 MB of its own for `New2`, 44 MB in the list. The largest process was as large as before (3.9 GB).
- **What it costs.** 6 % more instructions with four helpers, most of it for D3 (8.5 of 84 s of the helpers' time for `New2`). Publishing all candidates: 2.2 s. One step in each session had to be checked by the first process (D4).
- **`--kept`.** `New2.lean`, first run (fills the list of proofs): imports 125 s without helpers, 48 s with four; whole run 190 and 122 s. Second run (1,699 steps left to check): imports 5.9 and 3.1 s, whole run 78 and 70 s. There is little left to share out.

### What more processors can bring

With four helpers the first process waited 12 of 40.6 s; the other 28.6 s are its own work: finding, writing and feeding the constants, forking, publishing. That is 22 % of today's 132 s and cannot be shared out.

| helpers | plain Amdahl, 22 % serial (E) | trial (M) | limit: the first process never waits |
|---|---|---|---|
| 1 | 132 s | 123 s | 29 s |
| 2 | 80 s | 60 s | 29 s |
| 4 | 55 s | 41 s | 29 s |
| 6 | 46 s | E 35 s, not run | 29 s |

The trial beats the plain rule because the first process goes on writing while the helpers check.

For lists, estimated from the shares measured earlier, not run:

| Work | share of the imports' checks (R) | what four processors bring over one, E |
|---|---|---|
| 20 Mathlib files | 75 % | 2 to 3 times faster |
| 100 files | 54 % | 1.5 to 2 times |
| all 8,625 | about 8 % | under 10 % |

## The ways compared

| Way | For | Against |
|---|---|---|
| Worker threads of `check --jobs N` ([ADR 0012](0012-checked-environment.md)) in this process | they exist, with their locks; memory shared | they need the whole input sealed first, and a session is never lent to workers; about 210 MB each (R); ADR 0025 D8 forbids a second thread before a fork, so the pool must end before each file's copy |
| Splitting the library by branches | no change in the kernel | the same constants checked twice: +21 % work in two parts, +53 % in four (R) |
| Helpers check the proofs, the first process keeps the statements | no change in the kernel | a full run would rest on statements as `--kept` does; not the same steps |
| **Copies that check a chunk and send candidates** | the copies of `src/lib/copies.fs`, with two repairs (D9, D11); the same checks in the same order of slots; small memory | more trusted code (listed below); the first process still writes everything |

## Decisions

**D1. Write ahead.** The first process finds, writes and feeds constants as today but leaves their slots *open*. An open slot is neither accepted nor usable: every look-up refuses it.

**D2. A copy for each chunk.** After a chunk of steps (400 in the trial) it forks a copy with `copy-start`, at most N at once, and goes on writing. The first process has one thread and has run no code of any file.

**D3. What a copy does.** The slots below its chunk that are still open it takes *as assumed*, in its own memory only, with the word that the elaborating copy uses for imports today. It does so step by step: taken 400 at once, the visible set refuses, because an early step looked up a name that a later one declares (found in the trial). Then it checks its chunk with the ordinary words.

**D4. What it sends.** For each step its slot, and one of three words. *Told*: the *candidate* follows, which is what a check hands to the publisher today: outcome, what it depends on, the look-ups with their answers, shape, recipe; only "accepted, without a warning" is sent so. *Yours*: accepted, but a look-up asked for a name that the check itself made, whose number means nothing elsewhere. *Refused*: anything else, and every step after it in the chunk.

**D5. What the first process does.** It takes the chunks in the order of slots.

1. The whole message is read and tested *before* anything is published: every slot in turn, all counts, nothing missing and nothing after it. Which chunk it is for, `copies.fs` knows (one message of each copy, whole and once).
2. **The candidate has a fingerprint.** The copy computes a 64-bit hash over the candidate *itself* (slot, outcome, dependencies, look-ups with answers, shapes, span, recipe, mode, warnings), not over what it wrote. The first process computes it again over the candidate it has filled in. The hash begins with a number for the chunk: the fingerprint of all input written so far, the environment's identity and the chunk's number.
   The first process takes that number when it forks, the copy computes its own, and nobody sends it (F4). This closes the hole found in the trial: with it the run that left out the dependencies stopped with status 5, and all 12,592 candidates of `New2` agreed. The axioms are not in it: the copy does not know those of assumed slots, and the first process forms the union itself. Comparing the dependencies with the look-ups does *not* work: in most steps the kernel looked at a constant without depending on it (M, `t3`).
   It guards against mistakes, not against a forger; D9 and D11 keep a forger out.
3. A candidate that is not accepted or has a warning is not published (F4).
4. The candidate goes through the one publisher there is (`lf-env-hand-over-at`), which asks again: each dependency accepted and below, axioms the union of theirs, name new, kind right.
5. The library's visible set grows by the step, and its rule (iv) asks each look-up again and compares the answer. **A set that cannot grow is a refusal of that step, there and then** (F3): the way back of D7 begins, and nothing after it is published.

**D6. A lost chunk is checked here.** No message, one that fails a test, a limit, a finding that does not fit, *yours*: the first process checks those steps itself with today's words.

**D7. A refused import.** (*Added by the Forth review of 2026-12-28:* a THROW out of the walk takes the same way back before it is passed on, without the second walk: the copies are ended, and what is written but not published is closed and forgotten. So a caller that catches it is never told that such a constant is accepted.) Today nothing that uses a refused constant is written. Written ahead, it is there already, and the session cannot go back: an environment only grows. It need not (the reviewer's way). On *refused*, or when a step checked here is not accepted:

1. Writing stops and the helpers are ended.
2. Every slot still open, the refused one included, is closed as *rejected, unread*, with the word that does this today for a name that has only a stand-in. A rejected slot leaves its name free and is in no visible set.
3. The closure forgets what it knew of them, and the walk is made once more from the beginning, without helpers. What was accepted is known and passed over; the refused import is written and checked again, by this process.

So every refusal is found and worded as without helpers. It costs a second walk. Tried on 2026-12-28 with a wrong theorem in an import of 117 steps, second, in the middle and last, in chunks of 7 and 1 step, 2 and 4 helpers: the reports were those of the run without helpers.
A slot that was accepted before the refusal showed (its set could not grow, or it has a warning) belongs to nobody and is in no visible set, so the second walk checks that constant again under a free name.

**D8. Unsafe and partial constants** ([ADR 0027](0027-unsafe-imports.md)): all chunks are drained first, then they are checked here as today. This is needed for right answers (F5): the trial, without it, refused a file with an unsafe import that Lean and the run without helpers accept.

**D9. One record of copies: a trust rule** (F1). A copy closes only the pipes of its own `/copies` record. If a file's copy were begun while helpers of *another* record run, it would inherit their pipes, and the file's code could open them and write a finding of its own. The review did that with two test programs. So:

- while helpers run, no copy that will run a file's code is begun, unless it is begun from the same `/copies` record;
- for one file this holds by the order of work (`tests/elab/elab_parallel.py`, `Held.lean`: the file's code lists the open numbers of its process, the same for every N): the library is not checked beside the file (the plan of ADR 0025 is left out when there are helpers), and the helpers are made by the checking copy, which begins no other;
- for a list (slice 2) helpers and files' copies come from one record, with one budget, a file that is ready first. It needs a test that a file's copy begun beside a helper holds only its own pipes, and a planted fault with two records.

**D10. Only where no file's code ran.** `--final` and `--kept` have such a process. A plain run that checks its imports in the process that ran the file's code gets no helpers, and `--jobs` with it says so and stops.

**D11. A copy that makes copies** (F2, F6). The checking copy is itself a copy, and the file's code has run by then.

- A process that `copies-init` closed once is never opened again (it was *dumpable* for a moment, to write its out-of-memory score; in that moment another process of the user could open its pipes). Copies of a copy keep their maker's score.
- A copy of a copy closes its maker's own way out first (`copies-own-shut`).
- The first process keeps the time of its helpers itself and ends one that is late, as one that was stopped from outside gets no alarm.

## What a verdict rests on

*Induction over slots.* Say all steps below slot d are published as the serial run would. The copy checked d in a memory forked from this process, with slots of the same numbers and the same content, and a check sees only slots below its own. A slot assumed there is either accepted here by the time d is published, or the publisher refuses d's candidate. So d's check saw what the serial check would see.

*What is trusted in addition* to `fork`, the system's pipes and `copies.fs`, which files rest on since ADR 0025:

| Part | What a mistake there could do |
|---|---|
| `src/kernel/env-told.fs`: a check whose candidate is told, the telling, the reading, the publishing | a finding published that no check made, or with less than it rests on |
| `kss-add-open` and open slots in a session (`env-session.fs`) | an unchecked constant used |
| the growth of a set to the end of a step, not of the input | a look-up's changed answer not noticed |
| `src/bridge/ahead.fs`: the order of publishing, D6, D7 | a refused step passed over |
| what the closure knows: a constant counts as known from its writing, and the walk is final only when all is published | a file told "accepted" before its imports are |
| `copies.fs`: D9 and D11 | a pipe open to a file's code |

*What cannot be found out:* a copy whose kernel is broken in memory and says "accepted". The same holds for the first process today.

*What a file's own code may reach.* It runs in its own copy, begun before any helper. Helpers, like their maker, are closed to other processes of the user (ADR 0025, with D9 and D11). As the same user it can end or stop a helper: then D6 applies.

| Planted fault in the second chunk's copy (`New5.lean`, 2 helpers, M) | Result |
|---|---|
| throws before it starts | no message; run stopped, status 5 |
| ends itself | no message; status 5 |
| answers for the next slot | "another slot told"; status 5 |
| **leaves out the dependencies** | **not noticed: `accepted`, without `Quot.sound`, 3,775 constants in place of 3,983** |
| one look-up's answer changed | refused by the publisher; status 5 |
| stopped at a limit | not taken; status 5 |
| half of the message | status 5 |
| a part sent twice | "no end"; status 5 |

The trial stops where the product goes on with D6. The fourth row is without the fingerprint of D5; with it: status 5.

Not in the trial: a refused import, a helper ended or stopped from outside, unsafe constants. They have tests in slice 1. Several files' copies beside helpers belong to slice 2.

## The same for every N

Steps, verdicts, axioms, messages and counts are the serial run's, by the induction and D6; equal in all trial runs. The rows of `--kept` are written by the first process in the order of slots. The two lists of proofs written for `New2` without helpers and with four were equal byte for byte. Not the same: times, memory, and which process made a check.

## Slices

| | What | A user runs |
|---|---|---|
| 1 | One file, `--final`: D1 to D8, D10, D11 | `elab --final --jobs 4 FILE.lean` |
| 3 | `--kept`, one file | `elab --kept --jobs 4 FILE.lean` |
| 2 | A list, one budget and one record for files and helpers (D9): **a design only**. It gains least, and the danger of F1 exists only there | `elab --all LIST --jobs 4` |
| 4 | The default N, after the owner's yes | `elab --final FILE.lean` |

They are built in the order 1, 3; until slice 2 is built, `--jobs N` with a list is how many files run at once, as today.

**Words needed:**

- `src/kernel/env-told.fs`, new: `kss-telling`, `candidate-tell`, `told-size`, `kss-told`.
- `src/kernel/env-session.fs`: `kss-add-open ( xt set -- first n outcome )`; the set grows to the end of the step.
- `src/bridge/ahead.fs`, new: `ahead-for ahead-over`; the steps written ahead, the chunks, the way back, in one record.
- `src/bridge/session.fs`: `ks-ahead!`, what a unit of the closure does in the place of its step.
- `src/lib/copies.fs`: D11, `copies-own-shut`, `copies-stop`; `src/lib/process.fs`: `process-stop`.

**Tests.** The same report byte for byte for N = 1, 2, 4 and small chunks; a refused import first, in the middle and last; an unsafe import; a helper ended, stopped, and over its limits; a message cut, doubled, for another slot, without its dependencies; no process left behind.

**Planted faults** (`tests/mutants/`): the fingerprint not compared; the outcome of the set's growth ignored, in the last step; *refused* taken as accepted; a warning not asked; an unsafe constant written ahead; the second walk left out; a closed process opened again; the time not kept.

## Open questions

1. *The default.* Recommended: 1 until the review of the code is done, then 4: six bring little more, and the machine stays usable.
2. *The size of a chunk.* 400 steps now. By the size of the terms and small at the end would leave no helper working alone at the end. Not tried.

Answered: *going back after a refused import* (D7, tried).
