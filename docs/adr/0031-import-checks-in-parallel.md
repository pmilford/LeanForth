# ADR 0031: the imports' checks on several processors, in copies of the process that writes them

Approval status: proposed 2026-12-28; not reviewed, not built. It adds a word to the kernel that publishes a verdict found in a copy of the process, so all four review gates apply (Lean's rules, comparison with Lean, independent review, the owner's yes).

M = measured 2026-12-28 with a trial on a private copy, E = estimate, R = read in an earlier record. It extends D8 of [ADR 0025](0025-library-checked-once.md) and leaves the kernel's rules as they are.

## For the owner, in plain words

**Today** `--jobs N` runs the *files* of a list side by side. The theorems that they import are checked by one process, whatever N is. For one file, or a short list, that is most of the waiting.

**What you would get.** `bin/leanforth elab --final --jobs 4 FILE.lean`, and the same with `--kept` or a list, checks the imports on 4 processors as well. Your small theorem over Mathlib (`New2.lean`): the imports' checks took 132 s before, 60 s with two helpers and 41 s with four; the whole run 223, 124 and 99 s, on a machine with other work on it (M).
More than four helpers bring little (E 35 s with six, not run). Over all of Mathlib it brings next to nothing, as there the files themselves keep all processors busy.

**How.** The process forks copies of itself, as it does already for files. A copy checks a few hundred theorems with the same kernel and sends its findings through a pipe. The first process enters them in the old order.

**The risk.** "Accepted" then rests on what a copy of our own process said, as it does today for the file itself. A copy that dies, stops at a limit, or answers for another theorem never counts as a yes. The trial also found a real hole: a message that left out what a proof rests on gave a report with one axiom too few. The design closes it (D5); it must have its own test.

**Recommendation.** Build it, with one processor as the default until the tests and the review are done, then four.

## What was measured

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
| **Copies that check a chunk and send candidates** | `src/lib/copies.fs` as it is; the same checks in the same order of slots; small memory | one new trusted word in the kernel (D5); the first process still writes everything |

## Decisions

**D1. Write ahead.** The first process finds, writes and feeds constants as today but leaves their slots *open*. An open slot is neither accepted nor usable: every look-up refuses it.

**D2. A copy for each chunk.** After a chunk of steps (400 in the trial) it forks a copy with `copy-start`, at most N at once, and goes on writing. The first process has one thread and has run no code of any file.

**D3. What a copy does.** The slots below its chunk that are still open it takes *as assumed*, in its own memory only, with the word that the elaborating copy uses for imports today. It does so step by step: taken 400 at once, the visible set refuses, because an early step looked up a name that a later one declares (found in the trial). Then it checks its chunk with the ordinary words.

**D4. What it sends.** For each step the *candidate*, which is what a check hands to the publisher today: slot, outcome, what it depends on, the look-ups with their answers, shape, recipe. Only "accepted, without a warning" is sent as such. For all else it sends "look yourself". That includes a look-up of a name that the check itself made, whose number means nothing elsewhere.

**D5. What the first process does.** It takes the chunks in the order of slots.

1. The whole message is read and tested *before* anything is published: the chunk's number, every slot in turn, all counts, the end mark, nothing after it. (The trial published while reading; it stopped at a bad end, but late.)
2. **The candidate has a fingerprint.** The copy computes a 64-bit hash over the candidate *itself* (dependencies, look-ups with answers, shapes, span, recipe, warnings), not over what it wrote. The first process computes it again over the candidate it has filled in. This closes the hole found in the trial: with it the run that left out the dependencies stopped with status 5,
   and all 12,592 candidates of `New2` agreed. The axioms are not in it: the copy does not know those of assumed slots, and the first process forms the union itself. Comparing the dependencies with the look-ups does *not* work: in most steps the kernel looked at a constant without depending on it (M, `t3`).
3. The candidate goes through the one publisher there is (`lf-env-hand-over-at`), which asks again: each dependency accepted and below, axioms the union of theirs, name new, kind right.
4. The library's visible set grows by the step, and its rule (iv) asks each look-up again and compares the answer.

**D6. Everything else is checked here.** No message, a message that fails a test, a limit, "look yourself": the first process checks those steps itself with today's words. A refusal, a warning and an unknown are therefore always found and worded by the first process.

**D7. A refused import.** Today nothing that uses a refused constant is written. Written ahead, it is there already. So on the first refusal the helpers' way is given up: for one file the checking copy ends and a new one is forked that works without helpers; for a list see the open question. No import was refused in the trial, so this is not measured.

**D8. Unsafe and partial constants** ([ADR 0027](0027-unsafe-imports.md)): all chunks are drained first, then they are checked here as today.

**D9. One budget.** N counts files' copies and helpers together; a file that is ready goes first. The checking copy of a single file gets all N.

**D10. Only where no file's code ran.** `--final`, `--kept` and `--all` have such a process. Plain `elab FILE` checks its imports in the process that ran the file's code; it gets no helpers, and `--jobs` with it says so and stops.

## What a verdict rests on

*Induction over slots.* Say all steps below slot d are published as the serial run would. The copy checked d in a memory forked from this process, with slots of the same numbers and the same content, and a check sees only slots below its own. A slot assumed there is either accepted here by the time d is published, or the publisher refuses d's candidate. So d's check saw what the serial check would see.

*What is trusted in addition:* `fork` and pipes of the system; `copies.fs` (one message from the copy of that item and number, whole and once), already trusted for files since ADR 0025; the words that write and read a candidate. The boundary moves by those last words, E 80 lines.

*What cannot be found out:* a copy whose kernel is broken in memory and says "accepted". The same holds for the first process today.

*What a file's own code may reach.* It runs in its own copy. No other process can read a helper's memory or open its pipes (ADR 0025). As the same user it can end a helper: then D6 applies.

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

Not tried: a wrong proof or a refused import with helpers, a helper ended from outside, unsafe constants, several files' copies beside helpers, six helpers.

## The same for every N

Steps, verdicts, axioms, messages and counts are the serial run's, by the induction and D6; equal in all trial runs. The rows of `--kept` are written by the first process in the order of slots. The two lists of proofs written for `New2` without helpers and with four were equal byte for byte. Not the same: times, memory, and which process made a check.

## Slices

| | What | A user runs | Size, E |
|---|---|---|---|
| 1 | One file, `--final`: write ahead, chunks, candidates, D5 to D8 | `elab --final --jobs 4 FILE.lean` | 350 lines, 450 of tests |
| 2 | A list, one budget for files and helpers (D9) | `elab --all LIST --jobs 4` | 120 lines, 200 of tests |
| 3 | `--kept`, alone and with a list | `elab --kept --jobs 4 FILE.lean` | 40 lines, 120 of tests |
| 4 | The default N, after the owner's yes | `elab --final FILE.lean` | 20 lines |

**Words that exist:** `copies-init copy-start copies-now copies-next copy-message copy-done copies-limits!`; `kss-stepped kss-checks kss-set-grow`; `lf-env-begin-in lf-env-run-check lf-env-depend lf-env-look! lf-env-hand-over-at` (the snapshot's loader fills a candidate the same way); `ks-assuming`, `library-set+`; slabs for steps, chunks and messages.

**Words needed:**

- `src/kernel/env-told.fs`, new: `candidate-tell ( slab -- )`, `candidate-hear ( d set reader -- outcome fault? )`, `candidate-whole? ( reader -- flag )`, `candidate-print ( -- h )` on `src/lib/hash64.fs`. The loader's `fill-looks` and `fill-deps` and these become one pair of words.
- `src/kernel/env-session.fs`: `kss-add-open ( xt set -- first n outcome )`; the set grows to the end of the step and not of the input (the trial used a variable; the product passes it).
- `src/lib/`: a reader of cells from a message with a bound, unless `message.fs` or `slab.fs` has one when slice 1 begins.
- `src/bridge/ahead.fs`, new: the steps written ahead, chunks, drain. State in one record of the session, no variables. `session.fs` has 787 lines and gets only the call.
- The closure's question "do you have it?" must ask whether the slot is published, not whether it exists.

**Tests.** N = 1, 2, 4 and chunks of 1, 7 and 400 give the same report; a wrong proof, an unknown and a refused import in the first, a middle and the last chunk; a block, a quotient, an unsafe constant at a chunk's edge; a copy ended by each limit; malformed messages, cell by cell; no process left behind; Lean's verdicts on the same files. The 1.0 and 0.7.3 hosts.

**Planted faults** (`tests/mutants/`): each row of the table above; the fingerprint not compared; an open slot usable; chunks published out of order; "look yourself" taken as accepted; a warning not sent.

## Open questions

1. *A refused import in a list* (D7). Recommended: go back to the last point where all chunks were published and go on without helpers. The session has marks for its input; whether its environment can go back over open slots must be read by the reviewer before slice 2. If not, the library process starts again without helpers.
2. *The default.* Recommended: 1 until slice 3 is merged, then 4: six bring little more, and the machine stays usable.
3. *The size of a chunk.* Recommended: by the size of the terms and not by the number of steps, small at the end, so that no helper works alone at the end. Not tried.
