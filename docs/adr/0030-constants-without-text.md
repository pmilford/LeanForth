# ADR 0030: constants go from Lean's data to the kernel without being written as text

Approval status: accepted 2026-12-28, gate: import (how the checker gets what it checks), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Library facts passed directly, checks on several processors, cheaper checker steps and new spellings (2026-12-28)": the merge, once the full tests of the batch are clean; building was approved earlier that day. Rewritten the same day after an independent design review (verdict on the first draft: change first). The second look says: build, once its points S1 to S4 stand in this page (worked in, same day) and the owner has said yes. The count that decides was made the same day (6.9 % less, below), and the step was built on branch `tr-speed-7`.

## For the owner, in plain words

**What happens today.** When `elab` checks a constant, our program first walks through Lean's data for it in memory. It writes each piece as a line of text, the same text that Lean's exporter `lean4export` writes (`{"ie":7,"app":{"arg":3,"fn":5}}`).
Then, in the same process, our reader of export files takes that line apart, fills a small record with fixed fields (kind: application; function: 5; argument: 3), and hands the record to the word that checks it and puts it into the kernel's input. The text is made and thrown away at once. We did it so because the reader existed, was tested, and checks its input with care.

**What would change.** The walk would fill that same record itself. The text in the middle falls away; everything behind it stays the same code: the words that take the record, their checks, their limits and their reasons for a refusal. This is for names, universe levels and expressions. A declaration's own line (its name, kind, parameters, type and value) stays text.

**What you would gain.** 7.7 % less processor work for a small theorem over Mathlib (counted in instructions). For lists of Mathlib files somewhat less than the 7 to 8 % that the first draft's form gave. With kept proofs (`--kept`) the first draft's form still gave 10 % for the small theorem, but only 2 % for one file of Mathlib. Memory stays the same. It is below the 10 % that was agreed as the mark for a step, but it is the largest step found that needs no machine code.

**What you can still rely on.** The kernel checks everything as before; no rule of it changes. What changes is how it is told *what* to check. A mistake here could not make a false statement true for the kernel, but it could make the kernel check *another* statement than Lean has. That is the danger, and most of this page is about it.

**What is recommended.** Build it in this form, with the text way kept for `--final`, and with a standing test that compares what the two ways give the kernel byte for byte. The first step after your yes is a count, not the finished code: if the gain is below 5 %, we stop there ("The count that decides"). If you would rather have one way only, leave it as it is: nothing is wrong today, it is only slower.

## Decisions proposed

- **D1 Join at the reader's record.** `src/import/ndjson.fs` works in two halves: JSON to a record (`export-kind`), then `export-deliver` and `and-define`, which run the record's handler (`put-app`, `put-param`, ... in `stage-records.fs`), count the record and enter its number in the reader's map. Only the first half is the text's.
  The direct way fills the record and calls the second half. No handler is written twice, and there is no new way into the kernel: the stage, its limits, its sealing and its roll-back are those of today.
- **D2 The reader's checks of a reference become shared words.** That a number is known, and that a name is not the anonymous one, is asked today inside `ref-of` and `name+-of`, which start from a JSON value. Each is split into "the number in the text" and "look the number up, or refuse with `bad reference`"; both ways call the second part.
- **D3 The walk's own number is given, never assumed.** The reader's map takes the number that the walk gave the piece, as it takes the one in the text. So a later reference means the piece of that number, or is refused.
- **D4 One walk, two ends.** `export.fs` gives each piece to a *taker*, the line writer or the stage. The taker is chosen once, when a run starts, from a table with a word for each kind of piece; no word asks for itself which way it is. It is let go when the run ends, after a THROW too. The words that fill the record live beside the reader in `src/import/`, one for each kind, and give an outcome.
- **D5 A constant's levels.** In the record they are a list inside the JSON text, which the direct way does not have. The record gets one more field, the finished list of levels (a tuple of the stage), which the text way leaves unset; `put-const` takes it when it is there and else makes it from the JSON, by the same checked words (`tuple-add?`).
  So constants also pass their handler. (In the first trials a constant went past the handler to the store word; the count that decided and the finished code have this form.)
  - *Order:* first all pieces of the levels are handed over, then the list is made, then the record is filled in one go, then the handler runs. A set of the stage builds only one tuple at a time, and pieces handed over in between use the same record. For all 16 kinds a record is filled only after its last part has been handed over.
  - *Unset is -1*, as `record-unset` leaves every field; `put-const` compares with that. (0 is the number of a list.) No member of the JSON writes the field, so a text cannot set it.
  - *The words that fill the record take a stage*, not any reader: `ndjson-count.fs`, `ndjson-emit.fs` and `checker-input.fs` read a constant's levels from the JSON and must never get such a record.
- **D6 Each piece counts as a line** (`line-counted`), as its text does today. Then a declaration's kept line number is the same in both ways too (it differed in the first trials; compared since, below).
  There is one shared entry in `ndjson.fs` for a filled record. It asks what the reader asks before a line of text: that no handler is running (`export-idle`), and that the metadata came first. It counts the line, which also moves the record's generation; nothing else may move that a second time.
- **D7 Declarations stay lines.** They are few, their checks are the many ones, and their references are looked up in the maps that both ways fill.
- **D8 Only the kernel session's step goes direct at first.** `staged-cinfos` (`src/bridge/staged.fs`), the second user of the walk, stays text. It is on the trust boundary for two other answers (which constants a declaration names, and that it equals Lean's), and it holds only a file's own constants, so it can gain little.
  The session's *base* (`base-line` in `src/bridge/session.fs`: the quotient's constants and `Eq`), a third user of the walk, stays text too; it is written once for a session.
- **D9 The text way stays built in:** for `--final`, for what one process hands to another, for exports, and behind a switch for tests.
- **D10 The two ways must give the same bytes and the same refusals.** See "The standing test".

## Which checks the text gives us today, and what becomes of each

The text does not check the walk through Lean's data (`src/bridge/export.fs`): both ways begin with it, so a mistake there is in both. It checks the writing and the reading.

| Today | In the direct way |
|---|---|
| a reference to a piece not given yet is refused | the same question, shared (D2) |
| a piece given twice | as with the text: the map takes the later number, which means the same piece, so the term is right and one record too many is counted |
| a piece under another number than its own | the same map, with the walk's number (D3) |
| a record read while a handler runs, or before the metadata | the same two questions, in the shared entry (D6) |
| the anonymous name as a constant, a level parameter or the type of a projection is refused | the same question, shared (D2). The first trial forgot it, and *no test noticed* |
| text that is not UTF-8, in a name or a string, is refused | **must be asked anew**, by the same word (`utf8-valid?`) |
| a natural number's digits are in their one proper form | not asked: they always come from our own `nat>decimal`. A test holds this |
| a number beyond 32 bits is refused, with its reason | the same handler. (A projection's index that is no small number is refused by the walk, as today) |
| more memory than the stage may use | the same handler |
| an unknown kind of expression, a damaged object | refused by the walk (`expr-shaped?`), as today; nothing is put in place of such a kind |
| a binder kind other than Lean's four | refused by the walk, as today, and **asked again where the piece is given** (`info-in`, review M1 of 2026-12-28): the kind is added to the node's tag, so that a `fun` of kind 4 would be stored as a `forall` |
| the reason of a refusal ("number beyond 32 bits", "bad reference", ...) | the same, except that text faults cannot arise |
| the names of constants noted when a stage continues another (`put-const-noted`) | the same handler (D5). No stage of the bridge continues another today |
| a missing or unknown field, bad JSON | cannot arise: there is no text |
| a line of at most 65,536 JSON tokens | **falls away.** A constant with 66,000 levels is refused as `full` by the text and taken by the direct way; the memory limit still holds. No wrong verdict can come of it, but `--final` would refuse such a constant |
| all that concerns a declaration (heights, group marks, duplicate names, blocks) | unchanged (D7) |

## Do `--final` and the dumps still need the text?

- **Between two processes, yes.** In a final run and in every run where another process checks the file, the file's own declarations are handed over as export lines (`src/bridge/units.fs`, ADR 0025 D14, D17). They have to be bytes of some form; the text is one that is documented and that `check` reads.
- **For a second program, yes.** `check FILE`, the export files of the tests and the writer of a module's export are text and stay. The lines that `elab` makes inside one process were never seen by another program.
- **For the imports in `--final`: not needed, but recommended.** It is the run for a finished proof, where time matters least. The text way then stays in use, and a final run after an ordinary one checks the same constants the other way. That is a second opinion on the *verdict* only. A difference that changes no verdict stays hidden, so the weight lies on the standing test.

## The standing test

It is part of the first slice. The order: the count that decides, on a trial; then the tests of refusals; then the finished code.

1. **Bytes.** After each step everything that the stage holds is compared between the two ways: names, levels, expressions, lists, literals, maps, declarations, and also the lines, the table by name, the count of metadata and the reader's counters. With D6 no difference is expected. If one is found, either its reason is found and written here and in the test, or the step stops; it is never added to a list quietly.
2. **On two kinds of stage:** a fresh one, and one that *stands on a base*, as a session's step does. The reviewer's first version had wrong numbers in constants; made objects in a fresh stage were all equal, and the first real run refused `Nat`. As `staged-cinfos` and the session's base stay text (D8), the test makes a fresh stage of its own and reaches it by the switch of D9.
3. **Refusals.** For made objects, sound and damaged, the outcome and the reason are equal in both ways: every row of the table above, one test for each place where the anonymous name is refused, and the one known difference (the token limit) stated as such. Mathlib cannot show any of this.
4. **Planted faults** in `tests/mutants/`: one for each of the 16 kinds of record (function and argument exchanged, `lam` for `forallE`, a dropped level, a lost binder kind, ...), one for a wrong number, one for each check asked anew, and one for a piece handed over twice.
   That last one gives the right term and no refusal, so no verdict and no refusal can show it. What finds it is the comparison of the reader's counters and lines (item 1).
5. **Where it runs:** over the pinned fixtures in the tier, and each night over some files of Mathlib, one command for each. Under `--all` what a process begins with depends on timing, so there the bytes of two runs differ even without a change.
6. **What it cannot show:** a fault in the walk, which both ways share. The test's own text says so. The walk is tested as today, against `lean4export` and pinned Lean.

## As built (branch `tr-speed-7`)

- `src/import/pieces.fs`: a word for each kind of piece, which fills the reader's record and hands it over (`record-begin`, `record-given` in `ndjson.fs`; the shared look-ups are `ref-in` and `name+`). `src/bridge/export.fs`: the two takers, `line-taker` and `stage-taker`; `bx-direct` chooses the second for one run, `bx-end` and, after a THROW, `bx-let-go` let it go.
- `src/bridge/session.fs`: the kernel session's step goes direct, unless `ks-text!` was given `true`; `elab --final` gives it.
- **The count that decided** (instructions, gforth-fast, one job, `--all --compare-all`, both sides on 54e122b47, the trial with D1 to D8; the finished code takes the same for the small theorem, 185.8 G):

| Instructions | text | without text | |
|---|---:|---:|---:|
| the 47 files of `Mathlib/Logic` | 2,907.6 G | 2,737.0 G | -5.9 % |
| the 20 other files | 10,417.1 G | 9,662.1 G | -7.2 % |
| **all 67 files** | **13,324.7 G** | **12,399.1 G** | **-6.9 %** |
| the small theorem, `--trust-imports` | 201.3 G | 185.8 G | -7.7 % |

  The reports of the 67 files are equal but for times and memory.
- **With kept proofs** (`--kept`, the number for the owner), the same 67 files, instructions, the reports equal again:

| Run | Text | Without text | |
|---|---:|---:|---:|
| first (nothing kept yet) | 12,711.8 G | 11,879.5 G | -6.5 % |
| second (over the kept proofs) | 5,065.2 G | 4,758.8 G | -6.0 % |

- **Every step of the 67 files staged both ways** (`make two-ways-mathlib`'s way, 2026-12-28, at 5557f7ec4): 144,257 steps, none different.
- **The standing test** has two parts. `tests/bridge/two-ways.fs` gives made objects, sound and damaged, both ways to a fresh stage and to a step on a base. `tests/elab/two_ways.py` (`make test-two-ways`; for Mathlib `make two-ways-mathlib`) runs whole files and stages *every step twice in the same process*, without text, then given back and as text. So both begin with the same stage, and what a process holds when it begins no longer matters under `--all`. Both compare exact bytes and not hashes: records, texts, maps, declarations, lines, the table by name, counters, and the reason of a refusal.
- The only difference found is the one stated above, the line's room for tokens. A text that is not UTF-8 is refused without a reason in both ways, as the writer of the text refuses it, not the reader.
- **Little memory and a heap that refuses** are in `tests/bridge/two-ways.fs` too, in a small form: 12 limits on each of the two kinds of stage, from too little to enough, with equal outcomes and bytes; and each of the first 39 heap requests of a reading refused, each way ok or `full`. The reviewer swept 120 limits and 59 requests by hand, with the same answers. Two faults of the reviewer's are seen by neither sweep, and neither can let a constant in: with the outcome of `tuple-start` thrown away the constant that needs the list is refused later (as `invalid`, not `full`), and `record-given`'s `and-define` asks the heap for nothing, as the walk's numbers are always the next ones.
- 36 planted faults (`tests/mutants/faults.d/tr-speed-7.toml`), at least one for each of the 16 kinds, and 6 more after the review of 2026-12-28 (the binder kind, asked in the walk and for the piece; no write into the record of a handler that runs); all are caught.

## Evidence before the building

All of 2026-12-28, gforth-fast, one job, other work on the machine, so instructions were counted and no seconds. None of the trials is code to merge.

**The form proposed here (D1), by the reviewer**, on a private copy (`review-adr30-evidence/alternative.patch` below `.claude/work/speed/` of the main checkout). It differs from this page in D5, D6 and D8.

| Instructions | text (today) | first draft's form | the record (D1) |
|---|---:|---:|---:|
| a small theorem over Mathlib, `--trust-imports` | 200.62 G | 184.28 G (-8.1 %) | 185.18 G (-7.7 %) |
| `Mathlib/CategoryTheory/Core.lean`, whole run | 283.99 G | 280.87 G (-1.1 %) | 281.04 G (-1.0 %) |

The kernel's input was equal byte for byte in all 3,531 steps of the small theorem, by the first draft's hashes, which leave out the lines, the table by name and the counters. The reports were equal but for times.

**The first draft's form**, in which the walk called the stage's store words itself (`profile4/x5.py`, on 2bf979571 with 70c0e7b55, a small step left out since). These files were not run again with D1.

| Instructions | text (today) | first draft's form | |
|---|---:|---:|---:|
| the 47 files of `Mathlib/Logic`, `--all --compare-all` | 2,897.6 G | 2,694.5 G | -7.0 % |
| 20 other files of Mathlib, the same way | 10,378.4 G | 9,557.1 G | -7.9 % |
| `Mathlib/CategoryTheory/Core.lean`, after the import | 69.5 G | 66.3 G | -4.5 % |
| `Mathlib/Algebra/Order/BigOperators/Group/List.lean`, after the import | 30.4 G | 27.6 G | -9.1 % |
| `Mathlib/Analysis/Convex/Radon.lean`, after the import | 81.6 G | 73.3 G | -10.3 % |
| the small theorem with `--kept`, first run | 291.62 G | 257.89 G | -11.6 % |
| the same over 272 kept proofs | 187.55 G | 168.59 G | -10.1 % |
| `List.lean` with `--kept`, first run | 189.59 G | 182.72 G | -3.6 % |
| the same over 190 kept proofs | 172.46 G | 168.36 G | -2.4 % |

(The rows with `--kept` are the reviewer's, on the branch `tr-kept-3`.) D1 should give a little less than these, by about the difference of the first table. D8 takes away a part that was not counted alone, as these runs had `staged-cinfos` direct too.

- The reports of the 67 files (3,744 declarations, all status 0) are equal but for times and memory; the memory of each of the 67 processes is the same within 1 MB.
- **Bytes of that form:** equal in all 652 steps of `List.lean` and all 3,531 of the small theorem with its imports checked. Hashes of 32 bits for each part, so equality is strong evidence and no proof. Over the 47 files with `--all`, 51,250 of 53,318 steps were equal and 2,068 not decided: in 22 of 95 processes the file's process began over a library that held some constants more or fewer, which depends on timing; the text way run twice differs from itself so, in 20 of 95.
- **Verdicts are not enough.** A planted fault that loses the binder kind of every `forall` left the whole printed result for `List.lean` as it was, word for word. The comparison of bytes showed it in all 652 steps.
- **Why the first draft's form is not proposed.** It wrote the handlers a second time, and lost a check so. And it dropped the walk's number. With a fault planted in the walk's end that hands each application over twice, the constant `((f a) b) c` became `(f a) (f a)`: another term, and no refusal. The reviewer's form refused it, but only because of that trial's shortcut for constants, which counted past the map. With D5 the map gives the right term, as with the text (the second look, by reading; not run).
- **Damaged objects** (the reviewer's cases: names, levels, bound variables, binder kinds, strings, numbers, cycles, memory limits, refused heap requests): the text and both forms gave the same outcomes, but for the token limit. The objects were made in memory; no module file was forged. The reviewer ran D1's form on them before a one-line repair of constants, and not again after it.

**Not tried at that time:** D5, D6 and D8 as written here; D1 with `--kept`, with `--all`, and on the steps of `Core.lean`; `--final`, more than one job, a forged module file, Physlib, Gforth 0.7.3, all of Mathlib, the project's test suites on D1.

## The count that decides

It comes **first**, after the owner's yes and before the tests and the finished code are written, so that a step that gains too little costs little.

- **What is counted:** a trial on a private copy that has D1 to D8 as written here, against the text way on the same commit. gforth-fast, one job, instructions, the 47 files of `Mathlib/Logic` and the 20 others of the table above, run as there (`--all --compare-all`).
- **The number that decides:** the sum over all 67 files. Below 5 % less, the step is left out. The first draft's form gave 7.7 % (13,276.0 to 12,251.6 G). The reviewer expects 6.5 to 7 %; that is an estimate.
- **Beside it, in the summary for the owner:** the same 67 files with kept proofs (`--kept`, the second run). It will be lower: over kept proofs the first draft's form gave 2.4 % for one file of Mathlib and 10.1 % for the small theorem.
  [ADR 0029](0029-kept-results.md) makes kept proofs the default way of `elab`. If they are the default when the count is made, the owner decides on this second number, and the 5 % decides nothing by itself.

## What could go wrong

- *A piece is stored otherwise than Lean has it* (two arguments exchanged, a flag lost). The standing test compares bytes, and each kind of record has its planted fault.
- *A form that Mathlib does not have* (a damaged object made by a file's own code). The tests of refusals with made objects, through both ways.
- *A number out of step.* The walk's number goes into the map (D3), and the first refusal ends the step, which is rolled back whole, as today.
- *Something left in the record from the piece before.* `record-unset` clears it before each piece, as the reader does before each line, and the generation of the record moves on, so that no list of an earlier line can be read.
- *The gain is smaller than counted.* The next section.

## Alternatives

- **Leave it.** Nothing to review, nothing gained.
- **The walk calls the stage's store words itself** (the first draft). 0.4 points more for the small theorem, for a second copy of the handlers and their checks. Not proposed.
- **Make the text cheaper** (a binary form of the same records): a new format to specify and test, for part of the gain. Not proposed.
- **Direct also for declarations.** Little more to gain, as they are few, and most of the reader's checks would have to be written again. Not proposed.
- **Let the kernel read Lean's objects itself.** Lean's own kernel does. Ours would then depend on the form of Lean's objects in memory, which only the untrusted part knows today. Not proposed.
