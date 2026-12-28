# ADR 0030: constants go from Lean's data to the kernel without being written as text

Approval status: proposed 2026-12-28. Nothing of it is built in the product; a trial was made on a private copy and counted. Gate: import (how the checker gets what it checks). It needs an independent review and the owner's yes before any code reaches `main`.

## For the owner, in plain words

**What happens today.** When `elab` checks a constant, our program first walks through Lean's data for it in memory. It writes each piece as a line of text, the same text that Lean's exporter `lean4export` writes (`{"ie":7,"app":{"arg":3,"fn":5}}`).
Then, in the same process, our reader of export files parses that line and puts the piece into the kernel's input. The text is made and thrown away at once. We did it so because the reader existed, was tested, and checks its input with care.

**What would change.** The walk stays as it is. Names, universe levels and expressions would go into the kernel's input directly, through the same words that the reader itself calls at its end. A declaration's own line (its name, kind, parameters, type and value) stays text.

**What you would gain.** About 7 to 8 % less processor work for a list of Mathlib files (counted in instructions, table below), 4 to 10 % for the part of a single file after its import, 8 % for a small theorem over Mathlib. No less memory and no more. It is below the 10 % that was agreed as the mark for a step, but it is the largest one found that needs no machine code. A run that takes proofs of the imports from an earlier run (ADR 0029) gives fewer constants to the kernel, so it will gain less; that was not counted.

**What you can still rely on.** The kernel checks everything as before; no rule of it changes. What changes is how it is told *what* to check. A mistake here could not make a false statement true for the kernel, but it could make the kernel check *another* statement than Lean has. That is the danger, and the tests below are about it.

**What is recommended.** Build it, with the text way kept for `--final` and the byte-for-byte comparison of the two ways as a standing test. If you would rather have one way only, leave it as it is: nothing is wrong today, it is only slower.

## Which checks the text gives us today, and what becomes of each

The text does not check the walk through Lean's data (`src/bridge/export.fs`): both ways begin with it, so a mistake there is in both. It checks the writing and the reading, which the direct way does not have. What the reader refuses today:

| The reader refuses | In the direct way |
|---|---|
| a reference to a piece not given yet | the walk gives only numbers it got back itself; the store words check a number again (`expr-make`, `level-valid?`, `name-valid?`) |
| the name without a component, as a constant, a level parameter or the type of a projection | **must be asked anew.** The first trial forgot it, and *no test noticed*; a test for each of the three comes first |
| text that is not UTF-8, in a name or a string | asked anew, with the same word (`utf8-valid?`) |
| a number beyond 32 bits (an index, a number in a name) | asked by the store words; for a projection's index asked anew |
| more memory than the stage may use | the same words (`names-kept`, `levels-kept`, `exprs-kept`) |
| an unknown kind of expression, a damaged object | the walk, as today |
| a missing or an unknown field, bad JSON, a line that is too long | cannot arise: there is no text |
| all that concerns a declaration (heights, group marks, duplicate names, blocks) | unchanged, as its line stays text |

The writer turns an unknown binder kind into `default` today; the direct way does the same, so that the two stay equal.

## Do `--final` and the dumps still need the text?

- **Between two processes, yes.** In a final run and in every run where another process checks the file, the file's own declarations are handed over as export lines (`src/bridge/units.fs`, ADR 0025 D14, D17). They have to be bytes of some form; the text is one that is documented and that `check` reads. It stays.
- **For a second program, yes.** `check FILE`, the export files of the tests and the writer of a module's export are text and stay. Another checker can read them. The lines that `elab` makes inside one process were never seen by another program, so nothing is lost for one.
- **For the imports in `--final`: not needed, but recommended.** A final run would keep the text way for everything. It is the run for a finished proof, where time matters least. The text way then stays in daily use, and a final run after an ordinary one checks the same constants by the other way. That is a second opinion on the *verdict* only: a difference that changes no verdict stays hidden (see the planted fault below), which is why D5 compares bytes.

## Decisions proposed

- **D1** Names, levels and expressions go from the walk to the stage through the words that the reader's handlers use. No new way into the kernel: the stage, its limits, its sealing and its roll-back are the ones of today.
- **D2** One walk, two ends. `export.fs` hands each piece to a *taker*: the line writer, or the stage. There is no second walk that could go another way.
- **D3** Declarations stay lines. They are few, their checks are the many ones, and their references are looked up in the maps that both ways fill.
- **D4** The text way stays built in: for `--final`, for units between processes, for exports, and behind a switch for tests.
- **D5** The two ways must give the *same bytes*. They number the pieces in the same order, so all that the stage holds after a step can be compared byte for byte, not only the verdicts. A test does this over the pinned fixtures, and the nightly run over some Mathlib files, one command for each: under `--all` what a process begins with depends on timing (below), so there the bytes of two runs differ even without a change.

## Evidence so far

Trial: private clones below `.claude/work/speed/profile4/` of the main checkout (`x5.py` makes the change on 2bf979571 with 70c0e7b55, a small step left out since; `hook.py`, `hash.sh` the comparison). 2026-12-28, gforth-fast, one job, other work on the machine, so instructions were counted and no seconds.

| Instructions | text (today) | direct | |
|---|---:|---:|---:|
| the 47 files of `Mathlib/Logic`, `--all --compare-all` | 2,897.6 G | 2,694.5 G | -7.0 % |
| 20 other files of Mathlib, the same way | 10,378.4 G | 9,557.1 G | -7.9 % |
| a small theorem over Mathlib, `--trust-imports` | 200.6 G | 184.3 G | -8.1 % |
| `Mathlib/CategoryTheory/Core.lean`, after the import | 69.5 G | 66.3 G | -4.5 % |
| `Mathlib/Algebra/Order/BigOperators/Group/List.lean`, after the import | 30.4 G | 27.6 G | -9.1 % |
| `Mathlib/Analysis/Convex/Radon.lean`, after the import | 81.6 G | 73.3 G | -10.3 % |

- The reports of the 67 files (3,744 declarations, all status 0) are equal but for times and memory. The memory of each of the 67 processes is the same within 1 MB.
- **Byte for byte.** After every step a hash of all that the stage holds (names, levels, expressions, lists, literals, maps, declarations) was written by both ways. Equal in all 652 steps of `List.lean` and all 3,531 of the small theorem with its imports checked. The first of these files has every one of the 15 forms of piece (`imax` 4 times, `letE` 11, projections 90, strings 78). Hashes of 32 bits for each part, so equality is strong evidence and no proof.
- **Over the 47 files with `--all`: 51,250 of 53,318 steps equal, the other 2,068 not decided by this.** They belong to 22 of 95 processes, in which the file's process began over a library that already held some constants more or fewer. That depends on timing: the *text* way, run twice, differs from itself in the same manner, in 20 of 95 processes. In the 22 the file's own declarations, kept apart for the comparison with Lean's, are equal byte for byte, and each step gave as many names, levels and expressions; the numbers inside the pieces could not be compared, as they count from another base.
- **Verdicts are not enough.** A planted fault that loses the binder kind of every `forall` left the whole printed result for `List.lean` as it was, word for word. The comparison of bytes showed it in all 652 steps.
- The tests of `tests/bridge` for the session, the stage, questions, units and comparison, and `tests/cli/elab.fs`, passed on the first form of the trial, which let the anonymous name through. The comparison ran on the mended form, the counts on the first; the difference is one comparison with 0 for a constant, a parameter and a projection.

**Not tried:** `--final`, more than one job, Physlib, the objects that a hostile file makes, Gforth 0.7.3, all of Mathlib.

## What could go wrong

- *A piece is stored otherwise than Lean has it* (two arguments exchanged, a flag lost). D5 finds it for every form of piece that the compared constants have. Each form gets a planted fault: exchanged function and argument, exchanged type and body, `lam` for `forallE`, a dropped level, an anonymous constant name.
- *A form that Mathlib does not have* (a damaged object made by a file's own code). Unit tests with made objects, for each row of the first table, run through both ways.
- *A number out of step.* If the direct way refused a piece halfway, later numbers would be wrong. The first refusal ends the step, which is rolled back whole, as today.

## Alternatives

- **Leave it.** Nothing to review, nothing gained.
- **Make the text cheaper** (a binary form of the same records): a new format to specify and test, for part of the gain. Not proposed.
- **Direct also for declarations.** Little more to gain, as they are few, and most of the reader's checks would have to be written again. Not proposed.
- **Let the kernel read Lean's objects itself.** Lean's own kernel does. Ours would then depend on the form of Lean's objects in memory, which only the untrusted part knows today. Not proposed.
