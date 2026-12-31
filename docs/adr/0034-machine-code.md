# ADR 0034: LeanForth turns Forth code into machine code itself

Approval status: accepted 2026-12-29, gate: kernel (what an ordinary run's verdict rests on), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batch four: a LeanForth that stays loaded, machine code, two classes of the comparison, twelve spellings; Gforth 1.0.2 (2026-12-29)": the merge once the full tests of the batch are clean, and the checker's words as machine code in ordinary runs. With `--final` too, by the owner's words of that day ([amendment](#amendment-2026-12-29-the-checker-as-machine-code---final-too)). Proposed 2026-12-28, building approved by the owner the same day. Independent design review 2026-12-28: build with changes, all taken over ([review](../development/design-reviews/2026-12-28-machine-code.md)).
How it works, an example, files and tests: [MACHINE_CODE.md](../design/MACHINE_CODE.md).

## For the owner, in plain words

**Today.** Lean's elaborator and tactics ("Lean's functions" below) reach us in Lean's small intermediate language, as part of the seeds; we turn them into Forth, and `gforth-fast` runs that. No Lean program runs. Gforth makes good machine code for a straight run of words. What stays slow lies between the runs: each call and return costs 11 instructions, and values go through the stack in memory around every one.

**What changes.** A generator of our own, written in Forth, reads the finished bodies of our colon words, and later the same intermediate language, and writes x86-64 machine code for them with Gforth's own assembler. No C compiler and no download. Where it cannot, the Forth word runs.

**What you gain** (whole runs of two files of Mathlib, imports believed, trial): our words outside the checker 20 to 24 % fewer instructions, with Lean's functions 32 to 35 %, with the checker's words 38 to 44 %. Over 47 files of `Mathlib/Logic` with imports checked, all three together took 1,128 G instead of 2,566 G. (`--final` gains as much since the amendment below.)

**What it costs.** About 2,000 lines of new Forth that must be right about each primitive, for one processor and one build of Gforth. Everywhere else LeanForth runs as today, at today's speed.

## Decisions

- **G1 The Forth word is the definition,** for our own words: the machine code is made from its finished body. For Lean's functions the reference is today's emitter, which stays; both are made from the same text and compared in tests. A word that the generator does not fully understand stays threaded.
- **G2 Only on an engine that it recognises,** by the bytes of every primitive it replaces, and after a self-test. Otherwise threaded code, and one line in the report.
- **G3 Three slices:** (1) our words outside the checker, (2) Lean's functions and the runtime's words, (3) the checker's words. Until slice 3 the checker, with the library words that it calls, runs threaded. Each slice starts when the one before has passed all suites both ways.
- **G4 (changed by the amendment below) `--final` loads no generator, in any process.** The process that checks there is a copy of one that has run Lean's start-up functions, so a rule for the checking copy alone would promise too much.
- **G5 A switch turns it off:** `--no-machine-code`. The report says when it could not be used.
- **G6 Kept results know the mode, from slice 1.** It is part of the store's name. A run with the switch believes nothing that a run with the generator kept.
- **G7 No generated code is stored or downloaded.** It is made in each run.
- **G8 Gforth's own assembler writes every instruction** (the owner's decision, 2026-12-28). An exception, even for a part, is his to grant.
- **G9 `check` does not load the generator before slice 3,** and then only for long runs: a small `check` takes 0.43 s, and generating takes about 0.5 s.

## Trust: what could go wrong, and what then

| Command | The last check runs in | What ran in that process, or in the one it was copied from |
|---|---|---|
| plain `elab` | the only process | Lean's start-up functions, the file's code, the checker |
| `--kept`, `--all`, `--jobs`, and `warm` | a second copy; imports in the parent | Lean's start-up functions; not the file's code |
| `--final` | a second copy | the same as for `--kept` |
| `check` | the only process | the checker alone |

**A wrong answer** outside the checker gives an error or a proof that the checker refuses. It can also elaborate a statement to a *different* true statement, or print a wrong report, as a fault in today's code could. The guards are the comparison with Lean's own module files (`--compare`) and `--no-machine-code`.

**A stray write** is the real danger. In the first two rows wrong machine code could change the checker's tables, and nobody would notice in that run. That is so today: the threaded code writes to objects by address without asking. What is new is a second translator that can make such mistakes. Not proposed: write-protecting the checker's memory while other code runs; the two take turns many thousand times in a file.

**The bridge** (`src/bridge/`), which hands terms to the checker and tells its answer, is among the words of slice 1.

**Slice 3** makes the generator part of what a verdict rests on. A wrong translation could then make a run accept a false proof; one with `--no-machine-code` would not. That sentence belongs in the user's documentation. Before the question about `main`:
1. All kernel tests, forged and mutated proofs included, run both ways.
2. The recorded exports and the arena's tests, checked both ways; verdict, reason and axioms of every declaration compared.
3. The planted faults of the generator, all caught.

## Slice 3 as built (2026-12-29)

- **Switched on by the owner, by one word:** `checker-translated?` in `src/cli/code-mode.fs`. The tests hold for both settings: `tests/cli/machine-code.fs` asks the word, `tests/cli/test_checker_launcher.py` runs copies of LeanForth with either.
- **Which runs.** `elab`, `convert` and `warm`: the checker's words have machine code like all others of ours. `check` of an export of 2 MB or more, and `check --olean`, on gforth-fast and x86-64; `check --machine-code` asks for it, `--no-machine-code` turns it off. A smaller export is checked as Forth, as making the code takes longer than it saves.
- **Which do not.** A LeanForth text (`.lf`) given to `check`; `check --save-snapshot`, as what is kept there is believed by later runs, `--final`'s too; `check --record`, as the record is the evidence of one check; both also when nobody asked, and `--machine-code` with either is refused; every other engine.
- **What the user is told.** Every report of `elab` ends with *the checker ran as machine code; to check all of it as Forth: --no-machine-code* or *the checker ran as Forth*, and its JSON has `machineCode`, `checkerMachineCode` and the number of words. When some words found no room, the line says how many. `check` says it as a note when it used machine code or was asked to, and in `measured.machineCode`.
- **Nothing in the checker's source is changed** for it. The generator reads the finished words, as in slice 1. Of 7,449 words in the checker's folders 11 have no machine code; they run as Forth.
- **Evidence:** [MACHINE_CODE.md](../design/MACHINE_CODE.md), "The checker's words".

What the evidence cannot show is said there too, and one part belongs here: every comparison has the Forth word as its measure on the inputs that were run. A wrong translation that shows only on an input nobody ran would not be seen, and if that word decides a verdict, an ordinary run could accept a false proof. `--no-machine-code` is the answer to that.

## Not chosen

- **Hot words by hand in assembler:** the work is spread too thin (the first hundred words have half of the calls).
- **C:** a compiler on the user's machine or shipped binaries, and a second definition of each word outside Forth.
- **Changing Gforth:** its vendor's release is what users can get and check.
- **One translator for both:** tried in the review; Lean's functions through the translator of colon bodies were slower than threaded.

## Question that will come

May a slice reach `main`? Asked for each, with its results and reviews.

## Amendment 2026-12-29: the checker as machine code, `--final` too

Approval status: accepted 2026-12-29, gate: kernel (what a verdict of `--final` rests on), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batch four: a LeanForth that stays loaded, machine code, two classes of the comparison, twelve spellings; Gforth 1.0.2 (2026-12-29)": the owner's words there; the kernel reviewer's look at the exact change is still to come.

**The owner** was asked whether ordinary runs may run the checker as machine code while `--final` stays Forth. His answer: "approve the 4 items", and: "I don't see a good reason not to use the assembly language versions even for the final mode -- why would they be any less trusted? It is improtant to keep both versions fully tested, I could easily see a mac/arm64 version being used and will need a good port so both versions require full testing. the assembler version is usually harder to read/understand, so humans likely to only ever read the forth versions."

**Decided.** G4 falls: `--final` runs like every other `elab`. What else it promises stays: nothing kept, no imports on trust, no `sorry`, three axioms only, a process that ran none of the file's code.

**The contrary advice,** of the independent kernel reviewer ([review](../development/forth-reviews/2026-12-29-native-3-kernel.md)): on for ordinary runs, off for `--final`, so that the run whose result is given to others rests on the smallest part of LeanForth. The reason holds for a second answer too, and that is what remains of it:

- **`--no-machine-code` is the all-Forth answer,** with `--final` as well. It loads no generator, in no process, and every report with machine code names it.
- **Saved snapshots and run records are made as Forth,** as other runs rest on them.
- **Both ways are tested in full,** not by sample: [TESTING_STRATEGY.md](../development/TESTING_STRATEGY.md), "Both ways". A port to another processor needs that too.
- **Forth is the definition and the text to read.** A word that has no machine code, and every other engine, runs it.

## Note 2026-12-30: the table of instructions is one for the process

`asm.fs` keeps each instruction's bytes in a table (`forms`, 512 KB) that is written whenever machine code is made, so also after loading, when Lean's functions are compiled. It is the one state of the generator beside the region's pointer and the variables of Gforth's assembler, which belong to the process too: one task alone may make machine code. It can be no member of a context, as the code itself is not: all contexts run the same. It is only a cache: an entry counts when the word and all its operands are equal, and what stands in it was written by the assembler. A copied process has a table of its own.
