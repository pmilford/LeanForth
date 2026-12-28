# ADR 0034: LeanForth turns Forth code into machine code itself

Approval status: proposed 2026-12-28; **building approved by the owner, 2026-12-28, slice 2 (the checker's words) included; merge not:** a question of its own to the owner before anything reaches `main`. A private trial exists, nothing is built, no review yet. Gate: slice 1 is untrusted code in the checker's memory; slice 2 changes what executes the checker.
The design, with its tests and sizes: [MACHINE_CODE.md](../design/MACHINE_CODE.md).

## For the owner, in plain words

**What happens today.** Lean's elaborator and tactics ("Lean's functions" below) reach us in Lean's small intermediate language, as part of the seeds; we turn them into Forth, and `gforth-fast` runs that. No Lean program runs. Gforth makes good machine code for a straight run of words. What stays slow is what lies between the runs: each call and return costs 11 instructions, and values go through the stack in memory around every one.

**What would change.** A generator of our own, written in Forth, reads the same intermediate language, and the finished bodies of our own colon words, and writes x86-64 machine code for them with Gforth's own assembler. No C compiler and no download. The Forth word stays the definition. The machine code is a faster copy of it, and wherever the copy cannot be made, the Forth word runs.

**What you would gain** (47 files of Mathlib/Logic, imports checked, one job, every verdict the same): 2,566 G instructions today, 1,852 G with everything but the checker translated, 1,128 G with the checker too. On a busy machine that was 495, 449 and 224 seconds.

**What it costs.** About 1,800 lines of new Forth that must be right about each primitive, for one processor and one version of Gforth. Everywhere else LeanForth runs as it does today, at today's speed.

**What happens next:** an independent review of the design, then slice 1, then slice 2, on a branch. How it works, with an example, is at the start of the design.

## Decisions proposed

- **G1 The Forth word is the definition.** Nothing exists as machine code only. A word that the generator does not fully understand (an unknown primitive, unusual use of the return stack) stays as it is, with every word that calls it in a way that needs it.
- **G2 It runs only on an engine that it recognises,** by the bytes of the engine's own primitives, compared before any code of ours runs. Another engine: threaded code as today, and one line in the report says so.
- **G3 Two slices with a wall between them.** Slice 1: Lean's functions, the runtime's words and our other words outside the checker. The checker's words, and the library words when the checker calls them, stay threaded. Slice 2 takes the checker's words. It starts when slice 1 has passed all suites both ways.
- **G4 `--final` always runs the checker as threaded code, without the generator.** After slice 2 as well: in the copy of the process that checks, no word is translated.
- **G5 A switch turns it off,** `--no-machine-code`, for `elab`, `run` and, after slice 2, `check`. The report's record of options names it, and the switch gives today's program.
- **G6 Kept results know how they were made.** After slice 2 a proof accepted by the translated checker is kept under another key than one accepted by the threaded checker. So a run with the switch, or a doubt about the generator, starts from nothing.
- **G7 No generated code is stored or downloaded.** It is made in each run from the words just loaded. (The saved image of [FASTER_START.md](../design/FASTER_START.md) is on hold; the design only keeps the way open.)
- **G8 Gforth's own assembler writes every instruction** (decided by the owner, 2026-12-28): `arch/amd64/asm.fs`, which comes with Gforth 1.0.0. It costs 3.5 to 7.7 % more instructions than the trial's own byte writers, which go. Its six faulty forms are repaired with its own inner words or not used (design). An exception, even for a part, is the owner's to grant.

## Trust: what could go wrong, and what then

**Slice 1, a wrong answer of a Lean function.** Lean's functions are already untrusted: they propose terms and the checker decides. A wrong one gives an error or a proof that the checker refuses. It can also elaborate a statement to a *different* true statement, as a fault in today's emitter could. The guard against that is the comparison with Lean's own module files (`--compare`).

**Slice 1, a stray write.** This is the real danger. Lean's functions and the checker share one memory in an ordinary run, and nothing in the hardware keeps them apart. A wrong address in machine code could change the checker's tables or its code.
- *That is so today.* The threaded code of Lean's functions writes to objects by address and offset without asking, and a mistake in our emitter or runtime could do the same.
- *What is new* is a second translator that can make such mistakes, about 1,800 lines of it. The kind of danger is the same; there is more code that could cause it.
- *Not proposed:* write-protecting the checker's memory while Lean's code runs. The two take turns many thousand times in a file. We have not measured the cost.

**Which process does the final check.** With `--final` the system makes two copies of the process. One runs the file's code and hands over what it declares as text. The other never ran any code of the file, and it checks everything from nothing. A stray write in the first copy cannot reach the second one's memory. In an ordinary `elab` one process does both, today and with this.

**Slice 2** makes the generator part of what a verdict of an ordinary run rests on, beside Gforth's engine, its own code generator and, new, its assembler. Before the question about `main` there must be:
1. All kernel tests, forged and mutated proofs included, run both ways.
2. A run that checks the recorded exports and the arena's tests both ways and compares verdict, reason and axioms of every declaration.
3. The planted faults of the generator, all caught (in the design).

A wrong translation could then make an ordinary run accept a false proof; `--final` would not, as it does without. That sentence belongs in the user's documentation.

## Not chosen

- **Hot words by hand in assembler:** the work is spread too thin (the first hundred words have half of the calls).
- **C:** a compiler on the user's machine or shipped binaries, and a second definition of each word outside Forth.
- **Changing Gforth:** its vendor's release is what users can get and check.
- **Only Lean's functions, for good:** a sixth of the instructions after import, against more than half.

## Question that will come

May slice 2 reach `main`? It is asked with the results of the three points above and of the reviews. Slice 1 changes nothing in the checker's own words, but it goes to `main` only with the owner's yes too, as he asked for that before anything does.
