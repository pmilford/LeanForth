# Review of ADR 0034 and MACHINE_CODE.md (49decb23b, branch tr-native)

The independent design review of [ADR 0034](../../adr/0034-machine-code.md) and [MACHINE_CODE.md](../../design/MACHINE_CODE.md), as it was given; the answers, one a finding, are at the end.

2026-12-28, `tr-native` 49decb23b. Independent agent (architect), Opus 5.6, high effort. An AI review alone does not satisfy the review gates.

## Verdict: BUILD WITH CHANGES (F1 to F4 before code; the others in the slice they name)

For the owner: (1) `--final` as designed does not keep its promise: the process that checks is a copy of one that already ran Lean's start-up functions as machine code. Simplest cure: no machine code anywhere in a final run, so no time gained there. (2) Translate *our own words* first: that gains about twice as much as Lean's functions, and only there is the Forth word really the definition.

| Command | Last check in | What ran in that process or in the one it was copied from |
|---|---|---|
| plain `elab` today | the only process | Lean's start-up functions, the file's code, the checker |
| `--kept`, `--all`, `--jobs` | a second copy; imports in the parent | Lean's start-up functions; not the file's code |
| `--final` | a second copy | **the same: Lean's start-up functions** |
| `check` | the only process (`--jobs`: threads) | the checker alone |

A wrong *answer* of a Lean function is harmless, as the ADR says. A *stray write* can reach the checker's tables in the first three rows, today too, and nobody would notice in that run.

## Findings

**F1, high. G4 does not hold.** `--final` runs `in-this-run` (`src/cli/elab-all.fs:745`), so `seeds-loaded` (`src/cli/elab.fs:337`) and `initialise` (`src/il/run.fs:254`) run in the parent; the checking copy inherits that memory. The 141 G promised for `--final` were counted with parent and checking copy translated, except the checker's own files. *Change:* with `--final` the generator is loaded in no process; the launcher decides, as for `check --olean`. The table then says 204 G, as today.

**F2, high. Kept proofs must know of the generator from the first slice, not only the checker's (G6).** Rows come from processes that ran machine code, or descend from one. K12's hash covers source, seeds and engine, not the switch, so `--no-machine-code` would believe such rows, and one stray write could last. *Change:* the mode goes into the store's name at once; also into `check --save-snapshot` later (the engine is "information only" there, `src/kernel/env-snapshot.fs:30`).

**F3, high. Lean's functions have no Forth definition in the running program, and their translator has the weakest test.** It goes from the intermediate language straight to x86-64; the random programs test only the other translator. *Change:* today's emitter is the reference. Random programs *in the intermediate language* (cases, joins, tail calls, reuse, unboxed fields, closures with too few and too many arguments) run both ways; results and reference counts compared. Reword G1.

**F4, high for the plan. Turn the order round.** Whole runs as a user starts them (trial n7, Gforth's assembler, imports trusted, G instructions, one run each, all twelve reports equal):

| | Core | Group/List |
|---|---|---|
| today | 135.9 | 95.0 |
| 1a + 1b: Lean's functions, runtime words in place (1,130 lines with the base) | 119.0 (-12 %) | 85.4 (-10 %) |
| **1c alone: our words without the checker (940 lines with the base)** | **108.9 (-20 %)** | **72.4 (-24 %)** |
| 1a to 1c | 92.0 (-32 %) | 61.6 (-35 %) |
| our words with the checker, no Lean functions | 93.0 (-32 %) | 69.3 (-27 %) |
| everything | 76.1 (-44 %) | 58.5 (-38 %) |

*Change:* first the base and our words outside the checker, then Lean's functions and the 71 words, then the checker's words behind their wall. A user can run each. Judge "less than half of the figure" on whole runs, not "after import".

**F5, medium. One translator for both? Tried: no.** Today's emitter made Forth bodies of Lean's functions, and the colon translator translated those: reports equal, but 107.7 G (List) and 127.8 G (Core), worse than leaving them threaded; the bodies have 4.7 million cells and take 4.5 s. Two front ends are right, but calls between the two worlds, forward jumps, register pool and spilling belong in one shared file. Try to splice short runtime words from their Forth bodies before writing 71 by hand.

**F6, medium. Words that use their caller's return address, reached by `DEFER`.** Tried: called directly, the caller stays threaded and the answer is right; through a deferred word the caller is translated, and 11 became THROW -9. The trial refuses 21 words of this kind, four of them ours (`small-nat`, `step-staged`, `stage-reading`, `tier-read`); by reading these are harmless. *Change:* mark refused words; machine code that executes a marked one stops with a message; a test pins the list.

**F7, medium. `check` is not `elab` (checker slice).** A small `check` takes 0.43 s, and translating all words adds about 0.5 s, for each test too. It starts Gforth without `--ss-number=0`, and then 6 more of my 30 words were refused. It has Gforth's 8 MB dictionary, about 2 MB of it free. **It has real threads already** (`check --jobs`, `src/lib/task.fs`), which the design leaves to tr-parallel. Tried: translated words with `CATCH` in 8 threads, three times, equal. *Change:* translate only what the command reaches, only for large exports, all before the first thread.

**F8, medium. "Our 21,000 words" are 18,542 of ours and 2,759 of Gforth's,** which the compile hook never sees. *Change:* leave those threaded or name the few that matter, and count again. The hook is set before the first file loads, so `noted.fs` can use nothing of `lib/`.

**F9, medium. Recognising the engine** is sound in principle, but ten primitives were looked at. *Change:* compare every primitive that is replaced, and one for each role (user pointer, which the trial reads at a fixed place of the engine's C frame; floating stack; C call). Then run some thirty small words both ways before switching on. My words gave equal results under `--opt-ip-updates=7`, `--ss-states=1`, `--no-dynamic` and the defaults. Another compiler: tried by nobody.

**F10, medium. Test time.** *Change:* unit tests both ways only for files a change reaches, on gforth-fast; end-to-end tests once, with the generator; plain `gforth`, coverage and `--final` keep the threaded way tested; the full comparison nightly and before a merge.

**F11, low. Layers.** The translator of finished bodies knows nothing of Lean: `src/lib/native/`, with `src/il/native*.fs` on top. `check-layers` fails if a kernel or checker entry of `src/load/` loads it. Size: E 2,000 lines rather than 1,800.

**F12, low. Leave behind:** the file of notes (its reader also numbers names wrongly, `i` after `>r` in `pmap-read`), environment variables, fixed tables, closures known by four bytes of code. Leave out for now: code made in advance, registers across calls, ARM64.

## Can the guards fail, and what do they all miss?

Yes: with `or` planted for `xor`, 10 of my 30 words differed. But with locals kept in registers although their address was taken, none did: the tests need a word that writes its own local by address. All guards miss: faults of size and place (long jumps, a full region, tables at their limit: test with a tiny region and very long bodies), a stray write that hits nothing a test looks at (guard pages round the region, in tests and nightly), IL shapes no test has (F3), state kept over a change of task.
Tried and equal, 144 inputs each, 29 of the 30 translated: EXIT from nested loops, locals and buffers, `CATCH`/`THROW` with locals, `PERFORM`, `IS`, recursion through `EXECUTE`, `LEAVE`, stepped loops, double numbers. Off under coverage and tracing, and refusing `replace-word`: right.

## The other branches

- **tr-checker** changes kernel words only; finished bodies are read, so no conflict. Join it first and count again.
- **tr-parallel** before the first slice: plain `elab` then checks in a second copy, and the ADR's sentence on it changes. Its helpers give verdicts, so G6 and the switch apply to them; translate before copying.
- **tr-batch-3** shares the launcher and `elab-all.fs` only.

## Not looked at

Signals, full stacks and the assembler's repairs (the trial's word taken), other builds of Gforth, `check` with translated words, seconds on a quiet machine. Probes: `/tmp/claude-1000/s/775357754714/scratchpad/r0034`, on a copy of trial n7.

## Answered (2026-12-28)

All twelve are taken over. Where an answer adds something, it says so.

- **F1, taken.** With `--final` the launcher loads no generator, in no process. The documents promise nothing for its time: 204 G for `CategoryTheory/Core`, as today.
- **F2, taken.** The mode goes into the store's hash in slice 1, by name, and not only through the list of loaded files. `check --save-snapshot` gets it in slice 3, when `check` first uses the generator.
- **F3, taken** (slice 2). G1 now says what the reference is for each of the two translators.
- **F4, taken.** Slice 1: the base and our words outside the checker. Slice 2: Lean's functions with the runtime's words. Slice 3: the checker's words. The figures are now those of whole runs.
  As built, slice 1 leaves `run` out: a small function ran in 1.9 G instructions without the generator and in 4.5 G with it.
- **F5, taken** (slice 2). What both front ends need (engine, calls between the two worlds, jumps, registers, spilling) is written once in slice 1, in `src/lib/native/`.
- **F6, taken.** The translator refuses a word that touches a return address or a return stack that is not its own. Machine code that executes such a word through a deferred word or an execution token stops with a message of its own. A test pins the list of refused words of ours.
- **F7, taken.** `check` stays without the generator until slice 3, and gets it there only for long runs.
- **F8, taken.** Gforth's own words stay threaded. The hook's file uses nothing of `lib/`, as it is loaded first.
- **F9, taken.** The bytes of every primitive that is replaced are compared, and those of one for each role, by one hash; then a self-test runs twenty small words both ways, each on twelve inputs, before anything is switched on.
- **F10, taken.**
- **F11, taken.** `src/lib/native/`; `check-layers` refuses it below a kernel or checker entry.
- **F12, taken.** None of these is in the product's code.
- **The fault that nobody saw** (a local kept in a register although its address was taken): slice 1 has a word that writes its own local by address, and a planted fault for it.
- **tr-checker and tr-parallel first:** left to the coordinating session, which orders the merges. Slice 1 reads finished bodies and conflicts with neither.

