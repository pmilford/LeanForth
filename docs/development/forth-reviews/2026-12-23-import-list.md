# Forth and trust review: a file imports what its text says (ADR 0024 R10, tr-import-list)

The third part of the review of [`elab --trust-imports`](2026-12-23-trust-imports.md) (part A closes its re-check); part B is the rule R10 in the full check. Reviewed at 40c43f095, by the
Forth reviewer (AI). The findings are numbered on from that review: M2, R3, R4. The paths under `/tmp` are the reviewer's own and are not kept.

## The review

Ranges `2b4cb595..02ba8e35` (A, tr-trust-imports) and `02ba8e35..40c43f095` (B, tr-import-list). **A: R1 and R2 closed, no new finding. B: 0 blocking, 0 high, 1 medium (M2), 2 low (R3, R4).**
Files, all below `/tmp/claude-1000/s/685752176226/scratchpad/rt/`: tools `r10/T3.lean`, `T4.lean`; cases `r10/Z*.lean`, `R*.lean`, `Q1.lean`, `d1/D1.lean`; logs `run7.log` to `run12.log`, `plant3.py`.

**A.** R1: `written-reads?` asks the writer's copy; without it `tests/cli/elab.fs` fails at `other-written`. R2: a failed import has a case; without the test of the tag the file fails at `failed-import`. Both planted by me.

**B1. The rule itself holds.** What Lean writes: `mkModuleData` takes `imports` and `isModule` from `env.header`, which is `env.base.private.header` (Environment.lean:626, 1883); `writeModule` writes no other list, and the front end
changes only extension states between the result that `elab` gets and the write (Frontend.lean:385). R10 asks exactly that copy, and the kernel's. I found no way to change the written list in Lean's memory that it misses.

| The file's code | Status | |
|---|---|---|
| a flag of one import changed: `import all` in both copies (Z3a), `public` (Z3b) or `meta` (Z3c) in the writer's copy | 2 | R10 |
| one import more, or an equal list made anew, in the writer's copy (Z4b, Z4) | 2 | R10 |
| the writer's module data changed (Z4c), with `--trust-imports` too | 2 | R10 |
| a second import's environment under the first import's header, whole (Z1p; Z1m with the switch) | 2 | `it uses 'X', which is not what its module holds` (R5) |
| the same in a `module` file (Z1m) | 4 | `the exported and the private part of 'Eq' ... differ; rebuild`: not accepted, but the wrong words, known (row 9.4.9zb) |
| the list changed while one theorem is made, the old header put back (Z7, Z7m) | 0, switch 6 | right: `X = 0` holds over `GA`, and the written module names `GA` |
| `importAllModules`, the trust level (Z5, Z5m), or the main module's name (Z6, Z6p) changed | 0 | right: the written list is the text's (read back with `readModuleData` for Z5, Z6, Z6p, Z7m) |

**Medium, M2. Point 6 of the owner's summary is not true, and point 5 leaves out two risks** (`docs/adr/0024-two-checks-of-a-module-file.md`, the amendment). It says that the rule "closes every way we know by which ordinary Lean code gets such a
file accepted". Two ways with ordinary Lean code, no `unsafe`, stay open. In both `elab` gives status 0, `x0: accepted; axioms: none`, and pinned Lean proves `False` in the importer, "does not depend on any axioms":
- *The code acts otherwise under LeanForth.* `Z8` reads `/proc/self/comm` and changes the written list only when the program is not Gforth. `elab --compare Z8.olean Z8.lean` even says `the file's constants are all Lean's`, status 0, though that
  `Z8.olean` names `GB` where the text says `GA`. `Z9` does it by an environment variable. Plan row 9.4.9zf knows this limit; the summary does not say it.
- *The code replaces an import's file on disk during the run.* `D1` puts another `GA.olean` in place (`IO.FS.rename`) after Lean has read the first. The summary, "What remains" and ELAB.md speak of files changed "on disk", ADR 0024's rule section and
  ADR 0026 T4 of "before the run"; none says that the file itself can do it.
The rule is still right and I still recommend it: it is no worse for these, and ELAB.md's first section already says that `elab` does not guard against a file written to deceive it. But the owner decides on this text. Proposed, still 8 lines:
> 5. **What remains.** Code that acts otherwise in LeanForth than in Lean; code that replaces an import's file on disk; code that writes into the program's memory; code that an import runs while it is read. For a file you do not trust: `check --olean`.
> 6. **Recommendation: yes.** It only refuses more, costs no time worth naming, and no change of the list that the file makes in the checked run itself goes unseen, as far as we know.
The same two belong in "What remains", in ELAB.md after "Code that writes into the memory" and in row 9.4.9zf ("no attack known to us ... is open but 9.4.9ze").

**Low, R3. `--compare` does not compare the list of imports.** It has Lean's module file and the file's header at hand; with a comparison of the imports' names and flags `Z8` would be told. A suggestion for a plan row (9.4.9zf), not for this branch;
until then ELAB.md should say that `--compare` compares constants only and not the imports (`compare.fs:4` says "constants only", of the extensions).

**B2. Honest files.** Not refused: an import whose `initialize` calls `importModules` (I1, 0 and 6 with the switch), `prelude` with nothing, with declarations, with an import (E2, E3, I4), an `example` (E4), a hidden twin (E11), E10; header errors keep Lean's
status 1 (I2, I3). The branch's own cases cover `importModules`, `withImportModules`, an environment put back and a second front end; read, not run again. Refused on purpose: a file that reads its imports again (Q1, a `module` file, 2, with the switch 2).
ELAB.md says so. Code that writes an equal list anew is refused too (Z4), which no honest file is known to do.
**Low, R4.** For Q1 the message says that the code "changed what the file imports", but the imports are the same. Better: `the file's code put another reading of its imports in place, or changed them: nothing of it counts`.

**B3. Status and switches.** A rejected proof with a forged list gives 1 and is told, in text, `--json`, `--strict-axioms`, and `--compare --times` (R1). With `--trust-imports` the same file gives 2, as the false proof is hidden and nothing is believed.
Lean's own error gives 1 (R1p). Forged, with an axiom of its own: 2, `--strict-axioms` too, and nothing accepted (R2). `--compare` says `not compared ...: the run stopped early`.

**B4. The amendment.** Points 1 to 4 agree with what I ran (F1 to F6 and At1 were run by me in the trial before, here through the branch's cases as read); the Mathlib and Physlib runs of point 3 are the writer's. Seven lines. Points 5 and 6: M2.

**B5. Forth.** `text-imports.fs`: 7 words, none over 5 lines, one context record (`ti`) with its teardown, no plain global. Counts right: my faults "held header not counted", "held header leaked", "writer's header leaked" are caught by the block and
user counts of `trust-holds`. Ten faults planted, 9 caught, each at an assertion of its own subject; not caught: the question left out with `--trust-imports`, which `imports-believed` asks already when there is a second check to replace.
Gforth 1.0: `tests/cli/elab.fs`, `tests/bridge/recheck.fs`, `tests/il/bridge-calls.fs` pass. 0.7.3: `recheck.fs` passes; `tests/cli/elab.fs` stops at `string-execute` (line 122), before this branch too, after `text-imports.fs` has loaded.
**Reuse.** `after-import`, `kenv-header`, the `header-*` readers, `2each`, `held-go` and `context-record:` are used; the three words moved from `believed.fs` and left no copy. `check-duplicates.py`, `check-layers.py`, `check-lib-callers.py`,
`check-portable-forth.py`, `check-adr-status.py`: clean. No finding.

## What was done (the builder's answer, 2026-12-23, on branch tr-import-list)

Answered by another session of the same AI than the one that wrote the rule, whose session had ended.

- **M2, fixed** in the text; nothing in the code changes, as the rule cannot see either way. The owner's summary in ADR 0024 has the reviewer's points 5 and 6. Its point 3 said "all six known attack files": `Z8`, `Z9` and `D1` are known now and not refused, so it names the six that led to the rule. The two open ways are in "What remains" there, in ELAB.md after
  "Code that writes into the memory", in T4 of ADR 0026 (which said "before the run"), in BRIDGE.md, in PROJECT_PROGRESS.md and in plan row 9.4.9zf, which no longer says that no attack but 9.4.9ze is open. The sentence of
  PROJECT_PROGRESS.md "a file's code can no longer change what the file imports" claimed too much as well: it is now "`elab` refuses a file whose code changes what the file imports while it is checked".
- **R3, done as proposed**: ELAB.md says that `--compare` covers constants only and not the list of imports, and that `all Lean's` does not say that Lean's module file imports what the text does; the comment of `compare.fs` says it
  too. Comparing the imports' names and flags is in row 9.4.9zf, as a small step of its own.
- **R4, fixed**: `the file's code changed or reloaded what the file imports: nothing of it counts` (with `--trust-imports`: `..., so what its imports hide cannot be believed`). Shorter than the wording proposed, and it covers both cases: the list
  changed, or the same imports read again and put in place. The tests and module cases that quote it follow. No planted fault quotes the part that changed.
- **The wrong words for `Z1m`** (status 4, "rebuild"): added to row 9.4.9zb, which has the other cases of the same words.
- **The fault not caught** (the question left out with `--trust-imports`): nothing done; `imports-believed` asks it there, and that one has its planted faults.

## Re-check of 40c43f095..6dde95164

Range `40c43f095..6dde95164` (95a2a46b, 6d200f70, 6dde9516), and the two summaries of `ask-owner-trust.md`. **0 blocking, 0 high, 0 medium, 5 low (N1 to N5), all in texts; the code change has no finding.**
M2, R3 and R4 are answered as asked: both open ways stand in ADR 0024 (point 5, "What remains"), ADR 0026 T4, ELAB.md, BRIDGE.md, PROJECT_PROGRESS.md, rows 9.4.9zc and 9.4.9zf; ELAB.md and `compare.fs` say that `--compare` leaves the imports out.

**N1. "Every change of the list" is still too much (point 6 is the wording that the review itself proposed in M2).** ADR 0024 points 3 and 6, `ask-owner-trust.md` question 2 "Evidence", row 9.4.9zf "no change of these known to us ...".
`Z7` and `Z7m` change the list in the checked run, put it back, and are accepted, status 0 (rightly: the written list is the text's). And code that writes into memory changes it unseen, as point 5 says itself. Right wording:
- Point 3: `The six attack files that led to the rule are refused, and so was every file of the review whose list was still changed at the end of the checked run.` The same sentence in question 2.
- Point 6: `... and, but for the ways of point 5, no change of the list that is still there at the end of the checked run goes unseen, as far as we know.`
- Row 9.4.9zf: `With that, but for code that writes into memory or that an import runs while it is read, no change of these known to us that is still there at the end of the checked run goes unseen but 9.4.9ze`.

**N2. `ask-owner-trust.md`, question 1.**
- "Every line says `accepted on trust`, the status is 6 at best and never 0" holds only for a file with the `module` header. One without it is checked in full with the switch too: `accepted`, status 0 possible (ADR 0026 T1).
  Right: `For a file with the module header every accepted line says "accepted on trust" and the status is 6 at best, never 0; a file without it is checked in full, and a line says so.`
- "What it does not promise" leaves out two ways that ADR 0026 T4 has. Right: `The other ways of question 2 (code that behaves differently under LeanForth, an import's file replaced on disk, code that an import runs while it is read) are not seen here either.`
- "85 runs gave the same output before and after the fixes": they compare 8e97c43c with 2b4cb595; the last fix (02ba8e35) came later. Right: `before and after the first round of fixes; the last fix touches only runs with the switch (read, not run)`.

**N3. `ask-owner-trust.md`, question 2.**
- "Such a file ends with status 2 ..., always": with a proof that is rejected as well it is 1 (R1). Right: `Such a file ends with status 2 (1 when a proof in it is wrong as well), ..., without a switch.`
- "the review found no honest file that it refuses wrongly": `Q1`, which only reads its own imports again, is refused; ADR 0024 point 4 lists that as what could be refused wrongly. Right: `the review found no honest file that it refuses, but for the reloading named above.`

**N4. ADR 0026 T4, "The last two are open in a full check too".** The third item also has the file changed *before* the run, which a full check does check; and the first two (memory, an import's `initialize`) are open in a full check as well (ELAB.md says so).
Right: `All of these but a module file changed before the run are open in a full check too.`

**N5. Row 9.4.9zf and the progress line.**
- "Two ways stay open that this row would not close": sure for (1) only. For (2) the row's own design is "by the path of `check --olean`, over the modules which that list names"; if it reads them from disk after the run, it sees the replaced import.
  Right: `Two ways stay open; this row would not close the first, and the second only if the modules are read from disk again after the run.`
- "Only `check --olean` on the file that Lean wrote judges what an importer reads" is right by design and was run on one forged list, `F5`; for `Z8`, `Z9` and `D1` the review's logs (`run10.log` to `run12.log`) show attempts that found no module file or were cut off, and no result. Add `(run on F5; not on these two ways)`. No text claims such a run.
- PROJECT_PROGRESS.md, "Not caught": add `code that an import runs while it is read`, as the other pages have it.

**The code.** `not-first-text ( -- s )` is right: `msg-new` makes the String, `msg+` eats it and gives the new one; the joined text is what the tests quote. Both messages come only from a false `text-imports?`: the kernel's or the writer's header has another array of
imports, modules, data or regions than the held one. That is a changed list, changed module data, or the same imports read again or made anew, and "changed or reloaded" covers each. A failed import would be false too, but Lean's error ends such a run first (I2, I3). No old wording is left in `src`, `tests`,
`docs` outside the review records. The comment of `compare.fs` is right.
The `old` texts of the planted faults for these four files (160 strings) still occur exactly once each. No word is new, so no new fault or test class is due.
Run on 6dde9516, gforth 1.0: `tests/cli/elab.fs` and `tests/bridge/recheck.fs`, exit 0. Not run: the module cases with the real front end, any suite, the planted faults themselves, 0.7.3.
**Forth style.** `forth-metrics.py`: `believed.fs` 20 words, `compare.fs` 45, `cli/elab.fs` 247; none over 5 lines, none without a stack comment, no line over 90 characters; no new state. **Reuse.** No word added; `msg-new` and `msg+` are the shared ones. No finding.

**LOG.md.** Both rows are right in range, files and result; the saved review is this file's part A and B, word for word. A row for this re-check is still to be added.
**The numbers in `ask-owner-trust.md`** agree with ADR 0024 "Evidence", ADR 0026 and ELAB.md.

## Answers to the re-check (2026-12-23)

N1 to N5 are taken in the wordings proposed; only texts changed (ADR 0024, ADR 0026, plan row 9.4.9zf, PROJECT_PROGRESS.md and the two summaries for the owner).
