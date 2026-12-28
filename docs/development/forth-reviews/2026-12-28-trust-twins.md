# Review of 1e2d65433: a theorem that two modules hold, with `--trust-imports` (trust and Forth)

2026-12-28, private clone and private seeds in `review/`; pinned Lean 4.35.0. My modules and files: `review/x`, commands: `review/run.sh CASE..`, results: `review/runs.txt`. One process at a time.

**Verdict: GO.** I found no file that gets status 0 or 6 because of this change and should not. Two low findings and two notes; none needs a second look. The owner's yes to the amendment of ADR 0026 is still needed.

## 1. Can something false, or something Lean refuses, get 0 or 6 now?

The change can only turn "not what its module holds" (2) into "accepted on trust" (6). It does so for a theorem that the kernel checked in this run, proof and all. It marks nothing as believed and is asked only with the switch (`elab.fs:1123`).

P is imported first and hides, Q later and shows. "Full" is the run without the switch.

| Attack | Lean | switch | full |
|---|---|---|---|
| same proof, both orders (`good`) | 0 | 6 | 0 |
| hidden proof differs, but true (`aux`) | 0 | 2 | 0 |
| same proof text over a helper that P proves otherwise (`chain`); Q first (`chain_r`) | 0, 0 | 2, 6 | 0, 0 |
| both rest on a theorem that a third module hides, with a false proof (`restHid`) | 0 | 6, "1 of them believed, not checked" | 1 |
| both rest on a true axiom (`restAx`, both orders) | 0, `zax` | 6, "NOT PROVED: depends on zax" | 0, the same |
| binder of another kind and name (`bi`, both orders; Lean's `==` ignores both) | 0 | 6 | 0 |
| P has an opaque constant, Q a theorem (`opq`) | 0 | 2 | 2 |
| P has a true axiom, Q a theorem, of `True` and of `False`, both orders (`axr`, `axf`) | 0 | 2 | 2 |
| P hides a false theorem, Q has a true axiom, both orders (`axq`) | 0 | 2 | 2 |
| three modules: a third hides another proof between the two (`three`) or a false one last (`late`) | 0 | 6 | 0 |
| other universe parameters (`uni`); type equal only by unfolding (`unf`); opaque in both (`opqshown`) | 1 | 1 | 1 |
| the file declares the name itself (`own`) | 1 | 1 | 1 |
| the file's code names another module for the theorem, one that does hide that proof (`move`) | 0 | 6 | 0 |
| the same with a number of no module, or none (`beyond`, `erase`) | 0 | 2 | 2 |

`restHid` is what the switch says of itself: a hidden proof is not checked, and the line says how many. It is not new. A false proof shown by Q is in the author's case `twin-shows-false-proof` (2, full 1); I read that one and did not repeat it.

## 2. How "the same" is asked

By structure. `one-declared?` compares kind, universe parameters, type, proof and the `all` list with `expr-eqv`, Lean's `==`. One object is equal to itself. A hash is used in one direction only: other hashes mean "not equal" (`eq.fs`, `decided`); equal hashes are followed by the walk of both terms. So a hash equal by construction gains nothing, and a forged one that differs only refuses. Both terms are walked for their shape before (`same-by?`). This is by reading; I made no module file with forged hashes.
Were the comparison wrong all the same, a theorem would count as its module's though it is not. Its own proof would still have been checked.

## 3. The axioms told

They are those of the theorem the kernel checked: the report walks the kernel's own slots, and no slot is hidden from it by this change (`restAx`: `zax` is named, as in the full check and by Lean).

## Findings

- **F1 (low), ADR 0026, amendment, "Why it is safe", and the comment at `src/bridge/believed.fs:98-102`.** "As the hidden proof is the same, the axioms of both are the same" does not follow from the proof alone. The same proof can name a helper that the first module proves in another way (`chain`). It holds because every constant that the theorem uses is asked the same question, and one that fails takes the theorem with it (status 2 in `chain`). `compare.fs` says so of `one-declared?`: "who asks must ask the same of all that it used". Say it in both places, and that `settle` does it.
- **F2 (low), tests.** The new cases never have a twin that rests on an axiom, nor `chain`: every one says "axioms: none". Add `restAx` and `chain` to `tests/elab/modules.txt` (`review/x` has them, `P`, `Q`, `Z`), as these two hold up F1 and question 3.
- **N1 (note).** The rule is stricter than safety asks. A module that *shows* another proof is taken already (`same-theorem?`, one line above), and the full check gives 0 for a hidden one that differs (`aux`). That is the case of `List.alternatingSum.eq_def`. I would leave it: 2 is honest, and it is one name in Mathlib.
- **N2 (note), not of this commit.** The saved `pretier.txt` ends with FAILED: two equal words in `src/front/meta-env.fs` (530, 539). The commit does not touch that file, but someone has to clear it before the merge.

## 4. The Forth

- **Reuse:** good. One new word, built from `hidden-as?`, `thm?`, `private-one` and `one-declared?`; no helper that exists already.
- **Style:** `hidden-twin?` and `data-shows?` have three lines, named data, early exits. `scripts/forth-metrics.py`: no line over 90 characters, no deep shuffle, no global.
- **State and rollback:** none is new. `one-declared?` sets `cp-same` at each question, as before; nothing is held or freed, so a THROW leaves nothing.
- **Planted faults of mine** (private copy, `tests/cli/elab.fs`): the hidden constant looked up by the general word `mp-find` in place of the named module's: found. The test for "no data" taken out: found. Unchanged: passes.

## Not run

The five files of Mathlib again, the author's `twin-*` cases and planted faults (recorded runs), suites, `--all`.

## The author's answers (2026-12-28)

No reviewer has seen the commit with these answers. In `src/` it changes one comment and no code.

- **F1:** done in both places. The comment at `hidden-twin?` and the amendment of ADR 0026 now say that the same proof alone does not make the axioms the same, and that `settle` asks the question of every constant used, so that one that fails takes all over it with it (`from-use` in `settled.fs`).
- **F2:** done. `twin-rests-on-axiom` (your `restAx`), `twin-over-other-proof` (`chain`) and `twin-over-other-proof-shown-first` (`chain_r`) are in `tests/elab/modules.txt`, made in the modules that the other `twin-*` cases use. With the switch they give 6 (`NOT PROVED: depends on twinAx`), 2 and 6, and 0 without it, as you found; all ten `twin-*` cases pass, with the switch and without.
- **N1:** left as it is, as you advise. The amendment names `List.alternatingSum.eq_def`.
- **N2:** cleared by 225491ac6 on `tr-batch-2-docs`, which is merged into the branch.
