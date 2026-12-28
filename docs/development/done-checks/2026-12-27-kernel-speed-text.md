# Done check 2026-12-27: LeanForth text, kernel tables, speed, damaged seeds (tr-batch 96a91f660 against main 305c9456d)

**MIXED**: the code works, some sentences claimed too much.

Fresh shells at the batch root; GFORTH=gforth-fast, ELAN_HOME, LEANFORTH_SEEDS=.claude/work/seed-format2, LEAN_PATH=pinned lib/lean; nice 10.
Both trees unchanged (`git status --short` empty). Machine load 8-14. Stage of claims 1-3: works end to end. None is **done**: no Forth
review of this batch is logged in docs/development/forth-reviews, full tier not checked, ADR 0014 Amendment 13 is still "proposed".

## 1. A user can write theorems as LeanForth text and check them with `bin/leanforth elab FILE.lf` — works end to end; one sentence false
- box.lf copied from the page: status 0, `box_pos: accepted; axioms: none; uses 88 imported constants` / `proved: ∀ (a b : Nat), 0 < b → 0 < double a + b`,
  as on the page and as pinned Lean's `#check`. The `typo` output of the page is reproduced exactly (52 constants). Wrong twin of box_pos: status 1 at 12:8.
- All table words, about 55 infix signs, `--json` (statement, addedVariables), `--all` (no statements), `states:` (sorry), `--trust-imports`,
  `.txt` copy goes to Lean's parser, module header: as described. 20 malformed or over-full texts: refused at line and column; none accepted.
- Own theorems: 3 true accepted with the statements pinned Lean prints; `a - b = b - a` and `n + 1 = n` refused (status 1), as Lean; a file
  with 3 mistakes in the middle: all 3 reported at the right word (16:7, 22:4, 27:9).
- Gap: `def sd ... := a b \ end sd` gives "this value is left over": `\` is Lean's set difference and here a comment.

## 2. A user can check files whose proofs compute, and wrong ones are still refused — works end to end for what was run
- From the Physlib folder: `elab -D warn.sorry=false -D weak.says.verify=true --lean-path ... --compare ...Units/Exponent.olean Physlib/Units/Exponent.lean`:
  batch status 0, 47 s, 70 accepted (+46 auxiliary), `equal: 116; ... different: 0` (+1 unsafe equal). Main: not finished at 590 s (my timeout);
  its step-limit stop (status 3) was not reproduced.
- 10 wrong declarations (big Nat add, mul, pow, computed-twice, beq; 4 projections; data from a Prop) and 5 around hidden definitions: pinned
  Lean refuses all 15, batch refuses all 15, same kinds; controls accepted. Main lets the `s.1`-of-a-hidden-constant one (h3) pass unlisted.
- Not shown: "a few theorems of Mathlib that stopped at the step limit are accepted" (one Physlib lemma seen, no Mathlib one); 1,981
  declarations of `make test-lean-tables` (suite not repeated).

## 3. A user waits for less — true; one run each for Mathlib, three for the small files
| input | main cpu s | batch cpu s | gain | instructions |
|---|---|---|---|---|
| `theorem t (a b : Nat) : a + b = b + a` (median of 3) | 10.05 | 6.58 | 35 % | -47 % |
| double.lean with `omega` (median of 3) | 16.02 | 13.03 | 19-25 % | -35 % |
| 6 Mathlib files, `--all --jobs 2 --free 10000 --compare-all` | 1,612 | 1,416 | 12 % | -9 % |
Six files (Logarithm, Complex/Analytic, TemperateGrowth, Module/Projective, Dimension/LinearMap, Lie/Weights/Chain): both status 0, 6 of 6
equal to Lean's module files, all report entries equal (202 declarations). Wall 1,413 s and 1,206 s. No file needed over 96 s of its own.
"About a third" holds for the smallest theorem only. PROJECT_PROGRESS has no entry for these speed steps.

## 4. A damaged seed is refused and never gives an accepted theorem — partly true
Private copies of lean.seed, `elab --seeds COPY small.lean`: file cut inside a body: 4; half a body removed: 4; bad field in a needed body: 4,
"nothing of the file counts" (also with `--all`: 4, "with status 0: 0"). Bad field in a body the run never needs: **status 0, accepted** (main: 4
at load). A well-formed change loads without a word (no digest). Such a change that makes Lean's code call `addDeclWithoutChecking`: the false
theorem of type False is still `rejected`, status 1, with and without a module header. No accepted false theorem in anything tried.

## 5. Sentences to correct
1. docs/user/LF_TEXT.md:57 "and every infix sign of the grammar" -> "and the other infix signs of Lean's grammar (not `\`, which begins a comment)".
2. docs/project/PROJECT_PROGRESS.md:33 "on that branch ... it prints each statement" -> "it prints each statement when Lean reports no error in
   the file"; "No Forth review and no done check yet" -> "Done check 2026-12-27: works end to end; no Forth review logged". Branch: now in tr-batch.
3. docs/project/PLAN_DRAFT.md, row 9.4.10a, "the proved statement always printed" -> "the statement printed under each verdict (none when
   Lean reports an error)"; "no done check" -> cite this file.
4. docs/project/PROJECT_PROGRESS.md:35 "a few that stopped at the step limit are accepted" -> "one Physlib lemma file that stopped at the step
   limit (Units/Exponent) is accepted"; add "about a third less processor time for a tiny theorem, about an eighth on six Mathlib files (one run)".
5. docs/adr/0014-definitional-equality.md:2814 "A few theorems of Mathlib that stopped at the step limit are accepted." -> name them, or
   "One file of Physlib that stopped at the step limit is accepted."
6. docs/user/ELAB.md (exit status 4): true as written; better add "a malformed line that a run never needs is not found".

## Afterwards (2026-12-27)

The sentences of section 5 are corrected. The Forth reviews are logged (kernel tables and small steps; LeanForth text), and the text reader was changed after this check: it refuses words that it would pass over, and
prints statements by the imports' notations alone. Those changes were read by their reviewer three times, not by this check.
