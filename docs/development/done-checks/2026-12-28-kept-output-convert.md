# Done check 2026-12-28: kept proofs, module files, the converter, speed, the pages (25dda1e0c against main ca6e10474)

**MIXED**: claims 1 to 4 work end to end, five places of the pages were wrong or missing.

*Afterwards:* 1 to 4 of section 5 are corrected in the commit that adds this page; 5 is plan row 9.4.9zzv. The checked state had no
`cover-changed` and no full tests yet.

Fresh shells (`env -i`): GFORTH=gforth-fast, LEANFORTH_SEEDS=seed-format2, LEAN_PATH=Lean's and Mathlib's folders, LEANFORTH_KEPT in the checker's
folder for every `--kept` run (`~/.cache/leanforth` never made). nice 5, at most two processes, load 10-14. MD = Mathlib's `-D` options.
Claims 1-4 reach **works end to end**. Not judged: full tier and CI (owed, plan 9.4.10f), so nothing is called done here. Times: processor s.

## 1. A user can run a file again quickly with `elab --kept`, and check it from nothing with `--final` — works
| input | first `--kept` | second | `--final` | verdicts and axioms |
|---|---|---|---|---|
| two theorems over `...Trigonometric.Basic` | 138 | 45 (521 proofs, 2026-12-28 UTC) | 134 | equal, all three |
| `Mathlib/Data/Nat/Digits/Defs.lean` (MD) | 91 | 34 (449 proofs) | 91 | 74 lines equal, all three |
| `--kept --all list --jobs 2` (those two, `Logic/Function/Conjugate`, `Logic/Relator`) | 207 | 72 | - | 4 of 4 status 0, same counts |
- Digits alone, with the list's store: 34. A list's report gives no axioms, so they were not compared there (`--final --all` not run).
- A changed import is noticed (own module `Base`): rebuilt with another proof, its proof is checked again; rebuilt with a false proof under the same
  statement, `uses: rejected ... 'base_thm' ... rejected`, status 1, with `--kept` and with `--final`; restored, believed again.
- Damaged store: `kept proofs not used: its file is damaged`, status 0, all checked. LEANFORTH_KEPT naming another file: status 4, file unchanged.

## 2. A user can write Lean's module files with `elab FILE.lean -o FILE.olean` — works
- `Logic/Equiv/Fin/Rotate`, `Logic/Function/Conjugate` (MD `--package mathlib`): status 0, all 5 parts `cmp`-equal to Mathlib's (29, 11);
  `--final -o` of Conjugate equal too (14). Own module files A, and B that imports A: all 10 parts equal pinned Lean's, and pinned Lean imports them.
- An error: status 1, `module file not written`, an older file stays. Over a file that is no module file, a missing folder, `--trust-imports`: 4.
  `sorry`: written (status 0); with `--strict-axioms` status 6, not written.

## 3. A user can turn a Lean file into LeanForth text and run it — works
`convert MD F.lean -o out/F.lf`, then from `out/`: `elab MD --compare <Mathlib's olean> F.lf`; all status 0.
| file | commands: words / part / whole Lean | compare | convert, run |
|---|---|---|---|
| `Logic/Embedding/Set` | 39: 35 / 4 / 0 | 78 equal, 0 different | 26, 25 |
| `Logic/Relator` | 52: 51 / 0 / 1 | 35 equal | 13, 13 |
| `Algebra/Module/Projective` (outside Logic) | 49: 32 / 13 / 4 | 26 equal, 11 "equal but for numbers in names that Lean makes up" | 96, 92 |
| own file: def, def by cases, `by`, `cases`, `obtain` | 5: 5 / 0 / 0 | 11 equal (against pinned Lean's olean) | 8, 8 |
- Outside Logic a user sees the line `LeanForth text written: ..., 49 commands: 32 in words, 13 in words with a part in Lean, 4 whole in Lean` and,
  on running it, `Can change what the words after it mean: lean[ (26), ...`: much of that text is still Lean.
- LF_TEXT's `small.lean` gives the page's text and counts exactly. A hand-written or edited `.lf`: status 4, unchanged; `--write-over` writes; a link,
  `--final`, and `--kept` for one file: 4. `convert --all list -o out` writes `out/Sub/R.lf`, which runs.

## 4. A user waits for less than on main — true (one after the other; main / batch)
| input | processor s | gain | instructions |
|---|---|---|---|
| one small theorem (median of 3) | 6.75 / 6.24 | 8 % | 49.2 / 44.9 G (9 %) |
| `Logic/Function/Conjugate` (mean of 2) | 11.4 / 10.4 | 9 % | 82 / 75 G (9 %) |
| `Data/Nat/Digits/Defs` (mean of 2) | 94.2 / 80.5 | 15 % | 624 / 545 G (13 %) |
| `Algebra/Module/Projective` (mean of 2) | 98.6 / 89.2 | 10 % | 665 / 578 G (13 %) |
Reports of main and batch are identical for all four. This agrees with PROJECT_PROGRESS ("about an eighth", "1 to 3 %" more).

## 5. The pages
Run as typed: LF_TEXT's box, `typo`, `t2`, by-cases, names and small.lean examples; fields (with `Rule` declared first); some 40 rows of its word tables;
`five` (with a notation of our own); ELAB's `double.lean`. All as described, except:
1. docs/user/LF_TEXT.md:31-32, the output lacks a line: add `    uses of this file: double` under `proved: ...`.
2. LF_TEXT.md:28 and :321, `bin/leanforth elab box.lf` / `convert small.lean -o small.lf` fail as typed: `no seeds` (4); with seeds only `unknown module
   prefix 'Init'`. Add: "Give `--seeds SEEDS --lean-path "$(lean --print-prefix)/lib/lean"` as in ELAB.md, or set LEANFORTH_SEEDS and LEAN_PATH, also
   for a file without imports."
3. LF_TEXT.md, after line 6, missing for a Forth reader: "A value is written operands first, the word behind them (`n n +` is n + n); the statement
   stands before `:=`, the proof behind it." And under "Steps": "A step runs a *tactic*, a command of Lean's that builds part of the proof."
4. PROJECT_PROGRESS, "`elab` writes module files": "Forth review and done check to follow" -> "reviewed (forth-reviews/2026-12-27-elab-output*.md);
   done check 2026-12-28".
5. Small, also on main: a list's line leaves out `relaxed (they prove nothing): N`, which `elab FILE.lean` prints; ELAB.md does not say so.
Not run: the older `convert --syntax` of CONVERT.md (needs a library snapshot), the 47-file and 2,535-declaration figures, `--final --all`.
