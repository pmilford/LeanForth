# Second re-check: the fixes of N1 and N2, and the merge of int-elab

Range: `09dac46c..5b1ec6be` (tr-6b, without int-elab's own commits), read in a scratch copy of 5b1ec6be. 2026-12-22.
Findings: 0 critical, 0 high, 1 medium (int-elab's, older than this branch), 2 low.

## Verdict

**May merge once the owner approves** and the coordinator's owed runs (Init, the tier, the rest of the elab corpus) are clean.
N1 and N2 are fixed. No safe declaration was accepted while resting on a relaxed or unchecked one. Where Lean's code goes on after
such a refusal, Lean itself puts in an axiom of that name, and `elab` says NOT PROVED. N3 needs a line in the documents and a
decision; it is not caused by the relaxed mode. This AI review does not replace the owner's gate.

## Open findings

### N3, medium, from int-elab: a file that pinned `lean` ends with 1 can end with 0 here

`src/cli/elab.fs:158-161` sets `Elab.async` to false. Lean's default checks a declaration in a task of its own, so its kernel error goes
to the log even when the file's code catches the exception. With the option off the exception is caught and nothing is logged.
My file `ok-all` (`#eval try addDecl ... catch _ => ...` with nine wrong attempts under eight names): `lean` 1 with kernel errors,
`lean -DElab.async=false` 0, LeanForth 0. No false claim follows: all eight names end as "accepted; NOT PROVED: depends on ..." (the
axioms Lean puts in; B1 and t6 also name sorryAx), and `--strict-axioms` is documented to give 6 (not run on this file).
But the status rule reads "0 only when Lean's log has no error", and pinned `lean`'s log has some. I found nothing about it in
COMMAND_LINE.md, BRIDGE.md or BEYOND_LEAN.md. Fix: say it there and in the status rule, and add a corpus case; or end with 1 when a
refusal that Lean's kernel shares was caught (`noted?`), which would then differ from `lean -DElab.async=false`. I recommend the first.

### N4, low: a false import is reported as "not supported yet" when an unsafe declaration uses it

`src/bridge/add-decl.fs:259` `left-out-need?` looks only at the constant that failed. An import holds a safe `theorem bad : False := iu`
with `iu` unsafe. Used by a safe theorem: status 4, "a safe constant uses it" (right). Used by `unsafe def w : 1 = 2 := bad.elim`:
status 2, "it uses the imported 'iu' ... not supported yet"; `w` does not use `iu`, the import is wrong. It is refused either way.
Fix: ask whether the failed constant is one the declaration itself names; if not, `need-text need-code`.

### N5, low, reuse: `bx-ok?` has no caller

`src/bridge/export.fs:312`, and its line 35 of the header. The claim is right: a search of the whole branch finds the definition, that
comment and an old review. Remove both.

## Answers

1. **N1 fixed.** My fault of the first re-check (blocks in unsafe mode) is now caught by `check-mutual.fs` and by `relaxed.py` (block-uses),
   each alone. A fault of my own, unsafe mode for every kind of a lone group, is caught by `check-mutual.fs`. The new table covers
   every kind with and without a group record; block-uses covers type, index type, index value, field and constructor index.
   **N2 fixed:** `pr-due?` asks only of a published slot; a fault that prints only a group's first member is caught by
   `outline-block.fs`. That file alone does not catch a `pr-due?` that is always true (a block's later members printed again);
   I did not look whether the golden outlines do.
2. **The merge.** Read whole: bridge/session.fs from line 60, add-decl.fs from 215, closure.fs from 95, export.fs from 215, elab.fs from
   90; env-session.fs as a diff against both parents. The kernel changed in env-session.fs only, and there both sides' changes stand:
   a set takes accepted and relaxed slots, and a check that threw spends the context (`kss-sound?`).
   - A relaxed result reaches Lean's map only through `judged`, after `passed?` found every slot of the step relaxed and
     `as-written?` found the declaration's own names. A fault that lets any rejected step count as relaxed is caught by add-decl.fs.
   - A library step must end ok, so nothing imported is ever relaxed; an unsafe or partial import is refused by name.
   - `ks-relaxed` is cleared at each call and each run, so an old answer cannot be read.
   - The end audit counts each constant of the final environment that the file added; one the session did not insert is refused.
   - The guard dropped in 5b1ec6be (`ks-mark`) was unreachable: export.fs asks for a mark only after `simple-kind?`.
3. **Recursion.** `fact` (structural) and `lg` (well-founded) are safe and their values name no `_unsafe_rec`; the helpers are there
   beside them, marked **partial**, not unsafe, in Lean 4.35.0. Each safe one is checked by itself. A theorem about `lg` proved
   through `lg._unsafe_rec` is refused by both.
4. **`bx-ok?`** is unused: N5.

## Runs of my own (`elab`, seeds of format 2, gforth-fast; Lean with one thread)

| File | Lean | here | What it says |
|---|---|---|---|
| ok-all: theorem, def, block resting on unsafe def, unsafe axiom, raw partial `p : False := p`; environments swapped by setEnv | 1 (0 without async) | 0 | all refused; axioms, NOT PROVED (N3) |
| skip-all: the same under `debug.skipKernelTC`, and `addDeclWithoutChecking` | 0 | 1 | all five rejected; `z : False := t1` NOT PROVED |
| imp-bad, imp-badp, imp-opaque: a safe import resting on an unsafe or partial one | 0 | 4 | not checked, the constant named |
| imp-lie: the same through a further theorem, used by a safe and an unsafe one | 0 | 4 | both refused |
| imp-unsafe, imp-relaxed-user | 0 | 2 | not supported yet (N4) |
| imp-fine: a sound constant of that same module | 0 | 0 | accepted, no axioms |
| native: `native_decide` through `implemented_by` an unsafe def | 0 | 0 | False, NOT PROVED, its axiom named |
| eval-unsafe: `#eval` of an unsafe def, `rfl` about the safe one | 0 | 0 | 7 and 7; the safe one's own value counts |

The higher status than Lean's on imports and skip-all is the command's purpose: Lean does not check there.

## Forth style and reuse

Seven files (env-session, session, add-decl, export, closure, elab, print): 648 words, 66% of 1-2 lines, 33% of 3-5, none longer, no
missing stack comment, 2 lines over 90 characters. No new module-level state in the lines of this branch (`ks-mutual`, `ks-relaxed`,
`el-relaxed` are fields of context records). Reuse: looked for a second copy of the relaxed text, marks and list comparison;
`lf-relaxed-text`, `alone-mark` and `lists=` are used. Only N5. The duplicate and library-caller scripts were not run this time.

## Not checked

Init, tier, `make test`, the elab corpus and the front-end inputs; the branch's own faults; `elab --json` and `--strict-axioms`;
an `#eval` that forges memory through unsafe casts; the add-decl and elab lines above those listed; a hostile snapshot; Gforth
0.7.3. Two runs were lost before any result (thread limit; seeds of the old format) and one I stopped as too slow; none is counted.
Probes: `/tmp/claude-1000/s/332615979086/scratchpad/rc6/attack.py`, output `out1.txt` and `muts.txt` there (a reboot may clear them).

## Third look: the fixes of N3 to N5 (f91aa1c5, 211e5db4, 0bd82307 on tr-6b-last)

2026-12-22. N3, N4 and N5 are closed; nothing blocks. 0 critical, 0 high, 0 medium, 1 low (N6).
- **N3 closed:** ELAB.md and BRIDGE.md give the difference and its cause, the status rule names the one-task run, and the corpus case
  `refusal-caught` pins it: plain `lean` 1, `lean -DElab.async=false` 0, here 0 (run).
- **N4 closed:** `false-import-by-unsafe` ends with 4 and `unsafe-cast` still with 2 (both run); `tests/bridge/add-decl.fs` exits 0 (its
  "INTERNAL PANIC" lines are its own sweep of refused allocations). By reading, the new test only narrows the old one, so no 4
  becomes a 2; and it chooses only the text and code of a refusal already made (`unmet` gives 0 only on `cl-ok?`, as before), so no
  declaration gets further. A declaration that names both the wrong theorem and the unsafe constant may still get 2: refused.
- **N5 closed:** the word and its comment are gone; nothing in `src/` or `tests/` names it.
- **N6, low:** `tests/elab/corpus.txt`, `refusal-caught` has no line `status 0 axiom`. So the harness never runs it with `--strict-axioms`,
  though ELAB.md promises 6 there, and it counts the file as "accepted as Lean". I added the line in my copy: the strict run gives 6.
- Not run: the two new planted faults, the rest of the corpus, any suite.

N6 was fixed in 0d060ef5 (the line added, the case run with `--strict-axioms`: 6), by the orchestrator, not re-reviewed.
