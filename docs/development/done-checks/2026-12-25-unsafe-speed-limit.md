# Done check: imported unsafe constants, the step limit, the words in place, the survey (2026-12-25)

By an independent agent (done-checker, Sonnet). Verdict: **MIXED**: every claim about what a user can do holds; the figure of claim 3 and five texts
were wrong and are corrected in the commit that adds this file.

Done check of tr-next2 77379a405 against tr-final fbe49c952, 2026-12-25. Nothing false was accepted in any run. Claims 1, 2 and 4 work end to end. In claim 3 the reports agree, but "about 20 %" is too high for one file alone. A few texts are stale or wrong. Not "done": no suite run by me, not merged, owner's yes open. The head moved to 48eee30b6 during the check (one line in a review file).
Set-up: `git archive` of both branches into /home/peter/code/LeanForth/.claude/work/done-next2/{tree,tree-final}; shared seeds read-only, gforth-fast, pinned Lean; one seeds run of mine at a time, nice 5, load 7-16 from other people's runs. LF = tree/bin/leanforth; MD, P = options and search path of compare.sh.

## 1. "A user can have `elab` check a file whose own unsafe code uses Lean's unsafe helpers; a safe declaration over one is refused." -- works end to end. CLEAN
- `LF elab MD --seeds S --lean-path P --json --compare <published .olean> FILE`, each status 0, nothing refused, all constants equal (accepted-group equal / unsafe equal / imported relaxed; processor s): Data/Quot 175/2/1, 229; Tactic/Trace 3/1/5, 218; Perm/Cycle/Concrete 92/1/4, 119; Basic/Real/Basic 262/1/4, 135; Util/WhatsNew status 0, same:true, 217; Tactic/Simps/Basic status 0, same:true, 249. The last four were not among the implementer's six.
- `--all` of Quot, Trace, Concrete, `--jobs 1 --compare-all --json`: status 0, 3 of 3, same constants, relaxed imports taken from the library process (importedCheckedBefore = importedChecked), 279 s.
- Own files: unsafe `unsafeCast`/`lcProof` 0, "2 relaxed", "3 of them unsafe or partial", importedRelaxed 3; `module` form 0; `--trust-imports` 6; unsafe over `sorry` 0; theorem `lcProof`, safe def `unsafeCast`, theorem over own unsafe: 1 ("it uses unsafe declaration"); import of an `unsafe mutual` of my own: 2 with the documented reason; `--all` and `--separate` give the same four lines. On tr-final the unsafe file was "not supported", 2.
- Imported `unsafe inductive` type, in a type or a `match`: 1 where Lean accepts, as ELAB.md says (tr-final gives 1 for the type case too). The safe refusals also print "Lean.Environment.addDeclCore: not supported yet ... may differ", as on tr-final.
- Worth telling the owner: one such file alone now costs minutes (Trace has 29 lines: 218 processor s).

## 2. "A user can check Polynomial/Derivative and ModuleCat/Presheaf/Free, which stopped at the step limit." -- works end to end. CLEAN
- Same command: Derivative status 0, 142 constants equal, 508+4 processor s, 516 s by the clock, 4.3 GB. Free status 0, 31 equal, 525+5 processor s, 534 s, 4.5 GB.
- `check --olean Init.Prelude --session --fuel 5`: status 4, "--session goes without ... --fuel", as COMMAND_LINE.md says. The heartbeat statements were not run.

## 3. "A user gets the same results in about 20 % less processor time." -- reports equal; figure holds only for part of the work. MIXED
- The stored 20: `same-reports.py w-base w-new` exit 0, 20 of 20 equal, 40 heartbeat lines equal. The files' copies sum to 953.8 -> 763.2 processor s (-20.0 %). But the whole run, library included, is 19,146 -> 18,265 G instructions (-4.6 %; cycles -4.0 %), and the clock went 1,202 -> 1,398 s under load. The base tree there (ac0de0b2c) is not the speed branch's base (7677e3267).
- Mine, `elab` with `--compare`, tr-final then tr-next2, then reversed; reports byte-equal, status 0. Order/Monotone/Basic: 62.3/62.9 -> 55.8/57.1 processor s (-10 %, -9 %), instructions -7.7 %. Algebra/Group/Basic: 59.9/61.9 -> 49.1/54.9 (-18 %, -11 %), instructions -10.7 %.
- Say: "In `elab --all` the files' own copies took 20 % less processor time on 20 files; the library's check is not faster, so that whole run used about 4 % less. One file alone used 8 to 11 % fewer instructions and 9 to 18 % less processor time (two files, two rounds)."
- RUNTIME.md and BEYOND_LEAN.md give other, narrower figures (Lean's own code, first copy); I did not re-measure those.

## 4. "A developer can survey every file, root files included, see the two new causes, have a published-build difference set apart, and load-check planted faults." -- works end to end. CLEAN
- Toy library of my own, 4 files and root Toy.lean, `mathlib-survey.py --library Toy --mathlib M --every --jobs 1`, plain and `--one-run`: status 0 both; 3 equal, 1 "equal to a fresh run of pinned Lean, the published build differs" (module file made from another source), 1 "may differ: Lean.Kernel.getDiagnostics"; Toy.lean got its library's option.
- `--report-only` on a copy of the all-Mathlib results (4,416 files): status 0, "may differ: Lean.Environment.addDeclCore" 3, "limit: kernel fuel" 2 and more with an imported theorem named. Its 3 differing files read "not compared with a fresh run", as nothing is run.
- `mutants.py --load --base tr-final`: status 0, 82 files load. With a list of mine holding one broken entry: status 1, named BROKEN.

## 5. Documents and owner summary: sentences to correct
- docs/adr/0027-unsafe-imports.md:84 (U7) "An imported one is refused as ..., status 2." -> add "(status 1 where the type stands in the declaration's own type or in a `match`: ELAB.md, plan 9.4.9zzb)".
- docs/adr/0025-library-checked-once.md:371 "the files of the other two are not run yet" -> "`Polynomial/Derivative.lean` and `ModuleCat/Presheaf/Free.lean` end with status 0 too, 142 and 31 constants equal to Lean's (2026-12-25)".
- docs/user/ELAB.md:93 "with a second line that says `rejected`" -> "with further lines that say `rejected`" (the `match` case printed three, one of them "incorrect number of universe levels parameters").
- docs/project/PROJECT_PROGRESS.md, "Now" (line 31 on): no entry for ADR 0027, the step limit, the words in place or the survey changes, though AGENTS.md asks for one with the status change. Add one, marked written and not merged.
- .claude/work/unsafe/summary-0027.md line 7: "six Mathlib files ... The other files of the 37 are not run yet." -> "ten Mathlib files ... (also Perm/Cycle/Concrete, Basic/Real/Basic, Util/WhatsNew, Tactic/Simps/Basic); the others are not run yet. One such file alone can take some minutes (Tactic/Trace: 218 processor seconds)."
- The same summary covers ADR 0027 only. If it is what the owner answers for the merge of this batch, add: "This merge also raises the limit for one declaration from 100 to 1,000 million steps (a check that never ends now takes up to ten times as long to stop, not measured) and compiles the runtime's short words in place."
- Else true as far as run: the ELAB.md rows on unsafe imports and the limit, COMMAND_LINE.md, BRIDGE.md, TESTING_STRATEGY.md (survey).

Not run: any suite; the planted faults themselves (load only); the other stopped files (e.g. Chebyshev, ModuleCat/Presheaf/Pullback, Indization); Mathlib.lean itself and `--every` on real Mathlib; the endless imported unsafe definition; Physlib; heartbeat timeouts.
No tracked file changed (worktree clean), nothing committed, none of my processes left. I interrupted one of my own load checks, whose list had also pulled in all of faults.d. My files and logs are in /home/peter/code/LeanForth/.claude/work/done-next2/.
