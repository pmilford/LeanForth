# Forth & trust review — tr-gaps-3 (ADR 0024 R9), 1320fc97..ec8fe0f7

Scope: `git diff 1320fc97 ec8fe0f7` — src/bridge/{add-decl,closure,compare,module-export,module-parts,names,recheck,session,settled}.fs, src/cli/elab.fs, src/rt/array.fs, and docs, tests and planted faults. Read the ec8fe0f7 export at /tmp/claude-1000/s/685752176226/scratchpad/done4/src and ran it; built my own attacks under .../scratchpad/review4. Gforth 1.0.0 (.tools/gforth/bin/gforth, gforth-fast), pinned Lean 4.35.0 (.tools/elan/.../v4.35.0/bin/lean).

Findings by severity: blocking 0, high 0, medium 0, low 2, informational 1.

## Trust traced (no finding)

The three commands refuse the planted holes for the right reason:
- `elab N1.lean` (TwoFace: `Claim:=True` checked, `Claim:=False` published): status 2, "Claim: ... the public part of its module, which other modules import, has another constant of this name" and "claim_holds: ... it uses 'Claim', which the public part of its module gives as another constant". The honest twin H1 (`True`/`True`): status 0, both accepted.
- `elab N4b.lean` (Restate: theorem checked `True`, published as `axiom False`): status 2, refused.
- My own attack A2 (two_faced published through `addConstAsync`/`commitConst`): status 2, refused.

Why it holds: `public-part` (cli/elab.fs) builds the exported ModuleData with Lean's own `mkModuleData` over the finished `el-final` after `finalize-task-manager`, so the set of public constants is exactly what `lean -o` would write (entries are not compared, and are correctly passed as empty). `settle`'s `public-read` then checks every public constant against the final Kernel.Environment by the name *inside* it via `shown-as?`: same object / `expr-eqv`, or `hidden-as?` (an axiom of equal type+universe params, unsafe iff the real one is unsafe/partial). `misshown?`/`strays-each` feed `claims?`, so a two-faced stand-in that "claims nothing" as a bare def is still reported. A public name the final env lacks is a stray (`stray-lacking?`) and reported; the importer side of that case is the documented open limit (BI-29 / plan 9.4.9ze), and `elab` refuses the importer (verified on my useA1/useN1 shape via pinned Lean: `#print axioms no` → False only in the importer).

`public-part` fails closed: `make-module-data` runs under `exit-fault io-value`, so a throw gives status 5, never a false "accepted". elab checks only the exported part; check --olean compares exported **and** server against private (`outer-each` over `mp-outers`). This is correct — importers import at the exported level, so the exported part is the trust-relevant one for elab; faithful to R9.

mkModuleData faithfulness (brief q2): by report time all async tasks are finished; the public-branch `constNames`/`constants` (incl. `looksLikeOldCodegenName` names from the kernel env) are computed identically to `writeModule`, and each such name is found in `in-final` (the same kernel env), so no honest file is falsely refused. The join scan (458,137 rule-form axioms, 0 others) agrees.

Planted-fault check: applied `r9-hidden-of-any-type` and `r9-any-kind-hides` from tests/mutants/faults.d/tr-gaps-3.toml to compare.fs; both are caught by `tests/bridge/compare.fs` (INCORRECT RESULT on the hidden-as?/same-statement? cases), for the stated reason. faults.d covers compare.fs, module-parts.fs and module-export.fs words; test targets exist.

## Low

- L1 (cli/elab.fs `public-part`, trust-model note): calling `mkModuleData` during the report phase (after the `---- LeanForth's report ----` banner) executes file code — a file-registered `reservedNamePredicate` (an env extension) runs during `env.find?` of names not in the branch. I confirmed this: a planted predicate's `IO.println` injected a fake `"<name>: accepted; ..."` line into elab's text report (scratchpad/review4/A2b). This is inside ELAB.md's stated model ("guards against mistakes, not against a file written to deceive it"; file code shares the process), so not a trust break — but it is a new point where untrusted code runs *after* the banner, and could interleave fake report lines or `exit(0)` to forge a clean `--json`-less report. Fix/record: one line in ELAB.md noting that the public-part computation itself runs file code; no code change needed for the threat model.
- L2 (compare.fs `hidden-as?`): the word accepts *any* real constant (constructor, recursor, inductive, def) shown as an axiom of equal type/universe/safety, not only a thm/hidden body. A4 (publishes a structure's `S.mk` constructor as an `axiom` of the ctor's type) is `elab`-accepted (status 0). This matches R9's normative sentence ("be shown as an axiom of equal type and universe parameters that is unsafe just when the constant is unsafe or partial") but is broader than its parenthetical "(what addDecl writes for a hidden proof or body)". I could not turn it into False: showing a constant as an axiom is strictly weaker, and pinned Lean's importer (my useA3/useA4) rejects the downstream proofs (projection/recursor no longer reduce). Suggest no code change; optionally drop or soften the parenthetical so the text and code agree.

## Informational

- I1: elab not checking the server part is correct and documented; no over-claim found in ELAB.md/report text.

## Forth style

`python3 scripts/forth-metrics.py --words 10` on the 6 changed src files: 577 words; lines 1-2 70%, 3-5 29%, 6-10 0%, >10 0%; no missing stack comments; no line over 90 chars; longest definitions are 5 lines (add-decl.fs, unchanged by this branch). No `IF`-chain-for-CASE, no VARIABLE-as-register, no raw field offsets introduced. New words are small and commented. No style finding.

## Reuse (searched)

Searched LIBRARY_WORDS/FORTH_LIBRARY, `grep -rn` across src/ by name and by shape for the four new general helpers, plus `@ ?dup if swap array-each`, `nmap@ 0= if 0 then`, `nmap@ dup if nip then`. Ran scripts/check-duplicates.py and check-lib-callers.py exist (baselines present).
- `held-each` (rt/array.fs) — a library word; replaces the `@ ?dup if swap array-each else drop then` copies in `mp-each-file` and `strays-each`; `mx-each-file` delegates to `mp-each-file`. No leftover copy of that shape in the reviewed tree.
- `nmap-of` (bridge/names.fs) — replaces the `nmap@ 0= if 0 then` copies in `lean-of` and `ks-library-of`. No leftover copy.
- `unlike-each` (bridge/compare.fs) — shared by `outers-like?`, `parts-agree`/`outer-agrees` (module-export), and `public-read` (settled). One implementation, three callers; justified.
- `outer-each` (bridge/module-parts.fs) — walks a module's two outer parts; closure.fs's `ok-each` cannot carry data items, so a distinct word is justified.
No new library word without a caller, no renamed-copy module. Pre-existing near-duplicate: `misshown?` and `present-in?` (mvars.fs) share `nmap@ dup if nip then`; pre-existing, not introduced here — minor, worth folding into a `nmap-flag?` later, not blocking.

## Not looked at / limits
Did not repeat the writer's suite runs (Init check --olean 444s, the two Mathlib --compare, full modules.txt). Did not run the full mutant harness (ran 2 faults by hand). `tests/bridge/module-export.fs` needs LF_LEAN_LIB; ran compare/recheck/rt-array unit tests (pass). No human review of the trusted semantics (AGENTS.md gates) is replaced by this.

## What was done on the findings (2026-12-22, branch tr-gaps-3)

- **L1: rated high by the coordinator and fixed, not only noted.** The public part is made at the end of `elaborated` (`public!`, src/cli/elab.fs),
  while the file's own code is let run: before the report's first line, with the process's way out still guarded, its time counted as
  Lean's code. The report only reads it. On ec8fe0f7 a hook that calls `IO.Process.exit 0` ended the command with status 5
  ("Gforth ended with status 0"), not 0; now 2, with the reason. Cases `line-from-the-writer`, `exit-from-the-writer`, each as text and as JSON,
  run bin/leanforth itself and fail on ec8fe0f7.
- Found beside it, older than the range: a line left in the buffer of a second handle on `/dev/stdout` was printed inside a report longer than its
  own buffer. All buffers are written before the report's first line now (`io-flush-all`; case `line-left-in-a-buffer`).
- **L2**: the words in brackets of ADR 0024 R9 say now that any constant shown as such an axiom passes, and why that is safe.
- From the done check of the same commit: whether the file is a `module` is read from its text, and both copies in Lean's environment must
  say the same at the end, else nothing of the file counts, status 2 (`?own-header`).
- These fixes are not covered by this review: they need a re-check.
