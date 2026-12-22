# Review of int-elab, `5a868b78..77df3470` (own commits only)

Commits: ed9abfe3, 3a482aba, cebfa344, c5e7c6f6, 5c8cae6c, 77df3470, and the lines both sides changed under src in the merge 4e5ca3c0
(aec9cae8 and 59df3d78 have none). AI review; it does not replace the owner's approval.

**Findings: 0 critical, 0 high, 0 medium, 4 low.** Verdict: may merge once L1 is fixed or has a plan row (the reuse rule asks that,
not correctness). No way found to reach "accepted" or exit 0 without our kernel.

## Findings

- **L1 (reuse; blocking by FORTH_REVIEWER.md 3a, small).** `cases-name`, src/bridge/cases-on.fs:118, is one more hand-written
  "name with one more part": `rec-name` (inductive.fs:262), `rec-taken` (add-decl.fs:233) and `child`/`rec+` (session.fs:171-172)
  do the same. check-duplicates.py does not see it (bodies under its size). One shared word beside name1, for example
      : name+ ( name c-addr u -- name' ) msg-new swap counted swap name-mk-str ;   \ name' owned
      : cases-name ( name -- n ) s" casesOn" name+ lx-keep ;
      : rec-name ( name -- n ) s" rec" name+ lx-keep ;
      : rec-taken ( name -- exc | 0 ) s" rec" name+ dup taken swap dec ;
  and `child` goes, or is defined by it. (Sketch, not run.)
- **L2 (test gap).** `definition`, cases-on.fs (`unsafe if 0 else 1 then`): the unsafe case is never run by a test. Planted
  "always 1": tests/bridge/cases-on.fs still passes. `elab` refuses unsafe blocks, so a file does not reach it today. Test it with an
  unsafe block put in the Environment by hand, or record it as "unreachable:". The report says `make cover-changed` was not run on
  this branch; it should be, before the tier.
- **L3 (documentation).** Checking under `debug.skipKernelTC` makes `elab` answer 1 by default where Lean answers 0. ELAB.md says so,
  but docs/project/BEYOND_LEAN.md has no row for it, and AGENTS.md asks for one ("could change an answer"). I think the behaviour is
  right (never an unchecked add); the owner should see it listed as a difference.
- **L4 (documentation).** ELAB.md, Mathlib table: "a structure ... an instance and three theorems"; the implementer's report says two
  theorems. One is wrong; I did not rerun the file. Also a blank line is missing before "### Files that import Mathlib".

## 1. Trust

- **casesOn.** `mk-cases-on` only returns a Declaration. Lean's mkCasesOn (CasesOn.lean) hands it to addDecl, so it goes through
  `elab-add-decl`, audit, `ks-need`, `ks-run`, `ks-insert` like any `def`. It enters Lean's map only after the kernel's ok, as the very
  object checked. A wrong but well-typed casesOn could not make a false theorem accepted; it could only make a `match` mean something
  else than Lean's. Against that stand the comparisons in part 2. A wrong name: `own-slots?` compares the slot's name with the object's.
- **Inductive block, one step.** ok needs one line written, as many slots as ConstantInfos, each of its name, no warning; then all are
  inserted in order, or none. The first ask without recursors is never inserted.
- **Library block with a warning.** Refused in the base and as a library step. The kernel writes the same warnings to every slot
  of a block (kernel/env-publish.fs, lf-slot-sets!), so asking any slot is enough.
- **skipKernelTC.** Both `...-without-checking` words use the same `guarded` path with the default fuel. Run:
  `set_option debug.skipKernelTC true in inductive Bad | mk (f : Bad → Nat)` gives 1, "non positive occurrence"; Lean refuses it too.
  A refusal there is never counted as Lean's own, so it cannot become a mere note with exit 0.
- **Exit codes.** The table and `outcome>code` moved unchanged; `rejected` planted as 0 is caught by tests/lib/lib.fs.
- **Merge 4e5ca3c0.** The combined lines of add-decl.fs keep the order audit, needs, run, insert. The output was cut there: the
  combined hunks of session.fs, closure.fs and the il files were not read as a diff (session.fs was read as a whole file).

## 2. cases-on.fs against cases_on.cpp

Read branch by branch: no difference found for the elimination level, PUnit at that level, the C[i] of other types (Pi and lambda,
default binders), hypotheses of the main and of other motives, nested minors, argument order, level parameters, abbrev hint. Four places
are written otherwise and give the same result:
- main minor known by its end's motive (`main?`), in C++ by counting constructors;
- fields taken as the first n binders (`minor-arg`), in C++ collected one by one; Lean's recursors put hypotheses last;
- safety from the inductive type (`ind-unsafe?`), in C++ from the constants used (mk_definition_inferring_unsafe);
- `T.rec` not a recursor: neither checks (C++ has only lean_assert). Not reachable from a file: T.rec is made with T.
Reducibility and the auxiliary-recursor mark are set by Lean's own code after the add, and so is the projection form (mkCasesOnViaProjs?).

Probe: `#print` with pp.all of 16 casesOn, `elab` beside pinned Lean, **all lines equal**, exit 0, 213 declarations accepted: indexed
family, mutual Props, mutual and nested (List, Option, Array) with a universe, two universes, an Acc-like Prop, empty Prop, empty Type,
equality-indexed Prop, `Sort (max 1 u)` with instance-implicit, strict-implicit and optional fields, structure with `extends`, class,
Prop structure, Exists-like, a type with a `Type → Type` field. `make test-recursors-bulk` for Init.Prelude: 125 of 125 equal.
Not probed: an unsafe type; mdata in a constructor.

## 3. R1 to R9

| | Code | Test |
|---|---|---|
| R1 | fixed; `simp [d]`, `rw [d]`, `split` run by me: 0 | corpus equation-lemmas, cli/elab.fs `unasked` |
| R2 | fixed (`unit-verdict`) | bridge/session.fs, planted fault listed |
| R3 | fixed (`.error` prints the marker first) | cli/elab.fs, planted fault listed |
| R4 | fixed; run by me: 1, "it uses unsafe declaration" | bridge/add-decl.fs, corpus unsafe-use |
| R5 | fixed | cli/elab.fs `examples-wrong` |
| R6 | fixed twice: a number as name, code no longer Lean's | bridge/session.fs, add-decl.fs |
| R7 | fixed ("wrong as written") | cli/elab.fs |
| R8 | faults and tests added | not replanted by me |
| R9 | fixed; two more copies of `minus?` replaced | lib/bytes.fs |

"Fails without the fix" rests, for R2, R3 and R5, on the listed faults and the implementer's word that they are caught: I did not run them.
R4 undone by me: tests/bridge/add-decl.fs fails, as it should.

## 4. Reuse and style

Searched: LIBRARY_WORDS.md for list-index and position words; grep in src/bridge, src/rt and src/il for index-of, position, open-pi, close,
locals-since, motive, `s" rec"`; `casesOn` in all of src. check-duplicates.py: none new or grown. check-lib-callers.py: passes.
check-layers.py: passes, both exceptions gone. cases-on.fs uses lctx.fs and inductive.fs well (open-pi, close, closed, ap-locals,
locals-since). `open-pis` differs from `open-all` on purpose (that one reduces). src/front/constructions.fs has an older casesOn on
another term representation; the bridge may not load it. New entry: L1.
Metrics (cases-on, exit-code, add-decl, session, elab): 363 words, 63% of 1-2 lines, 36% of 3-5, none longer, none without a stack
comment. New state: `co`, a context record; `cli-codes`, a table laid down while loading. No new variable. Baseline: one new file row,
exit-code.fs, with 1 global (that table).

## 5. ELAB.md

What I ran agrees with it: equation lemmas, unsafe use and unsafe declarations, skipKernelTC, inductive types, the last line's counts.
The Mathlib table was not rerun (see L4). My times say nothing: 17 s of CPU took 220 s on the loaded machine.

## Run and not run

Gforth 1.0.0 (gforth-fast), pinned Lean 4.35.0, seeds .claude/work/seed-format2, from a copy of 77df3470. `elab` on four own files;
tests/bridge/{cases-on,session,add-decl,inductive}.fs pass; recursors-bulk for Init.Prelude passes.
Own faults: no PUnit domain, caught; rejected as 0, caught; own block's warning ignored, caught by bridge/inductive.fs (it crashes, status 139;
unchanged it passes); R4 undone, caught by add-decl.fs; unsafe dropped, survives (L2); two survivors change nothing: minor premise's
binder info (always default in Lean's recursors), warning asked of the first slot only.
Not run: any suite, make tier, cover-changed, Gforth 0.7.3, the Mathlib files, the listed planted faults.

## What was done with the findings (branch int-night, 2026-12-21)

- L1: one word, `name-dot` (with `name-child` for a String already made), in `src/bridge/expr.fs`; `cases-name`, `rec-name`,
  `rec-taken`, `rec+` and `nested-recs+` use it and `child` is gone. The sketch's `name+` is another word of `src/rt/interp.fs`.
- L2: `tests/bridge/cases-on.fs` marks a type unsafe by hand; faults `ie-cases-always-safe` and `ie-name-child-drops-parent`, both caught.
- L3: row BI-26 of `docs/project/BEYOND_LEAN.md`; the owner is to confirm the default.
- L4: ELAB.md says two theorems, and the blank line is in.
