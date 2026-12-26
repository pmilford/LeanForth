# Done check: tr-witt (3a5441142), against main (191d3baf9), 2026-12-26

By an independent agent (done-checker, Sonnet). Verdict: **MIXED**: claims 1, 2 (6 of 17 run), 3 (`module` files) and 6 hold; claim 4 holds only for refused operations;
two sentences of ELAB.md are wrong and PROJECT_PROGRESS says nothing of the batch. Nothing false got status 0 except the difference ELAB.md names.

Set-up: rerun-80 and physlib-run, read only; seeds seed-format2 (Mathlib) or a copy in done-next4/clone (own files); gforth-fast; pinned Lean for the own modules; one elab run of mine at a time, nice 10, jobs 2 or less;
a Physlib run and other agents beside (load 2.2 to 4.1). M = Mathlib folder; MD, P as in done-next3/env.sh; `LF` = <tree>/bin/leanforth. Logs: done-next4/logs, scripts run.sh, small.sh, chain*.sh.

## 1. "A user can check WidePullbacks, Order/LiminfLimsup and Topology/Order/LeftRightLim with status 0 and every constant equal to Lean's." -- works end to end
- `LF elab $MD --seeds S --lean-path $P --json --all LIST --jobs 2 --free 9000 --compare-all --results F` (3 files and 5 of claim 2): exit 0, "files":8,"status0":8. Equal: 317, 354, 82; different/otherProof/onlyHere/onlyInLean 0; refused 0.
- Main, the three alone: exit 2, each 2 with `Lean.Environment.addDeclCore: ... the run may differ`, constants equal there too.

## 2. "A user can check the 17 files that failed on comm_ring_aux₂, with status 0 and equal constants." -- works end to end for the 6 run
- In the run above: Frobenius 65, Verschiebung 31, Teichmuller 21, Isocrystal 115, FontaineTheta 38 equal, status 0.
- Alone: `LF elab ... --json --compare <MulP.olean> Mathlib/RingTheory/WittVector/MulP.lean`: rerun-80 exit 0, 17 equal, refused 0 (150+3 processor s); main exit 2, "cannot check without the hidden parts" (25+2 s).
- `--trust-imports` MulP: exit 2, same text, as ELAB.md:172 says. Not run: the other 11.

## 3. "A user can have a wrong import refused with status 1, told by module, though Lean accepts it." -- works end to end in files with a `module` header
Own modules (logs; small/): MyWrong (unchecked wrong certificate), MyThm (hidden wrong proof), MyRight (right twin). Pinned `lean` on the three users: exit 0.
- `LF elab UseWrong.lean` 1, UseThm 1: `rejected: it uses the imported 'X', which LeanForth's kernel rejected; it is of the module M, and Lean does not check imports`. UseRight 0 (main: 2; main on UseWrong: 2).
- `--all wrong.list --jobs 2`: exit 1; Fine and UseRight 0, both wrong ones 1. The list's lines only count (`refused: 1`); the module is named in the file's own report, not in the line.
- A file WITHOUT `module` over MyWrong: 1, `which LeanForth's kernel rejected`, no module, no word on Lean. So say "a file with a `module` header".
- `--trust-imports`: UseWrong 2, UseRight 2 (nothing accepted); **UseThm 6, `bad2: accepted on trust`, bad2 : False**. Documented (ADR 0026, status 6, never "accepted"), same on main. `--separate --trust-imports` list: exit 2.

## 4. "A user can see in a list's line why a file has status 2, also with a Lean error." -- integrated; works for refused operations only
- `--all four.list`: Spawn, SpawnWrong (spawn and a wrong theorem), DirWrong end `..., the first: IO.Process.spawn|System.FilePath.readDir: LeanForth refused it ... (status 2)`; OnlyWrong (1) and Fine (0) name none. Main names none of them.
- **Fails:** Indu (unsafe inductive and a wrong theorem) and IndOnly (the unsafe inductive alone): `Lean reported errors; no declaration counts as accepted (status 2)`: no cause, no count. Same for the trust-imports lines of UseWrong, UseRight.
- ELAB.md:502 "(Not where only a declaration was refused: the line then counts it, ...)" is false: the refusal is itself a Lean error, so nothing is counted.
  Write: "Where a declaration was refused the line may say only `Lean reported errors ... (status 2)`; the file's own report (`--results`) names the declaration and why."

## 5. "A user reads true texts on the wrong import, the third status-0 difference and the import that never ends." -- MIXED
- Wrong import (ELAB.md:166-167): true, in its section on `module` files.
- Third difference: true. Own HidNeed/UseHid: pinned lean exit 1, `(kernel) unknown constant '_private.HidNeed.0.hush'`; `LF elab UseHid.lean` 0, `eta: accepted`.
- ULoop: `timeout 60 LF elab ULoop.lean`: 124, prints only `Terminated.`, no report, no process left. `timeout 600`: ends by itself after 90 s, status 3, `spin: not checked: out of fuel`.
- Growing body (x x x, own LoopG): pinned lean `deep recursion`; `timeout 120`: 124, only `Terminated.`, no process left. Hours or days not run.
- **ELAB.md:705 wrong:** "The time limit of a list (`--all`) ends such a file": a list has no time limit unless `--max-seconds` is given (src/cli/elab-all.fs, default 0; ELAB.md:509).
  With `--max-seconds 60` it works: `stopped: the process of this file passed its limit ... (status 3)`, Fine 0.
  Write: "In a list, `--max-seconds S` ends such a file; for a single file, `timeout 600 bin/leanforth elab ...` ends it with status 124 and no report."

## 6. "A user loses nothing that worked." -- holds (10 files)
- Analysis, NumberTheory, Combinatorics, Data, LinearAlgebra, Geometry, GroupTheory, CategoryTheory, Topology, MeasureTheory; `--all c6.list --jobs 2 --compare-all`: rerun-80 exit 0, 10 of 10 status 0 and equal; main the same.
- Processor s (user+sys): rerun-80 819.5, main 814.9 (+0.6 %); by the clock 560 and 558 s; load 3.1 to 3.8 and 3.2 to 3.6. One run each.

## 7. Plan and progress
- PLAN_DRAFT.md 9.4.9zzg is true (written; Forth review, trust review of the code, owner's yes open): no review of this code is in docs/development/forth-reviews or LOG.md. ADR 0024's amendment is "proposed".
  It changes what the checker accepts, so the review gates of AGENTS.md apply before main. No row names the cause in a list's line.
- PROJECT_PROGRESS.md "Now, next, later" has no entry for this batch (and its header says 2026-12-24 over entries of 12-25). Proposed entry, to add at the merge with the true stage:
  "2026-12-26 (branch tr-witt, written; review and the owner's yes open): `elab` checks a `module` file over an import that only its hidden parts make right. MulP and five more of the 17 Witt-vector and perfectoid files,
  which had status 2, end with 0 and all constants equal. A wrong import is now status 1 and names its module. WidePullbacks, Order/LiminfLimsup and LeftRightLim end with 0 and equal (Lean's own types in kernel errors).
  In `--all`, the line of a file with status 2 names a refused operation. Known: status 0 where Lean says `unknown constant` (9.4.9zzi); an import that grows as it reduces keeps a single file busy (9.4.9zzh)."

Not run: 11 of the 17; any test suite, coverage, tier, CI; Physlib; the Mathlib survey; `--trust-imports` on Mathlib beyond MulP. So no claim is "done".
Note on the run: env.sh resets `D`, so my copy of tree and seeds first landed in done-next3/clone; I moved both to done-next4/clone at once; nothing that was there before was changed.

## Answers (branch tr-witt, 2026-12-26)

- **Claim 4:** ELAB.md now says what the line leaves out (a declaration refused beside an error of Lean's). That the line names the first refused declaration and why is plan row 9.4.9zzk.
- **Claim 5:** ELAB.md and ADR 0024 say that only `--max-seconds` ends a file of a list, and that `timeout` leaves no report.
- **Claim 7:** PROJECT_PROGRESS.md has the entries. The reviews of the code are in `docs/development/forth-reviews/` (2026-12-26-assumed-imports.md, 2026-12-26-batch-without-shared-check.md) since the checked version.
