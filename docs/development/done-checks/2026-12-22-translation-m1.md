NOT DONE: works end to end (the claim holds when run; the user page is false about theorems; 2 recorded cases now fail)

# Done check, slice M1 (checker A), main ecb05050, 2026-12-22

Claim: "A user can load a file that imports Mathlib and get the #check, #print and #reduce answers Lean gives."
Setup: private `git archive ecb05050` copy; GFORTH gforth-fast; seeds seed-format2 (not remade); Mathlib module files
read only; one run at a time, nice -n 5, ulimit -u 1200, env -i; every file also run by pinned `lean FILE`.
Command (root of the copy; LEAN_PATH = Mathlib's and its packages' lib folders):
`bin/leanforth run --lean-path TOOLCHAIN/lib/lean --seed init.seed --seed std.seed --seed lean.seed
--seed tests/il/fixtures/check-file.seed checkFile FILE.lean`

## What holds (stage: works end to end)
- RUN.md example: exit 0, output exactly as printed (18.8 s, 1.9 GB; lean 0.9 s).
- 8 own files (lattice, group, finite sum, reals, Nat.Prime, implicit arguments, unknown names, syntax errors):
  stdout equals Lean's byte for byte, "ok"/"failed" equals Lean's exit status. 17-28 s, 1.9-3.2 GB.
- `import Mathlib` (all of it), #check, #reduce, #print axioms: as Lean; 84 s, 8.7 GB (lean 9.7 s, 6.9 GB).
- Missing module, missing dependency, truncated .olean header (Qq): Lean's message, "failed". Half-length
  Mathlib/Order/Basic.olean: "malformed region", "failed" (lean exit 139).
- Nothing false was accepted. Wrong `addDecl` of False, the same under `debug.skipKernelTC`, and two theorems over a
  false imported theorem (own module built with skipKernelTC): each refused by name, "failed". Lean accepts the last
  two. False theorems by `rfl`, `decide`, `le_refl`: errors as Lean's, `sorryAx` in #print axioms.
- bin/leanforth exits 0 also when the printed result is "failed" (the result is the printed word).

## What does not hold
1. `theorem` and `def` in such a file are NOT refused. They are checked and accepted, silently.
   The two recorded cases' exact texts (cases.lean kernel-theorem, kernel-def) both print `"ok"`, exit 0.
   tests/il/mathlib-cases.py wants "failed" for them, so `make test-il-mathlib` and `make reference-mathlib-imports`
   (in make daily) would report both WRONG (from the verdict function; the suites were not run).
2. `sorry` (warning, "ok"), `axiom Bad` and a theorem from it ("ok"): as Lean, but `run` prints no report and no NOT
   PROVED. `"ok"` is Lean's status, not a statement that anything was proved.

## Wrong sentences, with corrected wording
- docs/user/RUN.md:167-169 "A theorem or a def in such a file is refused, until the command elab exists": false.
  Write: "A `theorem`, `def` or `example` in such a file is given to LeanForth's kernel, which first checks the
  imported constants it uses; a refusal is an error and the result is "failed". `run` prints no report of what was
  accepted or of axioms: use `elab` (ELAB.md) for that."
- docs/user/RUN.md:195-198 "Nothing here is checked by LeanForth's kernel ... theorem, def, notation or macro ... is
  refused ... not checked yet": false (notation and macro work as in Lean). Write: "`#check` and `#print` show
  statements as Mathlib's files hold them; showing one does not check it."
- docs/user/RUN.md:198-200 "#print axioms NAME after a refused theorem still prints 'does not depend on any axioms'":
  false; it prints `'NAME' depends on axioms: [NAME]`. Delete.
- docs/user/RUN.md:204-205 "31 of the 34 print what Lean prints and 3 are refused": the two declarations are no longer
  refused. Rewrite the two cases, run `make reference-mathlib-imports`, then give its counts.
- docs/user/RUN.md:367-369 "a declaration that names an imported constant is refused by the kernel": false.
- docs/user/RUN.md:7-8 "nothing it prints is checked by LeanForth's kernel": add that a file given to `checkFile`
  has its declarations checked.
- docs/project/PROJECT_PROGRESS.md:35 "3 are refused ... theorems and definitions in them are refused by `run`": false.
- docs/project/PLAN_DRAFT.md:872 "3 refused ... a theorem or def in it is refused until elab": false.
- tests/il/mathlib/cases.lean:7 and 183-189 (test, not a user page): expect the old refusal.

## Notes (not claimed, no wording to fix)
- Files that call `run_cmd ... addDecl` took 280 and 301 s (Lean 1.1 s) on a machine at load 22; cause not examined.
- Kernel errors are shorter than Lean's ("declaration type mismatch in declaration 'bad'", without the two types).

## Not run
make test-il-mathlib, reference-mathlib-imports, daily, CI (brief: no suites); RUN.md's timings on a quiet machine
(mine, loaded: Order.Basic 17-20 s, 1.9 GB, consistent); seeds not remade; Forth review log only spot-checked.
Inputs and outputs: /tmp/claude-1000/s/332615979086/scratchpad/done-m1/in and /out.
