# Done check: translation route, step 5a (module-file reader, `import Init`)

Date: 2026-12-19. Checker: independent done checker (read-only), on `main` at `b35e35d5`, pinned Gforth 1.0
and Lean 4.35.0. Verdict: **MIXED - works end to end for the cases run; not Done.**

Seeds were rebuilt by the checker with `lean --run scripts/dump_ir.lean`; their SHA-256 equal the values
in the seed page.

| Claim | What was run | Result |
|---|---|---|
| 1. Lean's `importModules` imports Init, Std and Lean with Lean's counts | `make test-il-import SEED=DIR JOBS=2` | exit 0 in 67 s: 3 of 3 agree with pinned Lean (the harness compares the counts; the checker did not read them itself) |
| 2. Front end with `import Init` | `make test-il-frontend SEED=DIR`; nine inputs of the checker's own through `bin/leanforth run --lean-path DIR ... frontendImports K`, each compared with `lean` | 11 of 15 agree, 4 reported as "missing runtime word: elab-add-decl" (not as passes). Own inputs: `#check List.map`, `#print axioms Nat.add_comm`, `#check @Nat.rec`, `#reduce (fun x => x + 2) 3` print what Lean prints; `#check Nat.foo` and `#check (by omega : 5 < 3)` print Lean's error |
| 3. Declarations after `import Init` stop cleanly | `theorem foo : 1 = 1 := rfl`, `#eval (3 : Nat) * 4`, `#check (by omega : 3 < 5)` | each stops with exit 5 and "runtime word not yet written: elab-add-decl"; nothing is reported as accepted |
| 4. Damaged module files | copies of one Init module file, damaged six ways (cut in half; header marker; githash; a reference count of 1; a body pointer out of range; the root pointer out of range) | each is refused with an error message and Lean's result "failed"; no crash |
| 5. `--lean-path` | no argument; a folder that does not exist; no option and no `LEAN_PATH` | no argument: exit 4. A folder that does not exist: Lean's "unknown module prefix 'Init'" error. No default folder |

Gaps and wording:

- **Exit status.** An input Lean reports an error for (an unknown constant, a failing tactic, a damaged or
  missing module file) prints Lean's message and the result "failed", but the process exits 0, where
  `lean` exits 1. The development `run` command reports the status of the run, not of Lean's messages.
- **The stop is wider than the four forms listed.** Anything that makes the elaborator add an auxiliary
  declaration stops at the kernel call: `#check (by omega : 3 < 5)` and `#eval` of any expression too
  (`by simp` works on the tested goal only because it adds none). The line printed before the stop looks
  like a success.
- Not checked: the planted faults, the time and memory figures.
