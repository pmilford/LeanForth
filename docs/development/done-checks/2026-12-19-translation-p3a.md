# Done check: translation route, part P3a (library start-up, front end's first lines)

Date: 2026-12-19. Checker: independent done checker (read-only), on `main` at `1965a8dd`, pinned Gforth 1.0
and Lean 4.35.0. Verdict: **MIXED - works end to end for the cases run; not Done.**

Seeds in format 2 were made by the checker with `lean --run scripts/dump_ir.lean OUT Init|Std|Lean`
(11.4, 15.9 and 203.7 MB).

| Claim | What was run | Result |
|---|---|---|
| 1. The whole library starts and functions run | `bin/leanforth run --seed init.seed --seed std.seed --seed lean.seed --stats` | exit 0 in 23.6 s: bodies 381,548, initialised 27,568, failed 0, exports bound 223, runtime words missing 202 |
| 2. Lean's front end on `prelude` files of `#check` lines | `make test-il-frontend SEED=DIR JOBS=2`; three inputs of the checker's own (`#check Type 2 → Type`, `#check fun (p : Prop) (h : p) => h`, `#check (Prop → Prop) → Type 1 → Type`) compared with `lean` | 4 of 4 fixture cases and 3 of 3 own inputs print what pinned Lean prints |
| 3. Definitions, axioms and `import Init` do not work yet | `def T : Type 1 := Type`, `axiom A : Prop`, `#check Nat` without `prelude` | a definition or axiom stops the run with exit 5 (`runtime word not yet written: elab-add-decl`), no result; `import Init` is reported by Lean's own code as an error ("unknown module prefix 'Init'", result "failed"), process exit 0 |
| 4. Development flags never report a result after a failure | `run --no-init ... NAME`; `run --keep-going` on a failing seed and on a good one | `--no-init` with NAME: exit 5, NAME not run. `--keep-going` after a failed initialiser: exit 5, NAME not run. With no failure `--keep-going` runs NAME as usual |
| 5. Malformed seeds are refused | three edited seeds | an `L` record on a declared name, an `L` after the function's `F` record and an `N` on a closed term: exit 4 each |

Gaps found:

- There is no command that takes a `.lean` file: inputs are fixed strings in a compiled fixture.
- SEED.md's table of seed sizes and hashes is from format 1.
- An `L` record for a function name placed BEFORE that function's `F` record is accepted at load; the
  run then failed with another error (`no declaration`). The seed page's rule is enforced only when the
  function is already declared. Not run to the end.
- 202 runtime words are still missing; the counts 131, 364 and 8,892 of the progress entry are the
  implementer's runs, not repeated here.
