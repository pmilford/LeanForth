# tr-m1: slice M1 (Lean code that arrives with an import runs as Forth words)

Written: `src/il/ir-object.fs` (IR.Decl objects -> il.fs records), `src/il/program.fs` (stubs keyed by the
Decl object, compiled at the first call), rules in `src/rt/interp.fs`, folders in `src/rt/io.fs`;
tests, 19 planted faults, `make test-il-mathlib` and `make reference-mathlib-imports` (daily).
Run 2026-12-21, gforth-fast, 4 at a time: 31 of 34 cases same as `lean FILE`, 3 refused as pinned, 0 wrong.
Remove this file before the merge.
