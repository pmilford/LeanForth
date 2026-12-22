# tr-m1: slice M1 (Lean code that arrives with an import runs as Forth words)

Remove this file before the merge.

**What runs.** `bin/leanforth run --lean-path LIB --seed init.seed --seed std.seed --seed lean.seed --seed
tests/il/fixtures/check-file.seed checkFile FILE.lean`, with LEAN_PATH the module folders of a built Mathlib,
prints what `lean FILE.lean` prints for the `#check`, `#print` and `#reduce` lines of a file that imports it.
`make test-il-mathlib SEED=DIR MATHLIB=DIR` (13 cases), `make reference-mathlib-imports` (all 34, in `make daily`).

**Result, 2026-12-21, gforth-fast, four at a time on a busy machine.** 31 same byte for byte, 3 refused as pinned
(a theorem, a def, a truncated `.ir`), 0 wrong, of 34. This run came before the last clean-up of interp.fs, io.fs and
program.fs; the 13 routine cases were run again on the final source, three
at a time: 10 same, 3 refused as pinned, 31-65 s and 2.5-4.3 GB each (native Lean 0.3-2.3 s, 0.2-1.8 GB).

**Seconds and GB (LeanForth; native Lean in brackets).** nat-notation 70 s 3.3 (1.1 s 1.0), order-basic 75 s 3.5
(1.5 s 1.1), linarith 91 s 4.3 (3.4 s 1.8), topology 81 s 4.2 (3.8 s 1.7). Order.Basic alone, quieter machine: 28-30 s
(0.8 s). Same busy hour, one at a time: 62.6 s, of which loading the seeds alone took 52.5 s; on Gforth 1.0 131 s.

**How.** `src/il/ir-object.fs` reads Lean.IR.Decl objects by row tables into il.fs's records, every shape checked;
`src/il/program.fs` keeps one record per Decl object (its address, counted; never its name) with a stub that compiles
it at the first call; package symbols by Lean's getSymbolStem; heartbeats put back after each compile;
`src/rt/interp.fs` has run_init, the exceptions and Lean's texts with the C++ lines; `src/rt/io.fs` tells a folder.

**Library words used:** memo, slab, context, bounds (finally, cell-take, err-labelled, cell-pair@), bytes. None new
in src/lib: no general operation was missing. struct-type? moved to il.fs (was seed-read's compound?).

**Fixed on the way:** emit.fs compiled a box of a struct as a small number's; now refused (fault tr-m1-struct-boxed).

**Not done, not verified.**
- Lean's rule for a declaration found by its C export name (lookup_symbol): such a one is compiled, not looked up; a
  search of the sources of Mathlib and its packages found no @[export].
- interpreter.prefer_native=false, main, folder listings (slice M2). A `theorem`, `def`, `notation` or `macro` after the
  import is refused by the kernel bridge; two refusals are pinned, notation was only looked at by hand.
- Code reached from a task on another thread: compiling writes the dictionary (part P6).
- The tier was not run. The Forth review is open (check-forth-quality warns); the style baseline of four files was
  raised for it to judge (row tables count as globals).

**Better than Lean met:** BI-21, a module file cut short ends pinned Lean with a segmentation fault; LeanForth names it.

**Checks, 2026-12-21.** pre-tier.sh and `make cover-changed BASE=main` exit 0; unit tests of il/ and rt/interp, rt/io on
both engines; 20 of 20 planted faults caught on the final text; test-il-run-e2e 131 of 131; test-il-import
3 of 3; test-il-frontend 35 of 40, the 5 listed differences as before; test_tested_tree.py: 46 of 53 passed, the 7
Push tests failed on fork (push.sh's own ulimit 500, a busy machine) and passed when run again alone.
