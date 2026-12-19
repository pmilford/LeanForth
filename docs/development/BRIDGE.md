# The kernel bridge (`src/bridge/`)

Part P4a of the translation route ([TRANSLATION_ROUTE.md](../design/TRANSLATION_ROUTE.md)).
Lean 4.35.0 implements some functions on `Expr`, `Level` and `Name` in C++ with no Lean
body. Translated Lean code calls them as `@[extern]` functions. The bridge is a Forth port of
that C++, on the runtime of `src/rt` ([RUNTIME.md](RUNTIME.md)) and the libraries of
`src/lib`. It is untrusted: it is not the kernel and confers no validity on anything.
`bin/leanforth run` ([RUN.md](../user/RUN.md)) loads it through `src/load/run.fs`.

## What it provides

Every word below is in the word list `lf-rt` under Lean's C name without `lean_` (`_` as
`-`). The IL binds the extern to it. Each borrows its arguments and gives a counted result,
as the C signatures do. The two exceptions are `instantiate-expr-mvars` and
`instantiate-level-mvars`: they own both arguments and give the pair `(mctx, x)`.

| Words | C++ ported | File |
|---|---|---|
| `expr-mk-data`, `expr-mk-app-data`, `level-mk-data` | `kernel/expr.cpp` 105-126, `level.cpp` 44-52 | `data.fs` |
| `expr-instantiate`, `-rev`, `-range`, `-rev-range`, `expr-instantiate1` | `kernel/instantiate.cpp` | `bvars.fs` |
| `expr-abstract`, `expr-abstract-range` | `kernel/abstract.cpp` | `bvars.fs` |
| `expr-lift-loose-bvars`, `expr-lower-loose-bvars`, `expr-has-loose-bvar` | `instantiate.cpp`, `for_each_fn.cpp` | `bvars.fs` |
| `expr-eqv`, `expr-equal` | `kernel/expr_eq_fn.cpp` | `eq.fs` |
| `level-eq` | `kernel/level.cpp` | `level.fs` |
| `expr-lt`, `expr-quick-lt` | `library/expr_lt.cpp` | `lt.fs` |
| `replace-expr`, `find-expr`, `find-ext-expr` | `kernel/replace_fn.cpp`, `for_each_fn.cpp` | `replace.fs` |
| `instantiate-expr-mvars`, `instantiate-level-mvars` | `library/instantiate_mvars.cpp`, `scope_cache.h` | `mvars.fs`, `scope.fs`, `names.fs` |
| `internal-get-option-overrides` (Lean's empty Options, by the export `lean_options_get_empty`; part P3a) | `util/options.cpp` 59-65 | `options.fs` |
| `profileit` (the function run, as with the option `profiler` off, read through the export `lean_get_profiler`; with it on an internal panic; part P3a) | `library/time_task.cpp` 85-90 | `profile.fs` |

`words.fs` holds the import mechanism. `import:` names a Lean function the C++ calls back,
such as `Lean.Expr.app._override` or `lean_assign_mvar`, by its C name or its Lean name.
`bridge-bind` finds every import once the seeds are compiled, before they are initialised
(`src/load/run.fs` sets IL's `load-bind` to it), by `bridge-find`, which the same file sets to
IL's `il-find` (the runtime's words, the not-yet words, the compiled Lean code): the bridge
looks up no name itself, as `tests/core/check_log_isolation.py` requires of every layer but
the runtime and IL, since the bridge will share a dictionary with the kernel; once the
compiled program is sealed,
nothing is bound or added (`bridge-sealed?`), and an import not found THROWs
`bridge-unbound` when called.
`expr.fs` holds the field, data and update words. The update words give back the node itself
when no child changed, as `update_app` and the other C++ update functions do.

## Fidelity to the C++

The port keeps the C++'s order of visits, caches and sharing, so the results match pointer for
pointer as well as structurally:

- Clang evaluates call arguments left to right.
- `map_reuse` runs from the last element back.
- `replace_rec_fn` caches by `(node, offset)` when a node is not likely unshared.
- `for_each` visits constants, bvars and sorts every time.
- `expr_eq_fn` checks the hash first and keeps a pair cache below the root.
- `instantiate_mvars.cpp` has two passes. Its write-backs go through Lean's own
  `assignExp` and `assignLevelMVarExp`.
- Its `lift_fn` keeps an origin map.
- `scope_cache.h` checks generations and walks down after a scope is re-entered.

Pointer-keyed caches live on `lib/memo.fs`. Their keys are kept alive until the end of the
call, as the C++'s `m_saved` keeps them. No result depends on address order: the memo goes
through its entries in insertion order.

## Recursion

The walks recurse natively, as the C++ does, instead of on `lib/frame.fs` (the review's M5,
accepted by the lead architect on 2026-12-19). The C++ order of visits is observable in caches
and sharing, and the native form keeps it with no extra state. The cost is depth, so `run`
gives Gforth `-d 64M -r 128M -l 64M` (virtual memory: a run uses only what it reaches). An
overflow is Gforth's THROW (-3 the data stack, -5 the return stack, -2058 the locals stack),
never a wrong result; the walk's records are freed on that path (`tests/bridge/deep.fs`), and
the partial results on the data stack are left, which is accepted because the run then ends.

Depth of `F (F (... leaf))` that each function survives, measured 2026-12-19 on gforth-fast
1.0.0 with `run`'s stacks (`-m 1G -d 64M -r 128M -l 64M`; pinned Lean 4.35.0: the review's
measurement of the same day):

| Function | LeanForth | Pinned Lean |
|---|---|---|
| `expr-instantiate1`, `expr-abstract` | ok at 3M, THROW -5 at 4M | ok at 4M |
| `expr-eqv` | ok at 2M, THROW -2058 at 3M (the locals stack since the re-check's S3; -5 before) | ok at 4M |
| `instantiate-expr-mvars` | ok at 3M, THROW -5 at 4M | ok at 2M, overflow at 4M |

At `-d 16M` the data stack filled first (THROW -3 near 2M for instantiate, 0.5-0.7M for
`eqv`), so `run`'s data stack was raised with its return stack. `eqv` reaches about half of
Lean's depth; the others reach Lean's range. `run-bridge.py --deep` (in `make test-bridge-e2e`)
pins these stacks: `BridgeTest.deepCheck 1000000` runs a term a million levels deep through
`instantiate1` and `eqv` by `bin/leanforth run` and must print pinned Lean's line
(`tests/bridge/fixtures/bridge-deep.expected`). With `-r 16M` it stops with THROW -5, with
`-d 16M` with THROW -3 (fault `bridge-run-stacks-small`).

## Tests

- **Differential test:** `make test-bridge-e2e`, or by hand
  `GFORTH=... python3 tests/bridge/run-bridge.py`. `bin/leanforth run` of
  `BridgeTest.report` on `tests/bridge/fixtures/bridge.seed` must print pinned Lean's lines,
  `bridge.expected`. Run on 2026-12-19, it printed `8892 of 8892 lines equal`:
  - 375 terms (200 constants of Init, hand-made edges, the review's 111 probe cases and the
    re-check's 10), each through every function above;
  - 600 metavariable cases, 33 expressions and 9 levels in 8 contexts, with direct, delayed,
    nested, short and unresolvable assignments and the write-backs;
  - every pair of 66 terms through `eqv`, `equal`, `lt` and `quickLt`;
  - the reviews' probe lines (351): 32 expressions with delayed assignments, redirects and
    origins in `lift_fn`, their sharing signature after `instantiateMVars`, 29 levels for each
    branch of `mk_max` and `mk_imax`, and 53 terms built at run time against a second build
    of each (binder info, `KVMap` and data-value orders, bvars past 32 bits); the re-check's
    42 expressions and 6 levels (`nestExprs`, `nestLevels`): delayed chains three deep, a
    delayed mvar nested in its own argument (the result scopes that `scope_cache` merges),
    pending values with a let, mdata and a projection, lifts to 1048574.

  `python3 scripts/bridge_fixtures.py [LEAN]` remakes the fixtures from
  `tests/bridge/fixtures/Bridge.lean` and `tests/bridge/make_cases.lean`, in about 65 s.
- **Unit tests:** `make test-bridge` runs these files on both engines:
  - `tests/bridge/data.fs`;
  - `terms.fs`: each extern's results, panics, arguments that are not scalars, stack effects
    and counts;
  - `maps.fs`: the name maps and the scope cache;
  - `mvars.fs`: write-backs, malformed nodes, the lift cache keyed by its input, and every
    allocation refused in turn (`heap-throw-sweep` of `tests/support/heap-watch.fs`, also in
    `terms.fs` and `maps.fs` for each walk's memo);
  - `report.fs`: the whole report in-process, each term case's lines (one term parsed at a
    time; 11 terms on gforth, 13 on gforth-fast, are too deep for a unit test's stacks and
    are checked by the differential test alone), then the metavariable, pair and probe lines;
  - `imports.fs`: binding before the seeds initialise, an unbound import's THROW, `il-find`'s
    three word lists, the sealed state (no import bound or made);
  - `inner.fs`: the branches the externs cannot reach, called directly (level flags, the
    hash order of levels, kinds with no node, lifts, origins and redirects, pass 2's words);
  - `deep.fs`: the stack overflow THROW of each walk, its records freed.
- **Planted faults:** `tests/mutants/faults.d/bridge.toml` plants 61 faults, one or more in
  each function (56 in the bridge, 4 in `lib/memo.fs`'s `memo-each` and `lib/bounds.fs`'s
  `finally`, 1 in `run`'s stack sizes), and `il.toml` two in `src/il`'s `il-find`, which binds
  the imports. All were caught on 2026-12-19.

## Limits and not yet

- `kernel-whnf`, `kernel-is-def-eq`, `kernel-check`, `add-decl`, `eval-const`, `mk-cases-on`,
  compacted regions and the LLVM bindings are outside P4a. They stay counted as missing
  runtime words (`bin/leanforth run --missing`).
- `expr-dbg-to-string` is not ported. Init, Std and Lean use it once.
