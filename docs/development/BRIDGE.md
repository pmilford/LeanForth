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

`words.fs` holds the import mechanism. `import:` binds a Lean function the C++ calls back,
such as `Lean.Expr.app._override` or `lean_assign_mvar`, by its C name or its Lean name.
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

**Recursion.** The walks recurse natively, as the C++ does, instead of on `lib/frame.fs`.
The C++ order of visits is observable in caches and sharing, and the native form keeps it with
no extra state. The cost is depth: `run` gives Gforth a 16 MiB return stack and a 64 MiB locals
stack, and an overflow is Gforth's THROW, never a wrong result.

## Tests

- **Differential test:** `make test-bridge-e2e`, or by hand
  `GFORTH=... python3 tests/bridge/run-bridge.py`. `bin/leanforth run` of
  `BridgeTest.report` on `tests/bridge/fixtures/bridge.seed` must print pinned Lean's lines,
  `bridge.expected`. Run on 2026-12-19, it printed `6000 of 6000 lines equal`:
  - 254 terms (200 constants of Init and hand-made edges), each through every function above;
  - 600 metavariable cases, 33 expressions and 9 levels in 8 contexts, with direct, delayed,
    nested, short and unresolvable assignments and the write-backs;
  - every pair of 66 terms through `eqv`, `equal`, `lt` and `quickLt`.

  `python3 scripts/bridge_fixtures.py [LEAN]` remakes the fixtures from
  `tests/bridge/fixtures/Bridge.lean` and `tests/bridge/make_cases.lean`, in about 30 s.
- **Unit tests:** `make test-bridge` runs these files on both engines:
  - `tests/bridge/data.fs`;
  - `terms.fs`: each extern's results, panics, arguments that are not scalars, stack effects
    and counts;
  - `maps.fs`: the name maps and the scope cache;
  - `mvars.fs`: write-backs, malformed nodes, and every allocation refused in turn;
  - `report.fs`: the metavariable and pair lines in-process.
- **Planted faults:** `tests/mutants/faults.d/bridge.toml` plants 33 faults, one or more in
  each function. All 33 were caught on 2026-12-19.

## Limits and not yet

- `kernel-whnf`, `kernel-is-def-eq`, `kernel-check`, `add-decl`, `eval-const`, `mk-cases-on`,
  compacted regions and the LLVM bindings are outside P4a. They stay counted as missing
  runtime words (`bin/leanforth run --missing`).
- `expr-dbg-to-string` is not ported. Init, Std and Lean use it once.
- Coverage debt remains. The unit tests leave blocks never run on the branch's lines, mostly
  in `eq.fs`, `lt.fs` and `level.fs`. The differential test runs those blocks, but as an
  end-to-end test it does not count for coverage. `make cover-changed BASE=tr-s1` lists them.
