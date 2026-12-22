# bin/leanforth run: running Lean functions in Forth

`run` takes Lean functions as pinned Lean 4.35.0 compiled them (a **seed** file,
`docs/development/SEED.md`), compiles each to a Forth word and runs one of them on
arguments from the command line. It prints the result as Lean's `#eval` does. This is
the first stage of the translation route (`docs/design/TRANSLATION_ROUTE.md`): Lean code
running on Forth. A run is a program run: it proves nothing, and nothing it prints is
checked by LeanForth's kernel.

## Example

The sum 0 + 1 + ... + n, as mathematics, Lean and the Forth word `run` makes:

- mathematics: sumTo(n) = Σ_{i=0}^{n} i, so sumTo(10) = 55;
- Lean (`tests/il/fixtures/Run.lean`):
  `def sumTo (n : Nat) : Nat := (List.range (n+1)).foldl (· + ·) 0`;
- Forth: a word `sumTo ( n -- sum )` in the word list `lean-code`, whose Nat arguments
  and result are Lean's boxed scalars (the cell 2n+1), its body compiled from the
  seed's IR statements.

```
$ bin/leanforth run --seed tests/il/fixtures/run.seed sumTo 10
55
$ bin/leanforth run --seed tests/il/fixtures/run.seed treeSort '[5, 3, 8, 1]'
[1, 3, 5, 8]
$ bin/leanforth run --seed tests/il/fixtures/run.seed greet world
"hello world"
$ bin/leanforth run --seed tests/il/fixtures/run.seed splitSum '(3, 4)'
(7, true)
```

## Usage

```
bin/leanforth run [--lean-path DIR] [--seed FILE]... [--no-init] [--stats] [--missing] [--verbose]
    [--keep-going] [--trace-stop] [NAME ARG...]
```

- `--lean-path DIR` (slice 5a) puts DIR first in `LEAN_PATH`, where Lean's own
  `importModules`, run as Forth words, finds the module files (`.olean`) of an `import`:
  for `import Init`, pinned Lean's own, the folder `lib/lean` of the toolchain (`lean
  --print-prefix` prints the toolchain's folder). There is no default folder; without the
  option, `LEAN_PATH` as set is used. A `--lean-path` without DIR is a malformed command
  line (status 4). The launcher handles it among the leading options
  ([MODULE_FILES.md](../development/MODULE_FILES.md)). An import needs seeds that record
  every module initialiser the program holds (the library seeds do); a seed dumped with
  `--reached` keeps only some of them and marks the module as cut, so the import of such a
  module's file stops with status 5 and `leanforth: the seed cut the initialisers of
  SYMBOL (a --reached seed); a module file's import needs them` on standard error, rather
  than skip or repeat that module's `[init]` declarations.

- `--seed FILE` loads a seed file; several are loaded in the order given (the seeds of
  Init, Std and Lean: `--seed init.seed --seed std.seed --seed lean.seed`). Every
  declaration is compiled; then each module's constants and `initialize` declarations
  are run, module by module in import order, as Lean's module initialisers are once its
  native code is linked (so an initialiser may call a function that a later module
  exports under a C name, `@[export]`).
- `--no-init` skips that initialisation, for measuring the compilation only: no constant
  holds its value then, so with a `NAME` the run exits with status 5 and never runs it,
  as `--keep-going` does.
- `--stats` prints the bodies compiled, their statements, the largest frame and
  control-flow depth, each initialisation that failed (`initialisation failed: NAME
  (THROW n, runtime word not yet written: WORD)`, the last part when that was the cause),
  the initialisations done and failed (0 or 1: the first failure ends the
  initialisation), the exports bound as runtime words, the exports shadowed by runtime
  words (a Lean function exported under a C name whose runtime word `lf-rt` writes by hand:
  Lean's own export defines the name, so each is listed in `docs/development/RUNTIME.md`
  with the reason it is kept), and the runtime words not written yet with their uses.
- `--missing` lists those runtime words, one line each: `missing NAME USES` (the word's
  name in `lf-rt`, Lean's C name without `lean_` and with `-` for `_`, and how many
  calls of the compiled code name it).
- `--verbose` prints each declaration that does not compile and the initialisation
  that fails, with the reason, and each export shadowed by a runtime word (`export
  shadowed by a runtime word of lf-rt: NAME`).
- `--keep-going` is a development aid that departs from Lean on purpose: after a failed
  initialiser every later one still runs, so that one run lists every failure (with
  `--stats` or `--verbose`), for walking the stops of a new seed. An initialiser that
  reads a constant that failed may then fail for that reason alone. The run still exits
  with status 5 and never runs NAME when any initialiser failed: a keep-going run never
  reports a result. When none fails it is an ordinary run.
- A function is compiled when it is first called, so a run does not say that an uncalled one
  does not compile; `--stats`, `--missing`, `--no-init` and `--trace-stop` compile every
  function of the seeds first (about 20 s and 2 GB for Init, Std and Lean), and `--verbose`
  each one of the seeds named after it. A function or constant that does not compile when
  the run needs it is named on standard error with the reason. Do not write over a seed file
  while a run uses it: a function whose text there is no longer the one that was loaded (a
  hash of it is kept) is reported and not run. A seed must be a file, not a pipe, since its
  functions are read again.
- `--trace-stop` is a development aid: when NAME's run stops (a runtime word not written
  yet, a panic), the run prints `leanforth run: the Lean declarations on the return path:`
  and then, innermost first, each compiled Lean function called directly on the way to
  the stop (Gforth's backtrace of the run's first THROW; a function entered through a
  closure or a task, and NAME itself, is not named, its callees are). It needs Gforth
  1.0's backtrace; on an engine without it the run says so.
- `NAME` is a declaration with a signature the seed records (its `Y` record): its
  arguments and result are of the types Nat and Int (of any size), Bool, String, Char, UInt8, UInt16,
  UInt32, UInt64, USize and Unit, and List, Array, Option and pairs (Prod) of them. A
  type argument (`{α : Type}`) takes no ARG.
- Each `ARG` is written as Lean writes the value: `42`, `-3`, `true`, `'a'`, `[1, 2]`,
  `#[1, 2]`, `none`, `some 3`, `(1, true)`, `()`; a String inside a list or pair is
  quoted, `["a", "b"]`, but a String argument at the top is its own text, unquoted
  (`''` is the empty String). Spaces inside quotes are the String's own.

Exit status: 0 the result printed (or, with no NAME, the seeds loaded), 2 a type or value
run cannot read or print, 3 a resource limit, 4 a malformed command line, seed or
argument, or a NAME without a signature, 5 the run stopped (a runtime word not written
yet, a panic, a fault) or an initialiser failed. As Lean's `main` stops before any user
code when a module's initialiser fails, `run` stops before NAME (and with no NAME, after
loading) when a constant's or an `initialize` declaration's initialisation failed,
printing its name (`--verbose` also prints the reason). The initialisation stops at that
first failure, as Lean's does (the initialiser EmitC writes returns the first error), so
no later initialiser runs; a constant that failed holds no value, so nothing may read it.
An exception of Lean's interpreter that nothing catches (status 5) prints Lean's text on
standard error: `uncaught exception: (interpreter) IR of declaration 'NAME' not available; ...`.

## Checked against pinned Lean

- `tests/il/run-fixtures.py` runs the 59 cases of `tests/il/fixtures/Run.lean` and
  compares each output with pinned Lean's `#eval` (part of `make test`); `run --stats` on
  its seed must print `exports bound as runtime words 8` and `runtime words missing 0`
  (the Lean functions of Init that export an extern's C name, such as `lean_string_pushn`,
  which `toString` of an `Option` and `Format`'s layout reach); and the 2 of
  `InitFail.lean`, constants whose initialisers call `dbgSleep`, which the runtime lacks:
  each must stop with status 5 and print no value, and `run --stats` on its seed must
  print `initialised 4 failed 1` (the first failure ends the initialisation; the 4 before
  are Init's constants that are not closed terms, `IO.stdGenRef` among them, whose
  initialiser every file seed holds, as Lean's `main` runs every imported module's; its 39
  closed terms, among them the 28 that `IO.Error.toString` reads, are computed at their
  first use, never initialised, as in Lean's native code); `run --keep-going --stats` must
  print `initialised 4 failed 2` and each failure, and
  `run --keep-going` of `useK 5` must still stop with status 5 and print nothing; and
  `InitError.lean`, whose second `initialize` throws `IO.userError "boom"`: the run prints
  `uncaught exception: boom` on standard error, as Lean's main does, and stops with
  status 5. `Sync.lean` (8 calls of mutexes, condition variables and promises) and
  `Options.lean` (the option overrides) are compared with pinned Lean's `#eval` as
  `Run.lean` is, and `Tasks.lean` (49 calls of tasks, promises (one in a closed term),
  `IO.waitAny`, cancellation and task states) with what pinned Lean's compiled program
  prints, the same in five runs (`src/rt/tasks.fs` runs every task on one thread:
  [RUNTIME.md](../development/RUNTIME.md#tasks-on-one-thread)), and so is
  `InitImports.lean`, which imports `InitOrderA.lean`: the imported module's initialisers,
  of both attributes, run before the program though no code reaches them, so `trail 0`
  prints `["A1", "A2", "A3", "B1", "B2", "15"]`.
- `make test-il-init SEED=DIR` runs 458 calls of 257 functions of Init and Std (the
  functions whose arguments and result `run` can read and print, one or two calls each,
  picked by `scripts/il_init_cases.py`), each on DIR's `init.seed` (and `std.seed`),
  against pinned Lean's `#eval`, and first checks each DIR/*.seed's order of
  initialisation. Without SEED it says it skipped: the seeds are made, not committed
  (`docs/development/SEED.md`). On 2026-12-19: 458 of 458 agree, in 158 s at three runs
  at a time.
- `make test-il-import SEED=DIR` (slice 5a) runs Lean's `importModules` of Init (without
  and with its extensions) and of Std on the seeds, with pinned Lean's module files
  (`--lean-path`), and compares the counts (modules, constants, each extension's entries)
  with `lean --run`'s: on 2026-12-19, 3 of 3 agree (Init: 653 modules, 65,972 constants,
  407,664 entries of 114 extensions), in 60 s at two runs at a time.
- `make test-il-frontend SEED=DIR` runs Lean's front end (`Lean.Elab.runFrontend`) on 40
  inputs against `lean --run`: 28 with `prelude` (axioms, definitions, theorems, opaque
  constants and examples, each checked by LeanForth's kernel, slice 4a), and 12 that
  `import Init`. On 2026-12-19, 35 agree (the 28, and `#check Type`, `#check Nat`, `#check
  Nat.add_comm`, `#check (by simp : 2 + 2 = 4)`, `#check` of a lambda and of a proposition,
  `#print Nat.add`, `#reduce 2 + 2`); 5 differ from Lean's output as
  `tests/il/fixtures/frontend.differences` lists, never counted as agreeing. With `import
  Init`, a declaration whose terms name an imported constant is refused by LeanForth's kernel,
  failing closed: the imported constants are read from pinned Lean's module files, and `run`
  does not hold them as checked (`check --olean` checks them, separately). So `theorem two : 2 + 2 = 4 := rfl`
  prints `<input>:1:8: error: (kernel) LeanForth: the constant 'Eq' was not checked by
  LeanForth's kernel` where Lean prints nothing, and `example : 2 + 2 = 4 := by decide` the
  same at 1:0; `#eval 2 + 2` prints `<input>:1:0: error: (kernel) LeanForth: unsafe
  declarations are not supported yet: '_private.Frontend.0._eval'` where Lean prints `4`
  (`#eval` adds an unsafe definition, which LeanForth's kernel does not take yet), and a
  `def f` with `#eval f 2` both errors where Lean prints `3`, so `#eval` of a session
  definition stops at the kernel, before its compilation. When the kernel refuses a theorem
  or a definition, Lean's `addDecl` adds it again as an axiom of the same type
  (`addAsAxiom`), and when that fails too as one of type `sorryAx Prop true`: LeanForth's kernel checks
  each such axiom like any declaration, so it refuses both when their types name an imported
  constant, and takes the first when its type is in view (input 41: `theorem t : P := (fun (_
  : Nat) => p) 0` is refused for `Nat`, then `t : P` is taken as an axiom and `theorem u : P
  := t` is checked against it, as Lean's code does). Each run still exits 0 and prints
  `"failed"`, Lean's `runFrontend` answer for a file with errors.

## Files that import Mathlib

In a file that imports Mathlib, LeanForth answers the `#check`, `#print` and `#reduce`
lines, with what `lean FILE` prints for them (slice M1). **A `theorem` or a `def` in such a
file is refused**, until the command `elab` exists, which will check the imported constants
that a declaration uses. Three things come together: LeanForth's `run`
loads the seeds of Init, Std and Lean (Lean's own front end, compiled); Lean's
`importModules` reads the module files (`.olean`, `.ir`) of a Mathlib that Lean built, as
they are; and the Lean code that arrives with those files (Mathlib's notations, attributes,
extensions and tactics), which native Lean interprets, is compiled to Forth words, each
declaration at its first call (`src/il/program.fs`). Example: that `≤` is antisymmetric,
∀ a b, a ≤ b → b ≤ a → a = b, is `le_antisymm` in Lean; with the file `order.lean`

```
import Mathlib.Order.Basic
#check le_antisymm
#check fun (a b : ℕ) => a ≤ b
```

and `checkFile` (`tests/il/fixtures/CheckFile.lean`), which runs Lean's `runFrontend` on it:

```
LEAN_PATH=(the lib/lean folders of Mathlib and its packages, separated by colons) \
bin/leanforth run --lean-path TOOLCHAIN/lib/lean --seed init.seed --seed std.seed \
  --seed lean.seed --seed tests/il/fixtures/check-file.seed checkFile order.lean
le_antisymm.{u_1} {α : Type u_1} [PartialOrder α] {a b : α} : a ≤ b → b ≤ a → a = b
fun a b => a ≤ b : ℕ → ℕ → Prop
"ok"
```

`"ok"` is Lean's exit status 0, `"failed"` its 1. Nothing here is checked by LeanForth's
kernel: `#check` prints a statement that Mathlib's files hold. A `theorem`, `def`,
`notation` or `macro` after such an import is refused (`(kernel) LeanForth: the constant
'Nat' was not checked by LeanForth's kernel`), failing closed, because the imported
constants are not checked yet. A `#print axioms NAME` after a refused theorem NAME still
prints `'NAME' does not depend on any axioms`: such a line about a refused name is no
evidence of anything (the refusal is printed, and the file ends `"failed"`).

`make test-il-mathlib SEED=DIR MATHLIB=DIR` runs 13 such files (`make
reference-mathlib-imports`, part of `make daily`, all 34 of `tests/il/mathlib/cases.lean`)
and compares each with `lean FILE`, byte for byte; both folders are only read. On 2026-12-21, 31
of the 34 print what Lean prints and 3 are refused as listed (two declarations, and a
truncated module file on which pinned Lean itself crashes). LeanForth is slow here: with
nothing else running beside it `Mathlib.Order.Basic` took 28-30 s and 3.5 GB on gforth-fast,
native Lean 0.8 s and 1.1 GB; four at a time on a busy machine, 50-91 s and 2.5-4.4 GB a
file. Since a body is compiled at its first use (2026-12-21) the seeds' part is a third:
`Mathlib.Order.Basic` with one `#check` took 16.9 s of processor time and 1.85 GB, against
34.6 s and 3.48 GB for the version before, run just before it on the same busy machine.

## Sizes and speed

`run` starts Gforth (gforth-fast) with `-m 1G -d 64M -r 128M -l 64M`: the dictionary
holds the compiled code of all of Init, Std and Lean (585 MB), the return and locals
stacks deep recursion of the compiled code (each body's variables are a frame on the
locals stack), and the data and return stacks the kernel bridge's walks, which recurse
over a term's depth as Lean's C++ does: about 2 to 3 million levels, near pinned Lean's
own limits ([BRIDGE.md](../development/BRIDGE.md#recursion)). The stacks are virtual
memory: a run uses only what its recursion reaches. Measured 2026-12-19 (gforth-fast, with `--stats`; the Init row on the seeds of slice
S1):

| Seeds | Load, compile and initialise | Peak memory | Bodies | Initialised | Failed |
|---|---:|---:|---:|---:|---:|
| Init | 0.73 s (0.83-0.86 s on a busy machine, the done check) | 115 MiB | 37,742 | 20,069 | 0 |
| Init, Std and Lean | 19.4 s (part P3a's seeds, init declarations in Lean's order) | 2.05 GiB | 381,548 | 173,517 | 0 |

The table's times are of every body compiled, as `--stats` does. A run without it, which
compiles a body at its first use (2026-12-21, the mean of three runs each in turn on a busy
machine, one thread): the seeds of Init, Std and Lean loaded and initialised in 7.8 s of
processor time and 471 MB, about 70,600 bodies compiled, against 23.5 s and 2.15 GB for the
version before. Of the 7.8 s, 0.3 s is the hash of each record's text. A function called
through its first caller's stub costs one more jump, not measurable on a run of 54 s of
computation.

With the seeds of part P3a (2026-12-19; `docs/development/SEED.md`) every initialiser of
Init, Std and Lean runs, as Lean's executable runs them at its start, and none fails:
the ordering of init declarations as Lean declared them (the builtin simprocs' attributes
had run before their registration), the build's facts (`src/rt/facts.fs`), the locks and
promises of one thread (`src/rt/sync.fs`) and the option overrides
(`src/bridge/options.fs`) were what the earlier stops needed. 204 runtime words are still
not written (`--missing`); no initialiser calls them: LLVM's and libuv's functions, the
kernel's and the elaborator's C++ and the like
([RUNTIME.md](../development/RUNTIME.md#not-here-yet)).

The programs of `tests/il/bench/Bench.lean`, timed by `python3 scripts/il_bench.py
OUT_DIR` on 2026-12-19 on one machine (10 cores, WSL2, nothing else heavy running, one
thread each), in seconds, the best of three runs (one for `lean --run` at 1,000,000):
Lean 4.35.0's native code (`lean -c`, `leanc -O3`), its interpreter (`lean --run`) and
`bin/leanforth run` on the program's seed, each the computation alone. Lean's two time
themselves (`IO.monoMsNow`); LeanForth's is the whole run less loading the same seed
(0.05 s), which the last column includes. The three print the same result for every
program.

| program | Lean -O3 native | `lean --run` | LeanForth | LeanForth, whole run |
|---|---:|---:|---:|---:|
| a search tree, 200,000 insertions | 0.113 | 3.06 | 0.56 | 0.61 |
| the same, old trees kept alive | 0.245 | 5.55 | 1.00 | 1.05 |
| 300,000 Collatz sequences on UInt64 | 0.021 | 7.92 | 0.46 | 0.51 |
| List.range, map and fold, 1,000,000 | 0.009 | 0.14 | 0.08 | 0.13 |
| Array.push, 1,000,000 | 0.004 | 0.13 | 0.04 | 0.09 |
| Array.qsort, 100,000 | 0.007 | 0.41 | 0.09 | 0.14 |
| Nat.repr, intercalate and splitOn, 100,000 | 0.008 | 0.01 | 0.09 | 0.14 |
| a StateT over ExceptT loop, 1,000,000 | 0.043 | 0.17 | 0.13 | 0.19 |
| Std.HashMap insert and find, 100,000 | 0.006 | 0.30 | 0.06 | 0.11 |

`lean --run` interprets only the program's own functions and calls Lean's compiled
library for the rest (String.intercalate, splitOn, Nat.repr), so its time for the
strings program is near the native one; LeanForth runs every function as compiled Forth.

Lean's own library on the three seeds (part P3a, 2026-12-19, the same machine, another
agent's runs beside it): five groups of `tests/il/LeanCalls.lean` repeated by its `bench
G TIMES` (each group's calls on k = 0, `TIMES` times), one run each, in seconds. Lean's
two time themselves (`IO.monoNanosNow`; native: `lean -c` and `leanc -O3` of the file with
a `main` calling `bench`; `lean --run` the same file). LeanForth's is the whole run of
`bin/leanforth run --seed init.seed --seed std.seed --seed lean.seed --seed
lean-calls.seed bench G TIMES` less the whole run of `bench G 0` just before it (loading,
compiling and initialising the three seeds: 15.0-16.1 s and 2.05 GiB in these runs; 19.4
to 23.7 s on a busier machine). The three print the same result for every program.

| program | Lean -O3 native | `lean --run` | LeanForth | LeanForth, whole run |
|---|---:|---:|---:|---:|
| JSON parse and render, 36 calls × 20,000 | 1.18 | 1.93 | 12.0 | 28.1 |
| `RBMap`, 20 calls × 1,000 | 2.20 | 38.2 | 16.4 | 31.5 |
| `PersistentHashMap`, 15 calls × 1,000 | 1.64 | 15.0 | 20.5 | 35.5 |
| `Std.HashMap`, 20 calls × 1,000 | 1.20 | 7.4 | 16.7 | 31.8 |
| strings, `Substring` and `Char`, 50 calls × 40,000 | 0.96 | 3.24 | 11.5 | 26.6 |

Here the whole library is Lean's compiled code for `lean --run` too, so it is near the
native time where the program's own code is little (JSON, strings) and slower where its
calls are the program's own closures (the maps); LeanForth runs the library as compiled
Forth, 7 to 14 times the native time.

## Limits

- The runtime is part P1's `src/rt/` (`src/load/rt.fs`). A function that needs a
  runtime word it lacks stops with "runtime word not yet written: NAME" (exit 5);
  `--missing` lists those words.
- A declaration Lean implements in C (an `extern`, such as `UInt64.add` or
  `String.toList`) cannot be NAME: `run` stops with "the declaration did not compile"
  (exit 5). It works when a compiled function calls it (`UInt64.pow` does).
- With `lean.seed`, a function that reaches Lean's kernel or elaborator in C++
  (`kernel-check`, `add-decl`, ...) or LLVM stops with "runtime word not yet written"
  (exit 5); its initialisation itself completes. Code that Lean hands to its IR
  interpreter (declarations the seeds did not compile) is compiled from the environment's
  IR when first called (above, "Files that import Mathlib"); a declaration whose IR is not
  well formed, or that boxes a struct, is refused by name (`leanforth: refused: the IR of
  NAME`, then `the reason: ...`, exit 5), never compiled in part. So are a declaration
  whose join points and case arms nest deeper than 65,536 (the refusal prints the limit;
  the deepest body of Lean's own library nests 100), and one with an `@[export NAME]`
  attribute: Lean runs the function that its executable has under that C name, if any, and
  LeanForth cannot tell. With the option `interpreter.prefer_native=false` the run stops
  with `leanforth: refused: not supported yet: the option interpreter.prefer_native=false`
  (exit 5); a file's `set_option interpreter.prefer_native` line does not get that far: its
  error is ``Unknown option `interpreter.prefer_native` ``, where Lean accepts it, because
  the options that Lean registers in C++ are not registered yet. `#eval` of a `main` and folder listings are not written yet.
- The runtime has one thread: a lock it holds, a condition variable's wait, a promise
  never resolved and `IO.Promise.new` in an initialiser are internal panics (exit 5),
  where Lean's threads would wait or Lean refuses ([RUNTIME.md](../development/RUNTIME.md)).
- Once a run starts, the program is sealed: nothing more compiles into it in the same
  process (`docs/design/TRANSLATION_ROUTE.md`, section 4).
- A seed made of a Lean file (`scripts/dump_ir.lean --file`, as the fixtures are) is
  self-contained: it holds the file's module and its own copy of each declaration of
  Init the file reaches, so it is loaded alone. After `init.seed` its first such
  declaration is a name declared twice: status 4, the name printed. Lean's environment
  holds each name once (a module imported twice is imported once, and declaring a name it
  holds is an error); a file seed's copies are a part of Init's modules, not the modules
  themselves, so the loader cannot tell them from a second declaration and refuses them.
  To run a file on top of the seeds of the modules it imports, as Lean loads a module on
  top of its imports, dump the file's own module alone (`--own`, part P3a):

  ```sh
  lean --run scripts/dump_ir.lean prog.seed --file Prog.lean --own
  bin/leanforth run --seed init.seed --seed std.seed --seed lean.seed --seed prog.seed NAME ARG...
  ```

  `make test-il-lean SEED=DIR` runs `tests/il/LeanCalls.lean` so: 364 calls of Lean's own
  functions in 13 groups (names, levels, expressions through the kernel bridge, JSON,
  `Format` at several widths, `RBMap`, `PersistentHashMap`, `PersistentArray`,
  `Std.HashMap`, `Syntax`, strings and `Substring`, the token table, `FileMap` and
  positions), each group one run, compared call by call with pinned Lean's `#eval`
  (`tests/il/lean-calls.py`).
- Lean's front end runs a file of `prelude` and `#check` (part P3c):
  `tests/il/fixtures/Frontend.lean`'s `frontend k` calls `Lean.Elab.runFrontend`, with
  `enableInitializersExecution` first as Lean's `main` does, and prints its messages:

  ```sh
  bin/leanforth run --seed init.seed --seed std.seed --seed lean.seed \
    --seed tests/il/fixtures/frontend.seed frontend 0
  Type : Type 1
  "ok"
  ```

  as `lean --run` of the same file prints (`prelude` then `#check Type`; `frontend 1`
  is `#check Prop`, `Prop : Type`; `frontend 3` `#check fun (α : Type) (a : α) => a`,
  `fun α a => a : (α : Type) → α → α`; `frontend 6` `#check Type 3 → Prop`, `Type 3 → Prop
  : Type 4`): `make test-il-frontend SEED=DIR`, about 20 s and 2.1 GiB a run with
  gforth-fast. The elaboration runs on Lean's own `Meta` code, its tasks (Lean's
  `Elab.async`) on the one-thread task manager; `#check` makes no kernel call. Two stops
  remain, both pieces not written yet (found with `--trace-stop`):
  - a declaration (`frontend 4`, `def T : Type 1 := Type`; `frontend 5`, `axiom A : Prop`)
    stopped at `elab-add-decl`, the kernel's `add_decl` (`Lean.Environment.addDeclCore`),
    until slice 4a wrote it on LeanForth's kernel ([BRIDGE.md](../development/BRIDGE.md));
  - a file that imports (`#check Nat`, which needs `import Init`) stopped at
    `compacted-region-read` (reading an `.olean`) until slice 5a, then at
    `run-mod-init-core` and `eval-const`; all three are written now, and such files answer
    `#check` with `--lean-path` (above: a declaration that names an imported constant is refused by
    the kernel, as the imports are not checked yet).
- Results print on one line; Lean breaks values longer than 120 columns over lines.
- A String inside a list may not contain a comma or a bracket; escapes in quoted Strings
  are not read.
- IO functions are not run yet (they take Lean's world token and print as they go).
