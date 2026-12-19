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
bin/leanforth run [--seed FILE]... [--no-init] [--stats] [--verbose] [NAME ARG...]
```

- `--seed FILE` loads a seed file; several are loaded in the order given (the seeds of
  Init, Std and Lean: `--seed init.seed --seed std.seed --seed lean.seed`). Every
  declaration is compiled; each module's constants and `initialize` declarations are
  run when the module has been loaded, as Lean's module initialiser does.
- `--no-init` skips that initialisation (constants then read as 0: for measuring the
  compilation only).
- `--stats` prints the bodies compiled, their statements, the largest frame and
  control-flow depth, the initialisations done and failed, and the runtime words not
  written yet with their uses.
- `--verbose` prints each declaration that does not compile and each initialisation
  that fails, with the reason.
- `NAME` is a declaration with a signature the seed records (its `Y` record): its
  arguments and result are of the types Nat, Int, Bool, String, Char, UInt8, UInt16,
  UInt32, UInt64, USize and Unit, and List, Array, Option and pairs (Prod) of them. A
  type argument (`{α : Type}`) takes no ARG.
- Each `ARG` is written as Lean writes the value: `42`, `-3`, `true`, `'a'`, `[1, 2]`,
  `#[1, 2]`, `none`, `some 3`, `(1, true)`, `()`; a String inside a list or pair is
  quoted, `["a", "b"]`, but a String argument at the top is its own text, unquoted.

Exit status: 0 the result printed (or, with no NAME, the seeds loaded), 2 a type or value
run cannot read or print, 3 a resource limit, 4 a malformed command line, seed or
argument, or a NAME without a signature, 5 the run stopped (a runtime word not written
yet, a panic, a fault).

## Sizes and speed

`run` starts Gforth (gforth-fast) with `-m 1G -d 16M -r 16M -l 64M`: the dictionary
holds the compiled code of all of Init, Std and Lean (585 MB), and the return and locals
stacks deep recursion of the compiled code (each body's variables are a frame on the
locals stack). Loading and compiling all three seeds takes about 14 s.

Measured 2026-12-18 on one machine (WSL2, one thread each, the same day), with the stub
runtime of the tests: a tree of 200,000 insertions 1.07 s (Lean compiled with `-O3` 0.11
s, Lean's interpreter 3.5 s), the same with old versions of the tree kept alive 1.9 s
(0.26 s, 6.5 s), 300,000 Collatz sequences on UInt64 0.34 s (0.02 s, 8.9 s). The commands
are in the branch report of part P2.

## Limits

- Until part P1's runtime (`src/rt/`) lands, `run` uses the stub runtime of the tests
  (`tests/il/stub-rt.fs`): small Nat and Int only, no Float, about 100 runtime words. A
  function that needs a word it lacks stops with "runtime word not yet written: NAME".
- Results print on one line; Lean breaks values longer than 120 columns over lines.
- A String inside a list may not contain a comma or a bracket; escapes in quoted Strings
  are not read.
- IO functions are not run yet (they take Lean's world token and print as they go).
