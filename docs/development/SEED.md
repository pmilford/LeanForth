# The seed: pinned Lean's compiled code, dumped once

The translation route (`docs/design/TRANSLATION_ROUTE.md`, part 2a) runs Lean
functions in Forth. Until LeanForth translates Lean's compiler itself, the code it
runs comes from a **seed**: the intermediate representation (IR) that pinned Lean
4.35.0 stores for every compiled declaration, written once to a text file by a
development script. This page says what the seed is, how it is made, how to make it
again for a new Lean version, and which parts of LeanForth depend on that version.

## What the seed is and is not

- It is **development input and a test oracle**: the bodies LeanForth compiles to
  Forth words (`src/il/`) and the reference that LeanForth's own translation must
  reproduce later.
- It is **not in the repository**. Users are to install neither Lean nor Python (owner, 2026-12-15); that is the goal,
  not yet the present: `elab` needs these seeds and the module files of a Lean toolchain;
  the seed files of Std and Lean are large (15 MB and 192 MB) and are not committed.
  Only the dumper (`scripts/dump_ir.lean`), a small fixture made by it
  (`tests/il/fixtures/`) and this page are in the repository.
- It is **made by LeanForth too**: `bin/leanforth seeds` ([BUILD.md](../user/BUILD.md#the-seeds-made-anew)) runs the dumper
  itself on the module files of Init, Std and Lean. It is not discarded when those files are LeanForth's own: LeanForth
  starts from seeds then as now, and the question is only who made them ([OWN_SEEDS.md](../design/OWN_SEEDS.md)).
- It is **no evidence for a proof**: the kernel checks every one. But Lean's code says *what* a theorem
  states, so a changed seed can make the kernel check another statement than the one in the file.
  Hence LeanForth knows the SHA-256 of the three seeds, compares them in each run of `elab`, and
  `--final` takes no others ([ADR 0040](../adr/0040-pinned-seeds.md); [for users](../user/ELAB.md#other-seeds)).

## The seed file

One record a line; fields are separated by one space. A field is bytes: every byte at
or below space, DEL (0x7F) and `%` is written `%XX` (two hexadecimal digits), and `%`
alone is the empty text (`src/lib/fields.fs` reads them), so no line ends in a space (one that does is
refused). The first line is
`lfseed 2 VERSION GITHASH WHAT` (format 2 since part P3b added `L`; slice 5a added `I`
and kept the number, the seeds being remade with the reader: an older LeanForth refuses an
`I` record as malformed; `P` too), the last `end MODULES FDECLS EXTERNS` with the counts
the reader checks. Between them, module by module in import order:

| Record | Fields | Meaning |
| --- | --- | --- |
| `M` | name, count, imports | a module starts |
| `L` | name | a closed term of the module (`base._closed_N`, which Lean's compiler extracts), after its `M`: the loader computes it at its first read and keeps it, never at initialisation, as Lean's native code reads one (`lean_obj_once`; EmitC's `emitDeclInit` skips it); an `L` of a function or an extern is malformed |
| `I` | C symbol | after its `M`: a symbol of the module's initialiser that a compiled program holds (`initialize_M`, and for a module of the module system `runtime_initialize_M` and `meta_initialize_M`: EmitC's `mkModuleInitializationFunctionName`), so that `run-mod-init-core` answers as Lean's executable does (slice 5a: true, the module's `[init]` declarations already ran); written by every dump but `--reached`'s, which writes `P` instead; a symbol twice is malformed |
| `P` | C symbol | after its `M`, in a `--reached` seed only: a symbol of the module's initialiser that the seed cut (it keeps only the initialisers its code reaches, so not every module's ran); `run-mod-init-core` on it stops the run (`rt-init-cut`, status 5, the symbol on standard error), as neither answer is Lean's; the same symbol twice, in `I` or `P`, is malformed |
| `Q` | name, parameters | a declaration that a body uses before the module defines it (a cycle) |
| `F` | name, result type, count, params (x, borrow 0/1, type) | a function or constant (`Decl.fdecl`); its body follows |
| `E` | name, type, count, params, count, extern entries | an extern (`Decl.extern`); entries `adhoc B`, `inline B PAT`, `standard B FN`, `opaque` |
| `X` | name, C name | `[export]`: the loader binds the function as the runtime word of the C name when `src/rt` lacks one (an extern Lean implements in Lean, such as `lean_string_contains`; 220 over the three seeds) |
| `Y` | name, count, types in prefix form, result | the Lean signature, for `bin/leanforth run` |
| `N` | `init` or `builtin`, declaration, init function or `%` | an `[init]` or `[builtin_init]` fact |
| `B` | name, implementation | `implemented_by` (already applied in the IR) |

A body is one statement a line, in preorder (a statement's continuation after it):
`V x ty expr` (vdecl), `J j n params` (jdecl: the join point's body, then the
continuation), `S x i arg` (set), `T x cidx` (setTag), `U x i y` (uset), `W x i off y
ty` (sset), `I x n c p` (inc), `D x n c p` (dec), `X x` (del), `C tid x ty n` then per
alternative `A CTORINFO` or `O` (default) and its body (case), `R arg` (ret), `G j n
args` (jmp), `Z` (unreachable). Expressions: `ctor CTORINFO n args`, `reset n x`,
`reuse x CTORINFO upd n args`, `proj i x`, `uproj i x`, `sproj n off x`, `fap NAME n
args`, `pap NAME n args`, `ap x n args`, `box ty x`, `unbox x`, `num V`, `str S`,
`isShared x`. An argument is a variable's index or `_` (erased); CTORINFO is `name cidx
size usize ssize`; types are `float u8 u16 u32 u64 usize erased obj tobj float32
tagged void`, `struct NAME n types`, `union NAME n types`.

Why a file of line records, not JSON or Lean's `.olean`: Forth reads it a line at a
time with the reader it already has (`src/lib/bytes.fs`), in memory for one
declaration at a time, with no parser of nested data; `.olean` files are Lean's
memory images, whose layout changes between versions. LeanForth's reader reads Init's
seed in 0.1 s and Lean's in 1.7 s (gforth-fast, 2026-12-18).

Order. Lean keeps a module's IR sorted by name and does not store the order it compiled
declarations in (`declOrderExt`, `LCNF/PhaseExt.lean`, is not persistent), which a
module's initialisation needs: EmitC's module initialiser runs the declarations in
that order. The dumper rebuilds an order of the same dependencies (its header says how)
from what Lean does store, not Lean's own order, in two ways (review tr-p3a L5):

- within a module, declarations are ordered by source position and name, with the edges
  below; only each init attribute's chain (`initChain`) is exactly Lean's order;
- across modules, the seeds loaded as `--seed init.seed --seed std.seed --seed
  lean.seed` initialise all of Init, then all of Std, then all of Lean, while
  `initialize_Lean` runs each Std module at its first import, between Lean modules: a
  valid topological order of the imports, not Lean's.

No difference has been seen from either (Init, Std and Lean initialise with `failed 0`;
the probes of the review, one module and two, print what native Lean prints). The
edges:

- a body comes after every body of the module it uses, except around a cycle, where
  `Q` records announce the declarations used early;
- a constant with an init function comes after that function (slice S1, 2026-12-19: a
  `builtin_initialize` constant's own body is unreachable, so without this edge it came
  before the closed constants its init function reads, and 245 initialisers of the Lean
  seed failed reading an uninitialised constant);
- an init declaration comes after the one of the same attribute declared before it in
  the module. The init attributes are the one place where Lean stores declaration order:
  `registerInitAttr` sets `preserveOrder` (`Compiler/InitAttr.lean`, `Attributes.lean`),
  so each module's `[init]` and `[builtin_init]` entries, and so its `N` records of each
  kind, are in the order the declarations were made, and the initialisers' effects
  depend on it (part P3a, 2026-12-19: ordered by source position and name alone, 3,397
  init declarations of the Lean seed came before one declared earlier, and the
  initialisation stopped at the builtin simproc `reduceIte`, whose `[builtin_simproc]`
  attribute ran before its registration: `registerBuiltinSimprocCore` had not run, so
  `addSimprocBuiltinAttrCore` threw "`reduceIte` is not a builtin simproc");
- a module's `meta` declarations come after its others: a module of the module system
  has two initialisers, `runtime_initialize_M` and `meta_initialize_M`, run in that order
  (`emitLegacyInitFn`); 2,372 declarations of the Lean seed are `meta`, 6 of them with
  init facts.

`tests/il/run-fixtures.py --seed-dir DIR` (`make test-il-init SEED=DIR`) checks the second
two edges' facts on each seed: no constant before its init function, no init declaration
before one of its module declared earlier.

The `builtin` flag. A module's initialiser takes `builtin` (EmitC's `emitDeclInit`): with
it, `[builtin_init]` declarations run as `[init]` ones do; without it, only `[init]`
ones. Lean's own executable runs Init, Std and Lean with it (`lean_initialize`), and so
does the `main` EmitC writes for any program (`initialize_Main(1 /* builtin */)`); the
interpreter passes 0 when it runs an imported module's compiled initialiser
(`ir_interpreter.cpp`), and the comptime phase (`meta_initialize_M`) passes 0 for its own
declarations. `bin/leanforth run` is a compiled program: the loader runs every `N`
record, of both kinds (`src/il/load.fs`, `r-init`), as `builtin = 1` does. No meta
declaration of 4.35.0's three seeds has a `[builtin_init]` fact, so the comptime phase's
0 changes nothing for them.

## The seed of Lean 4.35.0 (format 2, made 2026-12-19)

| Seed | Command | Modules | fdecl | extern | Statements | Largest body | Lines | Bytes | Wall | Peak memory |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | `dump_ir.lean init.seed Init` | 653 | 37,742 | 676 | 276,190 | 2,712 | 357,400 | 11,452,467 | 6.6 s | 2.05 GB |
| Std | `dump_ir.lean std.seed Std` | 494 | 38,942 | 100 | 397,747 | 5,305 | 501,902 | 15,928,192 | 9.3 s | 2.34 GB |
| Lean | `dump_ir.lean lean.seed Lean` | 1,227 | 304,864 | 197 | 4,671,519 | 8,453 | 5,799,996 | 203,848,615 | 128 s | 3.69 GB |

Together 381,548 function bodies and 973 externs. Made with `lean --run scripts/dump_ir.lean`
of pinned Lean 4.35.0 on 2026-12-19 (slice 5a, with the `I` records), wall time and peak
memory by `/usr/bin/time` on WSL2 with other work running; the bodies and statements are
those of format 1 (Init's re-checked: 276,190), the lines and bytes grew by the `L` and `I`
records. SHA-256 of the files: Init
`588f46300671c38ac2bf3d5309008a9118c8d4410cd21fa07778871d00671ffd`, Std
`0d25b7bd32570c77e69809b959a6bcca2e1db0b12fcb1693a71d984735526e7b`, Lean
`f5aa85aaafeb776c9e8c31dba2cb09d8bbd86823c532daf0b8e157df7dd10e12` (the same in
`src/il/seed-pins.fs`, with which each run of `elab` compares). The dump is
deterministic: two further dumps of Init (2026-12-19) gave the same bytes, so the hashes
are reproducible on any machine with the same toolchain. Every extern entry of 4.35.0 is
`standard all NAME` (libm's `sin` and the like included); 5,005 init facts are in Lean,
one in Init (`IO.stdGenRef`), none in Std.

`bin/leanforth run` compiles a body at its first use (2026-12-21; `src/il/stubs.fs`): it
reads and checks every record when it loads a seed, but passes over the body of an `F`
record, its statements counted by their letters and hashed (since 2026-12-27; before, every body
was read whole there and thrown away). A line that the reader holds whole and that starts with its letter
alone is passed over where it lies (`skim-next`, 2026-12-28); any other is read as before. A body whose lines do not make up one is refused at its line
when the seed is loaded (status 4); a malformed field in a line, or a body nested too deep, is found
when the body is first needed: the declaration is named on standard error with `its body in the seed
file is malformed`, nothing runs in its place, and `run` and `elab` stop with status 4 (3 for one
nested too deep, or without room), also when an initialiser needed it. An `X` record needs its function at once, so a bad body there
refuses the seed. `--verbose` reads every body as it comes. A run on the three seeds compiles
about 70,600 of the 381,548 bodies to initialise the modules and 2,000 to 7,500 more for a
`#check`, an import of Init or an `omega` proof. The seeds' texts (231 MB for the three) stay
in memory for that, and no seed file is open once the seeds are loaded: a program that runs
cannot write to one through `/proc/self/fd`, and a file written over later changes nothing.
Each file is read once (since 2026-12-30): its bytes are hashed, compared by `elab` with the known hash, and
only then read as records, and the bodies come from the same bytes later. A pipe cannot be a seed. `dump_ir.lean` puts a seed in
its place whole and read-only (mode 444). `--stats`, `--missing`, `--no-init` and
`--trace-stop` compile every body.

### The index beside the seeds

`seeds.index` (2026-12-29, [ADR 0036](../adr/0036-seed-index.md)) lies in the folder of the seeds. With it `elab` learns of a
function when something first asks for it, and a file without imports takes about 28 G instructions in place of 38. It is made
once for each set of seeds, with them, by whoever makes them; a run never writes it:

```
scripts/make-seeds.sh NEW-DIR        the three seeds and the index by LeanForth, on the seeds that LEANFORTH_SEEDS names (3 minutes, 5.6 GB)
scripts/make-seeds.sh --lean DIR     the same by pinned Lean (2 minutes on a free PC, 5 on a busy one, up to 4 GB)
scripts/make-seeds.sh --index DIR    the index alone, for seeds that are there (a few seconds; needs no Lean)
```

For the seeds of the table above it has 10,743,808 bytes: a row for each of the 381,548 functions and constants (the hash of its
name, the hash of its text, its place) and the seeds' other records; the form is at the head of `src/il/seed-index.fs`. The same
seeds give the same bytes. LeanForth knows that one index by the SHA-256 of its header (`index-pinned` in
`src/il/seed-pins.fs`; to be changed with the seeds or the index's form: the maker prints the new one when it is not the known one). Without an index, or with any other, `elab`
reads the seeds whole as before and says so on standard error. `leanforth run` and a list of 12 files or more never use it; `--final` does since 2026-12-31.
`tests/elab/seed_index_rows.py DIR` checks that the index says what the seeds hold, with a reader of its own (part of `make test-elab-index`). By the index a
constant without an initialiser is computed at its first read, not at the start.

Compiling them all (the capacity test of the design's amendment 1, gforth-fast of Gforth
1.0.0, WSL2, 2026-12-18, `bin/leanforth run` loads them the same way): every one of the
381,548 bodies compiles, in 14.4 s (Init 0.7 s, Std 1.0 s, Lean 12.7 s) into 585 MB of
dictionary (Init 31.6 MB, Std 43.8 MB, Lean 509.8 MB), peak memory 2.35 GB. The largest
frame has 3,728 slots and the deepest control-flow stack 242 items; Gforth's default
stacks hold that, and its dictionary must be given: `-m 700M` is enough for all three,
and the run command starts Gforth with `-m 1G -d 64M -r 128M -l 64M` (the return and
locals stacks for deep recursion of the compiled code, the frames being on the locals
stack; the data and return stacks also for the kernel bridge's native recursion, as deep
as Lean's C++ recurses: [BRIDGE.md](BRIDGE.md#recursion)). Gforth's own named locals would not do: their names live in a 16 KiB section,
room for about 170 (`src/il/frame.fs`).

## A new Lean version, step by step

1. **Install and pin it.** Change the version and the release digest in
   `scripts/install-lean.sh` and run it; download the C++ source archive of the new
   `lean --githash` into `.tools/lean-src/VERSION/` as for 4.35.0 (`.claude/CLAUDE.md`,
   Toolchain). Keep the old toolchain until step 6 is done.
2. **Compare what LeanForth depends on.**
   `python3 scripts/seed_compare.py --lean OLD_TOOLCHAIN NEW_TOOLCHAIN` (the folders
   holding `bin/lean`, `src/lean`, `include/lean`). Exit 0: nothing changed. Exit 1:
   it prints each change, in three groups: the IR data type (`IR/Basic.lean`), the
   object layout of `lean.h` (header fields, tags, small-object and small-Nat limits)
   and the names of `lean.h`'s inline functions. It does not compare what the
   compiler does with the IR, so also diff the files whose rules the emitter follows
   (the folders of step 1's two source archives, `src/lean/Lean/Compiler/`):

   ```
   diff -u OLD/src/lean/Lean/Compiler/LCNF/EmitC.lean NEW/src/lean/Lean/Compiler/LCNF/EmitC.lean
   for f in IR/ToIR.lean IR/ExplicitRC.lean IR/Basic.lean; do
     diff -u OLD/src/lean/Lean/Compiler/$f NEW/src/lean/Lean/Compiler/$f; done
   diff -u OLD/src/runtime/ir_interpreter.cpp NEW/src/runtime/ir_interpreter.cpp
   ```

   (`ToIR.lean` decides what the IR keeps, such as a variable's `persistent` flag and
   the dropped `objs?` of `dec`; `ExplicitRC.lean` where `inc` and `dec` go; the IR
   interpreter is Lean's own reading of the same forms.) A name that stayed can change
   what it does (`lean_is_exclusive` against `lean_is_shared` is such a pair): re-read
   each word of `src/il/RUNTIME_WORDS.md` against the new `lean.h`, not only its name.
3. **Dump the seeds** with the new Lean (2 to 5 minutes, at most 4 GB; LeanForth, on the old
   seeds, cannot read the new version's source), into a folder
   of the version, so the old seeds stay for step 4's comparison:

   ```
   mkdir -p .claude/work/seed/NEW
   LEAN=.tools/elan/toolchains/leanprover--lean4---vNEW/bin/lean scripts/make-seeds.sh --lean .claude/work/seed/NEW
   ```

   Put the four hashes into `src/il/seed-pins.fs`, in the commit that moves LeanForth to the new version: the script
   prints the SHA-256 of each seed that is not the known one, and that of the first 4,096 bytes of the new `seeds.index`.
   Until then use `elab --own-seeds DIR`; `--final` refuses the new seeds. Have a second person make them: the bytes must be the same.

   (It runs `$LEAN --run scripts/dump_ir.lean OUT.seed ROOT` for Init, Std and Lean and then makes `seeds.index`.)

   When `scripts/dump_ir.lean` itself no longer compiles, one of the compiler's
   internal interfaces it reads has changed; each is defined in the new toolchain's
   `src/lean/Lean/`: `declMapExt` (the IR declarations of a module,
   `Compiler/IR/CompilerM.lean`), `PersistentEnvExtension.getModuleEntries` and
   `getModuleIREntries` (`Environment.lean`), `regularInitAttr`, `builtinInitAttr`,
   `getInitFnNameFor?` and `getBuiltinInitFnNameFor?` (`Compiler/InitAttr.lean`),
   `getExportNameFor?` (`Compiler/ExportAttr.lean`), `ExternEntry` and the extern
   attribute's data (`Compiler/ExternAttr.lean`), and the IR types `Decl`, `FnBody`,
   `Expr`, `IRType` (`Compiler/IR/Basic.lean`). Adapt the writer to the new form and
   keep its output format; a change of the format is a new `lfseed` version (the
   reader's first line).

   Each prints its counts, its largest body and its name clashes to standard error and
   exits 1 when two declarations print to the same name. Expect sizes near the table
   above; a large change in a count is worth an explanation before going on.
4. **Check them.** Dump Init a second time and compare the SHA-256 (the dump must be
   deterministic); `python3 scripts/seed_compare.py --lean OLD NEW --seed OLD.seed
   NEW.seed` for each pair lists the externs and init facts that came or went (each
   extern that came needs a runtime word, `src/il/RUNTIME_WORDS.md`); and load all
   three: `bin/leanforth run --seed .claude/work/seed/init.seed --stats` (and the same
   with `--seed` given three times, Init, Std and Lean) must report every body
   compiled and no reader error, and, with the three, `failed 0` (part P3a: every
   initialiser of Lean's start-up runs; a failure names its declaration, and `--verbose`
   or `--stats` the runtime word or the error it stopped at: a fact of the build or a
   runtime word that the new Lean's initialisers reach, `src/rt/facts.fs`,
   `src/rt/sync.fs`, or an order the dumper must keep; part P3b, 2026-12-19: the three
   report `initialised 27568 failed 0`, their 145,949 closed terms, `L` records, left to
   their first read as in Lean's native code). The initialisation stops at the
   first failure, as Lean's does; to see every failure of a new seed in one run, add
   `--keep-going`, a development aid that departs from Lean on purpose: every later
   initialiser runs too (one that reads a constant that failed may then fail for that
   reason alone), `--stats` lists each failure with its THROW code and the runtime word
   it lacks, and the run still exits 5 and runs no NAME. `python3 tests/il/run-fixtures.py --expected
   tests/il/fixtures/init-eval.expected --seed-dir DIR` also checks each seed's order of
   initialisation (no constant before its init function, no init declaration before one
   declared earlier in its module). The emitter refuses struct and union types (the
   function is not compiled); count them in each new seed, `grep -cE ' (struct|union) ' NEW.seed`,
   which is 0 on 4.35.0's three: any other count needs the emitter to handle them
   first.
5. **Adapt LeanForth to what changed** (step 2's output):
   - IR forms: `scripts/dump_ir.lean` (writer), `src/il/il.fs` (record kinds, type
     numbers in Basic.lean's order), `src/il/seed-read.fs` (letters and expression
     names) and `src/il/emit.fs` (the rules); this page's record tables;
   - `lean.h` layout or semantics: the runtime (`src/rt/`, part P1) and the emitter's
     constants (a small Nat below 2^63, the scalar-field offsets `8*n + off`);
   - inline function names: `src/il/RUNTIME_WORDS.md` and the runtime words, named by
     the rule there (`lean_` dropped, `_` as `-`);
   - the C emitter's rules, `src/lean/Lean/Compiler/LCNF/EmitC.lean`, which
     `src/il/emit.fs` follows form by form: read its diff (step 2) for each rule of
     the list below;
   - the pinned version: `seed-read.fs`'s `pinned-version` and `pinned-githash`, which
     the reader compares with each seed's first line (a seed of another Lean is
     refused at line 1, outcome invalid).

   The EmitC rules `emit.fs` depends on (4.35.0, the function of EmitC.lean named):
   an extern's call drops its erased and void parameters, another call its void ones
   (`emitFap`, `toCParams`); `inc` and `dec` of a `persistent` variable compile
   nothing (`emitBlock`); `isShared` is `!lean_is_exclusive` (`emitIsShared`); `del`
   is `lean_del_object`; an application of up to `closureMaxArgs` = 16 arguments is
   `lean_apply_n`, more `lean_apply_m` (`emitApp`); a Nat literal below 2^63
   (`LEAN_MAX_SMALL_NAT`) is a box, a larger one `lean_cstr_to_nat` (`emitNumLit`); a
   case's last alternative is its default (`ensureHasDefault`); `unreachable` is
   `lean_internal_panic_unreachable`; boxing of the scalar types
   (`emitBox`/`emitUnbox`, `src/il/RUNTIME_WORDS.md`).
6. **Make again what else depends on the version**: the kernel exports and snapshots
   the checker tests use (`docs/development/TESTING_STRATEGY.md`), the front end's
   syntax data, the fixtures of `tests/il/` (`python3 scripts/il_fixtures.py`, which
   dumps the fixture seed and records pinned Lean's `#eval` outputs), and this page's
   table. The fixtures pass when `make test-il test-il-run-e2e` does (every case of
   `tests/il/fixtures/run.expected` agreeing with the new Lean's `#eval`), and the
   library's functions when `make test-il-init SEED=DIR` (458 calls of Init and Std) and
   `make test-il-lean SEED=DIR` (364 of Lean, `tests/il/LeanCalls.lean`'s own seed, dumped
   with `--own`, on top of the three) and `make test-il-frontend SEED=DIR` (Lean's front
   end on `prelude` and `#check`, `tests/il/fixtures/Frontend.lean`) and `make
   test-il-mathlib SEED=DIR MATHLIB=DIR` (files that import Mathlib) do. Then run `make check` once.

   `SEED` and `MATHLIB` default to the main checkout's `.claude/work/seed-format2` and
   `.tools/mathlib/mathlib4` when these are there. Without them such a target says SKIPPED,
   NOT RUN and exits 0; in a recorded run (a tier, a push, `make daily`) it fails.

A file's own module alone. `scripts/dump_ir.lean OUT --file FILE.lean --own` writes only
the file's module `Main` (its declarations and `N` records, none of its imports'), to load
after the seeds of the modules it imports: `bin/leanforth run --seed init.seed --seed
std.seed --seed lean.seed --seed OUT NAME ARG...`, as Lean loads a module on top of its
imports (part P3a). Without `--own` the file's seed holds copies of the declarations it
reaches and is loaded alone; an extern it reaches brings the Lean function that exports the
extern's C name (`lean_string_pushn` is `String.Internal.pushnImpl`, as Lean's linker
resolves it), with its `X` record, so that load binds it (part P3b: `toString` of an
`Option` met four runtime words missing before).

Every initialiser of a file's imports. Lean's `main` runs every imported module's
initialiser, of both attributes, whether or not the program reaches the declaration
(review tr-p3a M4: an import's `initialize pushA "A1"` that nothing calls still appends to
the log `main` reads). So the file mode starts its closure from every init declaration of
every import as well as from the file's own code (`importedInits`), and the seed holds
them, in Lean's order: `tests/il/fixtures/InitImports.lean`, which imports
`InitOrderA.lean`, prints `["A1", "A2", "A3", "B1", "B2", "15"]` natively and in
`bin/leanforth run` (without them, `["A3", "B1", "B2", "13"]`). For a file that imports
`Lean`, this is most of Lean (24 MB for `Options.lean`, which imports `Lean.Shell`): such a
file is loaded with `--own` on top of the library seeds, which hold every initialiser, or,
for a test fixture that must load alone, dumped with `--reached`, which keeps of its
imports' initialisers only those its code reaches. That is not Lean's start-up, and is
used only by `options.seed` (`scripts/il_fixtures.py`) and the bridge's `bridge.seed`
(`scripts/bridge_fixtures.py`), whose results do not depend on the initialisers left out.

## What in the Forth code depends on the Lean version

| Dependence | Where | Detected by |
| --- | --- | --- |
| The 26 IR forms and their fields | `src/il/il.fs`, `seed-read.fs`, `emit.fs` | `seed_compare.py` (IR types); the reader refuses an unknown letter or name (outcome invalid, with the line) |
| The seed format version, Lean's version and githash | `seed-read.fs` (`lfseed 2`, `pinned-version`, `pinned-githash`) | the reader refuses another version, or a seed of another Lean, at line 1 |
| The C emitter's rules (boxing, literals, reset/reuse, tail calls) | `emit.fs` | reading `LCNF/EmitC.lean`'s diff (step 5); `tests/il/` against `#eval` |
| `lean.h`: object header, tags, scalar boxing `2n+1`, IO results (ctor 0 ok, 1 error) | the runtime; `emit.fs` (box of literals), `load.fs` (IO results) | `seed_compare.py` (lean.h layout) |
| Runtime word names (C names of externs and inline functions) | `src/il/RUNTIME_WORDS.md`, `src/rt/`, `decls.fs`'s `rt-name` | `seed_compare.py` (inline names, with `--seed` the externs); the load reports every runtime word it lacks with its uses |
| The module order and init facts | `dump_ir.lean`, `load.fs` | `seed_compare.py --seed` (N records) |
| Signatures `run` prints | `dump_ir.lean` (`Y`), `src/il/run.fs` | the fixtures of `tests/il/` |

## The reader's and the loader's limits

A seed is untrusted input: the reader refuses what breaks these, at the
line, with the outcome given (`tests/il/il.fs` reaches each).

| Limit | Value | Outcome | Measured on 4.35.0's seeds |
| --- | --- | --- | --- |
| Nesting of bodies (join points, case alternatives) | 256 | full | 100 at most (`Lean.Meta.Sym.Simp.evalGround._redArg`) |
| A count (parameters, arguments, alternatives, records) or a variable's index | 16,777,215 (`il-count-limit` less 1) | invalid | |
| Nesting of a struct or union type | 256 | full | none on 4.35.0 |
| A line | 16 MiB | refused (the byte reader's outcome) | |
| A name's F or E record | once a process | invalid | no name twice over Init, Std and Lean (Lean's environment holds each name once; a module loaded twice is refused) |
| The fields of a record | exactly the table's above: `M` its count of imports, `L` a name, `Q` a name and a number, `X` and `B` two names, `Y` a signature whose types are the names `run` knows with their arguments (`List`, `Array`, `Option`, `IO` one, `Prod` two), `N` `init` or `builtin` and two names; the first line `lfseed 2 VERSION GITHASH WHAT`; any other letter is no record | invalid | every record of Init, Std and Lean (2026-12-19; the done check of the bridge found a field too many loaded) |
| The name of an `X`, `Y` or `N` record (and `N`'s init function) | an `F`, `E` or `Q` record before it, in this seed or one loaded earlier | invalid | the dumper writes each after its declaration; `B` names a constant that need not be compiled (327 of 329 are constructors or the like) and is not checked |
| The control-flow shadow of one body | an eighth of the data stack's cells, at most 65,536 entries (512 at Gforth's default, 65,536 under `run`'s `-d 16M`) | the function is not compiled (no room) | 242 at most |

The reader keeps its line count after it closes the file
(`load-line`), so a refusal names the line it was read at.
