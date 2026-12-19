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
- It is **never shipped**. Users install neither Lean nor Python (owner, 2026-12-15);
  the seed files of Std and Lean are large (15 MB and 192 MB) and are not committed.
  Only the dumper (`scripts/dump_ir.lean`), a small fixture made by it
  (`tests/il/fixtures/`) and this page are in the repository.
- It is **discarded** when LeanForth's translated compiler produces the same IR from
  Lean's source (plan of the translation route, stage 8): from then on the seed is
  only a regression oracle, and then not even that.
- It is **untrusted**. Compiled code is never evidence for a proof; a wrong seed makes
  a program wrong, never a theorem accepted.

## The seed file

One record a line; fields are separated by one space. A field is bytes: every byte at
or below space, DEL (0x7F) and `%` is written `%XX` (two hexadecimal digits), and `%`
alone is the empty text (`src/lib/fields.fs` reads them). The first line is
`lfseed 1 VERSION GITHASH WHAT`, the last `end MODULES FDECLS EXTERNS` with the counts
the reader checks. Between them, module by module in import order:

| Record | Fields | Meaning |
| --- | --- | --- |
| `M` | name, count, imports | a module starts |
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
declarations in, which a module's initialisation needs. The dumper rebuilds one (its
header says how): a body comes after every body of the module it uses, except around a
cycle, where `Q` records announce the declarations used early, and a constant with an
init function comes after that function (slice S1, 2026-12-19: a `builtin_initialize`
constant's own body is unreachable, so without this edge it came before the closed
constants its init function reads, and 245 initialisers of the Lean seed failed reading
an uninitialised constant, counted when the loader still ran every initialiser after a
failure).

## The seed of Lean 4.35.0 (made 2026-12-18)

| Seed | Command | Modules | fdecl | extern | Statements | Largest body | Lines | Bytes | Wall | Peak memory |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Init | `dump_ir.lean init.seed Init` | 653 | 37,742 | 676 | 276,190 | 2,712 | 337,429 | 10,355,596 | 4.9 s | 2.0 GB |
| Std | `dump_ir.lean std.seed Std` | 494 | 38,942 | 100 | 397,747 | 5,305 | 486,333 | 14,901,768 | 7.1 s | 2.3 GB |
| Lean | `dump_ir.lean lean.seed Lean` | 1,227 | 304,864 | 197 | 4,671,519 | 8,453 | 5,682,465 | 192,427,389 | 96 s | 3.7 GB |

Together 381,548 function bodies and 973 externs. SHA-256 of the files:
Init `9d7a2db9b7c58b871f99d94c8d34538c61a41e462c9f27cf9921b976a113059d`, Std
`be52ba607c1a26c42d5acc7d3642893f6164255387bdffbc930f7093268f10c7`, Lean
`45077f46528d7777159c9b20d3f168c13ae2d387b52d9050ce59f4305e48f927` (since the dumper writes a
constant after its initialiser; two independent dumps of 2026-12-19, the second by the done
checker, gave these bytes). A second dump of Init gave the same bytes: the dump is deterministic. Every extern entry of 4.35.0 is
`standard all NAME` (libm's `sin` and the like included); 5,005 init facts are in Lean,
one in Init (`IO.stdGenRef`), none in Std.

Compiling them (the capacity test of the design's amendment 1, gforth-fast of Gforth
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
3. **Dump the seeds** with the new Lean (about 2 minutes, at most 4 GB), into a folder
   of the version, so the old seeds stay for step 4's comparison:

   ```
   LEAN=.tools/elan/toolchains/leanprover--lean4---vNEW/bin/lean
   mkdir -p .claude/work/seed/NEW
   for r in Init Std Lean; do
     $LEAN --run scripts/dump_ir.lean .claude/work/seed/NEW/$(echo $r | tr A-Z a-z).seed $r
   done
   ```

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
   compiled and no reader error. The emitter refuses struct and union types (the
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
   `tests/il/fixtures/run.expected` agreeing with the new Lean's `#eval`). Then run
   `make check` once.

## What in the Forth code depends on the Lean version

| Dependence | Where | Detected by |
| --- | --- | --- |
| The 26 IR forms and their fields | `src/il/il.fs`, `seed-read.fs`, `emit.fs` | `seed_compare.py` (IR types); the reader refuses an unknown letter or name (outcome invalid, with the line) |
| The seed format version, Lean's version and githash | `seed-read.fs` (`lfseed 1`, `pinned-version`, `pinned-githash`) | the reader refuses another version, or a seed of another Lean, at line 1 |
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
| The control-flow shadow of one body | an eighth of the data stack's cells, at most 65,536 entries (512 at Gforth's default, 65,536 under `run`'s `-d 16M`) | the function is not compiled (no room) | 242 at most |

The reader keeps its line count after it closes the file
(`load-line`), so a refusal names the line it was read at.
