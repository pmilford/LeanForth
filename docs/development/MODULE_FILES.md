# Module files (`.olean`) read by the runtime

Slice 5a of the translation route ([TRANSLATION_ROUTE.md](../design/TRANSLATION_ROUTE.md)).
Lean's own `importModules`, translated to Forth words from the seeds ([SEED.md](SEED.md)),
reads the module files of pinned Lean 4.35.0 through two runtime words of
`src/rt/region.fs`: `compacted-region-read` and `compacted-region-free` (Lean's
`lean_compacted_region_read` and `_free`). With them, Lean's front end, run as Forth words,
processes a file that says `import Init`.

Module files feed the elaborator: they hold the environment's declarations and the
extensions' entries that elaboration reads. Nothing the elaborator reads from them is marked
as checked by the kernel: a declaration of the file that names an imported constant is
refused by LeanForth's kernel ("the constant 'Eq' was not checked by LeanForth's kernel",
[BRIDGE.md](BRIDGE.md)) until the imports are checked. Their constants reach the kernel
another way, slice 6d's `check --olean`: written as an export's records and checked like
any export ([below](#constants-written-for-the-kernel)). Today the module files are pinned Lean's own,
from the toolchain's `lib/lean`; they are read only until LeanForth builds Init from source
and writes them itself (owner, 2026-12-19). The writer and that rebuild are the next steps
(see [What the writer will need](#what-the-writer-will-need)).

## Running it

```
$ bin/leanforth run --lean-path TOOLCHAIN/lib/lean --seed DIR/init.seed --seed DIR/std.seed \
    --seed DIR/lean.seed --seed tests/il/fixtures/import.seed importCounts 0 false
"modules 653 constants 65972 Nat.add true entries 407664 extensions 114
Lean.Compiler.CSimp.ext 61
..."
```

`--lean-path DIR` (the launcher's own option, `scripts/leanforth-run.sh`) puts DIR first in
`LEAN_PATH`, where Lean's `addSearchPathFromEnv` finds the module files. There is no default
folder: without the option, `LEAN_PATH` as set in the environment is used. `TOOLCHAIN` is
what `lean --print-prefix` prints. The seeds are made by [SEED.md](SEED.md)'s process; the
fixture seeds are committed. `make test-il-import SEED=DIR` and `make test-il-frontend
SEED=DIR` run these against pinned Lean.

## The format as read

A module of the module system has three parts, each a file read on its own: `M.olean` (the
part every importer reads), `M.olean.server` and `M.olean.private` (read by
`readModuleDataParts` only when asked). Each file is a compacted region, version 2:

| Bytes | Field (`olean-header`) | Checked |
| --- | --- | --- |
| 0-4 | `hdr-marker`, the text `olean` | yes: else "invalid header" |
| 5 | `hdr-version`, 2 | 2 or 3, else "incompatible header"; 3 refused after the read |
| 6 | `hdr-flags`, bit 0: GMP's big numbers | must be 1, else "incompatible header" |
| 7-39 | `hdr-lean-version`, Lean's version text | no (Lean does not check it either) |
| 40-79 | `hdr-githash`, the build's commit | must equal `lean-githash`, else "incompatible header" |
| 80-87 | `hdr-base`, the address the region was saved for | used for relocation |
| 88-95 | the saved address of the root object | must be an object of the file |
| 96- | the objects, each 8-aligned, every child before its parents | see below |

The base address of a module (`region-base`) is Lean's rule in `saveModuleData`: the hash of
the module's name modulo `0x7f0000000000`, rounded down to 64 KiB. The second and third parts
follow at the next 64 KiB after the part before (`part-base`), so the three are one range of
the compactor's buffer. A pointer in an object is a saved address: inside the file's own
range, or inside a dependency's (the server part points into the main part, the private part
into both). Scalars (odd values) are not pointers.

Each object's kind is its header's tag. `region-head` gives the bytes of its fixed part,
`region-span` its size, `region-fields` its pointer fields: constructors (their object
fields), arrays (their elements), scalar arrays and strings (none), big numbers (none), thunks,
tasks and references (their value). Closures, external objects and struct arrays are refused:
a version 2 module file holds none. One walk, `region-walk` on a `/walk` record, runs a
caller's two actions on each object in file order: one on each pointer field's cell, one on
the object after its fields. The reader's actions relocate each pointer to the object's
address in memory and check and mark each object. The reader itself runs `read-walk`, which
does the same faster: a constructor that is plainly in order (nearly every object) is taken
without calls, and every other object, and every pointer that is not to an object of the same
file, by the words that `region-walk` uses. Only those words refuse, so there is one set of refusals.
`tests/rt/region.fs` reads the fixture's parts both ways and compares every cell.

Big numbers are stored in GMP's layout (header, int32 alloc, int32 signed size, the saved
address of the limbs, the limbs). The reader rewrites each in place to the runtime's layout
(sign cell, count cell, limbs: `mpz-from-gmp`); `mpz-to-gmp` turns it back, given the limbs'
saved address, and the round trip is byte-equal on every big number of the test fixture's
private part.

The region object Lean gets is `CompactedRegion`: constructor 0 with fields `filePath` and
the root, then the usize slots size, base address and buffer offset, and the uint8
`isMemoryMapped`. Its buffer holds the file's bytes, then (for a mapped file: in memory of its own) an
object map (a bit for each cell, set where an object starts), which a later file's read uses
when this region is its dependency.

## Checks

Every malformed file gives Lean's IO error or a clear refusal, never a crash or a wrong
object. The IO errors are Lean's own texts:

| Case | Text |
| --- | --- |
| no such file | `failed to open file 'F': No such file or directory` |
| a folder | `failed to read file 'F': Is a directory` |
| shorter than the header | `failed to read file 'F', invalid header` |
| wrong marker | `failed to read file 'F', invalid header` |
| version not 2 or 3, flags not 1, another githash | `failed to read file 'F', incompatible header` |
| a short read | `failed to read file 'F'` |

The errno texts are C's `strerror` (glibc's), as Lean prints them, from a table in `io.fs`
(`strerror`); an errno not in it reads as libuv's name of it.

Lean trusts the rest of the file: a pointer outside the region is `lean_unreachable`
(undefined behaviour) in Lean's reader. LeanForth checks every object and refuses a
malformed one with a userError `failed to read 'F': malformed region: ...`:

- an object that runs past the end of the file, or whose element count is 2^48 or more;
- a pointer to no object's start in the file (one past the end, into an object, forward to
  an object not read yet) or in a dependency's part;
- an object of a kind no module file holds (closure, external, struct array);
- a size that does not hold the fields (a capacity below the size, a constructor whose
  size is below its object fields, a scalar array of element size 0, a string without its
  terminating NUL);
- a thunk or task with code;
- a big number not in GMP's layout (size 0, limbs elsewhere, a top limb of 0);
- no root object, or a root that is a scalar;
- dependencies whose ranges overlap, or the own range overlapping a dependency's (Lean's
  texts: `region_reader: dep regions have overlapping 'base_addr' ranges` and `own region
  overlaps a dep region's ...`);
- version 3 (`version 3 (closures) is not supported by the LeanForth runtime`).

`tests/rt/region.fs` reaches each of these, on made regions and on the fixture's three real
parts (`tests/rt/fixtures/RegionFixture.olean*`, compiled by pinned Lean, 4,872, 1,776 and
5,192 bytes). Its 28 header cases (truncation at every header field, bad marker, version 0,
1, 4 and 255, flags 0 and 3, githash, Lean-version text, missing file, folder, the three
parts together) agree with pinned Lean's answers in `tests/rt/region-lean.fs`, which
`tests/rt/region_fixture.py` makes and `--check`s (`make reference-rt`). An allocation sweep
refuses each allocation of a read in turn: each is an internal panic (out of memory), as in
Lean. Pinned Lean itself crashes (segmentation fault) on a version 2 file marked version 3,
so that case has no Lean answer.

## The walk, and its fast form

Every object of a module file is looked at once, in the file's order: checked, its pointers changed
to addresses in memory, and its start noted in the object map. Over all of Mathlib that is 54,880
files of 7.7 GB (five a module: `.olean`, its server and private parts, `.ir`, `.ir.sig`): 210 million constructors, 7.0 million arrays, 6.3 million strings and 2,415 big
numbers, with 506 million fields (375 million pointers into the same file, 86 million into the parts
read before it, 45 million scalars).

There are two forms, both Forth, and no hand-written machine code:

- **The definition** is `region-walk` with the actions `relocate` and `settle`: one table of the
  kinds, one word for each check. This is what to read to learn what is refused. A read runs one
  step of it, `object-step`, for each object that the fast form leaves; the whole loop is run by the
  tests alone. (The writer, `region-write.fs`, has a walk of its own over objects in memory, and
  shares only `region-head` and `region-fields`.)
- **`read-walk`** is what a read runs. It takes constructors, arrays and strings that are *plainly in
  order* itself. Anything else at all it hands, untouched, to the definition's `object-step`, to take
  or to refuse. It has one refusal of its own way, a pointer to no object, and that is the
  definition's word too (`relocated-far`).

### What a damaged or hostile file meets

| What is wrong | The definition | `read-walk` |
| --- | --- | --- |
| object starts too near the end for its header, its fixed part or its bytes | refusal 0, before the cell is read | an array or string with less than 32 bytes left, or any object longer than what is left, goes to the definition. A header is always inside the buffer: the object map follows the file |
| capacity near 2^61 or 2^64, whose bytes would wrap | refusal 0 at 2^48 and more, before the product | the capacity is cut to 2^48 first; that many bytes are never left, so it goes to the definition |
| size above the capacity; a constructor's size below its fields | refusal 3 | goes to the definition |
| a string without its final NUL, or of size 0 | refusal 3 | the byte is read only when the string is inside the file; else, or when it is not 0, to the definition |
| kind that no module file holds; a closure's or task's code; a big number; a thunk, task, reference, promise, scalar array | refusals 2, 4, 5 or taken | always to the definition |
| a reference count other than 0 | refusal 10, after the fields | to the definition before a field is touched |
| pointer outside every part, between two cells, into an object, to the header, forward, to itself (a cycle) | refusal 1 | the same: an object's start is noted only after its fields, so neither a cycle nor a forward pointer finds one |
| root a scalar, at no object, or no object at all; parts that overlap | refusals 6, 1, 7, 8 | outside the walk, one code for both |
| a base address that is not at a cell (with an odd one, a scalar would pass for an object) | refusal 11, before the walk | outside the walk, one code for both |

**Why the two refuse the same files with the same text.** `read-walk` changes nothing before all its
conditions on an object hold. They are the definition's conditions for that kind, so the definition
would have taken the object too, and its only refusal left is that of a pointer, met in the same
order of the fields. When a condition does not hold, the definition itself judges the object. A
refused file is let go whole; no half-read region is seen.

**Two representations changed for both forms.** The object map is used by bytes: an offset's last six
bits pick a mask from a table of 64 in the part's view, which is 0 for each offset that is at no cell,
so a pointer between two cells finds nothing without a test of its own. And after the last part's view there is
one of size 0 that ends the search. (A region built by hand with size 0, which no reader makes,
would end it early: a pointer behind it is refused, never followed.)

### Why the generator did not get there from the old word, and does from this one

Machine code is made of the Forth word by our generator ([MACHINE_CODE.md](../design/MACHINE_CODE.md)). It keeps
the order of the words and does not rearrange them, so it can only be as good as the word:

- each condition was made a flag, joined with others by `and`, and tested again (8 to 14 instructions
  in place of 2). Now each is a branch of its own;
- an array's elements and every pointer into another part went through three or four calls;
- the generator moved the stack pointer at nearly every label. It now keeps the place that the first
  jump there had (`label-memory` in `labels.fs`), which helps all translated words.

Counted on one machine, gforth-fast 1.0.2, G = 10^9 instructions (29 December 2026; one run each):

| | before | now |
| --- | ---: | ---: |
| `import Mathlib` alone | 109.0 | 80.6 |
| the same with `--no-machine-code` | 193.7 | 173.4 |
| two small theorems over Mathlib | 181.7 | 152.7 |

About 25 of the 28.4 G in the first row are the walk's; 3.4 are from another change (the class of a source file kept). A routine in C, tried
to see what is possible, saved 37 G of the walk's 57. The Forth word gets about two thirds of that, with one source
for every platform, so no machine code is written by hand for it.

### How it is tested

`tests/rt/region.fs`: each row of the table by a made file, through `read-walk`; a pointer to every
even address of a part; and every cell of the memory and the map the same after both forms on real
parts. `tests/rt/region-both-ways.fs`: 30,000
files with one to three alterations each, walked by both forms: the same memory and object map
(5,019 of them are taken), or the same refusal at the same object (six kinds of refusal, each
at least 90 times). The results would not show it if the fast form took nothing, so it counts too what
that leaves to the definition: 0, 0 and 3 objects of the fixture's three parts. The object map, which both
forms share, is asked by itself in `region.fs`: each cell of six sizes of part marked alone, up to 4,680
bytes, and every offset around it. Both run as Forth and as machine code. Planted faults: one or more for each condition of
`read-walk` (`tests/mutants/faults.d/tr-walk.toml`, `tr-speed-7.toml`). One of them no test can see, that an
array or string with less than 32 bytes left goes to the definition: it would go there anyway, and
the condition only keeps the walk from reading a cell behind the buffer.

## Limits

- Every file is read whole with plain file reads (no `mmap`) and relocated; a module's
  memory is its three files' bytes plus a bit for each 8 bytes.
- The dependency search for each pointer is linear in the dependencies: two at most for a
  module's parts (the server part's one, the private part's two), as `importModules` reads
  them. A caller that passes many regions as dependencies (Lean's `readModuleDataParts`
  takes any array) pays that search for every pointer, and the overlap check of the
  regions with each other (`deps-clash?`) is quadratic in them: Lean sorts its regions'
  ranges once for 9000 and more; LeanForth does not yet, as no caller passes more than two.
- An object with a reference count other than 0 is refused: Lean's compactor writes every
  object persistent, and a counted one, released, would be freed inside the file's buffer.
- Version 3 (closures as code) is refused.
- A base address that is not a multiple of 8 is refused; Lean takes it as it is. Lean writes multiples of
  64 KiB, and so has each of the 57,979 module files of its library, Mathlib and our tests (29 December 2026).
- A big number of the file may be negative (an `Int` may be); where a `Nat` is asked for, as in a literal, one
  that is not above 0 is refused by the bridge (`nat-shaped?`): what uses that constant is "not checked". Not so
  inside `mdata`, whose values the checker never sees: the bridge drops the node and takes the expression in it, so
  the constant is accepted. There the number is asked for only when two modules hold one theorem (`field-sound?`).

## Measured (2026-12-19, WSL2, 10 cores, other work running)

`importModules` run by `bin/leanforth run` on gforth-fast, Init's, Std's and Lean's seeds,
with pinned Lean's module files, against a native program of the same Lean code compiled by
pinned Lean (`leanc -rdynamic`, so that the extensions find their code). The counts agree:

| Root | Modules | Constants | Extension entries | LeanForth: import, whole run, peak | Native: import, whole run, peak |
| --- | ---: | ---: | ---: | --- | --- |
| Init, no extensions | 653 | 65,972 | 407,664 | 1.48 s, 18.0 s, 2.52 GB | 0.11 s, 0.18 s, 415 MB |
| Init, extensions | 653 | 65,972 | 407,664 | 1.64 s, 18.1 s, 2.54 GB | 0.15 s, 0.22 s, 471 MB |
| Std, extensions | 1,012 | 112,803 | 687,917 | 2.67 s, 19.2 s, 2.84 GB | 0.23 s, 0.33 s, 715 MB |
| Lean, extensions | 2,374 | 207,958 | 1,809,912 | 8.48 s, 26.2 s, 4.20 GB | 0.67 s, 0.90 s, 1.59 GB |

The import is the `IO.monoMsNow` difference around `importModules` (`importMs` of
`tests/il/fixtures/Import.lean`); the whole run includes loading and compiling the seeds
(about 15 s and 2.4 GB of the LeanForth figure) and is wall time by `/usr/bin/time`. Read
alone, Init's 1,959 parts take 1.07 s on gforth-fast. `lean --run` of the same file is no fair
comparison: it elaborates the file first (about 1.3 s and 2 GB more).

## Files mapped at their address

**Built, switched off:** no command says `true regions-map` (ADR 0038 has the reason), so every file is read, and none goes [without a walk](#files-that-are-not-walked-again).

`src/rt/region-map.fs`, [ADR 0038](../adr/0038-mapped-module-files.md). After `true regions-map` a file is mapped (`MAP_PRIVATE`, `MAP_FIXED_NOREPLACE`) when its header is Lean's, its base address is one that Lean gives, it is on ext4
(`fid-system`), nobody has it open for writing (`nobody-writes?`, asked after its record is taken), its last change is more than two seconds past, and the address is free; else it is read as ever. The walk is the same. `fields-there` takes the place of
`fields-moved` in a file that lies at its address: a pointer into the file itself is asked for its object and not written, so only the pages with big numbers
become the process's own. Whoever tells or keeps a verdict asks `regions-same?` first: the system's record of each file, noted at the opening, asked for again by its name.

`tests/rt/region-all-mapped.fs` runs `region.fs`'s tests on mapped files; `tests/rt/region-mapped.fs` has the address taken, odd bases, young files, a file on another file system, and files written over,
replaced, deleted, cut short, open for writing and mapped for writing by another; `tests/elab/elab_mapped.py` shows in whole runs that a change on the disk does nothing.

## Files that are not walked again

`elab --kept` alone, [ADR 0039](../adr/0039-checked-module-files.md). `region.fs` asks, when `known-good!` gave it whom to ask, whether a file that it has mapped and hashed is known to be
good; then `believed-it` takes the place of the walk: the big numbers at the cells that the list names are changed by `object-step`, and the root is seen to lie in the file or in a part before
it. The object map of such a file was never made (`map-believed?`), so a part that must be walked over it throws `region-unlooked`, and `module-parts.fs` lets the whole module go and reads it
anew. Who is asked is `src/cli/parts-known.fs`; no other file may be (`tests/core/check_believing.py`).

## Differences from Lean

- Lean maps a file at its saved base address when it can and relocates only otherwise. LeanForth does so
  only [where that was asked for](#files-mapped-at-their-address), and checks every object either way.
- Lean trusts the objects; LeanForth refuses a malformed one (above) where Lean's behaviour
  is undefined.
- Lean crashes on a version 2 file marked version 3; LeanForth refuses version 3.
- An errno that glibc's table in `io.fs` lacks reads as libuv's name of it, where Lean
  prints `strerror`'s text.

## Constants written for the kernel

Slice 6d: `bin/leanforth check --olean MODULE --lean-path DIR` (user page:
[COMMAND_LINE.md](../user/COMMAND_LINE.md#leans-module-files---olean)). The launcher runs
`src/load/olean.fs`: the checker's command line, the runtime and the bridge's writer, no
seed and no start-up of Lean's runtime. `src/bridge/module-export.fs` reads MODULE's parts
with `compacted-region-read` (the main part; for a `module` file the server and private
parts too, the private part's data used, as `readModuleDataPartsOfMod`), then its imports,
depth first (each import before the module, as `importModules`; a cycle is refused, where
Lean's import would not end). It writes each constant as the records lean4export 3.1.0
writes (`src/bridge/export.fs`: one writer per form, `bx-cinfo` for axioms, definitions,
theorems and opaques, `bx-quot`, `bx-block` for an inductive block's types, constructors
and recursors on one line) into the same stage an export's lines go to; the unchanged
kernel checks them. The writer is untrusted: a record it gets wrong is refused or rejected
by the record reader and the kernel, and it decides no verdict.

**The real constants**: `src/bridge/module-parts.fs` reads a module's parts and keeps the index
from a name to its constant in the private part (`mp-read`, `mp-index`, `mp-find`). This writer
fills it from files; the second check of a file with a `module` header
([BRIDGE.md](BRIDGE.md#a-file-with-a-module-header)) from the parts Lean has mapped already
(`mp-known`), and from files for the modules Lean left out (`mp-rest`).

**The other parts** are what a `module` file that imports the module reads. Before a constant is written, every constant of the public and
the server part of every module is held against the private part's (`parts-agree`, `src/bridge/module-export.fs`; rule R9 of
[ADR 0024](../adr/0024-two-checks-of-a-module-file.md)): the same, or an axiom of its type in place of a proof or a body. Their import
lists must be the private part's own. Else the run is refused, status 4. Extension entries, `extraConstNames` and `.ir` files are not
compared. All of Mathlib's modules pass this rule by a scan with pinned Lean (10,976 modules, 661,703 public constants).

**Order**, as lean4export's `dumpConstant` (the toolchain's `src/lean/LeanExport/Basic.lean`,
lines 252-424): the constants by module, each module's in `constNames` order; a constant is
marked when met and written after the constants its type and value use (in
`getUsedConstants`' order), a number's `Nat` and a string's `Char.ofNat` and
`String.ofList` before it; the quotient as `Eq`, `Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`; an inductive block from its `all` list, with the constructors of each type and
the recursors naming its first type, ordered by their names' hashes (Lean's `NameSet`,
`Name.quickCmp`, unsigned; two of one hash are refused).

**Left out and counted**: unsafe constants of every kind (the compiler's `lc` axioms among
them) and partial definitions. A theorem in two modules with equal types (`Expr ==`),
universe parameters and `all` lists is kept once, the later, as `finalizeImport`'s
`subsumesInfo`; any other two of one name are refused (unsupported).

**Refused** (invalid unless said): a missing file, a part the region reader refuses,
module data or a constant of another shape (wrong tag, short object, a name other than its
`constNames` entry, names and constants of other numbers), an ill-formed name or one with a
number part, an import cycle, a block member of another kind or unsafe, a type that no
recursor names (Lean makes one for every type), a recursor or constructor naming a missing
constant, a safe constant using one left out (which is named), a constant never written (a
block whose `all` lists go round), a malformed expression, a missing or ill-kinded `Eq` or
quotient constant. Every refusal prints a reason: the writer's, with the constant's name,
and the record reader's own error when it refused a record. A record's line has no limit of
its own, and an expression may be 20,000 levels deep and more (tested; the launcher gives
the writer 64 MiB each of data and return stack).

**Store identity**: the text `leanforth module files 2`, `githash` and pinned Lean's
githash, then a line `file PATH SIZE SHA256` for each file read, in the order read (PATH in
the folder; a module's `.olean`, `.olean.server` and `.olean.private`: its constants come
from the last). A file that cannot be hashed refuses the run. The files are read a second
time for it, so a file changed between the two readings is not noticed. The text's SHA-256
and size stand for the export's in the snapshot, and it is the snapshot's manifest.

### Measured (2026-12-19, gforth-fast, 10 cores shared with other work, load 4.5-9)

| Run | Declarations | Accepted | Wall | Stage | Check | Peak |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `check --olean Init --jobs 4` | 65,371 | 65,371 | 357.3 s | 68.8 s | (note) | 1.52 GB |
| `check init.ndjson --jobs 4` (lean4export's) | 59,349 | 59,349 | 270.3 s | 15.6 s | (note) | 0.95 GB |
| `check --olean Init --jobs 1` | 65,371 | 65,371 | 930.6 s | 67.4 s | 858.1 s | 862 MB |
| `check init.ndjson --jobs 1` (lean4export's) | 59,349 | 59,349 | 787.1 s | 14.2 s | 770.7 s | 651 MB |
| Lean: `leanchecker --fresh Init` (1 thread) | 65,972 imported | exit 0 | 38.2 s | | | 529 MB |

The rows of one thread: wall, stage and check are the JSON report's `measured`
microseconds, which agree with `/usr/bin/time -v`. Note: with `--jobs 4` the report's wall
times of the check and of the total are too large (it said 605.7 s and 506.1 s for these two
rows; `/usr/bin/time` and the log's clock say 357.3 s and 270.3 s, the figures above; a run of
2026-12-21 the same, 995.2 s said for 560.5 s), on an export too, so not this command's
doing; the cause is not found yet. Peak is the report's `peakResidentBytes` (Lean's:
`/usr/bin/time -v`). The runs were one at a time, in this order, between 19:09 and 19:50, on a
copy of commit 936206a6, before the writer fixes below. On the final writer (commit
447b3cdb, 2026-12-21, machine shared) `check --olean Init --jobs 4` again accepted all
65,371 written and left out 601: 350.5 s by `/usr/bin/time`, 1.54 GB; the comparison below
was repeated on its records: 59,349 of 59,349 equal, no name missing.

Init has 653 modules and 65,972 constants; 601 are left out (522 partial definitions, 62
unsafe definitions, 9 unsafe opaques, 8 unsafe axioms) and 128 theorems are in two modules.
Writing alone (no check) took 44 s and 602 MB. The machine was shared (CPU mode day), so the
times are not comparable with KERNEL_SPEED.md's quiet-machine rows.

**Against lean4export's export of Init** (`.claude/work/IM/init.ndjson`, 59,349
declarations): every one of its names is written here, and for all 59,349 the type and the
value are equal under Lean's `Expr ==` (`Expr.eqv`: binder names and infos ignored),
compared by a structural digest of each type and value tree over both files' records.
Binder names differ in 19,065 and binder infos in 1,019: lean4export memoises expressions
in `visitedExprs : HashMap Expr Nat` (Basic.lean line 55), whose keys compare by `Expr.eqv`,
so it writes the first alpha-equivalent copy's binder names; LeanForth writes each
expression's own. The kernel's verdicts do not depend on them. The comparison found two
writer differences, fixed: a let's `nondep` flag is written `false` and a block's types are
numbered before its constructors, as lean4export does.

### Differences from Lean

- Lean's kernel checks partial definitions (and adds unsafe ones unchecked); `check --olean`
  leaves both out and says how many.
- lean4export's export of Init has 59,349 of its 65,972 constants: 6,623 left out, 6,022
  more than the 601 here; its rule for them was not read in its source.
- A cycle of imports is refused; Lean's import would not end.

## The writer

`src/rt/region-write.fs` (2026-12-27): `compacted-region-save`, Lean's `lean_compacted_region_save`
and compact.cpp's `object_compactor`. It shares the format's facts with the reader: the header
structure `olean-header` with its accessors and constants, `region-base` and `region-align`, and
the per-kind words `region-fields`, `promise-span`, `ref-span` and `mpz-to-gmp`. `region-walk` walks a
file; the writer walks memory, with a stack of its own. Compact.cpp's rules, which it follows:

- Objects are written in post-order (every child before its parent; the children of one
  object kept on an explicit stack, `m_tmp`, not the C stack), each 8-aligned with zero
  padding (`alloc` rounds up and clears); the root's saved address follows the header.
- Two tables keep objects single: one by the object's address in memory (`m_obj_table`), so
  an object reached twice is written once, and the max-sharing table by content (the bytes
  just written, hashed): a copy equal to one already written is dropped and the earlier one
  used. References (`ST.Ref`) and big numbers are never max-shared, so what holds two equal ones is
  written twice as well: there the sharing in memory shows in the bytes.
- Every object is written with count 0 (persistent, `lean_set_non_heap_header`); big objects
  (arrays, scalar arrays, strings) with their capacity equal to their size and `cs_sz` 1,
  so that their size is read from the capacity.
- The parts of one module are one compactor run: the second part starts at the next 64 KiB
  after the first (`part-base`), at the base `region-base` gives the module's name.
- Big numbers are written in GMP's layout: `mpz-to-gmp` makes it, with alloc equal to the
  limb count (capacity equal to size). A writer computes a read big number's span from the
  runtime's layout (`mpz-count`): `region-span` reads GMP's layout, so walking a buffer the
  reader has rewritten fails at its first big number.
- The header: marker, version 2, flags 1, the Lean version text and githash of the build,
  the base address.

- A thunk is run and a task waited for when they are reached, and written as their values.

Other than Lean: each part's data is held until the `Compactor` goes, since an object made later at the address of one that was
let go would be taken for it (C++ leaves that to the caller); an object that holds itself is refused (C++ recurses
until its stack ends); `allowClosures := true` (version 3) is refused and gives status 2; the file goes to `NAME.PID.partial`, Lean's to
`NAME.tmp.PID`. `elab -o` has the parts held back in memory (`saves-held!`) until the file's verdicts are known.

Tests: `tests/rt/region-write.fs` (the three parts of `RegionFixture` written again byte for byte, every kind, every refusal,
memory refused at each allocation); `tests/elab/elab_output.py` (whole files, and a value of every kind saved by a file's
own code, against pinned Lean). `scripts/olean-diff.py` names the first place where two files differ.
