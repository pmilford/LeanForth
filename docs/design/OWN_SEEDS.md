# Our own seeds, made from the library that we built

Design for slice 4b of [OWN_BUILD.md](OWN_BUILD.md#6-slices), 2026-12-30. No code. **M** = measured by a run, **R** = read in the source, **E** = estimated.

## For the owner, in plain words

The *seeds* are three text files with Lean's parser, elaborator, tactics and compiler in Lean's small intermediate language; LeanForth turns them into
Forth words at the start. They are the last thing in use that Lean's own compile has made. `bin/leanforth build` makes the library files from
source text, and these files hold the same intermediate code. So the seeds can be made from *our* files.

The program that does this exists, `scripts/dump_ir.lean`, 518 lines. It is written in Lean, and until now the official Lean ran it.
**LeanForth can run it already (M, 2026-12-30):** it made all three seeds, and they are today's seeds to the last byte. One small
runtime word is missing for the program as it stands (`chmod`, which makes the finished file read-only).

What remains is a command around it, `bin/leanforth seeds`, and the evidence: seeds made from our files only, equal to today's, and a build that starts from them.

**What equality is worth, and what not.** When the seeds that come out equal the seeds that went in, the source text accounts for all of them: anyone can make
them again and compare one SHA-256. It does not show that the *first* seeds were honest. A compiler can be made to copy a hidden change into what it compiles, itself
included, and that passes this test. No false theorem can come of it, as our kernel is not in the seeds. The row "origin" of OWN_BUILD.md, section 3, narrows that gap; it is not part of this slice.

## 1. Where the intermediate language comes from today (R)

| Step | Who does it today | With our own build |
|---|---|---|
| Lean source to intermediate code (IR) | official Lean, once, when its makers built the release | Lean's compiler, as Forth words, at each `def` that `build` elaborates |
| IR into module files (`.ir`, and `.olean` for the attributes) | the same | `build` writes them; for Init equal to Lean's, 3,265 of 3,265 files (M) |
| module files to seeds | `lean --run scripts/dump_ir.lean OUT ROOT` with official Lean | the same program, run by LeanForth |
| seeds to Forth words | `src/il/` | unchanged |

`dump_ir.lean` reads module files and nothing else: the IR of each module, `[init]`, `[builtin_init]`, `[export]`, `implemented_by`, the closed terms, the types for `run`, and the positions in the source,
from which it rebuilds the order of declarations. It also writes Lean's version text and git hash into the first line; under LeanForth these come from `src/rt/facts.fs`.

## 2. What LeanForth can run of it now (M, 2026-12-30)

A private copy of `dump_ir.lean` with a last line `#eval dumpRoots "OUT" ["ROOT"]`, given to `bin/leanforth elab` (branch `tr-own-3` at 03908550c), over the module files that came with Lean:

| Root | Result | SHA-256 | Cost |
|---|---|---|---|
| `Init.Prelude` | the bytes of pinned Lean's dump, in the file beside its place; then status 2: `runtime word not yet written: chmod` | equal | 60 s, 2.9 GB |
| `Init` (the `chmod` line taken out) | 11,452,467 bytes, status 0 | `588f4630...`, that of [SEED.md](../development/SEED.md) | 63 s, 3.3 GB |
| `Std` (the same) | 15,928,192 bytes | `0d25b7bd...`, that of SEED.md | 91 s by the clock, 3.5 GB |
| `Lean` (the same) | 203,848,615 bytes, status 0 | `f5aa85aa...`, that of SEED.md | 4 min 14 s by the clock, 4.9 GB; the import and the dump alone 163 s |

The runs shared the PC with others. Most of the time for the first three goes into the dumper itself: `elab` elaborates its 518 lines and checks each definition with the 18,000 imported constants below them, about 55 s; the dump of Init takes the rest.
*Not tried:* the dumper over module files that we built, as it imports `Lean`, which `build` has still to make.

## 3. The command

```
bin/leanforth seeds --from DIR --out SEEDS
```

`DIR` is a folder that `build Std Lean` has filled; `SEEDS` must not exist. It writes `init.seed`, `std.seed`, `lean.seed` and prints their three SHA-256 values and counts.

1. **Is `DIR` ours, and whole?** For every module of Init, Std and Lean there is a record beside the parts, and the SHA-256 of all five parts is the record's. Else status 1, with the first module that is missing or differs. The words exist (`src/cli/build-record.fs`). A record is no proof that
   anybody checked the module; it prevents mistakes, such as a folder half built or mixed with Lean's own files. No trust rests on it: seeds are untrusted.
2. **The dumper runs as a file of its own,** through `elab`'s ordinary way, with `DIR` as the only folder for imports. The text is `scripts/dump_ir.lean` as it lies there and one command after it for each root, that ends in an error unless the dump returned 0 (it returns 1 when two names print the same).
   So the dumper's own IR is made in this very run by our compile of its text: no compiled form of it is kept, by us or by Lean.
3. **All three or none.** They go into `SEEDS.new`, which gets its name when the three are whole.

*Why run the Lean program, and not write a dumper in Forth?* It uses Lean's own functions for Lean's own tables, 518 lines that we have and that a new version of Lean checks for us when they no longer fit.
A second one in Forth would have to read a dozen extensions by their layout in memory, and would be compared with this one anyway. The rule that a user needs only Forth holds: the program is input text, like Lean's library sources, and LeanForth runs it.
*Why not skip the seeds and load the IR from the `.ir` files at each start?* It would save the files and nothing else: the order, the init facts and the closed terms would be worked out at each start. The start was made fast for the seeds' form ([FASTER_START.md](FASTER_START.md)).

**New code, E 120 lines (160 of tests):** `src/cli/seeds.fs` 90 (options, the check of the records, the text with its last lines, the folder), `chmod` in `src/rt/io.fs` 10, the command's table and help 10, the report's schema 10.
*Reused:* `elab`'s run of one text, `build-record.fs`, `lib/folders.fs`, `lib/partial.fs`, `lib/span-sha256.fs`, `json-write.fs`.
`chmod` follows Lean's `lean_chmod` (`runtime/io.cpp:382`): the name with a zero byte is its own error, else the system's call, else the system's error with the name. A file in a folder that is closed to the file's code (`io-closed!`) is refused like a rename.

*Memory:* pinned Lean needed 3.7 GB for Lean's seed; ours 4.9 GB (M). *Time:* once for a version of Lean, so no work on speed.

## 4. How equality with today's seeds is shown

S0 = today's seeds, made by official Lean from its own files. B1 = the files that `build` makes on S0. S1 = the seeds from B1.

| | What is run | What must come out | What it shows |
|---|---|---|---|
| E1 | the dumper in LeanForth over *Lean's* files | S0's three SHA-256 | our runtime runs the dumper as Lean does. Done, all three (M) |
| E2 | `build Init Std Lean`, then `cmp` of all 11,870 parts | Lean's bytes | B1 = Lean's files. Init done (M) |
| E3 | `seeds --from B1 --out S1`, traced (`strace`): no file of the toolchain opened but the source texts, no path that holds `lib/lean` | S0's three SHA-256 | the seeds follow from source text and S0, through nothing else of Lean's |
| E4 | in an account without `.tools/elan`: `build` of Init and of ten files each of Std and Lean, with `--seeds S1` | B1's bytes; every opened file named in the trace is ours, a source text or the system's | S1 works, and nothing of Lean's compile is left in use |
| E5 | E3 once more, by another engine (`gforth` in place of `gforth-fast`) or with `--no-machine-code`, for Init | the same SHA-256 | the result does not hang on one way of running our code |

- **E3 has a second meaning.** If S1 = S0 byte for byte, then a whole second round (all of B2 from S1) is the same computation again. It would test only that `build` gives the same bytes twice, which stopping and going on has tested for Init. So E4 takes a sample, and the full second round is a nightly run of slice 5, not a condition here.
- **If a module of B1 differs from Lean's** and the difference is explained, S1 may differ from S0. Then the fixpoint decides: B2 on S1, S2 = S1, and the comparison names each differing record (`M` module, `F` function). Byte equality with S0 is not given up in silence.
- **Fault tests:** one part of `DIR` with a byte changed; a record missing; a module of Lean's own put into `DIR` without a record; `DIR` without Std; the disk full in the third seed; a dumper that returns 1; a planted changed instruction in one `.ir` with its record's hash made to fit (the seeds are then written, and their SHA-256 is not SEED.md's: the comparison is what notices it).

The expected values stay in SEED.md's table, which gets a column "made by LeanForth from its own files". A test compares them when `DIR` is there; without it, it says NOT RUN.

## 5. What of Lean's compile is left afterwards

| Thing | After this slice |
|---|---|
| module files (`lib/lean`) | gone, once `build Std Lean` works and later commands get `--lean-path DIR` |
| seeds | ours, equal to S0. S0 itself is still how the first ones came to be |
| `bin/lean`, `bin/lake` | used by tests and for a new version only |
| the source texts, `src/lean` | input for ever. They were taken from Lean's release and *not compared* with the published archive of that git hash; what we keep of the archive has only the C++ part. To do once: fetch the archive (asks the owner: a download) and compare 2,374 files |
| `src/rt/facts.fs`: Lean's version, git hash, limits | constants written by hand, compared by a test |
| the kernel, runtime and bridge in C++ | ours, in Forth, by hand (table in OWN_BUILD.md, section 2) |

**A new version of Lean** still needs the official Lean once: its new source is written in the new language, which our old seeds do not know (OWN_BUILD.md, end of section 3; question 3 there).

## 6. Order and conditions

1. First `build Std Lean` must go through ([slice 4's first half](OWN_BUILD.md#6-slices)). One refused module of Lean stops E3, as the dumper imports all of `Lean`.
2. `chmod` with its tests: at any time, on its own.
3. The command, then E3 to E5 as one script, `scripts/own-seeds.sh`, that takes each command's status directly.

**Review gates:** none of the kernel's; nothing that is accepted changes. Forth review, trust review of section 3's first point (what the report says of a `DIR`), done check. The report must say "the seeds are the same as before" only after comparing.

**No question to the owner now.** Whether the seeds may be given out as a download is question 1 of OWN_BUILD.md; this slice makes that answer easier, as anyone can then make them again.
