# Our own seeds, made from the library that we built

Design for slice 4b of [OWN_BUILD.md](OWN_BUILD.md#6-slices), 2026-12-30, changed 2026-12-31 after an independent review and an experiment that explains the one difference found. The second look says GO for slice 4b-1; what it asks for before 4b-2 is in the text. 4b-1 is built, on `main` with batch 8, 2026-12-31 ([BUILD.md](../user/BUILD.md#the-seeds-made-anew)). One question at the end is the owner's.
**M** = measured by a run, **R** = read in the source, **E** = estimated. ADR 0036 (the index) and ADR 0040 (the seeds that LeanForth knows) are the ground that it stands on ([0036](../adr/0036-seed-index.md), [0040](../adr/0040-pinned-seeds.md)).

## For the owner, in plain words

The *seeds* are three text files with Lean's parser, elaborator, tactics and compiler in Lean's small intermediate language; LeanForth turns them into
Forth words at the start. They are the last thing in use that Lean's own compile has made. `bin/leanforth build` makes the library files from
source text, and these files hold the same intermediate code. So the seeds can be made from *our* files. The program that does it is `scripts/dump_ir.lean`, 518 lines of Lean, and **LeanForth can run it already**: over Lean's files it made today's three seeds to the last byte (M).

**One file of Lean came out different, and now we know why.** Lean is like a metacompiled Forth: an old kernel ("stage 0") compiles the new source, and *that* image is what is given out. An image made by an old kernel is a little more lenient: it takes any known constant for the name of a piece of syntax. In one place, in `Lean/Elab/App`, this gives another name.
If the finished Lean compiles the same text again, here on this PC, it writes *our* bytes and not the ones it was given out with. And when LeanForth is told to answer "yes, I am stage 0", it writes the ones that were given out, all five files (M). So LeanForth can do both, and the difference is Lean's own.

**What this can show, and what not:**

| Shown by | It means | It does not mean |
|---|---|---|
| the dumper gives today's seeds over Lean's files (done) | our runtime runs the dumper as Lean does | anything about where the seeds come from |
| our files are those that official Lean writes | the same compiler code, run by two unrelated machines (Lean's native program, our Forth), gives the same files; a change hidden only in the machine code of Lean's program would show | that the compiler code itself is honest |
| seeds made from our files make the same files and seeds once more | they reproduce themselves from the source | that the *first* seeds were honest: a change that copies itself passes |
| row "origin" of OWN_BUILD.md, section 3 (not in this slice) | the first seeds follow from the published source and its C text | that this C text is honest |

The start stays what it is: source text *and* the seeds that we have. Without them nobody can begin. **A bad seed cannot make the kernel accept a wrong proof. It can hand the kernel another statement than the one you wrote:** ADR 0040 has the case, one word changed in `init.seed`, and `(1 : Nat) ≠ 1` was "accepted".

## 1. Where the intermediate language comes from today (R)

| Step | Who does it today | With our own build |
|---|---|---|
| Lean source to intermediate code (IR) | official Lean's stage 0, once, when its makers built the release | Lean's compiler, as Forth words, at each `def` that `build` elaborates |
| IR into module files (`.ir`, and `.olean` for the attributes) | the same | `build` writes them |
| module files to seeds | `scripts/make-seeds.sh`: official Lean runs `scripts/dump_ir.lean`; then Forth makes the index | the same script; LeanForth runs the dumper |
| seeds to Forth words | `src/il/` | unchanged |

`dump_ir.lean` reads module files and nothing else: the IR of each module, `[init]`, `[builtin_init]`, `[export]`, `implemented_by`, the closed terms, the types for `run`, and the positions in the source, from which it rebuilds the order of declarations. It also writes Lean's version text and git hash into the first line; under LeanForth these come from `src/rt/facts.fs`.

## 2. What LeanForth can run of it now (M, 2026-12-30)

A private copy of `dump_ir.lean` with a last line `#eval dumpRoots "OUT" ["ROOT"]`, given to `bin/leanforth elab` (03908550c), over the module files that came with Lean:

| Root | Result | SHA-256 | Cost |
|---|---|---|---|
| `Init.Prelude` | the bytes of pinned Lean's dump, in the file beside its place; then status 2: `runtime word not yet written: chmod` | equal | 60 s, 2.9 GB |
| `Init` (the `chmod` line taken out) | 11,452,467 bytes | `588f4630...`, the known one | 63 s, 3.3 GB |
| `Std` (the same) | 15,928,192 bytes | `0d25b7bd...`, the known one | 91 s, 3.5 GB |
| `Lean` (the same) | 203,848,615 bytes | `f5aa85aa...`, the known one | 4 min 14 s, 4.9 GB |

About 55 s of each run go into the dumper itself: `elab` elaborates its 518 lines and checks each definition with the 18,000 imported constants below them. *Not tried:* the dumper over module files that we built.

## 3. What differs from Lean's files, and why

Compared so far (M): Init 3,265 parts, Std 2,470, and 1,045 of Lean's 1,227 modules, 5,225 parts. Three parts differed, in two modules.

| Module | Parts | Cause | Status |
|---|---|---|---|
| `Lean.Elab.App` | `.ir`, `.olean.private` | **Lean's own: stage 0**, below | explained; both forms reproduced |
| `Lean.Meta.Tactic.Grind.Arith.Cutsat.Types` | `.olean.private`, 10 bytes | **ours:** the kernel side put a block with nested types into Lean's table in the order types, constructors, recursors; Lean adds such a block type by type (`kernel/inductive.cpp:1290-1314`). Two names of one node of the table then stood the other way round | repaired on `tr-own-4`; all five parts are Lean's (M) |

**`Lean.Elab.App`.** Line 2265 is `@[builtin_term_elab namedPattern] def elabNamedPattern`. Which syntax is meant by `namedPattern` is asked of `isValidSyntaxNodeKind` (`Lean/Parser/Extension.lean:447-451`):

```lean
-- accept any constant in stage 1 (i.e. when compiled by stage 0) so that
-- we can add a built-in parser and its elaborator in the same stage
kinds.contains k || (Internal.isStage0 () && env.contains k)
```

`Init/Prelude.lean:776` declares a constant `namedPattern`. So a stage-0 Lean takes that name as it stands, and every other goes on to `Lean.Parser.Term.namedPattern`. Three runs on the same text with the same four options (M, 2026-12-31; SHA-256 in `.claude/work/own/app-stage0/`):

| Who compiles | The five parts of `Lean.Elab.App` |
|---|---|
| LeanForth, `build` | A |
| pinned Lean 4.35.0 on this PC | A |
| LeanForth with `internal-is-stage0` answering 1 (`src/rt/externs.fs:146`, private copy) | B |
| the files that came with Lean | B |

- **It can be the only cause of its kind (R).** Lean's source asks `Internal.isStage0` in two places: the one above, and where it looks for its library folder (`Lean/Util/Path.lean:91`). The C++ part that we have asks it nowhere else.
- **Effect (R, not run).** In the shipped Lean `elabNamedPattern` is filed under a name that no syntax has, so it is never called; in a rebuild it is filed rightly, beside `elabNamedPatternErr` (`Lean/Elab/BuiltinTerm.lean:448`), which is registered later and tried first. `y@1` should give the same message in both. To be tested.

**The rule for every further difference.** It is a defect of ours until (a) the module and the record are named, (b) official Lean on this PC, given the same text and options, writes *our* bytes, (c) the cause is found (that our build with "stage 0" writes the *shipped* ones adds to (b) and never replaces it), and (d) what a user sees of it is tested. Nothing is allowed to differ by rule: not the header line, the order of records or a count, as the dump is deterministic.
Slice 0 of OWN_BUILD.md, pinned Lean over all 2,374 files (1,103 done; E 0.6 processor hours for the rest), gives the whole list of such modules *without* LeanForth. It needs no code of ours, runs beside 4b-1, and keeps pinned Lean's five parts of each module on the list.

## 4. The commands

**`bin/leanforth build Init|Std|Lean ... --as-stage0`** (new option, slice 4b-2, E 30 lines): the runtime word `internal-is-stage0` answers 1, as in the Lean that made the release. It copies the *flag* of a stage 0, not a stage 0's older code; that the older code makes no other difference is what round 1 shows.

- **It is set before the seeds are loaded, and is fixed for the process and its copies.** Lean asks once and keeps the answer: the call is a closed term (`Lean.Parser.isValidSyntaxNodeKind._closed_0` in `lean.seed`), computed at its first use and inherited by every copy. Set later, the whole build could run with the old answer, and nothing would say so.
- **Only in `build`, and only for the libraries Init, Std and Lean;** for any other, status 4. Not in `elab`, `warm` or `convert`. With it the front end takes attributes, `macro_rules (kind := ..)`, `elab_rules` and `deprecated_syntax` that official Lean refuses with "invalid syntax node kind"; the kernel is untouched, but a file that Lean refuses could end with status 0. The first lines of the report say that it is on.
- **It is named in the beginning of each record** (`head-said`, `src/cli/build-record.fs`), as only that part is compared when a module is taken over: modules of the two kinds are never mixed.
- Tests: `build` of a small module, with and without the option, whose `@[term_elab NAME]` names a constant that is no syntax: accepted with it, refused without (the module stands in for one of `Init` in a private folder of sources). Planted faults: the option set after the seeds are loaded; the option missing from the record's beginning.
- **What it could hide:** a syntax name missing from our table by a fault of ours is accepted when a constant of that name exists. Round 1 would not show it, round 2 does. So round 2 is never left out, and the option never excuses a module.

**`bin/leanforth seeds --from DIR --out SEEDS`.** `DIR` holds module files of Init, Std and Lean; `SEEDS` must not exist.

1. **What is in `DIR`?** Of the module files that the run opened: how many modules have a record of ours whose SHA-256 fit their five parts. The report says "module files: 2,374 built here" or how many were "not built here", and the first of them by name. It is no reason to refuse: the seeds are untrusted and their hashes are compared. A module that is missing is one (status 1).
   This needs a word that reads a record *alone* (`record-found` keeps one only for the same source and LeanForth, and `record-fits?` asks the imports' keys), used by `build` too; and a field `seeds` in the record, as today one number stands for LeanForth, seeds and Gforth together.
2. **The dumper runs as a file of its own,** through `elab`'s ordinary way, with `DIR` as the only folder for imports: the text of `scripts/dump_ir.lean` as it lies there, and one command after it for each root, that ends in an error unless the dump returned 0. The path is written as a Lean string literal, its special characters escaped. The report gives the SHA-256 of `dump_ir.lean`, which decides the bytes as much as the sources do.
   So the dumper's own IR is made in this very run by our compile of its text. The command sets `interpreter.prefer_native=false` itself: the running code (the seeds) and the module files of `DIR` may be of different rounds, and code found by name in a seed must not stand for a module's. (Section 2 was measured without it: with it, M 2026-12-31, all three seeds in one run: 178 s, 5.6 GB, the same hashes.)
3. **The index too,** `index-command` of `src/il/index-make.fs`, when all three seeds are the known ones; ADR 0040 takes no index for others, so none is written and they are always read whole. All files or none: they go into `SEEDS.new`, which then gets its name; read-only, as `make-seeds.sh` makes them.
4. **What came out:** each file compared by `seed-pinned?` (`src/il/seed-pins.fs`) and told as `known` or `other`, with its SHA-256.
5. **What it runs on:** known seeds. With others it stops as `build` does, unless `--own-seeds` names them.

`scripts/make-seeds.sh` stays the one script for whoever makes seeds: it calls this command. Official Lean is behind an option, for a new version of Lean, whose source our old seeds cannot read.

*Why run the Lean program, and not write a dumper in Forth?* It uses Lean's own functions for Lean's own tables, 518 lines that a new version of Lean checks for us. One in Forth would have to read a dozen extensions by their layout in memory, and would be compared with this one anyway. What a user needs is still Forth alone: the program is input text, like Lean's library sources.
*Why not skip the seeds and load the IR from the `.ir` files at each start?* The order, the init facts and the closed terms would be worked out at each start; the start was made fast for the seeds' form ([FASTER_START.md](FASTER_START.md)).

`chmod` in `src/rt/io.fs` follows `lean_chmod` (`runtime/io.cpp:382`): a name with a zero byte is its own error, else the system's call, else its error with the name. A file in a folder that is closed to the file's code (`io-closed!`) is refused like a rename.

**New code, E 230 lines (320 of tests):** `src/cli/seeds.fs` 120, the record's word and field 40, `chmod` 10, `--as-stage0` 30, the command's table, help and schema 30. Python, E 60: `scripts/seed_compare.py`, which knows externs and init facts only, names each differing `M` and `F` record. *Reused:* `elab`'s run of one text, `build-record.fs`, `seed-pins.fs`, `index-make.fs`, `make-seeds.sh`, `partial.fs`, `folders.fs`, `span-sha256.fs`, `json-write.fs`, `scripts/olean-diff.py`.

## 5. The rounds

S0 = the known seeds. Each round is `build Lean` (its imports reach all 2,374 modules; `build Std` alone reaches 518 of Init's 653) with the four options of Lean's own build, then `seeds`.

| Round | Runs on | Option | Must come out | It shows |
|---|---|---|---|---|
| **1** | S0 | `--as-stage0` | B1 = the shipped files, all 11,870 parts; S1 = S0, all three known | LeanForth makes Lean's release from its text |
| **2** (never left out) | S1 | none | the modules in which B2 differs from B1 are *exactly* those of slice 0's list, and there B2 has what pinned Lean writes; S2 = S1 but for the records of those modules, each named | what the finished Lean makes of its own source; each difference has a cause |
| **3** | S2, by `--own-seeds` | none | B3 = B2, S3 = S2 | the result makes itself again |

- **Round 2 is exact in both directions:** a module that differs and is not on the list is a fault, and so is one that is on the list and does not differ. The list, and the five parts of each module on it, come from pinned Lean alone, never from our run with the option.
- **Round 3 is asked for in addition, never instead.** A fault of our runtime that gives the same wrong bytes each time passes it: the swapped names of section 3 were repeatable in just this way. What finds such faults is the comparison with pinned Lean in rounds 1 and 2.
- If S1 = S0, round 2 runs on the same seeds as round 1, and only the option differs. If S1 is not S0, the round stops there and the difference is a defect.
- **Nothing of Lean's compile in reach.** `build` *and* `seeds` run under `bwrap`, which shows them Gforth, LeanForth, the source texts, the seeds of the round and `DIR`, and no other file of the toolchain. A file that is not there cannot be read, which says more than a trace of opened files. `bwrap` is a tool of the test only and is on this PC already (`/usr/bin/bwrap`); nothing is installed for it. Where it is missing the test says NOT RUN.
- **Another engine:** Init's seed once more with `gforth` in place of `gforth-fast`, or `--no-machine-code`: the same SHA-256.
- **A sample on S2:** `elab --own-seeds S2` over ten files each of Std and Lean, with patterns `x@p` and the error `y@1` among them.
- **Fault tests:** a part of `DIR` with a byte changed; a record missing; a module of Lean's put into `DIR`; `DIR` without Std; the disk full in the third seed; a dumper that returns 1; a path with a quote, a backslash, a space and a letter outside ASCII; a changed instruction in one `.ir` with its record's hash made to fit (the seeds are written, and `seed-pinned?` says `other`).

**Cost.** Measured with two jobs on a shared PC: Init 16 min 35 s, Std 23 min 35 s, Lean 35 min for 1,045 of 1,227 files; the library process 3.9 GB so far and a copy up to 3.9 GB. So E: a round 1.3 to 1.6 hours by the clock and 2 processor hours; three rounds a night, 5 hours; 12 GB of memory with two jobs; 2.1 GB of disk a round and 0.25 GB a set of seeds.
A record fits only for the same LeanForth, so any change of its source makes all 2,374 modules anew: the rounds run on *one* frozen commit.

## 6. Trust

**The pins do not change in this slice.** `--final` takes S0 only; `build` and `elab` take other seeds only by `--own-seeds` and say so in each report (ADR 0040). To pin S2, or to begin with it, would be a change of compiler assumptions: an amendment of ADR 0040, and the owner's yes.
Under that sentence nothing that is accepted changes, and none of the kernel's review gates applies. There is a Forth review, a trust review of what the report says of `DIR`, and the done check. The report says "the known seeds" only after comparing.

## 7. What of Lean's compile is left afterwards

| Thing | After this slice |
|---|---|
| module files (`lib/lean`) | not needed once later commands get `--lean-path DIR` |
| seeds | S0 stays the start. S1 shows that it can be made again from the text and itself |
| `bin/lean`, `bin/lake` | used by tests, and for a new version of Lean |
| the source texts, `src/lean` | input for ever. They came with Lean's release. Compared 2026-12-31 with the source archive of that git hash (`.tools/lean-src/v4.35.0/`, SHA-256 `a947ac7d...`): 2,374 of 2,374 equal, none missing on either side (M). It does not show that the archive is genuine; it was fetched once, on 2026-12-02 |
| `src/rt/facts.fs`: Lean's version, git hash, limits | constants written by hand, compared by a test |
| the kernel, runtime and bridge in C++ | ours, in Forth, by hand |

## 8. Slices and order

| Slice | The user runs | Done when |
|---|---|---|
| **4b-1** | `bin/leanforth seeds --from T/lib/lean --out S` | S0's three hashes and the known index come out: seeds without running official Lean. Has `chmod` and the command. **Built 2026-12-31** (`make test-elab-make-seeds`, under `bwrap`), [reviewed](../development/forth-reviews/2026-12-31-own-seeds.md) (AI, GO), on `main` with batch 8, 2026-12-31 |
| **4b-2** | `bin/leanforth build Lean --as-stage0 ... -o DIR`, then `seeds --from DIR --out S1` | round 1; slice 0's list is there. Has the option |
| **4b-3** | `scripts/own-seeds.sh` | rounds 2 and 3, the sample, the other engine; the source texts compared with the archive |

4b-1 needs ADR 0036 and 0040 (`tr-batch-6`) and reads Lean's own files only. Before 4b-2 the trial of `build` has gone through the last 182 files of Lean. SEED.md gets new words for "never shipped" and "discarded" with 4b-1.

**Risks.** Another difference among the last 182 files. `--as-stage0` has been tried on `Lean.Elab.App` alone; that the other modules stay the shipped ones with it is expected, not seen. A mixture of S2 with module files that differ from it: the code in a seed replaces that of a module by name, so rounds 2 and 3 need `interpreter.prefer_native=false`, as Lean's own build has (OWN_BUILD.md, section 3). A new version of Lean, whose shipped files again come from its stage 0.

## Question for the owner (open)

**Which seeds does LeanForth start from?** *Recommendation: Lean's stay the known ones, also for `--final`; ours are offered by `--own-seeds` and serve as evidence. Reason: "exactly Lean by default". With round 1 as expected, "ours" and "Lean's" are the same bytes, and the question is only about S2, what a rebuilt Lean would have.*
