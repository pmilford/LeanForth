# bin/leanforth build: Lean's library files made from their sources

`build` makes the module files (`.olean` and four more for each file) of a Lean library from nothing but its source text. Lean's own
elaborator, translated to Forth, reads the sources; LeanForth's kernel checks every constant; then the files are written. No module file made
by Lean is read. The files are meant to be Lean's own, byte for byte, and for the part tried so far they are (below).

**What it does today:** all of Lean's `Init`, 653 files, and all of `Std`, 494: each of the 5,735 module files is Lean's own, byte for byte (M 2026-12-30: 17 and 24 minutes with
two jobs, at most 1.9 GB in one process, on a PC that did other work too). Of `Lean`'s 1,227 files 1,045 have been tried and accepted; one of them, `Lean.Elab.App`, is Lean's own only with [`--as-stage0`](#as-the-lean-that-made-the-release).
Of Mathlib a first part was built on 2026-12-31: 1,723 modules, 146 of them Mathlib's and the others those of its packages and of Lean that they need, in 91 minutes with two jobs on a busy PC. Every file is the published one, byte for byte, but for `Lean.Elab.App`. That was with the code before a record said what a module's code [asked about](#several-packages); with the code of today it has not been run again. All of Mathlib has not been built: it is one of the [next slices](../design/OWN_CIRCLE.md).
At the end every file written is read again and compared with what was checked. After that nothing watches the folder; to check what lies there
later, in another process and from nothing: `bin/leanforth check --olean MODULE --lean-path DIR --session`.

It runs on Linux and WSL (x86-64) and needs the seeds, as [`elab`](ELAB.md) does, and the source texts. *What is still made by Lean:* the seeds,
which are Lean's elaborator in its small intermediate language, as Lean compiled it.

## Example

`T` is the folder of Lean 4.35.0 (`lean --print-prefix`); `LEANFORTH_SEEDS` in the environment, or `--seeds DIR`, names the seeds.

```sh
bin/leanforth build Init --source "$T/src/lean" -o built --limit 50 --jobs 4 \
  -D interpreter.prefer_native=false -D pp.rawOnError=true \
  -D internal.parseQuotWithCurrentStage=true -D linter.coreInternal=true
cmp built/Init/Core.olean "$T/lib/lean/Init/Core.olean" && echo the same file
```

It ends after about a minute (M 2026-12-30: 68 s with four jobs, 75 s with two) with (only the first and last lines are shown, without those on machine code and on the way of the run)

```text
Init.Prelude: accepted: 2287 constants; passed Lean's relaxed check: 53
  resting on an axiom that is not one of Lean's three: 1 (on sorryAx: 1); such axioms declared here: sorryAx
Init.Coe: accepted: 158 constants
...
asked for: Init, with -D interpreter.prefer_native=false -D pp.rawOnError=true -D internal.parseQuotWithCurrentStage=true -D linter.coreInternal=true
stopped by --limit: Init itself was not built
constants resting on another axiom: 1
modules: 50; accepted and written: 50; not accepted: 0
```

Without `--limit` the same command, into the same folder, [goes on](#going-on) with the rest of `Init`.

What a file prints, Lean's messages above all, stands before its line, each line of it behind `| `; no line of the report begins so. A script
goes by the status or by `--json`, never by the text.

The four `-D` are those with which Lean's own build makes its library. Without them some files may differ from Lean's.

## The command

`build [options] (--source DIR | --packages FILE) -o DIR MODULE..`

| | |
|---|---|
| `MODULE..` | a module's name, as `Init` or `Init.Data.Nat.Basic`, or several: each is built, and first all that it imports; nothing is built twice |
| `--source DIR` | the folder of the sources: `Init.Core` is `DIR/Init/Core.lean`. Every import must be there |
| `--seeds DIR`, `--own-seeds DIR` | the folder of the seeds, in place of `LEANFORTH_SEEDS`. LeanForth knows the right ones by their hashes: with others nothing is made (status 4), unless `--own-seeds` says that they are yours. The report then begins with `OWN SEEDS`, says `accepted with own seeds`, and the JSON has `"seeds":"own"` and counts under `acceptedWithSeeds` ([ELAB.md](ELAB.md)) |
| `-o DIR` | the folder for the module files: a new one, an empty one, or one that an earlier `build` made, which is [gone on with](#going-on). It may not lie in the sources, nor hold them, LeanForth or its seeds |
| `--final` | elaborate every file again, whatever records are there |
| `--limit N` | only the first N modules, each after all that it imports; when a `MODULE` itself is not among them the report names the first such one, and the status can still be 0 |
| `--jobs N` | N files are elaborated side by side (1). The checks are made one after another, in one order that is made from the sources and is the same whatever N is |
| `-D NAME=VALUE` | an option of Lean's, for every file; the report names them. None changes what the kernel checks, but they can change what a module *says*, and which of Lean's own checks run |
| `--max-seconds N`, `--max-memory MB`, `--free MB` | limits for each file's process, as in [`elab --all`](ELAB.md#many-files-in-one-run). There is none by itself: without `--max-seconds` a file that never ends holds the build for ever |
| `--packages FILE` | in place of `--source`: a list of packages, each with its folder and options ([below](#several-packages)) |
| `--as-stage0` | for `Init`, `Std` and `Lean` alone: as the Lean that made the release ([below](#as-the-lean-that-made-the-release)) |
| `--strict-axioms` | status 6 when an accepted constant, or an `example` that was checked, rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (`Init.Prelude` declares `sorryAx`, so any build of `Init` does) |
| `--json` | one line of JSON for each module and one at the end ([schema](../../schemas/build-0.1.schema.json)) |
| `--no-machine-code` | the checker runs as Forth |

**Status:** 0 when every module was accepted and written; else the worst that happened: 1 refused by Lean or by the kernel, 2 not supported or not tried,
3 a limit reached or no room on the disk, 4 a wrong command line, seeds that LeanForth does not know (`--own-seeds` goes on with them, and its status is 0 when all went well), a file that cannot be read or written, or one that at the end is not what was checked, 5 an internal fault, 6 only with `--strict-axioms`.
Ctrl-C ends the build with status 2 and says so; the modules reported before stay, and the same command goes on from them. The end of the command's process (SIGTERM too) is the end of all its
processes, and the shell then gives the signal's own status, 128 and more. Only a status that comes with the report's last line is this program's answer:
when Gforth itself cannot start, for want of memory say, the status is 1 and there is no such line.

### Several packages

Mathlib is built from eight packages besides Lean's own libraries, each with a folder and options of its own. A list says which:

```sh
bin/leanforth build Mathlib.Order.Lattice --packages packages.json -o DIR --jobs 4 --max-seconds 3600 --max-memory 8000 --free 4000
```

```json
{"format": "leanforth-packages", "version": "0.1", "workspace": ".", "packages": [
  {"roots": ["Init", "Std", "Lean"], "folder": "lean-4.35.0/src/lean", "options": ["linter.coreInternal=true"]},
  {"name": "mathlib", "roots": ["Mathlib"], "folder": ".", "options": ["autoImplicit=false"]}]}
```

| Member | Meaning |
|---|---|
| `roots` | the first parts of the names of the package's modules. One root stands in one package; a module whose root stands in none ends the build before any file's code runs (status 4) |
| `folder` | the folder of its sources. This and `workspace` are meant from the folder of the list when they are relative, wherever you start the build |
| `options` | as after `-D`, for this package's files. `-D` itself is refused beside a list: it would change every package |
| `name` | what Lake calls the package. Lean writes it into the names of private constants, so it must be right for the bytes to be right. Leave it out for Lean's own libraries |
| `workspace` | the folder in which each file's code runs, as Lake does it; the list's own folder when it is left out. Mathlib's style checks open files there by relative names |

The whole list for Mathlib is [mathlib-packages.json](mathlib-packages.json) (schema: `schemas/packages-0.1.schema.json`). Copy it into Mathlib's folder, and make a link `lean-4.35.0` there to the toolchain, or write its path instead. It is written by hand, because a Lake file is a program; a test compares it with the pinned Mathlib's Lake files.

- The report names the list by its SHA-256, the workspace, and each package that was used with its folder and options.
- `DIR` may not lie in the folder of any package, so not in Mathlib's own.
- **A file that Mathlib's checks read is part of what made each module.** They open `Mathlib.lean`: whoever adds a file to Mathlib and to that list has nearly all of it made again.
- **Another `workspace`, another file.** A name that a file's code gives relatively is recorded as one of the workspace. A later run asks for it in *its* workspace, and makes the module again when the file there is another one, or when the run has none (`--source`).
- **A file that the code only asks about** is in the record too, with the answer: whether it is there, whether it is a file, a folder or a link, and a file's length (`asked` in `NAME.json`). A later run asks again, in its own workspace, and one other answer has the module made again. So a check that says nothing because a file is not there is made anew when the file comes.
- What is in no record stands under [Going on](#going-on). The environment is the one that matters here: Mathlib's code asks for `CI` and `TRY_AT_EACH_STEP_TACTIC`: leave both unset.
- All of Mathlib has not been built this way yet; a first part with 146 of its modules was, with earlier code (2026-12-31, at the top of this page). With the code of today the example was run with `--limit 30` only: all 30 are modules of `Init`; none is of Mathlib.

**Files that are used ready-made.** Some sources take in other files, as ProofWidgets does with JavaScript that draws pictures in an editor. They are not made here and no proof rests on them. The report names each one, once: `read besides the sources, used as they are, not made here:`, and the JSON has them as `readBesides`.

### As the Lean that made the release

Lean is built in two steps: an older Lean, the *stage 0*, compiles the source, and what it writes is given out. A stage 0 is a little more lenient: it takes any constant that it knows for the name of a
piece of syntax. In `Lean/Elab/App` that gives other bytes than those that the finished Lean writes from the same text. `build` answers like the finished Lean. With `--as-stage0` Lean's code is told that it is a stage 0,
and writes the bytes that were given out (M 2026-12-31, for that module).

- It is only for the libraries `Init`, `Std` and `Lean`; when a module of another library would be built, status 4.
- The report begins with `AS STAGE 0`, the JSON and each module's record have `"asStage0":true`. A build without the option takes over no module made with it, nor the other way round.
- What the kernel checks is the same. But a file that Lean itself refuses can be accepted, so a syntax's name that LeanForth lost by a fault of its own would pass unseen: compare with a build without the option.

## The seeds made anew

```
bin/leanforth seeds --from DIR --out NEW-DIR
```

makes the three seeds, and the index beside them, from the module files of `Init`, `Std` and `Lean` below `DIR`: those that
come with Lean (its `lib/lean`). From files that `build` wrote: not yet, as it does not make `Std` and `Lean`, and the command needs all three. No program of Lean's own runs. LeanForth elaborates the Lean program `scripts/dump_ir.lean`, which walks over the modules and writes
their code down; it runs on the seeds that are there, so it does not help to get the first ones ([SEED.md](../development/SEED.md)). M 2026-12-31, from the files that come with
Lean: 2 min 58 s and 5.6 GB, on a PC that did other work too; all four files are the known ones, byte for byte.

| Option | |
|---|---|
| `--from DIR` | the folder with `Init.olean`, `Std.olean`, `Lean.olean` and all that they import; the only one that is asked (neither `LEAN_PATH` nor, status 4, `--lean-path`) |
| `--out NEW-DIR` | a folder that does not exist yet; the one that it goes into does. It is filled as `NEW-DIR.new` and then gets its name, so it is there whole or not at all |
| `--seeds DIR`, `--own-seeds DIR` | the seeds to run on, as for `build` |
| `--json` | one line of JSON ([schema](../../schemas/seeds-0.1.schema.json)) |
| `--no-machine-code` | the command runs as Forth |

**What it says:** the SHA-256 of `dump_ir.lean`; how many modules were read and of how many the records (`NAME.json`, [below](#going-on)) say that LeanForth built
these very files, with own seeds or `--as-stage0` told apart, and the first of the others by name; and each file written with its SHA-256 (of the index: that of its header, the first 4,096 bytes) and `known` or `other`. `known`: it is, byte for byte, the one that this
LeanForth is made for. An `other` seed is no error, the status is 0; but a run takes such seeds only by `--own-seeds`, and they get no index.

**Status:** 0 when the files are written; 1 when Lean's code reported an error: a module that is missing, a disk that is full; else as for `build`. Then nothing is left,
but for something that another program put into `NEW-DIR.new`. (Ctrl-C at the very end can come after the last step: `NEW-DIR` is there then, and whole.) A run that was killed leaves `NEW-DIR.new`; the next one names it, and you can delete it.

**What `known` shows, and what not.** Nobody has to believe the word `known`: each run compares the seeds that it uses by their hashes. `other` seeds under `--own-seeds` nobody compares.
`known`, from the files that come with Lean, shows that LeanForth runs the dumper as Lean does. The code in those files was compiled by Lean's makers; it does not show that Lean's compiler is right.
"Built here" is only what the records say. They are ordinary files: whoever can write in `DIR` can write them.

**Take no `DIR` from somebody whom you do not trust.** The initialisers of the modules in it run with your rights, as when Lean imports them.

## What "accepted" means

*A module is accepted when the kernel, in this run, took every constant in it:* safe ones by the full check, over the constants that its imports give;
`unsafe` and `partial` ones by Lean's relaxed check, which proves nothing. The report counts the second kind, and says which axioms, other than
Lean's three, a module declares and how many constants rest on such an axiom.

- Two modules may have one theorem. When the proofs differ, the second one is checked by itself (`second proofs: N`), and its axioms are told with its module.
- `example`s are in no module file. The file's process hands over all that it declared when there is an `example` among it, and a second process, over the
  modules accepted so far, has the kernel check it, as `elab` does: a file whose example is refused is refused. The report gives their number.
- A theorem by `sorry` rests on the axiom `sorryAx`: it is counted with those on another axiom, and again apart (`on sorryAx: N`, `onSorry`).
- The kernel computes with `Nat.add` and the like by their names, as Lean's does. All of a build comes from your sources, so a library that defines a
  `Nat.add` of its own gets the answers of Lean's, there as here ([ADR 0015](../adr/0015-inductive-types.md)).
- An `example` that rests on another axiom than Lean's three is counted: `examples: 2 (on an axiom that is not one of Lean's three: 1)`; the axiom itself is named with the module that declares it.
- When two modules prove one theorem and a file imports only the second, the report gives the axioms of the first one's proof.
- It does not say that the module is what the text means: a file's own code decides what the module holds, as in Lean. For Lean's own library compare the bytes.

A module that is refused is not written, and nothing of it is used; when an earlier run's files of it are still in `DIR` the line says so. What imports it is `not tried`; the rest goes on.

## Going on

Beside a module's files stands `NAME.json`, its record ([schema](../../schemas/leanforth-module-0.1.schema.json)): the SHA-256 of the source, of LeanForth with its seeds, of each
file written, the options, and a sum for each import that changes with anything below it. A later build into the same `DIR` looks at the records first. When all of that is
still so, Lean's code does not run again for the module: its files are read, held against their sums, and **every constant in them is checked by the kernel
as if they were new**. The line of the module then ends with `; its parts are of an earlier run`, and the end says how many there were.

- So after Ctrl-C, a crash or a power cut the same command goes on. (M: all of `Init`, ended by `kill -9` after 329 of 653 modules; the same command made the other 324 in
  11 minutes, with the same report and files as a build in one go. Once more, with nothing to make: 8 minutes, all of it the checks.) A module without a whole record, or with a file that is not the one recorded, is made again.
- After a change in a source, that file is elaborated again, and what imports it only when its module came out different.
- Of a module taken over, the earlier run's word is believed for two things: that these files are what the source gives, and that its examples were
  right. Its messages are not shown again. `--final` believes nothing. Nobody can make a *wrong* constant accepted by changing a record; but someone who can write to `DIR` can put another right module there.
- A module of an earlier run that the kernel refuses stays refused, with that said, until `--final` makes it again.
- Files that Lean code reads while it runs (`include_str`) are in the record too, by the word of the file's own process: their place below the folder of the sources, and the
  SHA-256 taken as they were opened. With another `--source` it is that folder's file which is asked. A file that was changed after it was opened, was not there, was named relatively without a list of
  packages, or whose name leads through `/proc` has no sum, and its module is made again each time. What Lean code asks about a file *without opening it* is recorded and asked again; a question about a name that is relative without a list of packages,
  or that leads through `/proc`, has no usable answer in the record, and its module is made again each time too.
- A module whose code writes, moves or removes a file, saves a module by its path or changes a file's rights is made again each time, whether that went well or not.
- No record knows the environment, the clock, random numbers, the process's number, a file's times or number of links, the length of a folder, nor what another program changes while the file is being compiled, nor `DIR`'s own name, when code has it written in it and `DIR` is moved; after a change of that kind use `--final`.
- **While a file is compiled its code sees only the modules that it imports, directly or not; Lean would also show it others that happen to be built already.** That is so for the question whether a module file is there and for reading one by its path.
- Everything is made again, without a word why, when LeanForth, its seeds or Gforth are others than those of the record, and with `--no-machine-code` after a build without it (or the other way round).
- The counts and axioms in `NAME.json` are for the reader: a later build does not ask them, and tells its own.
- A folder or a file of a module in `DIR` that somebody has replaced by a link is not taken over, nor written through: the module is refused, status 4.
- What a killed build leaves half written, `NAME.olean.N.partial` and `NAME.json.partial`, stays in `DIR`, as do the files of a module that the sources no longer have. No later build reads them; delete them when no build runs.
- One build at a time has a `DIR`: a second one ends at once with status 4. The file `.lock` in it marks it as a build's folder; a folder with other things in it is not touched.

## How far a bad file reaches

Each file is run in a process of its own. It gives its module as bytes to the process that checks, which never runs a file's code, and which writes those
same bytes after the check. While a build runs, a file's code sees in `DIR` the modules accepted before it began and nothing else, from memory. Lean's words for
files write nothing there, by whatever name, and can neither move nor replace a folder that leads to it; a file that tries is refused, status 2. Other
programs are not stopped. So `DIR` is asked before each module and at the end whether it is still the folder that the build made (if not the build stops, status 4), and at the
end each file is compared, by SHA-256, with what was checked: one that differs is named and the status is 4. No module after it is changed by that.

**Outside `DIR` a file's code has your rights, as with Lean.** It can write to the sources, to LeanForth's own `src/` and to the seeds. The build that runs is not
changed by that, as it has them in memory; but the *next* run would load them into the process that checks. (Only the folder of
[kept proofs](ELAB.md) is closed to it.) Build sources that you do not trust as another user or in a container, with LeanForth and the seeds not writable there.
Taking away the right to write does not help when the files are yours: a file's code can give it back (`IO.setAccessRights`). They have to belong to another user, or lie on a read-only mount.

The code in a module that was accepted runs, unchecked, when a later file imports it, as with Lean. It can spoil what a later module *says*, never what the kernel accepts.
The design and what is trusted: [ADR 0025, amendment of 2026-12-30](../adr/0025-library-checked-once.md).
