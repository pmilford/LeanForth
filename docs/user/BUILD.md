# bin/leanforth build: Lean's library files made from their sources

`build` makes the module files (`.olean` and four more for each file) of a Lean library from nothing but its source text. Lean's own
elaborator, translated to Forth, reads the sources; LeanForth's kernel checks every constant; then the files are written. No module file made
by Lean is read. The files are meant to be Lean's own, byte for byte, and for the part tried so far they are (below).

**What it does today:** the first files of Lean's `Init`, as many as you say with `--limit`. Tried are the first 50 of 653. Nothing else is
promised yet: a whole library, going on after a stop, and Mathlib are the [next slices](../design/OWN_BUILD.md#6-slices).
At the end every file written is read again and compared with what was checked. After that nothing watches the folder; to check what lies there
later, in another process and from nothing: `bin/leanforth check --olean MODULE --lean-path NEW-DIR --session`.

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

It ends after about a minute (M 2026-12-30: 68 s with four jobs, 75 s with two) with (the last lines on machine code and on the way of the run left out)

```text
Init.Prelude: accepted: 2287 constants; passed Lean's relaxed check: 53
  resting on an axiom that is not one of Lean's three: 1; such axioms declared here: sorryAx
Init.Coe: accepted: 158 constants
...
asked for: Init, with -D interpreter.prefer_native=false -D pp.rawOnError=true -D internal.parseQuotWithCurrentStage=true -D linter.coreInternal=true
stopped by --limit: Init itself was not built
constants resting on another axiom: 1
modules: 50; accepted and written: 50; not accepted: 0
```

What a file prints, Lean's messages above all, stands before its line, each line of it behind `| `; no line of the report begins so. A script
goes by the status or by `--json`, never by the text.

The four `-D` are those with which Lean's own build makes its library. Without them some files may differ from Lean's.

## The command

`build [options] --source DIR -o NEW-DIR MODULE`

| | |
|---|---|
| `MODULE` | a module's name, as `Init` or `Init.Data.Nat.Basic`: it is built, and first all that it imports |
| `--source DIR` | the folder of the sources: `Init.Core` is `DIR/Init/Core.lean`. Every import must be there |
| `--seeds DIR`, `--own-seeds DIR` | the folder of the seeds, in place of `LEANFORTH_SEEDS`. LeanForth knows the right ones by their hashes: with others nothing is made (status 4), unless `--own-seeds` says that they are yours. The report then begins with `OWN SEEDS`, says `accepted with own seeds`, and the JSON has `"seeds":"own"` and counts under `acceptedWithSeeds` ([ELAB.md](ELAB.md)) |
| `-o NEW-DIR` | the folder for the module files. It must not be there yet, and not lie in the sources. A build that stops later, for a source that is missing, say, leaves it, empty or with what was accepted: delete it before you try again |
| `--limit N` | only the first N modules, in the order of the imports; when `MODULE` itself is not among them the report says so, and the status can still be 0 |
| `--jobs N` | N files are elaborated side by side (1). The checks are made one after another, in the same order whatever N is |
| `-D NAME=VALUE` | an option of Lean's, for every file; the report names them. None changes what the kernel checks, but they can change what a module *says*, and which of Lean's own checks run |
| `--max-seconds N`, `--max-memory MB`, `--free MB` | limits for each file's process, as in [`elab --all`](ELAB.md#many-files-in-one-run). There is none by itself: without `--max-seconds` a file that never ends holds the build for ever |
| `--strict-axioms` | status 6 when an accepted constant rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (`Init.Prelude` declares `sorryAx`, so any build of `Init` does) |
| `--json` | one line of JSON for each module and one at the end ([schema](../../schemas/build-0.1.schema.json)) |
| `--loaders N` | N threads read the module files behind a file's imports at once ([ELAB.md](ELAB.md#reading-the-module-files)) |
| `--no-machine-code` | the checker runs as Forth |

**Status:** 0 when every module was accepted and written; else the worst that happened: 1 refused by Lean or by the kernel, 2 not supported or not tried,
3 a limit reached or no room on the disk, 4 a wrong command line, seeds that LeanForth does not know (`--own-seeds` goes on with them, and its status is 0 when all went well), a file that cannot be read or written, or one that at the end is not what was checked, 5 an internal fault, 6 only with `--strict-axioms`.
Ctrl-C ends the build with status 2 and says so; the modules reported before stay. The end of the command's process (SIGTERM too) is the end of all its
processes, and the shell then gives the signal's own status, 128 and more. Only a status that comes with the report's last line is this program's answer:
when Gforth itself cannot start, for want of memory say, the status is 1 and there is no such line.

## What "accepted" means

*A module is accepted when the kernel, in this run, took every constant in it:* safe ones by the full check, over the constants that its imports give;
`unsafe` and `partial` ones by Lean's relaxed check, which proves nothing. The report counts the second kind, and says which axioms, other than
Lean's three, a module declares and how many constants rest on such an axiom.

- Two modules may have one theorem. When the proofs differ, the second one is checked by itself (`second proofs: N`), and its axioms are told with its module.
- `example`s are in no module file. Only the process that ran the file has judged them; the report gives their number *by that process's word*.
- A theorem by `sorry` rests on the axiom `sorryAx` and is counted with those on another axiom, not apart.
- The kernel computes with `Nat.add` and the like by their names, as Lean's does. All of a build comes from your sources, so a library that defines a
  `Nat.add` of its own gets the answers of Lean's, there as here ([ADR 0015](../adr/0015-inductive-types.md)).
- When two modules prove one theorem and a file imports only the second, the report gives the axioms of the first one's proof.
- It does not say that the module is what the text means: a file's own code decides what the module holds, as in Lean. For Lean's own library compare the bytes.

A module that is refused is not written, and nothing of it is used. What imports it is `not tried`; the rest goes on.

## How far a bad file reaches

Each file is run in a process of its own. It gives its module as bytes to the process that checks, which never runs a file's code, and which writes those
same bytes after the check. While a build runs, a file's code sees in `NEW-DIR` the modules accepted before it began and nothing else, from memory. Lean's words for
files write nothing there, by whatever name, and can neither move nor replace a folder that leads to it; a file that tries is refused, status 2. Other
programs are not stopped. So `NEW-DIR` is asked before each module and at the end whether it is still the folder that the build made (if not the build stops, status 4), and at the
end each file is compared, by SHA-256, with what was checked: one that differs is named and the status is 4. No module after it is changed by that.

**Outside `NEW-DIR` a file's code has your rights, as with Lean.** It can write to the sources, to LeanForth's own `src/` and to the seeds. The build that runs is not
changed by that, as it has them in memory; but the *next* run would load them into the process that checks. (Only the folder of
[kept proofs](ELAB.md) is closed to it.) Build sources that you do not trust as another user or in a container, with LeanForth and the seeds not writable there.

The code in a module that was accepted runs, unchecked, when a later file imports it, as with Lean. It can spoil what a later module *says*, never what the kernel accepts.
The design and what is trusted: [ADR 0025, amendment of 2026-12-30](../adr/0025-library-checked-once.md).
