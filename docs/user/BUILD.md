# bin/leanforth build: Lean's library files made from their sources

`build` makes the module files (`.olean` and four more for each file) of a Lean library from nothing but its source text. Lean's own
elaborator, translated to Forth, reads the sources; LeanForth's kernel checks every constant; then the files are written. No file made by
Lean is read. The files are meant to be Lean's own, byte for byte, and for the part tried so far they are (below).

**What it does today:** the first files of Lean's `Init`, as many as you say with `--limit`. Tried are the first 50 of 653. Nothing else is
promised yet: a whole library, going on after a stop, and Mathlib are the [next slices](../design/OWN_BUILD.md#6-slices).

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

It ends after about a minute (M 2026-12-30: 68 s with four jobs, 75 s with two) with

```text
Init.Prelude: accepted: 2287 constants; passed Lean's relaxed check: 53
  resting on an axiom that is not one of Lean's three: 1; such axioms declared here: sorryAx
Init.Coe: accepted: 158 constants
...
modules: 50; accepted and written: 50; not accepted: 0
```

The four `-D` are those with which Lean's own build makes its library. Without them some files may differ from Lean's.

## The command

`build [options] --source DIR -o NEW-DIR MODULE`

| | |
|---|---|
| `MODULE` | a module's name, as `Init` or `Init.Data.Nat.Basic`: it is built, and first all that it imports |
| `--source DIR` | the folder of the sources: `Init.Core` is `DIR/Init/Core.lean`. Every import must be there |
| `-o NEW-DIR` | the folder for the module files. It must not be there yet, and not lie in the sources |
| `--limit N` | only the first N modules, in the order of the imports |
| `--jobs N` | N files are elaborated side by side (1). The checks are made one after another, in the same order whatever N is |
| `-D NAME=VALUE` | an option of Lean's, for every file |
| `--max-seconds N`, `--max-memory MB`, `--free MB` | limits for each file's process, as in [`elab --all`](ELAB.md#many-files-in-one-run) |
| `--strict-axioms` | status 6 when an accepted constant rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (`Init.Prelude` declares `sorryAx`, so any build of `Init` does) |
| `--json` | one line of JSON for each module and one at the end ([schema](../../schemas/build-0.1.schema.json)) |
| `--no-machine-code` | the checker runs as Forth |

**Status:** 0 when every module was accepted and written; else the worst that happened: 1 refused by Lean or by the kernel, 2 not supported or not tried,
3 a limit reached or no room on the disk, 4 a wrong command line or a file that cannot be read or written, 5 an internal fault, 6 only with `--strict-axioms`.

## What "accepted" means

*A module is accepted when the kernel, in this run, took every constant in it:* safe ones by the full check, over the constants that its imports give;
`unsafe` and `partial` ones by Lean's relaxed check, which proves nothing. The report counts the second kind, and says which axioms, other than
Lean's three, a module declares and how many constants rest on such an axiom.

- Two modules may have one theorem. When the proofs differ, the second one is checked by itself (`second proofs: N`), and its axioms are told with its module.
- `example`s are in no module file. Only the process that ran the file has judged them; the report gives their number *by that process's word*.
- It does not say that the module is what the text means: a file's own code decides what the module holds, as in Lean. For Lean's own library compare the bytes.

A module that is refused is not written, and nothing of it is used. What imports it is `not tried`; the rest goes on.

## How far a bad file reaches

Each file is run in a process of its own. It gives its module as bytes to the process that checks, which never runs a file's code, and which writes those
same bytes after the check. While a build runs, a file's code sees in `NEW-DIR` the modules accepted before it began and nothing else, from memory, and Lean's words for
files write nothing there. So taking a file out of `NEW-DIR`, or changing it, during the build does not change the modules after it. **It does change what lies there:**
nothing compares the files again at the end (a later slice), so keep others out of that folder.

The code in a module that was accepted runs, unchecked, when a later file imports it, as with Lean. It can spoil what a later module *says*, never what the kernel accepts.
The design and what is trusted: [ADR 0025, amendment of 2026-12-30](../adr/0025-library-checked-once.md).
