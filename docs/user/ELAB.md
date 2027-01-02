# bin/leanforth elab: a Lean file, checked by LeanForth's kernel

`elab` reads a Lean file, elaborates it with Lean 4.35.0's own front end (compiled Lean code run as
Forth words, [RUN.md](RUN.md)) and gives every declaration to LeanForth's kernel. Before a declaration
is checked, every imported constant it rests on is checked too, in the same run. Lean's code finds the
proof and is not trusted; LeanForth's kernel decides. **Not supported yet**:
two rare forms of inductive type (the table below); a file with one of these ends with status 2,
in a `prelude` file too; and a file whose own code
starts a process, lists a folder or needs another part of Lean's runtime that LeanForth lacks ([below](#what-a-files-code-can-do)): status 2. A file works only when all its
declarations are accepted (status 0) and none is marked NOT PROVED (which keeps status 0, as in Lean, unless
`--strict-axioms` is given); with one refused, the file as a whole is not checked, whatever the
lines for the others say.

A file whose name ends in `.lf` is LeanForth text, theorems written as Forth words: `elab` reads it by [LF_TEXT.md](LF_TEXT.md), then does all that this
page says, and prints each declaration's statement below its verdict.

**The file's own code runs in the same process as the kernel.** A Lean file can run code while it is elaborated
(`#eval`, macros, `initialize`). Code that sets out to do so can write into this process's memory, LeanForth's kernel
included, and then what `elab` prints means nothing. Pinned Lean has the same weakness. So `elab` guards against
mistakes, in the file, in Lean's code and in ours, not against a file written to deceive it. [`elab --final`](#the-final-run) takes the verdict from another process, which ran none of that code. For a file you do not trust,
build it with Lean in a separate account or container, and check the module file it leaves with
[`bin/leanforth check --olean`](COMMAND_LINE.md), which runs none of the file's code; read the statements and axioms it reports.

## Example

The double of a number is twice the number:

- mathematics: for every natural number n, n + n = 2n;
- Lean, the file `double.lean`:

  ```lean
  def double (n : Nat) : Nat := n + n
  theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega
  ```

- LeanForth's route: Lean's `omega`, running as Forth words, builds a proof term. The 1,433 imported
  constants the term rests on (`Nat`, `Nat.add`, `omega`'s lemmas, ...) are checked one by one, then
  the theorem.

```
$ bin/leanforth elab --no-kept --seeds SEEDS --lean-path "$(lean --print-prefix)/lib/lean" double.lean

---- LeanForth's report ----
double: accepted; axioms: none; uses 28 imported constants, all checked in this run
double_eq: accepted; axioms: propext, Quot.sound; uses 1433 imported constants, all checked in this run
accepted: 2 declarations and 1 more the elaborator made for them; refused: 0
imported constants: 1434 reached and checked in this run; the other 64538 were not reached and not checked
```

A wrong statement (`3 * n`) is not accepted: Lean's messages are printed and the status is 1.

Lean's own messages come first and may hold any text the file asks for. The report is what follows the last
line `---- LeanForth's report ----`, also when the run stops with an `error:` line; a control character in a name is printed escaped there (`\n`), so no name can
start a line of its own. A tool should read `--json`: there the report is what follows the last empty
line.

**A program that reads the result should use the exit status and `--json`,** never search the plain report for a line. A file can print such a line:

```
$ cat looks.lean
#eval IO.println "false_is_true: accepted; axioms: none"
$ bin/leanforth elab looks.lean | grep accepted
false_is_true: accepted; axioms: none
accepted: 0 declarations; refused: 0
$ bin/leanforth elab --json looks.lean
{"caption":"","data":"false_is_true: accepted; axioms: none\n", ... "severity":"information"}

{"format":"leanforth-elab-report","version":"0.1", ... "accepted":0, ... "status":0}
...
```

With `--json` the file's line is a text inside a message of Lean's, before the last empty line; in the report nothing is accepted.

All code of the file has run, and what it printed is written, before the report begins. (With `> OUT` in the shell a file's code can also write further on in `OUT`, text that then stands after the report:
for a file you do not trust use `>> OUT` on an empty file. A process that such code left running could write after the report either way.)

## Usage

- `--seeds DIR`: the folder of `init.seed`, `std.seed` and `lean.seed`
  (`scripts/make-seeds.sh --lean DIR` makes the first ones with pinned Lean, 2 minutes on a free PC, 5 on a busy one; without `--lean`
  LeanForth makes them itself, on those that `LEANFORTH_SEEDS` names; [SEED.md](../development/SEED.md)); without it, the
  environment variable `LEANFORTH_SEEDS`. The same command puts `seeds.index` beside them, with which a small file takes about a
  quarter less time. LeanForth knows the one right index by its SHA-256 and takes no other: without it, or with another one, the
  run says `the seeds are read whole, which takes longer` and why (with `--all --separate` once, not in each file's text), and has the same result as with it;
  `scripts/make-seeds.sh --index DIR` makes it anew. `--final` uses it too since 2026-12-31. Each run compares the seeds with the ones that LeanForth was made for:
  [below](#other-seeds).
- `--own-seeds DIR`: the same for seeds that you made or changed yourself; of several of the two options the last one counts. Not with `--final`.
- `--lean-path DIR`: where imports are found; `A:B` or the option again gives several folders, searched in
  that order, before `LEAN_PATH`. There is no default.
- `-D NAME=VALUE` (or `-DNAME=VALUE`): sets a Lean option, as `lean` has it; several may be given. Lean's own code
  reads them, so its rules hold: a wrong value (`-DautoImplicit=3`) or a missing `=` ends with status 4 and Lean's message, before
  the file is read; a name that
  neither Lean nor an import of the file knows is an error of Lean's in the file (status 1), unless it is
  written `-Dweak.NAME=VALUE`, which then does nothing. `max_memory` and `timeout`, limits of the program `lean`, have no effect.
- `--strict-axioms`: as for `check`, status 6 instead of Lean's 0 when something accepted is NOT PROVED.
- `--trust-imports`: for a file with a `module` header, [believe what its imports hide](#trusting-the-imports). Much faster, and no
  full check: status 6 at best. Not with `--compare`.
- `--final`: [the final run](#the-final-run), for a proof that you think is finished. `--rested-on LIST` with it writes
  down [the files that the run rested on](#what-the-run-rested-on), with their SHA-256.
- `--kept`: with [the proofs of the imports that are kept between runs](#kept-proofs), for the time in which a proof is written.
- `--no-kept`: without them: everything is checked in this run, and nothing is stored. Which of the two a run without a switch is stands under [Kept proofs](#kept-proofs).
- `--jobs N`, only with `--final`, `--kept` or a [list](#many-files-in-one-run): [the imports are checked on N processors](#on-several-processors). Without it: on one.
- `--loaders N`: N threads read the module files behind the file's imports at once ([below](#reading-the-module-files)); `--loaders 0`: one after the other. Without it: four, or as many as `LEANFORTH_LOADERS` says; never more than the machine has processors.
- `--no-machine-code`: everything runs as Forth. Without it `elab`, `convert` and `warm` make [machine code](../design/MACHINE_CODE.md) of LeanForth's own words, the
  checker's among them, in about half a second at the start, and of each of Lean's functions at its first call: 37 to 50 % fewer instructions for five files that import Mathlib ([KERNEL_SPEED.md](../development/KERNEL_SPEED.md), section 23), the same answers.
  - **The checker** runs as machine code too, with `--final` as well, and the report says so in its last lines: `the checker ran as machine code; to check all of it as Forth: --no-machine-code`.
    LeanForth is written in Forth, and that is the text to read. The machine code is made from it by another part of LeanForth, so a fault in that part could make a run accept a
    false proof. The tests of the checker run both ways, whole. For an answer that does not rest on that part at all, run the file again with `--no-machine-code`,
    `elab --final --no-machine-code FILE` for the strictest check there is: slower, and the same report but for the last line and, with `--final`, the number and the SHA-256 of the files it rested on (the generator's own files are among them when it runs).
  - Kept proofs of the two ways are kept apart: a run with `--kept --no-machine-code` does not believe what a run with machine code kept. `--final` believes nothing that was kept.
  - It needs `gforth-fast` 1.0.2 on x86-64. Where this `gforth-fast` is another build, or the system has no room for it, or no word was translated, the report begins with `machine code not used: ...` and all runs as Forth. With another engine named by `GFORTH`, as plain `gforth`, or on another processor nothing is tried: the report only ends with `the checker ran as Forth`.
  - With `--json` the report always says `"machineCode":true` or `false`, and with `true` in `"checkerMachineCode"` whether the checker ran so too, in `"machineCodeWords"` how many of LeanForth's own words have machine code, in `"machineCodeRefused"` how many of Lean's functions could not be made so and ran
    as Forth (as text a line, when there are any; for a list their sum; where one process ran the file's code and another checked it, the count of both); that costs time, not trust.
  - Give the switch to compare the two, or for a fault's full backtrace.
- `--times`: at the end, where the [time](#where-the-time-goes) went.
- `--compare FILE.olean`: whether the file's constants [are those Lean made of it](#the-same-constants-as-leans).
- `-o FILE.olean`: [write the module file](#writing-the-module-file) that other files import, as `lean -o` does.
- `--package NAME`: the package the file belongs to, as Lake tells Lean (`mathlib` for Mathlib's files). It is part of the names in
  the module file, so the bytes are Lean's only with the name that Lake uses.
- `--json`: Lean's messages as `lean --json` prints them, then one JSON object a declaration and a
  last one with the counts and the status (`--times` adds one more). It is there also when the run stops early, whatever
  the reason, and then has `stopped`, why, and `leanErrorsShown` in place of `leanErrors`
  ([schema](../../schemas/elab-report-0.1.schema.json)).
- `-o FILE.lf`: the [LeanForth text](LF_TEXT.md#from-lean-to-leanforth) of the Lean file is written there (a name that ends in `.lf` means a text, any other a module file; both can be asked for in one run). For the texts of a list: [`convert --all LIST -o FOLDER`](LF_TEXT.md#from-lean-to-leanforth). A file that is
  there and that you wrote or changed is kept, status 4; `--write-over` writes over it. A link is refused, unless it leads to a stream (`/dev/null`, a pipe), which is written to as it is.
  Not with `--final`, and with `--kept` only for a list.
- `--all LIST` in place of the file: [many files in one run](#many-files-in-one-run), with options of its own.

## The final run

`bin/leanforth elab --final FILE.lean`, with the options of `elab` but `--trust-imports` and `--times` (status 4), is the safest check that
LeanForth has of a Lean file. Use it when you think that a theorem is proved, and show others its report and not that of another run:

- the file has a run of its own; its first process loads the seeds and reads the file and every module it imports, and runs none of the file's code;
- a copy of that process runs Lean's code on the file and hands over what the file declares;
- another copy, which has run none of the file's code, checks all of that and every imported constant that it rests on, and gives the report;
- nothing is taken on trust;
- `--strict-axioms` is on: a theorem or an ordinary definition (`def`, `instance`, `opaque`) that rests on `sorry`, or on an axiom of your own, gives status 6 and not Lean's 0. [What that leaves out](#sorry-and-status-0).

A proof that interrupts itself is still not seen: the status is 0 and the theorem is missing from the report (Lean issue 17691). So look for your theorem's name in the report.

```
$ bin/leanforth elab --seeds SEEDS --lean-path "$(lean --print-prefix)/lib/lean" --final --rested-on good.list Good.lean

---- LeanForth's report ----
FINAL RUN (--final): each file checked with all that it uses of its imports, in a process that ran no code of the file; nothing taken on trust; the declarations are those that the file's code handed over
good: accepted; axioms: none; uses 37 imported constants, all checked in this run
em2: accepted; axioms: Classical.choice, propext, Quot.sound; uses 126 imported constants, all checked in this run
accepted: 2 declarations; refused: 0
imported constants: 157 reached and checked in this run
rested on 2213 files, and 1306 more that were opened while the file's code ran; SHA-256 of their list: NUMBER (good.list)
Gforth 1.0.2: program HASH, image HASH
(The number says something only when a final run on another machine gives the same one over as many files. Which files were opened while the file's code ran is the word of the process that ran it, and they were read after it. What is said of Gforth is of this machine and not in it.)
```

What it does not do: the first copy ran the file's code, and code made to deceive can keep a declaration or a refusal out of what it hands over (no declaration is accepted that
the kernel refused). So read in the report that your theorem is there, with its axioms. `--compare` with a module file that Lean itself built finds such a gap.
A file that ends its process gets no list of what was accepted before it. Two imported modules that prove one theorem over different axioms end a final run with status 2, as it
does not know which of the two proofs Lean has ([more](#two-proofs-of-one-theorem)); so does an imported module that keeps LeanForth from finding out whether there are two, one whose module files disagree, say. The report gives the reason. Where the system makes no copies of a process (anything but Linux on x86-64) there is no final run: status 2.

**The exit status counts, not the text.** Code in the file can print a text that looks like a report, and with `> OUT` in the shell it can write one behind the real report ([why](#example)); use `>> OUT` on an empty file.
No such text changes the exit status.

**How long it takes.** Over Mathlib (2026-12-27, one process, other work on the machine): a short file whose proofs rest on 13,644 imported constants 193 s, 168 s without `--final`; Mathlib's `Data/Nat/Digits/Defs.lean` (5,196 constants) 135 s, 117 s without. Both need
about 4 GB of memory. The constants are checked again each time, with or without `--final`.
A final run also hands each constant to the kernel in another way, as the text of a Lean export; an ordinary run leaves the text out, which is faster.

**For many files**, `elab --all LIST --final`: each file by a final run of its own, so each checks its imports again. For a whole library that is too slow; `--all` without it checks them once for all files.

### `sorry` and status 0

With `--final` or `--strict-axioms` no file gets status 0 while a theorem or an ordinary definition of it rests on `sorry`. A `sorry` can still stand in a file with status 0, where nothing that was proved rests on it:

- *in the code of a `partial def`:* for Lean's logic such a function is an unknown one of its type, `loop: accepted; axioms: none`; its code is only in the helper `loop._unsafe_rec`, which proves nothing. If the *type*, or the reason why the type has a value at all, rests on `sorry`, the status is 6;
- *in an `unsafe def`:* `u: relaxed (unsafe); proves nothing`. A theorem that uses it is rejected, status 1;
- *in a default `h : 1 = 2 := by sorry` of a structure:* it is only text until a value of the structure is made without giving `h`; that value then rests on `sorry`, status 6.

Seen on 2026-12-28 with a small file of each kind: the constants that LeanForth accepted are those that Lean 4.35.0 made, none with status 0 has `sorryAx` in it, and Lean's `#print axioms` names none for them. For the helper and the `unsafe def` it does name `sorryAx`.

### What the run rested on

A final run computes the SHA-256 of two groups of files:

1. what the check rested on: LeanForth's own source and start scripts, the three seeds (each hashed whole; `seeds.index` is not named, as the number is the same without it, and LeanForth's source has its hash), the Lean file, and the parts `.olean`, `.olean.server` and `.olean.private` of every module;
2. what was opened beside them while the file's code ran: the `.ir` and `.ir.sig` files of the modules, with the code of imported macros and tactics, and each file that the Lean file's own code reads or writes (`include_str "data.txt"`). They do not
   decide whether a proof is right, but what the theorems *say*: with another `data.txt` a definition is another one.

`--rested-on LIST` writes them into `LIST`, a line `HASH  NAME` each as `sha256sum` does, after lines with `#` that hold the versions, the options, the count of the first group, the report and the status; a line with `#` parts the groups. `LIST` is
written over only when it is empty or an earlier such list, never through a link; it is asked before the run, and again when the list is written, so a file that came to that name meanwhile stays (status 4).
What is no file but a stream, `/dev/null`, a terminal or a pipe, is written to as it is, `/dev/stdout` too when it leads to one of these. With the switch or without it the report ends with one SHA-256 over that whole list. A run that stopped early has neither, and leaves `LIST` empty.

**What it is good for.** On another machine, run the final check again: the number and the counts of files must be the same. Then every file of the first group is the same, and of the second every one that is in the list. The number does not depend on where the files are: a name is given below its folder of
`--lean-path`, of the seeds or of LeanForth or of the Lean file. (A file elsewhere that the Lean file's code opens has the name that the code gave.) Or take `LIST` there and let `sha256sum` compare, in each folder in turn:

```
$ (cd "$(lean --print-prefix)/lib/lean" && sha256sum -c --quiet --ignore-missing /path/to/good.list)
```

`--ignore-missing` passes over files that are not in that folder; without `--quiet` it names those it found, so count them.

**What it is not good for.** On the machine of the run it proves nothing: a program that can change a module file or LeanForth itself can also make it print any number. Four more limits:

- *The second group is only what the process that ran the file's code says.* Code made to deceive can leave a name out or add one. Its files are read after the run, so one that was changed in between has its later hash; one that is gone, and a device, has a line with `#` and no hash.
- *Not everything that the file's code sees is a file that it opens:* the time, the environment, whether a file exists. So two runs with the same number can still differ in what a theorem says, if the file's code is written so. Read the statement.
- *Of a module file and the Lean file the hash is of the very bytes that the run used.* Of a seed too. LeanForth's own source is read a second time, before any code of the file runs, as Gforth has read it before.
- *The list has no hash of what the theorems say.* Under a declaration of a [LeanForth text](LF_TEXT.md) the report prints it, in the words of the process that ran the file's code. `--compare` with a module file from Lean compares that.

Gforth's program and its image are named beside the number and are not in it, since they differ from
machine to machine as they were built there; of Gforth the list has the version. Modules that two machines built themselves, and did not download, may differ too; that was not tried.

`make test-elab-final SEED=DIR` runs all of this (`tests/elab/elab_final.py`).

## Other seeds

The seeds are Lean's own code. It reads your file and tells the kernel what each theorem says; the kernel checks the proof of what it is told. One word changed in `init.seed` was enough for `(1 : Nat) ≠ 1` to reach the kernel as `1 = 1`, with a right proof.
So LeanForth's source has the SHA-256 of the three seeds that it was made for, and every run of `elab`, `convert` and `warm` compares the bytes that it uses (2026-12-30, [ADR 0040](../adr/0040-pinned-seeds.md)). With the right seeds nothing is said. With others:

- **`--final` refuses them**: status 4, `error: --final: a final run takes only the seeds that this LeanForth was made for, and DIR/init.seed is another file`.
- **Every other run goes on and says so.** Its report begins with `OTHER SEEDS`, and no line says a bare `accepted`:

```
---- LeanForth's report ----
OTHER SEEDS: the files with Lean's code, which reads the file, are not those that this LeanForth was made for (scripts/make-seeds.sh --lean makes them; --own-seeds DIR says that they are your own): what is accepted below may be another statement than the one in the file
t: accepted with other seeds; axioms: none; uses 13 imported constants, all checked in this run
accepted with other seeds: 1 declarations; refused: 0
```

- **With `--own-seeds DIR`** it says `OWN SEEDS` and `accepted with own seeds`. That is for whoever works on another version of Lean or on the script that makes the seeds. `--final` is refused with this option, whatever the seeds are.
- **With `--json`** each report has `"seeds"`: `"known"`, `"own"`, `"other"`, or `"not read"` when the run stopped before all were compared. With own or other seeds a declaration's `"verdict"` has the words above and its `"proved"` is false; in the last object `"accepted"` is 0 and `"acceptedWithSeeds"` has the count. `warm` answers `accepted-own-seeds` or `accepted-other-seeds`, never `accepted`.

**The exit status** is 6 at best with other seeds, as with `--trust-imports`, and `-o FILE.olean` then writes nothing and says why (a `.lf` file is written). With `--own-seeds` it is that of the same run with the right seeds, 0 when all is accepted, and `-o` writes.
If you see `OTHER SEEDS` and did not change them, make them again with `scripts/make-seeds.sh --lean`, in a new folder. (Without `--lean` LeanForth would make them, and it refuses to on seeds that it does not know.)

The comparison takes about 0.2 s, 3 s where Linux's own hash is missing. What it does not protect against:

- a LeanForth that was changed itself: whoever can write its source can write other hashes into it;
- changed module files (`.olean`): the kernel checks what they declare, but their notations and macros can change what a text means (`--rested-on` lists their hashes);
- [the file's own code](#what-a-files-code-can-do), which can change what its own text means;
- a `.lf` or `.olean` file written in a run with other seeds: the file itself does not say so, only the run's report does.

`make test-elab-seeds SEED=DIR` runs all of this (`tests/elab/elab_seeds.py`).

## Kept proofs

`bin/leanforth elab --kept FILE.lean` is for the time in which you write a proof and run its file again and again. The proof of an imported theorem is checked once and remembered; the next run gives the kernel its *statement* and does not check its proof again.
Everything else is checked in every run: your own declarations, and the definitions, statements and axioms of the imports.

```
$ bin/leanforth elab --kept --seeds SEEDS --lean-path "$(lean --print-prefix)/lib/lean" Good.lean     (the second run)

---- LeanForth's report ----
good: accepted; axioms: none; uses 37 imported constants, all checked in this run
em2: accepted; axioms: propext, Classical.choice, Quot.sound; uses 8 imported constants, 7 checked in this run, 1 proofs kept from earlier checks
accepted: 2 declarations; refused: 0
imported constants: 49 reached; 48 checked in this run; of 1 theorems the statement was checked now and the proof in earlier checks, 2027-01-03 (UTC)
development run: 1 kept proofs were believed. For the final check: elab --final FILE
the checked proofs are kept for the next run in /home/you/.cache/leanforth/kept-0123456789ab.bin
```

**After a new Gforth** the kept proofs start again: a run of Gforth 1.0.2 does not believe what one of 1.0.0 kept. It has a file of its own, checks all proofs once more and keeps them; so the first `--kept` run for a file takes as long as its very first one did, and the next is quick again. The older file stays where it is; nothing uses it any more, as Gforth 1.0.0 is no longer supported. (A file that you named yourself, with `LEANFORTH_KEPT`, is said not to be used and then written anew.) In a final run the number of the list differs too, as the list has Gforth's version.

When you think that your theorem is proved, use [`--final`](#the-final-run): it believes nothing that an earlier run found.

**Without a switch, `elab` is the run with `--no-kept`.** Say the switch by name where it matters which of the two it is, in a script above all.

**The three ways.**

| Command | reads and writes kept proofs | who gives the verdict |
|---|---|---|
| `elab --kept FILE`, `elab --kept --all LIST` | yes | a process that ran none of the file's code |
| `elab --no-kept FILE` | no | the process that ran the file's code (in a list, one that did not) |
| `elab --final FILE` | no | a process that ran none of the file's code, with everything checked anew |

`--kept` is refused beside `--trust-imports`, `--times` and `--separate`, for `convert`, for one file with `-o FILE.lf`, and where the system makes no copies of a process; there a run without a switch is always one with `--no-kept`.

**How long it takes.** Over Mathlib (2026-12-27, other work on the machine), processor seconds:

| File | imported constants it rests on | first run with `--kept` | next runs | `--final` |
|---|---|---|---|---|
| `Mathlib/Data/Nat/Digits/Defs.lean` | 5,196 | 98 | 33 | 100 |
| two small theorems over `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` | 13,644 | 139 | 47 | 176 |
| `Mathlib/FieldTheory/SeparableClosure.lean` | 27,409 | 644 | 163 | 645 |

As with `--final`, a process that ran none of the file's code gives the verdicts; so of a file whose code ends the process (`IO.Process.exit`) nothing is reported, not even what came before.

What is left of the next runs is the file's own work: Lean's elaborator on the file, reading the modules, and the check of the file's own declarations.

By the clock (2026-12-28, gforth-fast 1.0.0, middle of three runs, one for `--final`; other work on the machine, load 6 to 10), seconds, before and after the file's own code began beside the preparations ([ADR 0029](../adr/0029-kept-results.md), *A shorter wait*):

| File | `--no-kept` | first run with `--kept` | next runs | `--final` |
|---|---|---|---|---|
| a small theorem over `Mathlib.Tactic.Linarith` | 18 | 29, now 21 | 21, now 14 | 37, now 29 |
| a small theorem over all of `Mathlib` | 44 | 76, now 54 | 70, now 39 | 94, now 63 |
| `Mathlib/CategoryTheory/Core.lean` | 21 | 28, now 19 | 28, now 20 | 32, now 25 |
| `Mathlib/Algebra/Order/BigOperators/Group/List.lean` | 15 | 21, now 16 | 21, now 15 | 23, now 18 |
| `Mathlib/Analysis/Convex/Radon.lean` | 83 | 87, now 80 | 32, now 21 | 108, now 95 |

The first run costs more than `--no-kept` where the imports are many: every module file is read and hashed by the process that gives the verdict, then Lean's own import reads them in the other process, and two modules' proofs of one theorem are compared. A file that rests on few imported proofs gains little from the next run: there is little to keep.

**What you can rely on.** A proof is remembered under a SHA-256 of the very module file that has it, together with those of all modules that it imports, directly or not, and only when LeanForth's kernel accepted it and all that it rests on, with nothing from
outside these files. So if one byte of any of them changes, the proof is checked again; and each declaration has the same verdict and the same axioms with `--kept` as with `--final`. `uses` counts fewer constants, since what only a kept proof needs is not looked at. Then the status is 0
although not everything was checked *in this run*: such a status can rest on proofs that were checked days ago. The report says how many proofs were believed, and from which days (UTC, so in the evening it can be tomorrow's); with `--json` it is `importedKept`.

**Which way counts.** `--kept` is the quick way, `--final` is the one that counts:

- `elab --kept FILE` for your own work, and for files whose authors you trust;
- `elab --final FILE` for everything else, and always before you show a result to others. It never reads the kept proofs, so nothing that is wrong with them touches it.

The reason: the file with the kept proofs is an ordinary file of yours, and a run believes what stands in it. **One forged entry there is enough for a run with `--kept` to call a false theorem accepted, with status 0**, in every later such run, until you delete that file or until LeanForth or the modules change.
No check inside the file could tell, since whoever can write it can make the check fit.

The code of the Lean files that you run cannot write it: `IO.FS.writeFile`, `Handle.mk`, `rename`, `removeFile`, `setAccessRights` and the writer of module files refuse the file, an unfinished one beside it, everything in the folder `leanforth` of your cache, and the folders and links that lead there, by whatever path or link they are named.
The code then gets Lean's own error for a file that one may not write (`permission denied (error code: 13)`), the report has the line below (`a change to the kept proofs or in the folder that this run writes to` in a run over a list with `-o`), and the status is 2. So it is in every way of `elab`, with `--kept`, `--no-kept` and `--final`.

```
a change to the kept proofs: refused: no code of a file may write, rename or remove them; the run may differ from Lean's
```

**What that does not stop:** any program that runs with your rights, and anybody who can write your files. A file's code cannot start a program in LeanForth, but it can write your other files: your shell's start file, a script of yours, LeanForth's own source. What you start later from there can write the kept proofs too.
Nor does it stop the same Lean file when Lean itself, an editor or `lake` runs it: there its code can start programs and write everything. After you ran a file that you do not trust in any of these ways, believe `--final` only, and delete the file with the kept proofs.

**When kept proofs are not used.** Then the run checks everything, as one with `--no-kept`, and says why in one line, `kept proofs not used: ...` (for a list `kept proofs of earlier runs not used: ...`, as its files can use what the same run checked before them; `keptNotUsed` with `--json`):

- there is a file, but it is damaged, or another version of LeanForth or other seeds wrote it (each change of LeanForth's source or of the seeds forgets all kept proofs);
- LeanForth's own source was changed while the run was starting;
- the file belongs to another user, or others can write it; or it cannot be read, for want of memory, say;
- the imports have two different constants of one name, or your file declares a name that a module it reaches has too, or its code changes constants without the kernel;
- your file uses a theorem that two modules prove in two ways, and one of these proofs is not accepted;
- the kernel needed the inside of a kept proof, which is rare. It is then given the proof and asked again, up to three times (`kept proofs that the kernel asked for, checked again: N`), and after that everything is checked.

**Where they are.** In the file that the environment variable `LEANFORTH_KEPT` names, or else in `leanforth/kept-HASH.bin` below `XDG_CACHE_HOME` or `~/.cache`. It takes 4 bytes for each constant of a module in which a proof was kept, and
at most 64 MB; delete it whenever you like. Only you can read and write it. When it cannot be written (a full disk, say) the report says so (`no checked proof is kept: ...`), and the verdict stays.
If there is something else under that name (a mistyped `LEANFORTH_KEPT=Good.lean`), it is never written over. The same holds for a symbolic link, wherever it leads (name the file itself), for the name of another file of the same run (the Lean file, a file of `--results`, `--compare` or `-o`), by any path, and for a name that goes up by `..` from a folder that is not there yet.
With `--kept` by name the run then ends at once with status 4 and names the file. A run that keeps proofs without having been told to goes on without them, with the verdicts and the status that it has then, and the report says `no checked proof is kept: there is another file 'NAME'`. If another file comes to that name while the run goes on, it stays too, and the report says that nothing was kept. An empty file is taken as one that may be written (the report calls it damaged). A run that is killed while it writes can leave an unfinished file beside it (`NAME.partial`, or `NAME.1.partial` and so on when that name is taken), which you may delete. Two runs at the same time do not disturb each other; at worst some proofs of one of them are checked again later.
Where the system makes no copies of a process (anything but Linux on x86-64) `--kept` gives status 2, and a run without a switch keeps nothing.

**What differs from a run with `--no-kept`,** beside the time.
- *A wrong import.* When a module holds a theorem that LeanForth's kernel refuses, the declarations of your file that rest on it are refused, one by one, and the others count as accepted. With `--no-kept` it is an error of Lean's at the line that uses it, and then no declaration of the file counts. The status is 1 both times.
- *Some files are run twice.* This way cannot answer when two modules that the file imports prove one theorem over different axioms, or when the check of all imports together ended in a fault. The file is then run again as with `--no-kept`, by itself, so **the file's code runs a second time**: what it writes or prints to a file is there twice. The report and the status are the second run's, so there the verdict comes from the process that ran the file's code. Standard error says why before the second run, and the last line of the report again:
  `checked twice, and the file's code ran twice: REASON; ...` (with `--json` `"checkedAgain"` in the line `leanforth-elab-kept`). A fault later, in the check of the file's own declarations, is not run again: status 5.
- *A file whose code ends the process* has no lines for what was accepted before it, as said above. The status is 2 both times.
- *A run that ends early can have run a part of the file's code.* The file's code begins as soon as the module files are in memory, while LeanForth still makes its index of them (so with `--final` and `--all` too). When that fails (no memory left, say), the run ends with an error and without a verdict, and what the code wrote until then is there.
- The report does not say how many imported constants were not reached.

**A list of files.** `elab --kept --all LIST [--jobs N]` keeps proofs for all files of the list and for all later runs, of lists and of single files:

- What was kept by earlier runs is read once, before the code of any file of the list runs. So nothing that a file's code writes into the store is believed by another file *of this list*.
- A proof that was checked for one file of the list is believed for the next ones. That is why the report says `kept from earlier checks`: the check can have been made a minute ago in the same run.
- Only the list's own process writes the store; the processes that check the files (`--jobs`) hand their results to it. It writes about once a minute while the list runs, between two files, and at the end. A list that you stop (Ctrl-C), or that is killed, loses at most what was checked since
  the last time; run it again and it goes on from there. (`--results F` shows which files were done.)
- Two lists at the same time: each joins its proofs with those that the store has when it writes. If both write at the same moment, one's proofs can be missing from the store until its next write, and only the proofs of a last write can be lost; they are then checked again some day.
- The end of the report says how many theorems the library took by their statement, for how many files proofs were believed (`"libraryKept"`, `"filesOverKept"` with `--json`), where the store is, and, if none was used or written, why.
- **How much it saves.** Less than for one file, since a list checks each imported constant once for all its files anyway, and that part alone becomes shorter. The 47 files of `Mathlib/Logic` (2026-12-27, one at a time, other work on the machine): 654 s the first time, 460 s the second, 554 s without `--kept` (less beside it then); of processor time 611, 398 and 585 s. The rest is the files' own work.
- A file that this way cannot answer (two proofs of one theorem over different axioms, a fault in the check of the library) is checked by a process of its own, which believes nothing kept.
  Such a file with two proofs can have status 0 there, with Lean's own answer for its axioms, while `--final` ends with status 2 for it, alone and in a list ("two modules that it imports prove one theorem over different axioms"): the final run does not choose between two proofs. That is no refusal of the theorem; import one of the two modules, or make the proofs agree.
- `-o DIR` goes with it, as `-o FILE.olean` goes with `--kept` for one file: the module files are byte for byte those of a run without `--kept`, and are written under the same conditions. For files that others will rely on, write them in the final run.
- `--separate` does not go with `--kept` (status 4): there each file has a process that shares nothing with the others.

`make test-elab-kept SEED=DIR` runs all of this (`tests/elab/elab_kept.py`).

For trying a proof many times, [`bin/leanforth warm`](WARM.md) gives the same answers and loads the imports once.

## On several processors

```text
bin/leanforth elab --final --jobs 4 FILE.lean
bin/leanforth elab --kept --jobs 4 FILE.lean
```

Most of the time of a short file goes into checking the theorems that it imports. With `--jobs N` up to N copies of the process that gives the verdict check them, 400 constants each, while that process goes on finding and writing the next ones.
It enters what the copies found in the old order, so the report is the same for every N: the same verdicts, axioms, counts and words, and with `--kept` the same file of kept proofs. (`make test-elab-parallel` compares the reports of small files for N = 1, 2 and 4.)

Measured on 2026-12-28 on a machine with 10 processors and other work on it (load 7 to 10), one run each, seconds by the clock of the whole run. The reports of each row were the same byte for byte:

| File | run | `--jobs 1` | `--jobs 2` | `--jobs 4` |
|---|---|---|---|---|
| two small theorems over `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` (13,644 imported constants) | `--final` | 119 | 80 | 63 |
| the same | `--kept`, first run | 124 | 80 | 69 |
| the same | `--kept`, next runs | 44 | 44 | 46 |
| a small file with fewer imported constants | `--final` | 40 | 35 | 32 |

Once the proofs are kept, more processors bring nothing: few imports are left to check. The instructions grow by 4 % with two copies and by 6 % with four.

- **What a verdict then rests on.** That a copy of our own process says rightly what its kernel accepted. That process asks again that everything a theorem rests on is accepted, and forms the list of axioms itself. A copy that dies, is stopped, passes 10 minutes or 4 GB of memory of its own, or whose message is not whole, never counts as a yes: its constants are checked by the first process.
- **A wrong import** is found and named as without `--jobs`. It takes longer, as the search for what the file needs is then made once more on one processor.
- `N` counts the copies. The process that writes the constants works beside them, so `--jobs 1` is the way without copies, and `--jobs 4` keeps up to five processors busy.
- Only with `--final`, `--kept` or a list, else status 4: in a run without them the process that ran the file's code checks the imports, and it makes no copies. (`--final --no-kept --jobs 2` runs: a final run keeps no proofs anyway.) Nor with `--trust-imports` or `--times`. In a [list](#many-files-in-one-run) `--jobs N` is how many files are checked at once; the imports of the whole list are checked by one process.

## What each kind of line gives (2026-12-21)

| Line | Result |
|---|---|
| `theorem`, `def`, `abbrev`, `opaque`, `example`, `instance` | checked: accepted, or `rejected` with the rule broken |
| `axiom`, and anything that uses one or `sorry` | `accepted; NOT PROVED: depends on ...`, then `; also on ...` with the allowed axioms (`propext`, `Classical.choice`, `Quot.sound`) it rests on as well; status 0 as Lean and `check`, 6 with `--strict-axioms` |
| `inductive`, `structure`, `class`, a `mutual` block of inductive types, `deriving DecidableEq` | checked: the types, constructors and recursors together, then each definition and theorem Lean makes about them, one line each |
| `notation`, `macro`, `elab` | run as Lean code, compiled when it is first used; what they produce is checked |
| `native_decide` | `accepted; NOT PROVED`: it rests on an axiom Lean adds (`t._native.native_decide.ax_1`) |
| a recursive `def`, structural or well-founded, alone or in a `mutual` block | checked: accepted, like any `def`. Lean also adds a helper for its compiler (`f._unsafe_rec`), which only passes the relaxed check below and is counted, not listed |
| `partial def f` | `f: accepted`: for Lean's logic `f` is an unknown function of its type (`opaque`), so no theorem can use what it computes; its code is a helper as above |
| `unsafe def`, `unsafe axiom` | `relaxed (unsafe); proves nothing`: checked by Lean's looser rules for such declarations, under which even `unsafe def bad : False := bad` passes. Never `accepted`; the status stays 0, as in Lean. It proves nothing, so what it rests on is not listed: neither an axiom nor a `sorry` behind it is named. A theorem or `def` that uses one is `rejected`, status 1, as by Lean |
| `unsafe inductive`, `unsafe structure` | the type, its constructors and recursors, and what Lean makes about them: `relaxed (unsafe); proves nothing`, as above. All of Lean's rules are checked but strict positivity, so `unsafe inductive Loop | mk (f : Loop → Nat)` passes, as in Lean |
| `init_quot`, in a `prelude` file that declares `Eq` as Lean does | `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`: `accepted`, each checked by the kernel. Without the right `Eq`, or with one of the four names taken: Lean's error, status 1. Over an `Eq` that is `unsafe`: not supported, status 2 (Lean accepts it), here and in a file that imports this one and uses the quotient |
| `#exit` | ends the reading, as in Lean: what stands behind it is not read, and neither the counts nor the status say so. In a `.lf` file it is an error ([LF_TEXT.md](LF_TEXT.md)) |
| `#eval` | runs, and prints what Lean prints, as long as its code needs nothing that LeanForth's runtime lacks ([below](#what-a-files-code-can-do)). Lean makes an `unsafe` helper for it and drops it again, so the report does not name it; what `#eval` prints proves nothing. One that runs in `CoreM` costs minutes: with `import Lean.AddDecl`, `#eval show Lean.CoreM Unit from pure ()` took 180 CPU seconds and the file without it 12, since the 5,872 imported constants the helper reaches are checked |
| an `unsafe` declaration that uses an imported `unsafe` or `partial` constant (`unsafeCast`, `lcProof`) | `relaxed (unsafe); proves nothing`, as above. The imported constant is checked too, by the same looser rules, and the line of the imported constants says how many are such (`importedRelaxed` in JSON). A theorem or any other safe declaration that uses one is refused, as Lean refuses it |
| an inductive type that LeanForth does not support (the next rows) | Lean's code then puts an axiom in the place of what LeanForth did not check, so further lines `not supported yet` can follow: for that axiom (`Lean's stand-in for a declaration that LeanForth has not checked`) and for a declaration that does not fit it (`it uses 'X', which LeanForth has not checked`; one that is wrong whatever `X` is still says `rejected`, status 1). Each such line counts in `refused: N`. **Known limit:** a declaration that names only one that does fit it, and is refused because of the axiom further down, still says `rejected`, status 1 |
| an inductive type with `@&` where Lean's kernel reads the type as written, or whose header or field shows its form only after a recursor, `match` or projection is reduced | not supported yet, status 2; Lean accepts it |
| any of these inductive types in a `prelude` file | the same refusal, status 2; Lean's code goes on and adds declarations about the missing type, which are not supported either: `it uses 'T', which LeanForth has not checked`, or, of the axioms Lean puts in the place of the type, its constructors and its recursor, `Lean's stand-in for a declaration that LeanForth has not checked` |
| a file with a `module` header, as all of Mathlib's | the same as above, each declaration checked twice ([below](#files-with-a-module-header)) |

A declaration is `accepted` only when LeanForth's kernel accepted it in this run, over constants it
accepted in this run, and only when each of these is what the finished file has under that name and, in a file with a `module`
header, what it [shows to the files that import it](#what-other-modules-see-of-the-file). A false theorem in an
imported module is found when a proof or definition of the file needs it
(`not checked: it uses the imported 'bad', which LeanForth's kernel rejected`), where Lean trusts the
import. Imported constants no declaration reaches are not checked, and the last line says how many.
Constants that Lean code put into the environment without the kernel are listed and give status 2, also one that stands
beside an import of its name.

Lean code of a file can also have a theorem checked while `Claim` means one thing, and then put it beside a `Claim` that means
another. Pinned Lean accepts such a file, `theorem no : False` with it. LeanForth does not, with status 2 (the constants that a
string literal stands for, `String.ofList` and `Char.ofNat`, count as used):

- `it uses 'Claim', which was another constant when it was elaborated`, also when only something that it uses does;
- `it uses 'Claim', which is not what its module holds`: Lean code gave an import another value (or added one that no module has).
  The file agrees with itself, but whoever imports it gets the module's constant;
- `it uses 'Claim', which is not in the finished file`. Not said of an `example`, which is in no finished file: one over a constant
  that the file added for it alone is checked over that constant.

Lean code of a file can also change what the file imports: the list that Lean writes into its module file, or what the imported modules hold
in memory. The theorems then mean something else to whoever imports the file. Pinned Lean accepts that; LeanForth accepts nothing of it, status 2, `the file's code changed or reloaded what the
file imports: nothing of it counts`, with or without the word `module`, and tells only what it refused. (Status 1 when a declaration is also refused as wrong; the report then need not name the list.) Code may import modules for its own use, as long as
the file goes on in the environment that Lean made for its text; one that goes on in an environment read again is refused too, though its imports are the same.
Code that writes into the memory of the process gets round this, and so may an import whose own code runs while it is read (`initialize`). Two more ways need no
such means, and `elab` gives status 0 for both: code that acts otherwise in LeanForth than in Lean (it can ask which program runs it) and changes the list only when Lean
builds the file; and code that replaces an import's file on disk during the run, after it was read. Use
[`check --olean`](COMMAND_LINE.md) on the module file for a file you do not trust: it runs none of the file's code.

When a constant of the file is no longer among those that Lean would write into its module file, nothing is judged: status 5,
`the file's final environment is not one this command can check`.

Lean code of a file can also make a second environment for itself (`importModules`) and add declarations there. An imported
constant that both environments have is checked once, if both have the same one. LeanForth's kernel keeps one imported constant a
name, so these are not supported, status 2; the messages say nothing against the constant:

- `it uses the imported 'Claim': LeanForth has checked another constant of that name, of another environment that the file's
  code used`;
- `LeanForth has checked the constant 'Claim' of another environment that the file's code used, and the file has another`: the
  file declares a name that the second environment imports. Nothing after that is accepted;
- `LeanForth's kernel used the constant 'M.q' of another environment that the file's code used, and this one lacks it, or has another` (files with a
  `module` header): an import hides `q` from the file, or shows it without its body; the second environment has it, or its body, and the kernel met it again in a
  declaration of the file. Lean's kernel would not find it there, so LeanForth's answer does not count. A question to the kernel is refused for the same reason.
  So a file that Lean accepts can get status 2 here: one whose code expects Lean's error at that place, for example. Or status 1, when the kernel met `q` in the file's own environment first
  and then again in the second one, which has it: `rejected: LeanForth's kernel refused it (rejected: unknown constant)` is then not true of the declaration (plan row 9.4.9zzn).

In a file with a `module` header a declaration that was checked over a second environment's constant is not supported, even when the
file imports an equal one: `it uses 'Claim', which was not this file's import when it was elaborated`.

### Files with a module header

A file that starts with `module` sees its imports without their proofs and without the definitions they keep to
themselves: to Lean's code there, an imported theorem looks like an axiom. `elab` therefore checks such a file twice.
While Lean's code runs, the kernel answers over what the file sees. When Lean is done, every declaration of the
finished file, and every `example`, is checked again in a new session over the real constants, read from the private
part of the module files (`.olean.private`). **`accepted` comes from the second check alone**, and so do the axioms and
the counts. A declaration that the first check refused is listed as refused.
The last line then says how many of the imported constants checked are hidden from the file.

- Run the file from its package's folder and name it by its path below it (`Mathlib/Order/Nat.lean`): the names
  of its private declarations hold its module's name. A path elsewhere is refused, status 4. Symbolic links are not followed:
  a linked file is taken under the link's name, not its own.
- Give the options the package builds with. For Mathlib: `-D autoImplicit=false -D maxSynthPendingDepth=3`.
- `the exported and the private part of 'x' (module M) differ`, `the private part of its module M lacks x`: the module's
  files are not of one build. Status 4; build it again. Lean does not compare them. Files that two real builds made are mostly
  refused earlier, when they are read: Lean's own message, `error: ... malformed region`, and status 1. The cure is the same.
- `two constants named 'x', in this file and in M`: the file cannot see that an import has the name already. Two equal
  theorems are taken as one, as Lean does ([which proof counts](#two-proofs-of-one-theorem)). Two others give status 2 when a proof or definition of the file needs the
  import's, and also when nothing does (then not with `--trust-imports`, which does not look for it). Lean accepts both until something imports the two.
- `it uses the imported 'v': two constants named 'A', in M and N`: two modules behind the file's imports have different constants of one
  name, and the file reaches one. Often it sees only one of them, or none, and the body of `v` can mean either. (`in this file and in M`: the file has an `unsafe` one of its own.) Status 2, in every way to run `elab` that checks the imports. `--trust-imports`
  meets it only in what it reads, statements and definitions (it can name `A` in place of `v`), and not in the hidden proof of an import, which it believes: then the status is 6, on trust; a file that uses `A` itself gets it also when no import needs the other. Lean looks only at the one it has read, and can so prove
  `False` ([BEYOND_LEAN.md](../project/BEYOND_LEAN.md), BI-28).
- `it uses the imported 'v': ` and then why a module could not be read: LeanForth reads the modules that Lean left out too. Status 2 for each declaration that needs an import.
- `it uses the imported 'x', which LeanForth's kernel rejected; it is of the module M, and Lean does not check imports`: the import is wrong, not the
  file's own text, and pinned Lean takes the file without a word. Status 1, from the second check, which has all that the imports hide. So also for a wrong inductive type and for a constant that names itself.
- `it uses the imported 'x', which LeanForth cannot check without the hidden parts of the imports`: during the first
  check an imported constant could not be checked without a definition it hides. A limit of LeanForth's, status 2;
  it says nothing against the import. It is rare without `--trust-imports`: the first check takes every import as Lean does, without a verdict, and a constant that the file does not see
  is a name there, so only an inductive type of which the file does not see a part gets it (the second recursor of a nested type). With `--trust-imports` no second check follows, and any
  import that needs what is hidden gets it (17 files of Mathlib about Witt vectors and perfectoid rings).
- `it uses the imported 'x', which LeanForth's kernel refused as malformed`, or `it uses the imported 'x': malformed ...`: the import is not well formed (a variable without a binder, a type without its
  own list of types). No Lean makes such a module; Lean code can. Status 4. (With `--trust-imports` status 2 where the check meets it, as above, and 6, accepted on trust, where it is in a hidden proof, which that switch does not look at.)
- `it holds a term of its own, which LeanForth's kernel refused as malformed`: the same, met in the declaration itself, as when Lean code put a piece of a malformed import into it. Status 4.
- `it uses the imported 'x': the constant 'y' is unsafe or partial, and a safe constant uses it`: the import is wrong. Lean's
  kernel never passes such a module, though Lean reads one without a word. Status 4, in either check and with `--trust-imports` too. (Lean code of the file that puts
  an unsafe constant of that name into its environment behind the kernel's back can get a right import blamed so. The file is then refused, never accepted.)
- `it uses 'x', which was another constant when it was elaborated` (above): Lean code of the file added a constant `x`, or
  took another environment, for that declaration only. In the finished file the name is missing or means something
  else, so the declaration is not the one that was proved. Status 2.
- `its imports were read without their hidden parts, in a file without the header`: Lean code of the file made an
  environment of its own with that view (`importModules` with `level := .exported`). LeanForth checks nothing over it,
  as an imported theorem would count as an axiom. Status 2.

### Trusting the imports

`elab --trust-imports FILE.lean` leaves the second check out ([ADR 0026](../adr/0026-trusting-the-imports-of-a-module-file.md)). It is for one file at a
time: to see quickly whether it runs and what stops it.

**The risk first.** An import can hide a wrong proof, or a `sorry`. Then every theorem that uses it can be wrong, even one that says `False`, and this
run does not notice. A `sorry` in another file of your own project is the likely case. Nor is it a way to judge a file that you do not trust: Lean code that the
file runs cannot add an import or a made-up proof to what is believed (such a run ends with status 2), but code that writes into memory could. So the report never says `accepted` alone, the
status is never 0, and the result counts nowhere as a check. To know, run the file again without the switch.

What is still checked, by the same kernel: every declaration and `example` of the file; every imported definition they reach whose body
the file sees; that the finished file says what was checked, and that [its public part](#what-other-modules-see-of-the-file) does. What is believed: the proof of every
imported theorem, and every definition that a module keeps to itself. A theorem that its module shows with another statement than it proved is an axiom here: NOT PROVED. That the bodies that the
file sees are the module's own is not asked.

With `A.lean` in the same folder, compiled by Lean,

```lean
module
public section
def hid : Nat := 3
theorem hidT : hid = 3 := by rfl
```

and the file `T.lean`,

```lean
module
import A
theorem t : hid = 3 := hidT
```

the report is

```
---- LeanForth's report ----
TRUSTED IMPORTS (--trust-imports): what the imports hide was not checked; this is not a full check
t: accepted on trust; axioms seen: none; uses 14 imported constants, 2 of them believed, not checked
accepted on trust: 1 declarations; refused: 0
imported constants: 18 reached; 16 checked as the file sees them, 2 believed, not checked
```

- `axioms seen`: the axioms that the file sees. Those that a hidden proof rests on are not known. A `sorry` or an axiom of the file, or one it
  sees in an import, is NOT PROVED as ever: `accepted on trust; NOT PROVED: depends on ...`.
- `believed, not checked`: the imported constants of which only the statement was used. An `unsafe` or `partial` one whose body is hidden is not among them, though its body was not checked either: it is counted with those `checked as the file sees them`, as an unsafe axiom, and no accepted declaration rests on it.
- The status is 6 where a full check could give 0, and also where only the hidden parts show what is wrong (1, 2 or 4 there). A file whose code gave an import's constant another value can have
  2 here and 4 there. A wrong theorem of the file is 1, and what is not supported, or a changed list of imports, 2, as without the switch.
- Where Lean's kernel stops with `unknown constant` at a constant that an import hides, the full check gives status 1 as Lean does, but this run knows the
  constant's statement and goes on: status 6, `accepted on trust` (cases `hidden-name-projected`, `hidden-name-asked` and `hidden-name-answered` of
  `tests/elab/modules.txt`). So it can also give another answer than Lean to code of the file that asks the kernel (`isDefEq`, `whnf`).
- An imported definition that only the hidden parts make right is `not supported yet`, status 2, though the full check can give 0: nothing that the kernel refused is believed. `Mathlib/RingTheory/WittVector/Isocrystal.lean` is such a file: run it without the switch.
- A theorem that two of the imports hold, hidden in the one and shown in the other (Lean makes `ite.congr_simp` so), is checked with the proof that is shown. It counts when the hidden proof is the same; with another one there the file gets status 2, `it uses 'x', which is not what its module holds`, and the full check decides.
- A run that stops early tells what was refused until then, and nothing that was accepted.
- With `--json`: `"verdict":"accepted on trust"`, `"proved":false`, `"axiomsSeen"` in place of `"axioms"`, `"importedBelieved"`; in the last object
  `"importsTrusted":true`, `"accepted":0` and `"acceptedOnTrust"`.
- With `--compare` the command is refused, status 4: "all constants are Lean's" beside unchecked imports would read as a full check.
- In a file without the header the switch changes nothing, and a line says so.
- Only the command line gives it: no environment variable, option or text of the file does.

Processor seconds, 2026-12-23, one run each on gforth-fast, on a shared machine, loading included:

| File of Mathlib | Full check | With `--trust-imports` |
|---|---:|---:|
| `Order/Monotone/Basic.lean` (139 declarations) | 49 | 26 |
| `Data/Nat/Choose/Sum.lean` (24) | 92 | 33 |
| `AlgebraicGeometry/Morphisms/QuasiCompact.lean` (39) | 905 | 115 |

### What other modules see of the file

Lean writes a module file with a `module` header in parts, and another `module` file that imports it reads the public one. There a
theorem, or a definition whose body is hidden, stands as an axiom of the same type. Lean code of the file can put another
constant there than the one its kernel checked, `Claim := False` beside a checked `Claim := True`; pinned Lean accepts the file, and a proof of
`False` in the file that imports it, and names no axiom. `elab` asks Lean's own code what the public part would hold and compares
each constant with the one that LeanForth's kernel checked. These have status 2:

- `the public part of its module, which other modules import, has another constant of this name`, also when an `unsafe`
  constant is shown there as an axiom that is not `unsafe`;
- `it uses 'x', which the public part of its module gives as another constant`;
- `the public part of its module, which other modules import, has a constant of this name that the finished file lacks`;
- ``error: the file's code changed what its own header says of `module`: nothing of it counts``. Whether a file has the header is read from
  its text. Lean's writer asks the environment instead, where Lean code of the file can say otherwise. No declaration is
  listed as accepted then.

`check --olean` compares the parts of every module file it reads, and `--compare` those of the file it is given: when they differ in this
way nothing is checked or compared, status 4. Not noticed in the file itself: a public constant that names one which the public part does not
have. Files that Lean writes have such names, so it is no fault; but a `module` file that imports it can declare the
name with another meaning, and pinned Lean then takes that one. `elab` refuses the importing file, status 2. Lean code of the file that changes the list of its imports
is noticed: status 2, `the file's code changed or reloaded what the file imports: nothing of it counts`. Code that does so only when Lean itself builds the file is not, nor
code that replaces an import's file on disk: for a file you do not trust use `check --olean`, which reads the module file that Lean wrote. What
`#print axioms` says in an importing file comes from other data in the public part, which nothing here compares.

### What a file's code can do

A file can hold programs that Lean runs while it elaborates: `#eval`, macros, tactics. In LeanForth they meet two limits. Both
give status 2 and a line that names what was missing.

**An operation that LeanForth refuses.** The code gets Lean's error `unsupported operation`, which it may catch. The run
goes on, and the report has a line such as

```
IO.Process.spawn: not supported yet by LeanForth: LeanForth refused it to the file's code, whose run may differ from Lean's
```

These are: starting a process (`IO.Process.spawn`, `output`, `run`) and waiting for one, so also `bv_decide` (whose `ShareCommon.State.shareCommon`, called by a file's own code, gives its argument back as it is: right as a value, but equal parts stay separate objects); the current folder
(`IO.currentDir`, `IO.Process.getCurrentDir`, `setCurrentDir`); `IO.appPath`; `realPath`, `readDir`, `createDir`, `removeDir`, `hardLink`;
temporary files and folders; on a machine that is not x86-64 Linux also `metadata` and `symlinkMetadata`. The declarations are checked all the same, and those lines hold.

**A function that LeanForth has no word for.** The run stops there:

```
error: not supported yet by LeanForth: the file runs Lean code that needs the runtime word 'fma', which is not written yet
```

These are `Float.fma` and `Float32.fma`; `dbgStackTrace`; `timeit`, `allocprof`;
`ShareCommon.Object.eq` and `hash`; `Runtime.markMultiThreaded`; `IO.Process.Child.pid`; loading a native library;
the settings in `Lean.Internal` of `lean`'s own command line; everything of `Std.Internal.UV`
(network, timers, signals, facts about the machine); the LLVM functions.

**Files.** As in Lean, the code reads, writes, renames and removes files with your rights, by their path: your sources, module files
(`.olean`), the seeds, a report of an earlier run. Nothing undoes that. Only the [kept proofs](#kept-proofs) are closed to it. The run that it happens in is safe from it in this much: the
seeds are read into memory before the file's code starts, and with `--all` so are the texts of all files of the list; what becomes of
those files later changes nothing of that run. No file of LeanForth's is open while the code runs, so there is none to be reached
through `/proc/self/fd`; nor is one that the program which started LeanForth had open, but for the standard ones and one that you name on the command line (`/dev/fd/N`, as the shell does for `<( COMMAND )`). The text of the Lean file is read once, before any of its code runs. When a pipe's file would have to be run a second time by a process of its own (the run without kept proofs that follows one that could not answer), there is no verdict: status 2. A later run reads what is there then. `scripts/dump_ir.lean` makes the seeds read-only (mode 444), which stops
a write by mistake, not a program that removes the file and puts another one there. Taking away the right to write, of a file or of its folder, does not help either
when they are yours: the file's code can give it back (`IO.setAccessRights`), as in Lean. So for files of others the seeds, and LeanForth's own `src/`, have to belong to another
user than the one that runs them, or lie on a mount that is read-only. A later run with changed seeds says so, and `--final` refuses them ([other seeds](#other-seeds)).

**Questions to the kernel.** Lean code can ask the kernel about a term that is no declaration: `Lean.Kernel.check` (its type; `grind`
asks it in rings with a characteristic), `Lean.Kernel.whnf` (its weak head normal form; Mathlib's `echelon` asks it) and
`Lean.Kernel.isDefEq`. LeanForth's kernel answers them. It keeps neither binder names nor whether an argument is explicit. LeanForth takes both
from the term asked about where it can (the type of a constant, a variable, an application of one, a `fun` over these, a `let` whose variable is not in its type; a normal form that is the term itself); else a binder
in an answer is named `x` and explicit: equal to Lean's by Lean's `==` as far as these two go, but it prints otherwise, and code that looks at these two can act
otherwise than in Lean. The report then has a line, and the status stays as it was, so read that line when it is there (with `--all` it ends the file's line in the report):

```
Lean.Kernel.check: answered without binder names: its binders can have other names and kinds than Lean's (x, or an equal one's)
```

A question that LeanForth cannot answer (a universe metavariable, a limit of fuel or memory, a normal form of a term with an unknown
constant or a loose variable) gives the file's code an error, "Lean.Kernel.whnf has no answer: ...", and the code may go on, so the
report has the line

```
Lean.Kernel.whnf: not supported yet by LeanForth: LeanForth refused it to the file's code, whose run may differ from Lean's
```

and the status is 2. LeanForth answers for the file's own imports and declarations. A question about an environment that the file's
code made itself, with other imports or with a constant that it put there without the kernel, gets that error too, unless its
term needs no constant.

LeanForth's kernel keeps no metadata (`mdata`, which Lean's elaborator leaves in some types and values) either, nor whether a `let`
was written as `have`; a type that could be taken from the term asked about, as above, has its metadata. Another answer that may have had one of these in Lean, from the question's term or from a constant it was made of,
is given without it, and can then be reduced further than in Lean. The report says so, status 2.

Where a term has two functions that are equal but for binder names and kinds, Lean's kernel, which keeps the types it has found by `==`, can write the names of the first in the type of
the second, also when they are the types of two constants, one of which had to be reduced to a `∀`. LeanForth writes each one's own. An answer of `Lean.Kernel.check` to such a term has the line `Lean.Kernel.check: not supported yet by LeanForth: its answer or its error can be another than Lean's: the run may differ`
and status 2; for a type in an exception, and for a type that had to be reduced, it is the line `answered without binder names`, and the status stays.

**Errors of the kernel.** Lean code that asks `Lean.Kernel.check`, or adds a declaration itself (`Lean.addDecl`, `Environment.addDeclCore`), and catches the error gets
Lean's own exception with its terms and local context (`appTypeMismatch`, `declTypeMismatch`, `funExpected` ...). It can be another than Lean's
in these cases:

- a mutual or inductive declaration is refused: Lean may name another member's fault first, or word it otherwise;
- an unknown constant, a metavariable or a wrong universe level stands in a term with a second fault, or in the value of a declaration whose type may be none: Lean may name the other fault first;
- the fault is more than 1,000 levels deep, or in a term so large that LeanForth stops looking for it (after about 4 seconds): then `Kernel.Exception.other` with the heading;
- the value of an `unsafe` definition is wrong: Lean's exception has an environment with the definition in it, LeanForth's one without;
- a type in the exception was made by LeanForth's kernel and may have had an `mdata` in Lean. LeanForth first takes the type from Lean's own terms, by Lean's own steps:
  through a definition that stands for a `∀` (`Monotone f`), a `fun` applied, a `let` or `have` whose variable is not in the type. Left are types that need another step
  (a projection, a recursor or `match`, a `let` whose variable is in the type), and an applied `fun` with an `mdata` around it, where Lean's reduction stops and LeanForth's goes on.

The report then has this line too, for `Lean.Environment.addDeclCore` or the function asked, and the status is 2, also when Lean reports an error in the file, which the other answer can have caused (1 only when a declaration of the file is itself rejected):

```
Lean.Kernel.whnf: not supported yet by LeanForth: its answer or its error can be another than Lean's: the run may differ
```

The line says "can be": it is also there for some answers that are Lean's, when a definition that the kernel unfolded has metadata at a like place.

Three more differences are told with status 2:

- `Lean.Kernel.getDiagnostics` after a declaration is empty: with `set_option diagnostics true` Lean counts what its kernel unfolded. The line has that name,
  and it is there for every file that adds a declaration with that option on, as Lean's own code reads the counts then.
- The variable `LEAN_NAT_MAX_SIZE` of the shell, with which Lean refuses larger or smaller numbers than those of 128 MiB, is not read:
  `LEAN_NAT_MAX_SIZE: not supported yet by LeanForth: LeanForth's kernel keeps to Lean's default size of a number: the run may differ`. The line is there whenever the variable has another value.
- A declaration that nests deeper than Lean's kernel, with the recursion depth it was given, goes: 16 times that depth, and Lean's kernel then says
  `deepRecursion`. LeanForth accepts the declaration if it is right, and the line has the name `Lean.Environment.addDeclCore`. Lean's own `addDecl` gives
  the option `maxRecDepth` (512 unless it is set, enough for ordinary files); code that calls `addDeclCore` itself can give any number.

Three differences are known that are not in the report, and the status stays 0 (a fourth, the names of bound variables in an answer, above, has a line and keeps status 0 too). They let no refused declaration count, but
code that looks at them can declare something else than in Lean, and a theorem about that is then accepted where Lean rejects the file.
The first is what is left of the limits that code gives to `addDeclCore`: Lean's kernel can also pass the recursion depth while it computes, in a declaration that
does not nest deep, and LeanForth does not count that; and the time limit is counted otherwise, so one of the two can say
`deterministicTimeout` where the other accepts. The second: in an exception's local context the
variables that the kernel made are named `_kernel_fresh.N` as in Lean, with another number N, since Lean counts all that its check made until then. So
two exceptions can have the same variable in Lean and two different ones here, or the other way round.
The third is of files *without* a header whose code makes a second environment with another constant of an import's name (`p` with another value) and has the kernel
use it there: a later question (`isDefEq`, `whnf`) in the file's own environment about an import that rests on `p` can be answered by the second one's. A *declaration* is not accepted that way
(`it uses 'p', which was another constant when it was elaborated`, status 2), and with a `module` header the question is refused too, but not with `--trust-imports`, which can give status 6 so (plan row 9.4.9zzn).

**So these files Lean refuses and `elab` gives status 0** (all that are known from trying, each a case of `tests/elab/modules.txt`; none makes a false theorem count; the first two differences can do the same): one whose code looks at the names of bound variables
in an answer of `whnf` (`binder-name-asked`; here the report has the line `answered without binder names`); it has a `module` header. And without one, a file that goes on by such an answer over a second
environment's constant (`another-body-no-header`). (Beside these differences, only unsafe
code can see whether an answer is the same object in memory as another term.)

A question never changes what LeanForth says of a later declaration. (One exception, with `--trust-imports` only and never `rejected`: a file
that declares a name which a hidden constant of an import has too, after a question that needed that constant; the
declaration is `not supported yet by LeanForth`, as after a declaration that needs it. Without the switch such a name is refused in any case: two constants of one name.) An imported constant that a question needs is
checked and counts among the imported ones of the report.

**A run that stops early** reports what the kernel had checked until then: first why it stopped (`error: ...`), then a line for each
declaration, then `stopped early: this is what was checked until then, not the whole file` and the counts. That holds for a missing word,
for code that LeanForth cannot compile, for a deadlock and for a file that ends the process itself (`IO.Process.exit`), all
status 2. Lean's own messages of the file are not printed, as Lean prints them when it is done, and the report says so: the file's errors, if any,
are not known (`"leanErrorsShown":false` with `--json`). So such a report says less than a finished one:

- `accepted` is said only of what rests on none but the three allowed axioms. A theorem that Lean added with `sorry` after an error it
  never printed, and an axiom, are `NOT PROVED: depends on ...`, counted apart (with `--json` the verdict `not proved`).
  So `accepted: 3 declarations and 2 more the elaborator made for them; NOT PROVED: 1` are six in all, where a finished run
  counts those not proved among the accepted (`, 1 of them NOT PROVED`).
- A declaration that the kernel refused is `rejected` and counted as refused, not `wrong as written`, as nobody knows
  whether Lean would have gone on without it. When one of its names was added again, only the refusal is told. (`wrong as
  written` is said when Lean had finished the file and LeanForth's second check of a `module` file was what stopped.)
- The list can hold an attempt that Lean would have dropped, so one function can be in it more than once: for a `mutual`
  recursive `def` Lean tries structural recursion, then well-founded. And what Lean's code put into the environment without the kernel is not looked for.
- A file with a `module` header has no accepted lines, as its second check did not run.
- No accepted declaration is compared with the finished file, as there is none.

After an internal fault, an exception of Lean's that nothing caught, or a stop of the kernel's own session (status 5) no
declaration is reported and every count is 0; when the fault is in the report itself, the lines printed before it do not count.
With `--json` an empty line precedes the report, as the file may have left its last line open.

### Where the time goes

`--times` prints, after all else and whatever became of the file, the processor and the wall seconds of each part:

```
times, processor and wall:
  the seeds: 7.276 s, 7.470 s
  the imports: 2.780 s, 2.912 s
  Lean's code: 1.366 s, 1.398 s
  imported constants: 6.971 s, 7.259 s (1434 constants)
  the file's own: 0.184 s, 0.190 s (3 constants)
  the rest: 0.010 s, 0.010 s
  in all: 18.590 s, 19.242 s
```

Each moment belongs to one part. "Imported constants" holds finding them, writing them for the kernel and the
kernel's check; "the file's own" the same for the file's declarations, without the imported constants they ask for. Its number
counts every constant the kernel took, so also each `example` and what an attempt that Lean then dropped had declared;
"Lean's code" is the rest of the elaboration. A file with a `module` header has two more lines, for the second check, which
includes reading modules that Lean left out (the first check takes its imports without a verdict; its number says how many). "The rest" is the report and the comparison. The clock starts once
LeanForth's own source is loaded. No verdict depends on a clock. With `--json` it is one object, `times`, after the summary, in
milliseconds.

When threads read the module files ahead, a last line says how many files they made ready and how many of these Lean
asked for (`module files read by workers: 8993, used: 8993`); with `--json` the object has `filesAhead` with `ready` and
`taken`, both 0 without them. The processor seconds of "the imports" are those of all threads together, the wall seconds
what you waited.

### Reading the module files

Before anything is proved, a run reads the module files behind the file's imports: 54,880 of them, 7.7 GB, for
`import Mathlib`. Each is read whole into memory, hashed when the run needs its SHA-256 (`--kept`, `--final`), and every
object in it is looked at. Several threads do that together, before any code of the file or of an import runs, and
they are gone when it does. Lean's own loop then asks for the files one by one and gets those that lie ready. A file
that could not be read ahead for whatever reason is read then, as without threads, so a damaged or missing file is
reported in the same words and the same order.

The report, the status, the kept proofs and the list of a final run are the same for every number of threads. `convert`
and `warm` take the option too; `build` has none, as its files import only what it made itself. No thread is used with one
processor, on Gforth 0.7.3, on a processor other than x86-64 (there LeanForth cannot make Ctrl-C wait for a moment, which
the threads need), and, where hashes are needed, on a system that makes no SHA-256 itself. With little memory give
`--loaders 0`: each thread holds the files that it is reading. `LEANFORTH_LOADERS=N` in the environment is the same for
every run without the option; with `--all LIST --separate` each file's process gets the same number. Design: [ADR 0041](../adr/0041-loading-with-workers.md).

### The same constants as Lean's

`--compare FILE.olean` compares the constants the file made with those Lean stored for this module: for
`Mathlib/Order/Basic.lean` that is `.lake/build/lib/lean/Mathlib/Order/Basic.olean`; for a file of your own, what
`lean -o double.olean double.lean` writes. A module with a `module` header has a private part beside it
(`.olean.private`), which is found and used: `all Lean's` speaks of the constants there. The other parts must
[agree with it](#what-other-modules-see-of-the-file); else the file is `not compared`, status 4. The option takes the file and not a folder, since it then works for any file
and cannot take another module's by mistake.

```
compared with double.olean: the file's constants are all Lean's
  equal: 3; equal but for binders or hints: 0; same statement, other proof: 0; different: 0; only here: 0; only in Lean's: 0
```

Two constants of one name are equal when everything Lean stores of them is: kind, universe parameters, type, value,
names and kinds of bound variables (`(a)` or `{a}`), reducibility hints (`def` or `abbrev`), a recursor's rules, all
numbers, flags and lists of names. `equal but for binders or hints` counts those that differ only in the names or kinds of
bound variables or in the hints: they mean the same, but a later file may use them otherwise (`f (n := 1)`, `f 1`, what
`simp` unfolds). In a piece of source text that a type or proof carries with it (Lean's `Syntax`) the place in the file is
not compared, as in Lean's own `==`. One place Lean stores as a number, a position note: in the
proof of `f.eq_def` (or `f._unary.eq_def`, or `f._mutual.eq_def` for functions of a `mutual` block) of a function by `termination_by`, where each recursive call stands. A theorem that differs in
nothing else counts as `equal but for a position note`, a class of its own that is there only when some constant is in it, with the key `noted` in `--json`; the statement and all else in the proof must be
equal, but for the made-up numbers of the next paragraph. For a [LeanForth text](LF_TEXT.md) it counts as Lean's (status 0, and the line says so); for a Lean file it does not (status 7).
A run that keeps its constants as lines (`--final`, `--kept`, a list with `--all`) has no such notes and does not see the difference: there these theorems count as `equal`, for a Lean file too. So a Lean file whose lines moved gets status 7 from a plain run, and status 0 and `all Lean's`, with no class named, from one with `--final`, `--kept` or `--all`. The first five names are given of each group but the equal.
`equal but for numbers in names that Lean makes up` is there only when some constant is so. Lean names the variable of `fun _`, and those of a
macro, by itself: `x._@.M.N._hygCtx._hyg.K`, where `N` is made from the text of the command and `K` counts the macros opened so far, a pair of
parentheses among them. A [LeanForth text](LF_TEXT.md) has other characters and other parentheses than the Lean file, so there such constants count as Lean's (status 0, and
the line says `all Lean's, but for numbers in names that Lean makes up`, and names the other classes of this section behind it when there are any: `and for position notes`); for a Lean file they do not (status 7), since the same text must give the same numbers.
The class has the key `renumbered` with `--json`. For a Lean file it is a class of its own too: some of these constants were counted under `equal but for binders or hints` before 27 December 2026.
Such a name can also stand *in* a constant, written out as data: a `local notation` whose meaning names a `variable` of the file, such as `local infixl:50 " ≺ " => r`, or a sign for all files that has a variable's name in an argument, `(F := F')`, makes a helper, `..._macroRules_...term_≺__1`, that holds the name of `r`. When such a helper differs in nothing but `N` and `K` of such names, written out in it by `Lean.Name.mkStr` and `Lean.Name.mkNum`, it counts as `equal but for a made-up number in a name that is quoted in it`. This is a class of its own, with the key `quoted`. For a
LeanForth text it counts as Lean's (status 0, `all Lean's, but for such numbers in quoted names`), and the constants are named all the same (Mathlib/Order/Zorn, written as LeanForth text); for a Lean file it does not (status 7). Only Lean's helper of a sign is in it, `local` or not (a definition of type `Lean.Macro` with Lean's name for it; until 29 December 2026 only that of a `local` sign): in a theorem's
statement or proof, or in a definition of yours, another number is a difference like any other.
The numbers say *which* variable of that name the sign means. If the file has two variables `r`, the class therefore does not show that `≺` means the same one. That shows where the sign is used: the sign is gone at the end of the file, and each constant that uses it holds what it stood for, and is
compared by itself. So a theorem that comes to say something else is `different`; but a sign that is defined with another `r` and used nowhere is counted in this class, not as `different`.
Lean lets a sign that is not `local` stand for a variable only with `set_option quotPrecheck false`. Other files get such a sign, and with it the number. No variable there has that name; only a program that reads the name as data could make something else of it, and that is `different` when that other file is compared. The class says nothing of proofs: what the checker accepts does not depend on it.
`panic!`, `unreachable!` and `assert!` write their own line and column into the term (`panicWithPosWithDecl MODULE DECLARATION LINE COLUMN TEXT`, or `panicWithPos` without the declaration), and in a LeanForth text they stand on another line. A constant that differs in nothing but these two numbers, in made-up numbers in the names of bound variables, and in position notes of a proof, counts as
`equal but for the place of a panic`, with the key `placed`. By definition both functions give `default`, whatever the numbers are, so two such terms are equal in Lean; the numbers show only in what a running program prints. The text, the module, the declaration, and the same numbers anywhere else count as they are. For a LeanForth text this class counts as Lean's too (status 0, `all Lean's, but for the places of panics`), with the constants named; for a Lean file it does not (status 7).
The message of `assert!` holds the text of its condition as it stands in the file, with its blanks. A Lean part of a LeanForth text keeps the blanks behind each token, so there the message is the same one; where it is another, the constant is `different`, and rightly.
The last two classes rest on functions and types of Lean's own (`panicWithPosWithDecl`, `panicWithPos`, `Lean.Macro`). They are used only when the file and Lean's module both import `Init`, as every file does that does not begin with `prelude`: a `prelude` file can define the same names itself or import others of the name, and there every such difference is `different`.
<a id="programs-of-a-command"></a>A command such as `initialize f : T ← a` or `register_option` defines a program that runs when the file is imported, a constant that Lean names itself: `initFn._@.M.N._hygCtx._hyg.K`, with `N` made from the characters of the command. The same command in a LeanForth text has another `N`, so its program has another name. Such a
constant is counted as `equal but for a made-up number in its own name`, with the key `renamed`, when all of this holds:

1. In the whole file each `N` of the text goes with one `N` of Lean's module, and the other way round. An `N` that both have in a name goes with itself.
2. The command is the only one that it can be. Where two commands could be the one, their constants are `different`.
3. All else is equal exactly under that pairing of the numbers: kind, universe parameters, type, value, flags, names of variables, and names written out as data; `K` too. (In a run that keeps its constants as lines, but for the notes named above.) Inside one command Lean makes up more numbers, for the variables of a `match`, a `for` or a nested `←`. They are paired in the same way, one with one, but only as names of variables: such a number in a name that is data must be the same.
4. What `initialize` leaves in the module, which program fills which constant, is the same list in the same order. So two programs exchanged between `initialize small` and `initialize large` are not Lean's, though each of them is there. An `implemented_by` or another attribute on such a constant is not compared, as for any constant.
5. Both names have the form that Lean makes up. A name of another form is never taken for another. (A program can write such a name itself; its number is then paired as Lean's would be.)

Where 3 or 4 fails for the pairing that was found, no constant of the file is in this class. It is there for a LeanForth text only, and counts as Lean's (status 0, `all Lean's, but for made-up numbers in their own names`), with the constants named by their names in the text. For a Lean file such constants are `only here` and `only in Lean's`, status 7, as before.
Three things that the pairing would explain are still `different`: two equal commands without a name, by 2; a constant of both files that mentions a renamed one, such as a command's program that uses the `match` function of an `initialize` before it; and one that holds the name of a renamed constant as data, `` ``f ``.
**What `initialize` and `@[init p]` leave is compared for every LeanForth text**, whether or not a constant is in this class. Where the list is another, or could not be read on one side, a line says so, the constants are not all Lean's, and the status is 7. With `--json` it is the key `initialize`.
The class needs Lean's own `Lean.Name.mkNum`, so it too is used only where the file and the module import `Init`; and what `initialize` leaves is the word of the process that ran the file's code: a file whose code changes that list can hide an exchange from the comparison, though not from the checker.
Run the file from its package's folder, as below for a module: Lean puts the module's name into the names it makes up for
bound variables, so under another path they differ.
`unsafe` and `partial` constants, which prove nothing, have a line of their own. When anything is not equal, the
status is 7, unless something else gives another. The comparison comes after the verdicts and changes none; it does not say that a
constant is right. It covers constants and imports, not what else a file leaves for others: simp sets, instances and default instances, `export`, what is `reducible` or `irreducible`, `@[expose]` of a `module` file, and what a program runs instead of a constant's value (`implemented_by`, `extern`, `csimp`, `never_extract`, `noncomputable`).

The imports of the file's header must be those of Lean's module file, since the same names can mean something else over others. A module's name
counts, and so do `public`, `meta` and `all`, and `prelude`: without it Lean adds `Init` twice, the second time as `meta`. When they differ, the constants are never `all Lean's`, the status is 7, and a line names them as Lean writes an import, where one in a file without a `module` header is `public`:

```
compared with H.olean: the file's constants are not all Lean's
  the imports are not those of Lean's file: only here: 1 (public import X); only in Lean's: 2 (public import Init, public meta import Init)
  equal: 1; equal but for binders or hints: 0; ...
```

With `--json` they are in the key `imports` (`onlyHere`, `onlyInLean`), which is there only then. The word `module` itself is not compared: it shows only where it changes what an import is, as `import X` is `public` without it.

Another order of the same imports, or one of them listed twice, changes no status: what it does to this file shows in its constants. A later file can depend on it, as Lean tries the instances of the module that was imported last first. So a line says it, and `"importsListedOtherwise": true` with `--json`:

```
  the imports are those of Lean's file, listed otherwise (order, or one twice): a file that imports this one can find other instances first
```

The imports are compared by name, since Lean's module file holds no more of them. Another module of the same name, in another folder of `--lean-path`, with other contents, cannot be seen here: the file can then be `all Lean's` although its constants rest on other ones. That `--lean-path` leads to the modules that Lean's file was built with is for you to see to.
Give the options the module was built with. A file for which Lean reports errors is not compared.

## Writing the module file

```
$ bin/leanforth elab --lean-path LIB -o Rich.olean Rich.lean
...
module file written: Rich.olean
  Rich.olean: 184192 bytes
  Rich.olean.server: 5352 bytes
  Rich.olean.private: 174096 bytes
  Rich.ir.sig: 176 bytes
  Rich.ir: 46768 bytes
```

`-o` makes what `lean -o` makes: one `.olean` for a file without a `module` header, the five files above for one with it. Lean's own code
puts them together and LeanForth writes them in Lean's format, with Lean's version text and githash, since Lean refuses other files.
Lean and `elab` import them. For the bytes to be Lean's, run it from the package's folder with the package's options (`-D`) and `--package`.
No `.ilean` (for editors) is written.

**What is written, and when.** Nothing is written before all verdicts are known. Then:

| Status | The module file |
|---|---|
| 0; 7 (`--compare` found other constants than Lean's: everything was accepted, and the bytes can be looked at) | written, before the summary line |
| 1 to 6: a refusal, an error of Lean's, something not supported, a limit, not proved with `--strict-axioms` | not written; the line `module file not written: F.olean: WHY` says so |

So `sorry` without `--strict-axioms` writes the file, as Lean does (status 0, NOT PROVED).

**An older `F.olean` stays** when nothing is written, as with `lean`; the line then ends with `(an older one is still there)`. So look at the
status or the line, not at whether the file is there. A stop after the file was written (a full disk under the report itself) can still end the
run with 5; the file was accepted all the same.

Each part goes to `NAME.N.partial` first (`N` is made of the run's number and how many parts there are, so two runs that write one file do not mix their bytes: the one that ends last
wins), and only when all are complete are they renamed. Nothing but a module file is replaced: a file, folder or link under the name of a part is found before the check (status 4), and
asked for once more just before the renaming, so one that came meanwhile stays as well, and so do the old parts. (A program that puts its file there in the moment between that question and the renaming can still lose it: Linux has no renaming that asks.) The old `F.olean` is removed first when there are several parts, and the new one is put in
place last. They must be a set that Lean writes, `.olean` alone, the first three or all five: when one was lost on the way, none is put
into place, status 5. When a part cannot be written, none of this run's is left, and the status is 3 for a full disk, else 4, with the system's
text. If that happens while the parts are renamed, the old `F.olean` is gone too, and so are those of its other parts that a new one had already
replaced; the rest stay, or are put aside as below. A run that is killed can leave `*.partial` files, which nothing
reads and no later run removes; so can a limit on the size of a file (`ulimit -f`), which ends the run at once with status 5. After a
power failure a file just written may be incomplete: the system is not asked to put it on the disk at once.

**Old parts that the new file does not have** (its `module` header was taken out, or it is now built with
`compiler.postponeCompile`) are put aside: `F.ir` becomes `F.ir.T.old`, `T` the time in milliseconds, and a line says
`an old part was put aside as F.ir.T.old`. Delete them when you do not need them. `lean -o` leaves such files where they are, and an
import then reads the old `F.ir` and `F.ir.sig` together with the new `F.olean`. So beside an `F.olean` that `elab` wrote there are only its own parts.

Refused before the file is read, status 4: `-o` with `--trust-imports` (nothing would vouch for the file),
with the file that `--compare` reads, in a folder that does not exist, and over a file that is not a module file, `F.olean` or
any of the other four names. "The file" is asked of the system: `./F.olean`, an absolute path, a symbolic link or a second name (hard link) of the same file count as the same.

A function in an extension's state cannot be written: the run ends as `lean` does, with its text and status 1.

**What a file's own code can do to it.** The code of the file (macros, `#eval`) runs in the process that writes, before the writing. It can put
what it likes into the module's data, as in Lean: entries of extensions, constants past the kernel (those are found and give status 2, so nothing is
written), or a theorem that no kernel has seen. When it saves a module file or a part under the same name itself, nothing is written, status 2 (3 in a list): `the
file's own code saved a module file of this name`. That stops the simplest ways, not every way: code that changes the data before Lean saves it is not
noticed, nor are two `.ir` files of its own in a file with a `module` header that sets `compiler.postponeCompile`. It can also write, replace or delete files itself with your rights, `F.olean` too, whatever the status.
With `--all LIST -o DIR` (and `convert --all LIST -o FOLDER`) it cannot reach the folder of the run, where the module files of *other* files of the list lie, nor, when both kinds of `-o` are given, the folder of the texts: Lean's words for files refuse everything
in them, and to move or replace a folder or a link that leads to one of them, by whatever name (`permission denied`, status 2). So for every file of the list, also one that has a process of its own (`--separate`, `--final`, a file set apart). So a written module file is data, like one that Lean made, and proves nothing: whoever
imports it with LeanForth has every constant that is used checked again by the kernel.
**Lean believes such a file without a check. If you did not write the source, check what the module file holds with
[`check --olean`](COMMAND_LINE.md), or import it with `elab`, before giving it to Lean.**

With `--json` a line has `moduleFile` and `written`, then `overKept` (true, only in a run with `--kept` that believed proofs checked earlier for this file) and `parts` (each `file` and its `bytes`), or `reason` and `olderThere`;
`putAside`, when there were old parts to put aside, has their new names.

**For many files: `--all LIST -o DIR`.** The module file of `Mathlib/Logic/Basic.lean` is `DIR/Mathlib/Logic/Basic.olean`, by the file's path below the
current folder; folders are made as needed. Each file's own status decides, whatever becomes of the others, by the table above, and the report says for each
whether its module file was written:

```
Plain.lean: accepted: 2 declarations; refused: 0 (status 0)
  module file written: out/Plain.olean (1 parts)
Failing.lean: Lean reported errors; no declaration counts as accepted (status 1)
  module file not written: out/Failing.olean: not everything was accepted
files: 2; with status 0: 1; each checked in this run
module files written: 1 of 2
```

With `--json` the line with `moduleFile` is the last of the file's `report`, and the totals have `moduleFiles`.
The process that runs a file's code leaves the parts as `NAME.N.partial`; the first process, which runs no file's code, puts them into place or deletes them
once it has the file's verdict. When the parts cannot be written, what the file's process printed names the cause, and a file that was accepted
has status 3; when they cannot be put into place the status is 3 or 4 as above.
**No file of the run imports what the run writes**: imports come from `--lean-path` alone, so every file reads what Lean built. (One way round that is not seen:
a link in an import folder that leads into `DIR` under another module's name, or a link there to the module file itself, not to its folder.)
Refused at the start, status 4, before anything is checked: a `DIR` that is a folder of `--lean-path` or lies in one, or below which a file of the list would go
into one (by any path or link), and one that a link in an import folder leads to under the same module names; two lines of `LIST` for one module; a path outside the current folder; and a folder that cannot be made.

**With `--final`** the module file is the same and is written by the same table; only a file that the final run accepts, so nothing that rests on `sorry` or an
axiom of its own, has one. It is put into place last of all, when the check has accepted the file and what the run rested on is known and written to `LIST`: a run that ends with status 4 because
there can be no such list (a file name with a backslash, a full disk) leaves no new module file. So the line about it is the last one, and the `# status` in the list is that of the check, also when the module file then
cannot be put into place (status 3 or 4 of the run). With `--all --final` the status of each file decides for that file, as without `--final`.
`--rested-on` may not name one of its parts or the Lean file, by any path or link: status 4 before anything is checked, and no file is left by that. `--package NAME` is among the options that the list names.

Compared with pinned Lean byte for byte: `make test-elab-output SEED=DIR`, and for lists `make test-elab-output-all SEED=DIR`. `scripts/olean-diff.py OURS.olean LEANS.olean` (for developers; Python) names the
first place where two module files differ: the part, the constant, or the extension and its entry.

## Two proofs of one theorem

Two modules may each prove a theorem of the same name and statement, and a file may import both. Lean keeps the proof of the module that it read last. LeanForth checks that proof, and
what it says is about that proof alone: when the *other* one is wrong, the file's verdict is the same, as the file does not rest on it (to check every proof of the modules: [`check --olean MODULE --session`](COMMAND_LINE.md)). The
axioms that its report names are those of the proof that Lean keeps: the same for `elab FILE.lean`, `--all` and `--all --separate`, with or without a `module` header, and with the same status under `--strict-axioms`.

**Lean's `#print axioms` can say something else there.** It looks the axioms up under the module that had the name *first*. With `T1` proving `tw : 1 + 1 = 2` by `rfl` and `T2` proving it by an axiom
`cheat : 1 + 1 = 2`, and a file with `theorem g : 1 + 1 = 2 := tw` and `#print axioms g` (run on pinned Lean 4.35.0, 2026-12-24):

| The file imports | Proof of `tw` that Lean keeps | `#print axioms g` | LeanForth's report |
|---|---|---|---|
| `T1`, then `T2` | `cheat` | `'g' does not depend on any axioms` | `g: accepted; NOT PROVED: depends on cheat` (status 6 with `--strict-axioms`) |
| `T2`, then `T1` | `rfl` | `'g' depends on axioms: [cheat]` | `g: accepted; axioms: none` (status 0) |

A `#print axioms` in the file itself runs Lean's own code and prints exactly what Lean prints, so in such a file its line and LeanForth's report can differ. The report is the one that goes by the
proof that was checked.

**When both proofs rest on the same axioms, a list and a final run can check the other one.** In a file with a `module` header Lean keeps the proof of the module that shows it, and so does a plain run of one file; in a list and with `--final` it is that of the module read last.
Status and axioms are the same, as proofs over different axioms are not chosen between there: a list gives such a file a process of its own, a final run ends with status 2. Only `uses N imported constants` can be another number (seen 2026-12-28: 5 in a list and with `--final`, 6 alone and with `--separate`).

In a run with `--all`, a file whose imports reach two proofs of one theorem that rest on *different* axioms, however indirectly, is checked by a process of its own, as with `--separate`. A file with a `module` header can reach one
of them through a private import that Lean leaves out for it, and only the file's own process finds out which proof Lean has. So is a file for which that cannot be found out,
and one that is checked again with all its imports is asked the same. Its line in the report has the way `with-file`, and `checkedAgain` says why. Such files cost as much as with
`--separate`; two proofs that rest on the same axioms cost nothing. In all of Mathlib 18 theorems have a second proof in another module, and each time both rest on the same axioms (seen with pinned Lean, 2026-12-24), so there no file is set apart.

## Many files in one run

```
bin/leanforth elab --all LIST [--jobs N] [--results F] [--separate] [--compare-all] [--max-memory MB] [--max-seconds S] [--free MB] [-o DIR] [--final] [options of elab]
```

`LIST` is a text with the path of a file a line; empty lines and lines that begin with `#` are passed over. Each file gets the
verdicts, axioms and status that `elab FILE.lean` gives it. Five small files, one with a wrong proof and one that ends its process:

```
$ bin/leanforth elab --no-kept --all list --jobs 2 --results results.ndjson
...
---- LeanForth's report ----
Good.lean: accepted: 2 declarations; refused: 0 (status 0)
Second.lean: accepted: 3 declarations; refused: 0 (status 0)
Failing.lean: Lean reported errors; no declaration counts as accepted (status 1)
Dying.lean: stopped: the file ended the process itself (status 2)
Module.lean: accepted: 1 declarations; refused: 0 (status 0)
files: 5; with status 0: 3; each checked in this run
imported constants checked once for all files: 0; files checked again with all their imports: 2
declarations checked as the file's code handed them over, not compared with a module file of Lean's: 5 files
```

A file's line with status 2 names the first cause, with an error of Lean's in the file too, for example `Asks.lean: accepted: 3 declarations; refused: 0; not supported, or can
differ from Lean: 1, the first: IO.Process.spawn: LeanForth refused it to the file's code, whose run may differ from Lean's (status 2)`. (Not where only a declaration was refused: the line counts it as `refused`, and beside an error of Lean's it says nothing of it. The file's own report, by `bin/leanforth elab FILE.lean`, names it and says why.)

The status is the most severe of the files'. Two ways of working, and the report's end says which was used:

- **in this run** (the default; Linux on x86-64 only): one process loads the seeds and reads every module file that the files import, once,
  before any code of theirs runs. For each file it makes two copies of itself, one after the other: the first runs Lean's code on the file and hands over
  what the file declares; the second, which has run none of it, checks that with LeanForth's kernel and gives the report. So no file's code runs in a process that gives a verdict, and a file that
  crashes or ends its process costs only itself, and so does one that loops when `--max-seconds` ends it (its own code and declarations; not the check of its imports, which the process that holds the library makes for all files). Without that option a run with a file that never ends prints no report,
  and only `--results` shows the files that were done (with one job at a time, those before it in the list).
  What the first copy hands over is the word of a process that ran the file's code. Whatever it says, no declaration is accepted that the kernel refused. But code made to
  deceive can keep a declaration or a refusal out of it, and so get a better status for its file. The report therefore says that the declarations were checked "as the file's code
  handed them over" (`declarations` in the JSON), unless `--compare-all` compared them with Lean's module file. (Where Lean reported errors, the file's run stopped or the module file cannot be read, nothing is compared, and it stays "as the file's code handed them over".)
  **Each constant of the imports is checked once in the run** ([ADR 0025](../adr/0025-library-checked-once.md)): before a file's second copy is made, the
  first process checks with LeanForth's kernel what the file's own built module needs of its imports, if it has not done so for a file before; the second copy goes on from there. It uses such a constant only when it is
  the very one that this file's imports have under that name (or a theorem with the same statement and the same proof, which Lean puts into several modules), and so is all that it rests on; anything else it checks itself. `importedCheckedBefore` in the summary says how many of `importedChecked` were known so. (Both, and `libraryConstants` at the end, count what every session of the kernel begins with too: Lean's `Eq` with its constructor and recursor, and the four constants of the quotient.)
  Only a report that accepts the whole file is given that way (status 0, or 7 of the comparison). After any other, the file is checked once more with all its imports, as if none had been checked before, and that second report is
  the one you see; `checkedAgain` says why. One exception: a file whose check passed a limit of time or memory keeps status 3 and is not checked again, as the second check takes longer. A file with errors so costs more than one without;
  with `--strict-axioms` that goes for every file with something NOT PROVED too (status 6). A file whose built module is not in `--lean-path` gets right answers too, more slowly (the five files above have none).
  The copy that runs a file's code gives no verdict and takes the imports unchecked, with or without a `module` header (as with `--final`). For a file *without* the header that can show, against `--separate`, where such a file is checked over its
  checked imports from the start: a declaration that rests on a wrong import is refused by the second copy and not, as an error of Lean's, while the file runs, in other words but with the same status; and a question to the kernel (`Kernel.isDefEq`)
  about an import that the file's own code had put in place of another is not answered, status 2, where `--separate` answers it.
  Should the first process fail while it checks the imports or works out which are needed, as when memory runs out, every file without a report by then is checked as by `--separate`, and `libraryFault` is true;
  Ctrl-C ends the whole run, with status 5 and without the report at the end (the files that were done are in `--results`);
- **`--separate`**: every file is checked from nothing by a process of its own, started anew, exactly as `elab FILE.lean` typed by hand, and shares nothing with
  another. It is the more conservative choice and slower: each process loads the seeds again. Where the system has no copies it is used without being asked, and a line says so. What it does not
  give: a file's code runs in the process that gives that file's verdict, as with `elab FILE.lean`.

`make test-elab-all SEED=DIR` compares the two ways over a dozen files. They differ in this only:

- how many imported constants were *not* reached (`importedNotChecked`), and which of those reached are hidden from a `module` file, only `--separate` tells; and the count of those checked (`importedChecked`) has there also what a declaration needed that the
  finished file no longer has, as the helper that Lean makes for `#eval` and drops again: 5,906 against 17 for a file of `#eval 1` and `theorem t : 1 = 1 := rfl`;
- the count of heartbeats of a check that a file's own code asks for, in a file *without* a `module` header that imports `Lean.CoreM`: 252 in this run and 199 with `--separate`, for one theorem added with `addDeclCore` (2026-12-26). The cause is
  not known; with the header both count 242;
- in this run, a file one of whose imported modules cannot be read is refused whole, with `--separate` only the declarations that need an import; and two different constants of one name in two imported
  modules are refused both ways, for each declaration that reaches the name, but the two modules can be named in another order;
- in this run, a module that a file's own Lean code imports a second time (`importModules`) is the same object as before. A file with a `module` header whose declaration rests on it is accepted in this run, and refused as not
  supported with `--separate`. A file whose code changes what its header says of `module` inside the kernel's environment is refused in this run, where `--separate` accepts what does not count on it, marked NOT PROVED;
- the lines of a file's declarations can stand in another order, and so can the axioms of one declaration: they come in the order in which the kernel took them in;
- a declaration that is refused for more than one reason can be refused for another of them; so a file whose code both replaces an import and falsifies which module it is of, with a theorem that is wrong over the
  real import, ended with status 2 in this run and 1 with `--separate`, refused in both. So did a file with a wrong theorem over a constant that
  only its code had imported or made: in this run no module is read that the file's text does not import;
- a file with a wrong theorem that is refused because its code changed the list of its imports (status 2 both ways) can have that theorem as `rejected`, counted as refused, in this run and as `wrong as written` with
  `--separate`, and names of its declarations can stand in this run's report where `--separate` gives the reason alone;
- of a run that stopped early, only `--separate` lists what was accepted until then.

A run of 12 files or more first compiles all of Lean's code, once for all of them: about 25 s and 1.7 GB, and 2 s less for each file.

Options: `-o DIR` [writes the module files](#writing-the-module-file) of the files that are accepted. `--jobs N`, how many files at once (1 without it; each needs memory and a processor of its own). `--results F` writes each file's report into `F` as it is done, one JSON object a line (in it `cpuMs` is the processor time of the copies made for that file, without the library's, and `ownMB` the most memory that one of them had to itself), and says how far the run
is; only an empty file or an earlier run's is written over, never one through a link, and a stream (`/dev/null`, a pipe) is written to as with [`--rested-on`](#the-final-run); `F` may not be a file of the list or a part of a module file of `-o DIR`, by any path or link (status 4 before anything is checked). A file's code could write into `F` too, so the report at the end, which the first process prints from its
own memory after the last file, is the one to believe. `--trust-imports` is taken only together with `--separate`, and never with `--compare-all`; the command is refused otherwise,
status 4: in this run every file is checked over the real constants of its imports. `--compare-all` compares each file with [Lean's module file](#the-same-constants-as-leans) where `--lean-path` has one, found by the file's path below the
current folder; a file without one is checked all the same, and its `builtModule` is `null`. `--free MB` begins no further file, nor its check, while the machine has less memory left than that (one always runs; not for the files that get a process of their own): with several at once give it, as the system else ends the largest. `--max-memory MB` and `--max-seconds S` limit a file's process (processor time and time by the clock, each); a file that passes
one has status 3; but Lean code that finds no memory (`INTERNAL PANIC: out of memory`) gives status 5. In this run the memory is what a file takes beside what was loaded for all, and each of the two copies has the time; with `--separate` both limits count the loading
of the seeds too (about 10 s and 2 GB of address space). The memory is address space: each task of the file that waits reserves
257 MB of it for its stacks, though it uses little, so a file with many of them needs a wide limit or none (status 3, `too many tasks wait at once`). With `--json` the report is the lines after the last empty line: those of `F` and a last one with the totals. Lines before it can be a file's own code's,
which can find this output and write there. With `> OUT` in the shell a file's code can also write what then stands after the report; not so with `>> OUT` on an empty file ([why](#example)).
A process that it started and left running could write after the report either way. The exit status is not read from `OUT`
([schema](../../schemas/elab-all-0.1.schema.json)): `report` holds the lines that `elab --json` gives, with the reason of each refusal, and `printed` what Lean and the file's code printed.

What is not compared in this run, as declarations are handed over as lines of an export: metadata inside expressions, and whether a `let` was written `have`.

## Exit status

0 is given exactly when all of these hold (never to a `module` file with [`--trust-imports`](#trusting-the-imports)). They speak of what the file's code handed over:
a proof that interrupts itself is still not seen: the status is 0 and the theorem is missing from the report (Lean issue 17691). So look for your theorem's name in the report.

1. Lean reports no error;
2. LeanForth's kernel accepted, in this run, every constant of the file in the final environment, and every
   `example`; or the constant is `unsafe` or `partial` and passed Lean's relaxed check (the report says
   `relaxed`, and the summary counts these apart: they prove nothing);
3. with `--strict-axioms` or `--final` only: none of them rests on an axiom other than `propext`, `Classical.choice` and
   `Quot.sound`, nor on `sorry` (without the option each such line says NOT PROVED, the summary counts them, and the
   status stays Lean's 0, as for `check`);
4. nothing was refused for a reason of LeanForth's own: not supported yet, a limit reached, a false import, or a
   wrong declaration for which Lean asked no check; nor an operation that the file's code asked for, also when the code
   caught the error. After such a refusal the run may no longer be Lean's;
5. with `--compare` only: the constants are all Lean's.

LeanForth elaborates with `Elab.async` on, as Lean does by default: a theorem's proof and its check are a task of their own.
So an error of the kernel in a task counts even when the file's own code catches the exception
(`#eval try addDecl d catch _ => pure ()` with a wrong `d`): status 1, as with `lean`. LeanForth runs the tasks on one
thread; a task that waits is put aside, and others run until its wait is over. When every task waits and none is left to run, the
run stops with status 2 and `tasks wait and no task is left to run that could end a wait`: in Lean the file would not end,
or nobody waits for the task and Lean ends without it. More than 4,000 tasks that
wait at once, also a chain of tasks each waiting for the next, stop it with status 3 where Lean goes on. Two tasks that wake each other for ever run for ever, as with `lean`; a line on standard error
tells it after a million times.
Every task the file started is run before the report, so that no refusal of the kernel in one is missed, also those Lean
does not wait for when the file ends: a task that never ends keeps LeanForth running where `lean` ends, and so does a loop, in a task or in the file's own `#eval`, that reads
a reference until another task writes it and neither waits nor sleeps (`IO.sleep`, `IO.wait` and `IO.hasFinished` let the others run). Stop such a run yourself; it has reported nothing.
A task that nobody waits for and that loops until it is cancelled runs for ever too, as `lean` cancels it when the file ends.
`set_option Elab.async false in` works, and so does `-DElab.async=false`.

LeanForth ignores the option `debug.skipKernelTC` and always checks. Lean sets it itself for the lemmas that
`simp [d]`, `rw [d]` and `split` make about a definition; a file that sets it has a wrong theorem refused here,
with status 1, where Lean accepts it.

A declaration that is wrong, so that Lean's kernel refuses it too, does not change the status when Lean's code goes
on without it and reports no error: `first | decide +kernel | rfl` tries one proof after another. The report names
such an attempt (`t._proof_1_1: wrong as written: ...`) and counts it apart. An
`example` refused is never only noted.

The line of a refused `mutual` group or inductive type ends with the other names it would have declared,
`(refused with it: Odd, Even.zero)`, with `--json` the list `refusedWith`.

After a refusal Lean itself adds the name as an axiom, to avoid errors that follow from it. That axiom is not the
declaration, so it is never called accepted: when the file dropped the error (`#guard_msgs (drop error) in`), the report has, beside the refusal,
`T: not proved: an axiom with the name of a declaration the kernel refused`. It does not change the status, or gives 6 with
`--strict-axioms`; what uses it is NOT PROVED.

**Status 0 speaks of what is in the final environment.** When the file itself drops the error of a theorem that does
not elaborate (`#guard_msgs (drop error) in`), Lean adds the theorem with `sorry`: it is listed, NOT PROVED (status 0, or 6 with
`--strict-axioms`).

| Status | Meaning |
|---|---|
| 1 | a declaration rejected, a false import reached by one, or an error reported by Lean |
| 2 | a part not supported yet, or a constant that Lean code added without the kernel |
| 3 | a resource limit, also no memory left to list the axioms: nothing of the file counts then, not the lines already printed either |
| 4 | a malformed command line, no seeds, a seed with a malformed line (of a function's body: found when it is first needed), a file that cannot be read, or a malformed import reached by a declaration (theorems that rest on each other, an inductive type without all its constructors, a name that is not its constant's, a safe constant that uses an `unsafe` or `partial` one) |
| 5 | an internal fault, also when the axioms named for a declaration are not of the kinds that the kernel's check recorded for it (`propext`, `Classical.choice`, `Quot.sound`, any other), and when another of Lean's tasks was to run while the kernel was at work |
| 6 | with `--strict-axioms` or `--final`: accepted, but something is NOT PROVED; with `--trust-imports`: accepted, but on trust; with [other seeds](#other-seeds) that `--own-seeds` did not name: accepted, but perhaps another statement |
| 7 | with `--compare`: accepted, but the constants are not all those of Lean's module file |

The most severe wins, as for [`check`](COMMAND_LINE.md#exit-status), and each has a line that names its cause.

## Limits and measurements

A small file takes about 10 s and 1 GB in all, one with several inductive types about 14 s (2026-12-21,
gforth-fast). One of a few lines with a `module` header and a macro of its own takes 300 to 470 s on a busy machine (2026-12-22):
what the macro's code uses, about 9,100 imported constants, is checked twice. What a file's proofs and `#eval` lines reach counts more than its length, since every imported constant
reached is checked: on a busy machine (2026-12-22) a file with one `#eval` line took 101 to 155 s, and one with three
`simp` theorems over Std 177 s. Pinned Lean takes 0.35 s for the file above. `make test-elab SEED=DIR`
compares files, wrong twins and false imports with pinned Lean (`tests/elab/corpus.txt`).

### Files that import Mathlib

Give the folders of Mathlib's module files and of its packages' with `--lean-path`. Tried on 2026-12-21, each a
file of its own beside pinned Lean, whose messages were the same but in the file refused:

| File | LeanForth | Pinned Lean |
|---|---|---|
| one theorem by `exact` (`le_antisymm`), `simp` (a group), `omega`, `ring` | accepted; 18, 20, 25, 28 s; 1.9 to 2.7 GB | 1.0 to 1.7 s |
| one theorem by `linarith`, `norm_num`, `positivity`, `nlinarith` | accepted; 57, 27, 35, 40 s; 2.8 GB | 1.8 to 2.0 s |
| one theorem about a finite sum (`Finset.sum_range_succ`, `ring`), one about `ℝ` (`linarith`) | accepted; 52 and 117 s; 2.9 GB | 1.7 to 1.8 s |
| a structure over a group with `@[ext]`, an instance and two theorems; a theorem with `@[to_additive]` | accepted; 24 and 22 s; 2.1 GB | 1.1 to 1.2 s |
| two recursive `def`s, one structural and one well-founded, each with a theorem (`omega`, `simp`) | accepted; 86 s on a busy machine; 2.2 GB | accepted; not timed |

Mathlib's own source files run too, from Mathlib's folder, checked twice as [above](#files-with-a-module-header):

```
$ cd mathlib4
$ bin/leanforth elab -D autoImplicit=false -D maxSynthPendingDepth=3 --lean-path A:B Mathlib/Order/Nat.lean
```

`A:B` stands for all the folders that hold module files: Lean's own library, `.lake/build/lib/lean`, and the same folder
of each package under `.lake/packages`.

Tried on 2026-12-22 on a machine shared with other work (load 25 to 45 on 10 cores), so CPU seconds are given beside
the wall time. Every declaration of these nine files is accepted, and none is NOT PROVED:

| File under `Mathlib/` | Declarations, and helpers the elaborator made | Imported constants checked | Wall, CPU | Memory |
|---|---|---|---|---|
| `Logic/Function/ULift.lean` | 4 + 4 | 27 | 46 s, 15 s | 1.6 GB |
| `Data/Nat/Cast/Pi.lean` | 4 + 1 | 31 | 54 s, 15 s | 1.6 GB |
| `Algebra/PEmptyInstances.lean` | 2 + 4 | 35 | 45 s, 15 s | 1.7 GB |
| `Data/Int/Cast/Pi.lean` | 4 + 1 | 35 | 40 s, 15 s | 1.6 GB |
| `Algebra/Order/Sum.lean` | 4 | 57 | 41 s, 16 s | 1.7 GB |
| `Algebra/Ring/Centralizer.lean` | 2 + 2 | 86 | 57 s, 18 s | 1.9 GB |
| `Dynamics/FixedPoints/Defs.lean` | 7 + 2 | 83 | 52 s, 17 s | 1.7 GB |
| `Order/Nat.lean` | 5 | 225 | 60 s, 17 s | 1.9 GB |
| `Data/Bool/Set.lean` | 3 + 3 | 281 | 67 s, 19 s | 2.0 GB |

Two larger ones, with `--times` and `--compare`, on 2026-12-22 (load about 24), with all of Mathlib's options. All constants are
Lean's: 437 of 437 (`Mathlib/Order/Basic.lean`), and 25 of 25 and both unsafe ones (`Mathlib/Algebra/Polynomial/Identities.lean`).

| CPU seconds | `Order/Basic` | `Polynomial/Identities` |
|---|---|---|
| declarations, and helpers the elaborator made | 287 + 150 | 7 + 18 |
| the seeds; the imports | 7.7; 7.5 | 7.3; 16.5 |
| Lean's code | 22.2 | 8.7 |
| first check: imported constants; the file's own | 5.4 (2,318); 4.6 | 3.3 (1,301); 1.7 |
| second check: imported constants; the file's own | 206.8 (8,092); 4.9 | 49.9 (5,773); 2.1 |
| in all; wall | 259.5; 379.1 | 89.6; 129.5 |

`Order/Basic` also reports four `wrong as written` attempts: `@[to_dual]` first tries a translation that the kernel
may refuse, and then makes another.

Two files of analysis, whose proofs rest on far more of Mathlib, on 2026-12-22 (load about 20), with the same options: every
declaration is accepted and every constant is Lean's.

| File under `Mathlib/Analysis/` | Constants | Imported constants checked (second check) | CPU, wall | Memory |
|---|---|---|---|---|
| `SpecialFunctions/Integrability/PosLog.lean` | 5 | 44,049 | 1,243 s, 1,482 s | 4.8 GB |
| `Calculus/BumpFunction/SmoothApprox.lean` | 7 | 47,304 | 1,673 s, 2,209 s | 4.9 GB |

One run numbers at most 2^28 (268 million) expressions of imported and own constants; all of Mathlib has 106 million.
A declaration, imported or the file's own, that would pass it is `not checked`, and the reason gives both numbers.
Lean's kernel has no such count: only the memory of the whole process limits it, and only when `lean -M` (`max_memory`) sets a limit,
which it does not by default.

The check of one declaration, imported or the file's own, stops after 1,000,000,000 steps; it is then `not checked` (status 3), never refused as wrong.
Of all of Mathlib's declarations the dearest needs 226 million. For the first check of the file's own declarations the limit follows `maxHeartbeats`,
five steps for each heartbeat, which gives the same number for Lean's default of 200,000 (thousands); set higher or lower in the file, it moves with it,
and Lean's message is `(kernel) deterministic timeout`. Steps are not heartbeats (Lean counts its memory allocations), so near the limit the
two can differ: a file that sets `maxHeartbeats` low can pass here where Lean reports a timeout, and the other way round. This is the kernel's limit; Lean's tactics and elaborator stop close to where they stop in Lean, not always at the same `maxHeartbeats`: seven kinds of declaration that were compared stop at the same value, but three other files need 1 or 2 more here, so LeanForth stops where Lean still passes: the first value that passes is 145 where Lean has 143 (`omega` over `Int`), 123 where it has 122 (`simp`), 201 where it has 199 (induction with `omega`) (2026-12-31). The second check, over the real constants of the imports, always has the 1,000,000,000.
In a file with a `module` header the first check takes the imports without a verdict, and the body of one can reduce without end. The first declaration or question of the file that meets such a one runs out of its steps
(about 13 minutes); after that each later one has at most 100,000,000 (about 80 seconds). So an honest file loses nothing by it, unless one of its declarations has run out already: status 3 in any case.
**A hostile import can still keep `elab` busy, for hours or days:** the second check gives each imported constant the full 1,000,000,000 steps, as right imports can need more than 100,000,000: up to half an hour (an estimate) for each that
is well typed and dear. And no number of steps ends in useful time a definition that grows as it runs, whose every step takes longer than the last. Pinned Lean ends there by its stack. No wrong answer comes of it. With `--all`, `--max-seconds S` ends a file whose own declarations or code run on, and the others go on; without that option nothing does. It does **not** end the check of an *import* that runs on: the process that holds the library makes it, for all files, and has no limit of time (a list of one small and one ordinary Mathlib file with `--max-seconds 12`, 2026-12-26: 252 s, and 20 s with `--separate`; plan row 9.4.9zzl). For files that you do not trust use `--all --separate --max-seconds S`, where the limit holds for all of a file's work, or put `timeout` before the whole command. For a single file set a limit yourself (`timeout 600 bin/leanforth elab ...`): the command is then ended without a report, status 124.
`bin/leanforth check` has a limit of its own, `--fuel` (100,000,000 when it is not given); only `check --olean MODULE --session` has the 1,000,000,000 of `elab`, and takes no `--fuel`.

Most of the time is loading: a file with no theorem at all takes 22 to 27 s. Only the imported constants a
declaration rests on are checked (396 to 7,148 of about 145,000 to 250,000 here).
