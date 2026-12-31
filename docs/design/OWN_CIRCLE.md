# The circle closed, and what Mathlib needs from `build`

Design of 2026-12-31 for branch `tr-own-9` (plan 9.4.9e): slices 4b-2 and 4b-3 of [OWN_SEEDS.md](OWN_SEEDS.md) and slice 3b-4 of [OWN_BUILD.md](OWN_BUILD.md#6-slices) as one package.
What those two pages settle is not repeated here; this one says what is built, in which order, and what is measured. Not reviewed yet.
**M** = measured by a run, **R** = read in the source, **E** = estimated.

## For the owner, in plain words

A Forth that compiles itself closes a circle: the source goes in, the old image compiles it, and the new image is the old one again. We want that for LeanForth:

1. all 2,374 source files of Lean's library go in, and our own `build` makes the module files;
2. from *these* files our own `seeds` makes the seeds, the three files with Lean's elaborator that LeanForth starts from;
3. LeanForth starts from the new seeds and does it all again.

If the new seeds are the old ones to the byte, no program made by Lean is needed for any step *after the first set of seeds*. That first set stays Lean's: somebody has to begin.

| What it shows | What it does not show |
|---|---|
| Our Forth runs Lean's compiler as Lean's own machine code does, on 2,374 files, to the byte | That Lean's compiler is honest or right. A fault that Lean has, we have too |
| The library and the seeds can be made again from the source text, a set of seeds and Gforth alone | That the *first* seeds follow from the text: a change that copies itself into each new set would go round with it (row "origin" of OWN_BUILD.md) |
| Every constant of the library was accepted by our kernel, which is not in the seeds | That a statement says what its text means: this rests on the seeds, as before |

**Nothing changes in what LeanForth starts from.** The known seeds stay the known ones, also for `--final`; that question is yours and stays open (OWN_SEEDS.md, last section).

**Mathlib** is four and a half times as many files, from eight packages with settings of their own. `build` needs a list of the packages for it. The work is E 90 processor hours; the real danger is not the time but *starting again*: today a build that goes on checks all proofs anew, one after another, and that alone would take E 10 hours. Section 3 has the way out, and what of it needs your yes.

## 1. The whole library with one command

`bin/leanforth build Init Std Lean --source T/src/lean -o DIR --as-stage0 -D ...`

| New | How |
|---|---|
| **Several modules** | `bd-library` becomes an Array; the walk over the headers starts from each in turn, in the order given; a module met before is not met again. The report's `asked for:` and the JSON's `library` name them with a blank between (no module's name has one). `--limit` counts over all. The same name twice is no error |
| **`--as-stage0`** | as OWN_SEEDS.md, section 4, has it: `internal-is-stage0` answers what the command line said, from a context record of `src/rt/externs.fs`; set while the line is read, so before the seeds are loaded and Lean's closed term is computed. Each MODULE must be `Init`, `Std` or `Lean` or lie below one, else status 4. It stands in the report, in the JSON and in the beginning of each record, there only when it is on: records made without it stay as they are |

Going on from an earlier build is there since 3b-3 and stays. **Only the option can make a module differ from Lean's shipped one, by the rule in OWN_SEEDS.md, section 3:** a difference is ours until pinned Lean, here, writes the same bytes as we do.
So the list of such modules is made by *pinned Lean alone*: 1,103 of 2,374 files are done and all equal (`Lean.Elab.App` is not among them); the rest runs beside this work (one process, E 0.6 processor hours).

**Memory (E):** the library process 7 to 8 GB at the end, a copy at most 1 GB of its own; 12 GB free are asked before a start, and each process has a limit. **Time (E):** 1.3 to 1.6 hours with two jobs, 2 processor hours.

*Why the trial of 30 December is not simply gone on with:* its LeanForth (03908550c) is 425 commits old, and a record fits only the LeanForth that made it. The 1,045 modules of `Lean` that it accepted would be made again by any newer one; the old program for the last 182 would tell of a program that nobody has.

## 2. The circle

One script, `scripts/own-circle.py OUT`, whose steps are the rounds of OWN_SEEDS.md, section 5. It goes on where it was stopped, and writes one line of JSON a step.

| Step | Command (under `bwrap`: Gforth, LeanForth, the source texts, the seeds of the round, `OUT`; nothing else of the toolchain) | Wanted |
|---|---|---|
| b1 | `build Init Std Lean --as-stage0` on S0 | all 11,870 parts are the shipped ones |
| s1 | `seeds --from OUT/b1` | "2,374 built here"; S1 = S0, index too |
| b2 | `build Init Std Lean` on **S1** | differs from b1 in exactly the modules of pinned Lean's list, and has pinned Lean's bytes there |
| c2 | `check --olean Lean --session` on `OUT/b2`, another process, from nothing | every constant accepted once more; the three axioms, and `sorryAx` where Lean's `Init.Prelude` declares it |
| s2 | `seeds --from OUT/b2` on S1 | differs from S1 only in the records of those modules, each named by `scripts/seed_compare.py` |
| b3, s3 | the same on **S2**, by `--own-seeds` | b3 = b2, s3 = s2 |

- *The comparison with the shipped files is outside the shut-in part.* The script holds a list of their SHA-256, made before the first step, and compares the sums; the steps never see the files.
- *b1 to s1 is the claim* "seeds from our own files"; b2 and c2 are "a build and a check that start from them"; b3 says that the result makes itself again. If S1 is not S0 the script stops: that is a defect.
- *One frozen commit.* Any change of a source of ours makes every record invalid. So: b1 and s1 once early, as soon as the option is there, to find differences; all steps once more on the reviewed head.
- *The sample on S2,* the other engine, and the fault tests are those of OWN_SEEDS.md, section 5.

## 3. Mathlib

### What it needs (M, from the import lines and the Lake files)

| Package | Modules | Options of its own build | Others |
|---|---|---|---|
| Init, Std, Lean | 653, 494, 792 | the four of section 1 | no package name |
| Lake | 6 | the same (R, to be tried) | sources in `src/lean/lake`; no package name |
| batteries | 195 | `linter.missingDocs=true` | |
| Qq, aesop, plausible, LeanSearchClient | 14, 132, 13, 4 | none | |
| importGraph | 35 | none | |
| proofwidgets | 13 | none | `include_str` of ready-made JavaScript (question 4 of OWN_BUILD.md) |
| mathlib | 8,625 | ten: `pp.unicode.fun`, `autoImplicit`, `maxSynthPendingDepth` and seven `weak.linter...` | |

10,976 modules, all with a `module` header.

### The list of packages

`bin/leanforth build MODULE.. --packages FILE.json -o DIR`, in place of `--source`:

```json
{"format": "leanforth-packages", "version": "0.1", "packages": [
  {"roots": ["Init", "Std", "Lean"], "folder": "../lean/src/lean", "options": ["linter.coreInternal=true", "..."]},
  {"name": "mathlib", "roots": ["Mathlib"], "folder": ".", "options": ["autoImplicit=false", "..."]}]}
```

- A module belongs to the package that has the first part of its name among its `roots`; a root stands in one package only, and a module without one is an error before any code runs (status 4).
- `folder` is meant from the place of the file, not from where the build was started. `options` are texts as after `-D`; a `-D` on the command line goes behind them, for every package.
- `name` is what Lake calls the package. It goes into the names of private constants, so into the bytes. The word that hands it to Lean is there (`elab --package`).
- Written by hand, as Lake files are programs. A test holds the one for Mathlib against the pinned Lake files' text. JSON Schema, strict reading, at most 1 MB.
- *In the code:* a package becomes a record `/pack` (name, folder, its real path, options); `--source` and `-D` make one package that takes every root, so there is one way through the build and not two. `source-of`, `this-module`, `record-sources` and `head-said` ask the module's package. The record gets `package`, only when there is a name.

### Several processors

| Work | Who | Mathlib with all below it, E (from the 85 processor hours of [LEANFORTH_TEXT.md](LEANFORTH_TEXT.md), "Time", and ADR 0025) |
|---|---|---|
| Lean's code on a file, first check | a copy a file, `--jobs N` side by side | 75 processor hours |
| reading, checking, writing | the library process, one after another | 10 to 11 |

By the clock: 4 jobs E 19 hours; 8 jobs E 13 (10 processors are 5 cores with two threads each). The library process is busy for 11 of these: *beyond 8 jobs it is the limit*, below that it is not. So helpers for the library's checks ([ADR 0031](../adr/0031-import-checks-in-parallel.md)) are not needed for the first full build. They would also have to run beside copies with a file's code, which its rule D9 forbids.
Memory is the nearer limit: the library process at the end E 14 to 20 GB (ADR 0025), a copy 1.5 to 2.5: of 39 GB, 4 to 6 jobs.

### Going on, for Mathlib

Today a second run believes no check. For Init that is 5 processor minutes; for Mathlib E 10 hours, one after another, before the first new file. Three ways:

| | Gain | Price |
|---|---|---|
| A never stop: one run of 13 to 19 hours | none needed | a crash after 12 hours costs 10 |
| **B `build --kept`**: the proofs that this kernel accepted before are kept, as `elab` does since [ADR 0029](../adr/0029-kept-results.md); definitions and types are always checked | most of the 10 hours (M for the imports of one file: 125 s, then 5.9 s, ADR 0031) | the verdict then rests on the file with the kept proofs, as with `elab`, and the report says so; `--final` believes none. An amendment of ADR 0029, a trust review, and the owner's yes |
| C a saved copy of the process | nearly all | another trusted format; no |

*Recommendation: B, after the first section is measured.* Not built in this package.

### The trial

`Mathlib.Order.Lattice` with all that it imports: 146 files of Mathlib, 228 of its packages, 5 of Lake, over the library of section 1 in the same folder. Wanted: every part Mathlib's own, by the shipped files; and measured: processor time of the copies and of the library process, its memory by constants and by MB of module files, with 2 and with 4 jobs. From that the table above is reckoned anew.

## 4. Slices

| Slice | Has | Tests beside the usual classes |
|---|---|---|
| **A** | several modules; `--as-stage0` | a private `Init` whose `@[term_elab NAME]` names a constant that is no syntax: accepted with the option, refused without; a record of the other kind is not taken over; the option after the modules; `Mathlib` with it: status 4. Faults: set after the seeds are loaded; missing in the record; the second module not walked; a module met twice |
| **B** | `scripts/own-circle.py`, `scripts/seed_compare.py`; first run of b1 and s1 | small doubles: a part that differs on the list, one off the list, one on it that does not differ; a step that failed; going on after a kill |
| **C** | `--packages`, its schema, Mathlib's list; the trial | malformed lists (a root twice, no folder, an unknown member, a number for a name); a file of one package importing another's; options of one not in the other; a changed option remakes that package and what rests on it, nothing else |

After C: Forth review and trust review of A to C together, answers, then all steps of section 2 on that head.

**Trust.** Nothing changes in what the kernel accepts. `--as-stage0` and an option of a package change what a text *means* to Lean's elaborator, never a check; both are told and recorded. A list of packages comes from the user, like a command line; it is read before any file's code runs, and never again.

**Risks.** A difference among the last 182 files of `Lean`, or in the option's effect on other modules than `Lean.Elab.App`. The library process may pass 12 GB with all of `Lean` in it. Machine code or a kept term could answer for `internal-is-stage0` with an older answer: slice A's test asks the running system, not the word alone.
