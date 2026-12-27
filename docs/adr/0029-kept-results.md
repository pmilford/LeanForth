# ADR 0029: proofs of the imports that were checked once are not checked again, until the final run

Approval status: proposed; building asked for by the owner 2026-12-27, merging needs his yes to the page below; gate: import (what a verdict rests on: for the first time on something an earlier run wrote)

It lifts D13 of [ADR 0025](0025-library-checked-once.md) ("No stored results") for the default way of `elab`, and extends the last amendment of [ADR 0024](0024-two-checks-of-a-module-file.md). The snapshot of `check` ([ADR 0020](0020-checked-snapshot.md)) stays as it is.
M = measured 2026-12-27 for this record with a small trial, E = estimate. Nothing of this is built; the trial is a patch on a private copy.

## For the owner, in plain words

**What you would see.** You write a theorem over Mathlib and run `bin/leanforth elab FILE.lean`. The first time it takes as long as today, about two and a half minutes for `New2.lean`, because 13,644 constants of Mathlib and Lean have to be checked. LeanForth then writes down
which *proofs* it has checked. The next run, of this file or of another one over the same Mathlib, believes that list and takes about a quarter of the processor time. When you think the theorem is proved, you run `bin/leanforth elab --final FILE.lean`. That run reads no list and checks everything again.

| `New2.lean`, busy machine, M | processor | by the clock |
|---|---|---|
| first run (fills the list) | 164 and 170 s | 170 and 185 s |
| second run | 42 and 45 s | 46 and 51 s |
| full check, as today (what `--final` costs) | 160 s | 177 s |

On a quiet machine all are shorter: today's full check took 139 s of processor time there, and the second run is E under 40 s.

**What you can rely on, in the default way.** Your own declarations are checked in full, every time. So is every definition, every inductive type and every *statement* of a theorem that they reach. Only the *proof* of an imported theorem can be taken from the list, and only if our kernel accepted that proof, and all that it rests on,
in an earlier run on this machine, and if the module files it came from are still the same to the last byte. The report says how many proofs that were and from which days.

**What you can rely on after `--final`.** As much as LeanForth can give: nothing stored, nothing on trust, a new process, and the verdict from a process that ran none of the file's own code.

**What could go wrong.**

- *Somebody writes a false line into the list.* Any program that you run can write any of your files, and a Lean file can contain a program. I tried it: a module with a false theorem and a list forged to say "checked" gave `False: accepted`, status 0. Both are needed: a forged list over an honest Mathlib only says
  what is true anyway. The full check rejected the same file. This is why the final run exists, and why only a final run should be shown to others.
- *A mistake of ours is remembered.* If a faulty LeanForth accepted a wrong proof, the list keeps it. The list is thrown away whenever the number of the checker's rules is raised, and a final run never sees it.
- *A damaged, cut-off or old list, or one of another Mathlib.* It is not used, one line says so, and the proofs are checked again. I tried a cut-off list and a changed module.

**What is recommended.** Build it, with proofs alone on the list. Keeping definitions as well would save 4 more seconds of 45, but much more would then rest on the list. Three questions are at the end.

## What was measured

Trial: `.claude/work/kept/` below the main checkout (`trial.patch` on 15f0a436b, `trial-kept.fs`, `run.sh`, `arun.sh`, `logs/`). gforth-fast, one process at a time, other test runs beside it (load 11 to 20), so seconds by the clock mean little. The file goes through the way of `elab --all`, as a list of one.

| `New2.lean`, second run | proofs of 13,644 constants | the checking copy | whole run, processor |
|---|---|---|---|
| nothing kept (first run) | checked | 131 and 146 s | 164, 170 s |
| A all kept, but given to the kernel whole | given, not checked | 22.4 s | 59 s |
| B all kept, theorems by their statement | not given | 1.7 to 2.6 s | 36 to 41 s |
| **C proofs kept, definitions, types and statements checked** | not given | 6.1 and 6.6 s | 42, 45 s |

- The same verdicts and the same three axioms in all of them. Of 13,644 constants 2,100 are left when the proofs are not followed.
- The same theorems in a file with a `module` header (`New3.lean`), C: status 0, the same axioms, 44 s of processor time, all with the second check.
- **What identity costs.** `New2` reads 2.46 GB of module files. Hashing them with `murmur64a`: 1.5 to 2.1 s. SHA-256 (`src/lib/sha256.fs`): 65 to 75 MB a second, so E 35 s for these and E 105 s for all 7.6 GB that Lean, Mathlib and its packages have (34,779 files).
  Asking the system for size, times and number of all 34,779 files: 0.10 s. The keys of `New2`'s modules from the hashes: 0.02 s.
- **A constant's own fingerprint**, over its text, would need each constant written out: E 13 s for `New2` in every run (REPORT-3: 11 % of 120 s). It would survive an update of Mathlib. Not proposed now.
- **A rule that looked needless is not.** Of 577,523 uses of one constant by another in `New2`, 10 go to a module that the user's module does not import. All are theorems that Lean makes on demand (`Ne.eq_1`, `Filter.Tendsto.eq_1`), present in several modules (K4).
- **Leaving out proofs can change an answer.** The kernel may unfold a theorem. `V.lean` (a recursion over `Nat.lt_wfRel.wf`, closed by `decide +kernel`) is right for Lean and for today's `elab`; the trial's first copy, which had statements only, *refused* it, status 1. A counter in the kernel's word that asks whether a constant has a body to unfold (the only such place I found) noticed it (2 times), and
  counted 0 for `New2` in that copy. So the counter is part of the design (K6).
- **An assumed slot records no uses** (`ks-assumes!`): with A and B the kernel's own list of axioms was empty below a kept definition. C has no such slot in the process that gives the verdict.

Not tried: lists with several processes, two runs at once, a full disk, SHA-256 with the system's record of a file, Physlib, the checking engine, whether honest Mathlib files often ask for a proof.

## Decision

### What is kept

- **K1 Only proofs.** A *row* belongs to a theorem of a module: *a LeanForth of this verdict version accepted this theorem, and every constant it rests on, on that day; of axioms they use at most these* (`propext`, `Classical.choice`, `Quot.sound`: three bits). Everything else that a file reaches is checked in every run:
  definitions, opaque constants, inductive blocks, axioms, the base, and the statement of each theorem.
  A kept theorem is given to the kernel by its statement, as an axiom of that type. The kernel's rules do not change. To know less can make it refuse, never accept.
- **K2 What may become a row.** Only an imported theorem whose slot the kernel *accepted*, without a warning, in a check over the imports' real constants (the second check of ADR 0024, and the check of a clean process of ADR 0025). Never: one that the first check assumed; one checked with `--trust-imports`; a refused, exhausted, undecided or
  relaxed one; one that rests on another axiom or on `sorry`; a declaration of the file itself. A row is written for the very object that stands in the module's data, found by its address and not by its name.
- **K3 The key of a module** is the SHA-256 of its name, the SHA-256 of each of its parts (`.olean`, `.olean.server`, `.olean.private`) and the keys of the modules it imports, in their order. So one changed byte in a module changes its key and that of every module above it. A row is a place under a key: the constant's number in the module. Names are not needed.
  `.ir` files hold code and no constant, and are not in it.
- **K4 All that it rests on is in the key.** A row is written only when each constant that the theorem's check used or looked up (`ks-deps`, `ks-looked`) is in the module itself or in one that it *imports*, directly or not: that very object, or a theorem equal to it, proof included (`one-declared?`, ADR 0025 B-e). And when each of these is itself
  accepted in this run or kept. Else a module could name a constant that only another module of today's file supplies, and tomorrow's file would supply another.
- **K5 When rows are used.** The file's imports must be one view (ADR 0025, B-c) without two different constants of one name, and without two proofs of one theorem over different axioms; and no declaration of the file may have the name of an import that it does not see (the twins of ADR 0024: the file's theorem must not be proved by an import that rests on the import's own, and behind a kept proof that is not visible).
  Otherwise no row is used for that file. (No two modules of Mathlib have the first two.) The rule R6 of ADR 0024, that the two parts of a module agree, is asked as today.
- **K6 When a proof is asked for after all.** `lf-whnf-decl-delta` (`src/kernel/whnf.fs`) gets a note: "the body of this constant was asked for, and it is a kept theorem". It changes no answer. The note matters:
  - in the first copy of a file without a `module` header, always: Lean has the proof there, so its code could have got another answer. (With the header Lean has none either.)
  - in the checking copy, when something was refused. What was accepted stays accepted.

  Then the file is done again from its beginning, and the theorems noted, with all their proofs rest on, are given and checked whole. After the third time nothing is kept for this file. The report counts it. So a wrong refusal costs time and is never told.

### Who writes, who reads

- **K7 One way for one file and for many.** `elab FILE` becomes a list of one: the *clean* process loads the seeds, reads the modules and the store, and runs no code of any file. The first copy runs Lean's code; the second checks (ADR 0025, D1, D8, D9). So a plain `elab` gets the stronger way, which today only `--all` has: no verdict comes from a process that ran the
  file's code. The first copy of a file without a header takes its imports unchecked, as that of a file with one does; it is no verdict. (Today `--all` checks them twice for such a file.) Lean's messages still appear while the file runs.
- **K8 Only the clean process writes the store.** It adds its own rows (the library's constants, ADR 0025 B-b) and those that a checking copy sends with its report. The first copy sends none: whatever it says of rows is not a line of the format. The store is read before the first file's code starts, so no file of a run can change what another file of that run believes.
- **K9 What that does not stop.** Code in a file runs as you. It can write the store afterwards, or leave a process behind that does, and the *next* default run would believe it. No check inside the store helps: whoever can write the file can also make its check sum. The same code can change LeanForth's own source, the seeds or a module file; that is so today, and `--final` cannot help
  against changed source either. So: the default way is for files whose authors you trust not to deceive you; a stranger's file belongs in a separate account or a container, and there in a final run.
- **K10 Cheap things that help.** (1) The final run. (2) In each run some kept proofs, chosen by the clock, are checked again: one in a hundred, E 1 s for `New2`. If one is refused, the run ends with status 5, says which, and the store is not used any more. It finds a mistake of ours sooner or later; against a forged line it is weak.
  (3) The report names the store and its days. Not proposed: to forbid the first copy to write that folder by Linux's Landlock. It can only allow folders, not forbid one, so the file's code would no longer behave as in Lean.

### The store

- **K11 Where.** `${XDG_CACHE_HOME:-~/.cache}/leanforth/kept-VERSION.bin`, or the file that `LEANFORTH_KEPT` names. Tests, planted faults and `scripts/` always name their own. A checkout with uncommitted changes neither reads nor writes the common one: a half-made kernel must not teach it.
- **K12 Form.** A file of `src/lib/sections.fs`: a header and sections, each with its SHA-256, all read into memory and checked before one row counts. The header has the store's format, the verdict version, a *kept version* (raised when `src/bridge` or the module reader changes what the kernel is given; `scripts/check-verdict-version.py` will watch those files too), the
  allowlist's version, and as texts Gforth's version and Lean's githash. If any differs from this run's, the store is not used.
- **K13 Size.** For each module about 300 bytes (its key, and for three files the SHA-256 and the system's record), for each constant 3 bytes (one for "accepted" and the axioms, two for the day): E 5.7 MB for all of Mathlib (10,976 modules, 797,294 names); reading and checking it E 0.08 s. The trial's store, one byte a constant, was 86 KB after `New2`.
  Modules of an older Mathlib stay until the file passes 64 MB; then only the modules of the running list are written again.
- **K14 The files' SHA-256 is computed once.** The store remembers for each part the device, file number, size, and both times of the system (last written, and last changed in any way, which programs cannot set back). If all are as they were, before and after the reading, the remembered SHA-256 counts; else it is computed again. One that was changed within two seconds of the store's
  writing is not remembered. So the first run over a Mathlib pays E 35 s to 105 s once; the clean process can do most of it while it waits for the copies.
  `murmur64a` in every run would need no such record, but one can construct two files with the same value. A prepared package could then take over the rows of its honest version.
- **K15 Writing.** The store is read again, the new rows are joined to it, and it is written under a name with the process's number and then renamed over the old one. Two runs at once: the later one wins, and at worst some rows of the other are lost and checked again. A list writes every ten minutes, so a stop in the middle no longer loses the library. If the disk is full or the
  folder cannot be written: one line, `the checked proofs could not be kept: REASON`; verdict and status stay.
- **K16 Anything wrong with the store** is one line, `kept results not used: REASON` (damaged; of another verdict version; of another Lean; not readable), and the run goes on as if there were none. It is never a reason to refuse, and never one to accept.

### What the user types and reads

| Command | Stored results | For |
|---|---|---|
| `elab FILE`, `elab --all LIST` | read and written | working on proofs; **the default** |
| `elab --no-kept ...` | neither | a whole library: nothing stored, but the files of a list share what this run checked |
| `elab --final FILE`, `--final --all LIST` | neither | the final run |
| `leanforth kept` | shows where, how large, how many proofs, from which days | |
| `leanforth kept --remove` | deletes that file and unfinished ones beside it, by name | |

- **K17 `--final`** means: nothing stored is read or written; every file by a process of its own, started anew, as with `--separate`, and in it the checking copy that ran no code of the file; nothing on trust (`--trust-imports` beside it: status 4); no `--resume`; `--strict-axioms` is on, so a proof with `sorry` gives status 6. `--final --checked` also uses Gforth's checking
  engine, E two and a half times as long. (ADR 0025 has reserved the word for `--all`.)
- **K18 Words** (numbers are examples). Default:

  ```text
  my_sin: accepted; axioms: propext, Quot.sound, Classical.choice; uses 1997 imported constants, 1540 checked in this run, 457 proofs kept from 2026-12-27
  accepted: 2 declarations; refused: 0
  imported constants: 2100 reached; 1610 checked in this run; of 490 theorems the statement was checked now and the proof in earlier runs, 2026-12-27 to 2027-01-03
  development run: 490 kept proofs were believed. For the final check: elab --final FILE
  ```

  Final: the first line `FINAL RUN: nothing stored was read`, and each declaration `all checked in this run`, as today.
  `uses` counts what was reached; what is only behind a kept proof is not counted, so the number is smaller than in the final run.
- **K19 JSON** (new fields, all optional in the schema): in the summary `"final": true` or `false`, always there; `"importedKept"`, `"keptFrom"`, `"keptTo"`, `"keptFile"`, `"keptNotUsed"` (the reason), `"proofsAskedFor"`; in a declaration `"importedKept"`. The schema refuses `"final": true` beside an `importedKept` other than 0. `importedChecked` counts only this run's.
- **K20 Status 0 in the default way too.** Each proof was accepted by this kernel under the same rules, only earlier; ADR 0020 decided the same for snapshots. It is not like `--trust-imports` (6), where nobody ever checked the proof. A status of its own would have to be treated as success by every script that is used while proofs are developed, and so would soon mean nothing.
  Who needs a final result asks for `--final`, whose 0 means what 0 means today, or reads `"final"`. This changes the meaning of 0 that `docs/user/ELAB.md` gives ("in this run"), so it needs the owner's yes.

### Axioms

The report's axioms of a declaration are those met on the walk over its slots, joined with the bits of each kept theorem met. An axiom of the kernel that is neither listed nor a kept theorem's statement makes the declaration NOT PROVED. (`--trust-imports` already tells the two apart, `believed.fs`.)

### What stays exactly Lean

What Lean's code is told is the same as with today's check, by K6. Verdicts and statuses are meant to be those of the final run without `--strict-axioms`; K5 and K6
close the ways in which I found that they could differ. The review should look for another. No row speaks of a file's own
declarations: they are checked every time.

### With the conversion of Mathlib

A section is run as Lean's file and as LeanForth text. Both import the same built modules, so both use the same rows, and the first of them fills the store for the second. After a change of LeanForth's code the rows stay as long as neither version number is raised. What a second run of a list saves is the library's part: 4,161 of 8,069 s in the 100-file run
of 2026-12-24; how much of that is proofs is not measured (in `New2`: 95 %).

## The words

| New | Rests on |
|---|---|
| `src/bridge/kept-store.fs`: the file read, joined, written; E 130 lines | `sections-open`, `-read`, `-add`, `-write`, `-field!` (`sections.fs`); `slab-zeroed`; `memo!`, `memo@`; `outcome-steps` |
| `src/bridge/kept.fs`: a module's key, its place in the table, what a module reaches, which slots become rows, `kept? ( cinfo -- flag )`; E 150 | `sha256-init`, `-update`, `-final`; `file-stat`; `bits.fs`; `mp-modules`, `md@`, `mp-seen-each`, `import-number`; `ks-deps`, `ks-looked`; `one-declared?` |
| `src/lib/process.fs`: `stat-changed`, `stat-which@`; E 4 | `/stat` has the fields |
| `cl-stated!` (closure.fs) and the export of a theorem by its statement; E 20 | `as-axiom` (recheck.fs). The *object* stays the real one; only what is written differs, so `slot-real?` and `replaced.fs` need no exception (the trial put another object in its place and needed one) |
| the note of K6 in `whnf.fs`, E 5, and the rounds in `elab-all.fs`, E 40 | `again-begun`, `set-apart` |
| report, JSON, switches, `leanforth kept`; E 120 | `believed.fs`'s counting, `cli/tally.fs` |

E 470 lines of Forth, of which E 170 carry trust: K2, K4, K5, the key, and the axioms' bits. No new general helper: a set of bits for each module and the reachability over imports are `bits.fs` and one loop.

## Slices

1. **`bin/leanforth elab --final FILE.lean`.** One file by the two copies; the first copy of a file without a header takes its imports unchecked and by statement; the note and the rounds of K6. No store. Useful alone. *Evidence:* the corpora of `test-elab` and `test-elab-modules` with equal reports in the old and the new way; `V.lean`; 100 files
   of Mathlib, and in how many of them a proof was asked for. If that is more than a few in a hundred, the rounds are designed again before slice 2.
2. **`bin/leanforth elab --kept FILE.lean`**, asked for by the switch: K1 to K6, K11 to K16, one file. *Evidence:* first, second and final run of `New1`, `New2`, `New3`; all attack files below.
3. **`bin/leanforth elab --kept --all LIST --jobs 4`** and `leanforth kept`: the library process uses and fills the store, writes every ten minutes; two lists at once. *Evidence:* the 100 files twice, the reports equal but for the counts, and the time.
4. **The default turned over** after the owner's yes: `elab FILE` keeps, `--no-kept`, the checks by chance of K10, status and texts in `ELAB.md`; `scripts/mathlib-survey.py`, the arena and the done checks say `--final` or `--no-kept` by name.

## Tests, faults, attacks

*Classes.* Pass and fail with every outcome: a row used; not used for each reason of K16; each kind of constant that is never kept (K2). Malformed: each section cut, longer, with a wrong sum, a number of rows other than the module's. Interfaces: the fields against the schema; `--final` beside each switch it refuses. Workflows: first, second, final; a list; the
conversion's pair. Resources: a full disk (a small file system), a folder that cannot be written, a store over 64 MB. State and rollback: ended while writing; two runs at once, 20 times; an old store survives a failed write. Regressions: reports of the old corpora unchanged with `--final`. A model in Python computes the key of a module and compares.

*Planted faults:* a row for an assumed slot; for a refused one; for a file's own theorem; K4 not asked, or asked of uses and not of look-ups; the key without the imports, without one part, without the name; the verdict version not compared; the sum not compared; the axioms' bits dropped; a kept statement counted as a true axiom, and the reverse; the file's twin not asked (K5); the note never set;
the note ignored in the first copy; the store read after a file's code has begun; `--final` reading the store; the second look at a file's times left out.

| Attack file | Must give | Trial |
|---|---|---|
| a module changed after it was kept, the one above it not | rows of both gone, checked again | the rows were not used |
| one theorem of a module replaced by a false one of the same name | `rejected`, the import named | so |
| a false import *and* a store forged to say it was checked | default: accepted (K9, said openly); final: `rejected` | **both so** |
| a store cut off | one line, checked again | so |
| a store of another Mathlib, verdict version, Lean | no row, or one line | not tried |
| a module that uses a name it does not import; two files that each supply another constant of that name | no row for it (K4) | not tried |
| the attack of ADR 0025 (`n := 1`, `n := 2`, `X := n`), the second file over the first one's store | refused as today | not tried |
| a file's own theorem with the name of an import it does not see, proved by a kept theorem that rests on that import | refused as today (K5) | not tried |
| a proof kept with `sorry` below it | never kept; NOT PROVED | not tried |
| a file whose code writes the store while it runs | no effect on this run or list | not tried |
| a module file with its old size and write time put back | the change time differs: hashed again | not tried |

## Rejected alternatives

- **Definitions kept too (A, B).** 4 s less for `New2`. The process that gives the verdict would then hold slots that no kernel judged in this run, with shapes of inductive types and flags taken from the file and without their uses. If lists show that definitions are a large part, this can be asked again.
- **The snapshot of `check`.** 424 s to load, with its export.
- **Only path, size and time, without the contents.** Fast, but a copied or restored Mathlib would count as new, and the rows would speak of files and not of what is in them.
- **A signed store.** The key would lie beside it, readable by the same programs.
- **Status 8 for the default way.** K20.
- **The final run compares with the store afterwards.** It would find a wrong row, but then "reads nothing stored" is no longer simply true.

## Questions for the owner

1. **May the default run say `accepted`, status 0, when proofs of the imports were checked in an earlier run and not in this one?** *Recommended: yes*, with the words of K18, which say it in every report, and `--final` for what you show to others.
2. **A final run of a whole library.** With a process for each file it is E 750 processor hours for all of Mathlib, because each file checks its imports again; `--no-kept` is E 93 and also reads nothing stored, but the files share what that run checked. *Recommended:* `--final` for your own files and short lists, `--no-kept` for the whole library, and a report says which it was.
3. **Shall `--final` fail (status 6) when a proof still has `sorry` or an axiom of its own?** Lean gives 0 there. *Recommended: yes*: a final run is asked for when you think the theorem is proved.
