# ADR 0029: proofs of the imports that were checked once are not checked again, until the final run

Approval status: proposed; building asked for by the owner 2026-12-27, who also accepted K20 (the default way says `accepted`, status 0, over kept proofs) that day; first review "go with changes", its findings F1 to F7 worked in below; second look "go with changes for slice 2", its S1 to S4 worked in; slice 1 merged with his yes of 2026-12-27, slices 2 and 3 (the switch `--kept`, alone and with `--all`) **accepted** on 2026-12-28 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Kept proofs, module files, the converter and faster runs merged (2026-12-28)"); slice 4, the default turned over, is **built, default off; it waits for faster runs and the owner's yes** (2026-12-28); gate: import (what a verdict rests on: for the first time on something an earlier run wrote)

It lifts D13 of [ADR 0025](0025-library-checked-once.md) ("No stored results") for the default way of `elab`, and extends the last amendment of [ADR 0024](0024-two-checks-of-a-module-file.md). The snapshot of `check` ([ADR 0020](0020-checked-snapshot.md)) stays as it is.
M = measured 2026-12-27 for this record with a small trial, E = estimate. Nothing of this is built; the trial is a patch on a private copy.

## For the owner, in plain words

**What you would see.** You write a theorem over Mathlib and run `bin/leanforth elab FILE.lean`. The first time it takes as long as today, about two and a half minutes for `New2.lean`, because 13,644 constants of Mathlib and Lean have to be checked. LeanForth then writes down
which *proofs* it has checked. The next run, of this file or of another one over the same Mathlib, believes that list and takes between a quarter and three quarters of the processor time (the table). When you think the theorem is proved, you run `bin/leanforth elab --final FILE.lean`. That run reads no list and checks everything again.

| Processor time, M (the clock says about the same) | first run, fills the list | second run | full check, as today |
|---|---|---|---|
| `New2.lean`, your small theorem | 113 s | 47 s | 139 s (earlier, less beside it) |
| `Mathlib/FieldTheory/SeparableClosure.lean` | 549 s | 123 s | 550 s |
| `Mathlib/Order/Monotone/Basic.lean` | 44 s | 31 s | not run |

The machine was shared with other work; earlier the same day, with more beside it, `New2` took 164 and 170 s first, 160 s in full.

**How much it brings** depends on how much of Mathlib a file reaches. Only the checking of imported proofs gets faster: for `SeparableClosure` from 434 s to 19 s. Reading the modules, Lean's own code and the check of the file's own declarations stay. A file low down in Mathlib has few proofs below it, so it gains little; one high up gains most of its time.
For the conversion that means: within *one* list the files share the checked library already today; what is saved is that part in every *later* run over the same Mathlib. In the 100-file run of 2026-12-24 that was 4,161 of 8,069 s, so a second such run would take E half the time.

**What you can rely on, in the default way.** Your own declarations are checked in full, every time. So is every definition, every inductive type and every *statement* of a theorem that they reach. Only the *proof* of an imported theorem can be taken from the list, and only if our kernel accepted that proof, and all that it rests on,
in an earlier run on this machine, and if the module files it came from are still the same to the last byte. The report says how many proofs that were and from which days.

That holds also when a module file is *wrong* and nobody touched the list: a wrong proof was refused when it was looked at, so it is not on the list, and neither is a proof that rests on something outside its own imports. (The first version of this design had a hole there, which the review found with a real example; it is closed below.)

**What you can rely on after `--final`.** The safest run that LeanForth has: no result of an earlier run is read, nothing is on trust, each file has a new process, and the verdict comes from a process that ran none of the file's own code.

**Files that change (your question about SHA-256).** Yes: every run computes the SHA-256 of every module file it reads, from the very bytes it then uses; all of `New2`'s 2.5 GB take E 1.6 s, as Linux has a fast SHA-256 of its own. One changed byte in a module, and nothing on the list counts for that module or for any that imports it. LeanForth's own source and seeds are hashed too, so a changed LeanForth starts with an empty list.
A SHA-256 finds every *changed file*, by accident or on purpose, as long as the program that computes and compares it is honest. It cannot help against a program that runs as you and changes the list together with the file, or LeanForth itself. Only a comparison on another machine can: for that the final run writes the list of all files it rested on, each with its SHA-256, and prints one number over the whole list.
A second final run on another machine, over the same files, must give the same number and the same count of files. On the same machine the number proves nothing.

**What could go wrong.**

- *Somebody writes a false line into the list.* Any program that you run can write any of your files, and a Lean file can contain a program. I tried it: a module with a false theorem and a list forged to say "checked" gave `False: accepted`, status 0. Both are needed: a forged list over an honest Mathlib only says
  what is true anyway. The full check rejected the same file. This is why the final run exists, and why only a final run should be shown to others.
- *A mistake of ours is remembered.* If a faulty LeanForth accepted a wrong proof, the list keeps it, but only for that LeanForth: any change of its source starts a new list. The price is one full run after each change. A final run never sees the list.
  **The code of any Lean file that you run can do it, also in a run without the list,** and the effect lasts: every later run in the default way can be spoilt, until you delete the list or until LeanForth or the modules change. `--final` is not touched by it.
- *Status 0 can rest on an earlier day.* In the default way it means: accepted, with proofs believed that were checked before. Only the text of the report (or `importedKept`) tells such a run from a full check.
- *Your own file damages the list by mistake.* The next run then does not use it, or stops and names the file when it is no list any more. The file's code cannot write the list through LeanForth's words (K10, built with slice 4).
- *A damaged, cut-off or old list, or one of another Mathlib.* It is not used, one line says so, and the proofs are checked again. I tried a cut-off list and a changed module.

**What is recommended.** Build it, with proofs alone on the list. Keeping definitions as well would save E 4 more seconds, but much more would then rest on the list. What was decided on 2026-12-27 is at the end.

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

**Files of Mathlib itself (measured after the review).** The review saw hardly any gain for three such files (39 and 40, 99 and 101, 76 and 72 s). The reason was a gap in the trial, not in the design: for a file whose module Lean has built, it is the *clean process* that checks the library (`library-plan`), and the trial used rows only in the checking copy. `New2` has no built module, so there it did not show. With the rows used in both, M:

| Load 5 to 6 | first run | second run | the library's check in the clean process | the checking copy |
|---|---|---|---|---|
| `SeparableClosure`, 26,198 constants, 19,101 theorems kept | 549 s, clock 486 | 123 s, clock 105 | 434 to 18.5 s | 32 to 23 s |
| `Order/Monotone/Basic`, 1,619 theorems kept | 44 s, clock 30 | 31 s, clock 29 | 14.8 to 1.5 s | 2.1 to 2.1 s |
| `New2`, 8,431 theorems kept | 113 s, clock 113 | 31 s, clock 31 (47 with K6a) | nothing to do | 86 to 4.1 s |

- The full check of `SeparableClosure` with today's plain `elab`, right after them: 550 s, status 0 (444 s in the done check of 2026-12-27, less beside it).
- `V.lean` with K6a: the first run is right, status 0. The second, over its rows, is refused by the checking copy with the note set (once): exactly the case for K6's second look, which the trial does not have.
- In both Mathlib files each declaration has the same verdict and the same axioms in the first and the second run (67 and 139 declarations; axioms seen joined with those of the rows).
- The first run of `New1`, `New2`, `New3` above is of the same day with load 11 to 20; compare only within one table.

Not tried: lists with several files or processes, two runs at once, a full disk, SHA-256 in the trial's key (it has `murmur64a`), the record of way 3, Physlib, the checking engine, how often honest Mathlib files need the second look of K6: in these the kernel asked for kept or axiom bodies 90 times (`SeparableClosure`), and nothing was refused.

## Decision

### What is kept

- **K1 Only proofs.** A *row* belongs to a theorem of a module: *this very LeanForth accepted this theorem, and every constant it rests on, all of them within these bytes; of axioms they use at most these* (`propext`, `Classical.choice`, `Quot.sound`: three bits). Everything else that a file reaches is checked in every run:
  definitions, opaque constants, inductive blocks, axioms, the base, and the statement of each theorem.
  A kept theorem is given to the kernel by its statement, as an axiom of that type. The kernel's rules do not change. To know less can make it refuse, never accept.
- **K2 What may become a row.** Only an imported theorem whose slot the kernel *accepted*, without a warning, in a check over the imports' real constants (the second check of ADR 0024, and the check of a clean process of ADR 0025). Never: one that the first check assumed; one checked with `--trust-imports`; a refused, exhausted, undecided or
  relaxed one; one that rests on another axiom or on `sorry`; a declaration of the file itself. A row is written for the very object that stands in the module's data, found by its address and not by its name, or for a theorem equal to it, by K4's rule.
  **The axioms of a row** are those of its own walk *joined with the bits of every kept theorem on that walk*: a theorem checked today over a proof kept yesterday must hand on yesterday's `propext`. A kept statement met there is no axiom; any other axiom outside the three means no row.
- **K3 The key of a module** is the SHA-256 of its name, the SHA-256 of each of its parts (`.olean`, `.olean.server`, `.olean.private`) and the keys of the modules it imports, in their order. So one changed byte in a module changes its key and that of every module above it. A row is a place under a key: the constant's number in the module. Names are not needed.
  `.ir` files hold code and no constant, and are not in it.
- **K4 Only what is closed.** In the process that writes, every library slot, definitions, types and axioms too, gets a bit for each module that has the constant: *closed there*. The constant of slot `d` is closed in module `M` when the kernel accepted it and, for each constant that its check used or looked up (`ks-deps`, `ks-looked`), `M` or a module that `M` imports, directly or not, has
  - **that very object**, or a theorem equal to it in everything, proof included (`one-declared?`, ADR 0025 B-e), and
  - has it **closed there**: asked of the module where it was found, not of the one where the slot's own object came from.

  The members of an inductive block are closed together or not at all. A kept theorem that is used is closed in the module of its row. Only a closed theorem becomes a row, in each module where it is closed. So everything below a row, down to the last definition, lies in bytes that its key contains.
  The version of this rule before the review asked only whether each used constant was in the module's imports and *accepted*; that one could itself rest on a constant that some other module of the day's file supplied. The reviewer got `False: accepted`, status 0, in this way from a store that nobody had forged (`A1.lean`, then `B2.lean`, below). With the bit in the trial `A1` writes no row and `B2` is refused, M.
  *Why not the very object alone,* as the review proposed: it is right, but the bit spreads upwards. For `Mathlib/FieldTheory/SeparableClosure.lean` 54 of 1,574,552 uses go to another module's object, and through them 3,045 of 19,101 theorems get no row, M: a sixth would be checked again in every run. With the equal theorem asked in its own module, as above, it is 0 of 19,101, and 0 of 8,431 for `New2`, M; the cost is 0.15 s. The review's objection to the equal theorem, that *its* needs were met in another module's imports, is met by asking each module separately. The second look should attack this sentence first.
- **K5 When rows are used.** The file's imports must be one view (ADR 0025, B-c) without two different constants of one name, and without two proofs of one theorem over different axioms; and no declaration of the file may have the name of a constant that it does not see, asked over *all* modules of the closure, those that Lean left out too (the twins of ADR 0024: the file's theorem must not be proved by an import that rests on the import's own, and behind a kept proof that is not visible).
  And **every proof of a theorem that has two unequal proofs in these modules must have a row, or be accepted in this run**; else no row is used for the file (S1 of the second look). Without this the default way accepted `C3.lean` where the full check refuses it: a module `R` proves `L2` rightly, another, `W`, wrongly, and `MR` has `T2 := L2` over `R`. The full check takes one of the two proofs for the name, here the wrong one; behind the kept `T2` nobody looked.
  The list of such theorems is there already (`mp-proofs-compared`); for `New2`'s modules it has 13 names (counted by the reviewer), so to check them once costs almost nothing (*not so: amendment 1 below*), while "no row whenever the list is not empty" would switch the whole thing off.
  Otherwise no row is used for that file. (No two modules of Mathlib have the first two.) The rule R6 of ADR 0024, that the two parts of a module agree, is asked as today.
- **K6 When a proof is asked for after all.** `lf-whnf-decl-delta` (`src/kernel/whnf.fs`), the only place that reads a body to unfold it, gets a note: "the body of this constant was asked for, and it is a kept theorem". It changes no answer of the kernel. The note matters only where the kernel's answer over kept statements was **anything but accepted**: refused, out of steps or memory, not supported, unknown; each of them can come from the missing proof (S4). There are two places: a checking copy, and the clean process when it checks an import's
  definition or statement. (What was accepted stays accepted.) Then that check is done again with the theorems noted, and all that their proofs rest on, given and checked whole; for a file, its checking copy alone is made again. After the third time no row is used for this file. So such an answer costs time and is never told, and **no code of a file runs a second time.**
- **K6a The first copy uses no rows at all.** It runs the file's code, and that code may look: Lean's `Kernel.whnf` unfolds an imported theorem in a file without a header, and in a file with one after `import all`. So it gets what Lean has there: with a header what the file's Environment holds, as today; without one the proofs whole. In both cases the imports are taken unchecked, as this copy gives no verdict. The price, `New2`'s second run, M: 47 s of processor time in place of 31 s, as all 13,644 constants are written out for this copy; a file with a header does not pay it.
  *A cheaper way for later*, only if slice 2 shows that it works: the copy begins with statements; when the note is set while the kernel answers a question of the file's code, that answer is thrown away before the code hears it, this copy goes over to whole proofs, and the same question is asked again. No code runs twice there either.
- **K6b A file with an error**, the usual file while a proof is being written. ADR 0025 lets a list's quick report stand only when the whole file is accepted; else the file is checked once more, with all its imports. In the default way that second check uses the rows too: it does again what *this run* took from its own library, not what the store says. Without this every run of an unfinished `New2` would cost
  the full time. What follows, and `ELAB.md` says it: the *words* of a refusal can differ from the final run's; that something is refused cannot, by K6.

### What the default way promises when a module file is wrong

Nobody forged the store, but one of the module files is not what Lean would have built: a build with `debug.skipKernelTC`, a damaged download, a prepared package. Then, if LeanForth itself is right and no two files have one SHA-256:

- **A declaration that the default way accepts, the final run accepts too, within the same limits** (but for status 6, K17, which the default report shows as NOT PROVED). The final run does more work, so it can end at a limit of steps, memory or time (status 3) where the default way did not; it then says so and refuses nothing. A row says of one theorem: *these very bytes, the module's and those of all it imports, contain a proof of it that our kernel accepted, and contain everything which that proof rests on.* A theorem whose proof is wrong was refused on the day it was checked, and has no row. One that rests on something outside its own imports has none either (K4). If one byte
  below it changes, the key is another one and the row is not found. Where the file's modules hold a second, other proof of a theorem, that one must be right too (K5), as the final run may take either.
- **It does not promise that the module is right.** A wrong constant that nothing in your file reaches is never looked at, in the default way as in the final run.
- **It says nothing of a file that was changed while LeanForth runs,** beyond this: the key is made of the bytes that were *used* (K14), so a row can never stand under the key of other bytes.

What breaks the promise is what the page says: a store or a LeanForth that somebody changed (K9), or a mistake of ours that accepted a wrong proof (K12 forgets it at the next change of LeanForth).

### Who writes, who reads

- **K7 One way for one file and for many.** `elab FILE` becomes a list of one: the *clean* process loads the seeds, reads the modules and the store, and runs no code of any file. The first copy runs Lean's code; the second checks (ADR 0025, D1, D8, D9). So a plain `elab` gets the stronger way, which today only `--all` has: no verdict comes from a process that ran the
  file's code. The first copy of a file without a header takes its imports unchecked, as that of a file with one does; it is no verdict. (Today `--all` checks them twice for such a file.) Lean's messages still appear while the file runs.
  *What changes for plain `elab`*, each a line in `ELAB.md`: a file whose code ends the process early (`#eval IO.Process.exit 0`) no longer gets the list of what was accepted before, only "stopped" (status 2 as before); a file with a module that cannot be read is refused whole; the counts of imports not reached go; a file with a header whose code makes a second Environment by `importModules` is accepted where today it is
  "not supported". *What must stay on today's way:* `--trust-imports`, and a system where the process cannot be closed to others (`process-dumpable!` fails): there plain `elab` does as today, with no store, and says so in one line.
- **K8 Only the clean process writes the store.** It adds its own rows (the library's constants, ADR 0025 B-b) and those that a checking copy sends with its report. The first copy sends none: whatever it says of rows is not a line of the format. The store is read before the first file's code starts, so no file of a run can change what another file of that run believes.
- **K9 What that does not stop.** Code in a file runs as you. It can write the store afterwards, or leave a process behind that does, and the *next* default run would believe it. No check inside the store helps: whoever can write the file can also make its check sum. The same code can change LeanForth's own source, the seeds or a module file; that is so today, and `--final` cannot help
  against changed source either. So: the default way is for files whose authors you trust not to deceive you; a stranger's file belongs in a separate account or a container, and there in a final run.
- **K10 Cheap things that help.** (1) The final run. (2) The report names the store and its days. (3) **A guard against accidents**, E 15 lines, in slice 3: while a file's code runs, our words that open a file for writing (`IO.FS.Handle.mk` in each of its modes but reading), rename a file or remove one refuse the store, its unfinished copies and its folder's entry, with the other refusals of `elab` (`not supported`, status 2), so an attempt is seen. *(Built with slice 4, wider and as Lean's error "permission denied": amendment 5 there.)*
  They compare *device and file number*, not the path's text, and they ask before the file is opened, since opening for writing already empties it.
  **It is no protection against a file made to deceive.** What gets round it: the same file opened in an editor or built with `lake`, where real Lean runs its code with all your rights and without our words; `unsafe` code that writes into LeanForth's own memory; another program of yours that swaps the file between our question and the opening; and any other program that runs as you.
  Not in the first version: to check one kept proof in a hundred again by chance. It would find a mistake of ours sooner or later, but it needs K6's second look before it may say anything, and K12 already forgets the store at each change of LeanForth. Not proposed: Linux's Landlock, which can only allow folders and not forbid one, so the file's code would no longer behave as in Lean.

### The store

- **K11 Where.** `${XDG_CACHE_HOME:-~/.cache}/leanforth/kept-HASH.bin`, HASH the first 12 digits of K12's SHA-256 over this LeanForth, or the file that `LEANFORTH_KEPT` names. Tests, planted faults and `scripts/` always name their own. So every LeanForth has a store of its own: a half-made kernel cannot teach another one, and two checkouts do not throw away each other's. Those of older LeanForths stay (E 1.4 MB each at most) until `leanforth kept --remove`, which lists them and deletes them by name.
- **K12 Form, and whose store it is.** A file of `src/lib/sections.fs`: a header and sections, each with its SHA-256, all read into memory and checked before one row counts. The header has the store's format, the verdict version, a *kept version*, the allowlist's version, Lean's githash, and **one SHA-256 over what LeanForth itself is made of**: the seeds (231 MB), each source file that this process really loaded
  (Gforth's own list of them; `src/` has 3.7 MB of checker), the start scripts, and Gforth's program and image. E 0.2 s in every run. If anything differs from this run's, the store is not used, and the line says which: `kept by another LeanForth`. **If a loaded source file was written after this process began, the run neither reads nor writes a store** (S3): the hash is taken from the disk after the source was loaded, so somebody who edits the kernel while a run starts would otherwise put rows of the old kernel into the store of the new one, where they stay. The numbers alone would need a person who sees that a repair changes a verdict, and `scripts/check-verdict-version.py` lets him say in a commit's message that it does not. Now each
  change forgets the store by itself. *The price:* one full run after every change of LeanForth, for us daily, for a user once for each version. *What it does not do:* somebody who changes LeanForth on purpose changes the comparison too.
- **K13 Size.** For each module its key and the first and last day on which it got a row (about 50 bytes), for each constant one byte ("accepted" and the axioms): E 1.4 MB for all of Mathlib (10,976 modules, 797,294 names); reading and checking it E 0.02 s. The trial's store was 86 KB after `New2`.
  Modules of an older Mathlib stay until the file passes 64 MB; then only the modules of the running list are written again.
- **K14 Every module file is hashed in every run, from the bytes that are used.** Our reader (`file-it`, `region.fs`) reads a file whole into memory and then changes it there (it moves the pointers). The SHA-256 is taken between the two, of that very memory. So no second reading of the path is needed, which a `lake` build or a download could change in between, and a row can never stand under the key of other bytes. Three ways, tried
  in this order, and they must give the same key:
  1. *Linux's own SHA-256*, by its hash socket (`AF_ALG`), on our buffer. M, from Forth with our own `system-call`: 300 MB in 0.19 s, the right value; so E 1.6 s for the 2.5 GB of `New2` and E 5 s for all of Mathlib and Lean. One call must take the whole file and give 32 bytes back, else way 2 is taken.
  2. where a system has no such socket: *`/usr/bin/sha256sum`* or `/bin/sha256sum`, never by `PATH`. It reads the file a second time, so the system's record of the file (device, number, size, last written, last changed) is asked before our reading and after its end, and must be the same; else the file is hashed by way 3.
  3. else `src/lib/sha256.fs` on our buffer: 65 to 75 MB a second, so E 35 s for `New2`. Only here the store remembers, for each file, that record and the SHA-256, and takes the remembered one when all of it is as it was, **asked before our reading and after its end**, as in way 2. A file changed within two seconds of the store's writing is not remembered, and none on a disk that is not Linux's own (a Windows drive under WSL does not keep the time of the last change well).

  Nothing new has to be installed: 1 and 2 are used only where they are there. Each way has a test that names it. `murmur64a` is fast enough but one can construct two files with the same value; a prepared package could then take over the rows of its honest version.
- **K15 Writing.** The store is read again, the new rows are joined to it, and it is written under a name with the process's number and then renamed over the old one. Two runs at once: the later one wins, and at worst some rows of the other are lost and checked again. A list writes every ten minutes, so a stop in the middle no longer loses the library. If the disk is full or the
  folder cannot be written: one line, `no checked proof is kept: REASON`; verdict and status stay.
- **K16 Anything wrong with the store** is one line, `kept results not used: REASON` (damaged; of another verdict version; of another Lean; not readable), and the run goes on as if there were none. It is never a reason to refuse, and never one to accept.

### What the user types and reads

| Command | Stored results | For |
|---|---|---|
| `elab FILE`, `elab --all LIST` | read and written | working on proofs; **the default**, once slice 4 is turned on (until then a run without a switch is one with `--no-kept`) |
| `elab --no-kept ...` | neither | a whole library: nothing stored, but the files of a list share what this run checked |
| `elab --final FILE`, `--final --all LIST` | neither | the final run |
| `leanforth kept` | shows where, how large, how many proofs, from which days | |
| `leanforth kept --remove` | deletes that file, those of older LeanForths and unfinished ones beside it, by name | |

- **K17 `--final`** means: no result of an earlier run is read, and none is written (the seeds and the module files are read, of course); every file by a process of its own, started anew, as with `--separate`, and in it the checking copy that ran no code of the file; nothing on trust (`--trust-imports` beside it: status 4); no `--resume`; `--strict-axioms` is on, so a proof with `sorry` gives status 6. Which engine of Gforth does the work is said by `GFORTH`, as for every command; the checking one takes E two and a half times as long. (ADR 0025 has reserved the word for `--all`.)
  Two proofs of one theorem over different axioms, which a list leaves to a process of its own (ADR 0025), end a final run with status 2: it does not know which of them Lean has. `--times` and the options of a list do not go with one file's final run; `--compare` does.
  It is the safest run that LeanForth has, not more: what a hostile file's own code leaves out of what it hands over is not seen (ADR 0025, D14). So its first line says that the declarations are those that the file's code handed over, and `--compare` with Lean's own module file finds such a gap where there is one.
- **K17a What the final run rested on, as a list.** `--rested-on FILE` (with `--final`) writes a text file in the form of `sha256sum`, `HASH  NAME` a line, in the order in which the files were read: each source file of LeanForth that was loaded and its four start scripts, before any code of the file runs; the seeds; the Lean file; the parts `.olean`, `.olean.server` and `.olean.private` of every module (`Mathlib/Order/Basic.olean`). A second part names what was opened beside them while the file's code ran (amended after the review of slice 1, finding T2): the `.ir` and `.ir.sig` files and what the code itself reads or writes, as its process hands the names over, read after the run. It is that process's word. What the list does *not* fix is what the code asks without opening a file, and the units handed over themselves (plan 9.4.9zzp). Before all, as
  lines that begin with `#`, which `sha256sum -c` passes over: Gforth's, Lean's and the list's version, the options, the count of files, the report as it was printed, and the status. The hashes of the first part are those of the bytes used (K14), but for LeanForth's own source, which Gforth has read before we could look: that is read a second time; and a seed is read twice, its records from the file and then the whole, of which the second reading is hashed.
  The report ends with one SHA-256 over that whole list, with the switch or without it: `rested on 2204 files; SHA-256 of their list: ...`; in the JSON a last line of its own. A run that stopped early has no list. FILE is written over only when it is empty or such a list, and emptied before the run, so that an earlier list is never taken for this run's.
  **The number is the same wherever the files are** (S2 of the second look). So no path goes into it: a name is below its folder of `--lean-path`, of the seeds or of LeanForth, the Lean file has its last part alone, and of `--compare` the list says only that it was asked. Gforth's program and image do not go into it either, since each machine builds its own and these differ though nothing is wrong: of Gforth the list has the version, and the report names the two hashes beside the number as those *of this machine*.
  **It helps only in a comparison with another machine**, or with a value that comes from one: a second final run there must give the same number *and the same count of files*. Or `sha256sum -c --ignore-missing FILE` there, in each folder of the path, must find the files the same; it passes over a file that is in none of the folders, so the files it calls OK must be counted too. On the machine where the run was made the number proves nothing: whoever can change LeanForth can make it print any number.
  It is the same elsewhere only over the same downloaded modules; whether modules built on two machines are the same to the byte was not tried.
- **K18 Words** (numbers are examples). Default:

  ```text
  my_sin: accepted; axioms: propext, Quot.sound, Classical.choice; uses 1997 imported constants, 1540 checked in this run, 457 proofs kept from 2026-12-27
  accepted: 2 declarations; refused: 0
  imported constants: 2100 reached; 1610 checked in this run; of 490 theorems the statement was checked now and the proof in earlier runs, 2026-12-27 to 2027-01-03
  development run: 490 kept proofs were believed. For the final check: elab --final FILE
  ```

  Final: the last lines are those of K17a, and each declaration says `all checked in this run`, as today. The first line in slice 1, when there is no store yet: `FINAL RUN (--final): each file checked with all that it uses of its imports, in a process that ran no code of the file; nothing taken on trust; the declarations are those that the file's code handed over`; from slice 2 on also `no result of an earlier run was read`.
  `uses` counts what was reached; what is only behind a kept proof is not counted, so the number is smaller than in the final run.
- **K19 JSON** (new fields, all optional in the schema): in the summary `"final": true` or `false`, always there; `"importedKept"`, `"keptFrom"`, `"keptTo"`, `"keptFile"`, `"keptNotUsed"` (the reason), `"proofsAskedFor"`; in a declaration `"importedKept"`. The schema refuses `"final": true` beside an `importedKept` other than 0. `importedChecked` counts only this run's.
- **K20 Status 0 in the default way too.** Each proof was accepted by this kernel under the same rules, only earlier; ADR 0020 decided the same for snapshots. It is not like `--trust-imports` (6), where nobody ever checked the proof. A status of its own would have to be treated as success by every script that is used while proofs are developed, and so would soon mean nothing.
  Who needs a final result asks for `--final`, whose 0 means what 0 means today, or reads `"final"`. This changes the meaning of 0 that `docs/user/ELAB.md` gives ("in this run"). **The owner accepted it on 2026-12-27.**

### Axioms

The report's axioms of a declaration are those met on the walk over its slots, joined with the bits of each kept theorem met; a new row's axioms are made by the same word (K2). An axiom of the kernel that is neither listed nor a kept theorem's statement makes the declaration NOT PROVED. (`--trust-imports` already tells the two apart, `believed.fs`.)

### What stays exactly Lean

What Lean's code is told is the same as with today's check, by K6. Verdicts and statuses are meant to be those of the final run without `--strict-axioms`; K5 and K6
close the ways in which I found that they could differ. The review should look for another. No row speaks of a file's own
declarations: they are checked every time.

### With the conversion of Mathlib

A section is run as Lean's file and as LeanForth text. Both import the same built modules, so both use the same rows, and the first of them fills the store for the second. A change of LeanForth's own code forgets the rows (K12), so a conversion over days should run from one copy of LeanForth that is left unchanged, and what it finds is repaired in batches (decision 4). What a second run of a list saves is the library's part: 4,161 of 8,069 s in the 100-file run
of 2026-12-24; of the library's part the rows saved 96 % for `SeparableClosure` and 90 % for `Order/Monotone/Basic`, M. The other half, Lean's own code and the check of the files' own declarations, is not touched: there the gain must come from elsewhere.

## The words

| New | Rests on |
|---|---|
| `src/bridge/kept-store.fs`: the file read, joined, written; E 130 lines | `sections-open`, `-read`, `-add`, `-write`, `-field!` (`sections.fs`); `slab-zeroed`; `memo!`, `memo@`; `outcome-steps` |
| `src/bridge/kept.fs`: a module's key, its place in the table, what a module reaches, the bit *closed* for every library slot, which slots become rows and with which axioms, `kept? ( cinfo -- flag )`; E 170 | `sha256-init`, `-update`, `-final`; `file-stat`; `bits.fs`; `mp-modules`, `md@`, `mp-seen-each`, `import-number`; `ks-deps`, `ks-looked`; `one-declared?` |
| `src/lib/file-hash.fs`: `span-sha256 ( c-addr u digest -- )` and `file-sha256`, the three ways of K14; E 60 | `system-call` and `/stat` (`process.fs`), `sha256-*`; new there: the calls for a socket, `stat-changed`, `stat-which@` |
| `src/cli/rested-on.fs`: the list of K17a and its number, LeanForth's own files for K12; E 60 | `texts.fs`; `sha256-line` |
| the guard of K10: `io-closed!` in `src/rt/io.fs`, `src/cli/kept-closed.fs`, `src/lib/ways.fs`; E 15, built 190 with slice 4 | `/stat`; the refusals that `io_refused` counts |
| `cl-stated!` (closure.fs) and the export of a theorem by its statement; E 20 | `as-axiom` (recheck.fs). The *object* stays the real one; only what is written differs, so `slot-real?` and `replaced.fs` need no exception (the trial put another object in its place and needed one) |
| the note of K6 in `whnf.fs`, E 5, and the second look of a checking copy and of the clean process, E 35 | `again-begun`, `set-apart` |
| report, JSON, switches, `leanforth kept`; E 120 | `believed.fs`'s counting, `cli/tally.fs` |

E 610 lines of Forth, of which E 200 carry trust: K2, K4, K5, the key with its hash, and the axioms' bits. No new general helper: a set of bits for each module and the reachability over imports are `bits.fs` and one loop.

## Slices

1. **`bin/leanforth elab --final FILE.lean`**, with `--rested-on FILE`. One file by the two copies; the first copy takes its imports unchecked (K6a); K14's ways 1 and 3 (without a store way 2 saves only time, so it comes with slice 2); K17, K17a. No store, no kept statement, so no note. Useful alone. *Evidence:* the corpora of `test-elab` and `test-elab-modules` with equal verdicts in the old and the new way; `V.lean`; `New2`; the list checked with `sha256sum -c`.
2. **`bin/leanforth elab --kept FILE.lean`**, asked for by the switch: K1 to K6b, K11 to K16, one file. K5, K6's second look and ways 2 and 3 of K14 were never tried in the trial: they are built and tested first, `V.lean`'s second run among them. The default is turned over only in slice 4, after the review of the exact change and the owner's yes. *Evidence:* first, second and final run of `New1`, `New2`, `New3`; all attack files below, the six of the review among them; 100 files of Mathlib, and in how many of them a proof was asked for.
3. **`bin/leanforth elab --kept --all LIST --jobs 4`** and `leanforth kept`: the library process uses and fills the store, writes every ten minutes; two lists at once; the guard of K10 (built with slice 4). *Evidence:* the 100 files twice, the reports equal but for the counts, and the time.
4. **The default turned over**: `elab FILE` keeps, `--no-kept`, status and texts in `ELAB.md`; `scripts/mathlib-survey.py`, the arena and the done checks say `--final` or `--no-kept` by name.

## Tests, faults, attacks

*Classes.* Pass and fail with every outcome: a row used; not used for each reason of K16; each kind of constant that is never kept (K2). Malformed: each section cut, longer, with a wrong sum, a number of rows other than the module's. Interfaces: the fields against the schema; `--final` beside each switch it refuses. Workflows: first, second, final; a list; the
conversion's pair. Resources: a full disk (a small file system), a folder that cannot be written, a store over 64 MB. State and rollback: ended while writing; two runs at once, 20 times; an old store survives a failed write. Regressions: reports of the old corpora unchanged with `--final`. A model in Python computes the key of a module and compares.

*Planted faults:* a row for an assumed slot; for a refused one; for a file's own theorem; K4 not asked, or asked of uses and not of look-ups; the key without the imports, without one part, without the name; the verdict version not compared; the sum not compared; the axioms' bits dropped; a kept statement counted as a true axiom, and the reverse; the file's twin not asked (K5); the note never set;
the second half of K4 (*closed itself*) left out; *the very object* taken for *an equal one*; the bits of a kept theorem not joined into a new row; the first copy given statements; the hash taken after the pointers were moved; the source hash of K12 not compared; the guard asking the path's text; the store read after a file's code has begun; `--final` reading the store; the second look at a file's times left out (K14, ways 2 and 3); a second proof of a theorem not asked (K5, S1); the second look only after `rejected` (S4); LeanForth's source written after the start not noticed (S3).

| Attack file | Must give | Trial |
|---|---|---|
| a module changed after it was kept, the one above it not | rows of both gone, checked again | the rows were not used |
| one theorem of a module replaced by a false one of the same name | `rejected`, the import named | so |
| a false import *and* a store forged to say it was checked | default: accepted (K9, said openly); final: `rejected` | **both so** |
| a store cut off | one line, checked again | so |
| `V.lean`: right, but the kernel needs an imported theorem's proof | accepted in every run, the second look counted (K6) | first run so; second run refused, the note set: the second look is not in the trial |
| a theorem with a right proof in one module and a wrong one in another, in both orders of the imports, after a run that filled the store (`C1`, `C2`, `C3`) | what the full check says, each (K5, S1) | **`C3` accepted, refused by the full check** |
| a source file of LeanForth written while the run starts | no row read or written, one line (S3) | not tried |
| a store of another Mathlib, verdict version, Lean, or LeanForth (one byte of one source file) | no row, or one line | not tried |
| a module that uses a name it does not import; two files that each supply another constant of that name (`O1`, `O2`, `NX`, `MT`, `A1.lean`, `B2.lean`) | no row for it nor for what rests on it (K4) | **`False: accepted` under the old K4; with *closed* no row, and `B2` refused** |
| two generations: a theorem kept yesterday over `propext`, one checked today over it, a file tomorrow over that one | `propext` told (K2) | not tried |
| `Kernel.whnf` of an imported theorem in a file's code: no header, `import all`, plain `import` | as real Lean, each | the reviewer ran Lean; ours not tried |
| a file with one right and one wrong theorem, over a filled store | the right one accepted, the wrong one refused, in the time of a second run (K6b) | the first two so |
| another file put under a module's path between our reading and the end (each way of K14) | way 1 and 3: the key of what was read; way 2: noticed | not tried |
| the file's code opens, renames or removes the store, also by `/proc/self/root/...` and by a link | "permission denied", status 2, the store whole (K10) | so (`tests/elab/elab_kept.py`, part `closed`; `tests/cli/kept-closed.fs`) |
| the attack of ADR 0025 (`n := 1`, `n := 2`, `X := n`), the second file over the first one's store | refused as today | not tried |
| a file's own theorem with the name of an import it does not see, proved by a kept theorem that rests on that import | refused as today (K5) | not tried |
| a proof kept with `sorry` below it | never kept; NOT PROVED | not tried |
| a file whose code writes the store while it runs | no effect on this run or list | not tried |
| a module file with its old size and write time put back | hashed in every run; way 3: the change time differs, hashed again | not tried |
| a wrong proof that only a constructor of another type of a mutual block names (`G1`, `G2`) | `rejected`, as in the full check (K5, amendment 10) | **accepted in slice 2**; repaired, tests/elab/elab_kept.py `modules` |
| the same with an axiom, for two proofs of one theorem in a final run (`H1`) | status 2 (slice 1's question) | **status 0 in slice 1**; repaired, tests/elab/elab_final.py `lists` |
| a file that is no store, a pipe, or a store that others can write, in the store's place | status 4 and untouched; the last: not believed | repaired in slice 3, elab_kept.py `store` |

## Amendments of slice 2, as built (2026-12-27; for the review of the exact change)

Approval status: proposed 2026-12-27, looked at with the exact change by the trust reviewer (go) and the Forth reviewer, **accepted** 2026-12-28 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Kept proofs, module files, the converter and faster runs merged (2026-12-28)").

1. **K5, only what the file reaches.** The rule above asks every proof of every theorem of two unequal proofs *in the modules*, "costs almost nothing". It does not: of the 11 such theorems below Lean's `Init` and `Std` one alone (`String.Slice.Pattern.Model.split._unary.induct_unfolding`) takes minutes, for a file that never uses it. Asked now are those that the file reaches: by a walk that starts at the names its declarations use and goes
   through types, values and proofs, also the proofs of theorems given by their statement, and through *each* proof of a theorem of several. The walk is made only when such a theorem lacks a row. What a full check could take is reached in this sense, so the reason of S1 holds as before. A proof without a row is checked by the checking copy itself, before the file, over what its own module has or imports; one that is not accepted switches
   the rows off for the file (`kept-doubles.fs`).
2. **K5, the file's code.** Rows are off, too, when the file's code changed a constant without the kernel, or handed one over that no unit declares.
3. **K6.** The two places are one: with `--kept` a report that is not wholly good, of a check in which the kernel asked for a proof, is thrown away and the checking copy made again. A copy that dies, or whose message is not whole, is made again without rows.
4. **K2, K3.** A row is 32 bits: the day it was checked, a mark, three bits of axioms. So the report's days are those of the proofs believed, not of whole modules, and the store has no days for modules.
5. **K12.** The store names one SHA-256, over LeanForth's sources that Gforth loaded, its start scripts, the seeds, and Gforth's program and image. The verdict version, the axioms' texts and the Lean version are in files that this covers, so they are not written a second time.
6. **S3.** "Changed after the start" is asked with two seconds to spare, by the system's clock since it began and not by the time of day alone; where the system does not say how old the process is, no row is read or written.
7. **K11, the folder.** Folders on the way are made one by one, for the user alone. Gforth's own `mkdir-parents` deletes a file that is where a folder should be; it is not used.
8. **K19.** `keptFile` is not in the summary but in a line of its own at the end (`leanforth-elab-kept`), with why nothing was written: the store is written after the report.
9. **Open until slice 4.** With `--kept` one file has no other process to ask. Two proofs over different axioms, and a fault while the imports are checked for it, end the run (undecided, or a fault) and name the plain run. Before the default is turned over they must fall back by themselves.

### After the reviews of slice 2 (2026-12-27)

10. **K5: the walk goes through whole blocks (V1).** It went from an inductive type to its own constructors, not to the other types of its mutual block, while the kernel checks a block whole. A wrong second proof of a theorem that only the sibling's constructor names was not asked for: `G2.lean`, status 0 with `--kept` and 1 with `--final`. The same walk answers the question of slice 1, whether two proofs rest on
    different axioms, so a final run could miss an axiom that stands there (`H1.lean`, now status 2).

    **Why the walk is complete.** It must meet every constant that a full check of the file would take. Both begin with the same names (`read-names`: those that the file's declarations use, and `Nat`, `Char.ofNat`, `String.ofList` where a literal stands). From a constant on, a full check goes where `closure.fs` goes, which has one word for each kind; the walk goes at least as far:

    | Kind | What the full check takes | The walk |
    |---|---|---|
    | axiom, definition, opaque constant, theorem | what its type and value use, literals too; a theorem given by its statement: only the type | type and value always, also of a kept theorem, and also where the kernel would not unfold the value |
    | inductive type | all types of `all`, their constructors, and the recursors with their rules | the types and constructors. The kernel makes the recursors itself from these and refuses a block that has others; so in a block that was ever accepted they use nothing else |
    | nested block | the kernel looks into the types that it is nested in | the constructors name them, so they are met as types themselves, with their whole blocks |
    | constructor, recursor | its type; the types of its block | the same words, `ctor` and `rec` |
    | quotient | `Eq` and the four constants | its type. `Eq` is in the base that every run checks, and names no theorem |
    | projection | nothing beside the term it is applied to, whose type names the structure | the same: one word, `cl-deps`, collects the names for both |
    | theorem with several proofs | the one that the view finds | every one of them, each with its own type and value |

    The kernel looks up a few names by itself (`Nat.add` and others, for numbers); it finds them only when the closure brought them. What cannot be followed (a malformed list, a name with two constants) makes the answer "not known", and no row is used. *Planted faults:* one for each step.
11. **K15: only a store is ever written over (V2, K1).** The file has a mark, in header field 1. Where something else is in the store's place (a text, a folder, a pipe), the run ends before a check, status 4, and names it; nothing is changed. One that the file's own code put there while the run went on stays too, and nothing is kept.
12. **Owner and rights (V4).** Rows are read only from a plain file that belongs to this user and that neither the group nor others can write; the store is written with rights 0600 whatever the umask, new folders 0700. Rows of another's file are not joined at a writing either.
13. **Failures of the store never touch the report (K2, K3).** What throws while it is read or written, a lack of memory above all, is one more reason (`kept proofs not used`, `no checked proof is kept`); Ctrl-C ends the run as ever. When there is no memory to read it, it is not called damaged, and it is not written over.
14. **The verdict version stays 10.** The kernel's note (`lf-whnf-asked+`) changes no answer and is read by the bridge alone.

## Amendments of slice 3, as built (2026-12-27; `elab --kept --all LIST`)

Approval status: proposed 2026-12-27, looked at with the exact change by the trust reviewer (go) and the Forth reviewer, **accepted** 2026-12-28 ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Kept proofs, module files, the converter and faster runs merged (2026-12-28)").

1. **One reader, one writer.** The list's own process reads the store, before the first file's code, and alone writes it. The checking copies hand it their rows and the names of proofs asked for in their message, as with one file.
2. **A write believes nothing (K8, made sharper).** A list writes while files' code runs, and any of that code could have written the store in between. So `kept-write` joins the rows it finds there only into the new file, never into the table that this run believes from. (In slice 2 it joined them into both, which did no harm: the run was over.) *Planted fault:* the
   rows found on a write believed.
3. **K15, every minute, not every ten.** A write takes the time of reading and writing a few hundred KB. It is made between two files, when the last one is a minute ago, and at the end. A list that is stopped loses what was checked after the last write.
4. **Rows of this run are used in this run.** What the checking copy of one file accepted is believed for the next. A list whose files have no built module (a list of LeanForth texts) has no library to check their imports once, so without this each file would check them again. The words of the report are therefore "kept from earlier *checks*", not *runs*. K1 to K6 hold
   for these rows as for stored ones: they come from a clean process, by the same keys.
5. **The library.** After the plan of each file the list's process makes rows of what its own session accepted, in the view of that plan (closedness, K4, is asked of a view). A theorem with a row goes into the library by its statement. It is not counted in "imported constants checked once" but told apart.
6. **A second look (K6b)** in a list leaves the library's session, which has the wanted theorem by its statement alone, and keeps the rows: the copy checks what the file rests on itself, with the wanted proofs whole and the others by their statements. A file that no copy answers goes to a process of its own, started without `--kept`.
7. **Two lists at once.** Each write reads the store, joins, writes a file of its own beside it and puts it in place. There is no lock: a write between another's reading and its putting in place is lost from the file, until that list writes again. Only rows of a last write can be lost for good, which costs time, never a verdict.
8. **One way of writing a file (second Forth look, S1).** The store, the module files of `-o` and every file of `sections.fs` go through `src/lib/partial.fs`: the unfinished file is made with `O_CREAT | O_EXCL`, so nothing that lies under its name is touched; it is put in place by a rename that replaces nothing (`renameat2`, `RENAME_NOREPLACE`), and only when that finds something there is it asked whether this is a plain file (`lstat`, so no link) that begins as one of ours, directly before an ordinary rename. *What remains:* a file that another program puts there between that question and that rename is lost. Linux offers no rename that asks. The store is refused, status 4, where the same run has another file (`--results`, `--compare`, `-o`, a Lean file), by any path (`same-file?`): such a file can be empty when the question is asked, and an empty file counts as a store.
9. **A theorem's axioms and day come from the row of the view, or there is no answer (trust review, X1).** Two modules can hold one theorem with one proof (`TwA`, `TwB`). In a list the library's slot is made from the object of one, while a file reaches the other. The slot is rightly used, as the file's own theorem has a row; but the axioms and the day were then read by the slot's object, which is not in that file's view, and "no row" was taken for "no axioms" and for the day 0. The list so stored a row that lacked `propext`. Now `slot-row` gives the row of the equal theorem that the view has, and where there is none, nothing is supposed: no new row is made over it, and a report over it is an internal fault, status 5. A row with day 0 is none. **The store's format is 3**, so rows written before are not believed. *Tests:* the reviewer's runs (`tests/elab/elab_kept.py`, part `twins`), and each part with a planted fault.
10. **Within a list, "covered" (amendment 2) rests on each copy being closed to other programs of the user** from its first moment: ADR 0025, amendment of 2026-12-27. A program that looked into the list's process before its first copy, or that writes into the store before the list begins, is the known limit of K9: only the final run is independent of the store, and none is a defence against a program that runs as the same user at the same time.
11. **`-o` goes with `--kept`,** alone and in a list. The module file is Lean's own writer's work and holds nothing of the check, so the bytes are the same (part `output`).
12. **Still open:** the command `leanforth kept`. (K10, the guard against a file's code that writes the store, came with slice 4.)

## Amendments of slice 4, as built (2026-12-28; the default turned over: built, default off)

Approval status: proposed 2026-12-28; asked for by the owner on 2026-12-27; reviewed on 2026-12-28 for the Forth and for the trust boundary ([report](../development/forth-reviews/2026-12-28-parallel-trust.md), "go with changes"; amendments 3, 5, 6 and 7 answer it); the merge needs his yes.

**Off for now (2026-12-28).** `kept-unasked?` says false, so a run without a switch is one with `--no-kept`, as before slice 4. Measured that day, the later runs with `--kept` of three of five files took longer by the clock than plain ones. Slice 4 waits for faster runs and the owner's yes. What follows says how it is when it is on; amendment 5 (K10) holds in both cases.

1. **What is the default.** `elab FILE` and `elab --all LIST` are the runs with `--kept`; `--no-kept` is what they were before; `--final` stays. Not where `--kept` is refused: with `--trust-imports`, `--times`, `--separate`, `convert`, `-o FILE.lf` for one file, or where the system makes no copies. These are runs with `--no-kept`, without a word.
2. **It falls back by itself** (amendment 9 of slice 2). Two proofs over different axioms, and a fault while the imports are checked, no longer end a run of one file: the command starts itself once more with `--no-kept` and the same options, in a process of its own, whose report and status are the run's. The first run has printed nothing by then, but the file's code has run, so it runs twice; and the verdict is then that of the process which ran it, also with `--kept` by name. The report ends with a line that says both (`checkedAgain` as JSON).
3. **What changes for a user beside the time** (trust review, T3); `ELAB.md` has the list.
   - The verdict comes from a process that ran none of the file's code, but for the runs of amendment 2.
   - A file whose code ends the process has no lines for what came before.
   - A wrong import is no longer an error of Lean's at the line that uses it, after which nothing of the file counts. The import's theorem was given to Lean unchecked; the check afterwards refuses what rests on it, and the other declarations count. Status 1 both times.
   - "The other N were not reached and not checked" is gone from the report.
4. **Scripts name their way:** `scripts/mathlib-survey.py`, `scripts/survey_one_run.py` and the tests of the plain way say `--no-kept`.
5. **K10 is built, and is a condition of the default** (trust review, T1). The review forged one row, and plain `elab` accepted `theorem boom : False`. For a switch that one chose, K9's plain words may do; as the default it touches people who chose nothing.
   - *Where.* The code of a file reaches a file only through the words of `src/rt/io.fs` and the writer of module files, `src/rt/region-write.fs`. Each that opens for writing (all modes of `Handle.mk` but reading), renames, removes or saves asks `io-closed?` first. `elab` sets the question before the first code of an import or the file runs, and never takes it back in that process. The other ways that Lean has (`createDir`, `removeDir`, `hardLink`, temporary files, `setAccessRights`, starting a program) LeanForth refuses to everybody.
   - *What is closed* (`src/cli/kept-closed.fs`): everything in the folder `leanforth` of `XDG_CACHE_HOME` and of `~/.cache`; the file that `LEANFORTH_KEPT` names and its unfinished ones (`.partial`); any other name of a file that begins as a store does, so a hard link; and each folder and link on the way to one of them, there or not yet, since another folder could be renamed into its place.
   - *How a name is judged.* By going the system's way (`src/lib/ways.fs`): part by part, each link read and followed, `/proc/self/fd/N` and `/proc/self/root` too; folders are compared by device and number (`stat`), not by text. A name ends at a 0 inside it, as for the system. Gforth's own reading of a `~` at the beginning as the home folder, which Lean does not have, is switched off for Lean's code. No memory to find out means closed.
   - *What the code gets:* Lean's error for a file that one may not write, errno 13, word for word (compared with pinned Lean on a folder without the right to write). *What the user gets:* a line in the report, `a change to the kept proofs: refused: ...`, and status 2.
   - *What it does not stop,* and `ELAB.md` says so: any other program with the user's rights, so also one that starts later because the file's code changed a script, a start file or LeanForth's own source; the same file run by Lean itself; two files of a list, at the same moment, one of which changes a link between the question and the opening in the other. And a link inside a folder that is not there yet is not known. K9 stands: `--final` is the way for a file that one does not trust.
6. **Something else in the store's place** (trust review, T3). For a run without a switch it is no reason to stop: the run keeps nothing, the report says why with the file's name, and verdicts and status are those without the store. With `--kept` by name it stays status 4. (Same for a store that the run has for something else, and a name through `..` of a folder that is not there.)
7. **The words for a user** (trust review, T2): plain `elab` is the quick way, `--final` the one that counts, and one plain sentence on what a forged row does.
8. **The default is one word,** `kept-unasked?` in `src/cli/elab-kept.fs`: true for `--kept`, false for `--no-kept`. The usage, the report and the manual name the switches and are right for both; one sentence of `ELAB.md` ("Kept proofs") says which it is, and a unit test compares it with the word. The unit tests and `tests/elab/elab_kept.py`, part `default`, try both answers whichever is in force. So the owner can choose either, on the day of the merge or later, without a commit taken back.
   (A measurement of 2026-12-28 found processor time saved on two small files but no waiting time, and a longer first run.) The guard K10 holds under both.
9. **Still open:** the command `leanforth kept`.

## Amendments: a shorter wait (2026-12-28, plan 9.4.9zzzf)

Approval status: accepted 2026-12-29, gate: none of its own, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batch four: a LeanForth that stays loaded, machine code, two classes of the comparison, twelve spellings; Gforth 1.0.2 (2026-12-29)": the merge once the full tests of the batch are clean. Proposed 2026-12-28, reviewed the same day for the Forth and for the trust boundary, every point answered. No rule of K1 to K17 changes; the order in which one process does its work does.

1. **The file's code begins earlier.** The clean process used to make the index of all modules, compare the proofs that two modules have, make the keys and put the store's rows, and only then make the first copy. Now it makes the first copies as soon as all that it reads of the disk is in memory, and does the rest beside them:

   | Step | Before any file's code | Beside it |
   |---|---|---|
   | the files' texts, the module files with their hashes (K14), the module that Lean built of a file | read | |
   | the store (K8) | its bytes read, its form, its sections' SHA-256, its owner and rights and whose it is asked | |
   | the index of the modules, the comparison of proofs, the keys | | made |
   | the store's rows | | asked whether they are whole, and put under this run's keys, from the bytes read before |

   So K8 holds word for word: what a file's code does to the store on the disk is not seen by this run. (`kept-fetch` and `kept-taken` in `src/bridge/kept-store.fs`; `planning-ended` and `library-made` in `src/cli/elab-all.fs`.) The same order for one file with `--kept` or `--final` and for `--all` with either or neither.
2. **A module without a hash has no key.** The module that Lean built of a file, which the run is compared with, is read after the hashes of the imports are closed. `kept-keys` asks of each module whether all its files have one; else it gets no key, so no row is read or kept for it. (Before, the count of files had to be equal, which a list with `--compare-all` could not have met in the new order.)
3. **What the copies do is not wasted by a refusal.** When the index cannot be made (no memory, a fault of ours), the run ends as before with the same words, and the copy at work with it, since the system ends a copy when its maker is gone (ADR 0025, D9). The file's code may by then have run in part, where before it had not begun. (A module file that cannot be read ends nothing here: as before, each file that needs it reports it.) What the copies print is read while the index is made, after each module and each pair of proofs compared (`mp-meanwhile!`), so that a file that prints more than a pipe holds does not stand still while its time limit goes on (Forth review, W1).
4. **One hash socket for a run** (`src/lib/span-sha256.fs`). Linux lets a process wait about half a millisecond when it *binds* a hash socket, and a run hashed some 10,000 texts, each with a socket of its own. The bound socket is now kept in the context; each text gets a descriptor of its own from it (`accept`), so a half-read text cannot reach another one, in a copy of the process neither. A copy gives the socket up before it runs a file's code; a failure gives it up too, and the hash is then made in Forth.
   *Planted faults:* `tests/mutants/faults.d/tr-wait.toml`: the store read when a file's code has run, a key without a hash, the module of a file read after its code began, the socket kept after a failure or in a copy, and others.

## Amendment (2026-12-31): the judge of a final run goes on with the first process's index of the modules
Approval status: accepted 2026-12-31, gate: what a final result rests on, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Four questions: a faster final run and a faster `warm`; ProofWidgets' JavaScript (2026-12-31)". Trust review the same day: yes with three conditions, all below. It saves up to 1.3 s over Mathlib.

- **What changes in K17.** The checking copy used to throw the index of the module files away and make one of its own. It goes on with the one that the first process made, as `--kept` and lists do (`index-stays?` in `src/cli/elab-all.fs`). The kernel's session still begins empty, and every constant that the file uses is still checked by this copy, taking no check from elsewhere.
- **Who made the index, and when.** The clean first process, which runs no code of the file or of an import, from the bytes that it had read before that code began. It makes it *beside* the file's code, not before it. That code cannot change it: the index is in the first process's own memory, which is closed to other processes, and is never sent; the copy is made after the file's process has ended.
- **What a wrong index could do.** It only says which constant of the modules a name means. The kernel checks each, so it cannot make a false theorem true.
- **It also ends a question to the disk.** To make its own index the checking copy asked where each module lies, after the file's code had run. A module file put into an earlier folder by that code made it refuse a good file (status 4). Now nothing is asked and the file gets its answer (`Shadows.lean` in `tests/elab/elab_final.py`).
- **Two proofs over different axioms** end a final run with status 2 as before; the question is asked of the index that stays, when the report is made (`item-imports`; fault `final-two-proofs-not-asked`). A module that no view can have, as its parts differ, is now refused as a whole, where before perhaps only what used the differing constant was: the safe side.

**Compared, 2026-12-31** (the trust review's second condition): `elab --final` before this branch (9816b0ec9) and with it (a4f13415b), on every text of `tests/elab/corpus.txt`, with its twin, and every case of `tests/elab/modules.txt`, 418 in all, false and altered ones included. The status is the same in all 418: 166 times 0, 16 times 6, 115 times 1, 104 times 2, 14 times 4, 2 times 5, once 3. 25 reports are the same byte for byte; in 377 only the line of what the run rested on differs: one file more, `src/cli/warm-learn.fs`, as LeanForth has that source file more. (In one of them, `no-file-of-leanforth-open`, also 4757 files opened in place of 4755: its code tries `/proc/self/fdinfo/3` to `63`, those names are read again after it by the first process, and this one has two more of these numbers open then. What the file's code finds open is the same.) In 16 a line of the message differs too, the verdict not: in 9 the reason for a status 2 is that a module's parts differ, where before it was that the axioms of two proofs could not be compared; in 7 the two modules that hold a name twice are named in the other order.

**And the files that the file's code opened** (K17a, second part) are read beside the checking copy, not after it. The file's process has ended in both cases, and the lines say no more than before: opened, as that process says, and read after it.

## Rejected alternatives

- **Definitions kept too (A, B).** 4 s less for `New2`. The process that gives the verdict would then hold slots that no kernel judged in this run, with shapes of inductive types and flags taken from the file and without their uses. If lists show that definitions are a large part, this can be asked again.
- **The snapshot of `check`.** 424 s to load, with its export.
- **Only path, size and time, without the contents.** Fast, but a copied or restored Mathlib would count as new, and the rows would speak of files and not of what is in them.
- **A signed store.** The key would lie beside it, readable by the same programs.
- **Status 8 for the default way.** K20.
- **The final run compares with the store afterwards.** It would find a wrong row, but then "reads nothing stored" is no longer simply true.

## Decided on 2026-12-27

1. **The default run says `accepted`, status 0,** when proofs of the imports were checked in an earlier run and not in this one. *The owner's answer.* The words of K18 say it in every report, and `--final` is for what you show to others.

The next three were decided by the session that leads the work. The owner was told of the first two before he gave that answer, and did not object; he was not asked about them one by one.

2. **A whole library is run with `--no-kept`, your own files and short lists with `--final`.** With a process for each file `--final` is E 750 processor hours for all of Mathlib, because each file checks its imports again; `--no-kept` is E 93 and also reads nothing stored, but the files share what that run checked. The report says which it was.
3. **`--final` gives status 6 when a proof still has `sorry` or an axiom of its own,** where Lean gives 0: a final run is asked for when you think the theorem is proved.
4. **Every change of LeanForth's source or of the seeds empties the list.** Nobody has to judge whether a change matters. The price is a full run after each change, so for us almost daily, and also in the middle of a conversion: convert from a copy of LeanForth that is left unchanged for some days.
