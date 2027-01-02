# LeanForth project progress

Snapshot: **2026-11-12, afternoon**, at commit `700c4a1` on `main` (the
sections below the opening paragraph are mostly the 2026-11-04 late snapshot at
`bba87db`; previous
snapshot 2026-11-04 at `6266f70`; before that 2026-11-03 evening at
`7ffbfff`, the same day at `d6233af` and 2026-11-02 at `fc558cc`). These are milestones, not estimates of percentage
complete. Prototype success is not theorem acceptance. Update this report
after each meaningful milestone, with the inventory from
`python3 scripts/code-inventory.py`. The two paths share the eventual
checked proof infrastructure.

The intended deliverable is a finished, usable LeanForth system, including
Lean/Mathlib-compatible theorem proving, use of the full Mathlib library,
and verification of executable Forth programs. The experimental work
reported below is an interim development stage, not the project's final
scope or quality target. The owner's rule since 2026-11-03: LeanForth must
give **exactly Lean 4.35.0's verdicts** — an *unknown* where Lean decides
is a gap to close, never a feature — and match or beat Lean's one-thread
speed before parallelism adds more.

**What LeanForth is and is not (2026-11-12).** LeanForth today is only the checking half of Lean (the kernel): it re-checks proof terms that Lean produced and exported (NDJSON), including all of Lean's `Init`. It has none of Lean's front end, the larger half: no elaborator (implicit arguments, numerals, unification), no type classes or coercions, no tactics, no pattern matching or recursion compilation, no evaluation. So it cannot yet turn a written theorem into a proof; Lean does all of that before the export. LeanForth text is checked by the kernel since 2026-11-12 (plan 8.2.1a, c, d); there is no program verifier: for the clamp word LeanForth re-checks the proofs Lean wrote (plan 5.5.1, branch `program-551`). The front end is plan phase 8 ([PLAN_DRAFT.md](PLAN_DRAFT.md)), being re-planned from 2026-11-12.

## Now, next, later (updated 2027-01-01)

The single list of what is being worked on (owner, 2026-11-12; replaces the near-term queue of
[DEVELOPMENT_ROADMAP.md](DEVELOPMENT_ROADMAP.md), stale since 2026-11-03). `scripts/push.sh` refuses to push plan
status changes when this date is older than them. Stages are those of the
[done checker](../development/DONE_CHECKER.md).

**Now**

- **2027-01-01, batch 10 (`tr-batch-10`): more words for LeanForth texts, `check` of a text as a final run, and brackets in printed statements; branches `tr-texts-9` and `tr-signs`, reviewed (AI: [Forth](../development/forth-reviews/2026-12-31-texts-9-forth-2.md), [trust](../development/forth-reviews/2026-12-31-texts-9-trust.md), [signs](../development/forth-reviews/2027-01-01-signs.md), [joins](../development/forth-reviews/2027-01-01-batch-10-joins.md)), approved by the owner on 2027-01-01, on `main` with batch 10 (plan 9.4.10e, 9.4.10l, 9.4.10o; [design](../design/LEANFORTH_TEXTS_9.md)).** *What a user can do:* `bin/leanforth check FILE.lf` checks a LeanForth text as `elab --final` does and ends with status 6 when a proof is unfinished or rests on an axiom of its own; a proof that interrupts itself is still not seen: the status is 0 and the theorem is missing from the report (Lean issue 17691); older texts need the switch `--old-text` ([COMMAND_LINE](../user/COMMAND_LINE.md#checking-leanforth-text)). Six new spellings can be written ([LF_PROGRAMS](../user/LF_PROGRAMS.md)). A text is refused when Lean understood a name otherwise than the text says, but for [two cases](../user/LF_TEXT.md#every-name-that-a-text-gives-is-asked-of-lean); a few right texts are refused too. `bin/leanforth convert` writes more of a file in LeanForth words: in Mathlib's 465 program files, of 8,551 commands 7,802 (91.2 %) are translated, 282 written with a picture, 380 mixed, 87 still Lean; 200 files in full (2027-01-01, each command held against Lean's reading of it; after batch 8: 7,219, 84.4 %). One command whose words fail no longer costs the whole text. *Repaired in the join:* `bin/leanforth warm` behind a LeanForth start file, or after a kept attempt, could accept a text that `elab` refuses, for instance for a hidden character; each text is now judged by itself ([WARM](../user/WARM.md#leanforth-texts)). *The owner* approved the six spellings and the class of made-up numbers in `--compare` on 2026-12-31, and the other forms and refusals of the texts, `check` as a final run and the brackets in printed statements on 2027-01-01 ([decisions](OWNER_DECISIONS.md), "Batches nine and ten; a margin on the limit of work"). *The full run:* 555 of 557 jobs at `8607c4b1e` on Gforth 1.0.2, as Forth and as machine code. The two red ones are one check, of the binder kinds of `Init`: it still expected a statement without its new brackets. That line was put right, and both pass at `d4bebbc05`. 382 planted faults, all caught. The unit tests also pass on Gforth 0.7.3, but for those that are named as not run there. *Not yet:* a theorem that never reached the checker is still not named in the report (batch 11, branch `tr-attacks`).
- **2026-12-31, several libraries and packages in one `build`, branch `tr-own-9`, [reviewed](../development/forth-reviews/2026-12-31-own-compile-slices.md) (AI), in batch 9 (`tr-batch-9`), not yet merged (plan 9.4.9e; [design](../design/OWN_CIRCLE.md)).** *What a user can do, on the branch:* `bin/leanforth build Init Std Lean --source T/src/lean -o DIR` names several libraries at once; `--packages FILE` takes a list of packages, each with its folder and options, which a build of Mathlib needs ([list](../user/mathlib-packages.json)); `--as-stage0` writes the bytes of the Lean that made the release, where the finished Lean writes others ([BUILD](../user/BUILD.md#several-packages)). *What changed:* the record of a module also has what its code asked about without opening it, and asks again before the module is taken over; a module whose code writes, moves or removes a file is made again each time. *What was run:* on 2026-12-30, with the code before this branch, all 494 files of `Std` beside the 653 of `Init`, and 1,045 of the 1,227 of `Lean`, where the run was stopped: each of these accepted, and Lean's own bytes but for `Lean.Elab.App`; on the branch `Lean.Elab.App` has them with `--as-stage0`. The test of builds from a list of packages (`tests/elab/elab_build.py --packages-only`, small packages made for it, with the real seeds): all its 38 checks pass at 7f3740ed0. *Not yet:* all three libraries in one run, the circle (seeds from our own files, and a second build from these), all of Mathlib. A first part of it was built on 2026-12-31 by a measuring copy of this branch (8a561ccfa, before a record had what a module's code asked about), not by the head of batch 9: 1,723 modules with status 0, 146 of them Mathlib's; all files are the published ones, byte for byte, but for `Lean.Elab.App`.
- **2026-12-31, checks for the style of the Forth code and a new test runner, branches `tr-style-locals` and `tr-testing`, reviewed (AI), in batch 9 (`tr-batch-9`), not yet merged.** *What a user can do:* nothing new. *What changed:* words with locals, locals without a stated reason and words of more than 25 tokens may not grow in number without a reviewer's written line ([FORTH_STYLE](../development/FORTH_STYLE.md), section 4); every file that `bin/leanforth` loads is loaded once to see that Gforth says nothing. *Not yet:* the new runner has made no full run; until its first one agrees with the old one's, the old one stays.
- **2026-12-31, a faster final run and a faster `warm`, branch `tr-speed-10`, reviewed, in batch 9 (`tr-batch-9`), not yet merged (plan 9.4.9zzzz; [design](../design/SPEED_AFTER_LOADING.md)).** *What a user can do:* the same commands, sooner: `bin/leanforth elab --final FILE.lean`, and `bin/leanforth warm START.lean`, whose later attempts need less time than the first. *What changed:* a final run finds Lean's functions by the index beside the seeds, its judge uses the list of module files that the first process made, and what the file's code opened is read beside the check; the first two by the owner's yes of the day, after a trust review. `warm` has ready what earlier attempts needed. *What was run,* on a busy machine: `--final` of a small file 8.3 s in place of 10.7, of `omega` over `import Mathlib` 19.3 in place of 24.2; Lean's part of a `ring` attempt in `warm` 0.6 to 0.9 s in place of 1.1. A second reader found all 381,548 rows of the index right. `--final` before and with a4f13415b on 418 texts, false ones included: no status differs; after that commit the count of heartbeats changed, so the texts were run once more on ef1d339ef, and again every status is that of 9816b0ec9. Four looks of two Forth reviewers are answered, and the trust review of the code says GO. Left out after its measurement: a checker that stays loaded in `warm`. The seconds of 2027-01-01 are in the design page. *Not yet:* the whole tier.
- **2026-12-31, batch 8 (`tr-batch-8`): the next three entries, on `main` by the owner's standing permission of that day for clean batches ([decision](OWNER_DECISIONS.md)).** *The full run:* 329 groups of tests at `1f94a6d82` on Gforth 1.0.2, as Forth and as machine code, with the planted faults that it still needed: 326 passed, in 4 h 22 min. Two of the other three failed because of the script that started the run (it left `LEAN` in the environment, which one test of the Makefile reads), one because of a fault of the test: the seeds test did not pass the machine-code engine on to the command. No fault of LeanForth was found. The test was repaired in `049446f45`; there the three groups and the seeds test as Forth passed, and the closing `make tier` ended with status 0, every block on a changed line run. After that only documents changed. *What was run before it:* at `49e011c90` the seeds made anew (the four known files, byte for byte), the 153 planted faults that the batch brings or changes (all caught) and `scripts/pre-tier.sh` with the unit tests that the batch reaches, on gforth, gforth-fast, as machine code and on Gforth 0.7.3; at `2013010f2`, which adds a test and breaks a line of names in two, `make cover-changed`: every block on a changed line ran. The [done check](../development/done-checks/2026-12-31-batch-8.md) found the behaviour right on all seven points and four texts to correct, which are corrected. *Not run:* seconds on a quiet machine, and the daily run (every file's coverage, all unit tests on Gforth 0.7.3, no Lean cache).
- **2026-12-31, the seeds made anew by LeanForth, branch `tr-own-seeds`, [reviewed](../development/forth-reviews/2026-12-31-own-seeds.md) (AI, GO), on `main` with batch 8, 2026-12-31 (plan 9.4.9e, slice 4b-1 of [OWN_SEEDS](../design/OWN_SEEDS.md)).** *What a user can do:* `bin/leanforth seeds --from DIR --out NEW-DIR` ([BUILD](../user/BUILD.md#the-seeds-made-anew)) makes the three files with Lean's code from which LeanForth starts, and their index, from the module files of Init, Std and Lean, and says of each whether it is the known one. No program of Lean's runs. *What was run:* that command on the module files that come with Lean, shut in so that no program of Lean's could be reached (`make test-elab-make-seeds`): 2 min 58 s, 5.6 GB, and all four files are the known ones, byte for byte. *Not yet:* the same from module files that `build` made (slice 4b-2).
- **2026-12-31, less waiting by the clock, branch `tr-speed-9`, [reviewed](../development/forth-reviews/2026-12-31-speed-9.md) (AI), on `main` with batch 8, 2026-12-31 (plan 9.4.9zzzx).** *What a user can do:* nothing new; the same reports, sooner. *What changed:* a run notices at once that one of its helping processes has ended, where it slept up to 0.2 s; the threads that read module files take their memory in large pieces and wait less for each other ([ADR 0041](../adr/0041-loading-with-workers.md), point 11); six more of our words run as machine code. *What was run:* `import Mathlib` with `--kept` on a busy machine (load 16), 14.3 s in place of 18.9, the middle of three runs. *Not yet:* the seconds on a quiet machine.
- **2026-12-30, words for actions in LeanForth files, the second of three pieces, branch `tr-programs-b`, reviewed twice ([Forth](../development/forth-reviews/2026-12-31-programs-b-forth.md), [meaning](../development/forth-reviews/2026-12-31-programs-b.md); AI, GO), on `main` with batch 8, 2026-12-31 (plan 9.4.10l, 9.4.10m; [design, section 12](../design/LEANFORTH_PROGRAMS.md)).** *What a user can do:* write a program with `do[ ... ]do`, `if ... else ... then`, `for: x ... end for`, `begin ... while ... repeat`, `match-with`, `try` and texts with values in them ([the words](../user/LF_PROGRAMS.md#actions)), or get it from `bin/leanforth convert`. In Mathlib's 465 program files 7,219 of 8,551 commands (84.4 %) are translated, 548 mixed, 784 still Lean, each held against Lean's reading of it; 106 files are translated in full. All 465 were written and read back; 29 were also run: nothing refused, no constant different, 22 with status 0 and seven with status 7 for constants with a made-up number in their name. (Measured before the answers to the reviews, not again since.) *New since the reviews:* a name in a pattern is a variable, whatever else the library calls so; before, `| ' dbl some => 5 dbl` was accepted and misled. *What does not work:* quotations, `macro`, `elab`, `initialize`, `let rec` and a term `if let` stay Lean text; the first four are the third piece.
- **2026-12-31, batch 7 (`tr-batch-7`: the next four entries) has its full tests, on Gforth 1.0.2; the owner said yes to the merge that day once the closing checks were clean ([decision](OWNER_DECISIONS.md)).** *What was run:* all 350 groups of tests at `d48b28898`, as Forth and as machine code, with the planted faults: 350 passed. Then `make tier` at `0896cc020`, which repeats what the later tests reach: status 0, every block on a changed line run, 200 of 200 faults caught. `src/` and the Makefile are the same at both. The unit tests that the batch reaches passed on Gforth 0.7.3 at `d2f6a7937`, whose `src/` is the same too; of the tests changed after it, `tests/lib/task.fs` and `tests/text/{lean,read,round}.fs` were run there again. *What the checks found:* 35 places on changed lines that no test had run, at `d48b28898`: 34 have tests now, one cannot be reached and is recorded so (`src/text/met.fs`); no wrong verdict. *Not run:* what only `make daily` runs.
- **2026-12-31, Gforth 1.0.0 is no longer supported, in batch 7, approved by the owner on 2026-12-31 for `main` once the closing checks are clean ([decision](OWNER_DECISIONS.md)).** *What a user sees:* with Gforth 1.0.2 nothing changes. `bin/leanforth` refuses 1.0.0, whether from `GFORTH`, from the `PATH` or in `.tools/gforth`, with status 5 and the command that installs 1.0.2 beside it; `.tools` is never changed. *What stays:* Gforth 0.7.3 as the host that shows the sources are portable. The tests run on 1.0.2.
- **2026-12-30, all of Lean's `Init` made from its sources, branches `tr-own-3` and `tr-own-4`, reviewed, in batch 7, approved by the owner on 2026-12-31 for `main` once the closing checks are clean (plan 9.4.9e, slices 3b-2 and 3b-3).** *What a user can do, on the branch:* `bin/leanforth build Init --source T/src/lean -o DIR --jobs 2` with Lean's four build options ([BUILD](../user/BUILD.md)) makes the module files of all 653 files of `Init`. *What was run:* that command, 16 min 35 s, 1.9 GB at most: every constant accepted by our kernel or, `unsafe` and `partial` ones, passed by Lean's relaxed check, which proves nothing; all 3,265 files Lean's, byte for byte. Ended by `kill -9` after 329 modules, the same command made the other 324 and gave the same report. *Since then:* all of `Std` and 1,045 of `Lean`'s 1,227 modules made in a trial that is not through; three of their files were not Lean's bytes, one by a fault of ours, repaired on `tr-own-4`, two in a module whose shipped files another Lean had made ([OWN_SEEDS](../design/OWN_SEEDS.md)). *Not yet:* the rest of `Lean`, Mathlib, and seeds of our own: what elaborates the files is still Lean's code as Lean compiled it.
- **2026-12-30, module files read by several threads, reviewed twice, in batch 7, approved by the owner on 2026-12-31 for `main` once the closing checks are clean (branch `tr-load`; plan 9.4.9zzzv; [ADR 0041](../adr/0041-loading-with-workers.md)).** *What a user can do, on that branch:* nothing new; `bin/leanforth elab FILE.lean` reads the files behind the imports with up to four threads, `--loaders 0` as before, with the same report. *Seconds on a quiet machine* (on `tr-load` at `66577586c`, middle of three, the engine gforth-fast 1.0.2): `ring` over Mathlib, a second run with `--kept` 17.4 to 9.9, `--final` 20.1 to 13.7; Lean 4.6. *Found on the way and repaired there:* Ctrl-C during a wait for the job pool left a run waiting for ever, `check --jobs` too (repaired in the pool itself, `src/lib/task.fs`; where Ctrl-C cannot be held, on any processor but x86-64, no command uses the pool); the pool's workers had the main program's return stack whatever `task-return-cells` said. *Open:* Ctrl-C at two bad moments (plan 9.4.9zzzw).
- **2026-12-30, words for programs in LeanForth files, the first of three pieces, and what Lean read held against the words, branches `tr-programs-a`, `tr-open-in` and `tr-round-trip`, reviewed, in batch 7, approved by the owner on 2026-12-31 for `main` once the closing checks are clean (plan 9.4.10l; [design](../design/LEANFORTH_PROGRAMS.md)).** *What a user can do, on the branch:* write texts, characters, names as data, arrays, `Q( )`, `syntax`, `opaque`, `register_option` and any command as `COMMAND[[ ... ]]` ([the words](../user/LF_PROGRAMS.md)), or get them from `bin/leanforth convert`. In Mathlib's 465 program files 5,979 of 8,551 commands (69.9 %) are translated, before 5,040 (58.9 %); measured before the comparison with Lean's reading was built, and not again since. *What does not work:* `do` blocks, `match` in programs, quotations, `macro` and `elab` stay Lean text; they are the next two pieces. *What the check of the texts does not see* ([LF_TEXT](../user/LF_TEXT.md)): which variable or constant a name is, so a pattern's variable with the name of a function reads as that function (plan 9.4.10m; repaired for patterns in batch 8); the grouping inside `lean[ ... ]lean`; what a sign means; `macro_rules` and `elab_rules`.
- **2026-12-31, batch 6 (`tr-batch-6`: the next four entries) has its full tests, on Gforth 1.0.2 alone.** *What was run:* `make tier` ended with status 0 at `04fb3e001`: every group of tests as Forth and as machine code, the planted faults, and the coverage of the changed lines. Most of it was recorded on `4629dcc0e` and `af66a9d73`; what changed after them is tests and documents. The unit tests that the batch reaches passed on Gforth 0.7.3 too (at `4629dcc0e`). *Not run:* a full run on Gforth 1.0.0. Its half was stopped when the owner dropped that version ([decision](OWNER_DECISIONS.md)); 36 groups had passed there and one had failed, by a fault of the test itself. *What the full run found:* four tests that no longer fitted, and options missing in the help of `build`; no wrong verdict. *Open:* `tests/lib/copies.fs` failed once, under coverage on a full machine. It then passed 51 times and in the closing coverage run; which case it was is not known.
- **2026-12-30, the first module files made without any made by Lean, two reviews answered, in batch 6 (`tr-batch-6`), approved by the owner on 2026-12-30 for `main` once the full tests are clean (branch `tr-own-2`; plan 9.4.9e, slice 3b-1).** *What a user can do, on that branch:* `bin/leanforth build Init --source T/src/lean -o NEW-DIR --limit 50 --jobs 4` with Lean's four build options ([BUILD](../user/BUILD.md)) makes the first 50 of the 653 files of `Init` from their sources; each constant is checked before a file is written, and all 250 files are Lean's, byte for byte (`make test-elab-build`). With seeds that LeanForth does not know it makes nothing (status 4), but with `--own-seeds`. Not yet: the rest of Init, Std and Lean, going on after a stop, and seeds of our own.
- **2026-12-30, seeds that LeanForth does not know, reviewed twice, in batch 6 (`tr-batch-6`), approved by the owner on 2026-12-30 for `main` once the full tests are clean (branch `tr-seed-pin`; plan 9.4.9zzzm (1); [ADR 0040](../adr/0040-pinned-seeds.md)).** *What a user can do:* nothing new with the right seeds. With changed ones `elab --final` refuses to run (status 4), and every other run begins its report with `OTHER SEEDS` and says `accepted with other seeds`; `--own-seeds DIR` names one's own. *What stays:* a changed LeanForth can say anything. Such a run ends with status 6 at best; the owner had been told so when he said yes.
- **2026-12-30, machine code is made faster, in batch 6 (`tr-batch-6`), approved by the owner on 2026-12-30 for `main` once the full tests are clean (branch `tr-speed-8b`).** *What a user can do:* nothing new. A run that compiles much of Lean's code takes fewer instructions: a small `omega` theorem without imports 27.0 to 24.4 G (counted on the branch, not in seconds). *How:* an instruction that Gforth's assembler has written once is copied the next time; the test compares both, byte for byte.
- **2026-12-30, module files mapped, and a list of the good ones: tried and rejected (branches `tr-speed-8b`, `tr-checked-files`; plan 9.4.9zzzt; [ADR 0038](../adr/0038-mapped-module-files.md), [ADR 0039](../adr/0039-checked-module-files.md)); switched off in batch 6, the code taken out on `tr-load`.** *What a user can do:* nothing new; every module file is read into our own memory as before. *Why:* on ext4 a user's program can change a mapped file without a new time of change; the review of the joins had a theorem accepted that is false of the module that was opened. *In the same batch, a repair of a fault that is on `main`* (branch `tr-kept-digest`; approved with the batch): a file of kept proofs that was refused, being damaged or another LeanForth's, was written out again with its rows as this LeanForth's own, and the next run believed them. It needed `LEANFORTH_KEPT` to name one file for both. Now those rows are let go.
- **2026-12-30, an index beside the seeds, in the batch approved for `main` that day (`tr-batch-5`; plan 9.4.9zzza; [ADR 0036](../adr/0036-seed-index.md); reviewed twice; [done check](../development/done-checks/2026-12-30-batch-5.md): works end to end).** *What a user can do:* `scripts/make-seeds.sh --index DIR` makes `seeds.index` in a few seconds, and `scripts/make-seeds.sh DIR` makes it with the seeds; a small file then takes about a quarter less time (three runs of one file: about 4.1 s in place of 5.4 s). Without it, or with a damaged one, `elab` has the same report and status and says why it was not used. `--final` never uses it. *What stays:* the index is known by its SHA-256, the seeds are known since the entry above.
- **2026-12-30, more spellings in LeanForth files, in batch 5 (`tr-batch-5`; plan 9.4.10; reviewed; batch 5's done check: works end to end).** *What a user can do:* write them in a `.lf` file by the manual ([LF_TEXT.md](../user/LF_TEXT.md)), or get them from `bin/leanforth convert FILE.lean -o FILE.lf`, and have both checked by `elab`. In the done check's own two files 31 of 32 commands were translated and one was mixed (`grind_pattern`). *What does not work well:* the line `proved:` shows a set of pairs by the function that Lean makes of it (plan 9.4.10k).
- **2026-12-30, `leanforth warm --jobs 2`, in the same batch (plan 9.4.9zzzb; [ADR 0035](../adr/0035-warm.md); reviewed twice; the same done check: works end to end).** *What a user can do:* with `--jobs 2` the run of the text alone goes on beside the quick run, so an accepted attempt with `after` no longer takes longer than one without. Twelve requests, right, wrong, endless and noisy ones, had the same answers with one job and with two. *What it does not do:* no clean checker waits beside it yet.
- **2026-12-30, a theorem that two modules prove, in the same batch (branch `tr-repairs`; [BI-21](BEYOND_LEAN.md); reviewed three times; no done check of its own).** *What a user can do:* `bin/leanforth check --olean MODULE --session` checks the second module's proof too, by itself, and refuses a wrong one by name ([COMMAND_LINE.md](../user/COMMAND_LINE.md)). *What was run:* all of `Init`, 65,371 constants accepted and none refused, all 16 second proofs accepted (commit ab687046d). *What it does not do:* without `--session` the earlier proof is not checked; whether a module imports what it names is not asked (plan 9.4.9zzzq).
- **2026-12-30, what LeanForth still refused in Lean's own library files, the first part of our own compile of Lean's library, in the same batch (branch `tr-own-1`; plan 9.4.9e, slice 3a; [ADR 0037](../adr/0037-quotient-in-the-session.md), [ADR 0023](../adr/0023-relaxed-mode.md), Amendment 1).** *What a user can do:* `bin/leanforth elab Init/Prelude.lean -o Prelude.olean` ends with status 0 and writes the bytes that Lean ships; before, it stopped at `init_quot`. New are the quotient in a file that imports nothing, `unsafe inductive`, imported `unsafe` definitions of a `mutual` block, the option `interpreter.prefer_native=false`, and equal big numbers as one object in a module file. *What was run:* 113 of Lean's 2,374 library files with one version of the code, all with status 0 and Lean's bytes (their imports checked, with kept proofs used); 105 planted faults, 103 caught and 2 that change nothing that can happen; the 494 test exports before and after, the same but for the 17 with unsafe types. The code is reviewed ([trust](../development/forth-reviews/2026-12-30-own-1-trust.md), [Forth](../development/forth-reviews/2026-12-30-own-1-forth.md)) twice, and every finding answered; [done check](../development/done-checks/2026-12-30-batch-5.md): `Init/Prelude.lean` works end to end. *Not done:* the other library files.
- **2026-12-29, `leanforth warm`, a LeanForth that stays loaded, in the batch approved for `main` that day (plan 9.4.9zzzb; [ADR 0035](../adr/0035-warm.md)); reviewed by a Forth and a trust reviewer, both slices.** *What a user can do:* `bin/leanforth warm START.lean` loads the imports once and then answers one attempt after the other, a line of JSON each ([WARM.md](../user/WARM.md), with a Python example); `after` goes on from an earlier attempt. Only a run of the text alone gives status 0. *What it does not do:* no clean checker waits beside it yet, so an accepted attempt over Mathlib takes some seconds; Lean's own server is quicker.
- **2026-12-28, a Lean file written as a LeanForth file, more words on branch `tr-convert-3` (plan 9.4.10b; reviewed twice, all findings answered; in the batch approved for `main`, the new spellings approved by the owner that day).** In a sample of 202 files from all of Mathlib 8,697 of 8,800 commands (98.8%) are **translated** (every part in Forth words) and 158 of the 202 files are translated in full; 62 commands are **mixed** (Forth words with a Lean part inside, a term in the arguments of an attribute or in a notation's pattern too) and 41 are **still Lean** (the whole command stands as Lean text). In this sample the text was written and read back only, with imports on trust. *What a user can do there:* `bin/leanforth convert FILE.lean -o FILE.lf`; its last lines say whether the file is translated in full, and count the three kinds. Of the sample 57 files ran both ways, with their imports checked; one of their 3,034 constants, a helper that Lean makes for a file's own sign, differs in a number that Lean makes up. Of `Mathlib/Logic` 2,699 of 2,723 commands (99.1%) are translated and 34 of the 47 files in full, all with Lean's constants.
- **2026-12-28, the imports of one file checked on several processors, built on branch `tr-parallel`, reviewed twice, in the batch approved for `main` (plan 9.4.9zzzc; [ADR 0031](../adr/0031-import-checks-in-parallel.md)).** `bin/leanforth elab --final --jobs N FILE.lean`, and the same with `--kept`; one processor stays the default. Two small theorems over Mathlib with `--final`: 119, 80 and 63 s by the clock for N = 1, 2, 4, with the same report. Not for lists.
- **2026-12-28, kept proofs for a run without a switch (plan 9.4.9zzp, slice 4): built, default off; waits for faster runs and the owner's yes.** `bin/leanforth elab FILE.lean` stays the run with `--no-kept`; `--kept` by name keeps proofs. New for every run, on branch `tr-batch-3`, not integrated: the code of a Lean file cannot write to the kept proofs through LeanForth's words.
- **2026-12-27, a Lean file written as a LeanForth file, reviewed four times, integrated 2026-12-28 (plan 9.4.10f).** `bin/leanforth convert FILE.lean -o FILE.lf` writes headers, terms, signs and now `by` proofs, definitions by cases and fields in words, and leaves as Lean text what has no word yet. The 47 files of `Mathlib/Logic` ran as Lean files and as texts; both gave Lean's constants. Of their 2,723 commands 2,519 are translated (every part in Forth words), 150 mixed, 54 still Lean.
- **2026-12-27, `elab` writes module files, integrated 2026-12-28 (plan 9.4.9d; [reviewed three times](../development/forth-reviews/LOG.md), [done check](../development/done-checks/2026-12-28-kept-output-convert.md): works end to end).** *What a user can do:* `bin/leanforth elab FILE.lean -o FILE.olean`, and `elab --all LIST -o DIR` for many files, write the module files that `lean -o` writes, for the accepted files only ([how](../user/ELAB.md#writing-the-module-file)). All 47 files of `Mathlib/Logic` in one list: 235 of 235 parts byte for byte those that Mathlib ships. Imports still come from Lean's files; the rest of Mathlib was not run with `-o`, but for eight small files.
- **2026-12-27, readable LeanForth text, integrated (plan 9.4.10, 9.4.10a).** The owner put the conversion next, before LeanForth's own compile, and Mathlib will run by sections, each file as Lean text and as LeanForth text ([LEANFORTH_TEXT.md](../design/LEANFORTH_TEXT.md), brought up to date the same day). *What a user can do now:* `bin/leanforth elab FILE.lf` for text written by hand with the words of [LF_TEXT.md](../user/LF_TEXT.md) (slice T1a); it prints each statement when Lean reports no error, as the kernel holds it and by the notations of the imports alone, refuses a file of which it would pass over a word, and shows mistakes at their line and column. The Forth review's 15 findings are answered ([review](../development/forth-reviews/2026-12-27-leanforth-text-t1a.md)); the done check read the state before those repairs; there is no `convert` to this text yet (slice T1b, next).
- **2026-12-27, a final run, reviewed twice, the findings worked in, integrated (plan 9.4.9zzp; [ADR 0029](../adr/0029-kept-results.md), slice 1 of four).** `bin/leanforth elab --final FILE.lean` checks a finished file from nothing by a process that ran none of the file's code, takes nothing on trust, gives status 6 while a `sorry` is left, and prints one SHA-256 over the list of the files that the run rested on, which a second machine can compare ([ELAB.md](../user/ELAB.md#the-final-run)). Slices 2 and 3, `elab --kept FILE.lean` and `--kept --all LIST`, are integrated since 2026-12-28: a second run of one file believes the imported proofs that an earlier run checked (three files of Mathlib: about a third to a quarter of the processor time). Slice 3, `--kept --all LIST`, is joined there too, with `elab -o` beside it; both were reviewed three times, the last time "go" (one finding was high, and is repaired: a list could lose an axiom from a report): over the 47 files of `Mathlib/Logic` one process took 654 s the first time and 460 s the second (611 and 398 s of processor time; a plain list 585 s of it), with equal verdicts and axioms for all 2,535 declarations. *Not there yet:* `leanforth kept`, the guard of K10, and keeping by default (slice 4).
- **2026-12-26, all of Mathlib and all of Physlib went through `elab --all` (plan 9.4, 6.1.8).** Mathlib: 8,545 of its 8,625 files equal to Lean's published build (code of ac0de0b2c, before the two merges of 25 December). Of the other 80, 53 were run again with later code (38e1854dd): all status 0 and equal. Ten differ from the published build and match a fresh run of pinned Lean. The last 17, on Witt vectors, need the entry below; with it all 17 are equal. So each file has passed with some version, not all with one. Physlib (191d3baf9): 1,120 of 1,122 files equal, 11 of them with a declaration NOT PROVED; two stopped at the run's memory limit of 8,000 MB. Alone with 24,000 MB, `PointGroup/Cubic.lean` is equal too (1,764 processor seconds), and `Units/Exponent.lean` stops at one lemma, a calculation with fractions by `rfl`, after 1,000,000,000 steps (status 3). Memory ran out once during that run; 14 files that the system ended ran again. Not run: the linter options of either library.
- **2026-12-28, machine code for our own words outside the checker, on branch `tr-native` (plan 9.4.9zzzg, slice 1 of three; [ADR 0034](../adr/0034-machine-code.md)): built, reviewed, in the batch approved for `main` on 2026-12-29 with slices 2 and 3.** *What a user can do, on the branch:* the same `bin/leanforth elab FILE` and `convert` with fewer instructions: a small theorem over Mathlib 128 billion in place of 155 billion, 20.1 s in place of 23.2 s; the 47 files of `Mathlib/Logic` 2,022 billion in place of 2,408 billion, with the same results ([KERNEL_SPEED.md](../development/KERNEL_SPEED.md), section 21). `--no-machine-code` turns it off. *Slice 2, Lean's functions, on branch `tr-native-2`, built and tested alone, Forth review answered:* the theorem 126 billion, the 47 files 1,792 billion, the same results (section 22). *Slice 3, the checker's words, on branch `tr-native-3` with the two others and the third batch (2026-12-29), built, reviewed three times by a kernel and trust reviewer, switched on by the owner's yes of 2026-12-29, for `--final` too:* with it `Analysis/Convex/Radon.lean` takes 31 s in place of 58 s, 65 s without machine code; native Lean 2.1 s, which believes the imported proofs (section 23). *What it does not do:* `run` stays Forth, and so do `check` with `--record` and saved snapshots; it needs `gforth-fast` 1.0.0 or 1.0.2 on x86-64. `--no-machine-code` runs all as Forth, `--final` too, and the tests that check proofs run both ways.
- **2026-12-28, `elab --trust-imports` on files that it refused without need, built on branch `tr-speed-6`, in the batch approved for `main` ([reviewed](../development/forth-reviews/2026-12-28-trust-twins.md): GO; plan 9.4.9zzu; [ADR 0026](../adr/0026-trusting-the-imports-of-a-module-file.md), last amendment).** *What a user can do now, on the branch:* run the quick check on files that use a theorem which Lean itself made in two modules, `ite.congr_simp` for one. Four files of Mathlib that ended with status 2 end with 6, accepted on trust. *What does not work:* `Mathlib/RingTheory/WittVector/Isocrystal.lean` still ends with status 2 with this switch; without the switch the question does not arise. It touches what counts as an import's constant; the owner said yes to the merge on 2026-12-28 ([OWNER_DECISIONS.md](OWNER_DECISIONS.md)), once the full tests are clean.
- **2026-12-28, the kernel's own steps made cheaper, verdict version 11 (plan 9.4.9zzze, [ADR 0033](../adr/0033-cheaper-kernel-steps.md)): built on branch `tr-checker`, reviewed twice ([kernel](../development/forth-reviews/2026-12-28-checker-kernel.md), [Forth](../development/forth-reviews/2026-12-28-checker-forth.md)), the findings answered, in the batch approved for `main`.** *What a user can do now:* nothing new; the same commands with less work. All of `Init` took 433 s of processor time in place of 565 s, every declaration accepted as before; whole `elab` runs of six files 1.7 to 19.4 % fewer instructions. *What a user sees:* the number of steps that a check reports is another one, mostly smaller, and a snapshot saved before is read but every declaration in it is checked again, once. *What does not work:* nothing new is known. *Open:* the full tests, on which the owner's yes of that day depends.
- **2026-12-28, a batch of speed steps of `elab`, on branch `tr-speed-7` (plan 9.4.9zzx and 9.4.9zzy, [ADR 0030](../adr/0030-constants-without-text.md)): reviewed twice ([Forth](../development/forth-reviews/2026-12-28-speed-7-forth.md), [trust](../development/forth-reviews/2026-12-28-speed-7-trust.md)), the findings answered, in the batch approved for `main`.** *What a user can do now:* nothing new; the same commands with fewer instructions. Constants go to the kernel without being written as text: 6.9 % fewer over 67 files of Mathlib, 7.7 % for a small theorem. Then the hottest words were counted a second time: another 9.9 % for a small theorem and 4.1 % over the 67 files. Every report is equal. The first step changes how the checker gets what it checks, so its merge was asked by itself; the owner said yes on 2026-12-28, once the full tests are clean.
- **2026-12-28, two small speed steps of `elab`, integrated (plan 9.4.9zzr).** *What a user can do now:* the same commands with 1 to 3 % fewer instructions: the 47 files of `Mathlib/Logic` 2,909 billion in place of 2,977 billion, 20 other files of Mathlib 10,430 billion in place of 10,784 billion, a small theorem over Mathlib 201 billion in place of 203 billion ([KERNEL_SPEED.md](../development/KERNEL_SPEED.md), section 15). The reports of these runs and of 539 pinned exports are equal to those before. *What changed:* (1) a walk that only reads what the kernel has accepted asks once before it and once after it whether the input is untouched, not at every read ([ADR 0012](../adr/0012-checked-environment.md), Amendment 6); (2) the hash tables count their look-ups only for a bench that asks; (3) a report that cannot read a declaration's axioms, because memory was damaged by a fault of ours, now always ends as an internal fault; one question took them for "no axioms", which means proved. No run was found in which a user was told so. *What does not work:* nothing new is known. *Open:* a second look at the answers to the [review](../development/forth-reviews/2026-12-28-speed-steps-5.md), the full tests, and the merge.
- **2026-12-27, two more speed steps of `elab`, integrated 2026-12-28 (plan 9.4.9zzq).** *What a user can do now:* the same commands, `bin/leanforth elab FILE` or `elab --all LIST`, with about an eighth fewer instructions. Counted with one process against `2ea395ba9`: three files of Mathlib with `--all --compare-all` take 1,214 billion in place of 1,377 billion, the 47 files of `Mathlib/Logic` 2,976 billion in place of 3,337 billion, a small theorem over Mathlib 203 billion in place of 230 billion ([KERNEL_SPEED.md](../development/KERNEL_SPEED.md), section 14). All statuses, verdicts, axioms and comparisons with Mathlib's own module files are equal to those before. *What changed:* (1) what a walk over a term remembers lies in a small table made for it, `src/lib/duo.fs`, in place of the general one; [BRIDGE.md](../development/BRIDGE.md) says of each table what its keys are and why none outlives the object it speaks of. (2) 289 more short words are compiled in place, those that four counted runs of `elab` call most, the kernel's among them; no rule of the kernel changed. *What does not work:* nothing new is known. The [Forth review](../development/forth-reviews/2026-12-27-speed-steps-4.md) found no wrong answer and asked for tests, which are made. *Open:* the full tests, a comparison of the module files that `-o` writes (that switch is on branch `tr-write`), and a run over the 100 files used before; seconds were not measured, the machine was shared.
- **2026-12-27, a faster start of `elab`, integrated ([review](../development/forth-reviews/2026-12-27-kernel-tables-and-small-steps.md)).** *What a user can do now:* the same commands, with less processor work. Measured by the [done check](../development/done-checks/2026-12-27-kernel-speed-text.md) together with the kernel's tables, against `main` (305c9456d): one tiny theorem 6.6 s in place of 10.1 s (35 % less), one with `omega` 13.0 s in place of 16.0 s, six Mathlib files 1,416 s in place of 1,612 s (12 % less, one run on a busy machine, all 202 declarations equal). *What changed:* the seeds' function bodies are read at their first use, module files are relocated in one walk, short words of the step text and of JSON are compiled in place. *What does not work:* a malformed line in a body that a run never needs is no longer found by that run; a needed one gives status 4.
- **2026-12-27, the kernel's tables as Lean's, integrated (plan 9.4.9zzo, 9.4.9zzm; [ADR 0014](../adr/0014-definitional-equality.md), Amendment 13).** *What a user can do now:* the same commands; some declarations that compute with numbers need far fewer steps, and one Physlib file that stopped at the step limit (`Units/Exponent`) is accepted, its 116 constants Lean's, in 47 s ([done check](../development/done-checks/2026-12-27-kernel-speed-text.md)). *What changed:* a number that the kernel computes is recognised when it is computed again; the table of head normal forms keeps what Lean's keeps; a declaration's type and value are checked with one set of tables; and a part `s.1` of a hidden constant is `unknown constant`, as in Lean, so the three cases `hidden-name-*` of `tests/elab/modules.txt` get Lean's status 1. `make test-lean-tables` compares 1,981 declarations with pinned Lean. *What does not work:* saved libraries (snapshots) are checked again once, since the verdict version is 10. Both reviews are done and answered ([Forth](../development/forth-reviews/2026-12-27-kernel-tables-and-small-steps.md)). *Open:* the full tests, a run over all of Mathlib, and the owner's yes to the merge.
- **2026-12-27, two speed steps of `elab`, integrated (plan 9.4.9zzj; [ADR 0024](../adr/0024-two-checks-of-a-module-file.md), the amendment "the first check takes imports as Lean does").** *What a user can do now:* the same command, `bin/leanforth elab FILE` or `elab --all LIST`, with less processor work. Measured with `--all --compare-all`, two files side by side, against `b4dffc342`: 20 files of Mathlib take 13,344 billion instructions in place of 18,374 billion (1,403 processor seconds in place of 2,093), and 17 files on Witt vectors and perfectoid rings 7,385 billion in place of the 11,360 billion of branch `tr-witt`'s own run. All 1,115 and 431 entries of the reports are equal to those before. *What changed:* (1) the 110 short words that the checker calls most are compiled in place ([review](../development/forth-reviews/2026-12-26-words-in-place.md)); no verdict or number of steps changed. Alone it took 23 % off the 20 files. (2) The first check of a file with a `module` header, which only answers Lean's code, no longer asks our kernel about the imports, as Lean does not ask either; the second check, which alone says `accepted`, checks them as before ([review](../development/forth-reviews/2026-12-26-imports-as-lean.md), [trust review](../development/forth-reviews/2026-12-26-imports-as-lean-trust.md)). Two locks stand before every line that says `accepted`; each was tried alone. A constant that an import hides from the file is unknown to the first check, as in Lean, so more files that Lean refuses are refused here too; but one shape, a question of the file's code about a part `s.1` of a hidden constant, now gets status 0 where it got status 2, and Lean refuses the file. The done check's own 16 files (10 of Mathlib, 3 of Physlib, 3 without a header) took 2,634 processor seconds in place of 3,604, about a quarter less, with all 864 entries equal. *What does not work:* some files written for the purpose still get status 0 where Lean refuses them, without a false theorem ([ELAB.md](../user/ELAB.md) lists them; plan 9.4.9zzm, 9.4.9zzn); a file whose code uses a hidden constant through a second environment can get status 2, or in one known case 1, where Lean accepts it; a hostile import can keep `elab` busy.
- **2026-12-26, an import that only its hidden parts make right, integrated 2026-12-27 (plan 9.4.9zzg; [ADR 0024](../adr/0024-two-checks-of-a-module-file.md), last amendment; [review](../development/forth-reviews/2026-12-26-assumed-imports.md); [done check](../development/done-checks/2026-12-26-assumed-imports.md): MIXED, its texts corrected).** Lean shows a `module` file only a part of its imports. `WittVector.comm_ring_aux₂` is ill typed over that part and right over the whole; Lean asks its kernel neither way. The first check now takes such an import without a verdict, and the second, over the whole imports, judges it as before. A wrong import of that kind is `rejected`, status 1, and the message names its module (status 2 before). Two limits, both in [ELAB.md](../user/ELAB.md): a hostile import can keep `elab` busy, and some files written for the purpose get status 0 where pinned Lean says `unknown constant` (plan 9.4.9zzh, 9.4.9zzi).
- **2026-12-26, three correct Mathlib files no longer end with status 2, and a list says why a file has it ([review](../development/forth-reviews/2026-12-26-batch-without-shared-check.md)).** `Limits/Shapes/WidePullbacks.lean`, `Order/LiminfLimsup.lean` and `Topology/Order/LeftRightLim.lean` try declarations that the kernel refuses, and our exception now has Lean's own type in it. A file's line in `elab --all` names the first cause of a status 2. Half an index of the imported modules, left by a throw while it is made, is never taken for the whole. A planted fault's test that uses more than 8 GB is ended. The shared first check (slice 3 of [ADR 0025](../adr/0025-library-checked-once.md)) was built, measured and left out: it saved too little (plan 9.4.9zzf).
- **2026-12-25, imported `unsafe` constants, a higher step limit, faster runtime words, integrated (plan 9.4.9zza, 9.4.9zzb; [ADR 0027](../adr/0027-unsafe-imports.md); [done check](../development/done-checks/2026-12-25-unsafe-speed-limit.md): MIXED, its texts corrected).** (1) `bin/leanforth elab FILE` checks the imported `unsafe` and `partial` constants that a file's own unsafe code uses, in Lean's relaxed mode, and counts them apart; they prove nothing, and a safe declaration over one is refused as before. Ten Mathlib files that had stopped on them now end with status 0, all constants equal to Lean's. An imported `unsafe inductive` type is still not supported. (2) One declaration may take 1,000,000,000 steps (100,000,000 before): `Polynomial/Derivative.lean`, `ModuleCat/Presheaf/Free.lean` and `Indization.lean`, which had stopped, are equal to Lean's. (3) The runtime's short words are compiled in place: the same 20 reports, with 20 % less processor time in the files' own copies; the library's check is not faster, so that whole run took about 4 % less. (4) `scripts/mathlib-survey.py` compares a file that differs from Mathlib's published build with a fresh run of pinned Lean.
- **2026-12-25, two holes closed in what a file may rest on (rules R2 and R7 of [ADR 0024](../adr/0024-two-checks-of-a-module-file.md)), integrated.** (1) In the first check of a `module` file a hidden `unsafe` or `partial` constant had lost its mark; no file got status 0 by that alone, in 9 attack files and every mode. (2) With two constants of one name, one of them in a module that Lean leaves out, `elab FILE` could check the file over the wrong one: status 0 for `v = 2` where the import proves `v = 1`. `False` was not accepted. Both end with status 2 or 4 now, in every mode ([trust review](../development/forth-reviews/2026-12-24-mark-kept-trust.md)). A file that itself uses such a doubled name gets 2 alone too, as `--all` gave before; none of the first 3,000 files of Mathlib does.
- **2026-12-24, the kernel's exceptions are Lean's, a sleep lets other tasks run, and `--one-run` surveys a library in one run (plan 9.4.9zu to 9.4.9zy; integrated 2026-12-25).** Lean code that catches the kernel's refusal of a declaration, or asks `Lean.Kernel.check`, gets the same exception with the same terms as in Lean; where it can be another, the report says so, status 2 ([ELAB.md](../user/ELAB.md)). A file that sleeps in a loop until a task has done something now ends. `scripts/mathlib-survey.py --one-run` checks a sample with one `elab --all`: Mathlib 100 of 100 files equal to Lean's (8,069 processor seconds, 4,161 of them once for 113,174 library constants, 71 minutes, about 11 GB; on 22 December 93 of 100, 320 a file), Physlib 99 of 100 (10,698 processor seconds), one not supported (an `unsafe` instance). The [done check](../development/done-checks/2026-12-24-check-once-and-answers.md) said MIXED, nothing accepted falsely; its points are answered at its end. Left: two limits that a file's code can give the kernel itself (9.4.9zz). Open: the full tests, the owner's yes.
- **2026-12-24, `elab --all` checks each library constant once ([ADR 0025](../adr/0025-library-checked-once.md), stage B), integrated 2026-12-25.** The 100 Mathlib files of the survey of 2026-12-22 in one run: all with status 0, their 7,064 constants equal to Lean's (then 93 of 100); 7,794 processor seconds in all, 36 a file and 4,166 once for the library, where a file took 320 on average; 72 minutes with two files side by side. For all 8,423 files that would be about 95 to 120 processor hours (estimated; about 750 before). Reviewed twice ([review](../development/forth-reviews/2026-12-24-check-once.md)). The done check and the full tests are done; the owner said yes on 2026-12-24.
- **2026-12-24, many Lean files in one run, and tasks that wait (plan 9.4.9zo, 9.4.9a), integrated 2026-12-25.** `bin/leanforth elab --all LIST` checks each file that `LIST` names with one command and reads Lean's module files once; the library's constants are still checked again for each file (in that branch; the entry above changes it). `--separate` starts a process a file ([ELAB.md](../user/ELAB.md#many-files-in-one-run)). A file whose tasks wait for each other now runs to its end, up to 4,000 waiting at once (beyond that status 3, also for a long chain that `elab` accepted before): `Mathlib/Analysis/LocallyConvex/WithSeminorms.lean`, status 0, its 187 constants equal to Lean's. A file whose code loops until a task changes something, without waiting or sleeping, still never ends. Plain `elab` changes too: every file goes through one new word of the kernel, `kss-set-grow`. Reviewed ([joins](../development/forth-reviews/2026-12-23-batch-joins.md)); the done check found nothing accepted falsely, and texts and two outputs that said too much, since corrected. The done check confirmed the corrections. The full tests passed on 2026-12-24: 431 of 431 planted faults caught, the corpus of `elab` 208 runs, the module cases 179 one by one and 106 as a list, no failure; two test files were corrected on the way. Open: the owner's yes.
- **2026-12-23, `elab` refuses a file whose code changes what the file imports while it is checked (plan 9.4.9zc, rule R10 of [ADR 0024](../adr/0024-two-checks-of-a-module-file.md)): integrated 2026-12-25.** `elab` accepted such a file, status 0, and whoever imported it could prove `False`; now status 2, with and without the `module` header ([ELAB.md](../user/ELAB.md)). [Reviewed](../development/forth-reviews/2026-12-23-import-list.md), its findings answered. Not caught: code that acts otherwise in LeanForth than in Lean, code that replaces an import's file on disk during the run (plan 9.4.9zf), code that writes into memory, code that an import runs while it is read.
- **2026-12-23, `elab --trust-imports` (plan 9.4.9y, [ADR 0026](../adr/0026-trusting-the-imports-of-a-module-file.md)): integrated 2026-12-25.** For one `module` file, the second check is left out and what the imports hide is believed; every line says `accepted on trust` and the status is 6 at best ([ELAB.md](../user/ELAB.md#trusting-the-imports)). `Mathlib/AlgebraicGeometry/Morphisms/QuasiCompact.lean`: 115 processor seconds in place of 905 on the same day. A wrong proof hidden in an import is not found: that is the risk, and why it is no full check. [Reviewed](../development/forth-reviews/2026-12-23-trust-imports.md): code of the file itself could supply such a proof; it cannot now.
- **2026-12-23, first look at Physlib (plan 6.1.8): 12 of 12 files accepted.** Physlib v4.35.0 is built on the Mathlib commit we use. Of its 665 files with a declaration (libraries `Physlib` and `QuantumInfo`), 12 chosen at random went through `elab --compare`: status 0 each, every constant equal to pinned Lean's, 443 CPU seconds a file on average. One theorem is reported NOT PROVED, rightly: its source has a `sorry` (`QuantumInfo/States/Mixed/Fidelity.lean:132`). Not run: the other files, and `PhyslibAlpha`. Pinned Lean compiled the module files that the imports need. Since then `scripts/mathlib-survey.py --library DIR` surveys Physlib with a fixed sample that includes `PhyslibAlpha`; two of its files ran through it, both equal; the sample of 100 ran on 2026-12-24: 99 equal, 1 not supported.
- **2026-12-23, Lean Kernel Arena, round 2026-12 (plan 9.4.9zl): no wrong answer.** The checker (source of 1320fc97; the kernel is that of the merge) on the closed round's 238 files: of 98 bad ones 90 rejected, 7 invalid, 1 out of fuel, none accepted; of 140 good ones 136 accepted, none refused, 4 out of the default fuel (`app-lam`, `magma-list-deep-n21` and `-n36`, `magma-list-pair-n21`).
- **2026-12-23, a file's own code may ask the kernel, and a report names every axiom (plan 9.4.9zj, 9.4.9zh; [done check](../development/done-checks/2026-12-23-kernel-questions.md): CLEAN), integrated.** `bin/leanforth elab` answers `Lean.Kernel.check`, `whnf` and `isDefEq`, which some of Mathlib's tactics use; where an answer is or can be another than Lean's the report says so, status 2 (the exceptions are listed in [ELAB.md](../user/ELAB.md)). `Mathlib/MeasureTheory/Integral/IntervalIntegral/TrapezoidalRule.lean` (51 constants) and `Mathlib/MeasureTheory/Measure/Stieltjes.lean` (170), where the survey below had stopped, end with status 0 and all constants Lean's. The list of axioms of `check` and `elab` has those reached only through a block that rule B3 rejects.
- **2026-12-22, survey of Mathlib's source files (`scripts/mathlib-survey.py`): 93 of 100 sampled files equal to Lean's, none with another constant, 7 stopped** (95 % interval for the share of equal ones: 86 to 97 %; code of bd6cfdfa, 320 CPU seconds a file on average, about 750 processor hours for all 8,423). Four stopped in the false deadlock of one thread; three of them pass with later code, `Mathlib/Analysis/LocallyConvex/WithSeminorms.lean` does not (plan 9.4.9a, designed 2026-12-23: [SUSPENDABLE_TASKS.md](../design/SUSPENDABLE_TASKS.md), its locks and stacks written: the file now ends with status 0, its 187 constants equal to Lean's). Two needed a runtime function we then lacked (plan 9.4.9zj), one ran past 3,600 CPU seconds.
- **2026-12-23, translation route, slices K3, S2 and the gaps of `elab`, integrated (plan 9.4.9s, 9.4.9v, 9.4.9zd; [done check](../development/done-checks/2026-12-23-elab-modules.md): MIXED, works end to end within the limits that ELAB.md names, not Done): `bin/leanforth elab` runs Mathlib's own source files, those with a `module` header.** Each declaration is checked twice, and only the check over the imports' real constants, hidden proofs among them, is reported ([ELAB.md](../user/ELAB.md#files-with-a-module-header)). Nine small Mathlib files, `Mathlib/Order/Basic.lean` (287 declarations) and two files of analysis that rest on 44,049 and 47,304 imported constants have all their declarations accepted; the survey of 100 sampled files is above. With `--compare` a run also says whether the file's constants are those of Lean's module file (all are, in the four files compared in ELAB.md). A run that stops early, or whose code asked for something LeanForth refuses, says so and ends with status 2. Slow: a small file takes about a minute on a busy machine, most of it loading; the two analysis files took 1,243 and 1,673 CPU seconds. Reviewed by an AI, with a re-check that found nothing that blocks ([review](../development/forth-reviews/2026-12-22-translation-k3.md)); the owner approved the two choices of the [gate summary](OWNER_DECISIONS.md#files-with-a-module-header-two-questions-for-the-owner-2026-12-22-both-approved) on 2026-12-22. The done check of the two slices found that Lean code of a file can have a theorem checked over one constant and put it beside another of the same name, and that `elab` then called it accepted, on `main` too and in files without the header; such a declaration is now refused with status 2 ([review](../development/forth-reviews/2026-12-22-join.md)). So are the variants that the second done check and the reviews of the fixes found: an import given another value, a constant taken out of what Lean writes into the module file ([review](../development/forth-reviews/2026-12-22-second-environment.md)). Not noticed: Lean code that forges the list of what the file imports (plan 9.4.9zc); `check --olean` on the module file does notice it. The third done check found one more: a file with a `module` header can show the files that import it another constant than the one checked, and pinned Lean then proves `False` in one of those. **The fault was published: `check --olean` on `main` (18c74835, on GitHub) accepts such a module, status 0.** With this merge `elab` refuses it with status 2, `check --olean` and `--compare` with status 4 (plan 9.4.9zd); so is a file whose code changes what its own header says of `module`. Open: a published constant that names a missing one (plan 9.4.9ze) and a forged list of imports (9.4.9zc, 9.4.9zf). On branch int-axioms, joined onto it, the reports of `check` and `elab` name every axiom that a theorem rests on, and end with status 5 when the names are not what the kernel recorded, 3 without memory for them (plan 9.4.9zh; approved by the owner, the two later points on 2026-12-23; full tests clean on 51192874, open on the head joined with 9.4.9zj). Two or more theorems by `decide +kernel` after another declaration no longer end in a false deadlock. The choices are those of [ADR 0024](../adr/0024-two-checks-of-a-module-file.md) (each declaration checked twice; a module whose exported and private parts differ is refused, where Lean accepts it).
- **2026-12-22, translation route, slices 6a2, 6b, 6a1, 4b-1, M1 and the start-up integrated together (plan 9.4.9; [done check](../development/done-checks/2026-12-22-translation-elab.md): MIXED, works end to end for files that import nothing, Init, Std or Mathlib, not Done): `bin/leanforth elab FILE.lean`.** Lean's own code elaborates the file; LeanForth's kernel checks its declarations, one at a time ([ADR 0012 Amendment 3](../adr/0012-checked-environment.md)), and every imported constant they rest on ([ELAB.md](../user/ELAB.md)). New since the 21st: recursive `def`, `partial def`, `unsafe def` and `#eval`. The kernel checks `unsafe` and `partial` declarations by Lean's looser rules ([ADR 0023](../adr/0023-relaxed-mode.md)) and marks them `relaxed; proves nothing`; a theorem that uses one is rejected with Lean's message. Run on the merged code: the 89 files of `tests/elab/corpus.txt` end as expected (157 runs, 70 files accepted as by Lean); 18 small files that import Mathlib end with status 0 (22 to 163 s on a busy machine), the 13 with declarations accepted; all of `Init` (65,371 declarations) and 706 stored exports give the same reports and snapshots with and without the relaxed mode. Reviews: [6b](../development/forth-reviews/2026-12-21-relaxed-mode-6b.md), its re-checks [1](../development/forth-reviews/2026-12-21-relaxed-mode-6b-recheck.md) and [2](../development/forth-reviews/2026-12-22-relaxed-mode-6b-recheck-2.md), [the joined branch](../development/forth-reviews/2026-12-21-translation-int-elab.md). Refused still: files with a `module` header (nearly all of Mathlib's own; the item above changes that), `unsafe inductive`, `unsafeCast`, and two rare forms of inductive type ([ELAB.md](../user/ELAB.md), the table). Known gaps: a file that catches an unsupported operation can end with status 0 (nothing false is accepted), and some runtime functions are missing: plan 9.4.9v.
- **2026-12-21, translation route, start-up (plan 9.4.9q; integrated, done check to follow): LeanForth starts about three times as fast.** Every function of the seeds and of an import is read and checked at load, and compiled to Forth at its first call (`src/il/stubs.fs`). On a busy machine, gforth-fast, one thread, before and after: the three seeds loaded and initialised in 25.7 s and 8.5 s (2.15 GB and 471 MB, three runs each), `import Mathlib.Order.Basic` with one `#check` in 48.1 s and 22.7 s (3.48 GB and 1.85 GB). Pinned Lean starts in under a second.
- **2026-12-21, translation route, slice M1 (plan 9.4.9j) integrated ([done check](../development/done-checks/2026-12-22-translation-m1.md): MIXED, works end to end for the cases run, not Done): files that import Mathlib load.** They print what pinned Lean prints on 33 of 34 cases, and one is refused, a truncated module file on which Lean itself crashes ([RUN.md](../user/RUN.md) "Files that import Mathlib"); theorems and definitions in them are checked by the kernel, and the command `elab` reports on each. What M1 leaves open is slice M2 (plan 9.4.9k).
- **2026-12-21, translation route, slice 4b-1 integrated (plan 9.4.9; [Forth review and re-check](../development/forth-reviews/2026-12-21-translation-4b1.md); [done check](../development/done-checks/2026-12-22-translation-4b1.md): MIXED, works end to end for the cases run, not Done): inductive types and structures reach LeanForth's kernel in `prelude` files.** Lean's front end hands the block over, LeanForth builds its recursors (nested types included), the unchanged kernel checks types, constructors and recursors together, and only then are they added to Lean's environment (`src/bridge/inductive.fs`, `lctx.fs`, `add-decl.fs`). Run on the branch: 6 of 7 front-end inputs of inductive types agree with pinned Lean (`tests/il/run-fixtures.py`, inputs 29, 30, 42 to 46; 46 is a listed difference); the recursors of all 605 safe blocks of `Init` equal those of Lean's module files (`make test-recursors-bulk MODULE=Init`); `make test-kernel-calls SEED=DIR`: 232 cases, 169 equal, 63 listed differences, 0 failing. In a file that imports, `elab` checks the imported constants the block names, then the block. Refused where Lean accepts: unsafe inductive types, and a block whose header or field needs a match or a projection reduced (none found in Mathlib), or that has metadata (`@&`) where Lean's kernel reads the type as written (plan 9.4.9n), and a structure in `Sort (imax u 1)` built by a program (plan 9.4.9o; written in a file it is accepted, as Lean makes it `Sort (max u 1)`).
- **2026-12-21, translation route, slice 6d merged (4bdf2419; plan 9.4.9; [done check](../development/done-checks/2026-12-21-translation-6d.md): MIXED, works end to end for the cases run, not Done): LeanForth's kernel checks `Init` straight from Lean's module files.** `bin/leanforth check --olean Init --lean-path DIR` reads the 653 modules (1,959 files), writes their declarations as the records the kernel already reads, and checks them: 65,371 of 65,371 accepted, exit 0; 601 unsafe and partial constants are left out, not checked, and counted (checking them in Lean's relaxed mode is slice 6b, not built). The writer is untrusted and the kernel is unchanged. Not changed by this: LeanForth still cannot take a `.lean` source file that imports `Init` or Mathlib (`run` refuses its declarations); `check --olean` re-checks only what Lean has already elaborated into module files; `elab FILE.lean` (slice 6a2, being built) is the step that changes it. Reviews: [first](../development/forth-reviews/2026-12-21-translation-6d.md), [re-check](../development/forth-reviews/2026-12-21-translation-6d-recheck.md).
- **2026-12-19, translation route, step 4a integrated (plan 9.4.9; [done check](../development/done-checks/2026-12-19-translation-4a.md): MIXED, works end to end for the cases run, not Done): a declaration in Lean's front end reaches LeanForth's kernel.** Against the eight steps to "load and run all of Mathlib": steps 1, 2, 3 and 5 work for the cases below; step 4 now works for `prelude` files (files that import nothing): an `axiom`, `def`, `theorem`, `opaque` or `example` elaborated by Lean's own front end running in LeanForth is written as the records the kernel already reads, the unchanged kernel checks it, and only then is it added to Lean's environment (`src/bridge/add-decl.fs`, `export.fs`; `make test-kernel-calls SEED=DIR`: 122 cases, 92 equal to pinned Lean, 30 listed differences, 0 failing; `make test-il-frontend SEED=DIR`: 35 of 40 inputs agree, 5 listed differences). It does NOT yet check a declaration in a file that says `import Init`: the kernel does not hold Init, so `theorem two : 2 + 2 = 4 := rfl` after `import Init` is refused with "the constant 'Eq' was not checked by LeanForth's kernel" (the constant named depends on the input) and the run prints "failed" but still exits 0, as every run of this development command does: a script cannot tell success from failure by the exit status (pinned Lean accepts it; step 6, slice 6a1 on branch `tr-6a1`, approved by the owner, evidence to the owner before its merge); `#eval` is refused ("unsafe declarations are not supported yet"); inductive types, structures, mutual, unsafe and partial declarations are refused; each new declaration re-checks the session's earlier ones (5-8 ms an add at 100 declarations, about 70 ms at 1,000). Nothing the kernel did not check is reported as accepted. There is still no command that takes a `.lean` file: running one's own text needs the Lean toolchain, the dumper and 230 MB of seeds, so a user cannot do it today. Wrong source text is refused by Lean's elaborator before the kernel is asked; the kernel's own refusals are shown by the 122 hand-built cases only. After a refused `unsafe def`, a later `#check` of it still prints a line (the run result is "failed"). Checks: tier exit 0 on 805ecbd6 (the coordinator's run); 63 of 63 planted faults caught (the implementer's run); Forth reviews [4a](../development/forth-reviews/2026-12-19-translation-4a.md) and [its merge round](../development/forth-reviews/2026-12-19-translation-4a-merge.md). New plan row 9.4.9f.
- **2026-12-19, translation route, step 5a integrated (plan 9.4.9; [done check](../development/done-checks/2026-12-19-translation-5a.md): MIXED, works end to end for the cases run, not Done): Lean's module files are read, so `import Init` works in Lean's front end.** `src/rt/region.fs` (222 code lines) reads Lean 4.35's module files (`.olean` and its parts) into the runtime by relocation; `bin/leanforth run --lean-path DIR` names their folder (owner, 2026-12-19: Lean-made module files are data for the elaborator until LeanForth builds Init from source, plan 9.4.9d/e; they never make a declaration accepted). Lean's own `importModules`, running as Forth words, imports Init (653 modules, 65,972 constants, 407,664 extension entries), Std and Lean with every count equal to pinned Lean (`make test-il-import SEED=DIR`, 3 of 3). With `import Init`, Lean's front end prints what pinned Lean prints for `#check Nat.add_comm`, `#print Nat.add`, `#reduce 2 + 2`, `#check (by simp : 2 + 2 = 4)` (Lean's own `simp` running in LeanForth) and three more (`make test-il-frontend`: 11 of 15 inputs agree). It does NOT yet handle the other 4, or anything else that makes the elaborator add a declaration: a `theorem`, `example`, `def`, any `#eval` and `#check (by omega : 3 < 5)` in a file that imports Init stop with exit 5 at the kernel call, sometimes after printing a line that looks like a success (step 4a, branch `tr-4a`, reviewed, being merged), and a theorem that USES Init needs the kernel to hold Init's declarations (step 6, designed, gated). Measured the same day on one machine: `import Init` 1.6 s in LeanForth against 0.15 s native (whole run 18 s and 2.5 GB, of which 15 s is loading the seeds). A damaged module file is refused with an error message (Lean itself trusts the file). The development `run` command exits 0 whenever the run itself completes, also when Lean's messages report an error (`lean` exits 1 there); `--lean-path` without a folder exits 4. Checks: tier exit 0 on `0e09a810` (coordinator's run); 25 of 25 planted faults caught (implementer's run). Review: [5a](../development/forth-reviews/2026-12-19-translation-5a.md).
- **2026-12-19, translation route, part P3a integrated (plan 9.4.9; [done check](../development/done-checks/2026-12-19-translation-p3a.md): MIXED, works end to end for the cases run, not Done): Lean's library starts up and Lean's front end processes its first lines.** Against the eight steps to "load and run all of Mathlib": (1) running compiled Lean functions works; (2) starting Lean's whole library (the code of Init, Std and Lean; 27,568 initialisers, 0 failed, closed terms computed at first use as Lean 4.35 does) works; (3) Lean's own front end (`Lean.Elab.runFrontend`), run through `bin/leanforth run`, processes `prelude` files of `#check` lines and prints what pinned Lean prints (`make test-il-frontend SEED=DIR`, 4 of 4 cases). It does NOT yet process a definition, axiom or theorem (the run stops with exit 5 at the kernel call `elab-add-decl`; step 4, in progress on branch `tr-4a`) or any file that says `import Init` (Lean's code reports "unknown module prefix 'Init'" because module files cannot be read; step 5, in progress on branch `tr-5a`); there is no command that takes a `.lean` file yet, the inputs are fixed strings in a compiled fixture; 202 runtime words are still missing. New: a one-thread task manager from Lean's C++ (an approximation of Lean's worker threads: plan 9.4.9a), `run --keep-going` (runs every initialiser past a failure; after a failure it exits 5 and runs no function) and `run --trace-stop` (development flags), seed format 2. Checks: tier exit 0 on `9fc0d7d5` (coordinator's run); 131 of 131 run fixtures, 364 of 364 calls of Lean's functions and 8,892 of 8,892 bridge lines equal to pinned Lean (implementer's runs). Reviews: [P3a](../development/forth-reviews/2026-12-19-translation-p3a.md), [re-check](../development/forth-reviews/2026-12-19-translation-p3b-recheck.md), [P3c](../development/forth-reviews/2026-12-19-translation-p3c.md).
- **2026-12-19, translation route, part P4a integrated (plan 9.4.9; [done check](../development/done-checks/2026-12-19-translation-p4a.md): MIXED, works end to end for the cases run, not Done): Lean's C++ expression functions as Forth (`src/bridge`, 1,645 lines).** The functions of Lean's kernel library that have no Lean source and that Lean's own code calls on terms - instantiate, abstract, lift and lower loose bound variables, structural equality and ordering, level operations, replace and find, and filling in metavariables (`instantiateMVars`, delayed assignments included) - are hand-written Forth behind the runtime's word set, bound when the seed loads and sealed before anything runs. Compared with pinned Lean: 8,892 of 8,892 report lines equal (`make test-bridge-e2e`, the implementers' run and the done checker's own; the lines come from a hand-built test of 375 terms and 600 metavariable cases, not from all of Init), a term one million levels deep included; two independent reviews, whose own 300 probe lines also agree, every finding fixed; 61 planted faults caught; tier exit 0 on the merged code ([BRIDGE.md](../development/BRIDGE.md)). Not yet: no new user command (`bin/leanforth run` now runs these functions when a seed calls them); a seed's export record with an extra field or an unknown declaration is accepted silently where it must be refused (found by the done check; in the next fix round); the kernel calls themselves (whnf, definitional equality, adding a declaration) are not connected; Lean's own library initialises completely only on a branch under review (part P3a).
- **2026-12-19, translation route, slice S1 integrated (plan 9.4.9; [done check](../development/done-checks/2026-12-19-translation-s1.md): MIXED, works end to end for the cases run, not Done).** `bin/leanforth run --seed FILE NAME ARG...` runs functions of Lean's own library from the one-time seed of pinned Lean's stored intermediate code, on a new runtime (`src/rt`, 2,400 lines) and intermediate-language compiler (`src/il`, 1,800 lines): 458 of 458 sampled Init and Std calls print what pinned Lean prints (the implementers' run, `make test-il-init SEED=...`); all 381,548 bodies of Init, Std and Lean compile in 15 s; 3 to 22 times slower than native Lean and faster than Lean's interpreter except on strings ([RUN.md](../user/RUN.md)). Not yet: Lean's elaborator does not run (S2), the initialisation of Lean's own modules stops at its first failure, for want of a C++ function of the kernel (`level-mk-data`; part P4, in its fix round), no `.lean` or `.lf` file is elaborated by this route. The hand-ported front end (`src/front`) is unchanged and still what `check FILE.lf` uses.
- **2026-12-18, change of route (owner).** Hand-porting Lean's tactics and elaborator to Forth stops. Lean's source is to be translated to LeanForth and compiled to a small intermediate language that Forth runs; the design is not written yet and no code of it exists. The state of this tree is recorded in [STATE_BEFORE_REWRITE.md](STATE_BEFORE_REWRITE.md) and is to be tagged `pre-complete-rewrite` after a daily run of it. Both product paths: the proof path changes route; the program path stays parked.

- **2026-12-18, converter batch 1i: integrated ([done check](../development/done-checks/2026-12-18-converter-1i.md): mixed, works end to end for the cases run (rcases, simpa, funext, ext, all_goals, tuples and `#exit` accepted or stopped as claimed; a converted `split` with `rename_i` stops in `check` with "not supported yet")).** `bin/leanforth convert` writes 2,049 of Init's 9,089 theorems (1,311 before): new tactic and notation rows, and a file model that stops what it cannot carry. On the first 1,000: 245 equal to pinned Lean's terms, 98 accepted as Lean accepts them, 161 stop in the prover, 495 not converted, 0 different, 0 wrongly refused, 0 errors (`make reference-convert-init N=1000`). Reviews found texts Lean rejects that LeanForth accepted, most older than the batch; all fixed, 19 wrong texts are now part of `make reference-convert-hand`. Next: the owner's decision on running Lean's own tactic programs (Lean to LeanForth to an intermediate language run in Forth) instead of porting each by hand; no new hand-port batch starts before it.
- 2026-12-18, 09:50: the cached Expr.Data word (plan 9.4.8z22, [ADR 0022](../adr/0022-expr-data-word.md)) is **integrated** ([done check](../development/done-checks/2026-12-18-expr-data-word.md): MIXED, snapshots and proofs work end to end for the cases run, the metavariable rule is pinned by unit tests only since no command-line input reaches it, and no repository command reproduces the timing; not Done): a kernel and snapshot-format change the owner approved on 2026-12-17, merged on main 95e0a9f6 after one independent review, kernel first ([review](../development/forth-reviews/2026-12-18-expr-data-word.md): no route found to accept what Lean rejects; all 9 findings fixed). Each term node caches Lean's flags (mentions a metavariable, a free variable, the loose-variable range) in its one data word; the kernel refuses a declaration that mentions a metavariable, as Lean's kernel does; snapshots are version 2, and a version 1 snapshot is refused and must be rebuilt (`bin/leanforth check --save-snapshot`). `make tier` exit 0 on the merged head with every pinned-Lean comparison; omega 397 of 398, simp 715 of 787 and 29 hand proofs equal to pinned Lean's, 0 different (the orchestrator's runs). The five slowest Init omega helpers take 52.2 s where they took 188.7 s (Gforth 1.0, one thread; the implementer's run), with the same proof terms. Next: converter rows for `private`, `ext` and `split`; omega batch O2.
- 2026-12-18, 04:55: converter batches 1f to 1h (plan 9.4.8z21) are **integrated** ([done check](../development/done-checks/2026-12-18-converter-1f-1h.md): MIXED, works end to end for the cases run, not Done; a theorem under `open X in` is parsed with X's syntax but not yet converted): `bin/leanforth convert` gains rows for `cases`, `induction .. generalizing`, `generalize` and `omega`, named arguments, and `open X in` read with X's scoped syntax (the owner approved that parser change), merged on main 910d0be8 after two Forth reviews and their fix rounds ([reviews](../development/forth-reviews/2026-12-17-converter-1f-1h.md)). On the merged head (the orchestrator's runs): `make tier` exit 0; `make reference-parse-init` 9,089 of 9,089 commands equal to pinned Lean's parse; `make reference-convert-init N=1000`: 199 of the first 1,000 Init theorems convert and check with pinned Lean's term (104 before), 0 different, 0 rejected where Lean accepts; 1,311 of 9,089 convert (750 before). The nightly run of 2026-12-18 on main 6a4e10c5 failed in one part, a converter unit test on Gforth 0.7.3 (an unguarded `>string-execute`), fixed here and re-run on 0.7.3 (`make test-convert`, exit 0); every other part passed. Not supported yet: `private` theorems, rows for `ext`, `split` and `rcases`, `check FILE.lean` directly. Next: the cached Expr.Data word (ADR 0022, branch hasmvar) after its tier.
- 2026-12-17, 19:26: prover batches B and C (plan 9.4.8z22) are **integrated** ([done check](../development/done-checks/2026-12-17-prover-batches-b-c.md): MIXED, works end to end for the cases run against the Init snapshot, not Done): `by-ext`, `rw` side goals, `cases` on an `Iff` hypothesis and `by-split` for an if-then-else, merged on main 4787f8a8 after two Forth reviews ([review](../development/forth-reviews/2026-12-17-prover-batch-b-c.md)) and two fix rounds. `make tier` exit 0 on the merged head with 94 of 94 planted faults caught; 29 hand-translated Init proofs equal to pinned Lean's (the rebase implementer's runs). Not supported yet: `split` on a `match`. Next: the converter branch (batches 1f to 1h) after its fix round and the owner's answer on the parser change; omega batch O2; prover batch D.
- 2026-12-17, 16:13: omega batch O1 (plan 9.4.8z22) is **integrated** ([done check](../development/done-checks/2026-12-17-by-omega.md): MIXED, works end to end for the cases run, not Done): `by-omega`, a port of Lean's `omega` for linear arithmetic over Nat and Int, merged on main d7bff7fc after two Forth reviews ([review](../development/forth-reviews/2026-12-17-omega-1.md): no answer differing from pinned Lean on 56 goals) and two fix rounds. `make tier` exit 0 on the merged head; `make reference-omega-init` 397 of 398 sampled Init helpers equal to Lean's, 0 different (the implementer's run). Not supported yet: hard equalities, Lean's counterexample message, omega's options. Next: the prover branch (`by-ext`, `rw` side goals, `by-split`) after its fix round; converter batch 1g; omega batch O2.
- 2026-12-17, 08:55: converter slices 1b to 1e (plan 9.4.8z21) are **integrated** ([done check](../development/done-checks/2026-12-17-converter-convert.md): MIXED, works end to end for the cases run, not Done): `bin/leanforth convert FILE.lean -o FILE.lf`, a Lean-to-LeanForth converter in Forth, merged on main after two Forth reviews and their fix rounds ([reviews](../development/forth-reviews/2026-12-17-converter-1b-1e.md)); `make tier` exit 0 with 128 planted faults caught (the fix implementer's run). Of the first 1,000 Init theorems 104 convert and check with pinned Lean's term, with 0 different and 0 rejected where Lean accepts; 750 of 9,089 convert. It needs format 4.5 elaboration data for protected names and export aliases. Not converted yet: dot notation needing the elaborator's type, `cases` and the other new tactic words (no rows yet), named arguments, `open .. in`, `private`. In progress on branches: `by-omega` (review fixes), `by-ext` with `split` (prover batch B and C).
- 2026-12-17, 04:28: prover batch A (plan 9.4.8z22) is **integrated** ([done check](../development/done-checks/2026-12-17-prover-batch-a.md): MIXED, works end to end for the cases run, not Done): merged on main after one Forth review ([review](../development/forth-reviews/2026-12-16-prover-batch-a.md): no answer differing from pinned Lean on 39 texts) and one fix round; `make tier` exit 0 with 78 of 78 planted faults caught (the fix implementer's run). New tactic words: `by-cases`, `by-cases-with`, `generalizing[ x y ]`, `generalize .. at[ * ]`, `by-paren .. by-end`, and `rw [f]` by equation theorems; 13 hand-translated Init proofs equal pinned Lean's node for node. Not supported yet: `ext`, `split`, `by` inside a term, `match`, `n = succ n`, `cases` on an `Iff`. Also on main: the snapshot writer uses the library's `u-order` (the nightly run of 2026-12-17 failed its coverage ratchet on the private copy; no daily run has passed on this tree yet). In progress on branches, not merged: the converter's `convert` (799 of 9,089 Init theorems convert, in re-check review) and `by-omega` (batch O1).
- 2026-12-16, 08:31: converter slice 1a (plan 9.4.8z21) is **integrated** ([done check](../development/done-checks/2026-12-16-converter-1a-parse.md): MIXED, works end to end for the cases run, not Done): `bin/leanforth parse FILE.lean`, a Lean-source parser in Forth driven by syntax data from pinned Lean, merged on main a9e7657e after two Forth reviews and two fix rounds ([review](../development/forth-reviews/2026-12-16-converter-1a-parse.md)); the owner approved the merge under the parser gate. Its tree equals pinned Lean's node for node on 9,089 of 9,089 Init theorem commands and 16 hand files (the fix implementer's runs); `make tier` exit 0 on 18d09600. Files that declare syntax and three forms of `open` stop with "not supported" (exit 2). Next: slice 1b, `bin/leanforth convert`, written on a branch (4 of 6 hand proofs convert and check with Lean's terms, the implementer's run), its Init measure and its review.
- 2026-12-15, 20:28: batch 14 (plan 9.4.8z20) is **integrated** ([done check](../development/done-checks/2026-12-15-batch-14.md): MIXED, works end to end for the cases run, not Done): merged on main dd546980 after one implementer, one Forth review ([review](../development/forth-reviews/2026-12-15-batch-14.md): no answer differing from pinned Lean on 13 texts) and one fix round; `make tier` exit 0 on 36c541f5 (the fix implementer's run). A `Nat` used where an `Option Nat` is expected gets Lean's own coercion term; monad lifts stay not supported (131). The review lows of batches 12 and 13 are closed. The Init comparison is unchanged at 715 of 787 with equation data. Next: the Lean-to-LeanForth converter in Forth (design and its review of 2026-12-15; slice 1a, `bin/leanforth parse FILE.lean`, in progress on a branch).
- 2026-12-14, 13:20: batch 13 (plan 9.4.8z20), coercion insertion, is **integrated** ([done check](../development/done-checks/2026-12-14-batch-13.md): MIXED, works end to end for the cases run, not Done): merged on main 8920c6ee after one implementer and one Forth review ([review](../development/forth-reviews/2026-12-14-batch-13.md): no answer differing from pinned Lean on 24 texts); `make tier` exit 0 on 8920c6ee. A `Nat` used where an `Int` is expected gets Lean's own coercion term. Function and sort coercions, monad lifts and a coercion into a type application such as `Option Nat` stay not supported (131). The Init comparison is unchanged at 715 of 787 with equation data (the implementer's run).
- 2026-12-14, 10:02: batch 12 (plan 9.4.8z20) is **integrated** ([done check](../development/done-checks/2026-12-14-batch-12.md): MIXED, works end to end for the cases run, not Done): merged on main 4a10a984 after one architect step, one implementer, one Forth review and one fix round of tests only ([review](../development/forth-reviews/2026-12-14-batch-12.md)); `make tier` exit 0 on 4a10a984. `rfl` on a relation with no `@[refl]` lemma fails with Lean's error, the data format level is a number (format 4.4), and a type mismatch's "see" position names the wrong argument. Coercion insertion was not built and is next. `make daily` passed on 6e418fb9 (2026-12-13 23:45 to 00:50, exit 0, every part), the first whole pass since 12-06.
- 2026-12-13, 13:22: batch 11 (plan 9.4.8z20) is **integrated** ([done check](../development/done-checks/2026-12-13-batch-11.md): MIXED, works end to end for the cases run, not Done; the retry path itself has no end-to-end case): merged on main c98bf97f after one architect step, one implementer, one Forth review, one fix round and a re-check ([review](../development/forth-reviews/2026-12-13-batch-11.md)); `make tier` exit 0 on a29690ed (the implementer's run), `make reference-simp-init` exit 0 in both modes and `make reference-hand-init` exit 0 (five proofs equal to pinned Lean's). An argument of the wrong type whose coercion search is stuck now gets Lean's answer: the coercion is postponed, retried and, still open at the end, reported as a type mismatch ("invalid", error 222) where LeanForth answered "not supported yet". Init one-line `simp` goals equal to pinned Lean's: 715 of 787 with equation data and 546 plain (708 and 539 before), 0 different, 0 rejected. Not in the batch: `rw`'s closing `rfl` (dropped for budget) and instance problems of function type (its own batch). The theorem path only; the program path stays parked.
- 2026-12-13, 01:08: `make daily` of the night (started 2026-12-12 23:45 on 61d62281, by itself) ended with exit 2 in one part: `make coverage-check`. Under the coverage wrapper `bin/leanforth` passed the stack option of batch 9 (`-r 1M`) after the wrapper's prelude file, so Gforth loaded `-r` as a file and every command-line test failed; the branch coverage check of a tier runs unit tests only and never took that path. Fixed in scripts/coverage-gforth.sh (start-up options stay before the prelude) with a test that fails without the fix. Every other part of that run exited 0: the unit tests on gforth-fast and on Gforth 0.7.3 (the first night with the guard fix), `make check-rest`, `parallel-init`, and the Init comparisons `reference-decide-init`, `reference-simp-init`, `reference-eqn-moves` and the new `reference-hand-init`. `make coverage-check` run by itself afterwards with the fix: exit 0, 96.8% of 72,947 blocks, no file with more never-run blocks than its baseline. No daily run has passed as a whole on the current tree yet.
- 2026-12-12, 20:35: batch 10 (plan 9.4.8z20's next gaps and the merged-binder list) is **integrated** ([done check](../development/done-checks/2026-12-12-batch-10.md): MIXED, works end to end for the cases run, not Done): merged on main b7431b82 after one architect step, one implementer, one Forth review, one fix round and a re-check ([review](../development/forth-reviews/2026-12-12-batch-10.md)); `make tier` exit 0 on 86f02ada. The list of merged binders of the elaboration data (format 4.3) is now in force on Init, read from the export or from a snapshot: one walk of the stored expressions proves by a count and a 64-bit digest that record k is export node k (a `let` takes two numbers in the store, which is why the older condition never held on Init), with no change to the snapshot format. So a term of type `¬p` or `a ≠ b` can be checked against an expected type. New in LeanForth text: a lemma given an argument or a goal of the wrong type where Lean finds no coercion is rejected with Lean's type mismatch where the term is checked against the goal (errors 221, 222: `h Nat.le_of_lt by-exact` against the wrong goal); a coercion Lean would insert still answers not supported yet (131), and so does a lemma with wrong-typed arguments whose expected type is still open, as under `by-have:=` (`h2 h1 Nat.le_trans by-have:= k` with the arguments swapped: 131, where Lean gives a type mismatch; found by the done check); `induction` on a variable that hypotheses depend on (Lean generalizes them); `_` as the name of `by-have:=`. `make reference-simp-init` with the equation data on 86f02ada: 708 of 787 (696 before), 0 with a different term, 0 rejected where Lean closes the goal, 0 statements refused; without it 539, unchanged. All five hand-translated proofs are accepted, `Nat.add_sub_of_le` among them, and the new `make reference-hand-init` (in `make daily`) finds their terms equal to pinned Lean's node for node and their wrong twins refused by both. The reviewer's 37 texts against pinned Lean on Init gave no differing answer. Library: FNV-1a of 64 bits in hash32.fs; four unused words of store.fs and two spare fields of sections.fs removed; duplicate groups 184 to 183. What does not work: `rw`'s closing `rfl` on a goal with an open metavariable (hand-proof gap 5, not started); an instance problem of function type (error 117, its own batch); the `generalizing` clause; `a h Nat.not_lt_zero by-exact` is error 86 and its `$` form stops at 136, where Lean accepts the term; the 33 public library words only tests call are not yet decided. Sizes against the architect's estimates: the mismatch port about 100 Forth lines against 10 (Lean's ensureHasType and mkCoe had no words yet), induction about 30 against 20.
- 2026-12-12, 13:36: batch 9 (plan 9.4.8z20's first gaps) is **integrated** ([done check](../development/done-checks/2026-12-12-batch-9.md): MIXED, works end to end for the cases run, not Done: the four hand proofs and four texts of the checker's own, one per new feature, accepted): merged on main 86c42e65 after a Forth review, one fix round and a re-check ([review](../development/forth-reviews/2026-12-12-batch-9.md)); `make tier` exit 0 on 8f32259b (the whole suite: the Makefile changed). New in LeanForth text: `rw` rewrites with an `↔` rule (Lean's propext step); `intro` works on a goal that is a function type only after unfolding, such as `¬p` and `a ≠ b`; `e by-have:= h` is Lean's `have h := e`; a library name whose statement ends in `≤` or `<` takes the arguments its type shows, more with `$` (a rule of LeanForth's syntax, approved by the owner 2026-12-12; error 73 remains for four listed cases). The reviewer's 18 probes against pinned Lean on Init gave no differing answer. Every run of LeanForth's source now starts Gforth with one return-stack size (`scripts/gforth-options`, `-r 1M`), and acLt's depth guard is sized from the stacks: 512 nested comparisons on Gforth 1.0 and 256 on Gforth 0.7.3 with the option, 165 and 150 without. The four hand-translated proofs are back to Lean's own spelling in four places and still accepted; their wrong twins are refused by LeanForth and pinned Lean (the orchestrator's runs on 8f32259b). `make reference-simp-init` on 8f32259b: 696 of 787 with the equation data and 539 without, as before, 0 different, 0 rejected, 0 refused. What does not work: a term of type `¬p` or `a ≠ b` checked against an expected type still stops at error 133 (the marked binder kinds), so the argument rule gets `¬`/`≠` lemmas only past the reader, and the fifth hand proof `Nat.add_sub_of_le` still stops; `by-apply` of a `¬` library name on an `a ≠ b` goal stops at 136; a lemma given an argument or goal of the wrong `≤`/`<` type is answered not supported (error 131, a coercion, exit 2) where Lean rejects it with a type mismatch; `_` as the name of `by-have:=` and a rewrite rule with an instance binder answer not supported yet; about 50 Python test scripts get the stack option only under make; the options file would break with CRLF line endings (plan task). From this batch on a batch has 4 to 6 items with one architect, one implementer, one review and one fix round (owner, 2026-12-12). A word-level audit of src/lib (a script, the orchestrator's run): 2,384 words, 643 used outside the library, 45 only by other library files, 1,657 inside their own file, 33 only by tests, 6 nowhere.
- 2026-12-12, 08:42: hand-translated proofs, round 2 (plan 9.4.8z20): four whole proofs of Init, translated by hand into LeanForth text, are checked by `bin/leanforth check` against Init with its equation layer (the command is in `tests/front/hand/README.md`; the data files are machine-local): `List.zipIdx_eq_append_iff` (13 tactic steps), `Nat.le_sub_of_add_le` (5), `Nat.add_lt_of_lt_sub` (10), `List.findIdx_lt_length` (5, using `@ NAME`). Each prints its own accepted line; the axiom lists are propext; propext; propext, Classical.choice, Quot.sound; propext, Quot.sound. Each has a wrong twin that pinned Lean (exit 1) and LeanForth (exit 4) both refuse; the orchestrator re-ran all of them on 8efc9844. Two needed a spelling Lean also accepts (`↔` rules through `propext`; one instance given by hand). A fifth proof, `Nat.add_sub_of_le`, stops at its last rewrite (error 133, not supported). Twelve gaps are recorded in the plan row, the everyday ones first: `rw` with an `↔` rule, a library lemma applied to arguments when its conclusion is `≤`, `<`, `≠` or `¬`, `intro` on `¬p`, `induction` on a variable a hypothesis depends on, `have h := e` without a type. LeanForth checks the hand-written text and its kernel checks the resulting term; the statements and proofs are Lean's library's.
- 2026-12-12, 07:40: batch 8 (plan 9.4.8z19) is **integrated** ([done check](../development/done-checks/2026-12-12-simp-batch-8.md): MIXED, works end to end for the cases run, not Done: six `@` theorems of tests/front/s1-now.lf and a text of the checker's own accepted, their wrong twins refused, as by pinned Lean): merged on main 036be31a after a Forth review, two fix rounds and two re-checks ([review](../development/forth-reviews/2026-12-12-simp-batch-8.md)); `make tier` exit 0 on bd67b296. `make reference-simp-init` (the orchestrator's runs): 696 of 787 lone `by simp` theorems of Init accepted with terms equal to pinned Lean's with the equation data (671 before), run on bd67b296; 539 without (519 before), run on 178083d2; 772 written as LeanForth text (742 before); in both modes 0 different, 0 rejected where Lean closes the goal, 0 statements refused where Lean reads them. New: `@ NAME`, Lean's explicit application, in LeanForth text (language reference row; 17 reviewer probes against pinned Lean, none accepted where Lean refuses); the harness writes a statement with `@` when Lean does not read the plain text back to the theorem's own type (20 of the 25 goals gained); the equation layer adds Init's 47 private instances, each checked by the kernel in the implementer's whole check of the new export (`bin/leanforth check`, exit 0, 78,995 declarations; the done checker did not repeat it) (5 goals; the owner approved this on 2026-12-11 as 31, a wrong count of the orchestrator's); elaboration data 4.3 lists the export nodes whose binder kind was merged (owner approved 2026-12-11). What does not work: the merged-binder list is in force only when the stage numbers the tier exactly as the export does, which Init's own export does not meet, and never from a snapshot, so on Init it changes nothing and the 11 goals at error 133 stay there; it is tested on small fixtures only. Named arguments (`named:`) are not built (no Init goal needs them): a text with `named:` answers error 1, unknown name. Under `@`: a bare `@ '`, explicit universes, eta arguments and an argument that needs an implicit lambda answer not supported yet. Still unwritten: 15 goals (6 statements, 5 term items, 4 where Lean's own re-run fails). The equation-layer export changed (its SHA-256 is pinned in tests/front/init-data.sh); a run with the equation data needs the new export and snapshot.
- 2026-12-12, 01:44: the nightly `make daily` ran on main 4521e517 (2026-12-11 23:45 to 00:49; the first since 2026-12-06, because the machine had powered off at 23:29 on other nights) and exited 2 on one step: the unit tests on Gforth 0.7.3, in `tests/front/ac-lt.fs`, a return-stack overflow at acLt's depth guard of 200 nested comparisons (batch 4, 2026-12-10). Passed in that run: `make coverage-check`, the unit tests on gforth-fast, `make check-rest` without the Lean cache, `make parallel-init`, and the three Init reference runs. Fixed and merged (35edabe3): the guard is 150 (measured on 0.7.3: the test passes at 165 and overflows at 180; [Forth review](../development/forth-reviews/2026-12-12-aclt-depth-073.md), may merge), so a term nested about 140 to 190 deep now ends out of resources where it was answered; on 0.7.3 about 200 return-stack cells are left for the callers, so a deep caller there can still overflow, never as an accepted answer (plan: size the guard from the host's stack). Also fixed: `scripts/profile-sample.py` answered 5 for a command that ended before it attached, which failed `test-profile-check` in two tiers on a busy machine; a test now forces that order. `make tier` exit 0 on 35edabe3. The daily run has not yet passed on a tree with the fix: tonight's run decides. Batch 8 (`@` and named arguments, the merged binder kinds in the elaboration data, the 31 private instances) is designed by the architect step and being written.
- 2026-12-11, 22:41: batch 7 (plan 9.4.8z19: statements) is **integrated** ([done check](../development/done-checks/2026-12-11-simp-batch-7.md): MIXED, works end to end for the cases run: the new cases coe_finrange, coe_flatmap_nil and star_mul_zero accepted with their wrong twins refused; the implicit-lambda cases lam_foldl and lam_head pinned at not supported yet): merged on main 49fbf511 after a Forth review, three fix rounds and two re-checks ([review](../development/forth-reviews/2026-12-11-simp-batch-7.md)); `make tier` exit 0 on 49fbf511 on its second run (the first failed once on `test-profile-check`, a script test this batch does not touch, which passed three times alone: an intermittent failure under load, to be fixed). `make reference-simp-init` on 49fbf511 (the orchestrator's runs): 671 of 787 lone `by simp` theorems of Init accepted with terms equal to pinned Lean's with the equation data (643 before), 519 without (496 before); 742 written as LeanForth text (727 before); in both modes 0 different, 0 rejected where Lean closes the goal, 0 statements refused where Lean reads them. Ported: Lean's hasCoe for operators whose leaves' types cannot be compared (a coercion that exists still answers not supported yet); the implicit lambda decided on a binder's declared kind; the harness writes `simp [*]` and `simp [-name]`. Found by the review and fixed before the merge: Lean's export merges terms that differ only in a binder's kind, so a kind read from the library could be another binder's; on a test fixture LeanForth accepted two proof texts pinned Lean refuses (an explicit proof where an implicit binder is expected; the same after intro and revert). Now both texts answer not supported yet (error 133; Lean refuses them with a type mismatch): a kind that came from the export is marked and never relied on, also for a local made from it; this covers batch 6's local-function kinds too. Cost: 11 Init goals whose implicit lambda reads a library type answer not supported yet (682 before the fix); the cure, approved by the owner on 2026-12-11, is elaboration data that lists the merged nodes. Also approved that day: the equation layer may add the 31 private instances the export leaves out; next batch: `@` and named arguments (41 goals that cannot be written), then a hand-translated proof. Still not supported at the statement: postponed coercions (8), instance goals of function type (15), 6 single causes.
- 2026-12-11, 15:58: simp batch 6 (plan 9.4.8z19) is **integrated** ([done check](../development/done-checks/2026-12-11-simp-batch-6.md): MIXED, works end to end for the cases run): merged on main 1837584d (code up to f907d368) after a Forth review, one fix round and a re-check ([review](../development/forth-reviews/2026-12-11-simp-batch-6.md)); `make tier` exit 0 on cd5a4fca. `make reference-simp-init` on cd5a4fca (the orchestrator's runs): 643 of 787 lone `by simp` theorems of Init accepted with terms equal to pinned Lean's with the equation data (602 before), 496 without (480 before); in both modes 0 different, 0 rejected where Lean closes the goal, 0 statements refused where Lean reads them. Ported: a local function's binder kinds for simp's congruence (read from the binder's own entry while the store does not share nodes; a local function with an instance or proof argument still answers not supported yet, by the review's probes; no test pins it; the dependent-local case is accepted only with the equation data); Lean's removeUnnecessaryCasts (unit-tested only: no case is accepted end to end through it yet); liftLooseBVars for instantiation and beta under a binder; the level-list comparison without a checkpoint and instance synthesis inside a unification hint's check, so the `Int8.le_antisymm` case by simpa is accepted and its wrong twin fails as in Lean; Nat.reduceLeDiff and Nat.reduceEqDiff. The review's 37 goals of its own gave 21 the same definite answer as pinned Lean, 15 not supported, 0 definite differences. Still not supported (25 of the written goals, with the equation data): discrimination-tree keys for big Nat and string literals (7), instance search after a rewrite (6, 5 of them needing private instances the export leaves out: an owner question), and nine causes of one or two goals each. Open from the reviews: R5 of batch 5 (annotations in `mvars.fs`, `assign-check.fs`); a public `dip` in `lib/lib.fs` replacing five inline copies, two in the kernel (R1 of batch 6); no end-to-end case outside simp reaches the lift. The nightly `make daily` is not scheduled: the machine powers off at 23:29 (owner question).
- 2026-12-11, 10:08: simp batch 5 (plan 9.4.8z19) is **integrated** ([done check](../development/done-checks/2026-12-11-simp-batch-5.md): MIXED, works end to end as scoped; the tier and the push's local CI passed on the orchestrator's runs, which the checker did not see): merged on main, code up to f261bfb6, review recorded in d5f353f2, after a Forth review, two fix rounds and a re-check ([review](../development/forth-reviews/2026-12-10-simp-batch-5.md)). `make reference-simp-init` on the merged head (the orchestrator's runs of 2026-12-11; the logs name no commit): 602 of 787 lone `by simp` theorems of Init accepted with terms equal to pinned Lean's with the equation data (569 before), 480 without (461 before); in both modes 0 different, 0 rejected where Lean closes the goal and 0 statements refused where Lean reads them (two counts the harness did not have before this batch: until now a definite rejection of a goal Lean closes was not counted). Ported: Lean's general congrFun proof and Iff congruence lemmas; the unifier's unification hint really tried, first-order approximation's unfold-and-retry and isDefEqProjInst; higher-order out-parameters recorded and compared last, so `l[i + 0]? = l[i]?` by simp is accepted and its wrong twin refused. Fixed on the way: the universe-parameter walk now enters annotations as Lean's does (an older defect that the batch turned from a refusal into wrong rejections of four probed goals; found by the review). Still not supported: local-function heads, a beta step under a binder (9 Bool goals), `le_antisymm` goals (universe levels), casts, two Nat simprocs, 5 goals needing private instances the export leaves out; open from the review: `mvars.fs` and `assign-check.fs` treat an annotation as a leaf (R5, not shown reachable). No nightly run has passed since 2026-12-06: the machine's Linux side powered off at 23:29 on 2026-12-08 and 2026-12-10, before the 04:00 run.
- 2026-12-10, 11:42: the times of `bin/leanforth check --resources` are never negative and never less than their parts when the host's clock is set back during a run (a phase with no clock reading inside it can still count 0) (plan 9.4.8z19, open items; the cause of one of the two nightly failures of 2026-12-10): **works end to end as scoped, tested only with a faked clock**, on main f4626d00 (Forth review, fixes, tier exit 0; [done check](../development/done-checks/2026-12-10-steady-clock.md) of 2026-12-10, 11:49: MIXED, leaning done as scoped - the report's sums hold on the real command at 1 and 3 workers, the clock step is shown only with a faked clock). The run's total is never less than its parts; a step back can still cost the time between the two clock readings around it. 2026-12-10, 12:33: `.lf` cases with wrong twins for task F's gained goals are on main 00c0577f for `a ∈ l` and `Coeffs.ofList`; a `GetElem?` lookup is still refused (the reason is on plan row 9.4.8z19: the lemma keys' use of the function facts is stricter than Lean), and is the first item of the next simp batch.
- 2026-12-10, 10:16: simp batch 4, task F (plan 9.4.8z19: Lean's getFunInfo exact for simp's congruence) is **integrated** on main 1f262a7d (Forth review, fixes, re-check, tier exit 0; [done check](../development/done-checks/2026-12-10-simp-batch-4-f.md) of 2026-12-10, 10:23: MIXED - the harness numbers and one case of its own under `a ∈ l` with its wrong twin agree with pinned Lean; its own `l[i + 0]? = l[i]?` by simp is not supported yet where Lean accepts (open item); monad functions and `Coeffs.ofList` not shown in `.lf` text). `make reference-simp-init` with the equation data: 569 of Init's 787 one-line `simp`, `simp_all` and `simpa` proofs accepted with Lean's term (was 546), 0 different; 461 without the data (was 438). The gained goals are rewrites under `a ∈ l`, `GetElem?` lookups, `Coeffs.ofList` and monad functions in the harness; in `.lf` text only `a ∈ l` is confirmed, and the cases for the others are still to be written; 17 goals with a local function as head stay refused. Next: the clock fix of `check --resources`, then, when the owner asks, unification hints (16) and instance search after a rewrite (11).
- 2026-12-10, 05:46: simp batch 4, tasks P and N (plan 9.4.8z19: permutation lemmas with Lean's term order, closed `Nat` arithmetic in the unifier) are **integrated** on main 15473848 (Forth review, two fix rounds, re-check, tier exit 0; [done check](../development/done-checks/2026-12-10-simp-batch-4.md) of 2026-12-10, 06:00: DONE for tasks P and N as scoped, on the checker's own cases and four of the checker's own with pinned Lean's twins, the numbers equal to the harness logs). `make reference-simp-init` with the equation data: 546 of Init's 787 one-line `simp`, `simp_all` and `simpa` proofs accepted with Lean's term (was 498), 0 different. The nightly run of 2026-12-10 (on d544c5b3) failed on two of its parts: the Init simp harness without the equation data (one fixed case of batch 3 expected an acceptance that needs that data; fixed in this merge, 438 of 787 in that mode, exit 0) and one timing test of `check --resources` under the coverage run (the wall clock stepped backwards; plan row 9.4.8z19, open items); its other six parts passed. No nightly run has passed since 2026-12-06. Next, when the owner asks: task F (getFunInfo for congruence, 46 goals), then unification hints (17) and instance search after a rewrite (16).
- 2026-12-09, 23:22: simp batch 3 (plan 9.4.8z19: built-in simprocs of the fixed-width types and `Int`, type inference through a metavariable, universe levels as Lean makes them) is **integrated** on main bc28222f (Forth review, fixes, re-check, tier exit 0; [done check](../development/done-checks/2026-12-10-simp-batch-3.md) of 2026-12-09, 23:43: DONE for batch 3 as scoped, on the checker's own cases with pinned Lean's twins, the numbers equal to the harness log). `make reference-simp-init` with the equation data: 498 of Init's 787 one-line `simp`, `simp_all` and `simpa` proofs accepted with Lean's term (was 432), 0 different; `simpa` 10 of 26. The first hand-translated proof (plan 9.4.8z20) is stored and not accepted yet (it stops at its second rewrite). No nightly run has passed since 2026-12-06; one is set for 04:00 on 2026-12-10. Next, when the owner asks: congruence (56 goals), permutation rules (38) and unification (33).
- 2026-12-09, 15:36: simp batch 2 (plan 9.4.8z19: rule matching, the unifier's missing rules, `binderNameHint`, the `simpa` harness writer) is **integrated** on main 019ab07b (Forth review, fix rounds, two re-checks, tier exit 0; [done check](../development/done-checks/2026-12-09-simp-batch-2.md) of 2026-12-09, 15:53: DONE for the batch as scoped). `make reference-simp-init` with the equation data: 432 of Init's 787 one-line `simp`, `simp_all` and `simpa` proofs accepted with Lean's term (was 348), 0 different; `simpa` 6 of 26. The numbers 348 and 265 in the entries below are the state of 2026-12-05. No nightly run has passed since 2026-12-06 (its two failures were fixed on 2026-12-08); the next one runs when the owner says. Next, when the owner asks: simprocs (70 goals), congruence (54), permutation rules (38) and instance search after a rewrite (15).
- 2026-12-05, 14:24: simp family batch (plan 9.4.8z19): the done check of the batch is **MIXED** ([report](../development/done-checks/2026-12-05-simp-family-batch.md)): all six tactic families work end to end on the test slices (the checker's own 31 new theorems accepted, each twin accepted by pinned Lean, 6 wrong ones refused by both; `make reference-simp-init` reproduced at 348 of 787, 0 different), but the row is not Done: with the default set several ordinary goals on the small slices answer 99 (now named in the language reference), none of Init's 26 `simpa` one-liners is accepted, and `dsimp` and `unfold` have no Init count. Work is paused at the owner's word (2026-12-05).
- 2026-12-05, 14:00: simp family batch (plan 9.4.8z19): slice 4 is **integrated** on main e5eef4ba (Forth review, fix round, re-check, closing round, tier exit 0; no done check yet): `by-dsimp` and `by-simp-all` in three spellings each. `make reference-simp-init`: 348 of Init's 787 one-line `simp`, `simp_all` and `simpa` proofs accepted with Lean's term with the equation data (265 without), 0 different. The nightly run of 2026-12-05 exited 2 (two CLI tests and one Gforth 0.7.3 test failed for the process limit while an agent ran beside it; one out-of-date `decide` test, since fixed); it runs again tonight by itself. The owner paused new work on 2026-12-05: after the batch's done check nothing new starts until asked. Next when work resumes: hand-translated proofs (plan 9.4.8z20), then simp's rule matching (`no_index` keys, unification), simprocs, congruence and term-order cases.
- 2026-12-05, 02:52: simp family batch (plan 9.4.8z19): slice 3 is **integrated** on main e42c063e (Forth review, fix round, re-check, tier exit 0; no done check yet): rules with a side condition in `simp`, `by-simpa` in six spellings, `by-simp-rw[ ]`; `make reference-simp-init` 240 of 666 accepted with Lean's term with the equation data (196 without), 0 different; none of Init's 26 `simpa` one-liners is accepted yet (22 cannot be written, 4 not supported). Next: slice 4 (`by-dsimp`, `by-simp-all`), then the done check of the batch.
- 2026-12-04, 18:05: simp family batch (plan 9.4.8z19): slice 2 is **integrated** on main 6297eb86 (Forth review, two re-checks, tier exit 0; no done check yet): `' f by-unfold`, `by-unfold[ ' f ' g ]`, `simp [f]` for library definitions, equation theorems realized from the equation data with Lean's helper numbering; `make reference-simp-init` 236 of 640 accepted with Lean's term with the equation data (192 without), 0 different. The nightly run of 2026-12-04 failed for lack of disk space (no test result); space was freed and it runs again tonight. Next: slice 3 (the default discharger first, then `by-simpa`, `by-simp-rw[ ]`, `by-dsimp`, `by-simp-all`).
- 2026-12-03, 22:50: simp family batch (plan 9.4.8z19): slice 1 and the data piece are **integrated** on main f9aeae87 (Forth review with a re-check, tier exit 0; no done check yet): library rules used backwards and rules that are no equation through helper theorems, `-' NAME`, `'*`, elaboration data format 4.2 with Init's equation layer; `make reference-simp-init` 186 of 640 accepted with Lean's term (217 with the equation data), 0 different. Next: slice 2 (`by-unfold`, `simp [f]`, the discharger), then slice 3.
- 2026-12-03, 15:33: statement language, slices C and D with leftovers (plan 9.4.8z18; leftovers 9.4.8z17) are **done** on main a0b310b8 (done check [2026-12-03-statement-c-d-done.md](../development/done-checks/2026-12-03-statement-c-d-done.md); `make reference-simp-init`: 587 of 640 written, 106 accepted with Lean's term, 0 different): type ascription `e T :`, string literals, `_` and numerals in a level `max`, and instance search that uses the class-typed parameters and hypotheses of the statement. Next: the simp family batch (one planning step first).
- 2026-12-02, 21:06: statement language, slices A and B (plan 9.4.8z16; leftovers 9.4.8z17) are **done** on main 59e56a1c (done check [2026-12-02-statement-a-b-done.md](../development/done-checks/2026-12-02-statement-a-b-done.md)): universes and sorts read by position and `forall`, `->`, `fun`, `∃` inside natural-form statements, terms equal to pinned Lean's; the Init simp harness writes 566 of 640 statements (385) and 94 are accepted with Lean's term (57), 0 different (`make reference-simp-init`). Next: slices C and D in one branch, leftovers 9.4.8z17 first.
- 2026-11-26, 23:29: group small tactics 2 (plan 9.4.8z15; leftovers 9.4.8z12) is **done** on main 8bd07450 (done check [2026-11-26-small-tactics-2-done.md](../development/done-checks/2026-11-26-small-tactics-2-done.md)): `by-calc[ T1 e1 T2 e2 .. ]` for mixed `=`, `≤`, `<` chains with `_` left sides and `?_` step proofs (new goals in front, as Lean), `by-with-reducible`, `by-with-reducible-and-instances`, `by-with-unfolding-all`; `bin/leanforth check --env tests/front/patterns-slice.ndjson --elab-data tests/front/patterns-slice.elab.ndjson my.lf` accepted the checker's own 9 theorems and refused 6 wrong ones, pinned Lean agreeing on its twins. Also fixed: `rw`'s closing `rfl` runs at reducible transparency as Lean's does (a text main accepted and Lean refuses is now error 89). Not yet (9.4.8z12): the class test under binders, `haveI`/`letI`, `subst_eqs`, calc's type-mismatch messages (131 today).
- 2026-11-26, 22:58: simp group 4 (plan FE9; leftovers 9.4.8z14) is **done** on main 6febe59b (done check [2026-11-26-simp-group-4-done.md](../development/done-checks/2026-11-26-simp-group-4-done.md)): plain `by-simp`, `by-simp[ ' r ' h <- ]` and `at[ h ]`, `at[ h |- ]`, `at[ * ]` with Init's default simp set (10,296 lemmas, 341 built-in procedures in elaboration data format 4.1), the `if` and Nat literal procedures ported, every other procedure answered not supported yet where it could fire. `make reference-simp-init` (2 min 40 s): 57 of Init's 640 one-line simp theorems accepted with pinned Lean's term node for node, 0 with another term; 385 can be written as LeanForth text, 255 cannot (161 need universe parameters). Not yet: conditional rules, `<-` on a library theorem, rules that are not equations, the UInt/SInt procedures.
- 2026-11-26, 14:28: group small tactics 1 (plan 9.4.8z13) is **done** on main 1a1e2a27 (done check [2026-11-26-small-tactics-1-done.md](../development/done-checks/2026-11-26-small-tactics-1-done.md)): `by-funext`, `by-funext[ x ]`, `by-infer-instance`, `by-rename:`, `by-generalize:`, `by-generalize-eq:` (with `at[ h ]`), `by-skip`, `by-done`, `by-iterate`; `bin/leanforth check --env tests/front/decide-slice.ndjson --elab-data tests/front/decide-slice.elab.ndjson my.lf` accepted the checker's own 11 theorems and refused 5 wrong uses. Also fixed: a class-typed parameter is no longer replaced by the global instance (now not supported yet, 139; pinned Lean refuses the text main accepted), and block nesting past Lean's recursion limit answers 99. Not yet: calc, haveI/letI, with_reducible, subst_eqs (plan 9.4.8z12).
- 2026-11-26, 09:40: plan 9.4.8z11 (group kernel-speed-4: the exact steps of universe substitution's build,
  each timed on Init before it lands): **closed, measurements only**. Nothing paid on Init, so no code is kept: S1 631.7 s and S1 with S2
  628.9 s and 640.4 s against 631.2 s (check phase, one thread); S3 not attempted. Measurements in
  [KERNEL_SPEED.md](../development/KERNEL_SPEED.md) section 0, "Measured after group 4".
- 2026-11-26, 04:27: plan row FE9's simp group 3 is **done** on main cdba6027 (done check [2026-11-26-simp-group-3-done.md](../development/done-checks/2026-11-26-simp-group-3-done.md)): `by-simp-only[ ... ]` rewrites under an arrow and under `∀` (goals made with `by-revert`), through `c t e ite` (condition, branch, nested), and in `decide` goals; `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson my.lf` reads data format 4.1 ("5 realized congruence theorems"): the checker's own 6 theorems accepted, 2 wrong ones refused, one documented unsupported shape exit 2; four accepted and two refused agree with pinned Lean. Not yet: conditional rules, dependent arguments, plain `by-simp`.
- 2026-11-26, 04:16: the kernel speed work's third step (plan 9.4.8z8: the replace memo's one-step cut and the lean walk for instantiation) is **done** on main 2d68f7cd (done check [2026-11-26-kernel-speed-3-done.md](../development/done-checks/2026-11-26-kernel-speed-3-done.md)): Init whole run 639.7 s at one thread (Lean's checker 31.0 s, nanoda 30.7 s) and 191.4 s at four (nanoda 9.7 s), from 670.4 s and 199.6 s, memory unchanged, the same verdicts and fuel. Stored hashes in the hash tables were measured on Init and dropped (6 s for 87 MB). The route from here is [KERNEL_LOOKUPS.md](../design/KERNEL_LOOKUPS.md) with its review's corrections: about 13 times Lean after three groups (estimate); next the exact universe-substitution build. Simp group 3 (binders, `if`, format 4.1) is merged on main cdba6027, its done check pending.
- 2026-11-26, 03:30 (the review's fix round): the third simp group (plan FE9, branch `simp-group-3`) is **Forth-reviewed ([review](../development/forth-reviews/2026-11-26-simp-group-3.md): no difference from Lean, no trust finding), its fix round on the branch, not merged, not done**. Fixed: the two reuse findings, simp-data.fs's globals back to 2, Lean's `getProof'` in the automatic congruence, the surviving faults (each scope's end tested, 19 faults each caught), realized records shorter than their function refused (error 37) and error 49 of its own; `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-3/simp-congr.lf` now also accepts an `if` under a `∀` and nested `if`s, terms equal to pinned Lean's node for node (`tests/front/tactics/simp-3/check.py`). Not yet (99): conditional rules, a definitional change inside an `if` branch or `decide`, a rule under two binders using both variables (plan 9.4.8z10, simp group 4). Next: the tier, the merge, the done check.
- 2026-11-26, 02:52: plan row FE9's simp group 2 is **done** on main 60c294eb (done check [2026-11-26-simp-group-2-done.md](../development/done-checks/2026-11-26-simp-group-2-done.md)): `by-simp-only[ ... ] at[ h ]`, `at[ h |- ]`, `at[ * ]`, and rules from `↔`, `¬`, `≠` and `∧` hypotheses: the checker's own 9 theorems accepted, 4 wrong ones refused, as pinned Lean. Simp group 3 (binders in the goal, `if` through congruence lemmas, elaboration data format 4.1) is written, tested and Forth-reviewed on its branch, not merged.
- 2026-11-26: the kernel speed work's third group (plan 9.4.8z8, the prototype's changes the owner approved on
  2026-11-25) is **done on main 2d68f7cd** (done check [2026-11-26-kernel-speed-3-done.md](../development/done-checks/2026-11-26-kernel-speed-3-done.md); Init's check phase 625.8 s at one thread and 173.7 s at four in the coordinator's run on main); it was written, tested and Forth-reviewed on its branch `kernel-speed-3`
  ([review](../development/forth-reviews/2026-11-26-kernel-speed-3.md): no difference in verdict or fuel when
  the heap grants every request; its fix round on the branch), not merged, not done**:
  the replace memo's scratch memo (P1) and the lean walk of instantiation with closed roots (P3), no memory
  added; stored hashes in `lib/htab.fs` (P2) measured on Init and dropped (about 6 s for about 87 MB), P4 left
  out (memory). Init's times and memory in [KERNEL_SPEED.md](../development/KERNEL_SPEED.md) section 0; the
  declared exception widened to every heap refusal; abstract through the walk is plan 9.4.8z9. Next: the tier,
  the merge, the done check.
- 2026-11-26 (pass 2): the third simp group (branch `simp-group-3`) is still **written and tested on its branch, not reviewed, not merged, not done**: elaboration data format 4.1 (slice SD-b's realized congruence theorems: `ELAB_FORMAT=4.1 scripts/export-elab.sh`, its Lean part moved to the new `scripts/export_simp.lean`; read by `src/front/simp-data.fs`), so `by-simp-only[ ' h ]` proves `decide (a = 0) = decide (b = 0)` with Lean's `Decidable.decide.congr_simp` (`bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-3/simp-decide.lf`, exit 0, node for node with pinned Lean); the simp slice rebuilt with a run of two congruence lemmas (SD-b.8); the clean-up owed by pass 1 (two shared words, no excused copy). Not built: Lean's default discharger (conditional rules), dsimp of dependent arguments, the rest of SD-b. The Mathlib-slice cache needs its approved refill (the export scripts changed).
- 2026-11-26 (pass 1): the third simp group (plan FE9, branch `simp-group-3`) is **written and tested on its branch, not reviewed, not merged, not done**: `by-simp-only[ ]` now simplifies below binders of the goal (an arrow by `implies_congr`, a `∀` by `forall_congr`, `fun` by `funext`, made by `by-revert`) and through congruence lemmas (`if a = 0 then 1 else 2` with `' h` by `ite_congr`, the automatic congruence where no theorem proof is needed, instances found as Lean's synthesizeArgs finds them): `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-3/simp-binders.lf` (4 theorems) and `.../simp-congr.lf` (2) accept terms equal to pinned Lean's node for node (`tests/front/tactics/simp-3/check.py`, 3 wrong twins refused with Lean's messages). Not yet (99): conditional rules (the discharger), `decide p = decide q` (Lean's realized `Decidable.decide.congr_simp`, SD-b), dsimp of dependent arguments. Next: pass 2, then one review and one tier.
- 2026-11-25, 23:40 (the review's fix round): the second simp group (plan FE9, branch `simp-group-2`) is **Forth-reviewed [review](../development/forth-reviews/2026-11-25-simp-group-2.md), its fix round on the branch, not merged, not done**. The review found no difference from Lean; its four reuse findings are fixed (shared words `lf-meta-equal-inst?`, `lf-goal-try-clear-many`, `run-any?`) and `by-simp-only[ ' Nat.add_zero ] at[ h h ]` is now accepted as Lean accepts it: `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-2/simp-at.lf` accepts 16 theorems whose terms equal pinned Lean's node for node (hypotheses before the target, a change by definition then a False hypothesis, `at[ h h ]`, rollback under `by-try` and `by-first`). Left: plan rows 9.4.8z5-z7 (simp group 3 among them). Next: the tier, the merge, the done check.
- 2026-11-25, 22:20 (pass 2, after pass 1's entry below): the second simp group (plan FE9, branch `simp-group-2`) is **written and tested on its branch, not reviewed, not merged, not done**: part of slice SL1b. `by-simp-only[ ' h ]` now takes hypotheses that are no equation as Lean's preprocess does (`h : p ↔ q` by `propext h`, `h : ¬ p` and `h : a ≠ b` by `eq_false h`, `h : p ∧ q` as `h.1` and `h.2`, a `∀` hypothesis as `fun x => h x`; `src/front/simp/preprocess.fs`; `<-` on a negation is Lean's error 503), and `at[ * ]` simplifies every hypothesis nothing depends on and the target: `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-2/simp-hyps.lf` (7 theorems) and `.../simp-star.lf` (4) accept terms equal to pinned Lean's node for node (`tests/front/tactics/simp-2/check.py`, 9 wrong twins refused with Lean's messages). Not yet (99): simp below `∀`, `→`, `fun`, `let` and `match`, dsimp of dependent arguments, an `∧` inside an `∧`; SD-b not started. Next: the review and the tier of the whole group.
- 2026-11-25, 23:30: the second simp group (plan FE9, branch `simp-group-2`, pass 1) is **written and tested on its branch, not reviewed, not merged, not done**: slice SL1a-2, `by-simp-only[ ... ] at[ h ]`, `at[ h1 h2 ]` and `at[ h |- ]` as Lean's simpGoal (`src/front/simp/goal.fs`; a hypothesis changed by definition keeps its place through a fresh free variable and a delayed assignment, so the term is Lean's; core untouched): `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-2/simp-at.lf` accepts 10 theorems whose terms equal pinned Lean's node for node (`tests/front/tactics/simp-2/check.py`); plan 9.4.8z2(e)'s two rules Lean refuses now give Lean's errors 501 and 502 (exit 4); `at[ * ]` and a hypothesis something depends on answer 99; slice SD-b's task SD-b.7 done on the branch, SD-b.6 and SD-b.8 not started. Next: further passes, then one review and one tier.
- 2026-11-25, 20:18: speed is reported like with like (owner): [KERNEL_SPEED.md](../development/KERNEL_SPEED.md) section 0 has today's whole-run times of Init at 1, 4, 6 and 10 threads for Lean's checker (31.0 s, one thread only), nanoda (30.7, 9.7, 7.8, 6.5 s) and LeanForth (670.4, 199.6, 153.5, 129.3 s): about 21 times slower at every thread count; the 38.4 s used as Lean's time until now was recorded on a loaded machine. Later: when Lean's kernel checks in parallel, add it to the several-thread rows. `make daily` passed on aabc0318 (18:52-20:10).
- 2026-11-25, 17:04: the kernel speed work's second step (plan 9.4.8z3, the fused reads of term nodes) is **done** on main 151f5f67 (done check [2026-11-25-kernel-reads-1-done.md](../development/done-checks/2026-11-25-kernel-reads-1-done.md)): `bin/leanforth check --jobs 1 --no-manifest --resources --json` of Init on gforth-fast takes 656.5 s of check phase on main (952.7 s this morning before the environment stamp, 779.5 s after it; one run each), 182.1 s at four workers, about 17 times Lean, with the same verdicts, fuel and axioms.
- 2026-11-25, 16:43: plan row FE9's slice SL1a-1 is **done** on main 92d58dd4 (done check [2026-11-25-simp-sl1a-1-done.md](../development/done-checks/2026-11-25-simp-sl1a-1-done.md)): `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson my.lf` accepts proofs by `by-simp-only[ ... ]` on the target (library rules such as `' Nat.add_zero` and `' Nat.mul_one`, a hypothesis `' h`, `' h <-`, a proposition hypothesis, the empty list): the checker's own 9 theorems accepted, 3 wrong ones refused, as pinned Lean. Not yet: simp at hypotheses (`at[ h ]`), `by-simp`, permutation rules, binders. The owner decided the proof layer's syntax stays (OWNER_DECISIONS.md).
- 2026-11-25, 15:35: simp slice SL1a-1 (plan FE9) is **written, tested and Forth-reviewed on its branch `simp-sl1a-1` ([review](../development/forth-reviews/2026-11-25-simp-sl1a-1.md), its fix round done), not merged, not done**: `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/tactics/simp-1/simp-only.lf` accepts 15 `by-simp-only[ ]` theorems whose terms equal pinned Lean's node for node (`n + 0 + 0 = n` by `' Nat.add_zero`, `n * 0 = 0` by `' Nat.mul_zero`, `(a + 1) - (a + 1) = 0` by `' Nat.sub_self`, `Nat.mul_one` and `Nat.one_mul`, hypothesis rules under congruences and in a chain `h`, `h2`, `' h <-` right to left, a hypothesis `a ≤ b` used as `(a ≤ b) = True`, `True`, `n = n`); the fix round closed the front end's evalNat gap behind `?n * 0 =?= n * 0` (src/front/nat-offset.fs: Lean's operands evaluated) and moved the spine words into core (`lf-term-fns`, `lf-term-arg`; the kernel's copies are plan 9.4.8z2). `at[ h ]` is not built (answers 99); wrong twins refused with Lean's messages (error 500, exit 4); the cases not supported yet answer 99 (exit 2). Next: the tier on the final head, the merge, the done check.
- 2026-11-25, 16:30: the kernel speed work's next step (plan 9.4.8z3, the fused term reads of [KERNEL_TERM_READS.md](../design/KERNEL_TERM_READS.md) with its review's changes) is **done on main 151f5f67** (done check [2026-11-25-kernel-reads-1-done.md](../development/done-checks/2026-11-25-kernel-reads-1-done.md); Init's check phase 656.5 s at one worker and 182.1 s at four in the coordinator's run on main, 779.5 s and 246.6 s before); it was written, tested and Forth-reviewed on its branch `kernel-reads-1` ([review](../development/forth-reviews/2026-11-25-kernel-reads-1.md), its fix round done: `context-in` shared from `src/lib/context.fs`), not merged, not done**: `bin/leanforth check --jobs 1 --no-manifest --resources --json` of Init on gforth-fast took 712.4 s of check phase on the branch against 770.3 s on main (one run each, the same day, a shared machine), with the same verdicts, fuel and axioms.
- 2026-11-25, 13:38: the kernel speed work's slice 1 (plan 9.4.8z1, the per-check environment stamp) is **done** on main 297c7a56 (done check [2026-11-25-kernel-validity-1-done.md](../development/done-checks/2026-11-25-kernel-validity-1-done.md)): `bin/leanforth check --jobs 1 --no-manifest --resources --json` of Init on gforth-fast takes 779.5 s of check phase against 952.7 s before (one run each on a shared machine; about 20-21 times Lean, was 24.8), 246.6 s at four workers, with the same verdicts, fuel and axioms.
- 2026-11-25, 11:29: the Later list's speed item 4 (a), the measurement, is **done** on main 3a8bf43c (done check [2026-11-25-kernel-speed-measure-done.md](../development/done-checks/2026-11-25-kernel-speed-measure-done.md)): `bin/leanforth check --json --resources EXPORT` gives each declaration's check time, `make profile-check EXPORT=FILE` the tables of where a check spends its time, [KERNEL_SPEED.md](../development/KERNEL_SPEED.md) the measurements (Init 24.8 times Lean). Nothing is sped up yet: the first speed step is designed and approved ([KERNEL_VALIDITY_CHECKS.md](../design/KERNEL_VALIDITY_CHECKS.md), owner 2026-11-25), its slice 1 is being written on branch `kernel-validity-1`.
- 2026-11-25, 09:36: plan row TB2's tactic blocks, slice 3, are **done** on main 6effda9d (done check [2026-11-25-tb2-blocks3-done.md](../development/done-checks/2026-11-25-tb2-blocks3-done.md): the checker's own 6 theorems with `by-try`, `by-first`, `by-repeat` and `by-any-goals` accepted, 6 wrong ones refused, the documented unsupported shape exit 2; four agree with pinned Lean). Left: plan row 9.4.8y.
- 2026-11-25, 09:07: simp slice SD-a (plan FE9) is **done** on main e28dfd01 (done check [2026-11-25-simp-sd-a-done.md](../development/done-checks/2026-11-25-simp-sd-a-done.md)): `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson tests/front/simp-data/sd-id.lf` reads elaboration data of format 4 and prints "2 congruence lemmas, 1 defeq tags"; malformed data is refused (exit 4). It is a data slice: no simp tactic exists yet (next: SL1a with SD-b beside it).
- 2026-11-25, 07:40: simp slice SD-a (plan FE9) is **tested on branch `simp-sd-a` and Forth-reviewed** ([review](../development/forth-reviews/2026-11-25-simp-sd-a.md)), not merged, not done: findings 1-5 and 7-9 fixed on the branch (the registry of added kinds sealed and built on `lib/name-table.fs`; a congruence lemma's function checked against its conclusion as Lean's `mkSimpCongrTheorem` takes it; priorities falling along a run; the check's data line counts congruence lemmas and defeq tags); finding 6 and half of 10 planned (FE9 tasks SD-b.6, SD-b.7); the two style-baseline entries set on the owner's decision of 2026-11-25. Next: the tier, the merge, the done check. Earlier:
- 2026-11-25, 02:07: plan row TB2's tactic blocks, slice 3, are **written and tested on branch `tb2-blocks3`**,
  not Forth-reviewed, merged or done-checked, so not done: `by-try`, `by-first | ... | ... by-end`, `by-repeat`
  and `by-any-goals` (Lean's try, first, repeat, any_goals; `<;> by-try` works as t2), Lean's errToSorry
  (`tfr-sorry`: the review's Q8 now accepted, as Lean), an error Lean logs while a handler may still take it
  back answered 490 (unsupported; the coordinator's rule); `tests/front/tactics/blocks-3/`: 23 theorems node
  for node pinned Lean's, 4 wrong twins, 3 not supported (one the known gap Lean accepts). All three blocks
  slices are now written. Next: its Forth review, then the done check.
- 2026-11-25, 01:25: plan row TB2's case patterns, slice E2b, are **done** on main 31ec9f5e (done check [2026-11-25-tb2-patterns-e2b-done.md](../development/done-checks/2026-11-25-tb2-patterns-e2b-done.md): the checker's own 7 theorems accepted, 5 wrong variants refused; pushed). The language reference has a new section on writing a statement. In work on their branches: blocks slice 3 (`tb2-blocks3`), the kernel timing measurements (`kernel-speed-measure`), simp's first slice SD-a (`simp-sd-a`, Forth-reviewed, its fix round waiting for two owner decisions). Earlier:
- 2026-11-25, 00:20: simp slice SD-a (plan FE9, [TACTIC_SIMP.md](../design/TACTIC_SIMP.md) section 6) is
  **written and tested on branch `simp-sd-a`**, not reviewed, not merged, not done: elaboration data format 4
  (`ELAB_FORMAT=4 scripts/export-elab.sh`) writes Lean's `@[congr]` lemmas and `defeq` tags (Init: 59 and
  1,691), `src/front/simp-data.fs` reads them (errors 47, 48), the new test export `tests/front/simp-slice`;
  the check's count line is not yet extended (`src/cli`, left to its branch). The owner's approval of the simp
  plan is recorded in [OWNER_DECISIONS.md](OWNER_DECISIONS.md) ("simp: the plan and its spellings"). Earlier:
- 2026-11-25, 00:32: the Later list's speed item 4 (a), the measurement, is **written on branch
  `kernel-speed-measure`**, not reviewed, not merged, not done: `make profile-check EXPORT=...` (the sampling
  profiler kept as a tool: time by word family and word, the slowest declarations by time), the JSON report's
  `measured.declarationMicroseconds` with `--resources` (each declaration's check time; optional member within
  0.4 and 0.5) with `scripts/slowest-declarations.py`, and [KERNEL_SPEED.md](../development/KERNEL_SPEED.md):
  on Init at one worker (952 s, 24.8 times Lean's kernel) 36% of the time is spent inside LeanForth's own
  validity checks (12.5% in the checks themselves) and 40% (exclusive) reading terms through the store
  layers, 16.7 points of it inside the checks; the algorithms' shares match Lean's and nanoda's; time per
  fuel unit is flat (1.43 µs); instantiation sets up 13.5 million passes Lean would skip (about 2%); ranked
  candidates and a projection without overlaps (14-16 times Lean by the algorithm changes, 11-14 with Forth
  macros, **estimate**). Next: the
  Forth review, the tier, the merge; then item 4 (b). Earlier:
- 2026-11-25, 00:06: plan row TB2's case patterns, slice E2b, are **tested on branch `tb2-patterns-e2b` and
  Forth-reviewed** ([review](../development/forth-reviews/2026-11-24-tb2-patterns-e2b.md)), not merged, not done:
  findings 2-5, 7 and style points S1-S3 fixed on the branch (2: `by-contra: -`, `_` and `rfl` read through the
  pattern's leaf items, so `by-contra: -` clears as Lean's `by_contra -`, where it answered 84; two new theorems
  node for node pinned Lean's; S1: meta-must.fs's `lf-unported` at 32 of the 34 sites); finding 1 (rule 6's
  rollback untested) recorded as unreachable today, with the reason in contradiction.fs's header; finding 6 (the
  two nearly equal test slices of Init) and the per-call metavariable scan of `lf-instantiate-mvars` planned
  (rows 9.4.8v, 9.4.8w). Next: the tier, the merge, the done check. Earlier:
- 2026-11-24, 23:32: the Later list's parallel items 1 and 2 are **done** on main 9a882569 (done check [2026-11-24-jobs-default-done.md](../development/done-checks/2026-11-24-jobs-default-done.md); pushed, origin/main 7e7059d8): `check` of an export uses 4 workers by default (decide-slice 4.13 s -> 1.89 s, Init 1,015 s -> 287 s), and `--resources` shows each worker's busy and waiting time. The design of `simp` ([TACTIC_SIMP.md](../design/TACTIC_SIMP.md)) is reviewed and revised; the owner's approval is open, no code. In work: pattern slice E2b, under Forth review. Earlier:
- 2026-11-24, 23:02: plan row TB2's case patterns, slice E2b, are **written and tested on branch
  `tb2-patterns-e2b`** (not Forth-reviewed, not merged, not done): `by-contra[ pat ]` (Batteries' by_contra with
  a pattern, through rcases.fs's lf-rintro; `by-contra: NAME` and `by-contra` read the same way), contradiction's
  rule 6 on a type with no constructor and no index (`Empty`), the patterns slice of Init
  (`tests/front/patterns-slice`, with Dvd), and plan row 9.4.8t's findings 8, 10 and 11; new tests in
  `tests/front/tactics/batch-h2/` (11 theorems node for node pinned Lean's, 4 wrong twins, 1 not supported);
  batch-h's test file from 120 s to 15 s (each direct sweep run starts in the same metavariable context), no
  tactics test file over 30 s (batch-d's change sweep moved to `batch-d2`). Left of 9.4.8t: finding 13d,
  N1-N4 (76's Lean text among them). Earlier:
- 2026-11-24, 22:42: the Later list's parallel items 1 and 2 are **tested on branch `jobs-default` and
  Forth-reviewed** ([review](../development/forth-reviews/2026-11-24-jobs-default.md)), not merged, not done:
  findings 1-10, 12 and 13 fixed on the branch (1, a trust finding: with workers the check's start time lay
  between the job's sentinel and the check, so a check that replaced the cell below it was published accepted
  where the serial run finds it invalid and stops, fixed and tested at 3 workers; 2: the workers' times and the
  save phase are in the JSON report only with `--resources`, so a default report is as before; 3: `lib/bounds.fs`'s
  `d+!` and `d-floor` in place of eight copies; 12: with fewer cores than asked the workers line says so). Open for
  the owner: a `--resources --json` report with the new members fails the report schemas as they were before
  2026-11-24 (no version changed). Next: the tier, the merge, the done check. Earlier:
- 2026-11-24, 22:06: plan row TB2's case patterns, slice E2a, are **done** on main da2dd131 (done check [2026-11-24-tb2-patterns-e2a-done.md](../development/done-checks/2026-11-24-tb2-patterns-e2a-done.md): the checker's own 9 theorems accepted, 5 wrong variants refused, after a first NOT DONE for a gap in the reference; pushed, origin/main 27ab87d4). In work on their branches: pattern slice E2b (`tb2-patterns-e2b`), the `--jobs` default of 4 with the workers' busy and waiting time in `--resources` (`jobs-default`, under Forth review); the design of `simp` is written and under its design review. Earlier:
- 2026-11-24, 20:50: the Later list's parallel items 1 and 2 are **tested on branch `jobs-default`**, not
  Forth-reviewed, not merged, not done. (1) `check` without `--jobs` runs 4 workers, or the hardware threads when
  fewer (owner, 2026-11-23, [OWNER_DECISIONS.md](OWNER_DECISIONS.md)); a LeanForth text, `--record`, `print` and
  `replay` stay one at a time; same output as `--jobs 1` on every small export of the command-line tests; `Init`
  1,014.8 s at `--jobs 1` against 287.0 s with the default; small exports no slower, so no size rule; a THROW
  in the last declaration's check now stops a run with workers as it stops the serial run (exit 5, was 4). (2)
  `--resources` and the JSON report's `measured` give a run with workers' plan and jobs' run times and the busy and
  waiting seconds of the driving task and of each worker (on `Init` at 4 workers: each worker waits about 8 of
  281 s, the driving task is busy 23 s), and the snapshot save as a phase; optional JSON members within versions
  0.4 and 0.5. Next: the Forth review, the tier, the merge. Earlier:
- 2026-11-24, 20:34: plan row TB2's case patterns, slice E2a, are **tested on branch `tb2-patterns-e2a` and
  Forth-reviewed** ([review](../development/forth-reviews/2026-11-24-tb2-patterns-e2a.md)): findings 1-6 and style
  points a-d fixed on the branch (one HEq reader and `lf-heq-homogeneous?` in app-builder.fs; `lf-run1` beside
  `lf-run2`; `lib/outcome.fs`'s `drop-ok` in place of seven copies in front, lib, core, import and kernel files;
  theorem `sb_var_free` and a unit test of a hidden intro, each with a fault; revert-kept refuses an order Lean
  refuses, as invalid, Lean's text a named task of E4); 27 theorems node for node pinned Lean's (26 before, not 25). Not merged, not
  done. Next: its tier, merge and done check; then E2b. Earlier:
- 2026-11-24, 18:41: plan row TB2's case patterns, slice E2a (piece E, design
  [TACTIC_PATTERNS.md](../design/TACTIC_PATTERNS.md) 5, E2 cut into E2a and E2b), are **tested on branch
  `tb2-patterns-e2a`**: `' h by-subst`, `by-subst[ ]`, `by-subst-vars` (Lean's subst, subst_vars), `rfl` in a
  pattern and `by-rintro[ ]` (Lean's rintro), on the new library `meta-tactic/subst.fs`; 25 theorems node for node
  pinned Lean's (`tests/front/tactics/batch-h/`), 8 wrong twins with Lean's messages; a let variable answers 99.
  Not Forth-reviewed, not merged, not done. Next: its Forth review; then E2b (`by-contra[ ]`, contradiction's rule
  6, plan row 9.4.8t). Earlier:
- 2026-11-23, 01:23: plan row TB2's tactic blocks, slice 2, are **done** on main 4aaf236a (done check [2026-11-23-tb2-blocks2-done.md](../development/done-checks/2026-11-23-tb2-blocks2-done.md): the checker's own 6 theorems accepted from the reference alone, 4 wrong variants not accepted; pushed, origin/main f5ab977e). No new slice starts before the usage reset of 2026-11-24; next are pattern slice E2 and blocks slice 3. Earlier:
- 2026-11-23, 00:47: plan row TB2's tactic blocks, slice 2, are **tested on branch `tb2-blocks2` and
  Forth-reviewed** ([review](../development/forth-reviews/2026-11-22-tb2-blocks2.md)): findings 1, 2, 4 and 5
  fixed on the branch (a per-goal block walks its goals by place and claims nothing, so a refused run claim
  ends full; `lib/runs.fs`'s `run-one`; the block shape flags read by one word each); finding 3, a refusal path
  on main that breaks its stack effect, is plan row 9.4.8u. Not merged, not done. Next: its tier, merge and
  done check. Earlier:
- 2026-11-22, 23:11: plan row TB2's tactic blocks, slice 2 (piece F, design
  [TACTIC_BLOCKS.md](../design/TACTIC_BLOCKS.md)), are **tested on branch `tb2-blocks2`**: `t1 <;> t2` (Lean's
  `t1 <;> t2`: t1 on the first goal alone, t2 on each goal it leaves, chains left associative, t2 one tactic or one
  block) and `by-all-goals ... by-end` (Lean's `all_goals`), on the runner's per-goal modes; 17 theorems node for
  node pinned Lean's (`tests/front/tactics/blocks-2/`), 3 wrong twins with Lean's messages; plan row 9.4.8s (the
  fixed blocks on block shapes) on the same branch; not Forth-reviewed, not merged, not done. Next: its Forth
  review. Earlier the same day:
- 2026-11-22, 21:47: plan row TB2's case patterns, slice E1, are **done** on main 63f6324f (done check [2026-11-22-tb2-patterns-e1-done.md](../development/done-checks/2026-11-22-tb2-patterns-e1-done.md): the checker's own 8 theorems accepted from the reference alone, 5 wrong variants not accepted; pushed, origin/main 93edeac4). A statement variable the goal no longer holds is now refused in every tactic, as Lean's "Unknown identifier". No new slice starts before the usage reset of 2026-11-24; next are blocks slice 2 and pattern slice E2. Earlier the same day:
- 2026-11-22, 20:30: plan row TB2's case patterns, slice E1, are **tested on branch `tb2-patterns-e1` and
  Forth-reviewed** ([review](../development/forth-reviews/2026-11-22-tb2-patterns-e1.md): findings 1-7, 9, 12 and
  13a-c, e-f fixed on the branch, among them a statement variable the goal's context lacks now refused (76, Lean's
  "Unknown identifier") for every tactic, the crash on an empty tuple, the branch coverage check passing and the
  copies of its shared words replaced across src/front; 8, 10, 11 and 13d plan row 9.4.8t, in slice E2); 22
  theorems node for node pinned Lean's, 6 wrong twins, 20 planted faults (18 caught, 2 known equivalent); not
  merged, not done. Next: its tier, merge and done check. Earlier the same day:
- 2026-11-22, 19:02: plan row TB2's case patterns, slice E1 (piece E, design
  [TACTIC_PATTERNS.md](../design/TACTIC_PATTERNS.md)), are **tested on branch `tb2-patterns-e1`**: `' h
  by-obtain[ << x hx >> ]` and `' h by-rcases[ a | b ]` (Lean's obtain and rcases) with names, `_`, `-`, tuples,
  alternatives and Nat, on new tactic-library words (Meta induction, Meta cases without indices, generalize, the
  substitution map, revert and intro keeping hidden names hidden); 21 theorems node for node pinned Lean's
  (`tests/front/tactics/batch-g/`); not Forth-reviewed, not merged, not done. Next: its Forth review.
- 2026-11-22, 17:46: plan row TB2's tactic blocks, slice 1, are **done** on main 00d6dbf5 (done check [2026-11-22-tb2-blocks1-done.md](../development/done-checks/2026-11-22-tb2-blocks1-done.md): the checker's own 7 theorems accepted from the reference alone, 6 wrong variants not accepted; pushed, origin/main f4b67864); pattern slice E1 (`by-obtain[ ]`, `by-rcases[ ]`) is in work on branch `tb2-patterns-e1`. Earlier the same day:
- 2026-11-22, 15:58: plan row TB2's tactic blocks, slice 1 (piece F, design
  [TACTIC_BLOCKS.md](../design/TACTIC_BLOCKS.md)), are **tested on branch `tb2-blocks1` and Forth-reviewed**
  ([report](../development/forth-reviews/2026-11-22-tb2-blocks1.md): merge after fixes; findings 2, 4-9 and the
  three style points fixed on the branch, 1 a named task of slice 3, 3 plan row 9.4.8s for slice 2), not merged,
  not done-checked, so not done. First the hole of error 92 on main is closed: each error code says whether it is
  Lean's own error (`lfa-lean`), and only such a code is caught by the tactics that try alternatives (`by-rfl`,
  `by-trivial`, `by-exists[ ]`, `by-absurd`, `by-contra:`, rw's closing `rfl`, `by-rwa[ ]`, `by-show`); the runner's
  own refusals pass every try. Then braces `{ tacs }` (Lean's bullet `·`), `by-focus ... by-end` (Lean's `focus`) and
  `T by-have-by: h ... by-end` (Lean's `have h : T := by ...`), on frames with modes, Lean's recover flag and one
  CATCH in the runner. `GFORTH=... python3 tests/front/tactics/blocks-1/check.py`: 12 theorems node for node pinned
  Lean's on decide's slice, 6 wrong twins with Lean's messages, 1 reading error, 1 not supported (exit 2); 26
  planted faults (all caught). Where Lean logs an error and goes on, LeanForth stops at it (the same verdict); a
  term error in a have-by inside a block that does not recover is final where Lean throws it (stricter, never
  laxer; no text reaches it before slice 3's by-try, which models Lean's errToSorry). Next: the merge, the done
  check; then slice 2 (`<;>`, `by-all-goals`, and the fixed blocks moved onto block shapes, 9.4.8s).
- 2026-11-22, 14:57: plan row TB2's batch 3c is **done** on main d66c4f28 (done check [2026-11-22-tb2-batch3c-done.md](../development/done-checks/2026-11-22-tb2-batch3c-done.md): the checker's own 8 theorems accepted from the reference alone, 4 wrong variants not accepted; pushed); blocks slice 1 is in work on branch `tb2-blocks1`; the design of case patterns is reviewed and its spellings approved ([TACTIC_PATTERNS.md](../design/TACTIC_PATTERNS.md)). Batch 3c was Forth-reviewed
  ([report](../development/forth-reviews/2026-11-22-tb2-batch3c.md): findings 1-7 and 9-11 fixed on the branch, 8
  recorded as narrower than Lean), not merged, not done-checked, so not done: the anonymous constructor `<< p q >>` (Lean's `⟨p, q⟩`, also written `⟨ p
  q ⟩`; `src/front/elab-term.fs`'s port of elabAnonymousConstructor with Lean's errors 462-467) wherever a term is
  read, `<< ?_ ?_ >> by-refine` giving Lean's `refine ⟨?_, ?_⟩` goals; `by-exists[ e1 .. en ]` (Lean's `exists`
  macro, `src/front/tactics/exists.fs` over `tactic-core.fs`'s new `lf-tac-refine`); and bracket lists over several
  lines (the "Later" item "Bracket lists over several lines", owner 2026-11-22, moved here: `src/author/runner.fs`'s
  `lfa-token-on` reads on into the next lines, `scopes.fs`'s brackets report a forgotten closing word as 458 at the
  list's word; OWNER_DECISIONS "Lists sit between bracket words", dated line). `tests/front/tactics/batch-f/check.py`:
  16 theorems node for node pinned Lean's, 8 wrong twins with Lean's messages, 3 not supported (exit 2); 33 planted
  faults (all caught). Mathlib's `use` is left out (not built; ledger row in
  [TACTIC_STATUS.md](../development/TACTIC_STATUS.md)).
- 2026-11-22, midday: plan row TB2's batch 3b is **done** on main eb6a35e5 (done check [2026-11-22-tb2-batch3b-done.md](../development/done-checks/2026-11-22-tb2-batch3b-done.md): the checker's own 7 theorems accepted from the reference alone, 4 wrong variants refused; pushed, origin/main 316246d1; Forth review [2026-11-22-tb2-batch3b.md](../development/forth-reviews/2026-11-22-tb2-batch3b.md), its findings fixed or recorded, the older one-unit slab claims plan row 9.4.8r): `at[ h1 h2 ]` replaces `at: h1 h2` (owner, OWNER_DECISIONS "Lists sit between bracket words": a list sits between its bracket word and `]`, on its line); name lists `by-intro[ a b ]`, `by-revert[ h k ]`, `by-clear[ h k ]`, `by-rename-i[ x _ ]`; holes `_`, `?_`, `?: NAME` and `t by-refine` (Lean's elabTermWithHoles and refineCore, its goals tagged as Lean's `refine_1`, `refine_2`), `_` filled by unification in `by-exact`, `by-apply` and `by-have:`; `tests/front/tactics/batch-e/check.py`: 15 theorems node for node pinned Lean's, 7 wrong twins with Lean's messages (461 "don't know how to synthesize placeholder"), 5 not supported (exit 2); the ledger rows in [TACTIC_STATUS.md](../development/TACTIC_STATUS.md).
- 2026-11-22, night: plan row TB2's batch 2b is **done** (done check [2026-11-22-tb2-batch2b-done.md](../development/done-checks/2026-11-22-tb2-batch2b-done.md), on main since 828e62a1: DONE on main 059d9554 on every acceptance item run, marked MIXED only for the stale "on the branch" wording corrected here); `by-exacts[ ]`'s Lean form is Batteries' `exacts`, which pinned core Lean cannot run, so its comparison is against the equivalent `exact` steps. Batch 3a is **tested on branch `tb2-batch3a`** and Forth-reviewed ([report](../development/forth-reviews/2026-11-22-tb2-batch3a.md): findings 1-7 fixed on the branch, among them the shared words `lf-view-named-fvar`, `lf-fvar-user-name`, `lf-lift-target1` and `lf-lift-local1`, rwa closing with the rewrite's own hypothesis, and error 78 for a binder named by a reserved word such as `at:`; findings 8-10 plan tasks in row TB2), not merged, not done-checked, so not done; `GFORTH=... python3 tests/front/tactics/batch-d/check.py` now accepts 20 theorems (rfl through `id` and the reference's worked example added). Next: the merge, then the done check.
- 2026-11-22, evening: plan row TB2's batch 3a is **done** (done check [2026-11-22-tb2-batch3a-done.md](../development/done-checks/2026-11-22-tb2-batch3a-done.md), main cfaab355; Forth review 2026-11-22-tb2-batch3a.md, fixes verified): a trailing `at: h1 h2 |-` (Lean's location) after `by-rw[ ]`, `by-rewrite[ ]`, `by-rwa[ ]`, `T by-change`, `by-symm` and `' f by-delta`, each a port of Lean 4.35.0's withLocation and the tactic's own hypothesis case (replaceLocalDecl, changeLocalDecl, applySymmAt, evalRwaAt); `by-rfl` now tries Lean's `exact Iff.rfl` and fails as Lean's does on a goal that is no relation, so `by-rwa[ ]` ending at `a ≤ c` or `¬a ≤ c` closes with the hypothesis (review finding 7 of batch 2b). `GFORTH=... python3 tests/front/tactics/batch-d/check.py` accepts 17 theorems whose terms are node for node pinned Lean's on decide's slice, refuses 7 wrong twins with Lean's messages and answers 5 as not supported yet (exit 2). Not yet: `at: *`, `delta` that changes a hypothesis, `change` at a hypothesis another depends on, `rfl` on `x R x` for a relation other than `=` and `↔` (93). Next: batch 3b (holes `?_` and `_`, `by-refine`), held until the owner gives a usage reading.
- 2026-11-22: plan row TB2's batch 2a is **done** (done check [2026-11-21-tb2-batch2a-done.md](../development/done-checks/2026-11-21-tb2-batch2a-done.md), DONE on main 838bb14e; `by-have-goal:`'s Lean form is Mathlib's `have_goal`, which pinned Lean alone cannot run, so its wrong twin is compared against the equivalent core-Lean `refine`). Batch 2b is tested on branch `tb2-batch2b` and Forth-reviewed ([report](../development/forth-reviews/2026-11-21-tb2-batch2b.md): findings 1-6 fixed on the branch, among them `src/lib/runs.fs`'s new `run-last` and `run-drop-last` and by-next's errors naming `by-next`; findings 7 and 8 plan tasks in row TB2), not merged, not done-checked, so not done. Next: the merge, then the done check.
- 2026-11-21, late night: plan row TB2's batch 2b is **tested on branch `tb2-batch2b`** (not done: reviewed since, not merged, not done-checked): right-to-left rules `' h <-` in `by-rw[ ]` and `by-rewrite[ ]` (Lean's `rw [← h]`, 35% of Mathlib's `rw` lines), `by-rwa[ ]`, `by-exacts[ ]` (Batteries), `p by-cases: h` (its `Decidable` instance, else `Classical.propDecidable`, with which the kernel's report lists the axioms `propext`, `Classical.choice` and `Quot.sound`, all three on the allowlist, so `--strict-axioms` accepts the theorem), `by-contra: h`, `by-contra` and `by-contra-core` (Batteries), `by-symm` (Init's `@[symm]` lemmas of `=`, `↔`, `≠`, `HEq`, `∧`, `∨`), `by-and-intros`, `by-next` and `by-case: _`, each a port of Lean 4.35.0's tactic; the macro word `lf-tactic-seq:` (rows run in order on one step: `by-contra:` is `by-contra-core` then `by-intro:`). `GFORTH=... python3 tests/front/tactics/batch-c/check.py` accepts 28 theorems whose terms are node for node pinned Lean's on decide's slice (which gains seven declarations), refuses 9 wrong twins with Lean's messages and answers 4 as not supported yet (exit 2). Not yet: `at h`, several names, patterns, `by_cases` with no name, `symm` on a relation Mathlib tags, `rwa` or `rw` whose rewritten goal is no equation (93, `by-rfl`'s limit). Next: the merge, the done check.
- 2026-11-21, night: plan row TB2's batch 2a is **tested on branch `tb2-batch2a`** (done since, on main 838bb14e: the entry above) and reviewed ([report](../development/forth-reviews/2026-11-21-tb2-batch2a.md): findings 1-8 and 10 fixed, 9 a plan task), not merged, not done-checked: `T e by-have: h`, `e by-have` (the name `this`), `T e by-let: x`, `T e by-suffices: h`, `T by-have-goal: h` (Mathlib's `have h : T`) and `T e by-replace: h`, each a port of Lean 4.35.0's tactic, read by tactic shapes that are now data (`src/front/tactic-syntax.fs`: values before the word, names after it) and built with Lean's mkLetFVars (`src/front/telescope.fs`); let terms from LeanForth text reach the kernel for the first time, through `src/author/export.fs`'s `letE` record (Lean's `let` and nondependent `let`; the kernel, core and import unchanged; reviewed). `GFORTH=... python3 tests/front/tactics/batch-b/check.py` accepts 12 theorems whose terms are node for node pinned Lean's on decide's slice, refuses 6 wrong twins with Lean's messages and answers 2 as not supported yet (exit 2). Not yet: several names for `by-intro:` (a spelling question: names to the end of the line clash with one-line texts), the macro word (no tactic of the batch is a pure macro in pinned Lean), `:= by` blocks, patterns, `_` as a name (99). Next: the merge, then the done check.
- 2026-11-21, evening: plan row TB2's batch 1 is **done** (done check [2026-11-21-tb2-batch1-done.md](../development/done-checks/2026-11-21-tb2-batch1-done.md), on main since 747ce9ad): `by-change`, `by-show`, `by-swap`, `by-specialize`, `by-revert`, `by-delta`, `by-contradiction`, `by-trivial` and `by-absurd` in LeanForth proof text, each a port of Lean 4.35.0's tactic (Batteries' for swap and absurd) over new goal operations of `src/front/meta-tactic/`; `GFORTH=... python3 tests/front/tactics/batch-a/check.py` accepts 22 theorems whose terms are node for node pinned Lean's on decide's slice, refuses 12 wrong twins with Lean's messages and answers 4 as not supported yet (exit 2). The Forth review's six findings are fixed or planned ([report](../development/forth-reviews/2026-11-21-tb2-batch1.md)): a statement's name now means the newest hypothesis of that name in the goal, as in Lean (after `specialize h`, the new `h`). Not yet: `by-contradiction` answers not supported yet (99, exit 2) at an indexed-family hypothesis such as `≤` (until the `cases` port), `by-delta` of a name applied to itself with too few arguments (93).
- 2026-11-21: tactics at speed (owner: most of them this week; plan row TB2: batch 1 done, batch 2a tested on its branch, above). The [tactic inventory](../development/TACTIC_INVENTORY.md) counts Mathlib's source: the 15 tactic words LeanForth has are 36.9% of uses by keyword, 84 small structural tactics another 32.6%, `simp` and its family 20.4%, other engines 9.6%. Next: the table-driven case harness, then batches of 8 to 12 small tactics by family; the `simp` design in parallel. A keyword present is not Mathlib coverage: terms given to tactics need the term elaborator on Mathlib (MF, FE).
- 2026-11-20, evening: two large runs on the tagged build, every declaration accepted: all of Mathlib (729,263; 7,358 s, `--jobs 8`; on 677800d7) and the Lean Kernel Arena's navier-stokes-euler export, OpenAI's formalization of finite-time blowup for Navier-Stokes and Euler (129,845; 3,080 s; on 1b136d73, the same source); [examples/large-runs.txt](../user/examples/large-runs.txt) gives the path of a proof in eight steps and the size and time of every step (run records `.claude/work/overnight/run-677800d7.log` and `.claude/work/arena/large/navier-stokes-euler/lf-1b136d73.log`, untracked).
- 2026-11-20, midday: `divides` is a word in theorem text, LeanForth's own for Lean's `Dvd.dvd` (`3 12 divides` is Lean's `3 ∣ 12`; owner, OWNER_DECISIONS "The word divides"; plan row S3; written, **done**: done check [2026-11-20-divides-done.md](../development/done-checks/2026-11-20-divides-done.md), main 996f686b; compared node for node with pinned Lean on all of Init in `make reference-decide-init`, 118 theorems). The documents tell divides from the case bar by where it stands.
- 2026-11-20: slice S3a-ops steps C2-C4 are **done** (plan row S3; done check [2026-11-20-ops-symbols-done.md](../development/done-checks/2026-11-20-ops-symbols-done.md), main a35f8d00): the symbols `- / % ^ ≠ < > ≥ ≤ ¬ ∧ ∨ ↔ ∣` are words in theorem text, each with a typed spelling (`<=`, `>=`, `/\`, `\/`, `<->`, `Ne`, `Not`, `Dvd.dvd`), each building Lean 4.35.0's term (62 theorems compared node for node in the tier, 116 on all of Init in `make reference-decide-init`, which the daily run includes). Not yet: `by-decide` on a divisibility statement (93, plan FE1c), a minus sign before a number.
- 2026-11-20: the planted-fault table was run whole for the first time in guarded copies (3,171 faults; `scripts/mutants.py --jobs`, which now rebuilds its copy after every fault and reports a test that changes it): 28 listings were wrong (tests gone blind since 2026-11-11 and 2026-11-14, or stale markings) and all 28 are repaired, tests only, merged and pushed (main a53bb74c, whose tier ran 1,863 faults: 1,841 caught, 22 surviving as listed, 0 not as listed). First: the four planted faults that survived on main are caught again, each by an assertion (`sh-cref-under-unsought`, `print-title-name-unescaped`, `s5b-view-grown-skipped`; `feed-hook-binder-kind-wrong` re-targeted at the binder kind print reads now, since the feed's binder hook it planted in is redundant: plan 9.4.8l BA, not started), and three faults caught only by the runner's 120 s timeout (`sh-input-teardown-frees`, `sh-view-teardown-frees`, `quot-applied-at-mk`) now fail in 0.4 to 2 s by an assertion. The branch's tier found eight more listed as caught that survived; each is caught again by an assertion: `pub-no-rollback` (the synthetic check's scratch term, which the hash-consed store had made the input's own Sort 0, is made with sharing off), `let-data-counts-lambda` (the store's let made with sharing off, no longer the input let itself), `let-feed-flag-lost` (the nonDep flag of a let the feed copies), `fe-meta-stuck-hints-run` (the stuck twin with another library's data), and `fe-delta-both-sides`, `fe-delta-heuristic-skipped`, `fe-delta-packed-skipped`, `fe-delta-reducible-first-skipped` (lazy delta's order: the terms a comparison unfolds and the term it assigns, as pinned Lean's isDefEq.delta trace). The run of every fault on 2026-11-20 found nine more whose result differed from their listing. Seven survived: `cache-infer-not-source` (now the inference cache's count of lookups), `s6c-memo-keep-failed-run` (a forged constant with a data word, which the memo keeps), `fe-dd-keys-swapped`, `fe-dd-heads-both-unchecked` and `fe-dd-simple-always` (lazy delta's order again, in tests/front/defeq.fs) are each caught again by an assertion; `cache-skip-early` and `ex-range-one-short` planted in two hooks of the caches that have decided nothing since 2026-11-11, so they are re-targeted at the live code and the hooks' removal is plan 9.4.8l BC, not started. Two were caught though listed otherwise, each by a real assertion: `rv-builder-whnf-failure-ignored` (no longer listed equivalent) and `s5b-c1-skips-let` (no longer a gap). `rv-k7-off` is caught in 1 s by tests/core/check-block.fs instead of in 110 s by the inductive table. Next: the tier (tests only) and the merge.
- 2026-11-20: plan 9.4.8l AW is **done** (the owner's yes of 2026-11-20 morning; done check [2026-11-20-nat-ops-done.md](../development/done-checks/2026-11-20-nat-ops-done.md), main 81c6f2b3): `src/core/nat-ops.fs` answers invalid for a Nat operand that is no literal, where it answered ok with a made-up literal, and the kernel's reduce_nat and the front end's fold test for literals before reading a count or the threshold; the kernel's predecessor and constructor form refuse a non-literal too (review L1); every caller passes only literals, so no verdict changes (the reviewer's kernel grid identical before and after). Next: the tier and the done check.
- 2026-11-20: slice S3a-ops step C1 is **done** (plan row S3; done check [2026-11-20-ops-c1-done.md](../development/done-checks/2026-11-20-ops-c1-done.md), main b9ba3243; showcase page [decide-showcase.txt](../user/examples/decide-showcase.txt); word list `.claude/work/briefs/OPS-WORDLIST.md`): the instance keys unfold definitions as Lean's DiscrTree reduceDT does, so `6 7 * 42 =`, `GT.gt`, `GE.ge` and `Ne` work with `by-decide` (`tests/front/tactics/decide/dc-ops.lf`, `dc-ops-init.lf`: 15 theorems accepted on Init, 10 node for node pinned Lean's on decide's slice; six wrong twins with Lean's messages); `make reference-synth` unverified Init instances 538 → 430, 0 refused; `3 12 Dvd.dvd` still error 93 (inferType of a lambda-headed application, plan FE1c). Its acceptance list is [ops-c1-checklist.md](../development/done-checks/ops-c1-checklist.md). Next in the slice: C2-C4 (the words `< > ≥ ≠ - / %`, `¬ ∧ ∨ ↔ ∣`, `^`; C4 waits for the owner's answer on `^`).
- 2026-11-19, night: plan row TB1 is **done** (done check [2026-11-19-tb1.md](../development/done-checks/2026-11-19-tb1.md), main 4540a2c0): `by-left`, `by-right`, `by-exfalso`, `by-intros` and `by-clear` in LeanForth proof text, each a port of Lean's tactic over new library words, their terms node for node pinned Lean's and wrong proofs refused with Lean's messages, on S2's slice of Init; `by-intro` takes implicit binders; the tactic-fidelity fixes (plan 9.4.8l J, rfl, 212, S, O, R, AB) merged with it. Clean-up by family, rounds 1 and 2 (plan 9.4.8l Z, AF to AM), merged the same night: kernel, core and import refactored by hand for the first time under the owner's rule, behaviour identical per the Forth review and the full tier.
- 2026-11-19, midnight: plan row S3's slice S3a is **done** (done check [2026-11-19-s3a-done.md](../development/done-checks/2026-11-19-s3a-done.md), main 84d614a5; S3b not started): `by-decide` on closed decidable facts about Nat and Bool on the architect's word list, with Lean's Meta `reduceNat?` in the front end's whnf, the kernel's Nat operation table shared as `src/core/nat-ops.fs`, `mkAppOptM`, `mkDecide`, synthInstance's "failed to synthesize" (122) and `by-native-decide` as a refusal word; group A's 16 statements accepted on Init's snapshot, 12 of them node for node pinned Lean's on decide's slice; its acceptance list is [s3a-checklist.md](../development/done-checks/s3a-checklist.md).
- 2026-11-19, evening: **S2 is done** (done check, fourth run: [2026-11-19-s2-done.md](../development/done-checks/2026-11-19-s2-done.md), at 306ccbc0): `bin/leanforth check --snapshot init.lfsnap --elab-data init.elab.ndjson --steps - FILE.lf` checks the owner's proof set written with S2's tactics against all of `Init`, each term node for node pinned Lean's and checked by LeanForth's kernel. Branch `s2-debt` is merged (the coverage debt paid); the showcase page is moved to plan 8.6.12 (owner). The entry below is the state before this.
- 2026-11-19, evening, in progress on branches (written, not merged): `cleanup-families-1` (clean-up by family, plan 9.4.8l Z and AF to AH, written and tested alone: the counting loops onto `count-index`, ten pairs of record fields read with `2@` and written with `2!`, group b441 an idiom, five exact duplicate groups extracted, duplicate groups 205 → 200; the core, import and kernel pair copies listed for the owner in 9.4.8l AF); `cleanup-families-2` on it (round 1's review fixes, then the pair and triple field families on `cell-pair@`/`cell-triple@`, `count-index` for the last counting loops, `slab-since`, and the refusal tails on `ok-apply`/`ok-apply2`, kernel, core and import members included under the owner's rule; duplicate groups 200 → 192; plan 9.4.8l AF, Z, AI to AM; its Forth review's fixes on `cleanup-families-2-fixed`); `cleanup-families-3` on it (`check-duplicates.py --rewrite`, a phrase family in one command; the long mid-word refusal guards chained on `ok-apply3`; `one-of2?`, `one-of3?` and `cell-spend?` in `lib/bounds.fs` for 39 copies; duplicate groups 192 → 187; plan 9.4.8l AK, AM, AR); `tactic-fidelity` (plan 9.4.8l: the known differences of the ported tactics from Lean); `showcase-clear` (the showcase says LeanForth did the work and prints each theorem's Lean twin; written and tested alone).
- 2026-11-19, next in the feature slot (owner, OWNER_DECISIONS "Tactics in batches"): one branch with `by-left`, `by-right`, `by-exfalso`, `by-intros`, `by-clear` (word list `.claude/work/briefs/TACTIC-BATCH1-WORDLIST.md`; branch `tactic-batch-1`, in progress); then S3 `by-decide`, designed and cut in two by the architect's word list (`.claude/work/briefs/S3-DECIDE-WORDLIST.md`): S3a (Lean's Meta `reduceNat?` in the front end's whnf, then the tactic on closed Nat and Bool facts) and S3b (bounded `forall`, large exponents); then `by-omega` (S4); `simp` (LeanForth library 2) in the library slot after the clean-up families. Process work in progress the same evening (owner: checks must take minutes, not hours): parallel test runners (branch `fast-runners`), the branch coverage check that replaces `make coverage-focus` in the tier (branch `branch-coverage`), layer entry files so a change re-runs only the tests it reaches (branch `layered-loads`).
- 2026-11-19, process: the Forth review of `layered-loads` (M1, M2 and L1-L7) is fixed on the branch: both launchers exit 5 when `scripts/leanforth-run.sh` is unreadable, `leanforth verify`'s check step runs `bin/leanforth` again (so the targets that run it depend on the whole source again), and the two follow-ups are items (14) and (15) of plan 9.4.8n.
- 2026-11-19, branch `tactic-fidelity` (plan 9.4.8l's fidelity items), written and tested alone, not integrated (no Forth review yet): the tactics' known differences from Lean 4.35.0 closed in the tactic library and the Meta core they meet, each against pinned Lean: J (`' h2 by-exact` on apply's goal `?m ≤ ?k` closes, whnf's reduceNat? guard instantiates as withNatValue does; exact's isDefEq with goals assignable) with M2 (the tactics' isDefEq adds the elaborator's flags to the configuration in force); rfl's Eq alternatives as Lean's (eq_refl through whnf, applyRfl by whnfR and approxDefEq: `id (a = a)` closes, a metavariable in a side is 97); error 212's text with mkHasTypeButIsExpectedMsg; S (an unfilled instance in a tactic's term is the elaborator's 125 with the class); O and R (a message's terms named as Lean's sanitizer names them, `n✝`, `?a✝`); AB (unfoldDefinition?'s term back). V, W, T, U and Q are no Lean difference today; P waits for branch `s2-debt`'s change of `lf-whnf-stuck`.
- 2026-11-18, for Friday 2026-11-20 (plan 9.4.8q; the owner's talk and the repository's release are on Saturday 2026-11-21): the fresh-install test of the install scripts and READMEs, the talk's demo commands, and the release questions; slices merge through Thursday.
- 2026-11-19: merged and pushed since 2026-11-18, each with its Forth review logged in docs/development/forth-reviews/LOG.md: names-index, lib-tidy-3, reuse-front-a3, MF1, MF2+DT, binder kinds (FE1c-bk), parallel-1 (plan 9.4.8p items 1-3; the nightly `make daily` runs `make parallel-init`), small-fixes-1118, the tactic library (a2-i to a2-iii) and the tactic move C1-C4 (every tactic on the library; `tactic-basic.fs`, `tactic-rewrite.fs`, `tactic-induction.fs` and `tactic-case.fs` deleted), the clean-up stack reuse-b/c/d, the tools (`make cover`, `check-duplicates.py --plan/--extract`, `scripts/pre-tier.sh`), s2-rest and s2-debt.
- 2026-11-18: S2's merge B (smart unfolding: `n + 0 = n` by `by-rfl`) and the step log (`check --steps FILE|-`, format `leanforth-tactic-steps` 1, [format] approved by the owner) are integrated: merged to main after a Forth review, two fix rounds and a re-check ([review](../development/forth-reviews/2026-11-17-s2-finish.md)); duplication and style items and the coverage debt of its failure branches are recorded for the front reuse pass; the done check ([2026-11-18-s2.md](../development/done-checks/2026-11-18-s2.md)) says NOT DONE: the proof set, both `n + 0 = n` files and the step log work on all of `Init` with terms equal to Lean's, but the showcase script is broken, `by-case:` stops with error 80, `by-rfl` misses one goal Lean accepts, and review blockers and coverage debt are open. Branch `s2-rest` (2026-11-19, written and tested, merged into main as 944f36e1: its Forth review [2026-11-19-s2-rest.md](../development/forth-reviews/2026-11-19-s2-rest.md) is fixed on the branch, findings 1-5 closed and 6 a plan note; re-check, tier and done check pending) closes the first three: the showcase script was already fixed on main; `by-case:` is Lean's `case` (new `src/front/tactic-case.fs`: findTag?'s exact, suffix and prefix passes, renameInaccessibles, errors 210 and 211), so `tests/front/01-zero-add.lf` is accepted with its term equal to pinned Lean's, and an explicit argument whose declared binder is explicit no longer stops as an implicit lambda (error 133); `by-rfl` closes `n + (m + 0) = n + m + 0` (getStuckMVar? of a term without metavariables is none, `whnf.fs`), so the proof set runs exactly as appendix G writes it. Still open for S2: the `Eq.refl` wrong twin waits for FE4 (Lean's coercion search before its type mismatch), the Lean twins `w_not_inductive` and `w_mvar_pattern` need FE2's `->` and `forall`, and a new done check. Whole-code reviews of the front end, the author layer and the command line (2026-11-18) found blocking items already on main (two ways `check` can overwrite an input file, a wrong exit code for internal faults, an undo that leaves assignments, differences from Lean in `rw` and in elaboration): the fix batch for them is integrated (merged 2026-11-18 after a Forth review and two re-checks, [report](../development/forth-reviews/2026-11-18-fix-batch.md)): an output can no longer overwrite an input file, a Forth fault in a run exits 5, a failed try restores every state, and the differences from Lean found in `rw` and elaboration are closed; the follow-up batch is integrated too (merged 2026-11-18 after a review and a re-check, [report](../development/forth-reviews/2026-11-18-fix-cli-present.md)): an exhausted check reports its whole budget, printed terms spell names as Lean's printer does, the outline marks NOT PROVED, and the export scripts refuse a Lean that is not a toolchain's own binary; receipts made before this change must be regenerated, because they record the export script's hash; follow-ups in plan 9.4.8m. The test split is integrated (unit tests on `gforth` and `gforth-fast`, end-to-end tests once, Gforth 0.7.3 unit tests at code pushes, `make daily` for the cache-off full run, which no longer runs at a push). The owner's faster-merge decisions are in OWNER_DECISIONS.md. Planned, not started: slices S7 (`by-ring`) and S8 (`by-norm-num`). The language reference is parked until S2 merges. Next: S2's merge, gates and done check; the front reuse pass with the library tidy-up (plan 1.1.8); FE2 with two fixes (a same-file theorem used plainly by name; `open` of a library namespace); S3; S4. Verified programs (V2-V4): parked by the owner.
- LeanForth text checked by LeanForth's kernel, with Init imported for real (plan 8.2.1a, c, d): works end to end (done check docs/development/done-checks/2026-11-12-lf-files.md); owner gates [parser], [bypass], [import] approved by the owner 2026-11-12.
  `leanforth check [--env EXPORT] FILE.lf` checks hand-written kernel terms and, since S1 (2026-11-14), elaborated ones. 8.2.1b, e, f
  and g are not started.
- Fixes before tonight's run: the performance review's findings (rvPF1), the broken coverage tool and a coverage
  ratchet, the documentation the done-checker audit found overstated or stale, and real bugs from the Forth backlog
  reviews (the parallel scheduler's use after free when memory is full; a snapshot layer's full reported as invalid;
  Gforth-only words outside the portability layer).
- All of Mathlib on the tagged build (`677800d7`, tag `svfig-prepre-alpha`, 2026-11-20, 14:52-16:55): 729,263 of 729,263 accepted, snapshot saved; see the Mathlib line below. Before it: build `d789e45f` (2026-11-13), the same count.
- The front end, LeanForth's own elaborator and tactics (plan FE1-FE12, replacing 8.3.1-8.3.2; [design](../design/FRONT_END.md),
  [ADR 0021](../adr/0021-front-end.md) proposed, D1-D3, D5, D7 and Amendment 1 (`sorry` as in Lean) decided by the
  owner). 2026-11-14: slice S1 is **done** (done check 2026-11-14-s1.md: `theorem t 0 0 + 0 = := by by-rfl end t`
  elaborated by LeanForth and accepted by its kernel on all of `Init`, node for node Lean's); S2's merge A is on main;
  S2's tactics (`by-induction-with`, `by-rw[ ]`) are integrated (merged 2026-11-14 after a review, a fix round and
  a re-check): FE1's $0 + n = n$ by induction and rewriting and the owner's proof set ($succ\,n + m$, $n + m = m + n$,
  $n \cdot (m + k)$, list append length) accepted by the kernel, node for node Lean's; next a showcase run of these
  files, then merge B (smart unfolding) and s2-steps; no done check yet. Earlier, on main (2026-11-13): FE1a (natural reader) integrated; FE1b (metavariables, with
  assignment marks) tested alone; FE1c (Lean's level unification and normalize, instantiate and head beta: 153 cases
  equal to pinned Lean) tested alone in part; FE1d (elaboration data) integrated; FE1f (the hand-over of an elaborated
  declaration to the kernel) tested alone, reached by no user command before FE1e; FE6a (casesOn, recOn and ctorIdx
  built as Lean builds them, compared over Init) tested alone; FE1c's environment view, whnfCore and first inferType cases tested alone; FE1g-2 (tactic proofs
  read; a well-formed one stops "not supported yet") tested alone; FE1g-1 (each goal's own local context, the goal
  list and `.goals` printed as Lean prints goals: 15 of 18 states equal) tested alone; the library `lib/runs.fs`; FE1i-4 (signed big integers, `lib/bigint.fs`)
  tested alone; FE1c's instantiateMVars beta and delayed steps and marks as serials tested alone (179 of 187 cases
  equal to pinned Lean). On main since 2026-11-13, approved by the owner: FE1e1 (elaboration data format 2,
  [import]/[format]) and the job pool failing closed when threads are refused ([runtime]). FE1c's term unification (Lean's `isDefEq`: 87 of 107 cases equal to pinned Lean, 20 answer unsupported) tested alone.
  Library: `lib/sort.fs` (a stable sort the kernel's sorts can adopt, FRK C2) tested alone. Designed:
  FE1e, FE1g, FE1i, FE2. On main since 2026-11-13, [parser] and [import] approved by the owner
  (branch `s1-synth`): FE1e2 (discrimination-tree keys) and FE1e3 (the instance table, getInstances, every record's class and
  root key checked at the first query) tested alone, `make reference-synth` 2,321 of 2,938 Init instances recomputed
  equal, 0 refused, 617 unverified; FE1E §4 step 4 (out-parameters) is plan row FE1e3b, not started. FE1e5 (instance
  search, `src/front/synth.fs`: Lean's synthInstance? as tabled resolution, trySynthInstance and synthPending, which
  set the unifier's hooks) integrated (`s1-synth-b` merged to main 2026-11-14 after a Forth review and two
  re-checks, [parser] approved by the owner; the re-checks' remaining reuse items planned in 9.4.8k): over
  Init, `make reference-synth` gives pinned Lean's `#synth` answer after the same candidates for 24 of 30 problems
  (S1's three stuck ones stuck after Lean's one candidate, `OfNat Nat 0`, `Add Nat`); the five with an out-parameter
  (`HAdd Nat Nat ?c`, ...) answered unsupported before S2 merge A's lazy delta (equal to Lean's on a trial merge with
  it; both now on main), `BEq Nat` until FE1e5b (a goal that is a pi). S1's last
  branch `s1-elab` (integrated: merged to main 2026-11-14 after a Forth review, two fix rounds and three re-checks,
  [parser] and [bypass] approved by the owner):
  the elaborator FE1e6-7 (applications with hidden arguments, `binrel%`/`binop%`, numerals, default instances, the
  declaration glue, `#check`, `--elab-fuel`) written and tested alone, instance search running in the command
  line's run mode: S1 is **done** (done check 2026-11-14-s1.md): on all of `Init`, `bin/leanforth check --jobs 2
  --env init.ndjson --elab-data init.elab.ndjson tests/front/s1-rfl.lf` has LeanForth elaborate tests/front/s1-rfl.lf
  (Lean's `theorem t : 0 + 0 = 0 := by rfl`; node for node pinned Lean's) and the kernel accept it (18 min), `s1-check.lf` prints
  `0 + 0 = 0 : Prop`, the wrong twin fails with Lean's rfl message (`tests/front/check_elab.py`;
  [ELABORATION.md](../user/ELABORATION.md)); also `03-zero-add-exact.lf` (`0 + n = n` by `exact Nat.zero_add n`)
  accepted on all of `Init`, node for node Lean's. Apart from its own LeanForth texts (S1's t and that file), every
  accepted theorem is Lean's export re-checked. Natural statements (8.6.10) are FE2, `add_comm` natively (8.6.11) FE5.
- Program track, restarted 2026-11-12 after being parked since 2026-11-04: LeanForth re-checks Lean's proofs of
  the clamp word's obligations (plan 5.5.1): works end to end (done check docs/development/done-checks/2026-11-12-program-track.md); owner gates [bypass] and [runtime] approved 2026-11-12, merged.
  `python3 scripts/program_receipt.py export OUT.ndjson` has pinned Lean export the contract theorem and its two
  obligations with their closure (4,277 declarations); `bin/leanforth check` accepts them, and rejects an export whose
  program IR term, postcondition or proof term was changed after Lean proved it; the clamp receipt (schema 0.3, the result label removed by the
  owner's [format] decision of 2026-11-12) states LeanForth's verdict. Lean wrote the proofs: LeanForth has no
  tactics and wrote no proof. Nobody has proved SHA-256 as a whole; there is no `leanforth verify`. The SHA-256 helper words' proofs (sha-rotr, sha-ch, sha-maj, sha-big-sigma0) are re-checked the same
  way (2,890 declarations); their receipts wait for schema 0.4.

**Next**
- Hand-translated proofs (plan 9.4.8z20; owner, 2026-12-04): translate several significant Lean proofs that use only what LeanForth already has into `.lf` files by hand and check them, as a second kind of test beside the per-tactic twins and the Init harness; then one such proof with every feature batch. First round after the simp family batch (plan 9.4.8z19).
- Library reuse (plan 9.4.8, owner 2026-11-13, high priority, kernel included): the rule is in AGENTS.md ("Reuse
  first"), the Forth reviewer's procedure and the design checklist; its checks (9.4.8f: libraries without callers, a
  duplicate-code ratchet, plan rows for proposed libraries, a generated word index) run by `make test`. On main since
  2026-11-13: 9.4.8a part a (stacks on slabs, loops over outcomes, index checks, term tag tests; about 135 copies) and
  the batch outside the front end (9.4.8d, e, k; `reuse-k1` and `reuse-out`, [kernel] approved by the owner): new
  `lib/memo.fs`, `lib/pqueue.fs`, `lib/decimal.fs`, `lib/bits.fs`, `lib/blocks.fs`; the kernel's six sorts, three
  caches, scheduler queue and about 58 loops on shared words; Init identical (59,349 accepted, the same fuel,
  byte-identical snapshots). Duplicate groups 219 → 201. Outside the front end, `reuse-out-2` (plan 9.4.8f, j, k) is
  integrated (merged to main 2026-11-14 after a Forth and kernel review, three re-checks, [kernel] and [import]
  approved by the owner): a detector that finds copies through roles; duplicate groups outside `src/front` 231 → 118
  (same detector), each kept one with a written reason (67 not copies, 30 accepted, 21 planned); about 60 shared words
  in lib, core, kernel, import, cli and present; 450 test exports and all of Init identical (59,349 accepted, the same
  fuel, byte-identical snapshots); the full tier runs the faults a change touches. Next: the front end's pass (152
  groups and plan 9.4.8k's front items), after the reset.
- Priority (owner, 2026-11-13 midday): the front end's slices in order, S1 then S2 ($0 + n = n$ by `by-induction` and
  `by-rw`) then S3 onwards; S2's acceptance includes the owner's proof set ($x + 0 = x$, $0 + n = n$, $n + m = m + n$,
  associativity, distributivity, list append length; S3 `2 + 2 = 4`, S4 `n < n + 1`; 2026-11-13). S2's design ([S2_INTERFACE.md](../design/S2_INTERFACE.md)) reviewed and approved by the
  owner 2026-11-13, both FE1 forms; its first branch (`s2-unfold` merge A, Lean's unfolding) merges before S1's last
  branch, which needs it (S1's order amended). Merge A is integrated (`s2-unfold` merged to main 2026-11-14 after a Forth
  review and two re-checks, [import] approved by the owner for data format 3):
  `unfoldDefinition?` and lazy delta, elaboration data format 3 with every smart-unfolding body and the
  `match_pattern` tag (formats 1 and 2 refused), and refused library decodes passed on; `check_defeq.py` 137 of 162
  cases equal to pinned Lean's, 25 listed gaps answering unsupported (main: 102 of 120). No automatic
  Mathlib run until changes need one.
- The design stage (plan 9.4.7, owner 2026-11-13): every design reviewed before code and approved by the owner as a
  one-page summary; the plan re-cut into slices S1-S6, V1-V4 and SC1 (PLAN_DRAFT "Slices"); the reviews of the existing
  front-end designs and of VERIFY_COMMAND both blocking (S1 on five design gaps, V1 on contract text reaching Lean;
  [design reviews](../development/design-reviews/LOG.md)). Since then: the hotfix of main's contract generator merged
  (no contract text reaches the generated Lean file); the S1 design ([S1_INTERFACE.md](../design/S1_INTERFACE.md))
  reviewed and approved by the owner, merge A of its first branch `s1-meta` (the undo trail, the Meta configuration
  and stuck signal, whnf in fed mode) written and tested alone, its Forth review's findings fixed, and the tactic runner with `by-sorry`, `by-intro:`, `by-exact` and `by-rfl` (FE1g-3,
  FE1g-4) on main, tested alone on stand-in statements; the owner answered V1's questions.
- Less repeated testing of small work (plan 9.4.6, owner 2026-11-13): tested alone
  ([review](../development/TEST_WORKFLOW_REVIEW.md): `lib/sort.fs` took about 12 full-suite runs and 2-3 hours of
  machine time to reach GitHub; 3.6 hours of CI in six hours of pushes); decided by the owner 2026-11-13, rules in
  AGENTS.md. On main since 2026-11-13; its review's four blocking findings (tests a change could reach but the tier
  skipped) fixed by falling back to bigger tiers and spot-checked. The scripts are tested on throw-away repositories: `make tier` runs a branch's change tier
  once and records each pass per tree, `make once GOALS=...` reuses a recorded pass, and `scripts/push.sh` runs by
  tier, reuses recorded passes, runs the full set with `LEAN_CACHE=0` once a day and runs `make test` once per full
  tier, instrumented ([TESTING_STRATEGY.md](../development/TESTING_STRATEGY.md), "Change tiers and tested-tree
  records"). Not yet integrated: the first push with them follows the merge.
- The Forth refactoring batches of the three backlog reviews ([log](../development/forth-reviews/LOG.md), plan
  9.4.5), tests first, every verdict and fuel count identical.
- Program track: a user command `leanforth verify` (8.4.1), slowed down by the owner 2026-11-13 (midday: the front
  end's slices first; V2-V4 wait): designed 2026-11-13 ([design](../design/VERIFY_COMMAND.md), sub-steps 8.4.1a–n).
  V1 merged to main 2026-11-13: the driver that runs 5.5.1's pipeline for any IR 0.1 word (8.4.1b,
  `scripts/program_verify.py`, [PROGRAM_VERIFY.md](../programming/PROGRAM_VERIFY.md)), every committed contract run end
  to end (four discharged, three refuted, two unsupported, the SHA words refused as needing receipt 0.4); the command
  `bin/leanforth verify` with its JSON report and `--write-ir` (8.4.1c), `--replay`/`--rerun` (8.4.1d), listed in
  `help` and `capabilities`: tested alone; the user guide (8.4.1n) written; the V1 review's findings fixed and probed
  (an unproved receipt's replay exits 2; `--write-ir` writes only `.ir` files); the owner approved its [bypass],
  [format] and [parser] gates 2026-11-13. Waiting: V1's done check. The SHA-256 helper words' receipts (schema 0.4, IR 0.2, at
  the owner's [format] gate).
- A rule-by-rule audit of AGENTS.md against practice.
- Snapshots that read the two previous format and verdict versions (6.2.5c): designed, the owner's four questions
  answered 2026-11-12 ([design](../design/SNAPSHOT_COMPATIBILITY.md), ADR 0020 Amendment 5 proposed); steps c1 to c5
  integrated (merged 2026-11-13, owner approved [format][kernel][import]): `check --snapshot OLD` reads a snapshot of
  either previous verdict version, says how many results it checks again, and `--save-snapshot NEW` upgrades it; a done
  check is owed.

**Later**
- **Better than Lean, behind switches (owner, 2026-12-21; long term, and a general guideline).** Without a switch
  LeanForth answers exactly as Lean; with one it may be faster, reach further or match and solve more. The running
  list, 20 entries with what was run to see each, is [BEYOND_LEAN.md](BEYOND_LEAN.md); everyone adds to it when
  they meet a limit of Lean or a possible improvement. Starts once Mathlib files run.
- **Other Lean libraries (owner, 2026-12-18; not started).** Once Mathlib runs by the translation route, check what other common Lean libraries need, PhysLib included: their Lean and Mathlib versions against the pinned ones, their own dependencies, tactics and syntax extensions, any native code or external programs they call, and the size of their export and seed data.
- Move the pins (owner, 2026-11-22; long term, not started): bring LeanForth's compatibility up to Lean 4.37 or the
  version then current, with the matching Mathlib, and measure the port effort (kernel and import against the new
  export format, the front end's ported functions, every tactic's twins); a tool that lists the tactic files whose
  cited Lean, Batteries or Mathlib source changed between two pins comes first.
- (2026-12-05: the owner asked again for both converters, designed together, the LeanForth to Lean one also as a
  check of the system; now plan row 9.4.8z21. Conversions are still done by hand.)
- A Lean to LeanForth translator and a LeanForth to Lean translator (owner, 2026-11-22; long term, not started,
  not specified): automatic translation of source text, statements and tactic proofs, in both directions. Today
  only checked terms print as LeanForth text, and every tactic test's Lean twin is written by hand. Notes for the
  specification: LeanForth to Lean can be driven by the table of words the ledger already holds, and would generate
  the twins; Lean to LeanForth is best done by Lean itself parsing the source and printing its syntax tree as
  LeanForth words, and is useful once most tactics exist.
- A large recent Lean proof as the translators' test (owner, 2026-11-22; long term, not started): translate the
  Lean formalization of the 2026 proof of the Riemann hypothesis and of GRH for Dirichlet L-functions (owner's
  reference: <https://github.com/leanprover-community/riemann-hypothesis>, a community mirror of Alpöge's submission
  of 2026-11-20, written for Lean 4.33.1, published without a license; its README says Lean's kernel, nanoda and
  Comparator accept `src/Main.lean` with the axioms propext, Quot.sound and Classical.choice only, and that a full
  build takes hours; main is now on Lean 4.36.0) to LeanForth. Sizes from its own files, read 2026-11-22
  (`verification/NOTES.md`, `CI-RUNNERS.md`): 149,397 Lean files of 15.2 million lines (175,187 modules); the build
  7 to 10 hours on 48 cores with 503 GB; the solution's export 61.6 GB (sha256 `5ea74b91...be244e`), the exporter
  peaking at 163 GB of memory; estimated about 4 hours and 150 GB for Lean's kernel, under an hour for nanoda; a
  runner is asked for 128 GiB of memory and 250 GiB of free disk. The owner's machine (39 GB, 84 GB free) can
  neither build nor export it; LeanForth could check a downloaded export only if it reads 61.6 GB as a stream
  within memory, which is the first thing to measure (on the project's 371 MB smoke-test export, then on a part);
  then to LeanForth
  and check it, translate it back to Lean and check it there, and measure the machine each needs (time and memory in
  Lean and in LeanForth). Three separate tests: the exported proof checked by the kernel (possible today for any
  Lean project that builds), the source translated and elaborated by LeanForth's front end (needs the tactics it
  uses), and the round trip back to Lean. It also informs whether the Lean to LeanForth translator is written in
  Lean or in Forth.
  Owner, 2026-12-02: a much shorter version of that proof is reported to exist (about 70,000 lines; the figure and
  its source are not yet checked); find it, and prefer it as the first proof to replicate if it holds up.
- Very large exports (owner, 2026-11-22; long term, not started): check an export far larger than memory, such as
  the 61.6 GB one above on a 39 GB machine, by reading it as a stream and keeping checked declarations in a disk
  cache managed with some intelligence (what to keep in memory, what to page out and bring back, in what order),
  instead of holding the whole environment in memory. First measure today's memory and time per declaration on a
  Mathlib-sized export (the project's 371 MB smoke test: Lean's kernel 70 s and 0.75 GB, nanoda 14 s and 0.41 GB),
  then design; the compact store and the snapshot format are the existing pieces it would build on.
- Windows 11 and macOS directly (owner, 2026-11-22; long term, not started): make sure LeanForth runs on Gforth on
  Windows 11 itself (today: Linux and WSL) and on macOS, or name another Forth system for each where Gforth does not
  serve, with the install scripts, the test suite and the pinned-Lean comparisons run there and the differences
  (paths, line ends, the job pool, memory limits) recorded.
- Parallel running and speed, from the review of 2026-11-23 ([PARALLEL_REVIEW.md](../development/PARALLEL_REVIEW.md))
  and the owner's order of the same day (none started; fitted in beside the tactic slices, lower priority, by
  complexity; not before the usage reset of 2026-11-24):
  1. `--jobs` defaults to 4 (owner: "so the rest of the computer is still ok to run"; 1 today; 4 workers are 3.5
     times faster on Init), the verdicts unchanged; the user documents give the measured curve. **Tested on
     branch `jobs-default` (2026-11-24), not reviewed, not merged.**
  2. Performance monitoring in `--resources` (owner: "the stall time monitor should be there, along with other
     performance monitoring items"): each worker's busy and waiting seconds, the driver's time, the planning time,
     the stage, feed and publish phases. **Tested on branch `jobs-default` (2026-11-24), not reviewed, not merged**:
     publishing is the driving task's busy time; the snapshot save is a phase of its own.
  3. One process for many texts (owner's question of 2026-11-23): a Forth program loads the library once (an export,
     checked, or a snapshot), then for each `.lf` file runs it, resets the front end's state and goes on, each file
     with its own verdict and exit status; the tactic tests' drivers then pass their files in one call, where today
     every file starts a process that loads and checks the library again (4.2 s a file on the 1,291-declaration
     slice; 0.43 s through a snapshot; about 0.05 s is the text itself). This is plan PD21's "library kept loaded
     between texts", and it needs the re-entrancy test extended to elaboration and tactics.
  4. Slightly lower: the kernel faster on one thread (Init: 951 s against 39 s for Lean's kernel), first the
     environment re-validated at every gate (about 15% of checking time); kernel code: verdicts and fuel counts
     identical, the full tier and every pinned-Lean comparison. The owner's target (2026-11-23): 3 to 5 times
     Lean's time at this stage, not 25; algorithms first, then, where a few hot primitives justify it, macros to
     cut call depth, better cache locality, or C or inline assembler (a native primitive in the kernel is a new
     dependency and a trust-boundary change: the owner's gate, with the Forth word kept as the reference and both
     compared). First the measurement: the sampling profiler of the 2026-11-18 scan made a kept tool
     (`make profile-check`), microseconds per declaration in the JSON report, counts and time per kernel primitive
     (term construction and its table probe, instantiation, universe substitution, the validity checks), and the
     same counts from nanoda or Lean on the same export, so each primitive's cost per call is compared, not only
     its share. Known so far: LeanForth's shares (replace passes 34%, universe substitution 22%, hash-consing 17%,
     validity checks 18.5%) have the shape of nanoda's (instantiation 34%, universe substitution 17%, hash-consing
     38%), so the gap looks like a constant cost per primitive more than one bad algorithm.
     The owner's order for it (2026-11-23), each fitted in where it can be: (a) the measurement: the profiler a
     kept tool, time per declaration, counts and time per primitive on Init with nanoda's beside them, and the
     same Init check timed on each Gforth engine (**written on branch `kernel-speed-measure`, 2026-11-25**:
     `make profile-check`, `declarationMicroseconds`, [KERNEL_SPEED.md](../development/KERNEL_SPEED.md); not
     reviewed, not merged); (b) the algorithm changes with identical verdicts: the validity
     re-checks removed (2026-11-25: slice 1 of [KERNEL_VALIDITY_CHECKS.md](../design/KERNEL_VALIDITY_CHECKS.md),
     the checked-environment stamp, plan 9.4.8z1, **done on main 297c7a56** (2026-11-25; done check
     [2026-11-25-kernel-validity-1-done.md](../development/done-checks/2026-11-25-kernel-validity-1-done.md):
     Init's check phase 952.7 s -> 779.5 s at one worker, 246.6 s at four, same verdicts; then the fused term reads of [KERNEL_TERM_READS.md](../design/KERNEL_TERM_READS.md), plan 9.4.8z3, **done on main 151f5f67** (Init 656.5 s at one worker, one run); written, tested and Forth-reviewed on branch `kernel-reads-1`, not merged; next 9.4.8z4, the review's further steps); the owner's approval as behaviour-preserving kernel refactoring is in
     OWNER_DECISIONS.md's last section), the cache with a 3.7% hit rate compared with Lean's, and instantiation and universe
     substitution skipped wherever Lean skips them (no loose variables, no universe parameters); (c) lowest: native
     primitives, for now measured only (which two or three would pay, and how much), not built.
  5. Later: a cheaper or parallel feed of the workers; the export parsed on several threads; a text's declarations
     elaborated in parallel.
- Formalized law as inputs (owner, 2026-11-23; long term, not started, nothing read yet): review
  <https://lexifina.com/blog/formalizing-all-us-case-law-in-lean> and the other formalizations of law in Lean,
  among them United States tax law and California tax law, and say which are practical to run on the owner's
  machine (10 threads, 39 GB) with LeanForth: for each, its source and license, its Lean and Mathlib versions, its
  size (files, declarations, export size), what its checks claim, and the measured or estimated time and memory of
  a LeanForth check of its export; the large-export item above sets the limit.
- Carry on to the next theorem after an error (2026-11-22, from the done check of blocks slice 1; not started): a
  file's first error ends the run today, so a wrong theorem hides the verdicts of the correct ones beside it, where
  Lean reports every theorem; the declaration-level part of "log and carry on, as Lean".
- Run the twins of Batteries and Mathlib tactics inside the built Mathlib checkout, on the tactic itself, where
  today they run on core Lean in an equivalent form (2026-11-22; not started).
- Lean-beam for connecting AI tools to LeanForth (owner, 2026-11-21; long term, not started): investigate it, and
  whether LeanForth should aim to be compatible with its interface, so tools written for Lean work with LeanForth.
- Automated proof generation (owner, 2026-11-21; long term, not started): review SMT solvers (external tools, whose
  answers the kernel must still check) and Lean's `grind` tactic (4,620 uses in Mathlib's source,
  [TACTIC_INVENTORY.md](../development/TACTIC_INVENTORY.md)).
- A faster sort for short lists (`lib/sort.fs` below its cut-over of 32; plan 9.4.8i, owner 2026-11-13): only if
  benchmarks and traces of the callers' list sizes show it is worthwhile.
- Proof development (owner, 2026-11-12; long term, after strict Lean compatibility): research note
  [PROOF_DEVELOPMENT.md](../design/PROOF_DEVELOPMENT.md), plan rows PD1–PD15, all not started; PD1, Lean's `sorry`
  reported NOT PROVED with the conditional report, is decided (ADR 0021 Amendment 1) and fits with FE1g and FE5.
- Speed: the export reader and the remaining validity checks; Physlib; `print --snapshot` (8.6.9); term memory
  (6.5.9); a second Forth system and a 32-bit host (9.4.1); no Python requirement (9.4.3).

## Where things stand, in plain words

**Mathlib checked:** 729,263 of 729,263 declarations of the pinned Mathlib export (Mathlib `v4.35.0`, commit `56a0058`, export sha256 `18448e5d...59c6`; checked-declaration coverage, not estimated effort) accepted, run on build `677800d7` (the tree tagged `svfig-prepre-alpha`) on 2026-11-20, 14:52-16:55, by itself, with `--jobs 8 --fuel 250000000 --memory-per-check 8192`: 7,358 s wall, 53,563 s user, 22.2 GB peak, exit 0, its snapshot saved (2.30 GB), `729263 declarations: 729263 accepted`, the most fuel one declaration used 225,987,861 steps of the 250,000,000 allowed (`CategoryTheory.instIsIsoIndCoimageImageComparison`) (run record `.claude/work/overnight/run-677800d7.log`, with `full-677800d7.txt` and `full-677800d7.err`, untracked). Before it, on build `d789e45f` (verdict version 9) on 2026-11-13, 02:16-04:38, with the same options: 8,504 s wall, 58,130 s user, 22.6 GB peak, exit 0; the machine was shared with other work that night (run record `.claude/work/overnight/full-d789e45f.txt`, with `run-v9.log` and `full-d789e45f.err`, untracked). Before the run of 2026-11-20 `make daily` had passed on the same tree (every pinned-Lean comparison with the Lean cache off, all of `Init`, 59,349 accepted, in parallel; `make tag-check` exit 0). The gates before the run of 2026-11-13 passed: the arena (84 bad inputs rejected, 124 good accepted, 4 good declined as expected) and all of `Init` (59,349 accepted). Earlier: the same count on build `b74a04d` (2026-11-12, 12,134 s, read by the audit [done-checks/2026-11-12-audit.md](../development/done-checks/2026-11-12-audit.md)). [Details](#full-mathlib).

**Plan row statuses (2026-11-12):** every status in [PLAN_DRAFT.md](PLAN_DRAFT.md) now uses the stage words of [DONE_CHECKER.md](../development/DONE_CHECKER.md) (`scripts/check-progress.py` checks all rows, dated or not). Earlier wording was mapped on each row's own evidence and kept in the row as `was "..."`; rows that said "done" without a done-checker report were lowered with "done check owed"; rows the [audit](../development/done-checks/2026-11-12-audit.md) ran are "works end to end".

**Current state, 2026-11-12 afternoon (main `700c4a1`, verdict version 9).**
Today LeanForth **re-checks proofs that Lean produced and exported** (NDJSON); it does
check LeanForth text only as hand-written kernel terms with no elaborator or tactics (plan 8.2.1a, c, d: works end to end (done check docs/development/done-checks/2026-11-12-lf-files.md); owner gates [parser], [bypass], [import] approved by the owner 2026-11-12; 8.2.1b, e, f and g not started). Re-checking Lean's export of all of
Mathlib gave Lean's verdict on every declaration: all **729,263 of
729,263 accepted** on build `b74a04d` (before K1 and PERF1; exit 0; one NOT PROVED,
`sorryAx` itself, as in Lean), on 8 workers with fuel 250,000,000,
`--memory-per-check 8192` and `--no-manifest`: 12,134 s
(3.37 h) wall, 92,220 CPU seconds, 29.4 GB peak, 27.1 billion fuel steps; checking
against the saved snapshot takes 425 s and 9.5 GB. The proofs were made by Lean. `Init`:
all 59,349 accepted (one NOT PROVED; `--resources --jobs 2` on this build, 532 s, 842 MB).
The **large Lean Kernel Arena tests** (std, con-leche, cslib, navier-stokes) were accepted
on `b74a04d` at fuel 250M, as the official checker does (at the default fuel cslib had 1
exhausted; in the small bundle 84/84 bad were rejected, 124/128 good accepted and 4 good
performance tests timed out at 120 s). Since that run:
the review fixes FXK and FXR, the nested passes' memo (MO), and on 2026-11-12
afternoon **K1** (plan 4.2.7d: typing aside follows Lean's infer-only mode and
rejects where it throws; this closed a soundness gap, small exports Lean rejects
had been accepted, none in Mathlib or the arena since Lean accepts all of those),
**L1/G1** (6.2.5b), and **readable mathematics** in `leanforth print` (notation
table, plan 4.4.3) with **five demos**: Lean proves each theorem and LeanForth re-checks the proof terms in
Lean's export ([DEMOS.md](../user/DEMOS.md), plan 8.6.6); the LeanForth words shown there
are the statement printed from that export, not runnable input. The Mathlib snapshot of `b74a04d`
(version 6) loads on this build only with `--snapshot-stale-ok`; a full Mathlib
run on version 9 is scheduled for the night of 2026-11-12. **Approved by the
owner on 2026-11-12:** S5/S5B, S7, IO, SN2-SN5, PF C1, SH, PF task 6, MB, R5, NS,
MO, K1, L1, G1 with their review fixes ([decisions](OWNER_DECISIONS.md)). **In
progress:** one speed and memory pass (PERF1) that keeps every verdict and fuel.
Details: [Limitations](#limitations), [Full Mathlib](#full-mathlib);
the sections below are the 2026-11-04 snapshot except where dated.

**LeanForth can now check its first declarations, experimentally.** Given
a small definition or theorem — built from universes, variables, functions,
"for all" and earlier checked declarations — it decides *accepted*,
*rejected*, *unknown*, *unsupported* or *invalid*, in the same order and for
the same reasons as Lean's kernel. On the 62 test cases of its table
(the five pinned examples plus deliberately broken or out-of-scope copies,
each checked by pinned Lean) it gives Lean's answer every time: 14
accepted, 28 rejected with Lean's kind of error, 11 unknown, 8 unsupported,
1 invalid. Its independent review found a serious defect (2026-11-03): it
*accepted* small declarations that Lean *rejects*, because it built and
compared universe levels differently from Lean. **Fixed the same day:**
LeanForth now ports Lean's own level code exactly, and all 49 universe
cases and 69 table cases give Lean's answers. The declaration check and the
checked environment it publishes into are still in their review gates.

**A design in progress, to be completed and compatible later (owner,
2026-11-04).** Everything LeanForth cannot do or does differently from Lean
today is a *temporary* gap in a design that is being built step by step
towards 100% Lean 4.35.0 compatibility, not a permanent difference. Each gap
below names the plan task that closes it. Where LeanForth is cautious today,
it refuses or says *unknown* and never accepts something Lean rejects. The
owner's rule: with no options, LeanForth's verdicts are Lean's; anything
stricter or different is an opt-in flag.

**Milestones since the 2026-11-03 evening snapshot.**

1. **The checker can be fed a real library.** Its working memory is no
   longer a fixed 64 entries: the stores live on the computer's heap and
   grow. All of Lean's `Init` library (59,349 declarations) is staged,
   handed to the checker in file order and checked, end to end.
2. **First data types.** LeanForth now checks a non-recursive data type
   (plan task 5.2.1a) as Lean's `add_inductive` does: it builds the
   recursor and its rules itself and compares them with the file's. With it,
   `Init` end to end gives **184 data types and 1,014 definitions and
   theorems accepted, and 0 wrongly rejected or invalid** (of 551 data-type
   blocks in scope, 90 are *unknown* and 277 *unsupported*, each waiting for
   unfolding, recursive types, literals or structures;
   [ADR 0015](../adr/0015-inductive-types.md)). This replaces the 37
   accepted declarations of the last snapshot.
3. **Init's feed and check are much faster** (agent KC's measurements):
   feed 96 s to 12 s, check 63 s to 9 s, with identical verdicts.
4. **Readable proofs.** `bin/leanforth print` prints a numbered proof
   outline from the derivation log of an accepted declaration (gate D5,
   approved).
5. **Free variables** (plan task 4.2.2a): inference enters binders one at a
   time as Lean does, the first step of unfolding (approved).
6. **Universe lists without a fixed limit** (plan 6.2.0 part a): universe
   arguments, parameters and the level context grow with memory; 100, 300 and
   1,000 universe parameters agree with pinned Lean (24 rows). Depth limits
   (part b) were finished the same day (milestone 9 below).
7. **Program words, run records and IR 0.2 approved** (see the gates
   table): IR 0.2's design and, on 2026-11-04, its [parser] implementation.
8. **A test-suite crash found and fixed.** Both the WSL crash and the Claude
   Code crash of 2026-11-04 were one bug: the new test wrapper
   `scripts/gforth-strict.sh` called itself, a fork bomb of about a thousand
   copies that exhausted 39 GB of memory and 16 GB of swap. Fixed in
   `e6a0a74` with self-reference and depth guards; no work was lost (the
   uncommitted work of the agents was saved as WIP commits).

**Milestones of 2026-11-04, late** (merged since `6266f70`; each gap named
is temporary and has its closing task):

9. **The checker on the large store, with no depth limit: approved**
   ([kernel], owner, plan 6.2.0 parts a and b, state **done**). Every pass
   keeps its pending work on explicit growable stacks in the heap, so no term
   is too deep: 2,000- and 10,000-deep chains agree with pinned Lean on every
   row. Independent re-review: nothing blocking. Temporary gaps: time grows
   with the square of a term's depth (plan 6.5.5, not started) and a few
   fixed capacities remain (6.2.0, 6.2.2, 6.2.4). **Resource refusals are not
   verdicts** (owner, rule BL-9): Lean's own depth and time-out refusals, like
   LeanForth's fuel (*exhausted*) and memory (*full*), say "ran out of a
   resource", never "wrong"; LeanForth does not copy Lean's counters.
10. **Recursive data types** (plan 5.2.1b, `Nat`, `List`, reflexive types;
    state **in progress**: merged, **gate not passed**). The inductive table
    has 198 cases against pinned Lean; tasks 5.2.1a-b give Lean's verdict on
    133 of 140 rows, 7 pending on unfolding. On `Init`, 261 of 604 data-type
    blocks are accepted (was 184), none rejected. Its independent review
    found **two wrong acceptances on hand-made files** (declarations Lean
    rejects); they are being fixed, and the owner's gate is asked only after
    a clean re-review. Until then nothing it accepts is trusted.
11. **Unfolding, first half** (plan 4.2.2b-c, state **in progress**: merged,
    gate review running). Lean's `whnf`, unfolding of definitions and
    theorems, and the quick check for definitional equality are built; 44 of
    50 comparison rows are decided and none contradicts Lean. 11% fewer steps
    on the trial workload. (Status on main at 408839a, 2026-11-10: the full
    lazy strategy, eta, proof irrelevance and `let` are merged, gate review
    owed; see "Status words" under Limitations.)
12. **IR 0.2 and the first SHA-2 words proved by Lean** ([parser] implementation
    approved). Lean proves `sha-rotr`, `sha-ch`, `sha-maj` and `sha-big-sigma0`
    equal FIPS 180-4's ROTR, Ch, Maj and Σ0 for every 32-bit input (4 of
    SHA-256's 8 helper functions; SHA-256 itself is not proved, and
    `src/lib/sha256.fs`, tested against the standard vectors, does not load
    these words). Still to
    do: `sha-shr`, Σ1, σ0, σ1.
13. **The command line.** `leanforth check` works on whole libraries: it
    stages the export and feeds the checker like the `Init` run, with
    `--resources` (time per phase, peak memory, fuel, the ten costliest
    declarations) and `--json` (report schema `check-report-0.1`; its
    [format] gate **approved** 2026-11-04). Owner choices: a declaration that is
    NOT PROVED (it uses an axiom outside the three standard ones) exits **0 as
    Lean does**; `--strict-axioms` makes it exit 6; the default engine is
    Gforth's checking one and `--fast` selects the quicker one. Neither flag
    is implemented yet (state **in progress**, plan 3.4, 5.3.1). Names are
    escaped (`«»`, as Lean does) so a crafted name can never forge another
    line. Figures for `Init` are under "Check Lean's whole `Init` library"
    below.
14. **`leanforth print` on whole libraries,** and the statement in **three
    forms**: Lean's notation, mathematics (LaTeX; `--latex`) and LeanForth
    words, which the authoring words read back to the identical term. Plan
    8.6.1 and 8.6.2 are **done**, and so is the print part of 3.4.1. A new
    page explains one symbol in three places (Forth's `+`, its model, Lean's
    `+`). Not started: 8.6.3 (a whole export written as one `.lf` file).
15. **Native LeanForth checking: design accepted** (ADR 0017 Amendment 1,
    owner's answers recorded). Forth's own interpreter runs theorem text from
    a file, at the prompt or inline between `lf[` and `]lf` (values passed in
    with `param:`); a library such as `Init` is one vocabulary looked up by
    hash index; the owner's concern about letter case is answered by an
    exact rule per layer, tested on `Init`'s 31 case pairs on both Gforths.
    Plan 8.2.1 is split into steps 8.2.1a-g: 8.2.1a, c and d works end to end (done check docs/development/done-checks/2026-11-12-lf-files.md); owner gates [parser], [bypass], [import] approved by the owner 2026-11-12; 8.2.1b, e, f and g are not started.

**The checker on the large store was held in the morning and approved in the
evening of 2026-11-04.** The owner had asked whether the fixed limits of 64
are needed (Lean has none; Mathlib uses up to 30 universe parameters and
terms nest to depth 1,221); the gate was asked again once plan 6.2.0 made them
dynamic.

**What it cannot do yet (all temporary).** It cannot decide anything that
needs the rest of unfolding (phase 4, tasks 4.2.2d-e), an indexed data type
(5.2.1c), mutual or nested blocks (5.2.5), a structure (5.2.2) or a number
literal (5.2.3) — which is nearly all of real Lean code and all of Mathlib.
`bin/leanforth check` now handles any size of export; the first big-library
run is below.

**What you can do with Mathlib today** (the owner asked):

| You can | You cannot yet |
| --- | --- |
| Read and validate the whole Mathlib export in Forth: all 110,895,826 records (6.3 GB) in about 1 min 49 s with `gforth-fast`, in 17 MB of memory; every record's shape and every reference to an earlier record is checked, and the result equals the independent Python reader's field for field | Keep what was read: the checker's stores grow (`Init` fits; `bin/leanforth check` takes any size), but Mathlib has not been fed to them |
| Check Lean's whole `Init` library end to end from the command line (`leanforth check --resources init.ndjson`: staged, fed in file order, checked). **Latest figures, from commit `9df4fa3` (2026-11-04, before recursive types merged; [COMMAND_LINE.md](../user/COMMAND_LINE.md#a-whole-library-leans-init)):** 59,349 declarations: 1,618 accepted, 0 rejected, 3,748 unknown, 53,800 unsupported, 179 exhausted (out of fuel), 4 full (more than 16 dependencies, plan 6.2.0); total 258 s with `gforth-fast` (stage 19 s, feed 19 s, check 220 s), peak 1,218 MB; the default checking engine takes about two and a half times as long. **After recursive types (`13b9a65`, probe in ADR 0015):** 261 of 604 data-type blocks accepted (was 184) and 1,609 other declarations (was 1,015), none rejected. The command-line page has not been re-run on `13b9a65` or later; that run is still to do | Check a real Lean theorem such as `n + 0 = n`, which needs structures, literals and the rest of unfolding (see the milestones) |
| Print a numbered, readable proof outline of an accepted declaration with `bin/leanforth print`, on any size of export (`Init` theorems too), with the statement in three forms: Lean, mathematics in LaTeX (`--latex`) and LeanForth words | Print proofs that need unfolding or data-type steps not yet built |
| Count every kind of record and declaration (184,355 definitions, 517,916 theorems, 7,046 inductive types, …) | *(Since the importer stage was approved on 2026-11-03:)* stage all of Mathlib into the compact store and find every one of its 729,263 declarations by name. You still cannot print a Mathlib theorem or check it; for `Init` the checker answers as in the paragraph above |
| In a measurement prototype (not the product): load all of Mathlib into the compact store design (2.94 GB, 4.16 GB peak), look up all 729,263 names (0.69 s), walk every declaration, and re-emit every record from memory equal to the reader's dump, line for line | *(Since 2026-11-03, plan task 3.2.4:)* re-export `Init`, `Std` and all of Mathlib byte for byte in Lean's own NDJSON format — the copies' SHA-256 equal the originals', and reading them back gives the same records ([measurements](../development/measurements/reexport-2026-11-03/README.md); Mathlib in 5 min 29 s, 20 MB) |

**What "the contents" of an imported library are** (the stored data, not
just the 16-byte node links of [ADR 0016](../adr/0016-compact-store.md)):
every *name* (4.24 million, such as `Nat.add_comm`) is a 16-byte record
pointing at its text in a byte pool, stored once; every *universe level*
and list of universe arguments; every *expression* node (106 million: a
kind, two links and an extra field, such as which variable or which
constant); *number and string literals* in a byte pool; and every
*declaration* (729,263) as a 32-byte record: its kind (definition, theorem,
inductive type, constructor, recursor, …), name, universe parameters, type,
value or proof, unfolding hint, recursor rules and inductive-type data.
That layout is accepted (ADR 0016) and measured on all of Mathlib, but only
the 32-bit access words exist in `src/`; building it is plan tasks
6.2.0–6.2.3.

### Review gates

| Part | Gate | State |
| --- | --- | --- |
| Rejection rules in comparison and inference (plan 2.2.1) | [kernel] | **approved** 2026-11-03 |
| NDJSON reader (Lean export files) | [import] | **approved** 2026-11-03, with a checksum manifest to add |
| Importer stage (staging into the compact store; ADR 0016 C9 steps 1, 2, 5) | [import] | **approved** 2026-11-03 (late night); independent re-review clean, minor limits documented. **The importer stage gate is passed.** |
| Heap stores and the stage feed; the checker on the large store (ADR 0016 C9 step 3 in part; plan 1.1.5, 3.2.2) | [kernel] | **approved** 2026-11-04 (owner), after the fixed limits became dynamic: plan 6.2.0 part (a) universe lists and part (b) no depth limit (agent KC, `215a406`); re-review rvKC REVIEW-B nothing blocking ([decisions](OWNER_DECISIONS.md#checker-on-the-large-store-approved-resource-settings-2026-11-04-late)) |
| Data types, ADR 0015 (inductive types) | design | **accepted as a design** 2026-11-03; each implementation task has its own gate |
| Recursive data types (plan 5.2.1b; agent N1, `13b9a65`) | [kernel], [import] | **approved** 2026-11-04 (owner), after review rvN1 found two wrong acceptances on hand-made files, both fixed, and a second round found none; mutual blocks (5.2.5a) with it |
| Unfolding: `whnf`, delta, the quick equality check (plan 4.2.2b-c; agent U4, `998b89d`) | [kernel] | **approved** 2026-11-11 (owner) with the full lazy strategy (4.2.2d), after review rvCONV's two blocking findings were fixed (FX1) |
| Report format `check-report-0.1` (`--json`, schema `schemas/check-report-0.1.schema.json`; plan 3.4.3) | [format] | **approved** 2026-11-04 (owner); review fixes merged (`dd38dee`: inconsistent exit-0 reports refused, `--fuel` bounded, a run that stops is never ok); `--strict-axioms` and `--fast` merged (`84725e6`) |
| Report format `check-report-0.2` and run records `run-record-0.2` (the *skipped* verdict of unsafe and partial declarations, plan 5.2.7; schemas `schemas/check-report-0.2.schema.json`, `schemas/run-record-0.2.schema.json`; the 0.1 files kept unchanged, and reports without *skipped* still validate under 0.1) | [format] | **approved** 2026-11-11 (owner; review rvUNNI M2 recommended a version bump over changing 0.1 in place; agent FX8) |
| Report formats `check-report-0.4` (final runs) and `check-report-0.5` (snapshot runs), run records `run-record-0.3`: 0.2, 0.3 and 0.2 without the member `label` (schemas `schemas/check-report-0.4.schema.json`, `schemas/check-report-0.5.schema.json`, `schemas/run-record-0.3.schema.json`; the earlier files kept unchanged, and every new report and record with the label put back validates under them) | [format] | **decided** 2026-11-12 (owner: results carry no label; agent PA made new versions, as rvUNNI M2 did) |
| Approval round of 2026-11-11 ([OWNER_DECISIONS.md](OWNER_DECISIONS.md#approval-round-of-2026-11-11)): unfolding and the lazy strategy, `let`, eta, proof irrelevance, structures and projections, K-like recursors, literals, axioms with allowlist v1, opaque declarations and quotients, nested inductive types, unsafe and partial declarations skipped; result caches, compact-store steps S0-S4 and S6, the fuel model of ADR 0014 Amendments 3-5; importer numbering, `--any-lean-version`, Lean's JSON spellings, `print --lf` numeric name parts, print hooks | [kernel], [import], [format] | **approved** 2026-11-11 (owner), each after Lean-compared tests and an independent review with its blocking findings fixed; the export header stays strict by default, and Lean's official export checker is the referee for hand-made export files. Not yet asked (review done or running, approval owed): compact-store S5 and S5B, S7, IO, snapshots SN2-SN5, PF C1 and the 100,000,000 default fuel (ADR 0014 Amendment 6), SH |
| Native and inline LeanForth, ADR 0017 Amendment 1 (plan 8.2.1) | design | **accepted** 2026-11-04 with the owner's answers (OQ-1 revised, `lf[ ]lf` with `param:`, libraries as vocabularies, case rules); each step 8.2.1a-g has its own gate ([parser], [bypass]; 8.2.1g [kernel]) |
| Printer review fixes (names escaped in every form, growable lines; plan 8.6.2) | untrusted presentation | merged `bba87db` after independent review; no owner gate |
| Non-recursive data types (plan 5.2.1a) | [kernel], [import] | **approved** 2026-11-04 after three review rounds, the last clean. **Condition (owner):** its temporary differences from Lean close to 100% compatibility, any stricter behaviour only behind an opt-in flag: (1) a file using `T.rec` without declaring it gets LeanForth's own generated recursor, as in Lean; (2) a block rejected at the final comparison (B3) keeps its type and constructors usable afterwards, as in Lean's environment; (3) the guard on unit-like structures closes with task 5.2.2. **Condition met** 2026-11-04 after rounds 4–6: (1) and (2) done, an empty block now rejected as in Lean; every remaining gap temporary with its task ([decisions](OWNER_DECISIONS.md#data-types-first-step-condition-met-2026-11-04-late)) |
| Free variables and the local context (plan 4.2.2a) | [kernel] | **approved** 2026-11-04 after two review rounds; accepted cost: checking is 10-25% slower until the loose-variable range of ADR 0014 Q12 is built |
| Derivation log and proof outlines, `leanforth print` (plan 2.4.1, 2.4.4; ADR 0013) | gate D5 | **approved** 2026-11-04 after three review rounds; accepted memory: about 218 KB per context while the log is on, under 1 KB off |
| Run-record reading change: both passes and the recorded SHA-256 must agree, with or without the manifest (`src/import/checker-input.fs`) | [import] | **approved** 2026-11-04 after four review rounds, the last clean |
| IR 0.2 design (ADR 0019 Amendment 1: redefinition with Forth's early binding, output words as effects, SHA-2 additions `LSHIFT`, `-rot`, number prefixes, 32-bit literals) | [parser] design | **approved** 2026-11-04 as a design; **implemented** 2026-11-04 (agent IR3, merged `cc3afaf`; independent review rvIR3: nothing blocking, its low findings fixed); the [parser] implementation gate **approved** 2026-11-04 (owner); receipt schema 0.3 comes to the [format] gate with the first receipt that needs it |
| Design records ADR 0010, 0013, 0015, 0016, 0017, 0018 | design | **accepted** (0017 on 2026-11-02; the rest 2026-11-03; 0015 as a design, with a gate per task) |
| Checked environment v0 (2.2.2) | [kernel] | **approved** 2026-11-03 |
| Declaration check (2.2.3) and the level fix | [kernel], [bypass] | **approved** 2026-11-03 |
| Program reader (Forth to program IR, 2.5.3) | [parser] | replaced by the owner's two-mode design (ADR 0019, accepted in direction). The two-mode program words (verify mode emits the program IR, run mode executes as plain Forth; the portable mode shift is primary and the alias vocabulary is kept beside it; 287 inputs after the review fixes) are **approved** 2026-11-04 after three review rounds, with stated limits (source-to-IR is tested, not proved; a standard word redefined before the words load is not noticed). Next, IR 0.2 (row below) Today's text reader stays as a cross-check, then retires |
| LeanForth syntax words (8.1.2) | [parser] | **approved** 2026-11-03, after two clean review rounds (term-for-term equal to Lean on 67 declarations) |
| Program receipt schema 0.2 (2.5.1) | [format] | **approved** 2026-11-03 (schema pinned by hash; any change is a new version) |
| Program receipt schema 0.3 (5.5.1) | [format] | **decided by the owner** 2026-11-12: 0.2 without the result label (`check.label`), as check reports 0.4/0.5 and run records 0.3; 0.2 stays readable. Receipts for IR 0.2 programs take 0.4 |
| Run-record format 0.1 (environment identity, manifest-enforced field tied to the bytes read, both import passes compared, blank-looking names refused) | [format] | **approved** 2026-11-04 after three independent review rounds (`docs/programming/RUN_RECORDS.md`) |
| Axiom policy and defaults (owner, 2026-11-03) | policy | decided: `sorryAx` and any axiom outside the three standard ones get Lean's verdict, labelled **NOT PROVED** (the flag `--standard-axioms-only` refuses them); with no flags LeanForth is always Lean. **Exit status (owner, 2026-11-04 late): 0 like Lean by default, 6 with `--strict-axioms`.** The label and the exit status are not implemented in full yet (plan 5.3.1); the owner asked on 2026-11-04 to consider changing the rule (plan 5.3.3, options to be brought in plain words) |
| Big-number library (`lib/bignum.fs`, for literals) | [forth-review] | review found one serious memory bug in printing; fixed and merged 2026-11-03 (`ed4dab7`, merge `4c714f5`); **approved** 2026-11-11 (owner) with literals (plan 5.2.3) |

### Test tooling (2026-11-03)

- `make mutants`: deliberate bugs kept in `tests/mutants/faults.toml`
  (424 entries at this snapshot; 134 at the last one), each planted in a
  temporary copy and run against the test meant to catch it. The caught,
  equivalent and known-gap counts were not re-run for this snapshot; at the
  last one, 123 of 134 were caught, 1 made no difference and 10 were known
  test gaps. `make check` fails if an entry no longer matches the code.
- `make coverage`: 96.6% of the 12,093 code blocks of `src/` run during
  `make test` (lowest: printing 93.4%, authoring 94.4%). Running code is
  not the same as checking it; that is what the planted faults measure.
- The failure-path suite (2.2.4, 1.4.6) — see milestone 1 below.
- **Strict Gforth wrapper (agent TS, 2026-11-04).** `scripts/gforth-strict.sh`
  makes a test that reports an error never pass, even when Gforth exits 0
  (merge `8ca3f77`). Its first version called itself and caused the crashes
  described above; the guards of `e6a0a74`, a bound on every FIFO reader and
  `gforth-fast` run through the wrapper followed. CI gives the `Init`
  staging test 1,500 s (`6266f70`).
- **Fast checks (agent TT, merged 2026-11-03; no owner gate, test tooling).**
  `make` now runs 8 jobs at a time by default (`JOBS=1` runs one at a time),
  and pinned Lean's deterministic verdicts are replayed from a shared cache
  (`scripts/lean-cache.py`) when every input of a call is unchanged. CI runs
  without the cache (`LEAN_CACHE=0`), so its pass is the record. `make
  test-changed` and `make check-changed` run only the targets that use files
  changed since `main`. Timings in the
  [testing strategy](../development/TESTING_STRATEGY.md): `make test` 7.9-8.5 s
  (36 s one at a time); `make check` 345 s before, now 43 s with a filled
  cache, 69 s with an empty one and 75 s without the cache (what CI runs).

### Next major milestones

Each milestone ends with something you can see, and with its gates passed.
The order follows the plan's phases ([plan](PLAN_DRAFT.md#3-the-plan-on-one-page));
sizes are relative and dates are not estimated.

1. **First checked declaration (finish phase 2).** Close the four open
   gates above (environment, declaration check, program reader, syntax);
   add Lean's rejection of a "for all" whose body is not a type (ADR 0011
   amendment, owner rule "identical to Lean"; **done 2026-11-03**, rule S4); the failure-path suite
   (2.2.4, **done 2026-11-03**: 4,493 runs with each allocation refused
   or thrown in turn and fuel swept from zero; nothing failing is ever
   accepted, published or printed as accepted); replay (2.2.5: a run record with the input's
   SHA-256 and byte-identical verdicts on replay); and the first readable
   proof of `composition` from the derivation log (ADR 0013, plan
   2.4.1 and 2.4.4). *You will see:* the five pinned examples print
   *accepted; axioms: none*,
   every broken copy prints *rejected* or *unsupported*, and
   `composition` prints as a short readable proof.
2. **Lean files in, a command-line tool out — release 0.1 (phase 3).**
   Stage the reader's records into stores built on the compact design
   (ADR 0016; plan 1.1.5, 3.2.1, 3.3.1, 6.2.0; staging is approved, and
   the checker's stores now grow, and the owner holds the [kernel] gate for
   the checker on the large store until the fixed limits of 64 are dynamic;
   6.2.0 is in progress, brought forward by the owner: universe parameter and
   argument lists and the level context have no fixed limit since
   2026-11-04, checked against Lean with 100, 300 and 1,000 parameters,
   and, part (b), terms and levels no fixed depth: every pass keeps its
   pending work on explicit stacks in the heap, checked against Lean with
   lambda, application and successor chains 2,000 and 10,000 deep, all
   agreeing (the local context, too, is limited only by the heap); the
   work grows with the square of the depth, a temporary gap (6.5.5), and
   the trial workload runs about 9% slower); feed
   declarations to the checker in file order (3.2.2; works for `Init`
   today, **approved** 2026-11-04 late); re-export byte for byte and compare with
   Lean's file (3.2.4, **done 2026-11-03**); the checksum manifest checked by default and an
   upgrade test for new Lean and Mathlib versions (owner, 2026-11-03);
   `leanforth check FILE.ndjson` and exit codes (3.4; `leanforth print`,
   readable proof outlines from the command line, merged and **approved** by
   the owner 2026-11-04, gate D5); the JSON API v0 for AI tools with schemas and golden examples
   (3.5); LeanForth text checked by the same checker (8.2.1a, c, d). *You will see:* one
   command checks a Lean export with only Forth installed. Today
   `bin/leanforth check` takes whole libraries (`Init` in about four
   minutes with `--fast`'s engine, `gforth-fast`); its report format
   (`--json`) awaits its [format] gate, and `--strict-axioms` and `--fast`
   are to come.
3. **Definitions that compute (phase 4).** Unfolding with Lean's
   reducibility hints and lazy strategy, universe-level normalisation,
   eta, proof irrelevance, `let`, and the caches — the part where Lean's
   kernel spends most of its time (substitution about 40%, allocation and
   reference counting 21–23%, hash tables 21–25%;
   [profile](../development/measurements/lean-kernel-profile-2026-11-02/README.md)),
   so it is designed against the speed goal. *You will see:* the
   *unknown* answers of the table turn into Lean's answers, with the rate
   measured.
4. **Data types and the first real Lean code — release 0.2 (phase 5).**
   Inductive types, recursors, structures and projections, number and
   string literals (the big-number library is ready), quotients, the axiom
   allowlist (`propext`, `Classical.choice`, `Quot.sound`; the owner's
   rule: other axioms such as `sorryAx` get Lean's verdict labelled NOT
   PROVED, and `--standard-axioms-only` refuses them; the owner asked on
   2026-11-04 to consider changing this rule, plan 5.3.3). ADR 0015 is
   accepted as a design and its first step, task 5.2.1a (non-recursive
   inductive blocks), is **done and approved** (2026-11-04), ahead of phase
   4, with the owner's condition that its temporary differences close to
   100% Lean. **The first real Lean theorem, `n + 0 = n`** (`Nat.add_zero`),
   needs: 5.2.1b recursive types (`Nat`; merged, its gate not passed), 5.2.2
   structures and projections, 5.2.3 number literals, and from phase 4 the
   unfolding steps 4.2.2b-e (free variables, 4.2.2a, are done; b-c are merged
   and in gate review). *You will
   see:* `n + 0 = n` and `0 + n = n` (by induction) checked from real Lean
   output with every declaration they depend on, printed readably; and on
   the program track, the first program fact (the clamp contract) checked
   by LeanForth itself rather than by Lean.
5. **Scale to all of Mathlib (phase 6),** in stages with a denominator
   each: all of `Init`, then `Std`, a Mathlib slice chosen with the owner,
   then all 729,263 Mathlib declarations (plan 6.1.6, owner 2026-11-03:
   soon also a few small Lean libraries and the largest one); a corpus comparison with Lean's
   verdict for every declaration, plus mutated copies that must be
   rejected, and Lean's own test suites run through NDJSON exports (plan
   6.4.2, owner 2026-11-04); a resource report of fuel, memory and CPU for
   every check (6.5.2) and a study of how large proofs are split (6.5.3); zero false acceptances; measured time and memory against
   Lean's one-thread time. A first measured point exists: `Init` is staged,
   fed and checked (see the plain-words section), with 184 data types and
   1,014 definitions and theorems accepted and none wrongly rejected.
6. **Parallel checking (phase 7).** The groundwork exists (contexts, worker
   pool, single publisher); `--jobs 12` must give exactly the `--jobs 1`
   verdicts, faster; the worker count becomes a setting that defaults to the
   core count and is measured beyond it (plan 6.5.4, owner 2026-11-04). Later, investigate GPU offloading of untrusted bulk
   work (owner, 2026-11-03), never in the trusted kernel.
7. **Writing proofs and programs in LeanForth (phase 8)** — started: the
   syntax words exist; next come elaboration helpers and tactics (all
   untrusted, every result re-checked), `leanforth verify` for Forth words
   with contracts, and LaTeX as a second printer mode.
8. **Validation, outside audit, release 1.0 (phase 9):** reproduce
   published Lean results, an outside Lean-expert audit, the upgrade
   procedure, and a second Forth host.

**The program track runs beside these, without delaying them** (owner,
2026-11-03). *Plainly, as of 2026-11-12: LeanForth has not proved or checked any program proof. The program proofs that exist (the clamp contract, four SHA helper words) were proved and checked by Lean only; `src/lib/sha256.fs` is tested against the standard vectors, not proved; plan 5.5.1 (LeanForth re-checks Lean's program proofs) is in progress and `leanforth verify` (8.4.1) is not started.* Its flagship target is LeanForth's own SHA-256: a Lean
specification of FIPS 180-4 checked against the NIST vectors first, then
proofs that the Forth words compute it — the helper functions, the loops
of the block compression, then padding and buffers — as the program IR
gains loops and memory, and finally checked by LeanForth itself
([plan](PLAN_DRAFT.md#program-track-goal-most-of-forth-2012-core-owner-2026-11-02)).
Before that: contracts for the five other example words (done 2026-11-03) and
the owner's [parser] and [format] decisions on the program reader and
receipts (both **approved** 2026-11-04). IR 0.2 (redefinition, output
words and the SHA-2 additions) is **implemented and approved** (2026-11-04,
[parser] implementation gate), and stage SHA-2 has **started**: the helper
words `sha-rotr`, `sha-ch`, `sha-maj` and `sha-big-sigma0`, as plain Forth
program words (`src/program/sha-words.fs`), are proved in Lean equal to
FIPS 180-4's ROTR, Ch, Maj and Σ0 for every 32-bit input on cells of at
least 33 bits; `sha-shr`, Σ1, σ0 and σ1 remain, and `src/lib/sha256.fs`
does not run these words yet.

**When will all of Mathlib be checked?** Not soon, and no date is
estimated: milestones 2–5 must all be built, and milestone 4 alone covers
the features (data types, recursors, literals, structures, quotients) that
nearly every Mathlib declaration uses. Reading Mathlib is done; storing it
is designed and measured; checking it is the work of phases 3–6. Each
stage will report an exact count of checked declarations out of 729,263.

## Subtask status

Each count refers to the numbered acceptance tasks in the
[development roadmap](DEVELOPMENT_ROADMAP.md), not a percentage of effort.
**Done** means every stated acceptance criterion and review gate is met;
**in progress** means evidence exists but the criterion is incomplete;
**not started** means no qualifying implementation or evidence has been
identified. Counts are conservative assessments, not schedules. A Lean
reference model is a mathematical model checked by Lean; it is not yet a
LeanForth proof or proof that the real Forth runtime follows the model.

| Milestone | Done | In progress | Not started |
| --- | ---: | ---: | ---: |
| T1 foundation | 1 | 3 | 0 |
| T2 terms, names, levels | 0 | 4 | 0 |
| T3 scope and substitution | 0 | 3 | 0 |
| T4 equality | 1 | 2 | 0 |
| T5 checker | 1 | 2 | 1 |
| T6 NDJSON | 0 | 3 | 1 |
| T7 Lean corpus | 0 | 3 | 1 |
| T8 declarations | 0 | 2 | 2 |
| T9 full Mathlib | 0 | 3 | 2 |
| T10 native authoring | 0 | 1 | 3 |
| **Theorem track, 39 tasks** | **3** | **25** | **11** |
| P1 contracts | 0 | 3 | 0 |
| P2 Forth examples | 0 | 3 | 0 |
| P3 execution model | 2 | 1 | 0 |
| P4 model/runtime comparisons | 0 | 3 | 0 |
| P5 shared kernel | 0 | 1 | 2 |
| P6 program representation | 0 | 3 | 0 |
| P7 verification conditions | 0 | 2 | 1 |
| P8 user verifier | 0 | 0 | 3 |
| P9 execution and compilation | 0 | 1 | 3 |
| P10 larger programs | 0 | 0 | 4 |
| **Program track, 32 tasks** | **2** | **17** | **13** |

The high number of in-progress tasks reflects broad acceptance criteria, not
completion of their component work. Split tasks further when an individual
change can be reviewed and accepted independently; do not mark a broad task
done because a test fixture or untrusted diagnostic works.

**Status changes since the 2026-11-02 snapshot.** No acceptance task
changed state: the work of 2026-11-03 completed parts *inside* tasks
already in progress (T5.2–T5.3 the checker, T6.1–T6.2 the reader, T10.1
the syntax words), and none of them is done until its gate passes. The
2026-11-02 snapshot's five *done* tasks stand (T1.3, T4.1, T5.1, P3.1,
P3.2). Changes of state within the tasks:

| Task | Change | Evidence |
| --- | --- | --- |
| T5.3 checker | rejection rules approved; declaration check merged | owner's [kernel] approval of plan 2.2.1; the declaration check gives Lean's answer on all 69 table rows, 22 binder-domain rows (three capacity failures of the 64-node store, none accepted) and 49 universe rows, after the level fix of 2026-11-03 |
| T6.1 export pinned and tested | reader approved | owner's [import] approval; remaining: detection of a file cut off between lines (the checksum manifest) |
| T10.1 Forth words that build terms | syntax words merged | 15 example files and 50 printer cases round-trip; 42 `#print` lines from 14 fixtures equal pinned Lean's; `leanforth check FILE.lf` hands the terms to the checker (8.2.1a, c, d: works end to end, done check docs/development/done-checks/2026-11-12-lf-files.md) |
| T9.4 Mathlib time and memory | storage design accepted | ADR 0016: 2.94 GB stored, 4.16 GB peak, measured |
| T5.3 / T6 feeding the checker | `Init` fed end to end (plan 3.2.2, 1.1.5, in part) | 59,349 declarations fed; at the 2026-11-03 snapshot 37 accepted, 0 rejected, 59,025 unsupported at 100,000 fuel ([ADR 0016, step 3](../adr/0016-compact-store.md)); since task 5.2.1a, 184 data types and 1,014 definitions and theorems accepted, 0 rejected or invalid ([ADR 0015](../adr/0015-inductive-types.md)); reviews done, [kernel] gate held until the limits are dynamic |
| P6 program reader | two-mode program words approved [parser] 2026-11-04 | 273 inputs agree with the old reader, 4 intended differences, 287 after the review fixes ([program IR](../programming/PROGRAM_IR.md)); IR 0.2 implemented 2026-11-04, [parser] implementation gate pending |
| Plan tasks 5.2.1a, 4.2.2a, 2.4.1, 2.4.4 | merged and approved 2026-11-04 | see the gates table; the roadmap tasks they belong to (T5.3, T6, T10) stay in progress |
| Plan 6.2.0 parts (a), (b) | no fixed limit on universe lists or depth; **approved** 2026-11-04 late | 100, 300 and 1,000 universe parameters agree with pinned Lean (24 rows); 2,000- and 10,000-deep chains agree on every row |
| T5.3 checker, T6 | recursive types (5.2.1b) and the first half of unfolding (4.2.2b-c) merged, gates not passed | inductive table 198 cases; 133 of 140 rows of 5.2.1a-b give Lean's verdict; `Init`: 261 of 604 blocks accepted; 44 of 50 equality rows decided, none contradicts Lean |
| P6 program reader, P7 | IR 0.2 implemented and approved; first SHA-2 words proved by Lean | Lean proves ROTR, Ch, Maj, Σ0 for all 32-bit inputs; `sha-shr`, Σ1, σ0, σ1 remain |
| T6 / CLI | `leanforth check` and `print` work on whole libraries | `Init`: 1,618 accepted, 0 rejected of 59,349 (command-line page, `9df4fa3`) |

**Plan tasks by state (2026-11-04).** IDs are those of
[PLAN_DRAFT.md](PLAN_DRAFT.md); every row of the first table is merged. The
roadmap counts above are unchanged: they count the roadmap's acceptance
tasks, not the plan's.

| Plan task | State |
| --- | --- |
| 2.4.1 derivation log, 2.4.4 proof-outline printer, `leanforth print` (agent RB) | **done, approved** (gate D5) |
| 4.2.2a free variables and local context (agent D2A) | **done, approved** [kernel] |
| 5.2.1a non-recursive inductive blocks (agent I21) | **done, approved** [kernel][import]; the owner's 100%-Lean condition **met** 2026-11-04 (review rvI21 rounds 4–6): 94 Lean-checked rows, 88 with Lean's verdict, 6 pending on 5.2.1b and 4.2.2 |
| 6.2.0 parts (a) and (b) no fixed limit on universe lists or depth (agent KC) | **done, approved** [kernel] 2026-11-04 late (2 of 2 parts); the rest of 6.2.0 is part (c), next row |
| 6.2.0 part (c) the other fixed capacities: a check's dependencies, the dependency pool, a block's constructors, the signature index (agent KC) | **done on the branch**, review pending [kernel]; Lean's verdict at 41 and 1,001 dependencies, a pool of 66,066 and 600 constructors; on `Init` 0 *full* (31 before) |
| `leanforth check` on whole libraries and `--resources` (plan 3.4.1; the command-line part of 6.5.2; agent CLI2) | **done, merged**; report format at the [format] gate |
| 8.6.1 LaTeX printer mode, 8.6.2 statement in three forms; print part of 3.4.1 (agent PR) | **done** (untrusted presentation) |
| Program words (ADR 0019), run-record format 0.1, import-read change, IR 0.2 design and implementation | **approved** 2026-11-04 (see the gates table) |

| Plan task | State |
| --- | --- |
| 5.2.1b recursive types (agent N1) | **in progress**: merged, two wrong acceptances found by review being fixed; gate not passed |
| 4.2.2b-c `whnf`, delta, quick equality check (agent U4) | **in progress**: merged, gate review running (2 of 4 steps b-e merged) |
| 4.2.2d the full lazy strategy (agent U4); 4.2.4 function eta and 4.2.5 proof irrelevance (agent PE, 2026-11-05); 4.2.3 `let` (agent LT, 2026-11-05); K-like recursor reduction, part of 5.2.1c (agent KL, 2026-11-05); structure eta and unit-like types, part of 5.2.2 (agent SE, 2026-11-05); axioms with allowlist v1, opaque declarations and Lean's quotient, 5.3.1-5.3.2, 5.2.4, 4.2.6 (agent AX, 2026-11-05; allowlist v1 awaits the owner's approval; fixes by agent LE); result caches, 4.2.7 (agent CA, 2026-11-05); review fixes rvCONV (2 blocking) and rvCACHE (agent FX1), rvPARSE (FX2), rvAX (FX3: quotient names reserved), five planted faults repaired (FX4), rvKC (FX5), 2026-11-10; string literals, 5.2.3's string part (agent ST, 2026-11-10); the comparison's projection steps, 5.2.2 (agent PJ, 2026-11-10); level substitution that costs what it reaches, compact-store plan step S0 (agent S0, 2026-11-10; no rule change; Init 1M-line prefix check CPU 363 s -> 54.5 s, verdicts and fuel identical); audits and opening once per node, not per path, part of 6.5.5 (agent EX, 2026-11-10; ADR 0014 Amendment 2; Init 1M-line prefix: exhausted 17 -> 0, fuel 93M -> 39M); unsafe and partial declarations skipped as Lean's replay skips them, 5.2.7 (agent UN, 2026-11-10; new verdict *skipped*, [kernel][format]); nested inductive blocks, 5.2.5b (agent NI, 2026-11-10; Init 1M-line prefix after all merges: 8,672 of 9,202 accepted, 518 unknown, 12 exhausted, 0 unsupported; arena tests435 no wrong verdict); compact-store plan steps S1 (one joint scratch mark instead of hand-saved counts) and S2 (store headers checked at pass roots, nodes read by index; `lf-term-data@`) (agents S1, S2, 2026-11-11; no rule change; verdicts, fuel and trial digests identical); review rvPSE (PJ, S0, EX) not blocking, its fix FX7: level substitution per node with universe arguments too (2026-11-11); compact-store plan step S3, the hash-consed term store: 16-byte records with Lean's node facts, equal records one node (agent S3, 2026-11-11; no rule change; all of Init: 21 verdicts move to Lean's, peak memory 1,580 -> 1,279 MB, CPU +2-5%; the skeleton memo stays until S4; the store is not yet the compact tier itself, so the feed's copy remains until S5); compact-store plan step S6 parts a, d, e: instantiation as Lean's replace, node facts from the data word, Lean's infer-cache key (agent S6A, 2026-11-11; all of Init at default fuel: 55,587 of 59,349 accepted, 27 exhausted roots, every moved verdict to Lean's; CPU -17%; the 10,000-deep table 162 s -> 6.1 s; new fuel model in ADR 0014 Amendment 3 for the owner); step S6 part c: LeanForth's own audits once per node per check, every audit site kept (agent S6C, 2026-11-11; a defence change argued in ADR 0014 Amendment 4; all of Init at default fuel: 55,750 of 59,349 accepted (93.9%), 16 exhausted roots, 3,583 unknown that depend on them, fuel -33%); step S4: levels hash-consed, references interned, caches keyed by node (skeleton memo retired), Lean's == at every pair (agent S4, 2026-11-11; all of Init: 55,772 accepted (94.0%), 7 exhausted roots, check CPU 807 s, fuel -20%; the stamps stay until S5); default fuel raised from 2,000,000 to 20,000,000 per declaration (owner's approval to raise the default fuel, 2026-11-10): at 20,000,000 all of `Init` (59,349 declarations) is accepted with exit 0 on main af93afb (1,162 s, 1.15 GB), and Mathlib's first sixth gives 117,068 of 119,472 accepted (98.0%; 69 exhausted roots, 68 of them in the comparison; 5,715 s, 3.4 GB); compact-store step S5 parts 1-3: the checker reads the stage tier's expressions in place, copying only let, projection and mdata nodes and those above them (2.4% of Init); the full copy stays behind a switch (print uses it); scratch grows instead of fixed rooms (agent S5, 2026-11-11; all of Init both ways: same verdicts, feed 18.0 -> 2.5 s, peak memory 1,061 -> 546 MB; not yet: native let/projection shapes, retiring stamps and scratch identities, the printer reading the tier, deleting the copy; confirmed after the let-lambda fix: all of Init in place gives 0 verdict and 0 fuel differences against the copying main on all 59,349 declarations, peak 530 MB; Mathlib's first sixth loaded with fuel 1, to time the loading alone: in place 51.6 s and 1.06 GB, copied 131.8 s and 3.72 GB, main before S5 124 s and 3.37 GB); importer index numbering as lean4export's Export/Parse.lean v4.35.0 reads it (sparse, any order, a repeated index overwrites) and the opt-in `--any-lean-version` (agent IMP, 2026-11-10; [import][format]; review rvIMP not blocking, its findings fixed by agent FX6: Lean's JSON number spellings, unknown record members ignored, index maps freed) | **merged**; approved by the owner 2026-11-11 except compact-store step S5, whose round follows S5B [kernel] (4.2.3 also [import]); only the first importer (checker-input.fs) still refuses `let` |
| Merged 2026-11-11 evening (evidence on main `0627845`, reviews done, owner's approval owed unless noted): S5B (no input copy); IO (diagnostic 81 routes; arena wrong acceptances now rejected); SN1-SN5 (checked-environment snapshots: sections, tier save/load, environment save/reload, import and layers, stale flag and golden guard; plan 6.2.5 **in progress**, not done: the Mathlib snapshot is not yet saved and review rvSN4's finding B1 is open); PRG (`--progress`, streamed results, `scripts/export-slice.py`; no gate); ENG (`gforth-fast` default, `--checked`, `make engine-gate`; owner proposed it); PF batch 1 (default fuel 100,000,000, C1, verdict version 3); SH (shared input, plan 7.2.1) | **merged**; counted *done* only when approved and used by `leanforth check` |
| 5.2.1c indexed families, 5.2.2 structures and projections, 5.2.3 literals, 5.2.5 mutual and nested blocks, 5.2.6 per-declaration verdict for unclosed files | not started; they close the temporary gaps of 5.2.1a-b and are on the way to `n + 0 = n` |
| 3.4.3 `--json` report (`check-report-0.1`) | **done**: [format] gate approved 2026-11-04; `--strict-axioms` and `--fast` implemented (`84725e6`) |
| 6.5.5 work linear in a term's depth | not started (the quadratic cost is the temporary price of 6.2.0 part b) |
| 8.2.1a-g native and inline LeanForth (design accepted) | 8.2.1a, c, d: works end to end (done check docs/development/done-checks/2026-11-12-lf-files.md); owner gates [parser], [bypass], [import] approved by the owner 2026-11-12; 8.2.1b, e, f and g not started; 8.6.3 not started |
| SHA-2 helper words (program track) | **in progress**: 4 of SHA-256's 8 helper functions proved by Lean (ROTR, Ch, Maj, Σ0); SHA-256 itself is not proved; SHR, Σ1, σ0, σ1 remain. Since 2026-11-12 (branch `program-551`) Lean's proofs of the four are also re-checked by `bin/leanforth check` (2,890 declarations; sha-ch's old proof over a changed body, and a changed proof, rejected); no receipt until schema 0.4 |
| 5.3.3 review of the axiom rule (owner, 2026-11-04) | planned; options to be brought in plain words |
| 6.1.6 other Lean libraries (a few small ones and the largest) | planned (owner, 2026-11-03: "soon", not yet) |
| 6.4.2 Lean's own test suites as NDJSON exports | planned (owner, 2026-11-04) |
| 6.5.2 resource report for every check: fuel, memory, CPU | planned (owner, 2026-11-04); run records get a new schema version under the [format] gate |
| 6.5.3 large proofs: limits and how Lean users split them | planned (owner, 2026-11-04) |
| 6.5.4 worker count as a setting; speed-up beyond the core count measured | planned (owner, 2026-11-04) |

## Near-term queue and plan phase 1

| Item | State |
| --- | --- |
| Q1–Q4 | Done earlier, untrusted experimental preparation |
| Q5 Lean comparison | In progress: Lean's verdicts on 62 kernel cases and 27 broken source copies are pinned ([expected results](../reviews/FIRST_CHECKER_EXPECTED.md)); the declaration check gives Lean's answer on all 62 |
| Q6 checked environment design | Design approved (ADR 0012, G8–G11); v0 implemented (plan task 2.2.2, with the store marks of task 1.1.3): write-once slots published only after full success, snapshots and handles, name rules N1/N2/K5, transitive axiom sets, a single publisher; 237 assertions, 34 planted faults caught, interleaved checks equal to serial ones. Four review rounds; the fourth round's fixes (a check can no longer claim or free a context) merged 2026-11-03; a short re-review, then the owner's [kernel] gate |
| Q7 first independently checked declaration | In progress: the declaration check (plan 2.2.3) is merged and agrees with Lean on the whole table; its review and gate, the failure-path suite and replay remain |
| Q8 parallel program path | In progress: receipt schema 0.2, IR 0.1 with its Lean model and reader (plan 2.5.1–2.5.3), the IR interpreter's three-way comparison (2.5.4), the verification-condition generator v0 (2.5.5) and the first clamp receipt (2.5.6) pass `make check`; the reader's final review found nothing blocking (three small items being fixed); the reader ([parser]) and the receipt format ([format]) then go to the owner |
| Q9 consolidate experiments | Done 2026-11-02: 28 superseded modules and 91 test files retired with the owner's approval |
| Q10 refactor onto `src/lib` | Done (2026-11-02): every core and kernel module keeps its state in the per-task checker context (34 context members: stores, walk records, frames and module records; no global state left) and returns the shared outcomes (the 49 per-module status aliases are gone); cross-module field writes became stack interfaces; every module `require`s its direct dependencies; *exhausted* (out of fuel) and *full* (out of room) are separate; `src/core/` plus `src/kernel/` have about 690 words, none over ten lines (`make forth-metrics`), against a baseline of 218 words, 23% over ten lines and 225 globals. Randomized differentials against the previous code show no difference. Follow-ups: choose one of the three recursion patterns |

## Theorem proving and Mathlib

| Milestone | Status and evidence / remaining work |
| --- | --- |
| 1. Development foundation | 1 of 4 done (T1.3). Pinned Gforth 1.0.2 and Lean 4.35.0, CI on two Gforth versions, timeouts, `sorry`-proof Lean checks, documentation link and portability checks. Clean-machine reproduction (T1.1, T1.2) and a portability matrix (T1.4) remain. |
| 2. Terms, names and universes | In progress: stores on the library's `store:` records that now grow on the heap up to a per-context capacity (default 64; universe arguments, parameters and the level context now have no fixed limit, plan 6.2.0 part a; depth limits, part b, done; the owner's [kernel] gate for the large store was approved 2026-11-04 late), handles that detect stale references, symbolic Sorts kept apart from concrete ones, which no checker pass accepts (ADR 0007; the unsafe draft that mixed them was retired), structured names. Human review of the representation and serialization remain. |
| 3. Scope and substitutions | In progress: shift, instantiation and universe substitution passes compared with Lean on finite tables (80, 25 and 48 cases and others). General specification and review remain. |
| 4. Definitional equality | 1 of 3 done (T4.1, rules approved). Conversion compares after beta reduction, answers *rejected* where ADR 0011's approved rules say Lean certainly rejects, and *unknown* elsewhere; unfolding, eta and proof irrelevance are phase 4. |
| 5. Small trusted checker | 1 of 4 done (T5.1, rules and design approved). Expected results: 62 cases (14 must be accepted, 28 rejected, 1 invalid, 11 unknown, 8 unsupported) checked against Lean. The rejection rules in comparison and inference (plan 2.2.1) were **approved by the owner on 2026-11-03** ([kernel] gate). The checked environment v0 (2.2.2) awaits its last review fixes and gate. The declaration check (2.2.3) is implemented and merged (2026-11-03): end to end, it gives Lean's answer on all 62 rows; its independent review and gate are next. Next: Lean's rule for a "for all" whose body is not a type (ADR 0011 amendment), the failure-path suite (2.2.4) and replay (2.2.5). |
| 6. Lean NDJSON importer | In progress: the Forth reader (gate approved 2026-11-03) decodes every record kind of lean4export 3.1.0 and all of Mathlib (below); the importer stage (approved 2026-11-03) stages all of Mathlib and the byte-for-byte re-export is done; the checker is fed `Init` end to end (heap stores; gate approved 2026-11-04 late). Feeding Mathlib, the checksum manifest check by default and other Lean libraries (plan 6.1.6) remain. |
| 7. Lean checker compatibility corpus | In progress: selected differential tables and the first checker's expected-results table; no official corpus run. |
| 8. Lean declaration features | In progress: the checked environment is designed (ADR 0012, per-declaration universe scope); candidate signatures remain unchecked assumptions; non-recursive inductive types and their recursors are checked (plan 5.2.1a, approved 2026-11-04); recursive types are merged but not past their gate (5.2.1b); indexed types, structures, literals and quotients are decoded by the reader but not yet checked (plan 5.2.1b-c, 5.2.2, 5.2.3, phase 5). |
| 9. Full Mathlib | In progress (T9.1, T9.2, T9.4): every declaration of the pinned Mathlib export (729,263) checked on `b74a04d` (2026-11-12) with Lean's verdict on each, all accepted, 3.37 h on 8 workers, 29.4 GB; the checked snapshot saved and reloaded (425 s). T9.2's evidence is met; the review and owner gates for the checker changes it ran on are owed, so it is not marked done. |
| 10. Native proof authoring | In progress (T10.1 in part): theorems and proofs are written as LeanForth words run by Forth's own interpreter ([syntax](../user/LEANFORTH_SYNTAX.md), [ADR 0017](../adr/0017-leanforth-syntax.md) approved; plan 8.1.2 merged 2026-11-03, under the [parser] gate): binder words, `fun`, `forall`, `->`, `$`, `^`, `theorem … := … end`, namespaces, labels and notes; 53 error codes with line and column; 42 `#print` lines from 14 fixtures equal Lean's. The term printer matches Lean's printing on 50 cases. Readable proof outlines now come from the checker's derivation log (`leanforth print`, approved 2026-11-04). Not yet: handing terms to the checker in a separate process, literals, `let`, tactics. |

## Provably correct executable Forth

| Milestone | Status and evidence / remaining work |
| --- | --- |
| 1. Contract and assumptions | In progress: [receipt schema 0.3](../programming/PROGRAM_RECEIPTS.md) (0.2 without the check label, 2026-11-12) keeps CHECK, VERIFY and RUN apart, says whether Lean or LeanForth settled each obligation, lists axioms per theorem and requires runtime, cell, stack-capacity, two's-complement, Lean, reader, generator and floating-point assumptions; 29 tests with 114 mutations; the owner decided the format on 2026-11-12 (the result label removed). |
| 2. Tested Forth example | In progress: six example words with finite tests; all six now have formal contracts (plan 1.5.3, done 2026-11-03): Lean proves each word's reference model and IR meet its contract for every cell width (gcd and factorial through loop invariants) and refutes deliberately wrong models and programs, 27 theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Choosing one word as the acceptance target (P2.3) remains. |
| 3. Formal execution model | 2 of 3 done (P3.1, P3.2): IR 0.1 and its Lean semantics. Remaining: review the model against documented Forth behaviour (P3.3). |
| 4. Model/runtime comparisons | In progress: finite comparisons of the words with Lean models (686 clamp triples, 1,296 memory cases and others); the IR interpreter (`src/program/ir-run.fs`) agrees with the host words and with Lean's evaluation of the model on 5,152 cases (5,092 also run on the host) and 300 random IR programs (2.5.4); testing is not proof. |
| 5. Shared proof kernel | In progress (2026-11-12, plan 5.5.1, works end to end (done check docs/development/done-checks/2026-11-12-program-track.md); owner gates [bypass], [runtime] approved by the owner 2026-11-12; branch not merged): the first program fact checked by LeanForth's checker: Lean's proofs of the clamp contract and its obligations, exported with their 4,277-declaration closure, accepted by `bin/leanforth check`; exports with a changed program IR term, postcondition or proof term rejected. Lean wrote the proofs; LeanForth wrote none. |
| 6. Forth program representation | In progress: the IR is versioned and the reader translates the example words with source locations, refusing anything outside IR 0.1; stack types, host comparison and memory remain. |
| 7. Verification conditions | In progress: Lean references for weakest preconditions and stack depth; generator v0 (`scripts/program_vc.py`, untrusted) turns IR plus a contract into Lean obligations: clamp, checked add, checked abs and in-range discharged by Lean, three wrong contracts refuted, gcd and factorial unsupported until loop invariants (4.4.1). The clamp receipt states LeanForth's verdict on Lean's proofs (`accepted-by-leanforth`, plan 5.5.1). |
| 8. User-facing verifier | Designed (2026-11-13, plan 8.4.1, [design](../design/VERIFY_COMMAND.md)); V1's driver, command, report and replay (8.4.1b-d, `bin/leanforth verify`) tested alone 2026-11-13: one word and one contract to a receipt, Lean writing the proofs and LeanForth's checker re-checking them; done check not run. |
| 9. Verified execution/compilation | In progress only for runtime testing; no source-to-runtime correspondence. |
| 10. Larger executable programs | Not started. The track's destination is now most of the Forth-2012 Core word set, in five stages ([owner decision](OWNER_DECISIONS.md#program-track-goal-most-of-forth-2012-core-2026-11-02-night)). |

## Where the two tracks overlap

- **One checker.** Program proofs are checked by the same LeanForth
  checker as theorems: since plan 5.5.1 (2026-11-12, branch `program-551`)
  the clamp proofs Lean wrote are exported with their closure and re-checked
  by `bin/leanforth check`, and the receipt states that verdict; the other
  program proofs are still checked by Lean only.
- **One outcome vocabulary and library.** The IR reader, the NDJSON reader,
  the printer and the checking passes all report `src/lib/outcome.fs`
  outcomes and use the same records.
- **One axiom policy.** Receipts accept only `propext`, `Classical.choice`
  and `Quot.sound` for Lean-checked proofs; the first checker accepts none.
- **One parallel machinery.** Contexts and the job pool serve both.

## NDJSON support

| Measure | Value | Denominator |
| --- | --- | --- |
| Record kinds of lean4export format 3.1.0 decoded by the Forth reader | 24 of 24 (100%), plus the 3 element kinds of inductive blocks | the format's record kinds ([reader guide](../development/NDJSON_READER.md)) |
| Records of the pinned Mathlib export decoded and checked for shape and references | 110,895,826 of 110,895,826 (100%), field for field equal to Python's `json` module | lines of export SHA-256 `18448e5d…59c6` |
| Expression nodes staged into the compact store | all of Mathlib's 105,894,257; since compact-store step S5 (2026-11-11) the checker reads them in place, copying only `let`, projection and metadata nodes and the nodes above them (2.4% of `Init`'s) | nodes of the pinned export |
| Expression nodes fed into the checker's own stores | `Init`: 6,099,054 nodes of its 59,349 declarations; Mathlib: the first sixth (119,472 declarations) checked, the first third (217,032) staged and fed at fuel 1 on 2026-11-10 (loading only, no check); since step S5 only `let`, projection and metadata nodes and those above them are copied | the checker's stores grow with memory |
| Declarations checked by LeanForth | Mathlib: **729,263 of 729,263 (100%) accepted** on `b74a04d` (2026-11-12, fuel 250,000,000, 8 workers): the same verdict as Lean on every declaration, 1 NOT PROVED (`sorryAx`); 3.37 h, 25.6 CPU hours, 29.4 GB. `Init`: **59,349 of 59,349 (100%) accepted**, exit 0 | constants of the pinned Mathlib export with its dependencies; `Init`'s own count |
| Share of Mathlib the checker accepts | 99.88% (728,360 of 729,263) at fuel 20,000,000; a run at the new default fuel of 100,000,000 that also saves a snapshot is next | all declarations of the pinned export |
| T6 importer acceptance tasks done | 0 of 4 | roadmap T6 |
| Other Lean libraries imported (plan 6.1.6) | 0 | planned: a few small ones and the largest |

Reading is not checking: a decoded record is input for the checker, never
a checked declaration. The reader is untrusted and fail-closed; it reads
the whole export in 1 min 49 s and 17 MB with `gforth-fast` (1 min 43 s
before the fixes of its independent review, which found eight issues, all
fixed; its fuzzer then found no discrepancy in 12,000 files). A binary
quick-import is not built: reading is small next to exporting (6.5 min) and
checking (estimated hours). The Python preview remains as a second reader
for tests. Open: the reader and the preview classify a few malformed and
limit cases differently; plan item 3.2.1 settles one classification
through the import review gate.

## Full Mathlib

- **Acceptance-task completion: 0 of 5 T9 tasks done** (3 in progress: T9.1, T9.2, T9.4).
- **Storage:** the compact store (ADR 0016, accepted 2026-11-03) holds all
  of Mathlib in 2.94 GB (4.16 GB peak while loading) in a measurement
  prototype and, since the importer stage was approved, in `src/import/`.
  Since compact-store step S5 (2026-11-11) the checker reads it in place,
  copying only `let`, projection and metadata nodes and those above them
  (Mathlib's first sixth loads in 52 s and 1.06 GB, against 124 s and
  3.37 GB copied); step S5B (merged) removed the remaining copy, and the
  workers of `--jobs N` now share one input (SH).
- **Checked: all of Mathlib, every verdict Lean's** (`b74a04d`, 2026-11-12,
  fuel 250,000,000, `--memory-per-check 8192`, 8 workers, `gforth-fast`,
  shared in-place input): 729,263 of 729,263 accepted, exit 0, 1 NOT PROVED
  (`sorryAx`, as in Lean). 12,134 s (3.37 h), 92,220 CPU seconds (25.6 h),
  29.4 GB peak, 27.1 billion fuel steps (the largest single need about 230M,
  agent R5). Snapshot `mathlib-b74a04d.lfsnap` (2.2 GB, sha256 `31864083…`)
  saved; the export checked against it: 425 s (316 s of it reading the
  export), 9.5 GB. The first full run (`a43539e`, fuel 20,000,000, 4 workers:
  728,360 accepted, 28 exhausted, 875 unknown, 5.74 h) is superseded.
- **Declarations checked: 729,263 of 729,263 (729,263 accepted)** in the full export
  of Mathlib `v4.35.0` (commit `56a0058`) with its dependencies, sha256
  `18448e5d…59c6` ([measurements](../development/measurements/mathlib-2026-11-02/README.md)):
  184,355 definitions, 517,916 theorems, 2,913 opaque declarations, 4
  axioms, 4 quotient declarations, 7,046 inductive types, 9,863
  constructors and 7,162 recursors; 105.9 million expression nodes; up to 30
  universe arguments; expression depth up to 1,221.
- No local reference-checker baseline exists (nanoda stopped at the 16 GB
  memory limit set to protect the machine).

## Parallel checking groundwork

**Status (2026-11-11 evening): `check --jobs N` merged (agent S7, `41a3157`)
and the workers now share one copy of the input (agent SH, `0627845`); default
1 worker, the owner chooses the default; gates owed [kernel][runtime].** All of
`Init` at 1 to 12 workers gives output identical to one worker (59,349
accepted; SH: 0 differences). Check wall time of `Init` was 1,136 s on 1
worker, 536 s on 2, 183 s on 8 (6.2 times; machine shared with other runs).
With the shared input Mathlib's first sixth on 8 workers peaks at 4.7 GB (7.7
GB with a copy per worker); all of Mathlib on 8 workers is predicted at about
13 GB and 3.1 h on a quiet machine, 12 workers no faster. The full Mathlib run
above used 4 workers and 20 GB.

- **Written and tested in the library** ([ADR 0009](../adr/0009-reentrant-state-and-parallel-checking.md),
  accepted): per-task contexts (`src/lib/context.fs`) that modules declare
  their state into, with owners — a context belongs to one job until it is
  waited for; a worker pool (`src/lib/task.fs`) on Gforth 1.0's threads,
  Gforth 0.7.3's cooperative tasker or a serial path, with stack-overflow
  detection, compared with serial runs for 1, 2 and all workers.
- **Measured** (Gforth 1.0, Ryzen 5 7600X, 12 threads, WSL2): 12 workers
  ran 12 test jobs 5.7–6.3 times faster than one task (2 workers
  1.9–2.0×, 6 workers 4.4–5.0×); over 39,984 jobs the process stayed at
  about 9.5 MB. These are test jobs, not checker workloads.
- **Written and tested in the checker on synthetic trials** (ADR 0009 step 3, 2026-11-02): all 24 core and
  kernel modules keep their state in the context; 2 and 8 contexts
  interleaved step by step, and checker trials run as jobs (14,400 on
  Gforth 1.0 threads, 2,400 each on 0.7.3's cooperative tasker and the
  serial path), give the serial results; the loader, the program reader,
  the IR interpreter and the NDJSON counter's tally are context members
  too, and a test checks that no loaded module's dictionary data changes
  while checks run. Reaching state through the context costs about 9%
  (`gforth`) and 15% (`gforth-fast`) on a fixed workload, after member
  words were compiled as a fixed offset from the context pointer (13% and
  23% before). Each context also holds
  a diagnostic record of why a check failed (reason code, site, two
  numbers; first failure wins), documented in
  [DIAGNOSTICS.md](../programming/DIAGNOSTICS.md).
- **Since then:** the single publisher and the shared checked environment
  (ADR 0012) are implemented and in their last review; the job pool's
  crash on Gforth 1.0 (workers sharing exception memory) is fixed.
- **Since S7 and SH:** the scheduler runs a whole file's declarations as jobs
  and the input is shared read-only (plan task 7.2.1, [kernel] review
  owed). Not done: the scheduler's per-term "seen" stamp array (about 0.42 GB
  for Mathlib) is to be indexed per record. Roadmap C1 and C2 are in progress,
  C3 and C4 partly.

## Documentation

New since the last snapshot: [reading a Lean proof](../user/READING_A_LEAN_PROOF.md)
(every symbol and both ways variables are written, three proofs read
step by step), [LeanForth syntax](../user/LEANFORTH_SYNTAX.md) with checked
examples and its [word reference](../programming/LEANFORTH_WORDS.md), the
[checked environment](../programming/CHECKED_ENVIRONMENT.md) with its threat
model, [readable proofs sketch](../obsolete/user/READABLE_PROOFS_SKETCH.md), the
measurements of the [compact store](../development/measurements/compact-store-2026-11-02/README.md)
and [Lean's kernel profile](../development/measurements/lean-kernel-profile-2026-11-02/README.md),
and ADRs 0010, 0013, 0016, 0017 and 0018. `make test` now runs the Forth
examples of five user pages and `make check` their Lean examples
(`scripts/check-doc-examples.py`).

From the 2026-11-02 snapshot: a [user guide](../user/USER_GUIDE.md) (what LeanForth is
and is not, trust boundaries, reading paths for each audience),
[concepts in three forms](../user/CONCEPTS.md) (eleven concepts, each as
mathematics, LeanForth Forth that was run on Gforth 1.0 and 0.7.3, and Lean
checked with the pinned Lean), [workflow diagrams](../user/WORKFLOWS.md)
for checking a theorem and verifying a program,
[running the checks](../user/RUNNING_THE_CHECKS.md),
[a page for AI tools](../user/AI_TOOLS.md), and the
[architecture](../development/ARCHITECTURE.md) with diagrams of the layers,
tasks and contexts, the principal records and one stored term. The six
Mermaid diagrams were rendered with the Mermaid command-line tool already
installed on the development machine (no install); their rendering on
GitHub is still to be looked at. Planned: manuals per audience as the features arrive, a limits
document (roadmap D3), and diagrams of outcome flow and parallel checking.

An [opt-in profiling wrapper](../development/PROFILING.md) measures elapsed
time and process peak RSS for an existing finite workload; it does not
measure checker performance.

## Inventory and testing

Run `python3 scripts/code-inventory.py` for current counts of tracked and
untracked, non-ignored files. Counts are physical lines, including comments
and blank lines, and are not a coverage percentage. Forth source is counted
per `src/` folder ([layout](../../src/README.md)); none of it is a trusted
checker. See the [testing strategy](../development/TESTING_STRATEGY.md).

Inventory at this snapshot (`python3 scripts/code-inventory.py` at `6266f70`,
2026-11-04, tracked files only; the previous table was at `7ffbfff`):

| Category | Files | Physical lines |
| --- | ---: | ---: |
| Forth source, `src/lib/` | 25 | 5,472 |
| Forth source, `src/core/` | 21 | 3,882 |
| Forth source, `src/kernel/` | 26 | 6,558 |
| Forth source, `src/import/` | 11 | 4,626 |
| Forth source, `src/program/` | 10 | 2,583 |
| Forth source, `src/present/` | 13 | 2,931 |
| Forth source, `src/author/` | 11 | 1,677 |
| Forth source, `src/cli/` | 2 | 750 |
| Forth source, `src/main.fs` | 1 | 57 |
| Forth tests and support | 175 | 24,619 |
| Other test code and support (Python, shell) | 94 | 16,186 |
| Lean references and tests | 113 | 12,043 |
| NDJSON fixtures | 88 | 5,812 |
| Markdown documentation | 116 | 33,509 |
| Other project files (Makefile, scripts, schemas, workflow, measurement data) | 222 | 22,128 |

All Forth source together: 120 files, 28,536 lines (at `7ffbfff`: 109 files,
22,966 lines; 2026-11-03 morning: 77 files, 14,583 lines; 2026-11-02: 52
files, 7,386 lines), of which `src/core/` and `src/kernel/` — the data model
and the checker under development — are 3,882 + 6,558 = 10,440 lines.

## Verification and CI

**Since 2026-11-11 GitHub CI is off** at the owner's request (its runs
failed for billing, before any test ran). Before every push its two jobs run
locally under `ulimit -u 1200`: `make check` with pinned Gforth 1.0.0 and Lean
4.35.0 (Lean cache on for merges; `LEAN_CACHE=0` once a day: exit 0 in 170 s
on 2026-11-11) and `make test` with Gforth 0.7.3 (exit 0 in 125 s). Pinned
Lean's outputs are replayed from the Lean cache (`scripts/lean-cache.py`,
keyed by the SHA-256 of every input) instead of rerun.

The runs below are those of the earlier snapshots; this snapshot's runs
were not looked up (see the 2026-11-04 entry at the end).

Run for this snapshot at `d6233af` (all passing): `make test` with Gforth
1.0.0 (17.4 s) and with Gforth 0.7.3; `make check` with pinned Gforth 1.0.0
and Lean 4.35.0 (about 2.5 minutes), at the merges of `a850a14` and
`492e63b`. CI on `main` (`.github/workflows/ci.yml`: `make test` on Ubuntu's
Gforth 0.7.3, `make check` on the pinned tools):
[41755412800](https://github.com/pmilford/LeanForth/actions/runs/41755412800)
passed for `9fc9258` (the declaration check and the JSON-writer fixes, 3 min
30 s) and [41581301184](https://github.com/pmilford/LeanForth/actions/runs/41581301184)
for `133ddb2`; the run for `d6233af` was in progress when this was written.
Earlier runs: [41555705430](https://github.com/pmilford/LeanForth/actions/runs/41555705430)
(term printer) and those of the 2026-11-02 snapshot. History: 15 consecutive Smoke
runs failed on 2026-11-01 until [41379263819](https://github.com/pmilford/LeanForth/actions/runs/41379263819);
the Codex-era tag `pre-claude` passed [41476841907](https://github.com/pmilford/LeanForth/actions/runs/41476841907);
the current workflow's first run, [41504003139](https://github.com/pmilford/LeanForth/actions/runs/41504003139),
was the first CI run of the pinned-Lean comparisons.

## Limitations

Every gap below is **temporary**: LeanForth is an in-progress design that
will be completed and compatible with Lean 4.35.0 (owner, 2026-11-04), and
each item names the plan task that closes it. Where it differs today, it is
cautious (refuses or says *unknown*), never more permissive than Lean.

State on main at `0627845` (2026-11-11 evening): `bin/leanforth check` on all of Lean's
`Init` and on all of Mathlib (729,263 declarations of the pinned export), the cases of `tests/core/check-block-cases` and
`check-declaration-cases`, and the merged review reports.

**Status words.** *Coded and used*: `leanforth check` runs it by default.
*Coded, not used*: code and tests exist, `check` does not run it.
*Merged, gate owed*: used by `check`, but its human-review gate has not been
passed. *Planned*: not coded. No outside Lean expert has audited the checker yet
(plan 9.2.1).

- **Mathlib: all checked once, 99.88% accepted.** On `a43539e` (fuel
  20,000,000, 4 workers) 728,360 of 729,263 declarations were accepted, 0
  rejected, 28 exhausted and 875 *unknown* because they depend on those 28, 1
  NOT PROVED (`sorryAx`); 5.74 h wall, 21.4 CPU hours, 20 GB. At fuel
  100,000,000 (now the default) 23 of the 28 roots are accepted and 5 are not;
  a full run at the new default, saving a snapshot, has not been made yet.
  An exhausted or unknown result is a resource refusal, not a wrong verdict.
  Open: a snapshot slot's fuel can differ from a fresh check's (review rvSN4
  B1; PF task 6), so exhausted results are never taken from a snapshot.
- **`Init`: all accepted.** All 59,349 declarations at the default fuel, exit
  0 (`af93afb`: 1,162 s, 1.15 GB peak; read in place since step S5: same
  verdicts and fuel, 530 MB peak). Lean's official export checker takes
  50.7 s and 572 MB for the same file: LeanForth is about 23 times slower on
  one thread.
- **Coded and used, approved by the owner on 2026-11-11** ([round](OWNER_DECISIONS.md#approval-round-of-2026-11-11)):
  `let` (4.2.3), number and string literals (5.2.3), projections, structure
  eta and the comparison's projection steps (5.2.2), indexed families and
  K-like recursors, quotients (5.2.4), axioms with allowlist v1 and opaque
  declarations (5.3.1-5.3.2, 4.2.6), the full lazy strategy, eta, proof
  irrelevance (4.2.2b-d, 4.2.4, 4.2.5), nested inductive types (5.2.5b),
  unsafe and partial declarations skipped as Lean's export checker skips them
  (5.2.7), the result caches (4.2.7; off under a derivation log),
  compact-store steps S0-S4 and S6, and the importer's index numbering and
  `--any-lean-version` ([import][format]). Earlier parts approved one by
  one: rejection rules, environment, declaration check, free variables, the
  first data types, recursive types and mutual blocks, the derivation log,
  the checker on the large store without a depth limit.
- **Coded and used, gate owed** (reviews done, owner's approval not yet asked):
  compact-store step S5 and S5B (the checker reads the input in place, no
  copy); `check --jobs N` (S7, default 1 worker) with the **shared input**
  (SH: workers use one copy of the input, for every export, by default;
  Mathlib on 8 workers about 13 GB predicted); the diagnostic-81 routes (IO);
  snapshots (SN2-SN5: `--save-snapshot`, `--snapshot`, layered snapshots for
  dependent exports, `--snapshot-stale-ok`, golden verdict guard; report
  0.3, verdict version 3); `--progress` and streamed verdicts (PRG);
  `gforth-fast` as the default engine, `--checked` opt-in (ENG); PF batch 1
  (default fuel 100,000,000, fix C1; ADR 0014 Amendment 6).
- **Coded, not used by `leanforth check`**: the program track's IR, generator and receipts (they run through
  tests and Python scripts; there is no `leanforth program` command, plan 3.4.1, 8.4.1; the clamp proofs' export
  itself is checked by `leanforth check`, plan 5.5.1); the record and replay
  reader (`check --record`, `replay`: 32 declarations, no inductive types,
  `let`, literals, projections or metadata; its old limits are 64 names, 64
  levels and 64 term nodes); the test-only probe-mode inference
  (`lf-mixed-infer` probes, signature probe and audit,
  `mixed-definition-probe.fs`, `lf-mixed-convert`) and the old
  `import/load.fs` batch staging, both candidates for retirement (plan task
  5.2.8; diagnostics 33 and 64 appear only in the probes). The derivation log
  and `print` run only when asked, with caches off.
- **Still unsupported or unknown in `check`** (each *unsupported*, *unknown*
  or *full*, exit 2 or 3, never accepted): a block with both safe and unsafe
  members (5.2.7 part b); metadata `mdata` in a term (diagnostic 43, plan
  4.1.3; none in Mathlib's first sixth); iota on a major premise that is not
  a constructor application, in the routes not yet ported (diagnostic 81,
  follow-up of 5.2.1b/5.2.2), so a correct proof can still end *unknown*; a
  recursor or quotient constant no slot holds (diagnostic 77, 5.2.4); a file
  that uses an undeclared constant is invalid as a whole (5.2.6); numbers of
  2^32 and more in names, projections and counts are *full* (5.2.6); fuel can
  run out on a very large declaration (diagnostic 1; raise `--fuel`), though
  none did in `Init` or Mathlib's first sixth at the default; where Lean's
  verdict depends on how its levels share memory (rule K6, BEYOND_LEAN BL-3)
  LeanForth answers *unknown*.
- **Capacities** (each *full*; plan 6.2.2, 6.2.4, 6.5.7): a check's scratch
  above the input grows with memory up to about 2^31 terms, levels and
  constant references each (fixed at 1,048,576, 65,536 and 262,144 before
  step S5); 65,536 tokens per line, JSON nesting 64, a line of 64 MiB; the
  log and printer tables.
- **Resource refusals are not verdicts** (owner, BL-9): running out of fuel
  (*exhausted*) or memory (*full*) says nothing about whether a declaration
  is right.
- **Speed.** Work is linear in a term's depth since step S6 (the 10,000-deep
  test: about 13 minutes before steps S0-S6, 162 s before S6, about 6 s now). One thread: `Init` takes about 23
  times as long as Lean's official export checker. Parallel checking (S7, shared input) is
  merged; profiling the hot words (plan 6.5.8) waits for the owner's go.
- **Axiom policy** (allowlist v1, approved 2026-11-11): an axiom outside
  `propext`, `Classical.choice` and `Quot.sound` or with an altered statement
  gets Lean's verdict, labelled NOT PROVED, exit status 0 as Lean's
  (`--strict-axioms`: 6); the full axiom list of a theorem as `#print axioms`
  is planned (5.3.2, 5.3.3).
- Not yet reported per check: large proofs have no splitting guidance (6.5.3);
  the worker count is not a setting (6.5.4); Lean's own test suites and other
  Lean libraries are not yet run (6.4.2, 6.1.6).
- The program track's proofs are about the IR's Lean semantics, written
  and checked by Lean (the clamp's also re-checked by LeanForth, plan
  5.5.1); that Gforth runs the words as the IR says, and that the reader
  translates faithfully, are tested, not proved. IR 0.2 (redefinition,
  output words) is implemented and its [parser] implementation gate is
  approved; no receipt can describe an IR 0.2 program until receipt schema 0.4.
- Only Lean 4.35.0 exports in format 3.1.0 are read by default (other versions
  only with `--any-lean-version`); a file cut off cleanly between two lines
  is detected by the manifest unless `--no-manifest`; only Linux/WSL with
  Gforth 1.0.0 and 0.7.3 is tested.

## Update, 2026-11-03 evening (commit `7ffbfff`)

Since `6cd4e00`: fast parallel checks and the Lean cache (agent TT); the
two-mode program words (agent PW; [parser] gate pending); the run-record
fixes (agent RP; [format] gate pending a further fix); the owner's answers
on data types, axioms, the importer stage (now approved) and flags (the
default is always Lean); and the checker on heap stores with the stage feed
(agent KC; [kernel] gate pending), which lets `Init` be checked end to end
(37 of 59,349 accepted, the rest mostly *unsupported* until unfolding and
data types exist). Run for this documentation change: `make test` only, not
`make check`; the figures come from the cited documents and commit
messages. In progress: derivation log and proof outline (RB), non-recursive
inductive blocks (I21), free variables and local context for unfolding
(D2A). Next on the critical path: unfolding (phase 4) and inductive types
(phase 5), and clearing the pending gates.

## Update, 2026-11-04 (commit `6266f70`)

Since `7ffbfff`: the owner approved the program words, run-record format 0.1,
the import-read change, the derivation log and `leanforth print` (gate D5),
free variables (plan 4.2.2a), the first data types (plan 5.2.1a, with the
condition that its temporary differences close to 100% Lean) and the IR 0.2
design. The checker on the large store [kernel] was approved the same
evening, once universe lists (plan 6.2.0 part a) and depth (part b) had no
fixed limit. `Init` end to end: 184 data types and 1,014
definitions and theorems accepted, 0 rejected or invalid; its feed and check
are 8 and 7 times faster (96 s to 12 s, 63 s to 9 s; agent KC's figures from
the merge message). The 2026-11-04 crashes were the strict test wrapper
calling itself; fixed. New plan items: 6.1.6, 6.4.2, 6.5.2, 6.5.3, 6.5.4 and
5.3.3. Every gap from Lean is temporary and has a plan task that closes it.
Run for this documentation change: `make test` only, not `make check`; the
figures come from the cited documents and commit messages, and the CI status
of `6266f70` was not looked up. Next on the critical path: depth limits
(6.2.0b), then unfolding (4.2.2b-e) and recursive types (5.2.1b), structures
(5.2.2) and literals (5.2.3) on the way to `n + 0 = n`.

## Update, 2026-11-04 late (commit `bba87db`)

Since `6266f70`: the owner approved the checker on the large store with no
depth limit (plan 6.2.0 parts a and b), the IR 0.2 implementation, and the
data-type condition as met; and chose that NOT PROVED exits 0 like Lean
(`--strict-axioms` gives 6) and that the default engine is the checking one
(`--fast` quicker). Merged and waiting for their gates: recursive data
types (5.2.1b, two wrong acceptances found by review are being fixed) and
the first half of unfolding (4.2.2b-c, gate review running). Merged without
a gate: `leanforth check` and `leanforth print` on whole libraries, the
statement in three forms (8.6.1, 8.6.2 done), escaped names, and the first
four proved SHA-2 words. ADR 0017 Amendment 1 (native and inline LeanForth,
library vocabularies, case rules) was accepted; plan 8.2.1a, c, d later
worked end to end (see the top of this file); 8.2.1b, e, f and g have not started. Every gap from Lean named here is temporary with a closing task.
Run for this documentation change: `make test` only, not `make check`; the
figures come from the cited documents and commit messages, the `Init`
command-line figures are those of `9df4fa3` (before recursive types), and
the CI status of `bba87db` was not looked up. Next on the critical path:
clear the 5.2.1b findings and the two gates, then 4.2.2d-e, structures
(5.2.2) and literals (5.2.3) on the way to `n + 0 = n`.
