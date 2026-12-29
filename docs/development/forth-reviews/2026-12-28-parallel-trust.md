# Trust review: import checks by helpers (ADR 0031), and kept proofs by default (ADR 0029, slice 4)

2026-12-28. Range `45dc3d324..a8c62bc52`, branch `tr-parallel`. While I worked, the branch got `683f2379b` and `89a6ce2d0` (answers to the Forth review); I read their product code and repeated six cases on them, named below.
Reviewer: independent agent, Opus 5.6, high effort. An AI review alone does not satisfy the review gates.
All runs on private copies in `.claude/work/speed/review-par/` (`run.sh TREE TAG OPTIONS FILE`; results in `log`, `logs/`). `new7`, `hd`: helpers get 7 steps, not 400.

## Verdicts

1. **Helpers (`--final --jobs N`, `--kept --jobs N`): GO.** No high or medium finding. I could not make a helper's word count for more than a check here, lose an axiom, or change a report.
2. **Kept proofs by default: GO WITH CHANGES** (T1 to T3 before the merge). The mechanism does what the manual says. But the plain command can now say "accepted" for a false theorem after a bad file ran, and yesterday's could not.

## Part 1: helpers

### F1 to F6 of the design review

| | Closed in code by | Test or run |
|---|---|---|
| F1 pipes inherited by a file's copy | order of work: only the checking copy makes helpers, and it starts no file's copy. A list has no helpers | by reading; no test names it, none is needed until slice 2 |
| F2 copy opened again | `copies-apart` leaves a closed process closed | two planted faults caught. Real run watched from outside: 3 copies and 19 helpers, never open |
| F3 refusal after acceptance | `step-settled` asks `set-grown?` | planted fault caught |
| F4 fingerprint | seed (input, environment, chunk), slot, outcome, mode in the print; warnings refused on both sides | six planted faults caught |
| F5 unsafe imports | `marked-now` publishes all before it | planted fault caught; `U1.lean` status 0 with 4 helpers |
| F6 stopped helper | time kept outside, `process-stop` | planted fault caught (the test then runs into its time limit) |

All 25 planted faults of `ahead.toml` are caught by the test they name (`mt.py`, on `89a6ce2d0`, Gforth 1.0.0 `gforth`).

### Attacks

| Attack | Result |
|---|---|
| 42 files, right and wrong, `--final` and `--kept` first run, 1 against 4, steps of 7 (`cmp.py`) | reports and stores the same, byte for byte, in all 42 |
| every helper's message damaged at random: 8 runs of `AU` (all three axioms), 8 of `G2` (wrong import) (`flips.sh`) | the same report each time; what did not fit was checked here |
| a helper that tells a refused step as found (`told`) | the same refusal, status 1: the outcome is in the print |
| all 9 helpers of a Mathlib file killed as they appeared (`New5.lean`, `killall.py`) | status 0, the same report as with none |
| a THROW in the first process during the walk (`thr`, and `hdt` on the newer head) | status 5, "nothing of the file counts"; the rows it kept are all rows of the right run |

What cannot be found out stays as the ADR says: a helper whose own kernel is wrong and says "accepted".

### Low

- **L1. `copies-stop` and a number already let go.** `copy-pid` keeps its number after the copy was waited for, until `copy-done`. A caller that calls `copies-stop` between `copies-next` and `copy-done` would signal a number that the system may have given to another process. By reading there is one way to it, only at `683f2379b` and later: `copy-back` runs out of memory while it takes over a message, before its `copy-done`, and `walk-ended` then calls `copies-stop`. Unlikely, but it is a signal to a stranger. Repair: set the number to 0, or a mark, when the copy is let go.
- **L2. The guard of `process-stop`.** By reading: `dup 0>` refuses 0 and every negative number. Both callers go through `copies-each` or `ended-one`, which pass over 0, and `copy-made` stores only what `fork` gave above 0. **I accept the reason in the coverage baseline**, and that no test calls the word with such a number. Better, and without danger: put the test into a flag word of its own (`process-number? ( n -- flag )`, above 1 and below 2^22) and test that word, which signals nobody. The upper bound matters too, as the system reads only the low 32 bits.
- **L3.** The manual says that a fault in the check of the imports is run again with `--no-kept`. That holds for the library's check. A fault inside the checking copy ends with status 5 (`thr-k`, `h-thr`). Safe; the sentence is too wide.

## Part 2: kept proofs by default

**T1, high for the default (known and documented for the switch). After a bad file has run, the plain command can accept `False`.**
`EV.lean` has a wrong proof of `Fls : False`, taken with Lean's own switch. I wrote a row for it into a private store (`forge.py`, 25 lines: one number and two checksums). Then:

| Command on `theorem boom : False := Fls` | Result |
|---|---|
| `elab EV2.lean` over an honest store | rejected, status 1 |
| `elab EV2.lean` over the forged store | **`boom: accepted; axioms: none`, status 0**, with "development run: 1 kept proofs were believed" |
| `elab --final EV2.lean` over the forged store | rejected, status 1 |

A Lean file's own code can write that file: `WS.lean` did (`IO.FS.writeFile`, the text "hello"; the report then said that another file is in its place). I forged with a script, not from Lean code; nothing I know of stops Lean code from doing the same, and by reading a well-formed store would be joined without a word.
ADR 0029 K9 and the manual say this openly, for a switch that one chose. As the default it touches people who chose nothing. Repair, one of:
- **recommended:** build K10 first. The code of a file writes only through LeanForth's own file words, and starting programs is refused to it, so refusing the store there (by file identity, not by name; also its folder and the `.partial` files) stops the ways I know;
- or the owner says yes to exactly this sentence: "after you ran a file you do not trust, only `--final` can be believed, until you delete the store".

**T2, medium. The manual's warning still speaks of a switch.** "The code of any Lean file that you run can do that, also in a run without `--kept`. ... So use `--kept` for your own work and for files whose authors you trust". Read today, it says that a run without a switch is the careful one. Say instead: `elab FILE` for your own work and trusted files; `--final` for everything else, and before showing a result.

**T3, medium. Not every difference from yesterday shows in the report or stands in the ADR.** Amendment 3 names one ("a file whose code ends the process has no lines"). I found:

| Difference | Seen in the report? |
|---|---|
| proofs believed from earlier runs | yes: count, days, "development run", `importedKept` |
| a file whose code ends the process: status 2 as before, without the lines for what came before | partly: it says that the file ended the process |
| **a wrong import is no longer Lean's error at the line.** Yesterday: "Lean reported errors ... no declaration counts as accepted". Today: that theorem is refused, and the others count as accepted (`B2.lean`: 1 accepted, 1 refused). Status 1 in both | the words differ; written nowhere |
| **the way back** (two proofs over different axioms): the file's code runs **twice** (`TZ.lean` wrote two lines to its log, yesterday one), and the verdict comes from the process that ran it, also with `--kept` | at `a8c62bc52` nothing. At `89a6ce2d0` a line on standard error, which `--json` does not have, and nothing about "twice" or who gives the verdict |
| **a foreign file or a link in the store's place: status 4**, yesterday status 0 (`w-foreign`, `w-link`). A file's code can cause it: after `WS.lean` wrote "hello" there, every later plain run ended with 4 | yes, but the message says `--kept`, which nobody typed (also at `89a6ce2d0`) |
| "the other N were not reached and not checked" is gone | no; harmless |

Repair: name them in ELAB.md and the ADR. For a run *without a switch*, a foreign file should mean "no checked proof is kept: ..." and a verdict, as an unwritable folder does; status 4 is right only for `--kept` by name. Put the way back into the report itself, also as JSON.

### Asked, and in order

- **Unwritable store:** folder without the right to write, or a file in the folder's place: verdict and status 0, "no checked proof is kept: its file could not be written". Empty, or writable by others: not believed, said so, written anew.
- An unwritable `HOME` or `XDG_CACHE_HOME` stops the program with status 5 before LeanForth begins (Gforth's own cache folder); I saw the same yesterday for `HOME`.
- **Two runs at once** on one store: both status 0; the store then had the 40 rows of a single run, and the next run believed the 3 that it needed.
- **A file whose code writes to the store:** not believed in the same run; "there is another file in its place"; the next runs: T1 and T3.
- **`--final` is untouched:** foreign store: status 0, file unchanged; good store: nothing kept is mentioned, checksum unchanged; forged store: refused.
- `--trust-imports` and `--times` without another switch: the same as yesterday, but for numbers.
- In the 42 files yesterday's and today's plain runs have the same status, and the same verdict lines but in 8, all of status 1; the three I opened (`B2`, `C3`, `C5`) are the wrong-import row of T3.

## On the newest head (`89a6ce2d0`)

`AU`, `G2` with 4 helpers: the reports of the older head without helpers. `U1`: status 0. A THROW in the walk: status 5. Foreign store: status 4, as above. `TZ.lean`: the new line on standard error, code still run twice.

## Not checked

The author's suites and coverage run (not repeated); Gforth 0.7.3; lists with kept proofs; 25 of the 67 files of the batch (I ended it at 42); a helper stopped, over 10 minutes or over 4 GB in a real run (unit test only); a full pipe on purpose; lack of memory in the first process; a forged row written by Lean code itself; `-o` and `--compare` on the way back; speed. Pinned Lean was run only on the new files (`TX`, `TY`, `TZ`, `EX`, `EV`).

## Answered (2026-12-28, by the author; not yet looked at again)

- **T1, done: K10 is built.** The code of a file cannot write, rename or remove the store through LeanForth's words: every opening but to read, `rename` (both names), `removeFile` and the writer of module files ask `io-closed?` (`src/rt/io.fs`), which `elab` sets before the first code of an import or the file runs, in every way of `elab`. What is closed says `src/cli/kept-closed.fs`: the folder `leanforth` of `XDG_CACHE_HOME` and of `~/.cache`, the file of `LEANFORTH_KEPT` and its unfinished ones, any other name of a file that begins as a store (hard links), and every folder and link on the way, there or not yet. The name is followed as the system does (`src/lib/ways.fs`), folders are compared by `stat`. The code gets errno 13, the report a line, the run status 2.
  Found on the way, and closed: Gforth reads a `~` at the beginning of a name as the home folder, which Lean does not and a guard by `stat` would not see; a 0 inside a name ends it for the system. *Tests:* `tests/cli/kept-closed.fs` (names, links, open numbers, `/proc/self/root`, folders moved), `tests/rt/io.fs`, `tests/lib/ways.fs`, and with real Lean code `tests/elab/elab_kept.py`, part `closed`: 17 tries in each way of `elab` and in a list, the words compared with pinned Lean's. 16 planted faults, all caught.
  *Not stopped,* and said in ELAB.md and ADR 0029: other programs with the user's rights, also ones that start later from a file which the code changed; the same file run by Lean itself; two files of a list that change and use a link at the same moment.
- **T2, done.** ELAB.md, "Which way counts": `--kept`, which a run without a switch is, is the quick way, `--final` the one that counts, and one sentence on a forged entry.
- **T3, done.** ELAB.md has the list of differences, ADR 0029 amendments 2, 3 and 6. The way back ends its report with `checked twice, and the file's code ran twice: REASON; ...`, as JSON `checkedAgain`. A foreign file, a link, another file of the run, or `..` through no folder in the store's place: without a switch the run goes on, `no checked proof is kept: there is another file 'NAME'`, with the verdicts and status that it has without a store; `--kept` by name keeps status 4.
- **L1, done:** the number of a copy that was let go becomes a mark (`let-go`, a number that no process can have), and `copies-stop` signals nobody by it; the copy is given again until it is done. Fault `copies-number-kept`.
- **L2, done:** `process-number? ( n -- flag )`, from 2 to 2^22 - 1, tested alone; `process-stop` has no branch that no test runs, as for another number it sends the null signal, which reaches nobody. The "unreachable:" part is gone from the coverage baseline. No test and no planted fault calls `process-stop` with such a number.
- **L3, done:** the sentence now names the check of all imports together, and says that a later fault is status 5.
- **F1 has a test:** `elab_parallel.py`, `Held.lean`: the file's code lists the open numbers of its own process, the same with 1, 2 and 4 helpers.

## Second look (2026-12-28, range `89a6ce2d0..cff4336ed`, read-only)

Read in full: the three new commits' source diff (`680f15d63`, `8700737fc`, `cff4336ed`), `src/lib/ways.fs`, `src/cli/kept-closed.fs`, the K10 paths in `src/rt/io.fs`, `src/rt/region-write.fs`, `src/bridge/kept-store.fs`, the author's answers (`2026-12-28-parallel-trust.md`), and the amended ADR 0029 / ELAB.md. Attacks on a private copy of `cff4336ed` (`review-par/k10`) with a private store under `review-par/k10h`, `nice -n 10`, `ulimit -u 1200/-v 24000000`, a time limit on each run. All of mine ended; `seed-format2` (dated 2026-12-23) and the worktree are unchanged.

### The lock holds in my runs

- **Folder rename, before and after an out-of-bounds write.** `UW.lean`: `unsafe` code reads `/proc/self/maps`, finds the stack, and (via `ptrAddrUnsafe` + `ByteArray.uset lcProof` past the array) tries to locate and flip the `LEANFORTH_KEPT=` bytes in the environment, then renames the store's parent folder. Result: status 2; `rename` of the folder refused with Lean's wording (`permission denied (error code: 13)`) both before and after the poke; rename of another folder into the store's place refused; the store whole. The poke could not locate the variable (`found 0`), and could not in any case reach the lock: `io-closed` is a Forth word in a per-context record, not an object in Lean's heap.
- **The lock cannot be reached in a fresh context.** `io-state` is a `context-record:`, zeroed in a new context, so a path that ran Lean IO in a context where `run-begun` never set the lock would open the store. There is none: `context-new` is called only at load time and by the `check` subcommand's own checker copies, never by a Lean file's runtime IO. Tasks (`src/rt/tasks.fs`) run cooperatively on the main context. File code always runs where the lock was set (first line of `run-begun`, before `initializers-on`, never cleared in that process). One lock suffices for the real threat.
- **The keeper is correctly outside the lock.** LeanForth's own store writer (`kept-store.fs` `put-out` -> `sections-write-if`) does not go through `io-closed?`; the module-file writer that file code can reach (`region-write.fs` `part-filled`) does. Right split: the trusted keeper writes after the file's declarations are processed, invoked by LeanForth, never by Lean code.
- **The boundary is exactly the store and its ancestors, not siblings.** `kept-closed?` closes the store file, its `.partial`s, the cache `leanforth` tree, and every ancestor folder/link on the way to the `LEANFORTH_KEPT` path (`leads-there?` walks the *store* path and matches any prefix `same-place?` the tested name, so a parent folder cannot be moved or swapped). `HN.lean` wrote `note.txt`, `sub/deep.txt` and renamed `note.txt` -> `note2.txt` inside the store's own folder: all allowed, status 0, nothing refused. Honest neighbours are not touched.
- **Baseline keep/reuse** (`kg1`/`kg2`): first run writes a `0600` store, second run believes one kept proof, dates printed. As ELAB.md says.

### Findings

- **LOW-1 (evidence, not a product fault): I could not run the author's `tests/elab/elab_kept.py --part closed` standalone.** It aborted in its own setup (`whole = tree.store.read_bytes()` before the first keep created the file) when I invoked that part alone with `--seeds $SL`. The identical `tree.write("Good.lean", ...)/tree.kept("Good.lean")/read_bytes()` pattern in the green `store` part makes this a fixture/seeds detail of my ad-hoc single-part call, not evidence of a lock defect. *Repair/ask:* have the done checker confirm `make test-elab-kept` is green (all parts, including `closed`); the author's 16-planted-fault claim for `closed` rests on their run, which I did not reproduce. My own independent attacks above confirm the behaviour the part asserts.

### M2 (the THROW out of the walk)

`ahead-over` runs `walk-ended` under `finally`, so it runs even on a THROW out of `walked-ahead`: it stops ahead mode (`0 ks-ahead!`), signals and frees copies (now skipping `let-go` ones), and `unfinished? if walk-forgotten`. `unfinished?` is true whenever `written# <> published` or a refusal stands, so any slot written-ahead but not published is closed as rejected-unread and the known-names set and closure are rebuilt. No slot survives open to become a believed verdict. A THROW inside `walk-forgotten` itself would leak slab memory but ends the run in Lean's terms (no false accept). The repair goes beyond the proposal and is sound.

### T1/T2/T3 and the lows

T1 answered (lock built and holds; see above). T2/T3: ELAB.md now has "Which way counts", the differences list, the forged-row sentence, and the foreign-store behaviour (no switch: go on without it, `no checked proof is kept: there is another file 'NAME'`, verdicts/status as without a store; `--kept` by name: status 4) — consistent with the code (`elab-all.fs` `kept-unfit`) and the `store`/`closed` tests. L1 (`let-go` mark, `copies-stop` signals nobody by it) and L2 (`process-number?` 2..2^22-1, null signal for others; I did not exercise it, by rule) read correctly. L3 wording present.

### Verdicts

- **Helpers (ADR 0031): GO.** No new finding; the second look did not weaken the first review's GO.
- **Kept proofs by default (ADR 0029 slice 4): GO WITH CHANGES.** The K10 lock is built, holds against every way I tried (including `unsafe` out-of-bounds writes and folder renames), is confined to the store and its ancestors, and does not refuse honest neighbour writes. The one open item is LOW-1: confirm the author's `closed` suite part runs green before merge. The merge still needs the owner's yes.

### Answered (2026-12-28, by the author)

- **LOW-1, done.** The script now waits until the source of the LeanForth under test has been unchanged for five seconds: a private copy made a moment ago keeps nothing in its first run, by design, and then there is no store to read. If a first run makes no store for another reason, the script ends with its status and its last lines, and says what a part needs. Each part makes its own folder, modules and store, so each runs alone.
