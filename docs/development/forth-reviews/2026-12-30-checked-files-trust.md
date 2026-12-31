# Trust review of the code of tr-checked-files (ADR 0039), 9001a0ae8 against cc6667a23, 2026-12-30

Reviewer: independent agent (Opus 5.6). Small files over Init (one over `import Lean`), one process, nice 15, private copies only. **Ran** = run by me, **read** = only from the source.
Line numbers are those of 9001a0ae8.

## Verdict: FIX FIRST
One HIGH, two MEDIUM, three LOW at 9001a0ae8. The list itself (question, chains, ages, alarm, races, who may ask) held against everything I tried. What fails is the writer of the kept file, and it fails **in `main` too**.

**The branch moved while I worked (a889df42d, 16:00).** I looked at that only for these findings:
- finding 1 and finding 2 are repaired by the merge 023c58c35 (**ran**);
- finding 3 is still there (**ran**);
- **a889df42d itself is broken: every `elab --kept` ends with "internal fault", status 5** (**ran**; finding 0).

## Findings

### 0. BLOCKER for the newer head a889df42d (not in 9001a0ae8)
`48531f36d` writes `1 u32s` for `4` in `src/bridge/good-parts.fs`. `src/bridge/bvars.fs:66` has another word `u32s ( x y -- u u' )`, which hides `lib/u32.fs`'s there: I saw `1 u32s` give 0 and `/good-row` 8 instead of 40.
Reproduce: `elab --kept` of any file: status 5; `tests/bridge/good-parts.fs`: "Invalid memory address", also in the author's own worktree. It fails closed. `kept-store.fs`, `parts-known.fs` and `region.fs` got `u32s` too: look at each. A new head needs its tests run again.

### 1. HIGH: rows of ANOTHER LeanForth are written out as this one's, and believed by the next run. No forger needed. Also in `main` (b5ef0ecf9)
`src/bridge/kept-store.fs:311`, `joined-out`: `2dup digest file-read 2drop` throws away the reason why the file must not be used, but its sections stay in memory. `all-out` then joins them to the new file, under this LeanForth's own number.
It needs a list named by `LEANFORTH_KEPT` (the default name holds the number of the LeanForth, so there each has its own file). `scripts/mathlib-sections.py:249` names one, `OUT/kept.bin`, for a conversion over days, during which LeanForth is repaired.

**Ran.** `L.lean` holds `theorem bad : False := True.intro`, put in with `debug.skipKernelTC`; `U.lean`: `theorem boom : False := bad`. The "older LeanForth" is a copy whose kernel has a mistake (`lf-check-compare` always ok). One `LEANFORTH_KEPT` for all:
1. older LeanForth, `elab --kept U.lean`: accepted (its mistake);
2. the right LeanForth, `elab --kept Tiny.lean` (any other file): "kept proofs not used: another LeanForth, or other seeds, wrote its file"; and the file is now its own, with all the old rows;
3. the right LeanForth, `elab --kept U.lean`: **`boom: accepted; axioms: none`, status 0**; on the branch also "2357 of 2375 modules were found good by an earlier run".

`main` gives the same in step 3. `--final` refuses. Without step 1 the right LeanForth refuses.
So ADR 0029 K12, ADR 0039 C5 and C11 ("a mistake in the walk that we repair empties the list") and `docs/user/ELAB.md:291` ("each change of LeanForth's source or of the seeds forgets all kept proofs") are not true for a named file. New with the branch: the walk's rows go the same way (1,962 of 1,962 old rows, **ran**).

*Repair:* `file-read nip if stored-free then`. **Ran** on a copy, and as 023c58c35: step 3 is refused. The unit tests at 9001a0ae8 pass with and without it, so a test is needed: write over another owner's file, read as this one: nothing.
*For `main`:* repair it there without waiting for this branch. Every named kept file that two LeanForths have written should be deleted by its owner, or its results checked with `--final`; that includes each `OUT/kept.bin` of the sections script.

### 2. MEDIUM: the writer also goes on with a damaged file
Same line. No damaged list was ever believed (14 kinds, **ran**, below). But then:
- a byte changed in the rows' section: the new file holds a row of key 0 and day 0 and the proofs of the damaged file. C11 says "nothing of the file is used";
- a byte changed in the numbers', the proofs' or the owner's section, numbers not ascending, a wrong count: "its file could not be written", and the damaged file stays. A second run would meet the same file: nothing is kept until somebody deletes it.
The repair of finding 1 cures both (**ran**: a clean new file in each case).

### 3. MEDIUM: parts are believed and the report does not say so
`src/cli/parts-known.fs:116`, `?counted`: a module counts as believed only when its *first* part was. When the main part is walked because its row is too old, and `.server` and `.private` have fresh rows, these are believed and nothing is said: no line, no `modulesBelieved`, no old day.
**Ran.** `M.olean.private` with a string without its end; rows for its three parts, the first 31 days old, the others of today. `elab --no-kept`: refused, status 1. `elab --kept`: both theorems accepted, status 0, "all checked in this run", **no "development run" line**. With honest files, and only the days in the list altered (31, 5, 5), the same silence.
Without a forger it needs overlapping runs over two versions of a library with the same main part (**read**): rare. But C13 promises the line "whenever a part was believed", and it is the only thing that tells a reader to use `--final`.
*Repair:* count a module when any of its parts was believed; or walk the parts after a walked main part. *Test:* ages 31, 0, 0.

### 4. LOW: a wrong row comes back after the alarm
`my-parts-out` (`kept-store.fs:276`) writes what this run *believed*. When run B raises the alarm and sets the list aside, a run A that had already believed the wrong row writes the list anew, with that row and its old day. **Ran** (the list renamed while A went on). The 30 days bound it. *Repair:* say it in C10, or let A write no believed rows when the file it read is gone.

### 5. LOW: the worst case lacks "does not end"
A made file whose `Name` is its own prefix, with a row: the run went on without output until I stopped it after 60 s (**ran**; without a row it is refused). The ADR's table names False and internal faults only. One clause is enough.

### 6. LOW, older than the branch: a wrong reason
When a module file is refused as malformed, the report adds "no checked proof is kept: a module file changed while it was read". Nothing changed. `main` says the same.

## The six questions
1. **Conditions of the design review:** F1 to F4, F7, F8, S1 to S4 are met in the code. Not met: F9's "use none of the file" in the writer (finding 2), C11's "of *this* LeanForth" (finding 1), C13 (finding 3).
2. **Other bytes than the hashed ones: no way found.** Table below.
3. **Who reads the list:** with a pipe in the list's place, `--final`, `--no-kept`, `--trust-imports` and `check` end normally, so none opens it to read (**ran**). `warm` reads the file and may write rows (ADR, C3) but walks: with a forged row it raised the alarm, status 5 (**ran**). A file's own code: write, append, rename away and over, remove, rename of the folder, `saveModuleData`: each refused; it cannot start a process (**ran**).
   It can write `NAME.doubted`, which nothing reads.
4. **Entries only after a whole walk by the same LeanForth:** the clean process keeps to it. Finding 1 breaks "the same LeanForth". Killed, full disk, two runs, damage: all fail closed.
5. **The author's sentence is right, but at 9001a0ae8 too mild.** Whoever can write the list gets False accepted, status 0 (**ran**: own forgery, one number more, 401 after 128 and 397, in the row of an unaltered `Hon.olean`, with an honest kept proof; text and `--json`). `--final` and `--no-kept` refuse. Without the kept proof our kernel refuses.
   By finding 1 False can also come from an honest list and an old mistake of ours. `docs/user/ELAB.md:439` ("one false number in it can make a run with `--kept` accept a false theorem, with status 0") and the ADR's bold sentence say the forger's case plainly.
   What the later code takes from the walk alone: that pointers lead to earlier objects, that strings end, counts of 0, GMP's form of big numbers.
6. **Reports:** text and `--json` say it, with the oldest day, but for finding 3.

## What I ran
| Case | Result |
|---|---|
| File changed after mapping, after the hash, after the reading (a copy that waits 6 s there; each wait was seen): written in place, through a mapping made then, renamed over, time of writing set back, changed and put right again | status 2, "changed on the disk", never a row for the other bytes |
| the same, cut short | status 5, no row |
| Symbolic link; the link led elsewhere during the run | believed; status 2 |
| Forged row, while another program holds a writable mapping from before | walked, refused |
| `.server` and `.private` exchanged; main for `.server`; `.server` for main; `.private` missing | refused |
| Module copied under another name with its three parts | accepted, rightly: same bytes |
| Only `.server` and `.private` changed (main the same) | read anew, the theorem checked again (11 constants reached, 10 checked, where a stale proof would give 8 and 7), rows for both versions, none for main, main, `.server` |
| Lists: a changed byte (5, in four sections), cut (2), longer, empty, not ascending, a number twice, count + 1, count 2^32-1, others may write it | none believed; a new file or finding 2 |
| A row twice; days to come | used; walked, the kept proofs stay |
| Ages 30, 31, -1; one part's row missing | believed; walked; walked; walked |
| Alarm (a copy that picks each module): malformed file with a row; a wrong number | status 5, file named, list set aside; also `--json` |
| `kill -9` when the unfinished file appears, 4 times | old list whole |
| Limit on file size (for a full disk) | "could not be written", old list whole, verdict stays |
| Two runs at once | both 0, list whole |
| 95 MB with 2.5 million foreign rows | 8.9 s, cut to 64 MB |
| 10 planted faults of mine in `parts-known.fs`, `region.fs`, `good-parts.fs` | all caught by the unit tests |

One series was void and is not counted: my first run of the races, in which the wait never fired (a wrong path); and a first loop of kills.

## Not looked at
Mathlib; timings and the counted gain; the author's recorded runs; Gforth 0.7.3, 1.0.0 and the plain `gforth`; `--no-machine-code` only in passing; file systems other than ext4; a really full disk; lists with `--all`; `warm` beyond its start; ADR 0038 by itself. a889df42d beyond what is said above.
A malformed file that gives False by itself, without a kept proof: not tried. My scripts and notes: `/tmp/claude-1000/s/775357754714/scratchpad/rev-checked` (kf.py, forge.py, damage.py, race.py, kill.py, mut.py, NOTES.md).

# Answers

| Finding | Answer |
| --- | --- |
| 0 | `bvars.fs`'s private word is now `both-u32`. The head a889df42d was committed before its tests had run, which was the author's mistake; `tests/bridge/good-parts.fs`, `tests/cli/parts-known.fs` and `tests/cli/elab-kept.fs` all failed on it. |
| 1 | `tr-kept-digest`, merged here. Whole-run test: `taken_over` in `tests/elab/elab_kept.py`: the file of another LeanForth, then two runs of this one, the second on a text that needs proofs which only the other had checked. |
| 2 | The same repair; unit tests for a byte turned in each of the five sections. |
| 3 | A module counts when any of its parts was believed. Test in `tests/cli/parts-known.fs` (first row 31 days old, the others fresh), planted fault `good-later-part-unsaid`. |
| 4 | Said in ADR 0039, C10; not changed in the code. |
| 5 | Said in the ADR's table and in `docs/user/ELAB.md`. |
| 6 | The reason is now "a module file was refused, or changed while it was read". |

# Second look, 2026-12-30: tr-kept-digest 213eddfbf and tr-checked-files 169f7e33e

Private copies of both heads, small files over Init and one over `import Lean`, two processes, nice 10. "Older copy" is a copy of the same head whose kernel accepts a value of any type.

## tr-kept-digest 213eddfbf: GO
From the trust side it can go into `main` by itself, and should not wait for the list of module files. (The full tier and the Forth review are not mine and I did not look whether they are done.) The change in `src/` is one line; `main` holds its base 13d78e9e6.

Finding 1 is closed for every way I know by which rows reach the written file. In each case the old file has the older copy's false proof, and the last run is `U.lean` (`boom : False`): **rejected, status 1**, and none of the older rows is in a file that this version wrote (**ran**, on both heads).

| The file in the place | The file afterwards |
|---|---|
| the older copy's; this version runs a file that writes, and one that has nothing to write | this version's rows alone; the old file left as it was, and refused again next time |
| rows made with machine code, then `--no-machine-code` (the same line let these through) | not used, then this way's rows alone |
| others may write it (mode 622), the older copy's or our own | not used, this run's rows alone |
| a byte turned in each section | "damaged", this run's rows alone; no more "could not be written" for good |
| `kill -9` when the unfinished file appears, 3 times on each head | the old file whole, refused by the next run |
| the older copy's file put there while this version runs | not joined |

- *"Lock lost":* there is no lock. A run reads the file once more just before it writes and renames; of two runs the later stays (K15). So the row "put there while it runs" is that case.
- *A file of another user* I could not make; I tried only the other half of the same question (others may write it). Its sections are never read then (`may-read`, **read**).
- *Files that the fault has mixed already* carry the number of the version that wrote them. The repair changes the source, so each is refused at its first use (**read**; it is the first row above). Nobody has to delete one. Verdicts that were *given* with such a file stay doubtful until a run with `--final`.

## tr-checked-files 169f7e33e: GO
For the trust side; into `main` still only with the owner's own yes to the bold sentence of ADR 0039.

| Finding | Now |
|---|---|
| 0 | Closed. `bvars.fs`'s word has another name; `--kept` runs |
| 1, 2 | Closed, table above, also for the rows of module files |
| 3 | Closed. My malformed `.private` with ages 31, 0, 0: "1 of 654 modules were found good by an earlier run", and `modulesBelieved` 1, `modulesFrom` in `--json`. Ages 31/5/5, 31/31/5, 3/4/5: told, with the oldest day used. 0/0/none, 0/none/0, 31/5/none, where the module is read anew and walked: rightly not told (**ran**, text and JSON) |
| 4, 5 | Said in the ADR; 5 also in `ELAB.md`. Enough for LOW |
| 6 | The reason now names both possibilities |

**Who asks the list.** With a malformed `S.olean` and a forged row for it: `--kept` believes it (the known limit); `--final`, `--no-kept`, `--trust-imports` and `check` refuse the file; `warm` walks it and stops with the alarm, status 5. `warm` over honest rows: ready, accepted, no module believed (**ran**).

## What else changed since 9001a0ae8, and whether it opens anything
Nothing found that does.
- `good-parts.fs`: a key that is there twice makes the file damaged. Stricter: the kept proofs in it are lost too (**ran**). Our writer cannot make one (**read**).
- `sha-digest=`: one word for five equal comparisons, the seeds' index among them; the same test of 32 bytes (**read**).
- `files-cut`, `parts-none`, `u32s`, `slab-each`: the same meaning (**read**).
- `process.fs`, `region-map.fs` (from tr-speed-8b): the questions about a file no longer stop at the first no, and the answers are joined by `and`. Should setting the signal fail and the lease be given, the answer is no and the lease ends when the file is closed (**read**). A file open for writing by another, and one mapped for writing and closed: not mapped, so walked and refused in spite of the forged row (**ran**).

## Not looked at
What the first look left out, and: tr-speed-8b by itself, the author's test runs, `taken_over` as a run, `--all` lists over a file of another LeanForth.
