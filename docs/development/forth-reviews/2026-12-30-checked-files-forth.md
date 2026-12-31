# Forth review: the list of module files found good (tr-checked-files)

Range reviewed: `cc6667a23..9001a0ae8`. Reviewer: Opus 5.6, high effort, 2026-12-30. Trust and attacks are another reviewer's.

**Verdict: FIX FIRST.** Findings: 2 high, 2 medium, 5 low. Highs 1 and 2 have one repair of one line. (An AI review; the owner's yes for ADR 0039 is still needed.)

## High

**H1. A file of another LeanForth is refused when it is read, and its rows are then written out as this LeanForth's own** (`src/bridge/kept-store.fs:310`, `joined-out`; the cause at `:215`, `file-read`).
`joined-out` drops the reason that `file-read` gives (`file-read 2drop`), and the refused sections are still in `st-good`, `st-modules` and `st-rows`. `all-out` joins them to this run's rows, and `file-filled` puts this LeanForth's digest over all. The next run believes them.
- *Ran:* file written with digest `other`, one part and two proof rows. As `me`: `kept-fetch` says "another LeanForth, or other seeds, wrote its file", no row given. Then `me kept-write` with one part of its own. Next `me kept-fetch`: other's part is there with its day 20, and both of other's proof rows are believed.
- *When:* the file's name must be the same for both: `LEANFORTH_KEPT` is set. (The name made by default holds 12 digits of the digest.)
- *Consequence:* breaks ADR 0039 C11 ("a mistake in the walk that we repair empties the list") and `docs/user/ELAB.md` ("each change of LeanForth's source or of the seeds forgets all kept proofs"). A row that a faulty kernel or walk wrote outlives the repair.
- **Also on `main` today for the rows of proofs:** the base has the same fault (ran on cc6667a23), and `main`'s `kept-store.fs` is the same file. This branch extends it to the list. `main` needs the repair whatever becomes of this branch.

**H2. After damage in most sections the file is never written again: new in this branch** (the same place).
After a damaged owner, modules, proofs or numbers section, `sections-used` stops before `good-taken`, so `st-good` has rows and no index. `other-part-out` → `row-numbers` (`good-parts.fs:78`) fetches from address 0; the throw is caught and told as "its file could not be written".
- *Ran:* one byte turned in the modules, proofs and numbers sections, each time: "its file is damaged", then "its file could not be written", and the next run finds the same damaged file. So every later run is a slow one until the user deletes the file by hand. The base repairs itself in the one case tried there (a proof row).
- With the byte in the section of the parts the file is written, but with the other sections of the refused file joined (both proof rows came back), against C11: "one of these damaged: nothing of the file is used".

*Repair of both (tried in a private copy: all six damage cases and the case of H1 then give only this run's rows, and `tests/bridge/kept-store.fs` passes on gforth and gforth-fast):*
```forth
\ (What cannot be used is let go: a writer would join it to this run's rows.)
: file-read ( path-addr path-u digest -- c-addr u )
  file-held held-sound  dup if stored-free then ;
```
`st-short` stays set, so "no memory" still leaves the file alone. The tests for it, which fail on 9001a0ae8 and pass with the repair, to go before "One of its two sections unsound" in `tests/bridge/kept-store.fs`:
```forth
\ What cannot be used is not joined to this run's own either, and the next run reads a sound file.
: then-mine ( -- )   \ this LeanForth writes part-b over what is there
  XY part-b 31 0 a-part  write-parts 2drop ;
: next-run ( -- a-day b-day flag )   \ flag: a proof of the file is believed
  XY fetch part-a day-found part-b day-found  kept-taken 2drop kept-any? ;
: of-another ( -- ) gone XY-rows part-a 20 2 a-part  path other gd kept-write 2drop  gd good-free ;
T{ of-another then-mine next-run -> -1 31 false }T
: byte-turned ( offset -- )   \ one byte of a sound file with both kinds of rows
  gone XY-rows part-a 20 2 a-part write-parts 2drop
  path slurp-file {: at a u :}  a at + dup c@ 1 xor swap c!  a u put ;
T{ 8192 byte-turned then-mine next-run  12288 byte-turned then-mine next-run
   16384 byte-turned then-mine next-run  20480 byte-turned then-mine next-run
   -> -1 31 false -1 31 false -1 31 false -1 31 false }T
```
Planted fault to add: `file-read` without its `stored-free`.

## Medium

**M1. Reuse (blocks by FORTH_REVIEWER.md 3a; three small ones).** See "Reuse" below: `same-row?`, `good-each`, `live#`.

**M2. Four faults of mine that no unit test finds** (each tried in a private copy against the unit tests named; the whole runs were not run).

| Planted | Tests run | |
|---|---|---|
| `kept-run.fs` `modules-begun`: `drop true` before `kr kr-sums parts-on` (**`warm` believes the list**) | elab-kept, parts-known | not caught |
| `kept-run.fs` `keeping-ended`: `0` in place of `parts-good` | elab-kept, parts-known, kept-store | not caught |
| `kept-run.fs` `modules-begun` without `kept-fetch` | elab-kept | not caught |
| `region.fs` `root-seen`: only the file's own view, so a root in a part before is refused (as `Init.olean.server` has) | region-mapped | not caught |
| `region.fs` `read-parts` without `slab-clear` | region-mapped | caught |
| `kept-store.fs` `other-part-out` without the question whether this run has the row | kept-store | caught |
| `kept-run.fs` `modules-ended` always says right | elab-kept | caught |

The first is the one that matters: `check_believing.py` looks only at the call in `elab-all.fs`, and behind it stands only `?all-looked-at`, which ends `warm` with status 5. From reading, `elab_checked.py` should find the second to fourth; it has no `warm` run. A test that catches the first (tried), before "Module files that an earlier run found good" in `tests/cli/elab-kept.fs`:
```forth
\ Whether the list may be believed is the caller's word.
: believes? ( believe? -- flag )
  fresh  s" a seed" own  kept-placed modules-begun  pn pn-believes @  modules-ended drop ;
T{ false believes? true believes? -> false true }T
fresh kr-free pn-free
```
For the fourth: a case in `tests/rt/region-mapped.fs`, a believed server part whose root's address lies in the main part.

## Low

- **L1. `files-cut-short` is caught by the clock, not by a test** (`module-parts.fs:240`; author's log: exit 137 after 128 s). Without the guard `?do` counts through all of a cell. This form ends by itself; the fault (then: `drop` in place of the last line) fails in 0.4 s at the right `T{` (tried):
```forth
: files-cut ( k -- )
  begin mp-files# over > while mp mp-files held-pop  mp mp-folders held-pop repeat
  mp-files# <> if slab-bad-cut throw then ;
```
- **L2. A key that is twice in a file passes `good-taken`** (`good-parts.fs:105`). `row-numbers` takes the place from the index (the last row's) and the count from the row: tried with 3 numbers and then 1, it reads 8 bytes past the section. Only a forger or a mistake of ours writes that, but the header promises that the form is seen. In `row-taken?`, before `index-put`: `row good-key good index-entry if false exit then` (tried; tests pass).
- **L3. Comments that name the wrong file.** `region.fs:271` "Only cli/kept-run.fs may give that" and `good-parts.fs:4` "cli/kept-run.fs, which alone asks and fills one", with the example at `:29`: it is `cli/parts-known.fs`. `kept-store.fs:72` "the three sections, as read": five.
- **L4. `parts-none`** (`parts-known.fs:74`) frees and opens two slabs for each of 11,000 modules. Open them once in `parts-on`; then `: parts-none ( -- ) pn pn-buffers pn pn-digests 2 slabs-clear ;`. Not measured.
- **L5. The size of a number, 4, stands bare** in `good-parts.fs`, `kept-store.fs`, `parts-known.fs` and `region.fs` (`4 *`, `4 +loop`). A constant beside `good-row`, `4 chars constant /number`, and one word for "n numbers in bytes".

## Reuse
Searched: `LIBRARY_WORDS.md` (ascending, sorted, digest, table, rename, cut); `grep` over `src/` for `sha-digest-bytes tuck compare`, `digest-cells`, `held-pop`, `array-pop swap !`, `rename-file`, `nr-mmap`; `check-duplicates.py` (193 baseline groups, none new or grown); `check-lib-callers.py` (clean).
- **`same-row?`** (`good-parts.fs:73`) is `same-key?` of `kept-store.fs:117` once more, and `il/seed-index.fs:117` and `:162` have the phrase too. One word in `lib/sha256.fs`, `: digest= ( digest1 digest2 -- flag ) sha-digest-bytes tuck compare 0= ;`, for all four.
- **`good-each`** is `slab-each`: `: good-each ( i*x xt good -- j*x ) good-rows slab-each ;` (tried).
- **`live#`** is not needed: a slab never opened or freed is all 0, so `slab-count` gives 0 (tried without it; tests pass).
- Good: `digest-cells` and `held-pop` were moved to one place and their old copies are gone; the list uses the kept file's sections, sums, partial and rename words and has no copy of them. No library word without a caller.

## Forth style
`forth-metrics.py` on the nine main files: 659 words, 67 % of 1-2 lines, 32 % of 3-5, none longer; none without a stack comment; no line over 90; no `VARIABLE`. The new files: good-parts 23 words (69 % / 30 %), parts-known 28 (57 % / 42 %). Names say what is meant, fields are named, no `PICK` or `ROLL` in the new files. Besides L4 and L5 nothing.

**State.** New: the context records `pn` and `kn`, fields in `maps`, `ksf` and `kp`. No new global. `pn` and `kn` are written by the clean process while it reads the modules; copies inherit `kn-believed`, and `modules-ended` has set the three tokens back to 0 by then.

## Read and found right
Stack effects of the new words on each branch. `parts-data` after a THROW (two leftovers dropped, any other code thrown on). `region-back` and `region-let-go`: the counts. `bits-back` after a new piece. `pieces-free`. A first part that is read, not mapped: the chain fails, by count or by address. 0 entries and a table never opened. A list of 400,000 rows: put in 0.3 s, taken in 0.2 s (gforth-fast).
Portability: without the system's calls `process-copies?` is false, nothing is mapped, and nobody is asked; `zero-pages` gives 0 there. Where `sha256sum` is asked at the end, `sum-now` gives 0 and nothing is believed or noted. File data goes through `u32-le@`.
Several processes: the later rename wins, as before.

## The 41 planted faults
40 run again, only to see where they fail: 37 at a fitting `T{`; `region-number-anywhere` and `kept-parts-unwritten` by a memory fault in the fitting test; `regions-not-cut` by an uncaught THROW in `read-module`, also fitting. `files-cut-short`: L1, from the author's log.

## Run, and not run
Gforth 1.0.2, mostly gforth-fast, one process at nice 15, `ulimit -u 1200`, in a private copy; probes, faults and repairs as said above. The repaired copy (H1/H2, L1, L2, `good-each`, `live#`): good-parts, kept-store, parts-anew, parts-known and elab-kept pass on gforth and gforth-fast.
Not run: 0.7.3, any whole run of `elab` (so H1 is shown with the words that `kept-run.fs` calls, not with the command), the tier, coverage. By the author's notes `elab_checked`, `elab_kept`, `elab_warm` and `cover-changed` have not run since the merges; they must before this goes to `main`. So I cannot say that no branch is without a test.

# Answers

| Finding | Answer |
| --- | --- |
| H1 | Repaired on a branch of its own, `tr-kept-digest`, from tr-batch-5, and merged here. It shows in a whole run: `taken_over` in `tests/elab/elab_kept.py` lays the file of another LeanForth in the place, runs one text and then another. Before the repair the second run believed 1 proof that this LeanForth had not checked; now 0, as without that file. The rows are let go in `joined-out`, the one word that writes, not in `file-read`: there the line had the shape of a word in `front/aux-lemma.fs`, and the duplicate check refused it. Unit test and planted fault: `kept-refused-rows-joined`. |
| H2 | The same repair. Tested with a file of another LeanForth, and with one byte turned in each of the five sections, not only in the four of the review. |
| M1 | `sha-digest=` in `lib/sha256.fs`, used in `good-parts.fs`, `kept-store.fs`, `il/seed-index.fs` (twice) and `il/index-make.fs`. `good-each` is `slab-each`; `live#` is gone. |
| M2 | A test and a planted fault for each of the four: `warm-list-believed`, `list-never-written`, `list-never-read`, `region-root-own-only`. |
| L1 | `files-cut` as proposed; the fault now fails at its test. |
| L2 | `row-indexed` refuses a key that is there already; fault `good-key-twice`. |
| L3 | The four comments corrected. |
| L4 | The two slabs are opened once in `parts-on` and only cleared for each module. |
| L5 | `u32s` of `lib/u32.fs`, which was there already, for all of them; no new constant. |

# Second look (2026-12-30, evening)

Reviewer: Opus 5.6, high effort, the same one. Ranges: `9001a0ae8..169f7e33e` (tr-checked-files, with tr-kept-digest `213eddfbf` and tr-speed-8b `8f8b9ee81` in it) and `cc6667a23..8f8b9ee81` (tr-speed-8b).

**tr-checked-files 169f7e33e: GO** (Forth review only; the whole runs named below and the owner's yes are still due).
**tr-speed-8b 8f8b9ee81: GO**, with 1 low (S1, a comment).

## 1. tr-checked-files: all nine findings are closed

| Finding | Seen |
|---|---|
| H1, H2 | `joined-out` lets the refused rows go before anything is joined. Better placed than my proposal: it is the one word that writes. In the first step of a run they stay in memory until `kept-taken`, but `kept-part` and `held-sound` give nothing while there is a reason. `st-short` is untouched. Tests: another LeanForth's file, and one byte turned in each of the five sections. The fault `kept-refused-rows-joined` fails at the test of the other LeanForth's file |
| M1 | `sha-digest=` in five places, `good-each` is `slab-each`, `live#` is gone. `check-duplicates.py`: none new |
| M2 | the four faults: below |
| L1 | the fault now fails at `files-cut`'s own `T{` |
| L2 | `row-indexed`; `good-key-twice` fails at its `T{` |
| L3, L4, L5 | done; `u32s` was there already, a better answer than my constant |

**The four faults that no unit test found are caught now, each at the test made for it:** `warm-list-believed` (`believes?`), `list-never-written` and `list-never-read` (`next-list`), `region-root-own-only` (the server part rooted in the main part: the refusal comes from `root-seen`, as it should; the test then ends in a memory fault, exit 139, because it takes the refusal for a region).

Also read: `?counted`, which now counts a module of which only a later part was believed, once, and takes it back when it is read anew (`good-later-part-unsaid` is caught); the new name `both-u32` in `bvars.fs`. No new finding. No new global.

`tr-kept-digest` alone (`main...213eddfbf`): the same line on `main`'s shape of the file, with tests, a whole run and a fault. Its source change is right and can go to `main` by itself. I ran it only as merged here.

## 2. tr-speed-8b: the removed branches

The three in this diff are the failures of `F_SETSIG`, `fstatfs` and `fstat`. (Not a short map, a shrinking file or a failing munmap: that code is not touched. The fourth, `map-made` false because the address is taken, now has a test.) **None of them is impossible, but none turns a failure into a success: every one still ends in "not mapped", and the file is read into memory as before.**

| Call fails | Before | Now | Tried |
|---|---|---|---|
| `fstatfs` in `fid-system` | 0 | 0: the cell is set to 0 before the call, and the system writes the buffer only when it succeeds; 0 is not ext4 | on a closed descriptor: 0 |
| `fstat` in `file-noted` | false, no lease asked | the lease is asked too, then false by `and` | on a closed descriptor: false |
| `F_SETSIG` in `leased?` | false, no lease asked | the lease is asked too, then false by `and` | closed descriptor: false; `F_SETSIG` alone made to fail: `nobody-writes?` and `file-noted` false |

**S1 (low). The comment at `leased?` says more than is so,** and in that case a lease stays behind. "It is refused only for what is no open file, and then the lease is too": from memory, not looked up, Linux since 6.12 takes memory for the owner's record at `F_SETSIG`, so it can also fail for want of memory (this machine has 6.18). When it alone fails, the lease is given and `nobody-writes?` does not give it back. Tried: it is held until the file is closed (`close-it`, right after), and then a writer opens at once. Until then a writer waits, and its signal is the default one, SIGIO, which would end this process: no verdict, never a wrong one. Proposed words: "(... When it is refused the answer is no; a lease given all the same ends when the file is closed.)"

The three moved faults are caught: `map-while-written` and `lease-of-no-meaning` at their `T{`, `lease-kills` by the signal itself (exit 157, "I/O possible").
`elab_mapped.py`: the question "nothing of those runs was kept" now comes before the runs that may keep something. Right, by reading.

## Run, and not run
Private copies, gforth 1.0.2, `ulimit -u 1200`, nice 10. 16 planted faults (13 on tr-checked-files, 3 on tr-speed-8b). On gforth and gforth-fast: nine changed test files on 169f7e33e (good-parts, kept-store, parts-anew, parts-known, elab-kept, region-mapped, seed-index, sha256, process-lease) and three on 8f8b9ee81 (process, process-lease, region-mapped): all pass. A probe of the failing calls, on gforth.
Not run by me: 0.7.3, whole runs, tier, coverage. I saw no record that `elab_checked`, `elab_kept`, `elab_warm`, `elab_mapped` and `cover-changed` ran on these heads; they are due before `main`.

S1 is answered in tr-batch-6: the comment is the one proposed.
