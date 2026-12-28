# Forth review, third look: kept proofs and `elab -o` joined (branch tr-kept-3)

Range: `0c3e2091b..a20ecbfb4`, with the joins of tr-write (ff1c4318a) and `main` (ca6e10474); fa9e01e6c, the repairs T1 to T4 of
`elab -o`, is looked at here for the first time. Reviewer: the same independent Forth reviewer (Opus 5.6), in private clones. The earlier commits of
tr-write and `main` that the joins bring had their own looks and were not read again. Before it:
[2026-12-27-kept-proofs-second-look.md](2026-12-27-kept-proofs-second-look.md) (S1 to S8) and
[2026-12-27-elab-output-third-look.md](2026-12-27-elab-output-third-look.md) (T1 to T4).

**Findings: 4. High 0, medium 1, low 3; 3 notes.** Verdict: **GO WITH CHANGES**: U1 before `main`; U2 to U4 before `main` or as plan
rows. An AI review does not replace the owner's gate.

## Findings

**U1, medium. `--rested-on` writes over a file that came while the run went on, and it and `--results` write through links.** The one safe
way is used for the store and for `-o`, not for these two: `list-made` (`src/cli/final-run.fs:33`) and `results-opened`
(`src/cli/elab-all.fs:338`) are `w/o create-file`. Real runs, a file of two theorems:
- *A file that comes later.* `elab --final --rested-on late.list K.lean`; 3 seconds after the run had made `late.list` I put a text of mine there.
  Status 0, and the text is gone: `list-written` (`final-run.fs:65`) opens the name a second time at the end, minutes later in a long
  run, and asks nothing. `tests/cli/final-run.fs:55` even relies on it: the file holds the stranger's text `# leanforth-rested` when `list-written` replaces it.
- *A link to nothing*: `--results` and `--rested-on` make the file that it leads to, status 0. *A link to an empty file*: it is filled, status 0.
  The store and `-o` refuse both with status 4.
- *Between the question and the opening* the same holds for both, but that is a moment.

So the header of `src/lib/partial.fs:4` ("The one way in which LeanForth writes a file that may stand in the place of another ... no file that is not
its own is written over, written through a link"), and the subject of aef28c629, say more than is so. `--results` grows
line by line and must be readable meanwhile, so it cannot be a partial; the question can still be the same. Repair, tried
(`repair-third-look.patch` beside this file):
```forth
\ final-run.fs
: earlier-list? ( c-addr u -- flag ) list-start starts-with? ;   \ or empty
: ?earlier-list ( c-addr u -- )
  ['] earlier-list? -rot may-place? 0= if
    s" --rested-on: there is another file '" el el-rested cannot-use then ;
: list-written ( c-addr u -- )
  el el-rested 2@ nip 0= if 2drop exit then
  {: | pt[ /partial ] :}  pt[ partial-init
  el el-rested 2@ pt[ partial-filled
  dup 0= if drop ['] earlier-list? pt[ partial-place-if then  if unwritable-list then ;
\ elab-all.fs; replaceable? goes
: writable? ( c-addr u -- flag ) record-start starts-with? ;
: ?replaceable ( c-addr u -- )
  ['] writable? -rot may-place? 0= if
    s" --results: there is another file '" al al-results cannot-use then ;
```
With it the four link cases end with status 4 and nothing is written, the late text stays (status 4, `cannot write 'late.list'`), and a new list and one written a
second time are complete, with no partial left. Two old tests must then say the new rule: `final-run.fs:55` above, and
`s" none/such" writable?` in `tests/cli/elab-all.fs:48`. To decide with it: `/dev/null` is then refused, as it is no plain file. Else narrow the header of partial.fs and say in ELAB.md what these two do.

**U2, low. Five planted faults that no test sees** (the test named passes with each):
- `in-copy` in `src/lib/copies.fs:196` without `dup score-shut` (`tests/lib/copies.fs`): a copy, which runs a file's code, keeps the open way to
  the score of the list's process and can make the system end that one first. The fault `copies-score-left-open` is about another place. The most useful of the five.
- `file-opens?` that never closes (`tests/lib/process.fs`): `open#` of `tests/support/open-files.fs` before and after.
- `bits-join` a cell short when n is no multiple of 64 (`tests/lib/bits.fs`, which does not name the word; `tests/bridge/kept.fs` sees it). A library word needs its own test: n = 0, 1, 64, 65, and the first set unchanged.
- `part-met` without `was n output!` (`tests/cli/elab-all.fs`): in a list with `-o DIR` the last file's module file stays set. The planted `0 0 output!` covers only the one file.
- `modules-ended` in `src/cli/kept-run.fs:108` without `saved-now` (`tests/cli/elab-kept.fs`): the store is then written after the first file instead of after a minute. Harmless.

`sections-write-if` is likewise tested only through `tests/bridge/kept-store.fs`.

**U3, low. The number that Gforth gives a system error is written by hand three times.** `errno>ior` is private in `src/lib/partial.fs:108`;
`src/cli/elab-output.fs:225` has `-512 errno-there -` and `:248` `-512 22 - constant ior-invalid`; `src/rt/io.fs:169` has the way back. Move
`errno>ior` beside `errno-there` in `src/lib/process.fs`, public, with `errno-invalid`; then
`errno-there errno>ior part-failed` and `errno-invalid errno>ior constant ior-invalid`.

**U4, low. Copies that the new library words were to replace.** `src/cli/leanforth.fs:633` and `:1290` still spell out `file-opens?`;
`src/core/terms.fs:708` and `src/kernel/env-snapshot.fs:302` still have `slab-limit-max ... slab-init` for `slab-open`. (`file-opens?` opens `r/o`, those two
`r/o bin`: no difference in Gforth.)

Notes, nothing asked:
- `rename-new` in `aside` (`elab-output.fs`) with `rename-file` in its place is not caught; the name has the time in milliseconds in it.
- A text put in the store's place just as the run starts is reported as "its file is damaged" and, at the end, "there is another file in its place"; the second is right, and the text stays.
- The store's unfinished files of killed runs are never taken away, and after 100 of them nothing is kept any more. ELAB.md says they may be deleted; the limit is not said.

## S1 again: the store, `-o`, `--rested-on`, `--results`

| Case | store | `-o` | `--rested-on` | `--results` |
|---|---|---|---|---|
| a text comes during the run | stays; status 0, "there is another file in its place" | stays; status 4 | **replaced, status 0** | not run: it stays open, never opened again |
| a link in the place, to nothing | status 4 | status 4 | **written through** | **written through** |
| a link in the place, to an empty file | not run (library: refused) | status 4 | **written through** | **written through** |
| a link at the unfinished name | next name taken, the link's target as it was | the same library | no unfinished name | no unfinished name |

All by real runs but the last row, which is `partial.fs` itself: a text after the question (ior -529, the text stays), an own file replaced,
links at `a.partial` to a file and to nothing, links and a folder in the place. What the header says remains (the moment between question and rename) is true, and ELAB.md says it for `-o`.

## The answers

| | |
|---|---|
| S1 | holds for the store, `-o` and `sections.fs`; U1 for the rest |
| S2 to S4 | the seven missed faults are caught now (m1 by `elab-all.fs`, m3 by `elab-kept.fs`, the others by the tests named then) |
| S5, S6 | hold (`nothing-there?` is errno 2 and 20, fault caught; `steady-us`) |
| S7, S8 | hold; `elab-runs.fs` counts something else, rightly |
| T1, T3 | hold: `same-file?` asks text, then the system, following links; asked of all parts, of the list's files and of `--compare`. `made-gone` deletes only plain files and only when nothing had the name before |
| T2 | holds: list, then parts; `or-none-left` lets Ctrl-C through and leaves no part (fault caught) |
| T4 | the sentence is there |

`slot-row` (5911a7d7b) reads as right: the row of the view's own theorem, and without a row the run ends with a fault or the axiom count says "other", never "none";
my fault there is caught. Its soundness belongs to the other review. `copies-apart`: the score is opened before the memory is closed, and closed in each copy; see U2.

## The joins

For each of the seven merges I listed the lines that a parent had added and that neither the merge nor the head has, and read them, and
the hand-resolved source: every one is a line that both sides had changed and that stands there in a joined form, or was replaced later on the branch. Nothing else is lost after 1c525691b.
Not seen that way: a line that also stands elsewhere in the same file.

## The new general words

Needed, each with a caller in the product, and in the right library, with the two remarks U3 and U4:
- `name-stat`, `name-claimed`, `name-placed` (process.fs): the bare system calls on a Forth text. `rename-new` is not a second `name-placed`: it adds the
  hosts and file systems without the call, and gives an ior.
- `may-place?`, `partial-place-if` (partial.fs), `sections-write-if`: one question, asked early and again at the rename; no two do the same.
  `replaceable?` in `elab-all.fs` is the near-double: it goes with U1.
- `slab-open`: 26 files use it; each replaced call read, unit and slab are the same. `file-opens?`: U4. `oom-score-open`/`-put`: needed as a pair, since the system opens the way only before the memory is closed.
- `catches?`, `ior-no-room`: fine. `bits-join` in `bignum.fs` is no slower than the loop it replaced (1000 cells 200,000 times, gforth-fast: 0.22 s, before 0.26 to 0.31 s).

## `axiom lcErased`

Narrow enough: the exception is one file, one word, one name (`scripts/check-lean-sources.py:41`). Planted and all refused: another axiom,
`lcErased2`, `Foo.lcErased`, an axiom with its name on the next line and a `sorry` in `KeptModule.lean`; `axiom lcErased` in `PlainModule.lean`. The fixture's theorems do not use it.

## Reuse

Searched: LIBRARY_WORDS.md and all of `src/` by name and by shape for `create-file`, `rename-file`, `delete-file`, open-then-close, `slab-init` with
`slab-limit-max`, `file-status nip`, `-512`; `check-duplicates.py` (187 groups, none new or grown) and `check-lib-callers.py` (clean). Found: U1 (`replaceable?`), U3, U4.
The other writers (`convert`, run records, exports, `open-write` of Lean's own IO) are older than this range and truncate as Lean's or their own documents say; not judged here.

State: no new module-level state; the open score is in the `/copies` record, the rest in records or locals.

## Forth style

`forth-metrics.py`, 46 changed files: 4190 words, 69% of one or two lines, 30% of three to five, 7 longer (none over 10 lines, the 10 longest none of the new words), none
without a stack comment. The new words are short and read well; `{: a u b v :}` for two names is the house way. `check-portable-forth.py` and `check-layers.py` clean.

## Run and not run

Run (Gforth 1.0, `nice -n 5`, at most two processes, own folders and stores): the table above; tests/lib/{partial,process,sections,slab,folders,copies,file-sums,lib}.fs,
tests/bridge/{kept,kept-store}.fs, tests/cli/{elab,elab-kept,elab-all,final-run}.fs, all passed; `partial`, `process`, `sections`, `slab` on 0.7.3, passed;
my 7 faults of the second look, all caught, and 17 others: 11 caught, 6 missed (U2 and the first note); the static checks named, and `check-forth-quality.py --strict` with the row of this look.
The first late-file runs shared a clone with the planted faults; they were repeated in a clean one, and only those count here.

Not run: any suite, `test-elab-output`, `test-elab-final`, comparisons with Lean, a file system without `renameat2` (only by the tests' doubles), the repair's own new tests, gforth-fast but for the timing.

## Answers (2026-12-28, by the author, on tr-batch-2; not looked at again yet)

- **U1** done. `--rested-on` is written whole by `text-written` (`src/lib/partial.fs`), over nothing but an empty file or an earlier list, asked before the run and at the end;
  `--results`, which grows while the run goes on, asks the same question before it is opened (`may-write?`). `replaceable?` is gone. The coordinator's decision: a name that leads,
  through links too, to a device of characters or a pipe is written to as it is (`stream?`); a pipe is not opened before the run, as its reader would end. `--kept` and `-o` name files
  that are read again and stay with `may-place?`: they refuse a stream. Tests in `tests/lib/partial.fs`, `tests/cli/{final-run,elab-all}.fs` and, with `/dev/null`, `/dev/stdout` and a named
  pipe, `tests/elab/elab_final.py` and `elab_all.py`. Three old lines say the new rule, the third being the link to a part of the module file in `final-run.fs`, which is refused earlier now.
  Faults: `text-over-late-file`, `stream-is-a-file`, `stream-by-link-unseen`, `stream-replaced`, `list-pipe-opened-early`, `results-through-link`.
- **U2** done: a test and a fault for each of the five (`copy-has-the-score`, `file-opens-stays-open`, `bits-join-short`, `results-module-stays-set`, `kept-first-write-early`), and
  `sections-write-if` has its own test in `tests/lib/sections.fs`.
- **U3** done: `errno>ior` and `errno-invalid` are public in `src/lib/process.fs`.
- **U4** done: `file-opens?` twice in `src/cli/leanforth.fs`, `slab-open` in `src/kernel/env-snapshot.fs` (in `src/core/terms.fs` with tr-speed-5).

## Fourth look (2026-12-28, the answers and the join on tr-batch-2-docs, head 6cb813c52)

Read: 44f90be4d, 33858c976, 0b32c3c90, 1888c056f, d2f11199b, a19b1ffc8, ee57f5eae, 6cb813c52, and the hand-made code of the join f45f26660 in
`src/cli/{text-out,elab,elab-all}.fs` (text-out.fs is in `src/cli`, not `src/text`). The same reviewer (Opus 5.6), in private clones.

**Findings: 4. High 0, medium 0, low 4; 3 notes.** Verdict: **GO**. V1 to V4 may follow as a plan row; V1 is the one worth doing soon. The owner's gate stays.

**V1, low. With `--write-over` a text of the list replaces this run's own results, or the store.** `src/cli/elab-all.fs:231` (`lf-named`), `:709` (`kept-met?`).
Run: `convert --all LIST -o t4 --results t4/K.lf --write-over`: status 0, `t4/K.lf` is the text, and the results are gone without a word. The same with `LEANFORTH_KEPT` = `t5/K.lf`: the store's
place becomes a text; the report does say that no proof is kept. Without `--write-over` both are refused, status 4. It is T3 again for `.lf`: `part-met` asks of module files only. Nothing of the user's
is lost but what he let go by the switch. Repair, tried (`repair-fourth-look.patch`; both then end with status 4, `tests/cli/elab-all.fs` and `elab-kept.fs` pass):
```forth
: list-text? ( c-addr u -- flag )   \ the name of a text that -o FOLDER writes
  {: a u :}  false items# 0 ?do drop
    i item it-lf @ ?dup if string-text a u same-place? else false then
    dup if leave then loop ;
```
asked for `--results` behind `lf-names` in `list-begun` (then `results-met`), and in `kept-met?`.

**V2, low. A stream that has become a file is written into.** `src/lib/partial.fs:188` (`stream-written`): `stream?` asks by name and `open-file` opens by name. When a plain file takes the
name in between, its first bytes are replaced and the rest stays (shown by calling the private word: `somebody wrote this text` became `NEWebody wrote this text`). It is a moment, as with the rename, but the
header's "What remains" does not say it. Say it there. The same moment is between the question and `create-file` for `--results` and for `list-emptied`.

**V3, low. Two faults that no test sees.** `stream-written` with `write-file drop` (`tests/lib/partial.fs`): 300,000 bytes to `/dev/full` then give 0, so a cut-off text counts as written; the
test's text is so short that only the closing fails. And `item-done` with `el-over-kept @ or` (`tests/cli/elab-all.fs`): every later module file of a list is said to rest on kept proofs. The code is right in both.
(A stream that is flushed and never closed is missed too.)

**V4, low, words only. What `sites-init` repairs cannot come from a lack of memory.** `slab-open` takes no memory (`src/lib/slab.fs:201`: only an unsound shape is refused, and 1 and 2 cells are sound); the first `slab-room` does.
So the lost value of the caller's was never reached by a user, and the commit and the test say "no memory". The new line is right for every outcome, and `snap-save` drops its five values. The word for outcomes
is `outcome-and`, as in the rest of that file, not `first-nonzero` (`src/kernel/env-snapshot.fs:302`).

Notes: `convert K.lean -o /dev/stdout` gives the text and the report in one stream, so `| cat > K.lf` is no LeanForth text; LF_TEXT.md could say so. `convert ... -o /dev/stdout >> notes.txt` is refused (good), but with
"the name of a LeanForth text ends in .lf". `same-place?` does not know `nn/F` and `nn//F` as one while `nn` is not there; both later questions still ask what the file is, so nothing is lost.

### The points asked

- **Do existing words serve?** No second copy: `may-write?` is `may-place?` and `stream?`; `text-written` is `partial-filled` and `partial-place-if`, or the stream; `stat-stream?` stands beside its three neighbours, `folder-of` was moved, not
  copied. All have callers in the product and are in the right library. `-512` is written by hand only in `ior-errno` (`src/rt/io.fs`), the way back.
- **Is every failure closed?** Yes. A name that cannot be looked at is no stream and then no free place. In real runs `/dev/null`, a link to it and a named pipe are written and stay what they are; a link to a text is
  refused, also with `--write-over`, and one to nothing by `--results`; `LEANFORTH_KEPT=/dev/null` is refused; a pipe waits for its reader and then has the whole text, which `elab` accepts. Full device: an error.
- **Can a write destroy what somebody wrote?** By a link no; by a stream only in V2's moment. A text put under `--rested-on` during the run stays, status 4. One that itself begins with
  `# leanforth-rested-on 0.1` is taken for an earlier list and replaced: that is the rule.
- **Kept proofs** (0b32c3c90, 44f90be4d, 33858c976): the refused slot counts as "other axiom", and what uses it too; a view that is refused throws, both callers catch it and drop all rows. `X/../F` with no `X` is refused, status 4.
  `"importedKept":` cannot come from a file's printed text, whose quotes are escaped in the JSON.
- **The join:** `?to-lf-kept`, `elab-one`, `texts-folder`, `list-begun` and `item-free` hold what both sides had; `convert --kept --all` was run twice (the second run believed the first one's proofs), `--kept -o k.lf` is refused.
- **The converter's answer** (a19b1ffc8): a text of mine with `simp[[ high , macro ... ]]`, `-ext` and `macro[[ ... ]]` in one list is refused at the right place. The stack of `attribute-met` and `all-read?` is right on every path.
- **U1 to U4:** all answered. My U1 cases end as they should, my five faults of U2 are caught now, U3 and U4 are done.

### Reuse, state, style

Searched by name and by shape in all of `src/`: `-512`, `slab-limit-max`, `create-file`, `open-file` then `close-file`, `stat-mode`, `folder-of`; `check-duplicates.py`, `check-lib-callers.py`, `check-portable-forth.py`, `check-layers.py`: clean. No new module-level state
(`programs` is a name table, filled while loading; the sorter and the places are in the reading's record). Metrics of the 7 files: no word over five lines, none without a stack comment.

### Run and not run

Run: the real runs above (28, `nice -n 10`, own folders and stores, and the two of V1 again with the repair); 25 faults of mine: 20 caught, 5 missed (V3's three; `sites-init` without its second outcome, which cannot fail; any file allowed at the last question
of a text, where the question before it answers). Not run: any suite, 0.7.3, gforth-fast, comparisons with Lean, the coverage script's change.

### Answers to the fourth look (2026-12-28)

V1: repaired. A text of the list that is the file of `--results` or the store is refused, status 4; the question for `--results` is asked where the texts get their names, before the results file is made, so
nothing is left behind (the reviewer's patch left an empty file). Three cases run by hand, tests in `tests/cli/elab-all.fs`, three planted faults. V3: both cases are tested now, a planted fault each.
V2 and V4: plan row 9.4.9zzw.

## Fifth look (2026-12-28, 0f0f76a23 and 2b4bc1154 on tr-batch-2-docs)

**1 finding, low; 1 note. GO WITH CHANGES:** W1 is one phrase; as before, only `--write-over` is concerned. V1 is answered but for W1, V3 has its tests and faults.

**W1, low. In a folder that is not there yet, another spelling of a text's name still passes.** `src/cli/elab-all.fs:245` (`lf-names`). `?results-no-text` asks before the folders are made, and `same-place?` cannot
know then that `t6/` and `./t6/` are one. Run, with no `t6`: `convert --all LIST -o t6 --results ./t6/K.lf --write-over`: status 0, the text is there, the results are lost without a word. In the old
order this was refused, as F's folder did not exist; now `lf-names` has made it when `?results` opens F. Repair, tried (`repair-fifth-look.patch`): ask once more when the folders are there.
```forth
  ['] lf-named al al-items slab-each  ?results-no-text
  ['] lf-readied al al-items slab-each  ?results-no-text ;
```
Then the same command ends with status 4, no results file is made (the empty folder stays), and `tests/cli/elab-all.fs` passes. A test: `./` before a folder that is not there.

**The new order of `list-begun`** is otherwise sound, by reading:
- `--results` refused after the folders were made (another file, a file of the list, not writable): status 4, nothing written or lost, but the empty folders of the texts stay. Before, they were not made. The comment
  "No folder is made before every name was looked at" means the texts' names only; say so there.
- `-o DIR` for module files, `--results` inside a `DIR` that is not there: as before. `?outputs` makes those folders after `list-begun`, so `--results` "cannot write", status 4, nothing made.
- `--separate`: no difference; the list's process asks everything before the first file's process starts.
- `--kept`: `?kept-place` comes after all folders are made, so it knows a store by any spelling.

The corpus server's own word list is first in the search order and takes its definitions: right.

Run: two real runs (before and after the repair) and `tests/cli/elab-all.fs` with it. Not run: the corpus server, any suite, planted faults.

### Answer to the fifth look (2026-12-28)

W1 and the comment: plan row 9.4.9zzw, on the next branch, not in this batch.
