# Forth review: proofs kept between runs, `elab --kept` (slice 2 of ADR 0029)

Range: `7150de7ed..7fff0fbfb` (branch tr-kept-2; 17 commits with the join f54f45cfb of the frozen batch, whose own
content was reviewed before). Reviewer: independent Forth reviewer (Opus 5.6), who also reviewed slice 1. Private clone.

**Findings: 10. High 1, medium 5, low 4.** Verdict: **GO WITH CHANGES**: K1 to K5 before `main`, K6 at the join with
tr-write at the latest. The trust question (may a proof be believed) was another reviewer's; an AI review does not
replace the owner's gate for the change in `src/kernel`.

## Findings

**K1, high. The store replaces a file that is not one.** `src/bridge/kept-store.fs:199` `kept-write` drops the reason
that `rows-joined` gives, and `file-written` (185) renames over whatever has the name. Run: `LEANFORTH_KEPT=notes.txt`,
where `notes.txt` was a text of mine, `bin/leanforth elab --kept K.lean`: status 0, "kept proofs not used: its file is
damaged", "the checked proofs are kept for the next run in .../notes.txt", and the text is gone (32 KB that begin with
`SECTFILE`). A mistyped `LEANFORTH_KEPT=Good.lean` costs the user the proof. Slice 1 has `replaceable?` for the same
reason. Repair (`repair-1-2.patch` beside this file; the header gets a mark, field 1, so raise `kept-format`):
```forth
: head-ours? ( addr n -- flag )   \ the first bytes of a store, whole or not; or none
  dup 0= if 2drop true exit then  32 < if drop false exit then
  dup 8 s" SECTFILE" compare 0=  swap 28 + u32-le@ kept-mark = and ;
: may-write? ( path-addr path-u -- flag )
  2dup file-status nip if 2drop true else ours? then ;
```
and in `kept-write`: `2dup may-write? 0= if 2drop s" there is another file in its place, which stays" exit then`.
Tried: a text stays byte for byte; no file, an empty one, one cut after 40 bytes and one cut near its end are replaced;
`tests/bridge/kept-store.fs` passes.

**K2, medium. A THROW while the store is written turns a finished report into "nothing of the file counts".**
`src/cli/kept-run.fs:106` `keeping-ended` runs after the report was printed; `keys-known`, `units-anew` and `store+`
throw when memory is short (`?room`). With `kept-write` replaced by a word that throws -59, a real run printed "accepted: 2
declarations; refused: 0", then "error: internal fault; nothing of the file counts", status 5; with `--json` two
`leanforth-elab-report` lines, the first `"accepted":2,"status":0`, the second `"accepted":0,"status":5`. The header of
`elab-kept.fs` promises the opposite. Repair (in the patch, tried with a throwing `sections-write`):
```forth
: write-caught ( path-addr path-u digest -- outcome )   \ a lack of memory is one more reason
  ['] (kept-write) catch ?dup if
    dup -28 = if throw then  2drop 2drop outcome-full then ;
```

**K3, medium. Reading: a THROW ends the run, and a lack of memory loses other files' rows.**
(a) `rows-read` (`kept-run.fs:98`) has no `catch`: with `kept-read` throwing, the run ends with status 5 and no
report, where it should go on without rows. (b) `section-room` (`kept-store.fs:105`) out of memory is told as "its file
is damaged"; `kept-write` then takes the file for empty and replaces it. Probe: a store with a row of module L, one
writing over other modules with `section-room` out of memory, and then L's row is 0 (before: 7813). Nothing false is
kept, only work is lost. Repair (a sketch, not tried): a reason of its own, `no-memory$`, told apart from `damaged` by
the outcome of `section-room`; `kept-write` writes nothing after it; and `['] kept-read catch` in `rows-read`, whose
THROW other than -28 becomes `kept-off` with that reason.

**K4, medium. A fault recorded as equivalent is not, and its test asks nothing.** `kept-refused-at-home`
(`tests/mutants/faults.d/tr-kept.toml:416`) drops `ks-accepted?` from `member-asked`. The test for it (`tests/bridge/kept.fs`,
"one that was not accepted", `T{ 7 0 true 7 member-asked -> 7 0 false }T`) stands after another session was made, in
which slot 7 is no longer idT, so it gives false with and without the question. With one more line before it the fault
is caught (run: right source passes, fault gives INCORRECT RESULT):
```forth
checked-again drop
' never ' ks-accepted? replace-word
```
Then remove `equivalent`. Its reason is also too short: a slot that passed only the relaxed check is a library slot
too (`taken-as`). What saves it is that no accepted theorem uses one; in a real run over 3503 imported constants no
library slot was unaccepted. `kept-home-by-name` (407): I agree that it is equivalent, by reading: only blocks of
several members reach that question for another constant than the one `home-asked` has compared.

**K5, medium. Six risky questions without a test that sees them.** My planted faults, each missed:
- `rows-possible?` without `ks-assumed# 0= and` (`src/bridge/kept.fs:279`), missed by `tests/bridge/kept.fs`,
  `tests/cli/{elab-kept,elab}.fs`. The comment at `kept.fs:232` of the test says "one that assumed an import"; no test does. The
  option check forbids `--trust-imports --kept`, so this is the second bar, and a wrong row is believed later: test it.
- `stat-same?` without the time of the last change (`src/lib/process.fs:263`), missed by the tests of file-sums, process,
  proc-status and elab-kept. It is the one time that no program can set. Test: same size, `stat-modified` set back.
- `sum-line?` without the comparison of the name (`src/lib/file-sums.fs:144`): the sum of another file would be taken.
  Missed by the tests of file-sums and kept-store. Test `sum-line?` directly with a line for another name.
- `copy-lost` without `it-rowless !` (`src/cli/elab-all.fs:423`): the second try would use the rows again. Missed by
  `tests/cli/elab.fs`.
- `answer` without `close-pipe` (`file-sums.fs:140`) and `file-read` without `sections-close` (`kept-store.fs`): a
  descriptor for each command or reading. Test: count `/proc/self/fd` before and after.

`gforth+` for one of the two files only (`kept-run.fs:68`) was missed as well; hard to reach, a unit test with
`gforth+` replaced would do. No planted fault anywhere in `tests/mutants` is in file-sums.fs or dates.fs, two new
libraries, one of them on the trust boundary; add them, and for `stat-same?` and `process-age`.

**K6, medium, blocks at the join (reuse).** See the table under Reuse: `make-folder`, `folder-made`, `unfinished-name`,
`renamed`, `file-written`, `bits-join`, `there?`, the slab words, and "the second now".

**K7, low. An ended process leaves its unfinished file.** Ended between the two renames, a run left `c.bin.1962878`
beside the store; ended during the writing it is `PATH.PID.partial`, up to 64 MB. No later run removes them, as each
has another number. Repair: `finally` around the renaming; for a kill, say in ELAB.md that such files may be deleted.

**K8, low. The day shown is the one in UTC.** On 27 December, 20:12 here, the second run said "the proof in earlier
runs, 2026-12-28": tomorrow. `dates.fs` says UTC, the report and ELAB.md do not. Print "(UTC)" or take the local day.

**K9, low. Names.** `ks-asked-names ( -- names all? )` (`src/bridge/session.fs:287`): the flag is true when there are
MORE names; call it `more?`. `hex>bytes` (`src/lib/fields.fs:71`) has a local `to`, a standard word.

**K10, low. The kernel's note goes on searching when it is full.** See the next section.

## The change in the kernel (`src/kernel/whnf.fs`)

Same answers: `lf-whnf-decl-delta` gives `lf-whnf-none outcome-ok` as before, `lf-whnf-valued?` is asked only there, and
the note is written to the check's context record and read by session.fs alone. No THROW, no memory taken.
Cost, for everybody (measured, loop taken off): 11 ns for each question about a constant without a body that is no
axiom, 36 ns for one axiom noted before; about 2.1 us when it is the 64th of the list and 1.3 us for each question
once the list is full (then the number also grows with every question, not with every name). Ordinary runs know three
axioms, so they do not notice. I did not time a run with `--trust-imports`, where there can be more than 64. Cheap repair:
```forth
: lf-whnf-asked-over? ( -- flag ) lf-whnf-asked# lf-whnf-asked-most > ;
: lf-whnf-asked+ ( name -- )
  lf-whnf-asked-over? if drop exit then
  lf-whnf-asked# ['] lf-whnf-asked? any? if drop exit then
  lf-whnf-asked# dup lf-whnf-asked-most < if lf-whnf-asked-at ! else 2drop then
  1 lf-whnf-state lf-whnfrec-asked +! ;
```
(not tried; the number then stops at 65, which is all that `asked-noted` asks).

## Reuse

Searched: LIBRARY_WORDS.md, the generated index, `src/` by name and by shape (open and close, `slab-limit-max ... slab-init`,
the clock, comparison of digests, hex), and tr-write's `partial.fs`, `folders.fs`, `sections.fs`, `bridge/words.fs`.
`check-duplicates.py` (none new) and `check-lib-callers.py` are clean; neither sees the following.

| New here | Exists | What to do |
| --- | --- | --- |
| `make-folder`, `folder-made` | `folders-made`, tr-write `src/lib/folders.fs` | Replace at the join. Rights: 0700 here, umask there; let the library word take the rights, with 0700 for the store. Its answer is also a better reason than "could not be written" |
| `unfinished-name`, `renamed`, `file-written` | `partial-run!` of `src/lib/partial.fs`, through which tr-write's `sections-write` writes | Replace all three at the join: a word `sections-run! ( n sf -- )` that calls `partial-run!` on `sec-partial`, then `sections-write` alone. One rename in place of two |
| `io-process-get-pid` as caller | `process-id` (`src/rt/io.fs`), which tr-write uses for the same | `process-id` |
| `bits-join` (`src/lib/bits.fs:79`) | `limbs-or!` (`src/lib/bignum.fs:211`, private), the same loop | One word: keep it in bits.fs, by cells, and let bignum.fs call it |
| `there?` (`file-sums.fs:79`) | the same line in `leanforth.fs:633` and `:1290`, almost in `process.fs:101`; another `there?` in module-parts.fs | One library word `file-opens? ( c-addr u -- flag )`, beside file-status words in process.fs; replace all four |
| `utime 1000000 um/mod nip` in dates.fs:32, file-sums.fs:104, kept-run.fs:56 | `wall-clock` (`src/lib/bounds.fs:168`), which also answers where a host has no `utime`; a fourth copy in check-run.fs:861 | One word `seconds-now ( -- sec )` over `wall-clock`, in dates.fs or bounds.fs |
| `units-anew`, `units-zeroed` (bridge/words.fs), `whole-slab` (file-sums), `section-room` (kept-store) | `lf-sch-slab-init` (env-schedule.fs), `pt-slab` (prefix-table.fs), and some 20 lines `dup slab-limit-max ... slab-init` | Into `src/lib/slab.fs` as words that give an outcome (`slab-open ( unit slab -- outcome )`); the throwing ones stay in the bridge as `slab-open ?room`. Here: the new ones and the two named; the 20 lines as a plan row |
| `same-key?` | the comparison of two digests in manifest.fs:317 is of hex, not the same | Stays; belongs beside `sha-digest-bytes` when a second place needs it |

Well placed and without an earlier counterpart: `file-sums.fs`, `dates.fs`, `hex>bytes` (over `hex-pair`), `process-age`,
`stat-changed`, `stat-same?`, `after-last-char`. `listed#` and `mp-lacks?` are right where they are.
Trial join with tr-write (`git merge-tree`): 21 files in conflict, of the sources `src/bridge/words.fs`,
`src/cli/{elab,elab-all}.fs`, `src/lib/{bytes,sections}.fs`. In `bytes.fs` both branches wrote
the same `before-last-char`: keep one, with the words here that build on it.

## Ways out, memory, state

- By reading: freed on the ordinary ways: the sums, the store's slabs, the open sections file. On a THROW stay open: the pipe in `answer`,
  the file in `ps-text-of`, the String in `file-written`, the sections file in `file-read`. The process ends then
  (K2, K3); once K2 and K3 catch, `st-free` must also close `st-file`.
- `look-again` ends: at most 3 looks, then without rows. `rows-said` catches every THROW of `rows-checked` and then
  tells no row, the safe side; it also swallows the user's interrupt (-28).
- Re-entrancy: no new global. New state is in context records, `kp`, `ksf`, `kr`, the doubles' own and a field of the
  check's record in whnf.fs, each with a teardown; `/sums` is the caller's. No finding.
- 0.7.3: the three library test files pass. `make-folder` makes nothing there, as its comment says.

## Forth style

`forth-metrics.py` over the 8 files: 366 words, 57 % of one or two lines, 41 % of three to five, three of six lines,
all old ones in whnf.fs. In the new files none is longer than five lines, every word has a stack comment, no global. The ratchet
holds. Locals: 49 words of 366; file-sums.fs has 16 in 32 words, more than its neighbours, mostly `{: sums :}` for one
address used three times: accepted. Comments and stack effects agree with the code except K8 and K9.

## Run and not run

Run, in the private clone, with my own stores and the shared seeds only read:
- `tests/lib/{file-sums,dates,proc-status}.fs`, `tests/bridge/{kept,kept-store,kept-doubles,units-library}.fs`,
  `tests/cli/elab-kept.fs`: pass. `tests/cli/elab-runs.fs` is a part of `tests/cli/elab.fs`, which passes.
- 15 faults of my own: 8 caught (one of them only by another test than the one I named first), 7 missed (K5). The
  author's two equivalent faults (K4). The author's other 40 were not repeated.
- Real runs of a two-theorem file: first (166 constants checked), second (42 checked, 2 proofs kept), a text as the
  store, a throwing read and a throwing write; one of six declarations over 3503 constants. The names of the axioms
  are the same in the second run, in another order.
- The static checks (duplicates, callers, layers, portability, index, links, `--strict` with the row of `LOG-row.md`).

Not run: the tier, coverage, `tests/elab/elab_kept.py`, a full disk, a real lack of memory (words replaced instead), two runs
at once on one store, a stack overflow. Of the tests I read `elab_kept.py` and `kept-doubles.fs` only in part.

## Answers (2026-12-27, by the author, on tr-kept-3)

In `a8dd8dfd7` and the commit after it. The findings of the trust review of the same range (V1 to V6, `.claude/work/kept/REVIEW.md`) are answered there too; the reasons are in ADR 0029, "After the reviews of slice 2".

- **K1** done, and refused before the check: status 4, the file named (`kept-place?`, asked by `?kept-place`); asked again at each writing. The mark is header field 1, the format 2. A pipe or a folder in the place is refused as well (V3).
- **K2, K3** done: `caught` (bridge/words.fs) for reading, writing and making rows; every THROW but Ctrl-C is a reason. A lack of memory is told as such and the store stays. `st-left` closes the open file. The proposed `(kept-write)` needed no word of its own beside `joined-out`.
- **K4** done: the test makes the session again, `equivalent` is gone, the reason is that of V5.
- **K5** each of the seven has a test and a planted fault, and so has `stat-same?`, `process-age`, `file-sums.fs` and `dates.fs`: 31 faults in `tests/mutants/faults.d/tr-kept-3.toml`.
- **K6** at the join with tr-write, as agreed: `folders-made` with rights, `partial-run!` through sections.fs, `process-id`, `file-opens?`, `bits-join` for `limbs-or!`, `slab-open`. Done here: `epoch-seconds` (dates.fs, over `wall-clock`) in place of the three copies of `utime`; `all-dumped` (closure.fs) in place of two loops.
- **K7** in ELAB.md: such files may be deleted. The two renames go with `partial-run!`.
- **K8** done: `(UTC)` in the report, and said in ELAB.md. **K9** done (`more?`, `out`).
- **K10** done as proposed (`lf-whnf-asked-over?`); the number stops at 65.
- *Ways out:* `rows-said` no longer swallows Ctrl-C.

General helpers written: `caught` and `user-interrupt` (moved from library-plan.fs); `stat-owner`, `process-user`, `file-rights!` (src/lib/process.fs): no word gave the owner of a file, the user of the process or its umask.
