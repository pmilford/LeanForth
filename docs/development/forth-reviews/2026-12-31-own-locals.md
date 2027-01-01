# Review of the locals taken out, tr-own-9

Range `a5e1db395..28c245033` (one commit). **FIX FIRST**, all small: H1 (a red test, older than this
commit), R1 and R2. Findings: 1 high, 2 medium, 5 low. **The change of form is right: I found no word that does something else
with the stack, the disk or the build record.** R1 and R2 block only by the project's rules on reuse and on locals.

## The equivalence

- All changed words read old against new, item by item, on every path. No difference in result. A `THROW` between
  taking and releasing leaks what it leaked before, no more.
- **Both versions side by side** (`review-locals/probe.fs`, `run.sh`): 47 names, opened and asked about in all three
  ways, with and without a list of packages (relative, whole, in `src`, below it, a folder, none, a dead link,
  `?`, `?!q`, the empty name, `/proc`, `/dev/stdin`, `@/one`, below DIR), a file changed in between, then
  `record-opened`, `opened-same?`, `asked-same?`, `opened-each`, `names-said`, and six renames.
  The output (about 340 lines) is the same but for file marks (times) and the order and number of `io-closed?` questions.
- Order: `opened-one` now asks for the mark before it makes the lasting name; `noted-here` asks `/proc` before it makes
  the text; `chunk-new` takes the seed last. None hangs on the other.
- `?members` with `?do`: ends as before, an empty object too (`json-next` never goes back).

## Your questions

1. **`renamed`: the record is the same in every case.** What is recorded is told by `io-acted`, still for both names, first
   then second, before any question. `io-closed?` only sets one bit ("something closed was tried"), the same for either
   name, and `writes-shut?` and what it calls write nothing. So nothing can go unrecorded; only `stat` calls are saved.
   The commit message says so. (To keep even the questions: `2over io-closed? >r 2dup io-closed? r> or`. Not needed.)
2. **Argument order: all callers are right.** `file-noted-as`: `noted-under`, `file-noted`, two tests. `rights-put`:
   `chmod` alone. Nothing in docs or scripts. But see L1: the new order of `file-noted-as` was not needed.
3. **`text-entry`:** right, tested (hit, prefix, longer, empty text, empty table, item below kept), one fault. Others do the same: R1. The page is missing: L2.
4. **Room for `stat`: accept both.** `src/lib` has no word that lends a buffer; `file-bytes#` (`partial.fs:204`) is private
   and opens the file, so it could hang on a pipe. The form is the house's own, 15 words in 9 files. A shared
   `stat-with ( c-addr u follow? xt -- x )`, xt `( st errno -- x )`, tried here, would leave locals in one place:
   work for the library package 9.4.12, not for this branch.
5. **`units.fs`: do not split, keep the old argument order** (L1): 3 deep shuffles in place of 4 and no changed interface.
   **Harder to read than with locals:** `opened-each`, `question-held-same?`, `opened-laid`; better forms in L3.
   **Over 25 tokens:** `lasting-name` 29, `mark-mine` 29 (were 51 and 32); `unit-read` is at 25. No need to split: each is a
   chain of early exits. No word is over five lines.

## High, not from this range

- **H1. `tests/cli/elab.fs` (`make test-cli-elab`) fails on the branch since `b33ee559d`**: it would have stopped the full run.
  Status 0 at `9816b0ec9`, `1cd7ad3b2`, `cd6fcc07e`; 1 at `b33ee559d` and every later commit I tried, this head too:
  `INCORRECT RESULT -> 2 true true` (`tests/cli/elab-runs.fs:690`).
  *Cause:* `tests/cli/elab-output.fs:398` runs `file-copy` in the test's own process. That sets `io-asks!` to `build`'s `asked-here`, and
  nobody takes it back. Later the code of a file in `elab-runs.fs` removes the store, and `below-dir?` reads a folder that is gone (throw -9).
  *The product is not touched:* there `file-copy` runs only in a copy, which ends after it.
  *Repair, tried, the whole file then passes:* `... ['] file-copy >string-execute 2drop  0 io-asks!`.
  Beside it `set-up` (`src/cli/elab-all.fs:583`) lets go of `bytes-wanted!` and not of `io-asks!`; add it for the same reason.
  That alone does not repair the test (tried).

## Medium

- **R1. `text-entry` has an older copy, and two more places go round its lack.** AGENTS.md: every existing copy is replaced in
  the same branch.
  - `src/present/print-forth.fs:106` `lf-pf-in?` is the same loop over the same kind of table:
    ```forth
    : lf-pf-in? ( c-addr u list -- flag ) text-entry 0<> ;     \ and  require ../lib/texts.fs
    ```
    Tried: loads, `tests/front/tactics/blocks-2/test.fs` passes. (`lf-pf-next` there is `text-next`.)
  - `src/cli/elab.fs:241` `seeds-told` and `src/cli/warm-request.fs:61` `text-among` put a text into two cells only to
    give `texts-index` its address. The sister word ends both, with that frame and the field `rq-sought`:
    ```forth
    : text-index ( c-addr u table -- i | -1 )
      0 >r begin dup c@ while text-hit? if 3drop r> exit then
        text-next r> 1+ >r repeat 3drop rdrop -1 ;
    ```
    Tried: the tests `lib/texts`, `cli/warm-request`, `cli/seeds`, `cli/build` pass. It raises the return-stack count of `texts.fs` (baseline), and
    needs its own test and fault. This half can be a plan row.
- **R2. Four words that this branch changed before keep locals without a reason**, though the commit's title says that they
  are gone (range `9816b0ec9..28c245033`): `file-opened` (`src/rt/io.fs:266`), `asked-metadata` (`io.fs:401`),
  `record-got` (`src/cli/build.fs:466`), `made-summed` (`src/cli/seeds.fs:194`). The new section 4 makes each a finding
  that blocks. Tried, `tests/rt/io.fs`, `cli/seeds.fs`, `cli/build.fs` pass (the return-stack count of `io.fs` grows by 6: baseline):
  ```forth
  : file-opened ( c-addr u mode -- fid ior )
    >r  2dup r@ shut? if rdrop 2drop 0 ior-closed exit then
    r@ if 2dup io-acted then  2dup bytes-wanted  r> cells open-modes + @ execute ;
  \ asked-metadata, last line:
    /stat allocate throw dup >r stat-result  r> free drop ;
  : record-starts ( k mod -- )
    >r  r@ mod-name @  swap item it-text @  r@ made-imports @  r> mod-record record-begun ;
  : record-got ( k -- )
    dup mod tuck record-starts  dup record-placed
    bd bd-final @ if drop else older-record then ;
  : made-summed ( k -- )
    ss ss-new @ seed-file >r  r@ string-text file-slurped 0= if
      r> string-text s" the dump did not write '" exit-fault cannot then
    2dup sum-of-text ss ss-made held+  drop free drop  r> dec ;
  ```

## Low

- **L1. `src/bridge/units.fs:195-202`.** `file-noted ( name xt )` and `file-noted-as ( xt name as )` now differ in order for no gain.
  With xt on the return stack the old interface stays, and so do its tests (tried with the old `tests/bridge/units.fs`, and the probe):
  ```forth
  : fn-told ( name-addr name-u xt -- )   \ the rest of the line: its mark, and what xt says
    >r  s"  " fn-put  2dup file-mark u>decimal fn-put
    s"  " fn-put  r> execute fn-put  s\" \n" fn-put ;
  : file-noted-as ( name-addr name-u xt as-addr as-u -- )
    2dup fn-new? if fn-named fn-told else 2drop 3drop then ;
  : file-noted ( name-addr name-u xt -- ) >r 2dup r> -rot file-noted-as ;
  \ build.fs: noted-under ( name-addr name-u xt s -- ), and in noted-here
    2>r believed  >r 2dup r> -rot 2r> noted-name noted-under ;
  ```
  Deep shuffles 3, not 4; return-stack operations 6, not 2. One baseline line changes either way: give the reason in the log's row.
- **L2. `docs/development/FORTH_LIBRARY.md:62` and "Tables of texts" (1764)** do not name `text-entry`: algorithm, cost, callers
  (`stage0-built?`, `?member`, those of R1), fault. Only the generated index has it. Name the helper `text-hit?` otherwise too:
  it differs from `texts-hit?` by one letter, two lines away.
- **L3. Better forms of the three words** (tried together: `units`, `actions`, `arms`, `build` tests pass, probe the same).
  ```forth
  : place-given ( i*x xt r k -- j*x xt r )
    over >r opened-place  swap dup >r execute  r> r> ;
  : opened-each ( i*x xt r -- j*x )
    dup rc-opened @ dup if array-size then  0 ?do i place-given 2 +loop 2drop ;

  : asked-place ( r k -- s ) over rc-asked @ pair-placed ;
  : answer-then ( r k -- s ) swap rc-asked @ swap pair-value ;   \ borrowed
  : question-held-same? ( r k -- flag )
    2dup answer-then >r  asked-place r@ string-text answered-now
    dup r> string-eq  swap dec ;

  : opened-laid ( piece names takes style a-addr -- )
    >r  r@ op-style !  rd rd-optional @ 0= and r@ op-takes !
    locals# swap - r@ op-locals !  r> op-piece ! ;
  \ opened+:  ... ?room  dup opened-where  opened-laid  depth rd rd-floor ! ;
  ```
- **L4. No test for a file whose name is `?` alone** (`question-line?`, `build-record.fs:280`; missing before too). My fault A passes
  `tests/cli/build.fs`. This line catches it (tried); it wants a planted fault beside it:
  ```forth
  T{ s" ?" question-line?  s" ?=" question-line?  s" x?=" question-line?  s" " question-line? -> false true false false }T
  ```
- **L5. The fault `noted-as-other-file` is weaker than it was:** it now passes the wrong name to the mark *and* to the sum, so a test of the
  sum alone would catch it. With L1's order: `old` `if fn-named fn-told else`, and the mark alone taken of the other name.

## Faults of my own

| Fault | Caught by |
|---|---|
| A `question-line?` without the length | **nobody** (L4) |
| B `below-sources$` asks the given folder twice, never the real one | `tests/cli/build.fs` |
| C `renamed` never asks about the first name | `tests/rt/io.fs` (the test then reads an error that is not there and stops) |
| D `either-in?` looks one way only | `tests/cli/build.fs` |
| E `?members` stops after the first member | `tests/cli/packages.fs` |
| F `chunk-spanned` does not move the cut | `tests/bridge/ahead.fs` |

All 9,311 planted faults of the repository still find their text exactly once; the renewed ones say the same as before, but for L5.

## Reuse, style, re-entrancy

- **Searched:** `LIBRARY_WORDS.md` and all of `src` for `text-at=`, `texts-find`, `texts-index`, loops over counted texts, `stat` buffers and words that
  lend room; the last 12 branches for another `text-entry`: none. `check-duplicates.py`: 192 known groups, none new (it does not see
  `lf-pf-in?`: other tokens, same loop). `check-lib-callers.py`, `check-file-words.py`: clean.
- **Metrics** (`forth-metrics.py`, 11 files): 1,323 words; 60% of 1-2 lines, 39% of 3-5, one of 6 (not of this range); none without a stack
  comment; 195 locals, 101 deep shuffles. `check-forth-quality.py`: the ratchet holds.
- **Words with many items:** `opened-one`, `question-held`, `line-held` take 5 or 6, given by `units-files`; `opened-laid` 5. No finding.
- **State:** no new global. **Portability:** no new host word. **Trust:** no kernel word touched, no way from unchecked to accepted.

## Run, not run

Run on Gforth 1.0.2, one process: `lib/texts`, `rt/io`, `rt/region-write`, `bridge/units`, `bridge/ahead`, `cli/packages`, `cli/build`, `cli/elab-all`, `text/actions`;
the first four and `cli/packages` on gforth-fast too. `cli/elab` passes with H1's repair of the test, tried on this head. Not run: the author's
faults, `elab_build.py`, coverage, Gforth 0.7.3 (not installed here), any suite, Mathlib. Trials and probes: `.claude/work/own/review-locals/` (three private clones).

# Answers (28c245033..2f3ccfa00)

- **R1, whole.** `text-entry` and the new `text-index` are the library's two searches for a text itself. Gone: `lf-pf-in?` and `lf-pf-next` (print-forth.fs),
  `text-among` and the field `rq-sought` (warm-request.fs), the two cells in `seeds-told` (elab.fs). `text-among?` of bytes.fs stays: its table
  is one of address and length pairs. Test, fault `text-index-from-one`, page.
- **R2.** All four as you wrote them. Left in the words of this branch: the room for `stat` in `name-answer` and `list-long?`.
- **L1.** The old argument order is back. units.fs: 3 deep shuffles (2 before), 6 return-stack operations (2).
- **L2.** Table and section of FORTH_LIBRARY.md name both words, cost ("not timed"), callers, faults. The helper is `entry-is?`.
- **L3.** `opened-each` as yours. `question-held-same?` with your `asked-place` and `answer-then`, but without the return stack, as the count of
  build-record.fs would grow. `opened-laid` stays mine: yours adds 5 return-stack operations to open.fs, whose count holds now.
- **L4.** The test line, and the fault `asked-mark-alone`.
- **L5.** `noted-as-other-file` takes the mark alone of the other name.
- **The hook (coordinator).** `file-copy` clears both hooks when the file has run (`none-noted`); `ended-how` catches every end of it. The line
  in the test is gone again; the fault `file-hooks-left` is judged by tests/cli/elab.fs.
- Style baseline of io.fs: 24 return-stack operations (18), for `file-opened` and `asked-metadata`.

# Second look

Range `28c245033..3fe326c3c` (three commits). **GO.** Findings: 0 high, 0 medium, 2 low, neither needed before the long runs.

## 1. My findings

| Finding | Answer |
|---|---|
| H1 | **Repaired**, in the source rather than in the test: `file-copy` gives both hooks back (`none-noted`). `tests/cli/elab.fs` passes here. Fault `file-hooks-left`. (`set-up` still leaves `io-asks!` alone; with `none-noted` nobody needs it.) |
| R1 | **Repaired**: `lf-pf-in?`, `lf-pf-next`, `text-among`, the field `rq-sought` and the frame of `seeds-told` are gone; `text-index` has tests, a fault and its text on the page |
| R2 | **Repaired**: all four words |
| L1 to L5 | **Done.** `entry-is?` with `3dup` is better than my `text-hit?`; the new `noted-as-other-file` again takes the wrong mark alone |

## 2. The same behaviour on every path

Read old against new, item by item; no difference found.

- **`none-noted` loses no line of the record.** The names are written into the units' text while `run-there` runs (`units.fs`, `files-opened$ put`).
  After `ended-how` the copy only makes its message from that text and opens nothing. When `ended-how` itself stops, the copy ends.
- `place-option`: the option's value is taken only when the name fits; a missing value still ends in `usage`; `--source`, `--packages`, the seeds' options, `-o`
  are asked in the old order.
- `dir-answer`: same questions, same order. `met-first?` sets the mark again when it is set already: no effect.
- `record-got`, `bd-free`, `build-flag`, `j-module`, `j-package`, `j-packages`, `.package`: same order of output and release.
- `question-held-same?`, `opened-each`, `noted-here`: my probe of the first look (47 names, six renames, with and without a list) gives the same as `28c245033`.

## 3. The two baselines: accept both

- `src/bridge/units.fs`, return stack 6 (was 2), deep shuffles 3 (was 2): accept. Two locals lists went for it, and the interface stays as it was.
- `src/rt/io.fs`, return stack 24 (was 18): accept. `file-opened` needs the mode three times, and the return stack is where section 4 puts such a value.
- **S1 (low), a better form for the other half.** `finally` needs no return stack (the count is then 22), and frees the room also when `stat-result` throws, which
  neither the old nor the new form does. Tried, `tests/rt/io.fs` passes:
  ```forth
  /stat allocate throw  ['] stat-result [: free drop ;] finally ;
  ```

## Left

- **S2 (low).** Over 25 tokens still: `asked-metadata` 31, `lasting-name` 29, `made-summed` 26. All are chains of early exits or one straight line; I would leave them.

## Faults, runs

Mine, clean control passing: the package's name left out of `.package`, an odd spelling answered "nothing there", the name taken for the answer in `answer-then`: 3 of 3
caught by `tests/cli/build.fs`. The author's `noted-as-other-file`, `asked-mark-alone`, `text-index-from-one` and `file-hooks-left`, run here: 4 of 4 caught. All 9,314 planted faults find their text once. Passed here on Gforth 1.0.2: `lib/texts`, `rt/io`, `bridge/units`, `cli/seeds`,
`cli/warm-request`, `cli/packages`, `cli/elab`, `cli/build`, `author/author`. `check-duplicates`, `check-lib-callers`, `check-file-words`, `check-forth-quality`: clean.
No new global. Not run: gforth-fast, Gforth 0.7.3, coverage, `elab_build.py`, `tests/front/check_registry.py`, any suite.

## Answer to the new style checks (19:12), for the look at 3fe326c3c..HEAD

- units.fs: the xt that says the rest of a line is a field of the record /fn (fn-says); file-noted-as takes it on top.
  Return stack 2, shuffles 2, as on batch 8.
- io.fs: file-opened and shut? take the mode below the name; shut-to-write? tells the act; io-prim-handle-mk lost its
  locals on the way. asked-metadata's last line is stat-asked, with finally (S1). Return stack 18, as on batch 8.
- region.fs: compacted-region-read split, read-unkept is its second half; the order of the questions is the same.
- build.fs: noted-under has one rot more, for the new order of file-noted-as.
- Nothing stays over the checks of tr-style-locals 9ade98c76 (run on a private copy: "ratchet holds"), so no
  "Ratchet, accepted:" line is asked for. Over 25 tokens from before, within the count: lasting-name 29, made-summed 26.
- Faults renewed: final-opened-not-told, io-open-act-untold, noted-as-other-file, io-closed-mode, opened-below-dir; all 9 reached ones caught.

# Third look

Range `3fe326c3c..f07d9f039` (one commit, asked for by the lead of batch 9). **FIX FIRST**, for one thing of form in `units.fs` (T1);
no error of behaviour. Findings: 0 high, 1 medium, 1 low.

## The same behaviour

Read on every path, and both versions run side by side (`review-locals/probe2.fs`, `run2.sh`): nine names in all five modes with every hook
printing (closed, answered, there, gone, a folder, the empty name, `~x`), a THROW out of `bytes-wanted`, both kinds of metadata question, and a
THROW while a line is written. The output is the same, the order of the questions too.

- **io.fs.** A name that is closed is still not told as an act; an open one is told, then wanted, then opened. `io-prim-handle-mk` lets go of its name as
  before; a THROW in the middle still leaks it, as before. `stat-asked` now frees its room on a THROW too: better than before.
- **region.fs.** Nothing is less checked. `code-has?` comes first, then what is kept, then `kept-only`; `read-new` and `?keep` are untouched, and they alone see
  a bad or cut file. `tests/rt/region.fs` passes (my probe did not get as far as reading a region, so this rests on that test and on reading).
- **units.fs.** The field is right in every caller: both words set it just before the line, and it is fetched before the word runs, so a file noted
  inside that word does no harm. After a THROW an old word stays in it, but nobody reads it before it is set again.

## Better Forth, or only shorter?

`shut-to-write?`, `read-unkept`, `stat-asked` and the mode below the name: **better**. `fn-says`: **only fewer stack words.**

- **T1 (medium). `src/bridge/units.fs:131`, `fn-says` is a register.** It carries one argument from `file-noted-as` to `fn-told`, two calls further on, and says nothing
  afterwards. Section 2 of the style guide: never use a variable as a register to pass values between words. That it lies in a context record makes it
  safe, not good; the version before (`3fe326c3c`) was better Forth with worse numbers.
  *Better than both, tried:* pass no word at all. The caller asks whether the name is new and then gives the text:
  ```forth
  : fn-marked ( name-addr name-u -- )
    s"  " fn-put  file-mark u>decimal fn-put  s"  " fn-put ;
  : file-noted? ( name-addr name-u as-addr as-u -- name-addr name-u true | false )
    2dup fn-new? if fn-named  2dup fn-marked true else 2drop 2drop false then ;
  : noted-ended ( c-addr u -- ) fn-put  s\" \n" fn-put ;
  : file-opened ( name-addr name-u -- ) 2dup file-noted? if 2drop s" -" noted-ended then ;
  \ build-record.fs
  : opened-summed ( name-addr name-u -- ) 2dup file-noted? if hashed-file noted-ended then ;
  \ build.fs
  : noted-under ( xt name-addr name-u s -- )
    dup >r string-text file-noted? if rot execute noted-ended else drop then  r> dec ;
  \ noted-here, last line:   2>r believed  -rot 2dup 2r> noted-name noted-under ;
  ```
  `file-noted`, `file-noted-as`, `fn-told`, `fn-noted` and the field go. `units.fs` stays at return stack 2 and shuffles 2, as on batch 8; `build.fs` loses two
  return-stack words; the ratchet holds, no line "Ratchet, accepted" is needed. `tests/bridge/units.fs`, `tests/cli/seeds.fs`, `tests/cli/build.fs` pass.
  The whole change, with the two tests' own small `file-noted`: `review-locals/noted.diff`. To do with it: the page comment at `units.fs:54-59` and the faults
  on these lines. (Not the name `file-said`: `build-record.fs` has one, and the clash is silent until a run fails.)
- **T2 (low). No test that a closed name, opened to be written, is *not* told as an act** (`shut-to-write?`, `src/rt/io.fs:264`; missing before too). Harmless when wrong:
  one more `gone` line, and the module is made again each time. After `tests/rt/io.fs`'s line with `4 told-mode?` (tried, catches my fault K):
  ```forth
  T{ ' closed-b? io-closed!  1 told-mode? 2drop  0 io-closed!  io-refused-clear -> 0 }T
  ```

## Faults, runs

Three of mine: a mode cut to one bit (caught by `rt/io`), a new region not kept (`rt/region`), a closed name told as an act (K: **not caught** by `rt/io` nor `cli/build`, T2).
All 9,314 planted faults find their text once; `check-forth-quality`, `check-duplicates`, `check-file-words` are clean. Passed at `f07d9f039` on Gforth 1.0.2: `rt/io`, `rt/region`,
`bridge/units`, `cli/seeds`, `cli/build`. Not run: `cli/elab`, the author's faults, gforth-fast, 0.7.3, coverage, any suite. **Reuse:** no new general word; `finally` is the library's.
No new global; one new field of a context record (T1).
