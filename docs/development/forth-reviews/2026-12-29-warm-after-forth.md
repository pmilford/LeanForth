# Forth review: `after` in `leanforth warm` (branch tr-warm-2)

Range reviewed: `139655586..16c43b6bb`, with a second look at `579986050..139655586`, the answers to the review of slice 1 (for the log: `579986050..16c43b6bb`).
Reviewer: the independent Forth reviewer (Opus 5.6), 2026-12-29. Read only; all runs in private clones.
Findings: 1 high, 0 medium, 6 low. **FIX FIRST** (H1).

## High

**H1. An example that nobody proved is answered `accepted`, with nothing told of it; also in an attempt without `keep` or `after`.**

    import Init
    #guard_msgs(drop warning) in
    example : 1 = 2 := sorry

| | status | report |
|---|---|---|
| `warm` at 139655586, before this branch | `not-proved` | `example`, not proved |
| `warm` at 16c43b6bb | **`accepted`**, 0 | **no declaration**, and no message |

`elab --kept` says "example: accepted; NOT PROVED: depends on sorryAx". The same with `set_option internal.cmdlineSnapshots true` before the example. A *proved* example under `#guard_msgs in` is lost as well (`accepted` 0 in place of 1).
So a plain text, without any trick, loses what C should judge, and WARM.md says: take only `accepted` for a success. The kernel's verdicts themselves are not touched.

Why, `src/cli/warm-marks.fs`:
1. `#guard_msgs in COMMAND` calls `elabCommandTopLevel` again for the inner command (Lean/Elab/GuardMsgs.lean:200; so does PostprocessTraces/Basic.lean:217). `command-hook` marks with the inner Syntax, which is no command of the text.
   With the option, Lean keeps no Syntax of its commands at all (Lean/Language/Lean.lean, `minimalSnapshots`).
2. `of-the-text?` then takes "in no command that I know" for "not the file's". It is asked in every attempt.

Repair, tried in a private copy: the mark is the outermost command's; and an example is left out only when its command is *known* to be of an earlier text and not of this one.

    : command-hook ( stx cmds ctx ref w -- r )
      task-mark @ if mk mk-process @ execute exit then
      4 pick task-mark !  mk mk-process @ execute  0 task-mark ! ;
    : commands-into ( snap memo -- )
      {: m :}  1 1 m memo-once ?room  first-command begin
        true over 1 ctor-get 0 m memo! ?room  next-command dup 0= until drop ;
    : text-commands! ( snap -- )     \ mk-earlier: a new /memo, freed in mk-free
      mk mk-text @ ?dup if mk mk-earlier commands-into then  counted mk mk-text ! ;
    : commands-known ( -- )
      mk mk-commands memo-live? if mk mk-commands memo-count if exit then then
      mk mk-text @ mk mk-commands commands-into ;
    : held-in? ( x memo -- flag )
      dup memo-live? if 0 swap memo@ dup if nip then else 2drop false then ;
    : of-the-text? ( cinfo -- flag )
      0 mk mk-added memo@ 0= if true exit then
      commands-known  dup mk mk-commands held-in? swap mk mk-earlier held-in? 0= or ;

With it both cases say `not-proved` again, alone, kept and gone on from, and nine pairs with such examples (put in, taken out, changed, moved, made by a macro) equal the text alone.
With it `tests/cli/elab.fs` passes, and the 57 texts in a chain equal the texts alone (one first answer differed in `keptNotUsed` alone: another copy had written the file of kept proofs). The real part `after` was not run with it.
Tests to add: both cases alone, kept, and gone on from; planted faults for each of the two rules. The unit double should have a command that runs another one.

## Low

- **L1. A text that itself sets `internal.cmdlineSnapshots true` is gone on from wrongly.** With that line first, the same text and one more theorem, `after` it, is `rejected`: "invalid 'import' command", while alone it is accepted.
  Wrong only towards refusal. Repair: do not keep a text of which a command's Syntax is missing (a scalar in field 1; `goable?` can ask, all tasks are done there). `-D internal.cmdlineSnapshots=true` is harmless.
- **L2. A kept attempt gets 1.5 s more than it asked for.** `#eval IO.sleep 2100` with `"seconds":2`: `limit` without `keep`, `accepted` and kept with it. `base-made` (`src/cli/warm-attempt.fs:232`) waits `question-ms base-grace +`, and
  `seconds-left` gives one second at least. WARM.md: "the most that one attempt may take". Let `own-answer` refuse when its time is over, so that the grace is for the way only.
- **L3. "`after` costs nothing when it cannot be done" is not quite so.** Naming an attempt that is gone, or was not kept, begins at the start file, and as `keep` is then true unless said otherwise, the whole chain that was there is given up.
  Seen: g, b kept; `after` a, which was gone; then g and b are gone too. The same after a stopped attempt whose id is named next. One sentence in WARM.md.
- **L4. An attempt with another header has no `"kept":false`:** the short answer `other-imports` has neither member, WARM.md line 130 says it has. Correct the sentence.
- **L5. Faults of mine that no test sees.** (a) `handed-down` passes 0 steps on in place of one less: every attempt then goes on from the first of the chain. `tests/cli/elab.fs` and the real part `after` pass (0 failures), and the chain is worth nothing.
  A test: a step `sleep 3000` that is unchanged, three attempts deep, and `ms.elaborate` below 3000 (by hand: 3878, then 768, 250 and 230 ms). (b) In the unit test alone: `ms.cpu` without what the kept process itself used; the time that is left given whole;
  no grace for each step; `ap-kept` of the attempt before told for one that was lost; `ks-broken?` not asked.
- **L6. Time over the limit when a process of the chain hangs:** with the second one stopped by a signal and `"seconds":4` the answer (`limit`, everything made again) came after 9.1 s. WARM.md could say that the grace grows with the chain.

Seen and not of this branch: a task that never ends (`IO.asTask`) makes an attempt `limit`, alone too, where Lean ends at once with 0.

## The answers to the review of slice 1: closed
Read at 139655586 and in use here. M1: `slab-clear`, sizes flat over 200 attempts below. M2, L2: `catches?`, plain files only. M3: the limits are tested in both processes. M4: `text-at=` in `texts.fs` with `texts-index`; `user-interrupt`.
L1: `helper-ask` has a limit (my fault in `poll-room!` is caught). L3 to L6: tests or WARM.md. `tests/cli/warm-request.fs` no longer runs on 0.7.3; the reason given in `hosts-excluded.ratchet` is right (no `stat` there, and `warm` is refused there).
`term-sum.fs` and `judged.fs` read as Forth: no finding; what they mean for trust is the other reviewer's.

## What was tried and holds
- **Answers equal to those of the text alone.** 57 texts (first, middle and last line, insert, delete, comments, doc comment, blank lines, characters of several bytes, `namespace`, `open`, `open in`, `set_option`, `pp.all`, notation made and changed, macro, `variable`, `universe`, attribute,
  instances, structures with `deriving`, recursion, `mutual`, private, `sorry`, axiom, a name twice, an error made and repaired, a cut text, an empty one): 57 pairs each from one kept text, 57 in a chain, 114 in a chain in random order. 31 more on output, examples, `#exit`, comments opened and closed.
  Compared: status, code, messages with places, printed text, each declaration with axioms and `checked`. **259 pairs, none different** (the last nine, with examples under `#guard_msgs in`, on the repaired copy: H1). In a chain each ninth begins at the start file. An attempt took 1.2 to 1.35 s with `after` and 2.3 to 2.7 s alone (`import Init`, busy machine).
- **Processes.** One for the start file and at most eight kept, one chain; a not-kept attempt adds none. A new kept one ends what was after its base; `end`, the end of the input, Ctrl-C (to one or to all) and signal 9 to the clean process end them all: none one second later.
- **200 in a chain:** never more than nine processes below the clean one; begins again after each eight. **200 that go on from the same:** first ten 1.07 s, last ten 1.03 s. Private memory of the clean and the first waiting process unchanged (1003 and 1057 MB), at most 60 descriptors allowed.
  The memory of the whole system went up and down by 4 GB with other people's programs, so I cannot say how much a chain holds.
- **Going on from** a rejected text (then right again), a stopped one, one with another header, one that is gone, one never named, one that ended itself; two from the same one, kept and not. A looping, sleeping or ending attempt leaves its base as it was. Signal 9 to each process of a chain of three: the next attempt is accepted from the
  start file, or, when the first waiting process is gone, after one answer `limit`.
- **Memory limit of a continuation:** 640 MB asked for is given under 4096 and refused under 200 (`fault`).
- **Tests run:** `tests/lib/{helper,process,copies,texts}`, `tests/rt/tasks`, `tests/bridge/term-sum`, `tests/cli/{warm-request,elab}` on gforth 1.0.0, the four libraries on 0.7.3: status 0.
- **My faults:** 19 that were well aimed, 8 caught. Of the 11 others, `internal.cmdlineSnapshots` not set is seen by the real part `after` (33 failures with it and the fault of L5 (a)); four change nothing that an asker can see; six are in L5.

## Reuse
Searched `LIBRARY_WORDS.md` and `src/` for a search in a slab by value (`base-of`), for marks on tasks, for a chain of processes: none there. `helper.fs` serves the chain unchanged but for three small words, so the pair is a true library now. `check-duplicates.py`, `check-lib-callers.py`: clean.

## Forth style
`forth-metrics.py` on the seven files: 294 words, 54% of one or two lines, 45% of three to five, none longer, none without a stack comment, no `VARIABLE`. State is in context records with teardown. `warm-attempt.fs` has 76 words and three subjects now (answers and questions, the chain, the hook); fit to be parted at the next change.
`attempt-asked` takes nine cells; a record of the question would be plainer, as `wa` already is one. The ratchet grew by `term-sum.fs` alone (one `CREATE`d table, read only). `check-portable-forth`, `check-layers`, `check-doc-links`: clean.

## Not looked at
`import Mathlib`, dear proofs, `--jobs` above 1, the parts `same`, `closed`, `stated` and `ends` of `elab_warm.py`, the seconds in WARM.md, `closed` against other processes of the user. Trust needs its own review; H1 concerns it.

## Answered
By the author, on the branch; no reviewer has seen it.
- **H1** taken, with the reviewer's repair: the mark is the outermost command's, and an example is left out only when its command is known to be of an earlier text and not of this one. What cannot be placed is told, and in a process of one text nothing is left out. Tests: both rules with the double of Lean's front end; with Lean's own code (part `within`) ten forms (`open`, `set_option`, `#guard_msgs`, `variable`, three of them nested in two orders, a macro of several commands, `mutual`), each with `sorry`, a wrong proof and an axiom, alone and going on, against `elab --kept`. Faults `marks-inner-command`, `marks-unknown-dropped`, `marks-earlier-lost`.
- *Added at the coordinator's word:* `declarations` in each judged answer says how many declarations and examples the kernel accepted; an accepted text with none has a `note` that nothing is proved (faults `warm-nothing-untold`, `warm-declared-unread`). So a text whose only error `#guard_msgs(drop all)` hides, which Lean accepts too, shows it.
- **L1** taken: a text of which a command has no Syntax is not kept (`text-known?`; fault `marks-bare-kept`).
- **L2** taken: a kept attempt whose time is over is answered `limit` and not kept (fault `after-time-over`).
- **L3, L4, L6** taken as text in WARM.md.
- **L5:** (a) a test that sees how deep an attempt goes on (fault `after-first-always`). (b) Tests for the kept process's own processor time and for the time that is left (faults `after-own-work-lost`, `after-time-whole`); the reset of `ap-kept` is gone, as it is read only from an answer that came. Tests for the grace of each step and for `ks-broken?` (faults `after-no-step-grace`, `after-broken-kept`).
- The parting of `warm-attempt.fs` into three files is not done here.

# Second look (2026-12-29)

Range: `16c43b6bb..692be89e5` (three commits), the same reviewer, read only, in a clone. Findings: 0 high, 0 medium, 4 low. **GO.** H1 and L1 to L6 are closed.

## The answers
- **H1 closed.** The repair is in as proposed, and what cannot be placed is told. Forty forms that `within` lacks, each with `elab --kept`, alone, kept, gone on from with `quick`, run again, and then taken out of the text:
  examples and theorems made by a macro of the file, by a macro of a macro, by an `elab` command, by `run_cmd elabCommand` and `elabCommandTopLevel` (also with the messages wiped); `set_option ... in` over a `namespace`, `open ... in` over a `section`; `deriving` that works, stands alone or fails;
  `mutual` with examples or theorems; a parser error in the middle, inside a proof and junk between commands; `#guard_msgs` twice, matching a warning, hiding one of two; `where`, `let rec`, `termination_by` with `sorry`, `private`, `opaque`, `native_decide`, `include ... in`, `#exit`.
  **None was called `accepted` where `elab` says not proved or an error.** 37 are equal at once. Two were `limit` at 60 s and equal with 400 s (N4). One differs in the name of an instance alone, `instInhabitedNat_start` for `..._try`: named after the start file, as WARM.md says.
- **L1** closed: the text with the option is `accepted` and `"kept":false`; the next one begins at the start file. **L2** closed: 2.1 s of sleep under 2 s is `limit`, kept or not. **L5** closed: tests and faults are there.
- **L3, L4, L6 as text in WARM.md: enough for each.** L3 says that the chain is given up and what to name; L4 no longer promises the member; L6 gives the numbers (4 s, and 1.5 for each step), and they fit what I measured.
- **An accepted text with nothing in it:** `declarations` 0 and the `note` came for `#exit` first and for a text of `#check` and `#print` alone.
- **Status 0 only after a run of the text alone:** read, and it holds. `answer-code` is the only place that writes the code of a judged attempt; a run that went on has `wm-steps` other than 0 and gets 2 in place of 0; with 0 steps the run is a copy of the first waiting process, which ran no attempt's code. In all runs no answer
  `judged` `after` had the code 0. That the trust reviewer's attack is closed was not tried again here: it is his to say.
- **Pairs again:** the 57 texts in a chain with `quick`, and nine with examples under `#guard_msgs in`: none differs from the text alone (but for the new names of the status).

## Low
- **N1. `"kept":true` for an attempt that is gone.** When the first waiting process is lost during the run alone (I ended it by signal 9 there), the answer is `limit`, `"kept":true`, and the chain has just been given up. Harmless, as the next one begins at the start file. Repair: `false wm wm-goable !` first in `helper-lost` (`src/cli/warm.fs:274`).
- **N2. Three faults of mine that no unit test sees:** `ms.cpu` without the quick run's part (`told-times`); `item-anew` left out of `tried-alone`, so that the run alone has the quick run's clock and its check too little time; `wm-goable` not reset in `tried-anew` (the case of N1).
- **N3. `declarations` and `partial`:** the schema says "none that is unsafe or partial", but `partial def pd (n : Nat) : Nat := pd n` alone is answered with 1 (its opaque constant). Correct the sentence.
- **N4. A `limit` during the first check of the imports' proofs comes again each time:** the stopped check keeps nothing, so the same text was `limit` in each of its four runs of 60 s. WARM.md could say: give more `--max-seconds`, or run `elab --kept` on it once and start `warm` anew.

## Run and not run
My faults: 10, 5 caught, 5 missed: three are N2, two change nothing that matters (a second run for another header; `declarations` told of a stopped attempt). `check-duplicates`, `-lib-callers`, `-portable-forth`, `-layers`, `-doc-links`, the ratchet: clean. Metrics of the five files: 329 words, none over five lines, none without a stack comment.
Not run: the branch's own parts of `elab_warm.py` and its planted faults (recorded by the author), 0.7.3, `import Mathlib`, `--jobs` above 1.
**A slip of mine:** QUIET was set at 09:00:54, and my runs went on until about 09:05 (one or two processes of `warm`, nice 10). What `warm-table j` measured in these four minutes may be too slow.

## Answered: the second look
By the author, on the branch.
- **N1, N2** taken: `helper-lost` says that nobody goes on from the attempt, and the reset at an attempt's begin is gone, as nothing else needed it. Tests for a waiting process lost during the run alone, for the quick run's processor time and for the second run's clock (faults `warm-lost-kept`, `after-quick-cpu-lost`, `after-again-old-time`).
- **N3** taken: the schema says that a partial definition counts. **N4** taken: WARM.md, at `limit`.
- Found by the branch's own checks after this look: `held-in?` of `warm-marks.fs` had the name of a word of `bridge/recheck.fs`; it is `marked-in?` now.
