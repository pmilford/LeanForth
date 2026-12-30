# Kernel and trust review: machine code, slice 3, the checker's own words

Range `5b14c87ef..a7cb30e77` (tr-native-3). Findings: **1 high (blocking), 2 medium, 2 low.** Verdict: **FIX FIRST**. The fault
is in the evidence; I found no wrong translation. With the setting that ships (`checker-translated?` false) no verdict is at risk.
Independent reviewer (Opus 5.6), 2026-12-29, read-only, own clones. This does not replace the owner's approval.

## Findings

**H1 (high, blocking). The comparison of single calls compared machine code with itself.** `tests/support/both-ways.fs:18`:
`of-ours` takes every file under `src/`, the generator's own too. So the generator's `given-back`, which the test had replaced by
`kept`, gets machine code that calls `kept` and *then frees the lists as before*. `changes` is empty, and `as-forth` (`:22`)
switches nothing back. Printed after line 34 of `words-both-ways.fs` (the newer head 6ed593a6b has the same mistake):

| | entries in `changes` | `lf-mconvert-no` runs as machine code before / after `as-forth` |
|---|---|---|
| as committed | 0 | yes / **yes** |
| repaired | 11,944 | yes / no |

With the author's own planted fault (`native-no-taken-for-yes`) and four wrong exports the committed comparison says "4 exports, 0
of them refused; **0 differ**"; repaired, "4 differ". The default test fails with that fault only by its count of refusals.
So "1.87 billion calls, none differs" (`MACHINE_CODE.md:93`) and "the comparison of calls says so" (`:98`) are not evidence.
The comparisons of whole reports (980 exports, 806 hostile declarations) do not use this file and stand. Repair:

```forth
: of-ours ( addr -- class )   \ as src-class of all-native.fs, which has it right: share one word
  addr>view dup if view>filename# loadfilename#>str
    2dup s" src/" search nip nip -rot s" src/lib/native/" search nip nip 0= and then
  if translated-word else threaded-word then ;
: coded-now? ( xt -- flag ) >body @ ways cell+ @ ways @ within ;
: as-forth ( -- )
  changes slab-count 0= abort" both-ways: nothing to switch back"  changes slab-count 0 exchanged-from
  ['] lf-mconvert-no coded-now? abort" both-ways: this copy is not Forth" ;
```
Run as written: it switches back, and its guard stops the committed version. Then run the evidence again on the final head, correct both documents, and let the planted fault be seen by the comparison itself.

**M1 (medium). "What this cannot show" (`MACHINE_CODE.md:100`) leaves out two things.** (a) The log makes every word longer than 9
cells, so words that the product splices into their callers are never compared as spliced. My fault in splicing alone (a spliced
word's return falls on) passes this comparison, repaired too; `rules.fs` and `test_native.py` catch it. (b) The environment's
scheduling and publishing words, which `check` uses with its default of several workers, are outside the 2,841 counted, and the
comparison runs with `--jobs 1`. Add both to the text, and one comparison with `--jobs 4` of a large wrong export.

**M2 (medium). Kept results rest on machine code for good.** The stores are separate (below), but with the word true a later run
believes rows that machine code made and nobody checked again. `ELAB.md:81` warns of ordinary runs, not of this: say it there.

**L1 (low). A run record does not say that machine code ran.** `check --record R --machine-code` writes `"mode":"final"`, the
"evidence of one check" (`src/import/run-record.fs`), without it. Add the field, or refuse the pair.

**L2 (low). No test guards the comparison.** See `as-forth` above; the same guard belongs wherever `given-back` is replaced.

`check --snapshot` did not tell the way either: M1 of the Forth review, answered in dd1b6f041; not looked at again.

## What I ran in its place (repaired: really Forth against machine code)

| what | result |
|---|---|
| calls compared: 957 exports, 565 refused, and random calls (10 rounds a part) | 1,458,852,288 calls, **0 differ**; the default test also on 6ed593a6b: 24,885,534, 0 differ |
| the product's code without a log, *all writable memory* compared after the check: 1,500 mutated exports, 240 exports | outputs 0 differ; memory the same, 17 cases only on a second run (cells that change from run to run) |
| 4,380 words of kernel and core, each alone, 60 rows of random arguments | at least 22 differ. Of 18 I saw the values: junk below a THROW, or a junk index or address that reads or runs memory outside a table (`lf-log-limit-at!` stores by one: inferred, not traced). Weak evidence |
| 197 lines of unit tests, calls compared | 158 same, 29 differ, 10 gave no log. The kernel ones I followed up: threads, addresses, tests that fill a stack (machine code uses less). **Not all 39 followed up** |
| 15 faults of mine in the generator | each caught by `rules.fs` or `test_native.py`, most by both |
| stacks full, bad address, division by zero in threads; memory limits; code region cut to 60 KB | the same THROW codes; a refusal or exit 5; never "accepted" |

**1. Words not called.** By my count 107 kernel words are reached by no export and no unit test; 24 of them can refuse. Those are
short words without a branch that give a fixed refusal or free a record. Among the 565 refused exports are: universes, positivity,
nested and mutual types, recursors, K, projections, quotients, literals, eta, unsafe/partial/opaque marks, postulates, name
clashes, parameters, forged `Nat` operations. Running out of steps is reached only by random calls.
**2. The comparison, repaired,** sees inputs, results, depth, order, exact flags and THROW codes. It does not see a write that
nothing reads (my memory comparison does) or spliced words (M1).
**3. Limits:** no path to "accepted" found. Signals I did not try.
**4. The switch.** With false, in one small file: 8,354 entries into machine code, 16 words entered while a checker word ran, all
callbacks of the command line, bridge or generator; no checker word, no library word. With true (set in a clone) the text and JSON
of plain, `--all --jobs 2`, `--kept`, `--trust-imports`, `--no-machine-code` and `--final` are truthful; `--final` ran as Forth.
**5. Kept proofs.** The store's name holds the mode: `--kept` and `--kept --no-machine-code` used different files, and `--final`
uses none. So a run with the checker as Forth does *not* believe what machine code checked. That is right.

## What stays unproved, and my recommendation to the owner

No proof exists that the translation is right; there are only comparisons on the inputs that were run. With the word true, about
1,550 more lines of Forth, Gforth's assembler and one exact build of gforth-fast must be right for a verdict of an ordinary run.
A mistake there could accept a false proof in silence; `--final` is the protection, as it loads none of it.

**Leave it off until H1 is repaired and the evidence is recorded again on the final head. Then I would switch it on for ordinary
runs, and never for `--final`, saved snapshots, or a result that is given to others as checked.** Reason: once really made, the
comparison found nothing, and the faults I planted do not get past the tests; what is left is small, and `--final` covers it.

## Style, reuse, state

`forth-metrics.py`: 416 words in 12 files, none over 5 lines; no style finding. Reuse: `check-duplicates.py` and
`check-lib-callers.py` pass; `of-ours` is a second, wrong version of `src-class` (H1). State: 28 globals, the generator's tables,
filled before the command begins; I found none that a check writes.

**Not run:** pinned Lean, signals, Gforth 0.7.3, `check --jobs` above 1 with calls compared, the tier, the author's recorded runs.
After a7cb30e77 the code region moved (dd1b6f041): not reviewed, only the repaired default test ran there.

## Answered

2026-12-29, by the author, on branch `tr-native-3`. No reviewer has seen these repairs yet. `checker-translated?` stays false.

- **H1.** Right, and the cause lies one step deeper. Gforth's `replace-word` writes a branch over a finished body, but the generator reads the notes made while the *old* body was compiled. So a word replaced before the translation got wrong machine code: here `given-back`, and in a test of mine a caller that gave garbage in place of 100. The product's source never uses `replace-word`; tests do. Such a word now stays Forth (`replaced?` in `body.fs`; tested, planted). `src-class` is one shared word (`tests/support/of-src.fs`).
  - The guard is `tests/support/two-ways.fs`, used by every comparison that switches back. The machine-code copy stops unless each changed word leads to machine code. The Forth copy stops unless none does, and then the whole code region is overwritten with an instruction that no program may run.
  - The comparisons of slices 1 and 2, each looked at: `rules.fs`, `both-ways.fs`, the random programs and the grid of runtime words now state how many functions ran as machine code in either run. The small words compared at each start must all have machine code, or nothing is translated (`small-made`). The 980 exports' scripts had recorded the way of each file already.
  - A wrong translation is planted for each comparison and seen by that comparison itself: calls, memory, whole reports, a splicing fault, and a copy that did not switch back.
- **M1.** (a) Words that the product splices are spliced in the comparison too, their log with them (`short-without?`); a fault in splicing alone is planted and seen. (b) Said in `MACHINE_CODE.md`; `test_large_wrong_export` checks an export of 1,320 theorems, 495 of them given a wrong proof, with `--jobs 4` both ways.
- **M2.** Said in `ELAB.md`, beside `--no-machine-code`.
- **L1.** The pair is refused, status 4.
- **L2.** The guard above.
- **Your memory comparison** is taken over as `tests/cli/test_memory_both_ways.py`. A second Forth copy shows which cells change from run to run, so nothing is excused by hand but the stacks, the code region and the changed first cells.
- **Found meanwhile:** `test_native.py`'s `test_small_region` had failed on `gforth-fast` since dd1b6f041 (it gave "no word was translated" in place of "no room"). `make test-native` runs that file on plain `gforth`, where its machine-code tests are skipped. Repaired, and `make test-native-fast` runs both Python files on `gforth-fast` now.
- **The 39 lines of unit tests** that differed or gave no log, each followed up with every call compared in order:

| what differs | files |
|---|---|
| nothing, or addresses only | store-growth, diagnostics, ndjson, environment, stage, macro, intlist, context, task-serial, json-write, verify, every-word, words, step-words, mvars, inner, ways, units |
| distance of an address to another block | session, add-decl (slab bytes) |
| what lies below a THROW code on the stack, which the standard leaves open | manifest, ir-reader, inductive, add-decl |
| a measured depth of the return stack, 15 cells against 14 | derivation-log |
| tests that fill a stack: equal up to its end, which comes at another depth | deep, catch-room, add-decl, mdata, ask |
| threads: two runs of Forth differ as well; the tests pass both ways | contexts, contexts-main, environment-tasks, env-import, task, task-overflow |
| your stopped clock breaks tests of the clock, both ways alike | cli/leanforth, stopwatch, dates, process |

For `ask` the calls are equal for 329 million records, up to the first full stack. After it two runs of Forth with return stacks of different size come apart as well: another order of freed memory, another number of calls, the same output.

**The evidence again**, at `48e6a8f98` with the word set to true in a private copy (after it no word of the checker changed, and in the generator only the place where `small-made` is asked):

| what | result |
|---|---|
| calls of single words: 957 exports, 565 refused, 100 rounds of random calls | 1,411,036,705 calls of 5,605 words, 0 differ; never called: 267 of the 2,841 words in the kernel's rule files, as before |
| all writable memory: your 1,500 mutated exports (1,288 refused) and the 957 exports | 0 differ |
| `check` of 980 exports as the product runs it | 980 equal, 547,035,499 steps both ways; by the reports' own word 980 ran as machine code, and none in the other run |
| 805 hostile declarations through `addDecl` | machine code, Forth and pinned Lean 4.35.0 give the same answers: 470 taken, 335 refused |

## Second look (2026-12-29, `a7cb30e77..b3e68b8cf`)

Findings: **0 high, 1 medium, 2 low.** Verdict: **GO WITH CHANGES**: M3 before `checker-translated?` becomes true; with false, as it
ships, M3 does not occur. H1, M1, M2 and L2 are answered; L1's answer brought M3.

**M3 (medium). With the setting true, `check --record R` of an export of 2 MB or more is refused**, though nobody asked for machine code:
"error: --record runs without machine code", no record. `COMMAND_LINE.md:545` says that it runs as Forth. `lf_long_check`
(`scripts/leanforth-run.sh:231`) returns early for `--save-snapshot`, not for `--record`, and `leanforth.fs:1139` then refuses. Repair,
tried: `--no-machine-code | --save-snapshot | --record | --env | *.lf) return 1 ;;`. Missing test: `LARGE` with `--record` and with
`--save-snapshot` in class `MachineCode` (`test_same_reports` leaves both options out).

**1. Is it now Forth against machine code? Yes, on every path.** Two faults cannot hide behind the guard: a list of changed words that is
lost or empty stops the run, and a word left out of it runs into the overwritten code (`hlt`) and differs. My own faults:

| fault of mine | named by | silent, and why |
|---|---|---|
| positivity always yes (`lf-blk-positivity`) | calls, memory, `check-block.fs` as machine code | `test_same_reports`: none of its exports fails on positivity |
| a rejected result published as accepted (`lf-cand-outcome@`) | calls, large export with 4 workers | |
| one more write that nobody reads | memory | calls, as documented |
| a spliced early return falls on | `rules.fs`, `test_native.py` | calls, rightly: only 6 places hold one, all in the LaTeX printer |
| slice 2: `<` made `<=`, small numbers and boxed ones | `test_il_native.py`, both | `il random.fs` sees the first alone |

The comparison of calls splices as the product does: 15,268 places against 15,259.

**2. "Only tests do that": true, and checked for every word.** In private copies with the setting true I compared each note, before the
notes are dropped, with the primitive that Gforth's own decompiler finds in the cell: 12,146 words and 166,385 primitives for `check`,
18,572 and 257,839 for `elab`, **0 differ**. Without the new guard the probe names a checker word that I had replaced. At the end of a
`check` and an `elab` run every one of those bodies was as it had been when translated (the main process only). In the product and in the
Gforth files I searched, `replace-word` is used by the generator alone.

**3. The moved region is sound.** It has a guard page behind it and is writable and executable, as Gforth's dictionary is. With room for
4 MB down to 60 KB two wrong proofs were refused as before, with 2 KB the run says "no room" and is Forth. A large wrong export gave
the same report, 495 rejected, with 1 and 4 workers, full and small region, both ways.

- **L3 (low). No address space for the region ends the run instead of going on as Forth.** `ulimit -v 350000`: "asm.fs:58 Cannot
  allocate memory", exit 5; `--no-machine-code` checks the file. It fails closed, but `ELAB.md` promises Forth when there is no room. Catch
  the refusal, or name `--no-machine-code` in the message. (The old place failed at that size too.)
- **L4 (low). "The checker ran as machine code" is also said when only part of it did** (60 KB region). That errs on the safe side, but
  the evidence of whole reports leans on that line. Put the number of translated words into `--json` and ask for it there.

**4. Yes, the default comparisons were enough.** I made the code of all words of the `check` entry at `48e6a8f98` and at the head and
compared it: 1,597,088 bytes, one differs, and that is the address of a word of my own probe. For `elab` one word of `elab.fs` was added,
none of the checker.

**5. The 39 lines.** I followed four explanations myself: `derivation-log` (stack depth) and `manifest` (junk below a THROW) by a trace of
the calls, `mdata` and `deep` (a stack filled on purpose) by the counts and the tests' source; all hold. Twelve of the files, the clock and thread ones among them, pass on `gforth-fast` and on
the suite's machine-code host. The other explanations I did not trace; `session`'s distance of addresses is plausible, not shown.

**6. Recommendation to the owner.** Once M3 is repaired, switch it on for ordinary runs of `elab`, `convert` and `check`, and keep it off for `--final`, saved
snapshots and run records; a result that you give to others as checked should come from `--final` or
`--no-machine-code`. What remains unproved is that the translation is right for inputs nobody has run: a mistake there could make an
ordinary run accept a false proof without a word, and with `--kept` later ordinary runs would believe it. I found no such mistake in 1.4
billion compared calls, and none of my planted faults in the checker's words passed all the tests, but that is strong evidence, not a proof.

Style and reuse: 422 words, none over 5 lines; `check-duplicates.py` and `check-lib-callers.py` pass; `src-class` is one shared word now.
**Not run:** the tier, pinned Lean, signals, Gforth 0.7.3, `--all` and `--kept` again, my long runs of the first look.

## Second look, answered (2026-12-29)

- **M3.** `lf_long_check` never chooses machine code for `--record`, nor for `--checked`, which had run it when `GFORTH` named `gforth-fast`. `test_what_others_rely_on` runs a large export with `--save-snapshot`, `--record` and `--checked`, unasked: no word of machine code, and the same as with `--no-machine-code`. Three planted faults.
- **L3.** `region-got`: where the system refuses the addresses, the region is one page, no word finds room, and the run goes on as Forth with the note `there was no room to make it`. Tested in `asm.fs` and by the product asking for 2^60 bytes. Under `ulimit -v` 350000 and 320000 KB, where the run had ended with status 5, it now accepts as Forth.
- **L4.** The line says how many words found no room (`the checker ran as machine code, but for N words that found no room; ...`). `--json` has `machineCodeWords` and `machineCodeWordsNoRoom` beside `machineCode`, in `check` and `elab`; the launcher's test asks for more than 7,000 words and none without room.
- **Found while running every command with the word true:** `check --olean` had `machineCode` in its JSON but no line in its text. It has it now, `--session` too.
- **The line names the runs for others** (`elab --final`, `--no-machine-code`), as you recommend. MACHINE_CODE.md, "Switching it on", has the texts that change with the word.

## Third look: `b3e68b8cf..c8b27211e`, 2026-12-29

**GO WITH CHANGES.** 0 high, 1 medium, 2 low. The owner has decided that the checker runs as machine code, with `--final` too; only
the change was judged. Cut short on request (tokens); what was not run is at the end.

**1. Each way does what its report says** (own runs, one small file with 3 theorems and an inductive type; a file with `sorry`; exports).

| way | the checker | seen |
|---|---|---|
| `elab`, `--final`, `--final --json`, `--final --jobs 2`, `--all --jobs 2`, `--final --all`, `convert` | machine code, said in text or JSON | 18,470 words, 0 without room |
| `--final --no-machine-code`, alone and with `--all` | Forth, said | same verdicts; the `--rested-on` list has no file of `src/lib/native` or `machine-code.fs` |
| `check`: large, `--olean`, `--snapshot` with a large export, `--machine-code` | machine code, said | |
| `check`: small, `--record`, `--save-snapshot`, `--checked` | Forth (no line; the manual says so) | `--machine-code` with `--record` or `--save-snapshot`: status 4 |
| plain `gforth`; `HOSTTYPE=aarch64`; an engine sum changed by me | Forth, said by `elab`; `check --machine-code` says why | same status |

`--final` still refuses `--trust-imports`, reports `sorry` as NOT PROVED with status 6, and says how many imported constants it checked.

**2. Kept proofs.** Two stores with two names. A second machine-code run believed 7 proofs of the first; the first `--no-machine-code` run
after them believed none and wrote its own; `--final`, with both stores there, checked all 119 constants itself.

**3. M3, L3, L4 are repaired.** `check --record` and `--save-snapshot` of a 2 MB export run as Forth without being asked. With
`ulimit -v` 320000 and 350000 the run says "there was no room to make it" and refuses the wrong export as before. The JSON has the number of
words without room. The author's `test_checker_launcher.py` (17, 1 skipped) and `test_machine_code_entry` pass here.

**4. Two faults of my own, seen through `--final`** (`elab_final.py --part verdicts`; without a fault 0 failures on both engines):

| wrong machine code for | on `gforth-fast` | on plain `gforth` |
|---|---|---|
| `lf-mconvert-answer`: always "convertible" | 2 failures: `FalseImport.lean` accepted | **0 failures** |
| `lf-axiom-bit`: every axiom allowed | 6 failures: `Sorry`, `Axiom`, `Forges` status 0 | not run (no machine code there) |

- **M4 (medium). At this commit the suite runs the `--final` tests only as Forth.** The three `test-elab-final-*` targets
  (Makefile:1440-1444) pass the suite's plain `gforth`, where no machine code runs, so the first fault passes them. The ADR (line 80),
  `OWNER_DECISIONS.md:2672` and `ELAB.md:83` say that both ways are tested in full, and name a section "Both ways" of `TESTING_STRATEGY.md`
  that is not there; `gforth-native.sh:3` names `make test-machine-code`, which does not exist. The owner asked for exactly this.
  The author's worktree has both, not committed: commit them, and show that this target fails with one of the two faults before the merge.
- **L5 (low).** `MACHINE_CODE.md:153` still says that `elab` itself refuses `--final` when words have machine code. That check is gone.
- **L6 (low).** `ELAB.md:84` says the report is the same but for its last line. With `--final` the number of files and their SHA-256
  differ too (2,277 against 2,258 files), rightly: the generator's files are among them. Say so, as people will compare the numbers.

Style and reuse: no word over 5 lines in the five source files measured; `check-duplicates.py` and `check-lib-callers.py` pass, nothing new.
**Not run:** the tier, pinned Lean, `test-machine-code` of the worktree, parts `number` and `lists`, signals, Gforth 0.7.3, a real
other processor, the second fault on plain `gforth`, a store forged by hand. The coverage classes of this change were read, not checked one by one.

## Third look, answered (2026-12-29)

- **M4.** `make test-machine-code` (suite `testcode`, both ways in the full tier) is committed since 75aa62d5b. The same reviewer ran its part `test-elab-final-verdicts` at ba2f115ca on machine code: with the fault "always convertible" `FalseImport.lean` ends with status 0, as text and as JSON, and the target fails; those two failures are not there without the fault.
- One failure was there with and without it, on every engine: a text given by the caller's pipe was read twice and came out empty. It came with the shorter waiting of the two halves and is repaired apart.
- **L5** is gone with the last texts of the branch. **L6:** ELAB.md says so.
