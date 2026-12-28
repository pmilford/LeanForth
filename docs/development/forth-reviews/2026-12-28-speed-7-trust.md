# Trust review of ADR 0030 as built (branch `tr-speed-7`)

Range: 6af22adfb..a393dcf5a, and in it only `src/import/pieces.fs`, `ndjson.fs`, `stage-records.fs`, `src/bridge/export.fs`, `session.fs`, `src/cli/elab-all.fs`, `src/core/terms.fs`, `src/lib/htab.fs`, `memo.fs`, `bounds.fs`. 2026-12-28.
Independent AI review, Opus 5.6, high effort. It does not replace the owner's yes, which the merge needs (import gate).

## Verdict: GO WITH CHANGES

Findings: 0 high, 1 medium, 4 low. I found no way by which `elab` gives the kernel something that the text way would have refused or stored otherwise, but for the size limit that the ADR names; and no axiom lost from a report. M1 is not reachable from `elab` today; it is one missing question, and I would have it in before the merge.

## Medium

**M1. `piece-lam` and `piece-forall` do not ask the binder kind, and a wrong one changes the kind of term.** `src/import/pieces.fs`, `piece-binder`.
The kind is added to the node's tag (`lam-head`, `core/compact-exprs.fs`: "info 0 .. 3, unchecked"). Tags: `fun` 5 to 8, `forall` 9 to 12. Asked directly:

    piece-lam with kind 3: stored tag 8, fun
    piece-lam with kind 4: stored tag 9, forall      <- accepted, another term

By text a number could not get there: only four words are read. Now the one guard is `info-ok?` in the walk (`src/bridge/expr.fs:219`). It works: kinds 4 and 255 were refused in made objects and in a forged module file. But the header of `pieces.fs` says "[import] code: it is untrusted and fails closed", and here it does not; nor does the header name the condition. A later caller, or a slip in `expr-shaped?`, would turn a `fun` into a `forall` without a word.
Repair, in the style of `name-in` (no reader's reason exists for it; "bad reference" is not one):

    \ A binder kind, 0 to 3, into the slot, unless refused before.
    : info-in ( outcome info slot -- outcome' )
      {: slot :}  over ok? 0= if drop exit then  nip
      dup 4 u< if slot ! outcome-ok else drop outcome-invalid then ;

and in `piece-binder` `info r binder-info info-in` in place of `info r binder-info !`. With a test that calls `piece-lam` with 4, and a planted fault for it. (Not compiled by me.)

## Low

- **L1. No planted fault for the walk's `info-ok?`.** I found none in `tests/mutants`. `tests/bridge/two-ways.fs` does catch it: I took the check away and one case failed.
- **L2. Limits and a full heap are not in the standing test.** The ADR's table has the row "more memory than the stage may use". My own sweep is right (below), but no test in the tree has it. Two faults of mine survived `two-ways.fs`: the outcome of `tuple-start` thrown away in `piece-list` (a full heap could then be told as `invalid`), and the outcome of `and-define` thrown away in `record-given`. Neither can let a constant in: the first is refused later, and the walk's numbers are always the next ones, so the map asks the heap for nothing. `trust-7-evidence/zz-limits.fs` can be taken in; it does not catch these two either, so a word on why they cannot matter is enough.
- **L3. After a refused `record-begin` the words still write their plain fields** (`name-part`, `bvar-index`, `proj-idx`, `literal-text`, ...). If a handler called one, it would be refused, but its own running record would be overwritten. Nobody does so. A line in the header is enough.
- **L4. The known difference stays:** a constant with more than about 65,000 levels is `full` by text and taken without. Named in the ADR and in the test. No wrong verdict follows from it that I can see; `--final` refuses such a constant.

## The questions

**Is each refusal of the text way there, with a test that fails without it?** Yes for these; F = I planted or removed it myself and the test failed.

| Refusal | Direct way | Test |
|---|---|---|
| anonymous name as constant, level parameter, projection type | `name+`, shared | F, each of the three |
| reference not given yet | `ref-in`, shared | yes (author's fault) |
| not UTF-8, name and string | `utf8-valid?` | yes (author's faults) |
| number beyond 32 bits: bound variable, projection, name | the handlers | F, each of the three |
| number beyond a cell | the walk | yes |
| before the metadata, or from a handler | `record-begin` | yes (author's faults) |
| first refusal stays, nothing after it | `member-in`, `piece-given`, `to-stage` | F, each of the three |
| handler's refusal | `export-deliver` | F |
| binder kind | the walk only | F for the walk; M1 |
| memory limit, full heap | the handlers | my sweep only: L2 |
| unsafe and partial marks, blocks, quotients, group marks | still text lines | unchanged |

**mdata**: the walk drops it for both. **Empty level list**: number 0 is told apart from "not made" (-1); F.

**`--final` by text?** Yes. With a mark in `bx-direct`: 0 direct steps in a final run of one file and of a list of two, 310 in the ordinary run of the same file. The judging process has the switch, not only the one that read the option.

**D1 to D8 kept?** Yes, by reading and by the runs: one set of handlers (D1); shared look-ups (D2); the walk's own number (D3); one table chosen once and let go after a THROW (D4); list first, then record, -1 for unset, and the words take a stage (D5); one shared entry that counts once (D6); declarations as lines (D7); `staged-cinfos` and the session's base by text (D8).

**`core/terms.fs` and the library.** Each changed read is the same text with `exit` turned into `else`; the questions `store-at?`, `lf-tin-valid?` and `store-count-valid?` are where they were, and the root's check is untouched. `tests/core/words-in-place.fs` compares the code of every such word with its call (read, not run by me). `htab-find` asks the same hook with the same three items. `memo-hash` and `cells=` against their old forms: 100,000 random keys and 100,000 random pairs each, lengths from -2, on Gforth 1.0.0 and 0.7.3: no difference.

**Kept proofs.** Alike, and rightly. A store's key holds the source of LeanForth, so rows of the older program are never read by the new one (tried: "another LeanForth, or other seeds, wrote its file"). `--final` neither reads nor writes rows, so all rows of one program come from the direct way. The store written by the program before the change and by this one for the same file differ only in that key and in the check sums over it; the rows are equal byte for byte.

**An axiom lost?** No. Axioms under mdata, in a `let` value, as an argument, in the statement, through another theorem, and through a module's theorem: each is named. A false axiom `look` + number 5 beside a true theorem `look` + text "5" and one named "look.5": three different constants; `False` came only from the first, reported as NOT PROVED. (All three are printed `look.5`, as before the change.)

## What I ran

Private clones only, at a393dcf5a and at 6af22adfb (before), at most three at once, seeds read-only.

1. **34 forged module files** and the sound one: a module built by Lean, then changed in single fields: bad UTF-8, NUL, string length, anonymous and wrong names, binder kinds 1, 3, 4, 255, bound variables 7, 2^32, 2^62, projections 0, 2^32, other structure, level lists and levels of a wrong shape, parameters dropped, another theorem's proof, safety marks 1, 2, 3, 200, a name as a type. Each three ways: plain `elab`; `tests/bridge/two-ways-run.fs`, which stages every step both ways and compares bytes and refusals; `--final`.
   No step differed, and the plain report was that of the two-ways run in all 35. About 310 steps each, but none in the four that end before the kernel is asked (`bvar-2^32`, `bvar-2^62`, `levels-scalar`, `type-is-name`: "internal fault", status 5).
   Accepted were only those that are still true or unused: kinds 1 and 3, NUL in a binder's name, the wrong length field, the safety marks of an unused definition.
   `--final` words some reports otherwise and is stricter with an unused damaged constant (safety 3, 200: status 4). That is not from the text, as both ways were equal in one process.
2. **A Lean file whose code builds 59 declarations, most of them odd,** through `addDeclCore`, and the same with Lean's kernel check off: 6,112 and 6,107 steps, none different. The reports are word for word those of the program before the change. Nothing false was accepted without its axiom.
   `--final` of both ends with status 5, "the file's process did not say all that it declares"; for the first file I ran it before the change too: the same.
3. **Limits:** 120 memory limits on each of two kinds of stage: outcome and bytes equal. Each of the first 59 heap requests refused, both ways: right or `full`, nothing else.
4. **16 faults of my own:** 11 caught. Survivors: the two of L2, M1's (a kind cut to two bits, the same thing for the walk's kinds), and two that change nothing: the record not cleared (each word fills all that its handler reads) and `level-valid?` not asked (a known level is valid).

## Not checked

The other commits of the branch (`region.fs`, `seed-read.fs`, `bytes.fs`) beyond what my forged files pass through; the author's recorded runs and suites; Mathlib; `--trust-imports`; several jobs but for one list of two files; the coverage run; Gforth 0.7.3 but for the two library words.

## Answered

By the author, in the commit after this review on tr-batch-3, which no reviewer has seen.

- **M1** taken: `info-in` asks that the kind is below 4, before it is put into the record; the header names the condition. Tests with 3 (taken), 4 and -1 for `piece-lam`, 3 and 4 for `piece-forall`. Faults `pieces-binder-kind-unasked`, `pieces-binder-kind-fifth`. One small theorem over Mathlib (`linarith`) costs the same: 167.507 and 167.513 G instructions, the report equal.
- **L1**: fault `walk-binder-kind-unasked`, with a test that asks `expr-shaped?` itself, as the piece's own question would now hide the walk's.
- **L2** taken in a small form (`tests/bridge/two-ways.fs`, together under a second): 12 limits on each kind of stage, both ways equal, some ok and some full; each of the first 39 heap requests refused, each way ok or full. Why the two surviving faults cannot matter stands in ADR 0030, "The standing test".
- **L3**: not only said but repaired, with L1 of the Forth review (`slot-in`, `pair-in`).
- **L4** stays as it is, named in the ADR and in the test.

## Second look, 2026-12-28: 67ff12dc9 on `tr-batch-3`, for trust and Forth

**GO.** Every finding of both reviews is closed, and nothing in the change opens a new way in. One low remark on a test (N1). The owner's yes for the merge is still needed.

| Finding | Answer | |
|---|---|---|
| Trust M1, binder kind | `info-in` asks `u<` 4 before the write; the header names the condition; tests with 3, 4 and -1 | closed |
| Trust L1, fault for the walk | `walk-binder-kind-unasked`, with a test that asks `expr-shaped?` itself | closed |
| Trust L2, limits and heap | 12 limits on both kinds of stage, 39 refused requests in a fresh one, with proof that some end ok and some full; the two harmless faults explained in the ADR | closed |
| Trust L3, Forth L1, a running handler's record | `slot-in` and `pair-in` write only after an ok; compared byte for byte | closed, see N1 |
| Trust L4, 65,000 levels | stays, named | as agreed |
| Forth L2, empty comparisons on the base | the base has the constants, and `both` asks that the base gives the fresh stage's outcome | closed |
| Forth L3, L4, L5 | one cell short; keys that differ in the second cell; the library page | closed |

**New words.** `slot-in`, `pair-in` and `info-in` keep the first refusal and leave one outcome, by reading and by the faults. They are three lines at most, with stack comments and no new state. The longest word of the file has five lines. `info-in` gives no reason of its own, as the header says of it.

**Can the tests fail?** Yes. The 8 new faults and the 6 aimed again are all caught, with the unchanged files passing. Of 5 more of mine 4 are caught (a signed comparison, a wrong kind forgotten, the projection's number written after a refusal, `piece-forall` cutting the kind to 0 to 3).

- **N1 (low).** The fifth survives: `const-tuple` written with a plain `!` after a refusal. `all-pieces` calls `piece-const` with no list begun, so it ends before it comes to the record; and `piece-imax` and `piece-forall` are not called. So "all 16 kinds" in the answer to Forth L1 is 14 called and 13 that reach the record. The source is right. For the test, in place of its last line:

      st piece-list drop  0 0 st piece-const drop
      1 0 0 st piece-imax drop  0 2 0 0 0 st piece-forall drop ;

  Tried: it passes, and my fault is then caught. It need not hold up the merge.

**The join c6886079f lost nothing of `src/`.** Its `src/` is, byte for byte, git's own three-way merge of 548ca18ea and a393dcf5a, which has no conflict there; every line that either side added is present. Conflicts were only in `PLAN_DRAFT.md`, `PROJECT_PROGRESS.md` and `tests/scripts/test_tested_tree.py`, whose resolution I did not judge.

Run, in a private clone, one process at a time: `two-ways.fs` on gforth, gforth-fast and 0.7.3; `tests/rt/region.fs` and `tests/lib/htab-counted.fs` on gforth; the 19 faults; `forth-metrics.py`. Not run: `make test-two-ways`, `elab` on any file, the duplicate and portability checks, the suites.

N1 answered 2026-12-28: the three calls are in `all-pieces`, and the fault is planted as `direct-const-while-running`.
