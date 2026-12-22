# Forth re-check: fix round of slice 6d (`check --olean`)

Range: a43877d6..bf1624b4 (branch tr-6d-fix). Commits after bf1624b4 (the branch now has c3bc0998) were not reviewed.
Findings: 0 high, 0 medium, 3 low (R1-R3), 1 note.
Verdict: may merge. The low ones on this branch or as plan rows. The tier's result is not known to this review.

## What was run
- Two copies in the scratch folder made with `git archive` (bf1624b4 "new", a43877d6 "old"); nothing written in the worktree.
- Through `bin/leanforth` with GFORTH set to the bundled Gforth 1.0: the first reviewer's own probe files (patched Init.Prelude sets,
  hostile modules), and five new deep modules made with pinned Lean.
- The writer alone with a sink that drops the lines: Init.Prelude, Init.Data.List.Basic (gforth and gforth-fast), all of Init (gforth-fast).
- tests/cli/olean.fs, tests/bridge/module-export.fs, tests/core/lean-records.fs once on Gforth 1.0 (pass), then 7 planted faults.
- check-duplicates.py (187 groups, none new or grown), check-lib-callers.py (clean), forth-metrics.py.
- Not run: the tier, `cover-changed`, the recorded faults, all of Init CHECKED (only written), test_olean.py, Gforth 0.7.3, --jobs above 1.

## 1. The findings of the first review
| Finding | Verdict | Seen |
| --- | --- | --- |
| M1 | fixed | genuine 44c461cc..., ULift.down_up removed 348aa244..., changed statement e417b024..., wrong proof 6d2333c2...: four identities (were one). Private part missing or cut: exit 4, said |
| M2 | fixed | `Nat.succ` 3,000, 6,000, 20,000 and 200,000 deep accepted (was THROW -3). Also 20,000 nested lambdas/foralls, lets, mdata, and a chain of 20,000 constants listed last first: all accepted; the old copy gives THROW -3 on each |
| M3 | fixed | unsafe axiom used, `id` unsafe, partial marked safe: exit 4, "the constant 'uax' is unsafe or partial, and a safe constant uses it". The reader's own refusals: covered by tests/cli/olean.fs `refused-run`, passes; no real module was found that reaches them now |
| M4 | fixed | 70,000-character string accepted (2,288 of 2,288); 700 constructors accepted (5,826 of 5,826) |
| M5 | tests and faults present | read, not re-run: all five have a test and a fault, and four more are in expr.fs |
| M6 | fixed | one `array-each`; six copies replaced. The two loops left (module-export.fs:440, :443) stop early and return a value, so they are not copies |
| L1 | fixed | TwBad1: "1 theorems in two modules (the later checked, the earlier's proof not)", exit 0; COMMAND_LINE.md says it |
| L2, L3 | fixed | baseline 9 copies; `by-kind` is an xt-table |
| L5 | fixed | `Neg`: exit 4, "the inductive type 'N' has no recursor" |

## 2. New faults looked for
- A correct module refused: none found. All of Init is still written: 65,371 constants, 128 twins, 522 partial, outcome ok, the figures of
  MODULE_FILES.md. So neither `withheld` nor the recursor rule meets a constant of Init. Lean's kernel refuses the same uses.
- Silent pass: none. A hash that fails gives exit 4, no snapshot, nothing checked.
- Stack effects of ok-each, shaped, unbind1, visible+, imported, recs-for, read-part and olean-run-on traced on both paths: balanced;
  reference counts balance (file+ takes the path that was freed before).
- Memory: `olean-refused` frees the regions on both refusals; a THROW leaves them to the process end, as before.
- Counts: right in the text report.

## Findings

### R1 (low). The writer is slower: a checked slab claim for every piece of a line
src/import/lean-records.fs:97 (`lrw-append`). Null sink, Init.Data.List.Basic, seconds: gforth-fast old 1.47, 1.47, 1.57, 1.58; new 1.91,
2.15, 2.05, 1.90. gforth old 3.7-4.2, new 4.7-5.3. The machine was loaded (18), but the new code with the old lean-records.fs gave 1.49 and
1.54, so the cause is this file. About 20-45% of the writing; Init's writing took 44 s, so perhaps 10-15 s of a 350 s run (not measured
on Init itself: 66.6 s now, under load, with no old run beside it).
Fix: ask for room only when it is short. Tried in the copy (same bytes written; 1.61 and 1.83 s, so about half is won back):
    : lrw-room ( u -- outcome )
      lrw lrw-line dup slab-capacity over slab-count - rot tuck u< 0= if 2drop outcome-ok exit then swap slab-room ;
    : lrw-append ( c-addr u -- )
      dup lrw-room dup ok? 0= if lrw-refuse 2drop exit then drop
      tuck lrw lrw-line slab-top swap move lrw lrw-line slab-commit ;

### R2 (low). Four planted faults survive
1. src/cli/olean.fs:99 `olean-refused`: `mx-free` dropped (the regions stay after a refusal). Class: resources.
2. src/import/lean-records.fs:87: `' lrw-free context-teardown` dropped (each context leaks its line buffer). Class: resources.
3. src/cli/olean.fs:46 `olean-reader-error?`: `ck-phase-failed ck-staging <> or` dropped. No test has a refusal at the feed.
4. src/bridge/module-export.fs:211 `ok-each`: the early stop dropped (work goes on after a refusal; the verdict does not change).
Fix: after a refused run test that mx-regions is 0; make and free a context and compare the heap's count; a producer whose records are
refused at the feed; a refused import followed by a second one, whose files must not be in mx-each-file. Record the four as faults.
Caught: olean-file's guard after a failed hash, `own-dump` replaced by `dump`, the outcome text of `at-constant`.

### R3 (low). The file is read twice; hashing the bytes already read is simple
Question 3. src/rt/region.fs `read-it` holds the whole file at rd-buffer, rd-size bytes, and `ck-text-sha` (src/cli/check-run.fs) already
hashes a text in memory into ck-digest. One point needs care: `region-walk` rewrites the pointers in that same buffer, so the hash must be
taken after `file-it` and before `views-it`; hashing the region later gives a wrong sum. Sketch, not run:
    : tell-bytes ( rd -- rd ) dup rd-name @ over dup rd-buffer @ swap rd-size @ region-told @ execute ;   \ xt ( name c-addr u -- )
    : read-parts ( rd -- rd ) file-it tell-bytes views-it walk-set region-walk root-it ;
with region-told a cell of a context record (default: drop its three items), and cli/olean.fs adding the identity's line there. About 10
lines; `olean-unhashed`, its refusal and the "changed between the two readings" caveat go away. It touches src/rt only (untrusted, no
gate). Not needed for this merge: the caveat is documented, and a snapshot supports no claim.
Cost now: 366 MB of Init's three parts are hashed, not 96 MB; at the 45 MB/s measured on gforth-fast about 8 s, was 2 s.

### Note. With --json the writer's reason is on standard error only
The report's `read.reason` is "" (UnsafeAx with --json: "run":"not-run","reason":""). COMMAND_LINE.md says so, so it is no fault; a tool
that reads only the JSON does not learn why. Could go with the field group that L1 lacked.

## 5. No kernel change
No diff in src/kernel or src/core. In src/import only lean-records.fs, the WRITER; ndjson.fs and stage.fs (the reader) are unchanged.

## Reuse
Searched: src/ for loops over `array-size` with a borrowed read, for the slab, sha and xt-table words, and both duplicate checks. Nothing
re-implemented; `array-each`, `held+`, slab.fs and xt-table.fs are used where they should be. No new global: lean-records.fs keeps its
slab in the context record; `by-kind` is written only while loading.

## Forth style
forth-metrics.py --words 10 on the 7 source files: 574 words; 421 of 1-2 lines (73%), 153 of 3-5 (26%), none longer; no missing stack
comment; 50 deep shuffles, 63 locals (43 in mvars.fs, there before). New words are 1-5 lines and named for what they do; comments match
the code. No style finding.

## Uncertain
Timings were taken on a busy machine. The human review the project requires is not replaced by this report.
