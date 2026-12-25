# Forth review: the short runtime words compiled in place (branch tr-speed, 2026-12-25)

By an independent AI reviewer (forth-reviewer). Its text, unchanged but for the heading:


Commit range reviewed: `7677e3267..1453efe04` (9 commits).
Findings: 0 critical, 0 high, 4 medium (M1 to M4), 6 low (L1 to L6). M1 to M4 come before the merge; M3 and M4 block by the reuse rule.

### Verdict: FIX FIRST (small)

**I found no in-place form that differs from the called word, and no wrong code for IR that Lean's checker accepts.** M1 is wrong code for malformed IR only. The rest is a missing test, reuse, and texts. This is an AI review; nothing here is in the kernel.

### Findings

#### M1. An index bound twice now compiles to wrong code, silently
`src/il/emit.fs:194` (`assign`), `:249` (`note-known`), `:160` (`scoped-walk`).
- **Cause:** `known` keeps one value per index for the whole body, and `scoped-walk` hands slots out again. Both need every index to be bound once. Nothing states or checks that, and `assign` still accepts a second binding (test `Unit.twiceAssigned`).
- **Reproduced:** a `u8` case whose arms are `V 2 num 100; R 2` and `V 2 num 101; R 2`. Base gives 100 and 101, head gives 101 and 101. With an index repeated in two arms that share slots, base gives 7 and head 10.
- **Not reachable from good data:** pinned Lean's `checkDecls` refuses repeats, and I found no repeated V or J index in the 381,548 `F` declarations of `init.seed`, `std.seed` and `lean.seed`. But a malformed body must fail closed.
- **Repair** (tried: `run-fixtures.py` 131 of 131; in `il.fs` only `Unit.twiceAssigned` objects):

      : bound-once ( em var -- em var ) 2dup slot-cell @ if why-other emit-fail then ;
      : assign ( em var -- )
        bound-once 2dup slot-cell >r drop dup em-nslots @ 1+ dup r> !
        2dup swap em-nslots !  over em-frame @ max swap em-frame ! ;
      : note-known ( em node -- ) tuck node-x @ bound-once slot-cell swap negate swap ! ;

  Turn `Unit.twiceAssigned` into a refusal, add the two-arm case, and plant a fault for it.

#### M2. The size of a constructor with `usize` fields is untested
`src/il/emit.fs:316` (`ci-shape`, new). My fault `info ci-usize @ cells` -> `info ci-usize @` allots such an object too small, so the next object is overwritten. It **survives** `il.fs`, `run-fixtures.py`, `ir-object.fs` and `program.fs`.
Repair: in `il.fs`, check the size of what a body allocates. For `ctor Unit.S 0 1 1 8`, `cs-sz` must be 32. Add the fault.

#### M3 (blocks: reuse). `2* 1+` written three times in the emitter
`src/il/emit.fs:228`, `:235`, `:512`. This is `box` of `src/rt/object.fs:72`, and `alt-box` repeats `scalar-box`. Name it once (not run):

    rt-needs box
    : boxed ( n -- x ) [rt] box ;
    : scalar-box ( info -- x true | false ) dup ci-scalar? if ci-cidx @ boxed true else drop false then ;
    : alt-box ( alt -- x ) alt-cidx @ boxed ;

#### M4 (blocks: reuse). A dead word, and `cells-each` written out twice without a reason
- `dec-fields` (`src/rt/object.fs:266`) has no caller in `src` or `tests` since `del-ctor` changed. Delete it.
- `del-ctor` (`:281`) and `mark-fields` (`:340`) write out the loop of `cells-each` (`src/lib/bounds.fs:108`). Speed can justify that, but nothing says so. Add a comment with the measured gain, or use `['] mark-new cells-each`.

#### Low
- **L1.** `src/rt/words.fs:132`: `unsafe-words` is compared with case, and Gforth's names are not case-sensitive. `EXIT` and `>R R>` in capitals are accepted, and so are `k`, `i'`, `n>r` and `nr>` (all run). RUNTIME.md says such a body is refused. Compare without case and add the four names, with a test each.
- **L2.** `src/il/frame.fs:41`: "Gforth's own locals turn it off in the same way" is wrong. `glocals.fs:325-327` saves `xt-location` and puts it back; `positions-off` changes it for the whole process. The header still says "State: none." Say who writes it and when (`load-new`, only caller `run.fs:345`), or save and restore it around compiling a body.
- **L3.** `src/il/emit.fs:124`: the comment of `em-slots` lacks its new third meaning (negative: the node of a known variable). `negate` as the mark is explained only at `:248`.
- **L4.** `docs/development/RUNTIME.md:192`: "entries, with the counts": `inc`, `inc-n`, `dec` and `obj-tag` are no longer entries. The 384 is right.
- **L5.** The random graphs in `tests/rt/object.fs` have no cycle, though a cycle through a ref is what "never push a marked one" must stop. Failure is tested only at the first push. My probes of both pass (below); add a cycle and a half-way failure.
- **L6.** Fault `sp-slots-not-given-back` is caught because the count goes to -1 and a body is refused ("no such word"), not for its stated reason. `em-nslots @ 1- 0 max` is the real fault; `Unit.joinNone`/`Unit.jumpOther` catches it.

### What I checked

- **Numbers:** `nat-add` and `nat-sub` against the old definitions on 100 pairs of edge values, heartbeats included: 0 differences on Gforth 1.0 and 0.7.3. The carry test is right because y-1 fits a cell.
- **Counts:** `inc`, `dec`, `dec-ref` and `dec-last` are right for a scalar, a persistent object, count 1 and counts above. The adds are as non-atomic as before. Compiled code runs on one thread, and no in-place body has a waiting point. The class offset in `alloc-known` is relative, so each context uses its own classes.
- **Allocation:** `alloc-known` gives the header, class and heartbeat of `alloc-ctor`; padded and large shapes go to `alloc-ctor`.
- **Emitter:** order of evaluation in `puts,` and `set,`; values passed to a `ret` or a jump; slots shared by arms and join points; default arms; an object compared with a box.
- **Marking walk, head and base:** a cycle through a ref, a chain of 1,000,000, an array of 200,000: all marked in both. After a failure half way, both leave the rest unmarked and a second call does not finish it. That is old behaviour; the head never leaves an unmarked object on the stack.
- **One definition or two:** on 1.0 both forms come from one text, and the `lf-rt-inline` form is a `POSTPONE` of the reference. Ticked and interpreted use is tested.

### Tests and faults

- **Gforth 1.0 and 0.7.3:** `inline`, `object`, `ctor`, `nat`, `closure`, `checking`, `forms`, `order` of `tests/rt` and `tests/il/il.fs` pass. `emit-words.py`: 0 findings.
- **The branch's 24 faults:** all load and all are caught. `mutants.py --check`: 0 stale.
- **My 15 faults:** 12 caught (3 of them only by `run-fixtures.py`). Not caught: M2; `positions-off` left out (speed only, no wrong answer); a non-default arm taken when the first is the default, which I judge Lean never writes. A 16th, `nat-carry` taken always, gives the same answers.

### Reuse

Searched `LIBRARY_WORDS.md`, and all of `src/` for `2* 1+`, `cells bounds ?do`, `cells-each`, `inc-cells` and `counted,`. `check-duplicates.py`: none new or grown. `check-lib-callers.py`: clean. `unsafe-words` rightly uses `counted-has?`. Findings: M3, M4.

### Forth style

`forth-metrics.py` on the 12 files: 891 words, 83 % of 1-2 lines, 16 % of 3-5, none longer; no missing stack comment, no line over 90 characters. New global state: only the write to Gforth's `xt-location` (L2); `unsafe-words` is made while loading. `many-arms,`, `arms-on-object,` and `object-arms,` are well split.

### Not run

Nothing on the seeds, no Mathlib file, no tier, no timing. The 17.4 % and the equal heartbeats of whole runs are the author's figures. REPORT.md section 9 says 0 of 20 whole-path reports were compared with the base; do that before "same results" is claimed for Mathlib files.
Probes: `/home/peter/code/LeanForth/.claude/work/speed/review/` (clones `c` and `base`, `faults.py`, `faults2.py`, `faults3.py`, `dup.py`).

## Answers of the author

## Re-check

The same reviewer read `1453efe04..d46bb0c47` on 2026-12-25: M1 to M4 and L1 to L6 are closed, nothing new, **clean**. M1 refuses nothing that pinned
Lean's checker accepts: `markIndex` of `IR/Checker.lean` keeps one set per declaration for parameters, variables and join points, and
`IR.compile` runs `checkDecls` before a body is stored. The value 32 that the review proposed for M2 was wrong (the fault rounds up to the
same size); the test's 40 is right. Not run by the reviewer: the seeds, the tier, a Mathlib file.

- **M1 mended.** `bound-once` as proposed, and one step further: a value passed on the stack left no entry, so a second binding of its index went unseen. It now has one like a known value (`note-slotless`), and a read of it is refused. A join point declared twice is refused too (`note-join`). Eight malformed bodies in `tests/il/il.fs`, `Unit.twiceAssigned` and the two arms among them; faults `sp-bound-twice`, `sp-join-twice`, `sp-passed-read`. All seeds: a scan of the texts of `init.seed`, `std.seed` and `lean.seed` (381,548 bodies, 3,558,682 variable indices, parameters of functions and join points included) finds no index bound twice, so the check refuses none of them. They were not compiled again with it (memory).
- **M2 mended.** `Unit.sized`, with two `usize` fields: 40 bytes. With one, as proposed, 8 + 8 + 1 + 8 rounds up to the right 32 and the fault survives. Fault `sp-usize-bytes`.
- **M3 mended.** `known-box`, used by the three (`boxed` is a word of `run.fs` already).
- **M4 mended.** `dec-fields` is gone. Measured on trees of pairs (2.6 million objects, whole run, instructions): freeing 1.63 G with the loop written out, 1.76 G with `cells-each`, 27 % more without the building of the trees; marking 4.16 and 4.29 G, the cycles equal. So `del-ctor` keeps the loop, with that reason, and `mark-fields` uses `cells-each`.
- **L1 mended.** The names are a word list of their own, so that they are found as Gforth finds any name; the four are added. A test for capitals and for each of the four; fault `sp-unsafe-word-missing`. `sp-unsafe-table-unaligned` went with the table.
- **L2 mended** by saving and restoring: `without-positions` around the compiling of one body, after a THROW too; fault `sp-positions-stay-off`. What a loader compiles outside a body (stubs, names) keeps its positions again; the cost is not measured.
- **L3, L4 mended.**
- **L5 mended.** A cycle through a ref, and no room at the third child.
- **L6 mended** as proposed.
