# Forth review: slice 6d, `check --olean`

Range: main 9b6ba52f..6121f012 (branch tr-6d-fin). The later commit a43877d6 (process limit, owner decisions) was not reviewed.
Findings: 0 wrong acceptances by the kernel, 0 high, 6 medium (M1-M6), 5 low (L1-L5).
Verdict: may merge after fixes (M1-M6; the low ones on the branch or as plan rows).

## What was run
- Engine: bundled Gforth 1.0 only (not gforth-fast, not 0.7.3). Pinned Lean 4.35.0 `lean`, `leanexport`.
- At first `ulimit -u 500` blocked every fork (642 threads of the user were already running), so Forth ran exec'ed and Lean
  could not start. After the owner's change all ran under 1200.
- Most probes used the launcher's engine line directly (`gforth -r 1M -r 64M -l 16M src/load/olean.fs -e cli-main`), so exit
  codes 100+n there are bin/leanforth's n. One silent refusal was repeated through bin/leanforth itself (exit 4).
- Not run: the tier, `cover-changed`, all of Init's check, the 51 recorded faults. `Init.Data.String.Basic` was written, not checked.
- Probe files (not kept in the repository): mk.py (patched Init.Prelude), src/mk.lean, src/mk2.lean (hostile modules by saveModuleData),
  src/Fid.lean, cmp.py (field-by-field comparison of two exports).

## Trust: the claim holds
- `src/kernel`, `src/core`, `src/import/ndjson.fs` (the reader) have no diff. `src/import/lean-records.fs` is a WRITER: line room
  4096 -> 65536, depth 4 -> 6, key room 64 -> 128, and the new lrw-quot-kind. No acceptance changes.
- Hostile inputs, none accepted wrongly:
  | input | result |
  | --- | --- |
  | theorem with another theorem's proof; `bad : False := True.intro`; theorem proving itself | rejected |
  | theorem or recursor type changed | rejected (dependants rejected or unknown) |
  | axiom outside the allowlist; `propext : False`; proof by sorryAx; `lcProof` marked safe | "NOT PROVED", named |
  | module flag cleared (public part read, theorems are axioms there) | 912 NOT PROVED |
  | recursor marked unsafe | refused, reason given |
  | dependency marked unsafe; partial marked safe; safe theorem using an unsafe axiom | exit 4, no reason (M3) |
  | `False` redefined in a second module; free variable; metavariable | refused, 2 |
  | missing import; no import of what is used | refused, 4 |
  | loose bvar; duplicate universe parameter | invalid; rejected |
  | twins: later proof wrong / circular through the later twin | rejected / both rejected |
  | twins: EARLIER proof wrong, later right | accepted, exit 0: correct for the kept one, see L1 |
  | name with a newline and fake report text | printed escaped |

## Fidelity: the records agree with leanexport
All fields compared (type, value, hints, safety, all, levelParams, numNested, isRec, k, rules, let nondep, ...), binder names ignored:
- `Fid` (made for this review: 3 mutual blocks, 2 nested, reflexive, imax/max/succ levels, 201-bit Nat, string with non-ASCII, NUL and
  control characters, let/have, projection, implicit/strict/instance binders): 3,584 of 3,584 equal; all 4,547 written are accepted.
- Init.Data.String.Basic and its imports against the saved init.ndjson: 29,767 common, 2 differ, both in the value only:
  List.zipIdx.eq_def and List.flatMapM.loop.eq_def. Probably twins whose later copy is outside my subset; not confirmed.
- Binder infos differ in 26 and 467: consistent with leanexport's alpha-equivalent memo, as MODULE_FILES.md says.

## Findings

### M1. The store identity leaves out the file that was checked
src/cli/olean.fs:42-45 (`olean-module`), docs/user/COMMAND_LINE.md "The snapshot's identity is the module set".
For a `module` file the constants come from `.olean.private`; only `.olean` is hashed. Reproduced: three Init.Prelude sets with an
altered private part (a wrong proof; a changed statement; theorem ULift.down_up REMOVED) give snapshots with the genuine one's export
sha256 07a23c92... The one with the theorem removed says 2286 accepted, exit 0.
A failed hash also only writes "unread" into the identity and goes on.
Fix: a line for each part read (main, server, private); refuse the run when a part cannot be hashed. Better, hash the bytes the
region reader read, since the file is now read a second time. Fault: the private part's line dropped.

### M2. Deep terms crash the command: the launcher does not raise the data stack
scripts/leanforth-run.sh:180 raises -r and -l, not -d. The writer keeps a cell or more per level (`app-line`, export.fs).
Reproduced: `Nat.succ` nested 3,000 deep is accepted; 6,000, 20,000 and 200,000 give "internal fault: a Forth exception (THROW -3)", exit 5.
The export route (`leanexport`, then `check`) accepts 6,000 and 20,000. Fails closed, but Mathlib may well meet it.
Fix, tried: add `-d 64M` to that line; 20,000 and 200,000 are then accepted. Add a deep-term test, and name the data stack in
export.fs's "Recursion" comment.

### M3. A refusal by the record reader prints nothing
src/cli/olean.fs:81 (`olean-refused`). `olean-why` prints only the writer's reason; when the stage refuses the records, the reader's
diagnostic is dropped. Reproduced: a safe theorem using an unsafe axiom, `id` marked unsafe, a partial marked safe: exit 4, no output at
all. The same records through `check` say "error: invalid: unknown constant". COMMAND_LINE.md promises "the reason on one line".
Fix: when mx-reason is 0, print the reader's error as cli-library-run's report does (`cli-fed-report` in text mode too). Better still,
name the left-out constant in the writer: `dump-info` knows it (module-export.fs, `left-out? if drop exit`).

### M4. Records over 64 KB refuse the whole run, with a reason that hides it
src/import/lean-records.fs:65. A 70,000-character string literal and an enumeration of 700 constructors: status 3, "the constant
'longs' could not be written". The reader takes both records (70,024 and 103,371 bytes) from an export. Init's longest line is 3,272 bytes.
Fix: a line buffer that grows (or streams to the sink); at least say "its record is longer than 65536 bytes".

### M5. Five planted faults survive (tests/bridge/module-export.fs, run as the Makefile runs it)
1. module-export.fs `alike?`: the `all` lists of twins not compared.
2. module-export.fs `again`: the EARLIER twin kept (`2drop` for `const!`). "The later kept" is the documented rule, untested.
3. decl.fs `cinfo-unsafe?`: an unsafe inductive type taken as safe.
4. decl.fs `cinfo-unsafe?`: an unsafe recursor taken as safe.
5. eq.fs `value-field=`: two Bools always equal, two Ints always equal (planted together for tests/bridge/terms.fs, also survived).
   Only equal values are ever tested.
Fix: twins with different `all`; twins with different proofs, the later's pinned; an unsafe block (type, constructor, recursor)
counted per kind; unequal Bool, Int, Nat, Name and String data values. Record each as a fault. A wrong answer in 1-4 changes what is
written or counted, not a verdict. Also, only 1 of the 51 faults is in expr.fs, where all the new shape checks are.

### M6. Reuse: the walk over a Lean Array is written five times (blocking under the reuse rule)
module-export.fs:201 `array-each`, :459 `mx-each-module`; export.fs:213 `cinfos,`, :221 `shaped-each`; session.fs:92 `ks-visible`.
`list-each` already lives in src/rt/ctor.fs; its partner is missing. In src/rt/array.fs:
    \ xt ( i*x elem -- j*x ) on each element of a, borrowed, in order.
    : array-each ( i*x a xt -- j*x ) {: a xt :}
      a array-size 0 ?do a i array-uget-borrowed xt execute loop ;
Then `: cinfos, ( array -- ) ['] cinfo, array-each ;`; shaped-each, mx-each-module and ks-visible use it too, and
module-export.fs keeps only its early stop (sketches, not run):
    : ok-each ( a xt -- ) swap [: ( xt x -- xt ) over bx-ok? if execute else 2drop then ;] array-each drop ;

### L1. The dropped twin's proof is not said to be unchecked
src/cli/olean.fs `(olean-read.)`. With a wrong earlier proof the run ends "accepted", exit 0, "left out: ..." without it. Lean's import
does the same. Fix: "N theorems in two modules (the later checked, the earlier's proof not)", in COMMAND_LINE.md too.

### L2. The duplicate baseline is stale
tests/duplicates-baseline.json group 8c62bb325216 says 11 copies and lists expr.fs:proj-ok?; the tool finds 9, and proj-ok? is no
longer one (it uses named-and?). The spare count lets two new copies in, and the reason still says "eight members".
Fix: set 9, drop the member, correct the reason. `data?` itself is justified.

### L3. `kinds` is a hand-made dispatch table
module-export.fs `create kinds`; src/bridge uses lib/xt-table.fs for this (eq.fs, level.fs). Safe today: cinfo-shaped? bounds the tag.
    8 ' simple-info xt-table: by-kind
    ' quot info-quot by-kind xt-table!   ' induct info-induct by-kind xt-table!
    ' ctor info-ctor by-kind xt-table!   ' rec info-rec by-kind xt-table!

### L4. A quotient record's "kind" is not compared (already so on main)
Quot.mk with its kind byte changed to `lift` is accepted. The reader and kernel are unchanged by this branch, so this is not the
branch's fault. The types are still checked. Fix: a plan row, under the kernel gate.

### L5. A type with no constructors and no recursor is written and accepted
Module `Neg` (N : Type, no N.rec). Nothing false follows, but the missing recursor goes unsaid. `recs-for` refuses only blocks with
constructors, and tests/bridge/module-export.fs `no-ctors` pins that. Every type Lean makes has a recursor.
Fix: refuse whenever no recursor names a safe type.

## The implementer's exceptions
- 21 field readers: justified (each names one field of a Lean structure).
- Globals: four CREATEd tables, all constant and written only while loading: expr.fs `level-objs`, `expr-objs`; decl.fs `val-shapes`;
  module-export.fs `kinds` (L3). State is in context records (`mx`, `bx`). No re-entrancy finding.
- 32 MB dictionary in scripts/coverage-gforth.sh: coverage runs only, a caller's -m wins, reason given. Fine.

## Reuse
Searched: LIBRARY_WORDS.md; grep over src/ for array and list walks, dotted names, name-mk-str, xt tables, userError, text tests.
check-duplicates.py: 187 groups, none new or grown (but L2). check-lib-callers.py: clean. Found: M6, L3.
Well reused: sort.fs, texts.fs, bytes.fs (dotted-*), memo maps, walk-each, ck-produce. `lists=` replaces the old loop in levels=.

## Forth style
forth-metrics.py --words 10, six files: 460 words; 338 of 1-2 lines (73%), 122 of 3-5 (26%), none longer; no missing stack comment;
23 deep shuffles, 13 of them in module-export.fs; 36 locals. Longest: 5 lines. No further style finding: words are short and named for
what they do, and stack comments read matched the code.
module-export.fs has 151 words in one file (reading modules, twins, order). Splitting the reading of modules out would help 6a2.

## Ahead: `elab` (6a2) and Mathlib
- `--lean-path` takes ONE folder; Mathlib's packages and Lean's own library are in several. It needs a list, as LEAN_PATH.
- Every region is copied to memory and kept until the writing ends (Init: 1.5 GB peak for the whole run). Mathlib needs mmap or
  letting modules go.
- One refused constant stops the whole run (M2, M3, M4, a hash tie). For Mathlib, name it and go on, counted as not checked.
- Lean also merges theorem/axiom and axiom/axiom twins; here they are refused.
- cli/olean.fs sets mk-io-user-error itself; a seed that binds the same hook in one process must agree with it.

## Better than Lean
Lean's import drops the earlier twin's proof without looking at it. A switch that checks both proofs would find a wrong one
(probe TwBad1). A row for docs/project/BEYOND_LEAN.md.

## Uncertain or not covered
Parallel runs of `--olean` (only --jobs 1 and one --jobs 2 run); server-part alterations; big-endian or 32-bit hosts; Mathlib files.
The human review the project requires is not replaced by this report.

## Outcomes (the fix round, branch tr-6d-fix, 2026-12-21)

The fixes were made by the implementer and are not re-reviewed here.

| Finding | Outcome | Test |
| --- | --- | --- |
| M1 | fixed: a line for each file read (`.olean`, `.olean.server`, `.olean.private`); a file that cannot be hashed refuses the run. The files are still read a second time for the hash | tests/cli/test_olean.py `test_identity_of_a_changed_private_part`; tests/cli/olean.fs `parts-identity`, `unhashed-run` |
| M2 | fixed: `-d 64M` in scripts/leanforth-run.sh | tests/cli/test_olean.py `test_made_modules` (20,000 levels) |
| M3 | fixed: the reader's own error printed after the writer's reason, a refusal without either said with its outcome; a left-out constant that a safe one uses named by the writer | tests/cli/olean.fs `refused-run` (invalid, unsupported, full, sealing); tests/bridge/module-export.fs `uses-p`; test_olean.py `test_made_modules` |
| M4 | fixed: the line is a slab (src/lib/slab.fs), without a limit of its own | tests/core/lean-records.fs `room`, `held-to`; tests/bridge/module-export.fs `long-string`, `enum` |
| M5 | fixed: tests for all five, each a planted fault; four more faults in expr.fs | tests/bridge/module-export.fs `other-proofs`, `thm-all-of`, `other-values`, `unsafe-block` |
| M6 | fixed: `array-each` in src/rt/array.fs, the five copies and a sixth (bridge/mvars.fs `unbind`) replaced | tests/rt/array.fs |
| L1 | fixed in the text line and COMMAND_LINE.md; the JSON report has no field group for the module files, so with `--json` the line is on standard error | tests/cli/olean.fs `first-line` |
| L2 | fixed: 9 copies, the two members that left dropped, the reason corrected | scripts/check-duplicates.py |
| L3 | fixed: `by-kind`, an xt-table | tests/bridge/module-export.fs |
| L4 | plan row 9.4.9g (kernel gate) | |
| L5 | fixed: a type no recursor names is refused; none of the 604 inductive records of the saved export of Init has an empty `recs` | tests/bridge/module-export.fs `no-ctors` |
| Look-ahead | `--lean-path` as a list: plan row 9.4.9h; the rest is for the later slices | |
| Better than Lean | BEYOND_LEAN.md BI-21 | |
