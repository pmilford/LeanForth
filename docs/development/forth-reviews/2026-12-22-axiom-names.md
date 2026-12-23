# Forth and trust review: the axioms a report names (tr-review-2)

Range: `415e81ae..c949804a` (7 commits). Findings: **1 blocking (reuse rule; not a trust hole), 0 high, 1 medium, 4 low**.

No way found to a theorem that rests on an axiom or `sorryAx` and is printed as proved. Nothing in the range changes what is
accepted or rejected. The four claims of `summary-axioms.md`: 1, 3 and 4 hold; 2 holds for `check`, not for `elab` (L1).

This is an AI review by reading and small probes; it does not replace the owner's approval of the summary.

## Blocking

### B1. The comparison of names and bits is written a second time, and `check` has none
`src/cli/elab.fs:290-293` (`named+`, `proved?`, `el-named`) beside `src/import/run-record.fs:563-573` (`rr-axiom-out`,
`rr-axioms-agree`, `rr-axiom-bits`): both join the bits of the axioms that `lf-env-axiom-deps` gives and compare them with
the slot's. AGENTS.md "library first" and FORTH_REVIEWER.md step 3a make a second copy blocking. It is also what M1 needs.

One word in `src/cli/tally.fs`, tried in a copy of the tree (field `tallied-named` in `/cli-tally`):

    \ Whether the axioms named for accepted d are those its bits say: ok; full, no room for the list; invalid.
    : axiom-named+ ( d -- ) decl-axioms cli-tally-state tallied-named lf-or! ;
    : decl-axioms-agree ( d -- outcome )
      0 cli-tally-state tallied-named !
      dup ['] axiom-named+ lf-env-axiom-deps ok-then? 0= if nip exit then
      decl-axioms cli-tally-state tallied-named @ = flag>outcome ;

    \ elab.fs: el-named and named+ go
    : proved? ( d -- flag )
      dup decl-axioms-agree ok? 0= if axioms-unread throw then  decl-axioms lf-env-unproved 0= ;

`run-record.fs` loads below the command line and prints while it joins. Either the word goes lower, so that it can use it
too, or that copy gets a plan row.

## Medium

### M1. In `check`, names that disagree with the bits still end with status 0
`src/cli/leanforth.fs:405-409` (`cli-depends.`), `src/cli/check-json.fs:134-136` (`cj-not-proved-by`).

`elab` now stops with status 5 when the two disagree, and `check --record` refuses the record. Plain `check` prints
"NOT PROVED: depends on an axiom", or `"notProvedBy":[]`, with status 0. That is how this very defect looked for `viaT` on the
old code (run: "depends on an axiom"), and nothing stopped. `tests/cli/leanforth.fs` (`planted`: bit 8 set, no axiom named)
pins status 0, and both report schemas describe the empty list "when no axiom declaration carries the bit" as normal.
The mark is right, so nothing false is called proved; but a later fault of the list would again go unseen.
(Neither check can see a list that lacks one of several unlisted axioms: they share bit 8. `viaTandB` was such a case. Only
tests that name the axioms cover that; ELAB.md's row for status 5 promises slightly more than this.)

Fix, with B1's word (tried):

    \ leanforth.fs, in cli-depends.
      dup decl-axioms-agree cli-axioms-listed  swap ['] cli-axiom-named lf-env-axiom-deps drop
    \ check-json.fs, in cj-not-proved-by
      dup decl-axioms-agree cli-axioms-listed drop  ['] cj-unlisted lf-env-axiom-deps drop

With both changes `tests/cli/elab.fs` ends "elab: done", the B3 case names the same axioms in JSON, the refusal sweep passes,
and the one line that fails in `tests/cli/leanforth.fs` is `planted`, which must then expect status 5. Change the schemas' sentence;
add a fault that drops the comparison in `check`.

## Low

- **L1. `elab` calls a want of memory an internal fault.** `src/cli/elab.fs:287` (`axioms-each`) throws `axioms-unread` for
  every outcome but ok, so no room for the list ends with 5, "internal fault"; ELAB.md gives 3 for a resource limit. By
  reading. It fails closed, never 0. Give `full` the status 3, or say so in ELAB.md and the summary; no test refuses memory there.
- **L2. No unit test of `elab` for a theorem that rests on an allowed axiom only.** My fault `proved?` = "no bit at all"
  (`lf-env-unproved 0=` to `0=`) survives `tests/cli/elab.fs`. `tests/elab/corpus.txt:507` should catch it, but needs seeds
  (not run). Add an axiom `propext` with Lean's statement to the double, or name the corpus test for a planted fault.
- **L3. `lf-axd-made` is right only because a view's mode is safe.** `src/kernel/environment.fs:1608`. `lf-slot-usable?` also
  admits relaxed slots when the check's mode allows them; `lf-axd-axiom?` numbers accepted axioms only. A relaxed unsafe axiom
  reached in an unsafe mode would have number -1, and `lf-axd-bit!` would set a bit before the row. Not reachable today:
  every caller asks inside `lf-env-view`, which clears the mode (run: `relax.ndjson` below, the list is right). Say it in the
  comment of `lf-env-axiom-deps`, or ask `dup lf-slot-accepted? swap lf-slot-added? or` there.
- **L4. The rule for keeping the number asks for more than the commit gives.** `verdict-version.fs` and ADR 0020 D3 say a kept
  number is "shown by the both-ways comparison"; f44f7383 and the eight lines of 8088ec68 give an argument, and the new
  script accepts one. The arguments are right (below). Make the texts agree: comparison, or an argument where no stored field
  is computed from the changed code. The eight lines name commits by hash: join by merge, not by rebase.

## The verdict number stays 9: right

- The list is stored nowhere. A snapshot holds bits and dependencies; the list is made from them when a report is written.
- A snapshot of `b3-axiom.ndjson` written by 415e81ae is byte for byte the one c949804a writes. Loaded by the new code it names
  A for `viaT` and A, B, b for `viaTandB`, in text and JSON.
- `check --record` does store names, but refuses inductive types ("not supported yet", run), so no old record can hold a short list.
- The eight commits of 8088ec68: diffs under src/core, src/import, src/kernel and bytes.fs read. 752b08d7 is the only one
  with some risk (the page directory is erased only when it grows): the whole new capacity is erased, and each page made is
  emptied by `lf-marks-release`. I agree with the lines.
- Main (18c74835) against c949804a on exports: see "Run".

## Full memory and early exits of the listing

`lf-env-axiom-deps` gives all or nothing: `lf-axd-give` runs only after every row is made. Text and JSON: full gives 3, anything
else 5; a more severe code stays. My own sweep: every report without names had status 3, and the JSON's `exitStatus` said 3 too. Step log:
`"axioms":null` and 3, as before. `--jobs`: the driver asks when all earlier slots are final; run, right.

## Tests and planted faults

Own faults, each in a copy: `cli-axioms-listed` without its code: caught (`refusals-seen`). `el-named` not reset: caught.
`axioms-each` ignoring the outcome: caught (a stack underflow in the `999` line, so by accident of the stack, but caught).
`lf-slot-added?` slots given the empty row: caught (`by-b3-block`). `lf-env-unproved` dropped: survives (L2). The slot test removed
altogether: survives, and changes no report I could make (no accepted slot depends on a refused one). "No room" printed always:
survives `tests/cli/leanforth.fs`, caught by `test_leanforth.py ThroughRejectedBlock`.

## Reuse

Searched: `grep` over src/ for `lf-env-axiom-deps`, `lf-own-axiom`, `axiom-bits`, `axioms-agree`, `full-or-fault`, `lf-or!`;
`check-duplicates.py` (184 baseline groups, none new), `--new-words` against tr-gaps-2 (none), `check-lib-callers.py` (clean). Found: B1.
`full-or-fault` was moved, not copied. `lf-or!` is reused.

## Forth style

`forth-metrics.py` over the five changed files: 1,258 words, 64 % of 1-2 lines, 33 % of 3-5, 18 of 6-10, 3 over 10 (none touched here),
none without a stack comment. The new words are 1 to 5 lines. No new module-level state: `el-named` replaces a field of a context record.
Nothing new outside what 0.7.3 already loads there; not run on 0.7.3.

## Joining with tr-gaps-3

Conflicts: the fields of `/el` in `src/cli/elab.fs`, and two places in `tests/cli/olean-modules.lean`.
- `elab.fs`: keep all of tr-gaps-3 (`el-audited` with its new meaning, `el-met`, no `el-found`, its audit and settling). From here
  take only `el-named` for `el-unlisted`, and `named+` and `proved?` (or B1's word). Its old `unlisted+` must not come back.
- `olean-modules.lean`: keep both, but the first header text ends in `-/`: move that to the end of the ThroughB3 text.
- Joined so in a scratch tree, `tests/cli/elab.fs` ends "elab: done".

## Run

Gforth 1.0.0, exported trees in `/tmp/claude-1000/s/685752176226/scratchpad/` (`review-r2` = c949804a, `old-r2` = 415e81ae,
`main-r2` = 18c74835, `mut-r2` = my faults and the trial of B1, `join-r2` = the join).
- `check` of `b3-axiom.ndjson`, old and new: text, `--json`, `--jobs 2`, `--save-snapshot`, `--snapshot`, `--record`.
- `relax.ndjson` (`unsafe-type.ndjson` with a safe axiom, a user of it, and a last unsafe definition), text and `--jobs 2`.
- main against c949804a, `check --save-snapshot` (`cmp.sh`, `cmp1.log`, `cmp.log`): 394 exports (`tests/cli/bugs`, ten `tests/front`
  slices of up to 2,393 declarations, `mixed.ndjson`, the block cases) gave byte-identical snapshots and the same text and
  status; the relaxed cases, which cannot be saved, the same text and status. `endless.ndjson` left out (stopped by me).
  Of 15 files directly in `tests/cli`, only the text of `b3-axiom.ndjson` differs, as intended.
- `tests/cli/leanforth.fs`, `tests/core/check-block.fs`, `tests/cli/elab.fs`, `test_leanforth.py ThroughRejectedBlock`: pass.
- `check-verdict-version.py`: passes for tr-review-2 against main and tr-gaps-2; tr-gaps-3 adds no checker commit of its own.

## Not done

- No `elab` on a real file and no pinned Lean, so `check --olean` on ThroughB3 is read, not run. No seeds corpus, no 0.7.3,
  no gforth-fast, no full tier. Init and Mathlib were not compared between main and this branch.
- The scripts (`check-verdict-version.py`, `core_limit.py`, `push.sh`) and their tests were read; the crash-dump limit was not tried.
- The planted faults of the branch were read, not run again; none of the index-arithmetic ones was checked for its reason.

## What was done on the findings (2026-12-22, branch int-axioms, joined onto tr-gaps-3)

- **The join**: by merge, as the note above says. `unlisted+` is gone.
- **B1**: `decl-axioms-agree` in src/cli/tally.fs, asked by `elab` (`proved?`) and by `check` (`cli-each-axiom`, for the text and the JSON). The
  form above has a `nip` too many on its failing path (`ok-then?` has dropped the declaration there): left out. run-record.fs keeps its
  copy, plan row 9.4.9zi: it works each bit out again from the axiom's statement, which is stricter. Tried as the shared form, that made
  `elab` stop with 5 on a file that declares Nonempty and Classical.choice itself, since its session holds a constructor twice and the lookup
  then finds neither.
- **Found by that trial, older than the range**: `lf-env-unlisted?` judged the statement again in the same way, so `elab` of such a file named
  Classical.choice beside the true cause ("NOT PROVED: depends on Classical.choice, A"). It reads the recorded bits now. Files that
  import Lean's own Nonempty were right before (run: both versions, the same text).
- **M1**: `check` ends with 5, and names no axiom, when names and bits disagree; `planted` expects 5; the JSON part has a test; schemas and
  COMMAND_LINE.md say so.
- **L1**: `elab` without memory for the list ends with 3 and says so; nothing told before counts. Tested by refusing every allocation in turn.
- **L2**: unit tests with Classical.choice over Lean's Nonempty, alone (status 0 with --strict-axioms) and beside another axiom.
- **L3**: said in the comment above `lf-axd-made`'s words.
- **L4**: ADR 0020 D3 and verdict-version.fs allow an argument where no stored field is computed from the changed code, and the ADR says that the
  comparison over Init, the arena and Mathlib was not run for these commits.
- These changes are not covered by this review: they need a re-check.

## Re-check of 39f3343c

Range: `0d709f9f..39f3343c` and the merge 0d709f9f. Findings: **0 blocking, 0 high, 1 medium (what the owner is told), 2 low**.
B1, M1 and L1-L4 are answered. No case found where a wrong axiom becomes "proved" or loses its NOT PROVED.

## Two corrections of my first review

- I did not say that **3a407b1e, "decide from the bits", itself goes in the less strict direction**. See R1.
- My form of `decl-axioms-agree` had a `nip` too many on the failing path (`ok-then?` drops the declaration). The writer is right.

## The merge

`src/cli/elab.fs` of 0d709f9f is byte for byte my own join. `olean-modules.lean` keeps both texts, with the first `-/` removed; pinned Lean runs it,
and `check --olean ThroughB3` names A for `viaT` and A, B, b for `viaTandB` (run now; only read before). Nothing else was joined by hand.

## Findings

### R1 (medium): the summary does not tell the owner that `elab` now calls more files proved
The change of a verdict is in 3a407b1e, not in `lf-env-unlisted?`. `exact.lean` is a `prelude` file with Lean's own Nonempty,
Lean's own Classical.choice and `theorem c (h : Nonempty p) : p := Classical.choice h`:

| build | `c` | status with --strict-axioms |
|---|---|---|
| tr-gaps-3 | NOT PROVED: depends on Classical.choice | 6 |
| 0d709f9f (before the change asked about) | accepted; axioms: Classical.choice | 0 |
| 39f3343c | the same | 0 |

The same for `propext_exact.lean`. The new answer is the right one: these are Lean's three axioms over Lean's own types, and `check` always
said so for an export. But `summary-axioms.md` says "No rule of what is accepted or rejected changes", which is true, and not that a NOT PROVED
goes away. Add a line before the owner approves, for example: "In a file that itself declares Lean's Nonempty, Eq or Iff exactly as Lean
does, `elab` wrongly said NOT PROVED for theorems by Classical.choice or propext; it now says proved, as `check` does."

### R2 (low): `lf-env-unlisted?` is silent when the bits cannot be read
`src/kernel/environment.fs:1646`. `lf-env-axioms drop` gives 0 for a slot it refuses, so the axiom would not be named; the old word gave
-1 on failure, so it was named. Not reachable (the list holds accepted axioms only), but the word should fail closed:

    : lf-env-unlisted? ( d -- flag ) lf-env-axioms ok? if lf-env-unproved 0<> else drop true then ;

### R3 (low): plan row 9.4.9zi is true but overstates what the stricter copy gives
`rr-axiom-out` does work the bit out again, and that is stricter than reading it. But the publisher already does the same for every slot
(`env-publish.fs`, `lf-recheck-own`), and `--record` refuses inductive and quotient records, so Nonempty, Eq, Iff and Quot can never be there and
every axiom in a run record is unlisted: the second reading can only ever give 8. Add that to the row; it speaks for the shared word.

## The four questions

**(a) Callers.** Three, all printing names: `.unlisted` (elab.fs:357), `cli-axiom-named` (leanforth.fs:403), `cj-unlisted` (check-json.fs:133).
None decides a verdict, a count, a status or a saved field. NOT PROVED comes from the slot's bits: `not-proved?` in `check`, `proved?` in `elab`.

**(b) Can a wrong axiom pass?** None found. The bit is set when the axiom is checked, against the very constants that check saw, and worked out again
by the publisher. Judging it later is less exact, not safer: `elab` checks an inductive type twice (without and with its recursor), so a later
lookup of `Nonempty.intro` finds two slots, gives neither, and calls Lean's own axiom unlisted (seen in the slots of the unit test's double).

`elab --strict-axioms` on 15 `prelude` or import files (`axc/`), all accepted by pinned Lean, in tr-gaps-3, 0d709f9f and 39f3343c:
- Same answer in all three, NOT PROVED with the axiom named, status 6: Nonempty whose `intro` takes nothing (it proves False), with a second constructor,
  as a `def`, as an axiom; Classical.choice with another statement; Eq with a second constructor; Iff with one field; Quot, Quot.mk as axioms;
  `My.Classical.choice` over another `My.Nonempty`; a private Classical.choice; the one-part name `«Classical.choice»`.
- `unsafe axiom Classical.choice`: relaxed, proves nothing, in all three.
- Different: the two exact files (R1), and `exact_and_A`, whose `d` rests on both: "depends on Classical.choice, A" before, "depends on A" now.

`check` on 15 exports altered from Lean's own `axioms.ndjson` (`axe.py`): Nonempty, Iff or Eq refused by B3 alone; Nonempty with a warning,
malformed, malformed then right, right then malformed, twice, B3-refused then right; choice with another statement, before or after the right one,
unsafe, relaxed. main, 0d709f9f and 39f3343c give the same lines and status; `--jobs 2` too. 14 could be saved: the snapshot of main is byte-identical to
the new one, and loaded by 39f3343c it gives the same lines.
B3-refused Nonempty (only the recursor altered): choice counts as Lean's in all builds; its type and constructor are Lean's. Not changed here.

Environments swapped by Lean code (seven cases in the unit test's double): Classical.choice checked over the right Nonempty, a wrong one then put in its
place, and `bad : ∀ p, p` tried. The wrong Nonempty is refused by the set, `bad` is not checked, and choice is "not supported yet: it uses 'Nonempty', which
is not in the finished file"; status 4. A wrong branch dropped before or after the right one leaves the right one proved, status 0.

**(c) The number 9.** Right. The word is called by reports only, nothing stored is computed from it, and the snapshots above are identical.
`check-verdict-version.py --base main` passes.

**(d) Leaving it out.** Everything else stays correct. With the old word put back, `tests/cli/leanforth.fs` passes and `tests/cli/elab.fs` fails in one line, `by-both`.
What is lost is only the name: "depends on Classical.choice, A" where the same report calls Classical.choice allowed. It would not undo R1.
To leave it out, also drop that test line, the fault `unlisted-judged-again` and the word's comment.
I recommend keeping it, with R2: it is right, and the old word was wrong rather than strict.

## Tests, reuse, style

`tests/cli/elab.fs`, `tests/cli/leanforth.fs`, `tests/core/check-block.fs`: pass. Nine of the branch's changed faults planted again: all make their test fail.
`check-duplicates.py` (none new), `--new-words` (none), `check-lib-callers.py` (clean). Metrics: 1,276 words, 64 % of 1-2 lines, none without a stack comment.
No new module-level state: `tallied-named` is a field of the context record `/cli-tally`.

## Not done

No module file whose import holds its own Nonempty; no Mathlib file; no gforth-fast unit runs beyond what `bin/leanforth` uses; no 0.7.3; no full tier.
The refusal of memory in `elab` was tested only through the writer's sweep.

Answer (2026-12-23): R2 and R3 done as proposed; R1 goes into the summary the owner reads before the merge.

## Fix after the done check

Range: `b4145e3ec..3ac54ec2d` (src/cli/elab.fs, +11/-6). Findings: **0 blocking, 0 high, 1 medium (a test), 3 low**. The new line is right on every path tried.

### The line

- **Finished and cut short**: run on a real file with `sorry`, an axiom `«B C»` and `Classical.em`, ended by `IO.Process.exit`. Text: "both: NOT PROVED: depends on
  sorryAx; also on Classical.choice, propext, Quot.sound; uses 438 ...". `--json` names the same four axioms. Status 2.
- **No memory between the two lists**: the second pass allocates nothing for the list, since `proved?` has already made its rows (by reading). Tried with the refusal
  sweep over `by-both`: never status 0. In the two runs that were refused after "also on" had begun, both lists stood whole, the line stopped at "uses", a new line was
  begun and the run ended with 5. The branch's own sweep has no allowed axiom (L1).
- **Bits and names that disagree**: `proved?` stops with 5 before anything of the line is printed.
- **Empty unproved list**: cannot happen after that. Bit 8 in the joined bits means that one named axiom has it, and `lf-env-unlisted?` is true of that one.
- **Relaxed**: goes to `t-relaxed`, never here.

### Medium

#### F1. `elab_corpus.py` joins the two lists, so an axiom under the wrong heading passes
`tests/elab/elab_corpus.py:145-166`. Asking for Lean's whole list is an improvement: a missing "also on", or one name missing, now fails (tried). But
`axiom_failures` compares only the union. Tried with made-up reports against pinned Lean; both of these pass:

    both: accepted; axioms: Classical.choice, propext, Quot.sound, sorryAx; uses 1         <- called proved
    both: accepted; NOT PROVED: depends on propext; also on Classical.choice, sorryAx, Quot.sound; uses 1

The strict run catches the first only when no other declaration of the file is NOT PROVED, and only for files of cause `sorry` or `axiom`. Older than this
commit. Tried, and both then fail while the right line passes:

    LINE = re.compile(r"^(\S+): accepted; (.*)", re.M)
    ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

    def well_placed(line):
        """The allowed axioms, and they alone, stand after `axioms:` and `also on`."""
        parts = [re.search(rf"(?:^|; ){word} ([^;]*);", line) for word in ("axioms:", "NOT PROVED: depends on", "also on")]
        proved, unproved, also = [set(m[1].split(", ")) if m else set() for m in parts]
        return proved <= ALLOWED | {"none"} and also <= ALLOWED and not unproved & (ALLOWED | {"none"})

`axiom_failures` then also reports each line of `LINE.findall(report)` that is not `well_placed`. A later corpus file that declares its own `propext` with another
statement would need an exception. Also not seen, as before: a declaration whose line is missing, a name with a space (`\S+`), examples, and files with the word `private`.

### Low

- **L1.** The refusal sweep (`shorts`) uses `by-axiom`, which has no allowed axiom, so the second list is never refused memory. Use `by-both` there (tried: passes).
- **L2.** `tests/scripts/test_mathlib_survey.py:133` still imitates the old message, "nothing of the file is reported". The survey does not read that text, so nothing
  breaks; the imitation should follow.
- **L3. Style.** `.before slot-name .text` stands twice. Tried, `tests/cli/elab.fs` passes:

      : .named ( d c-addr u -- ) .before slot-name .text ;
      : .axiom ( d -- ) s" " .named ;
      : .also ( d -- ) dup lf-env-unlisted? if drop else s" ; also on " .named then ;

### Who reads the report

`grep` over scripts/ and tests/ for "depends on", "axioms:", "also on", `ACCEPTED`: only `elab_corpus.py`, and `elab_modules.py` through its `axiom_failures`. Its two uses of
the pattern take the third group. `mathlib-survey.py` does not read these lines. The JSON report and its schema are unchanged.

### Reuse

No word that `.before` copies. `cli-axiom-named` (leanforth.fs:404), `.item` (elab.fs:470), `cli-comma` (leanforth.fs:499) and `comma` (il/run.fs:196) each print a comma by
their own counter or flag; none takes a first text. `check-duplicates.py` and `--new-words`: none new. No new state: `el-listed` was there.

### Run

`tests/cli/elab.fs` passes. The corpus case `sorry-and-allowed` passes with seeds and pinned Lean. The two new planted faults, and two of mine (no reset of `el-listed`; the prefix
before every name), all fail their test. Not run: the rest of the corpus and `elab_modules.py` with the stricter comparison, 0.7.3, the full tier.

**Answer** (coordinator, 2026-12-23): all four taken as the review gives them: `well_placed` in `tests/elab/elab_corpus.py`, the sweep over `by-both`, the
imitated message, `.named`.
