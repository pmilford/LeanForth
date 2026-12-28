# Third look at `elab -o` (branch tr-write)

Range reviewed: `f5c5a0dbc..87fdfb6f0` (73b530be2, a522ae144, 803969c25, the merge 9eab74d1d, acd9e1df5, 055feb6c0, 7807eb71e, c3b052ab0, 87fdfb6f0).
Findings: 0 high, 2 medium, 2 low, 4 notes. **GO WITH CHANGES**: T1 and T2 before the merge; each is a few lines, and both were tried
(24 lines of source, in a clone of mine). An AI review; it does not stand for the owner's approval.

## Findings

**T1. Medium. `--rested-on` writes over the module file when it names a part in another way.** `?final-output` (src/cli/final-run.fs:38) compares
the text of the names. Run, each with status 0 and the line `module file written: F.olean (5 parts)`:

| Command, no F.olean there before | What is on the disk afterwards |
|---|---|
| `--final F.lean -o F.olean --rested-on ./F.olean` | F.olean is the list (`# leanforth-rested-on 0.1`), beside four parts of the module file |
| `... --rested-on $PWD/F.ir.sig` | F.ir.sig is the list |
| `ln -s F.olean l.list; ... --rested-on l.list` | F.olean is the list |

When a module file is there already the run refuses, status 4, since it is no list. So the loss is in the first run into a clean folder, the usual one.
It fails closed for a reader (the list has no module file's marker), but the report and the status are wrong.
Repair, tried: ask after `?rested-file`, when the list's file exists, whether it is the same file as one of the parts, with `stat-same?` as R4 does;
`same-folder?` (src/cli/elab-all.fs:293) is general and becomes `same-file?`:

```forth
: over-output? ( -- flag )
  output? el el-rested 2@ nip 0<> and 0= if false exit then
  part-names  el el-rested 2@ mk-string
  output out-names @ [: over same-file? ;] array-first  swap dec ;
: ?over-output ( -- ) over-output? s" -o: --rested-on writes this file" ?malformed ;
```

All three cases then end with status 4 before anything is checked. An empty file stays under the part's name, and the line says "an older one is still there" of it:
delete it, or say so. Tests: `./`, an absolute path, a link that leads nowhere yet; a planted fault that puts the comparison of texts back.

**T2. Medium. A final run that ends with status 4 can leave a new module file.** `item-done` (src/cli/elab-all.fs:356) places the parts; only then
does `one-reported` (src/cli/final-run.fs:105) make and write the list, which can fail. Run: a file with `include_str "a\\b.txt"` (a file whose name has a
backslash) ends with "no list of a final run can hold it", status 4, and all five parts are in place; with `--json` `"written":true` stands before the line `"stopped"`.
Also run, by accident: a final run ended by `timeout` (status 124) while it hashed the files it rested on (12,129 for a file with
`import Lean`) had placed its module file too. By reading, not run: the same when the list cannot be written at the end (a full disk), or a file of the run has a line's end in its name. The kernel did accept the
file, so nothing false is in it, but "only with status 0" does not hold. With `--all --final` it holds: the list places by the status of the whole process.
Repair, tried: for `final-one?` the parts are settled after the list is written, and dropped when that throws. The case then leaves no part and no partial.
The line about the module file stands last then: ELAB.md:637 and two lines of tests/cli/final-run.fs (`ended-out`) change with it, and the list's
`# status` is that of the check, also if the placing fails after it. If the order is kept instead, ELAB.md must say that status 4 can come with a new file.

**T3. Low. `elab --all LIST -o DIR --results DIR/G.olean` loses the results without a word.** Run: status 0, G.olean is the module file, and the
results went to the file that it replaced. Not new in this range; the question of T1 answers it too (`?results`, src/cli/elab-all.fs:195, is asked before `?outputs`).

**T4. Low. A link to a *file* in an import folder is not seen.** `IMPORT/M` a real folder, `IMPORT/M/B.olean` a link to `DIR/M/B.olean`: taken, status 0, and the import
folder then holds what the run wrote. `seen-in?` compares folders only. ELAB.md:632 to 635 speak of a link under *another* module's name as the one way round. One
more half sentence is enough ("or a link to the module file itself").

Notes, no change needed before the merge:

- ELAB.md, "status 2 (3 in a list)" for a file that saves its own module file: with `--final` it is 3 too (run: A5, A7).
- `failed? or` in `any-adopted?` (src/cli/elab-output.fs:265) can go: a part that failed stays in the slab, so `parts# 0<>` says it already (my fault there survives).
- With `--final --compare`, status 7 writes the file (run). The table in ELAB.md says so and why; "with status 0" in the task is stricter than the page. Everything was accepted, so I leave it.
- `?final-output` belongs apart from `?rested-file` in the header comment of final-run.fs once T1 is repaired: which is asked first matters.

## The points asked

1. **R1 to R6: answered rightly.** R1: A7 refused, also with `--final`. R2: the count is in the name of each partial, 5, 3, 1 are looked for in turn, and `whole-set?` compares with it; my fault
   that skips the search for five is caught. R3: `file-stat` before any open; a522ae144 is right, `partial-named` that fails leaves an empty name, which names no file, and `partial-adopt` reports it.
   R4: a folder link is refused, status 4 (run); T4 is what is left. R5: only what has `part-placed`; my fault is caught. R6: tested by the author, not planted again by me.
2. **`--final -o`.** Files of status 6 and 1 leave nothing, alone or in a list, and no partial. The parts of a final run and of `--all --final` are pinned Lean's byte for byte (F.lean with a
   header, five parts; G.lean without, one). A child that a list started places nothing itself. T1 and T2 are open.
3. **Renames.** Complete. `path-option` and `file-option` (elab-all.fs) no longer share a name; `own-saves-told` neither with `twice-told` of the text reader. Behaviour unchanged.
4. **The merge 9eab74d1d: neither side lost anything.** Each line of either parent that is missing from elab.fs and elab-all.fs was looked up: it is there in joined form or was replaced by the other side on purpose.
   `output-left` stays last, after `statements-made`, which runs code of the file; `may-stand?` has both conditions; `output-settled` is in the new `item-done`; usage, Makefile targets and COMMAND_LINE.md name the options of both.
5. **The lock beside `--final` holds**: my forged theorem file (p5/F.lean, `import Lean`, a second save by a task while Lean writes), A5 (another module name),
   A6 (a task that waits) and A7 (four forged parts) end with status 3 and nothing written. A1 (`./` path): what it saved is put aside, and the file placed is Lean's.
6. **The limits in ELAB.md** are plain: the two `.ir` files with `compiler.postponeCompile` and that Lean believes such a file without a check, in bold. The link: T4.

## Reuse

Searched: LIBRARY_WORDS.md and src/ for words that compare files or paths (`stat-same?`, `same-folder?`, `real-folder`, `output-name?`, `replaceable?`), and `scripts/check-duplicates.py` (none new or grown) and
`scripts/check-lib-callers.py` (clean). `stat-same?` is general, in src/lib/process.fs, documented and tested. No second copy found. `same-folder?` gets its second and third callers by T1 and T3: rename it then and move it beside `file-stat` in
src/lib/process.fs if the string type allows it.

## Forth style

`forth-metrics.py --words 10` on elab-output, elab-all, elab, final-run, rested-on and process: 763 words, none over 5 lines, none without a stack comment, no line over 90 characters.
No new module-level state: `out-several`, `out-count` and `part-placed` are fields of the context record `output` and of `/part`. No style finding.

## Run and not run

Run at 87fdfb6f0, in clones of mine with my own copy of the seeds: tests/cli/{final-run,elab-all,elab}.fs (elab.fs includes elab-output.fs) and tests/lib/process.fs on gforth and gforth-fast, all passed; the two reuse checks, layers, library index, document links;
the cases above; 10 faults of my own, 6 caught, and 4 that survive: `failed? or` (changes nothing, above), a folder as a partial (another text of the error only), `or` for `and` in `same-folder?` (one of the two folders is not there: no test asks that), and `output-left` before `?none-waits` (harmless: the first process drops the parts of a run that failed).
On the repairs: the cases of T1 and T2, tests/cli/elab-all.fs (passed) and final-run.fs (fails at `ended-out`, the order of the lines, as said).
Not run: `make test-elab-output` and `-all`, `test-elab-final`, the tier, cover-changed, 0.7.3, the author's planted faults, a full disk at the end of a final run, the attack file for `compiler.postponeCompile`, Mathlib files.
`check-forth-quality.py --strict` at the head names acd9e1df5, 055feb6c0 and 7807eb71e as not logged; the row in LOG-row-third.md covers them.

## Answers (2026-12-28, by the author; not looked at again)

New planted faults in brackets.

- **T1.** One word says whether two names are one file: `same-file?` in src/lib/process.fs (`process-same-by-text`, `process-same-one-absent`); `same-folder?` and `stat-of` are gone. `over-part` (src/cli/elab-output.fs) asks it of
  the five parts (`write-parts-by-text`). `--rested-on` is asked when its file is made; the empty file goes again, by its name or the part's, but never a link or a file that was there before
  (`final-list-over-output`, `final-list-made-stays`, `made-gone-old-file`, `made-gone-link`), and it may not be the Lean file (`final-list-over-source`). `-o` asks the same of `--compare`'s file and of the Lean file
  (`write-over-lean-file`), but not in a child of a list, where a hard link of Lean's file is only replaced by a rename (`write-listed-compare-refused`).
- **T2.** Repaired as proposed: the parts are placed when the list is written (`final-placed-before-list`), and none is there, nor a partial, after a THROW in the run or in its report
  (`final-no-list-partials-stay`, `final-throw-partials-stay`). A child of `--all --final` leaves its partials to the list (`final-child-drops-parts`), which goes by each file's own status. The run's status is
  that of the placing when this fails (`final-placing-status-lost`); the list's `# status` stays the check's. A run that is killed places nothing, but its partials stay, as in every run (ELAB.md).
- **T3.** `--results` is asked the same question for every part of every file, and may not name a file of the list, also one that is not there yet (`results-over-part`, `results-over-source`). For that the module files are named before
  F is opened.
- **T4.** The half sentence is in ELAB.md.
- Notes: `failed? or` in `any-adopted?` is left as it is; `?final-output` is gone.
