MIXED

# Done check: the axioms a report names (branch int-axioms, head 51192874, plan row 9.4.9zh), 2026-12-23

Independent checker (Sonnet, high effort). `git archive` of 51192874 (and of main, d679e059) under
`/tmp/claude-1000/s/685752176226/scratchpad/done-axioms/` (`tree`, `main`, `cases`), own files, pinned Lean 4.35.0,
GFORTH=gforth-fast. No worktree touched, no suite run. Below, `lf` = `tree/bin/leanforth`,
`ELAB` = `lf elab --seeds .claude/work/seed-format2 --lean-path $TOOLCHAIN/lib/lean`.

## 1. "A user can read, for each theorem, a list of its axioms that leaves none out, in `check FILE.ndjson`, `check --olean` and `elab`."
`check`: works end to end. `elab --json`: works end to end. **`elab` text: does not hold** (not new; main prints the same).

`cases/a/A.lean` (imports Init.Core): own axioms (also `«odd name»`, universe-polymorphic), propext, Classical.choice,
Quot.sound, sorry; through chains of five defs, types only, structure fields, inductive and mutual blocks, opaque, instances.
Compared with `#print axioms` in the same file (53 names) and `collectAxioms` in an importer (512 constants).
- `lf check a.ndjson` (export by `scripts/export.sh`), status 0 (6 with `--strict-axioms`); also `--jobs 2`, a reloaded snapshot:
  53 of 53 equal; 508 of 512 equal (the four: below).
- `lf check --olean A --lean-path lib`, status 0, 65,553 lines, 12 min: the same 53 of 53 and 508 of 512.
- `ELAB --json A.lean`, status 0: `axioms` of 53 of 53 equal.
- `ELAB A.lean`, status 0: a NOT PROVED line names only the unlisted axioms. Lean for `everything`: A0, a0, myAx, myP,
  myPf, «odd name», polyAx, propext, sorryAx, Classical.choice, Quot.sound. Printed:
  `everything: accepted; NOT PROVED: depends on myAx, myP, myPf, odd name, polyAx, sorryAx, A0, a0` (three left out).
  `depthA` lacks propext. `check` prints `axioms: propext, unlisted; NOT PROVED: depends on myAx` for it.
  In `cases/p/mixed.lean`, `both` shows `depends on A, a`; main also showed Classical.choice there (claim 4 moved it to allowed).
  `elab` also prints `odd name` without Lean's «».
- The fault this branch repairs, reproduced: `cases/b/bad.ndjson` (own type over an axiom, recursor altered so rule B3
  refuses the block), status 1. main: `useType: ... depends on an axiom`, `notProvedBy: []`, and `both` without Secret.
  Branch: `depends on Secret`, `both: ... Secret, Other`; equals Lean's lists of the unaltered file.
- The four that differ from the importer (`MA`, `MA.z`, `aboutMA`, `aboutMAz`, a mutual block over `myP`): LeanForth says
  myP, as Lean in the same file does; Lean after `import A` says "does not depend on any axioms" for `MA`, `aboutMA`
  (run: `cases/a/Q.lean`). LeanForth is right; a candidate row for BEYOND_LEAN.md.

## 2. "When memory runs out while the list is made, the command does not end with status 0."
Holds. Its message does not (claim 6).
- Planted in copies (`lf-env-axiom-deps` returns full): `check`, `check --json`, `check --olean B --jobs 2`, `elab`: status 3;
  `check` says `depends on an axiom (there was no room to list the names)`, JSON `notProvedBy: []`, `exitStatus: 3`.
- Full only from the ninth list on (`fault-late`), `ELAB mixed.lean`, status 3:
  `Nonempty: accepted; ...` / `Nonempty.intro: accepted; ...` / `Nonempty.rec: accepted; axioms: ` (cut off) /
  `error: no memory left to list the axioms; nothing of the file is reported`. `--json`: the lines with
  `"proved":true` stay, then `"stopped":"...nothing of the file is reported","accepted":0`.
- Real limits: `ulimit -v` 40,000 to 1,200,000 on `check b.ndjson`, 56,000 to 86,000 on `check a.ndjson`: no status 0 with
  a list missing (66,000: status 0, full report plus Gforth's "Cannot allocate memory" line). These limits fail in the
  feed or the checks, never at the list; so the list's own refusal is shown only by the planted copies.

## 3. "`check` ends with status 5 when the names and the kernel's bits of a theorem's axioms disagree."
Holds under a planted fault; no input reaches it that I know of (only a fault of LeanForth's can). Copy `fault-diff`
(`axiom-named+` drops the set): `check`, `--json`, `--olean --jobs 2` and `elab` status 5;
`depends on an axiom (internal fault: the names are not what its check recorded)`. Tests that show it (read, not run):
`tests/cli/leanforth.fs:606-640` (`planted`), `tests/cli/elab.fs:237-248` ("The kernel's bits decide").

## 4. "In a `prelude` file that declares Lean's own `propext` or `Classical.choice`, `elab` does not call theorems by them NOT PROVED."
Works end to end. `ELAB --strict-axioms cases/p/*.lean`, all accepted by pinned Lean:

| file | branch | main |
|---|---|---|
| exact choice; exact choice with other universe and binder names; exact propext | 0, `axioms: ...` | 6, NOT PROVED |
| choice with another statement; `propext` with `(a -> b)` or `Eq b a`; other name `Classical.choose2` | 6 | 6 |
| exact choice over another `Nonempty` (proves False) | 6 | 6 |
| exact choice beside own `A`, `a` | 6 (`both`, `onlyA`); `onlyC` proved | 6 |

## 5. "Nothing else in what is accepted or rejected changed against main."
Holds for every case run.
- 120 altered copies of `b.ndjson`: statuses (0: 20, 1: 52, 4: 48) and verdicts equal; the only text differences are names
  where main said `an axiom`. `a.ndjson`: text and `--strict-axioms` identical, `--json` differs in timings only.
- `ELAB` of `A.lean` (identical), `skip.lean` (sorry, 6/6), `tyerr.lean` (1/1), `kern.lean` (an ill-typed theorem added with
  `debug.skipKernelTC`: `bad2: rejected`, 1/1).
- Read, not run: `elab.fs:788` now zeroes the counts for every early stop but status 2 (before: only 5), so the JSON of a
  run stopped by a limit or a malformed import now says `refused: 0` even if something had been refused.

## 6. "The user pages say what the program does."
**Not quite: two places.** COMMAND_LINE.md:643-668 and :1425 and the two schemas agree with what ran.
- docs/user/ELAB.md:337 (also :339, and the message at src/cli/elab.fs:315): "nothing of the file is reported then" is false
  when lines were already printed (claim 2). Write: "no memory left to list the axioms: the report stops there. Lines
  already printed stand, the last may be cut off; the counts say 0 and the file as a whole is not checked." For the
  message: "...; the report is not complete".
- docs/user/ELAB.md:80 (and :218-219, :296): nothing says that `elab`'s NOT PROVED line leaves out the three allowed
  axioms, unlike `check`'s. Add: "The line names only the axioms outside propext, Classical.choice and Quot.sound; the
  whole list is `axioms` with `--json`." Or print the line as `check` does.

## Seen beside the claims (also on main)
Under `ulimit -v` 64,000 to 78,000, `check a.ndjson` calls declarations `invalid input: malformed graph` or ends a want of
memory with status 4 or 5, differently from run to run. Never accepted wrongly in what was seen; worth a plan row.

## Not run
Test suites, coverage, CI, the listed planted faults, Gforth 0.7.3 and the checking engine `gforth`, `check --record`/`replay`,
`print`, Mathlib, `module`-header files. The stage is at most "works end to end": the full tests are open (plan row).

## What was done about it (coordinator, 2026-12-23)
- Claim 1: `elab`'s NOT PROVED line now names the allowed axioms too, `...; also on propext, Classical.choice, Quot.sound` (`.also`, `src/cli/elab.fs`). On
  `cases/a/A.lean` it is complete for `everything` and `depthA`; `tests/elab/elab_corpus.py` now asks for Lean's whole list, and has the case
  `sorry-and-allowed`. Two planted faults, both caught.
- Claim 6: the message says "nothing of the file counts" instead of "is reported", and ELAB.md that lines already printed do not count either.
- Plan rows: 9.4.9zq (too little memory from outside), 9.4.9zr («» in `elab`'s names). BEYOND_LEAN.md: BI-31.
