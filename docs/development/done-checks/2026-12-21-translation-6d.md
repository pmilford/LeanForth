# Done check: translation route, slice 6d (`check --olean`, Init from Lean's module files)

Date: 2026-12-21. Checker: independent done checker (read-only), on `main` at `79f7e5ea`, Gforth 1.0 (the
command's own engine) and Lean 4.35.0. Verdict: **MIXED - works end to end; not Done** (two wrong sentences,
no owner gate record found, Gforth 0.7.3 not run).

DIR below is `.tools/elan/toolchains/leanprover--lean4---v4.35.0/lib/lean`; own modules were compiled with that
toolchain's `lean -o`, in a scratch folder. CPU mode was "day", so `--jobs 2` at most (not 3), `nice -n 10`.

## Claim 1: A user can check all of Lean's `Init` from Lean's own module files, with no export

Stage: **works end to end.** `bin/leanforth check --olean Init --lean-path DIR --jobs 2`: exit 0, 2,834 s (load
25-36 from other work; not a measurement). Decisive lines:

- `module files: 653 modules ...: 65972 constants, 65371 written for the kernel, 128 theorems in two modules (the later checked, the earlier's proof not)`
- `65371 declarations: 65371 accepted`; `accepted: 65371; axioms: propext, Classical.choice, Quot.sound (allowlisted); 1 NOT PROVED`
- `left out: 601 unsafe or partial constants, not checked: 522 partial definitions, 62 unsafe definitions, 9 unsafe opaque constants, 8 unsafe axioms, 0 ...`

Counted in the output: 65,371 `: accepted;` lines, 0 rejected, unsupported, unknown or exhausted; the one NOT PROVED
is `sorryAx` (accepted as a declaration, listed as depending on itself). Standard error empty. The figure "65,372
declarations" in the check's request is wrong: there are 65,371, as the documents say.

## Claim 2: A wrong or damaged module file is refused, and nothing in it is reported as accepted

Stage: **works end to end for the cases run.** `check --olean M --lean-path FOLDER --jobs 1`.

| What was run | Result |
|---|---|
| Own correct module on `Init.Prelude` (a def, three theorems) | exit 0, 2,291 of 2,291, the four named ones `axioms: none` |
| Own module with `unsafe def`, `partial def`, a def and a theorem | exit 0; left out 55 against Prelude's 53 (+1 partial, +1 unsafe); the safe opaque `myLoop` is checked |
| Own module with `axiom myAx : False` and a theorem from it | exit 0, both `NOT PROVED: depends on myAx`; with `--strict-axioms` exit 6 |
| Own module on `Init.Core` (7 modules), two theorems | exit 0, 4,419 of 4,419, both accepted |
| Spoiled proof: the statement's literal 1234568 changed to 1234569 in the compiled file | exit 1, `mine_lit: rejected ... declared type mismatch`, 2,290 accepted, 1 rejected (also at `--jobs 2`) |
| Cut in half; last 8 bytes cut; marker; githash; empty; random bytes; 64 bytes appended; a body pointer; the root pointer | each exit 4 with the reason, no declaration line |
| Import missing; `.olean.private` or `.olean.server` missing; private part cut; private part's pointer spoiled | each exit 4 with the reason, no declaration line |
| 20 single-bit flips of the own module's file (seed 6) | 14 exit 4; 6 exit 0 with every declaration line and count equal to the unspoiled run; no exit 5, no crash |
| `--olean` without `--lean-path` (also with `LEAN_PATH` set), `--lean-path` without `--olean`, `--olean` with an export, a missing module | each exit 4, said |
| `--json` good and damaged; `--save-snapshot`, then `--snapshot` with and without `--any-lean-version` | 0 and 4; 0, then 0 and 2 |

Limits seen:

- Refusal is of an ill-formed file and rejection is by the kernel. Nothing compares the files with a source or a
  published hash: a file altered into another well-formed, well-typed set of constants is accepted for what it then says.
- Known and not re-run here: a quotient record's `kind` changed is accepted (plan 9.4.9g).
- Without `--any-lean-version` the refusal reads `unsupported: the snapshot was refused: information (record 0)`,
  which does not tell the user what to do (the manual does).

## Claim 3: The documents say what the command does and does not do

Stage: **mostly right; two sentences wrong or unclear, a few omissions.** No document read here says that a `.lean`
file importing `Init` is accepted, or that LeanForth proved anything. `src/kernel` and `src/core` are unchanged by
the merge, as stated. The manual's `Init.Prelude` example gives the documented counts.

- `docs/project/PROJECT_PROGRESS.md:33`, wrong: "left out and counted (plan 9.4.9, relaxed mode)". Lean's relaxed
  mode (owner, 2026-12-19) CHECKS unsafe and partial declarations' types; here they are not checked at all.
  Write: "left out, not checked (checking them in Lean's relaxed mode is slice 6b, not built)".
- Same line, unclear: "a theorem in a file that imports `Init` or Mathlib is still refused". A theorem of a user's
  own file that imports `Init.Core`, compiled by Lean, is accepted by `check --olean` (run above). Write: "LeanForth
  still cannot take a `.lean` source file that imports `Init` or Mathlib (`run` refuses its declarations);
  `check --olean` re-checks only what Lean has already elaborated into module files."
- Same line, imprecise: "reads the 653 module files" - 653 modules, 1,959 files.
- `docs/user/COMMAND_LINE.md:920-926`, missing: DIR is one folder (a second `--lean-path` replaces the first; run),
  so a module of one's own is checked only from a folder that also holds everything it imports (plan 9.4.9h);
  and the limit of the first bullet under Claim 2.
- `docs/user/RUN.md:152-154`, stale: "not checked by LeanForth's kernel yet (the next slice)" - say that `run` does
  not hold them, and that `check --olean` checks them separately.
- `bin/leanforth capabilities` does not mention `--olean` (`help` does). The report's note line says "export made by
  Lean 4.35.0 (githash none)" although no export was read.

## Why not Done

- Review gate: a new way of reading declarations into the checker ([import]). No owner approval of a slice 6d
  summary was found in `OWNER_DECISIONS.md` (the 2026-12-19 entries cover reading module files as elaborator data,
  the grow-only input and relaxed mode). The coordinator should cite one or ask.
- CI: the log records the full tier exit 0 on `e84ec3d0` (not re-run here); Gforth 0.7.3 is left to `make daily`,
  "none recorded".
- Forth reviews are logged; the re-check says may merge, with 3 low findings open (plan 9.4.9l), among them four
  planted faults that survive.
- Plan row 9.4.9 does not mention slice 6d.

Not checked: the planted faults, coverage, the tier, the time and memory figures, the comparison with lean4export's
export, Mathlib or Std through this command.
