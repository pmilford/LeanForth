# Re-check of the relaxed mode (slices 6b1/6b2) after its fix round

Range: `9b6057cf..09dac46c` (branch tr-6b), read against the whole of 09dac46c in a scratch copy. 2026-12-21.
Findings: 0 critical, 0 high, 1 medium (blocks, as M1 did), 1 low.

## Verdict

**Not yet.** One missing test (N1); no code of the kernel has to change. M1 to M3 and L1 to L8 are fixed. No way was found to
have a safe declaration accepted while it rests on an unsafe or partial one, and no verdict differs from pinned Lean 4.35.0 in
the 57 declarations and groups compared here. Init, the tier and the owner's approval are still owed. This AI review does not
replace the owner's gate.

## Open findings

### N1, medium: no test and no planted fault for a safe inductive block that rests on a relaxed declaration

`src/kernel/environment.fs:244` `lf-decl-mode`. The code is right: every such block is refused, as in Lean (cases ind-ctor and
ind-type below). But nothing notices if that stops. I changed the word so that a member of an inductive block without a group
record gets the unsafe mode:

    dup lf-idecl-group ?dup 0= if lf-idecl-block @ if lf-safety-unsafe else lf-safety-safe then exit then

`check-mutual.fs`, `session-relaxed.fs`, `environment.fs`, `env-snapshot.fs` and `relaxed.py` all pass with this fault. With it
`check` prints `A: accepted; axioms: none` for an inductive type whose own type is an unsafe definition; without it, rejected
with diagnostic 103. The publisher does not catch it, because it works out the mode with the same word (review L6): for blocks
this one word is the only line of defence, so it needs the test more than M1 did. `block-as` in check-mutual.fs tests a block
that is itself unsafe, not one that uses something unsafe. (I ran those five files, not every test of the suite; a search for
the group mark in `tests/` found it only in `tests/core/relaxed`, `relaxed-bad` and `session`.)

Fix: a case in `tests/core/relaxed/cases.lean` and the fault above in `faults.d/relaxed.toml`. The file's writer handles only
`K`; it must write the declaration's own names and types (`I1 name type constructor-type`, one constructor, no recursor):

    ("block-uses", [U "u" (.sort 2) (.sort 1), U "g" (.sort 1) N, M [P "p" (.sort 1) (c "p")],
      I1 "A" (c "u") (c "A"),                                  -- its type;           Lean: uses unsafe 'u'
      I1 "B" (pi (c "g") (.sort 1)) (.app (c "B") (lit 0)),    -- an index's type;    uses unsafe 'g'
      I1 "C" (pi N (.sort 1)) (.app (c "C") (.app (lam (c "g") (v 0)) (lit 0))),   -- an index's value; unsafe 'g'
      I1 "D" (.sort 1) (pi (c "p") (c "D")),                   -- a field;            contains partial 'p'
      I1 "E" (.sort 1) (pi N (c "E"))])                        -- the right twin;     ok

Under the fault, a block with a field of type `p := p` unfolds until the fuel ends (over 5 minutes): use A to C for the fault.

### N2, low, style: `print` takes a view of the environment for every declaration before its check

`src/cli/print.fs:115` `pr-due?` always asks `pr-relaxed` (an `lf-env-view`), though only a published slot can be relaxed:

    : pr-due? ( i -- flag ) dup lf-env-published? if pr-relaxed 0<> else drop true then ;

Same answers, no needless view. By reading; the time was not measured.

## The first review's findings

"Fault" is a fault I planted in my copy; each was caught by the test named.

| | Fixed | How it was checked |
|---|---|---|
| M1 | yes | safe-member line removed (env-publish.fs `lf-recheck-in-group?`): `all-safe` fails. Fault `relaxed-publisher-safe-group` exists |
| M2 | yes | `lists=`, `lf-slot-marked?`, `lf-span-decl` replace the copies (diff); check-duplicates and check-lib-callers clean |
| M3 | yes | `print` on my mid-fail file: 3 partial, 1 unsafe "proves nothing", 8 rejected, 4 accepted, each right; two faults exist (not rerun) |
| L1 | yes | `lf-look-seek` dropped: `aside-find` fails. Fault exists |
| L2 | yes | the shared fuel dropped: `shared` fails. Fault exists |
| L3, L4 | yes | comments at `lf-recheck-mode?` and `lf-mut-member` say "a second line" |
| L5, L6 | yes | ADR 0023 R11 and R5 now say what the code does |
| L7 | yes | COMMAND_LINE.md names `reexport` |
| L8 | yes | `feed-group-head,`, `lf-recheck-shape?`, the long line broken |

## What was attacked

- **Own cases against pinned Lean's kernel**, written with the branch's harness: 7 files, 57 declarations and groups, verdicts all
  the same; the diagnostics printed fit Lean's messages. Safe inductive types resting on relaxed names (type, index type,
  index value, field); names of types, constructors and generated recursors taken by relaxed ones and the reverse; recursor
  applied to a relaxed major premise; proof by unit eta through a relaxed constant; a group whose third member fails, then its
  names used and declared again; `False` through a safe function applied to a relaxed proof, in a theorem, opaque and axiom;
  relaxed constants with universe levels, under `let`, a binder's type, a projection and mdata.
- **Refusal and rollback:** after a refused group its names are unknown, free, and usable by a later safe or relaxed one, as in Lean.
- **Workers:** ind-ctor and mid-fail print the same with `--jobs 4` and without.
- **Publisher, by reading:** the class comes from the input at the one place an outcome is written (`lf-span-outcome!`); a
  relaxed slot is always stored rejected; the undo clears whole slots. Fault: allowing the "added" mark on a group is caught.
- **Session:** fault: any session slot may join a set; caught by `session-relaxed.fs`. No session program of my own.
- **Lookup:** fault: a mark counts on a slot that is not rejected; caught by `env-snapshot.fs` (not by check-mutual.fs or environment.fs).
- **Snapshots:** `env-snapshot.fs` run, passes. A forged file that also erases a theorem's dependencies and lookups is still
  believed, by the author's own account; that is ADR 0020 D4, older than this branch. The owner should see it in the summary.

## Lean's rules

Read again: `src/kernel/environment.cpp` 225-269 (add_mutual) and `type_checker.cpp` 101-124 (infer_constant). The order of the
group's rules (safe, class, parameters, name twice, then the member's header) and the bar on unsafe and partial agree. Differences,
none new in this round:
- `type_checker.cpp:109`: Lean asks the bar only when it checks, not when it only infers; LeanForth asks at every lookup. Stricter;
  it shows only for a literal whose `Nat` or `String` is itself unsafe (evidence.md lists it).
- `environment.cpp:228`: an empty mutual group cannot be written in LeanForth's input.
- A file that names a constant declared nowhere, in a relaxed group, was refused whole when read ("feed invalid"); Lean refuses that
  declaration alone. Fails closed. I did not look for the cause or whether main does the same.

## Forth style

`forth-metrics.py`, nine changed files: 1193 words, 63% of 1-2 lines, 34% of 3-5, 15 of 6-10, none longer, no missing stack
comment. The five kernel files: 698 words, 3 over five lines, none of them new. `lf-mut-broken` replaces a table by four guards; at
five lines, with one stack item, that is clearer than the table was. No new module-level state: `lf-olr-decl` is a field of a
context record, and the table `lf-mut-rules` is gone.

## Reuse

Searched: check-duplicates.py (186 groups, none new or grown), check-lib-callers.py (clean), the diff for the old phrase
`lf-env-limit + lf-input-decl`, the uses of the relaxed words in all of `src/`. The two new exceptions in the baseline and the
two in small-copies-allowed.txt are reasonable by their reasons. No finding.

## Not run or not checked

Init; any tier, `make` target or recorded suite; the author's 80 faults; Gforth 0.7.3 and gforth-fast; `relaxed.py --reports`; the
bridge (`tests/bridge/add-decl.fs`) and `print` with `--detail` or TeX; allocation failures and small fuel; a hostile snapshot or
session of my own; unsafe inductive types (unsupported). Lean ran with one thread, as the machine was near its thread limit.
Probes: `/tmp/claude-1000/s/332615979086/scratchpad/atk/tests/core/relaxed/cases.lean` (a reboot may clear it).
