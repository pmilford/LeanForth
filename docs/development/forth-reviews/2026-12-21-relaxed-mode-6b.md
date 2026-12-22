# Kernel and Forth review of slices 6b1/6b2, Lean's relaxed mode

Range: `d5c2b123..9b6057cf` (branch tr-6b). Reviewed 2026-12-21 in a copy; `src/` of the copy is byte for byte the commit's.
Findings: 0 critical, 0 high, 3 medium (M1 and M2 block the merge), 8 low.
The author's evidence.md was read only after the findings below.

## Verdict

**No way found to have a false safe theorem accepted, and no verdict that differs from pinned Lean in what was compared.**
Not ready to merge as it stands: M1 (a guard against exactly that has no test) and M2 (duplicated words) come first, and the
comparison of Init is still owed (ADR 0023's own condition; not run here either). This AI review does not replace the owner's gate.

## Differences from pinned Lean

- Verdicts of accepted, relaxed, refused: none, in 7,585 random and 120 hand-chosen declarations and groups (below).
- Already so before this branch, fails closed: a loose bound variable is `invalid` here, refused by Lean.
- Message only, by reading, not run: the bridge audits the heads of all members (`add-decl.fs`, `member-heads`) before the kernel
  infers any type. Lean finishes member 1's type before it looks at member 2's safety, parameters or name. With a wrong type in
  member 1 and a rule broken in member 2 the message differs; both refuse.

## Findings

### Medium

**M1. The publisher's bar on a safe member of a group has no test and no planted fault** (`src/kernel/env-publish.fs:283-286`,
`lf-recheck-in-group?`). I removed the line `over lf-idecl-safety @ lf-safety-safe <> and`; `check-mutual.fs`, `relaxed.py`,
`session-relaxed.fs` and `environment.fs` all still pass. A candidate for a mutual group whose members are ALL safe, claimed ok,
is then published **accepted**; with the line it is invalid (both run). Such a group's values see its own names, so
`mutual p : False := p` would be a proof of False if the check's own rule (`lf-mut-marked?`) ever failed. The tests lie about one
member only, and then the same-safety test catches it. The code is right; its second defence is unguarded.
Fix, a test beside `lied` and a fault that removes the line:

    : all-safe ( -- outcome class class )
      two lf-safety-safe even lf-input-decl lf-idecl-safety !  lf-safety-safe odd lf-idecl-safety !
      ['] both even by 1 own class closed ;
    T{ all-safe -> outcome-invalid 0 0 }T

**M2. Reuse, blocking.**
- `src/bridge/add-decl.fs:204` `same-names?` rewrites `lists=` (`src/bridge/expr.fs:128`), which `module-export.fs:295` already
  uses for lists of names. Use `: same-names? ( list list' -- flag ) ['] name-eq lists= ;`.
- `src/kernel/environment.fs:671,673,676`: `lf-slot-relaxed?` is the third copy of one body. This is not a false positive of
  check-duplicates. Factor it:

      : lf-slot-marked? ( slot field -- flag )
        over lf-slot-rejected? if execute @ 0<> else 2drop false then ;
      : lf-slot-relaxed? ( slot -- flag ) ['] lf-slot-relaxed lf-slot-marked? ;   \ added and skipped alike

- `lf-grp-decl` (`environment.fs:1363`) is `lf-env-limit + lf-input-decl`, still written out in `env-publish.fs:273, 303, 309, 372,
  465`. Use the word there (a name such as `lf-span-decl` fits both uses).
The first two were tried in a second copy: the four test files above pass, and `tests/bridge/add-decl.fs` prints the same.

**M3. `print` calls a relaxed declaration "rejected"**, with no reason and no word of the relaxed mode
(`src/present/proof-outline.fs`, `lf-ol-outcome`; seen with `print --no-manifest tests/core/relaxed/unsafe-self.ndjson`).
It under-reports, so it is safe, but ADR 0023 R12 says reports name it. Fix: ask `lf-env-relaxed` there and print the line of
`lf-check-relaxed.`; add `print` to `relaxed.py --reports`. Else make it a plan row and say so in the ADR.

### Low

- **L1.** `env-publish.fs:328` `lf-look-uses?`: dropping `lf-look-seek` is caught by no test of the four. Add a candidate that used
  `lf-env-find` in a forced mode, and the fault.
- **L2.** `check-mutual.fs:89` `lf-mut-head`: dropping `lf-minfer-fuel @ lf-check-left !` is caught by none of the four, so the
  header's claim "the group shares one budget" is untested. Test: the least fuel of a group of two against that of its members.
- **L3.** `env-publish.fs:327` `lf-dep-allowed?` cannot fail once part 1 has passed and the modes are equal: its removal is caught by
  no test. Say in its comment that it is a second line, or remove it.
- **L4.** `check-mutual.fs:81`: `lf-caches-clear` in `lf-mut-member` changes nothing the tests see; `lf-minfer-start` empties the same
  caches before every inference. Harmless. The comment should say so.
- **L5.** A `"group"` on a theorem is ignored by the reader and the theorem judged in full (run). R11 says such a record is
  invalid. Correct the ADR's sentence or refuse the member. By reading, quotient and inductive lines have no such key either.
- **L6.** The publisher's "computed again" uses the check's own words (`lf-decl-mode`, `lf-group-kind?`, `lf-grp-safety?`,
  `lf-grp-params?`, `lf-grp-new?`). It guards against a wrong candidate, not a wrong rule. The ADR should say which.
- **L7.** `docs/user/COMMAND_LINE.md:705` says no command writes a group mark; `reexport` copies one.
- **L8.** Style, next section.

## What was attacked

1. **A false safe theorem.** Compared with pinned Lean by the author's own harness and new cases: an unsafe or partial constant in a
   type, a value, a `let`, a dropped argument, a projection's structure, a recursor's minor premise and major, universe-polymorphic
   use, an axiom's type, an opaque's type and value; opaque values not unfolding; proof irrelevance and unit eta through members;
   members named like library constants, constructors and recursors, in both orders; mixed, twice-named, differently
   parameterised groups; literals in a file without prelude. By hand-written files, judged by reading Lean's source: constructor
   and index types that name a relaxed constant, each of the four quotient names taken before and after, 12 combinations of
   safety and mark on `u : False := u`, theorems, axioms and opaques inside groups, a text proof with `--env` on a library that
   holds `u : False`. Every safe user was refused.
   `_unsafe_rec` and the axiom of Lean's fallback get no special path in the kernel: an ordinary unsafe group and an ordinary
   safe axiom (by reading).
2. **State across modes.** Mode, member and shown names live in the candidate, which every begin, view and replay erases. Caches are
   emptied per check and per inference. A set may hold relaxed slots; each slot's lookups are asked again in its own mode.
   Run: a snapshot of the same file without marks, used for the marked file: the relaxed ones are checked here, not taken, and
   writing a layer is refused. Six fuel limits: no stopped check is marked. 45 random files: 1 and 8 workers print the same.
   By reading: a saved file with mark bits is refused by `kind-flags` (snapshot-tier.fs), and an unsafe declaration a hand-made
   snapshot calls accepted fails the publisher's re-check. I made no such snapshot by hand.
3. **Lean's rules**, line by line: add_axiom, add_definition, add_opaque, add_mutual, check_constant_val, infer_constant. Modes,
   order of adding, and each rule agree.
4. **Random comparison.** 426 sequences of declarations (three seeds), 7,585 verdicts, 3,260 of them ok in Lean: no verdict differs.
   One reason code (94, a wrong `let`) is not in the author's REASONS table. In one batch Lean ran out of heartbeats at a
   non-ending unfolding (sequence 116 of 160); that sequence and all after it are not counted.

## Planted faults (ten, each against the four test files)

Caught 4: own name of the first member only; own definition hidden from conversion; own definition as a structure; unsafe axiom in
safe mode. Not caught 6: M1, L1, L2, L3, L4, and own parameters of the first member only (no real fault: the rule before it
demands equal parameters).

## Forth style

`forth-metrics.py` on seven changed files: 981 words, 65% of 1-2 lines, 33% of 3-5, 5 words of 6-7 lines (none new), none longer, no
missing stack comment. `check-mutual.fs`: 21 words, all within 5 lines. The factoring is good and the names are clear.

- `feed.fs:622` `feed-group-header` juggles the return stack; its 5 operations are the whole ratchet excess (159 over 154). Tried, the
  same four tests pass:

      : feed-group-head, ( mutual n -- outcome )
        outcome-ok lf-input-count feed, swap feed, swap feed, 0 feed, ;
      ... over feed-members !  dup feed-header!  tuck feed-group@ group-alone <> 1 and
          swap feed-members @ feed-group-head, ;

- `env-publish.fs:314` `lf-recheck-decl?` nests two `if`s in one word:

      : lf-recheck-shape? ( decl -- flag )
        dup lf-idecl-group ?dup if nip lf-recheck-group? lf-cand-added? 0= and exit then
        dup lf-idecl-block @ if drop lf-recheck-members? else lf-recheck-lone? then ;
      : lf-recheck-decl? ( -- flag ) lf-env-limit lf-input-decl lf-recheck-shape? lf-recheck-params? and ;

- `ndjson-emit.fs:181` is over 90 characters: break the line, do not raise the ratchet.
- Raising the other counts by 1 or 2 is reasonable.

**Module state.** `lf-mut-rules`, `group-texts` and the reader's `groups` shape are tables laid down while loading and only read later:
no finding. New mutable fields (`lf-cand-mode`, `-member`, `-shown`, `kd-*`, `ks-relaxed`, `bx-mark`, `bx-marks`) are in context records.

## Reuse

Searched: `check-duplicates.py`, `check-lib-callers.py` (clean), greps of `src/` for the slot tests, `lf-env-limit + lf-input-decl`,
name and list comparisons, users of `lf-idecl-block` and `lf-idecl-header`. Found: M2. The four groups of check-duplicates:
`lf-slot-relaxed?` is real; `axiom-json`, `lf-env-member` and `cinfo-mark` are false positives (record them with a reason).
The author's exceptions in `check-lean-sources.py`, `small-copies-allowed.txt` and `test_ndjson_emit.py` are narrow and right (by reading).

## Not run

Init, any tier, `make test`, the recorded suites, the style ratchet itself (the copy is no git repository), Gforth 0.7.3, a hand-made
hostile snapshot, `partial def` from Lean text, unsafe inductive types beyond one skipped case, the bridge against Lean's
addDecl; my case of an unsafe `String` beside a string literal gave no usable comparison (the harness left out the library's own). Run tools: Gforth 1.0.0, Lean 4.35.0. The probes are in the session's scratch folder `k6b-att`, which a reboot may clear.

## For the owner, in ten lines

1. Lean lets `unsafe` and `partial` definitions use themselves; they are checked but prove nothing.
2. This change makes LeanForth check them too, and mark them "relaxed" instead of skipping them.
3. The danger is an ordinary theorem that rests on one of them. I tried to build one in many ways and could not.
4. I compared about 7,600 random declarations with Lean 4.35.0: the same answer every time.
5. A relaxed definition is not reported as accepted anywhere I looked; one command, `print`, calls it "rejected", which is unclear.
6. One safety check in the kernel works but has no test; a later mistake there would go unnoticed. It needs one.
7. Two small pieces of code repeat existing words and should use them.
8. The comparison on all of Lean's `Init` has not been made yet; it must be, before the merge.
9. A review by an AI cannot prove there is no hole; it says what was tried.
10. Recommendation: approve once points 6 and 7 are fixed and the `Init` comparison shows no change.

## What became of the findings (the author's note, not re-reviewed)

Fixed on branch tr-6b, commits 9e042122 and the ones after it:

- M1: the `all-safe` test, and a test and a planted fault for each condition of the publisher and of the group's check.
- M2: `lists=`, `lf-slot-marked?` and `lf-span-decl` in place of the copies.
- M3: `print` says `relaxed (unsafe); proves nothing` or `relaxed (partial); proves nothing`, for each member of a group by itself.
- L1, L2: a test and a fault each. L3, L4: said in the source. L5, L6: ADR 0023's text corrected. L7: the user page. L8: style.
- Asked for with the fixes: snapshots made by hand (`tests/core/env-snapshot.fs`); every load is refused as a whole.
- Raised in the baselines, a reason each in the commit: nine style counts, three duplicate groups.

Still owed: the comparison of Init, the tier, and the owner's approval.
