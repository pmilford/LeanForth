# Review of 977a84d91 (branch tr-own-4): the order in which a block with nested types enters Lean's map

Range: `977a84d91^..977a84d91` (`20523f4fb..977a84d91`). Findings: 0 high, 1 medium, 3 low. An AI review; it replaces no human review.

**Verdict: FIX FIRST, small.** The change itself is right: the order is Lean's, and nothing accepted, refused or reported changes.
Open are a missing test with its planted fault, one loop written twice, and three texts that no longer say what the code does.

## Findings

**M1 (medium, tests). Nothing fails when `nested-put` forgets `ks-keep`** (src/bridge/add-decl.fs:811).
`ks-keep` used to be inside `ks-insert`; now each other caller must remember it (the contract at session.fs:84).
With `ks-keep` removed from `nested-put`, tests/bridge/inductive.fs and tests/bridge/add-decl.fs both pass. The command then fails closed: on my
Order.lean, 150 refused, exit 1, no module file. So it is no trust hole, but every nested block would be lost and no unit test would say so.
Test, after `env-w` (inductive.fs:109); I ran it: it passes on the commit and fails with the fault:

    T{ env-w hd ks-inserted? env-w 3 [: 0 ?do tl loop ;] execute hd ks-inserted? -> true true }T

Fault for faults.d/tr-own-4.toml: old `  ks-keep  0 own-types# 0 ?do`, new `  0 own-types# 0 ?do`.

**L1 (low; reuse and factoring).** The loop "each of a run of them into the map" is written twice in one commit: `puts` (add-decl.fs:806) and in
`ks-insert` (session.fs:850). The range word belongs in session.fs, instead of `ks-put`. If the counter is the constructor's index
in the step, `type-put` also gets shorter. I ran this in a private copy: both test files pass.

    \ session.fs
    : ks-puts ( kenv i n -- kenv' ) bounds ?do i own@ counted environment-add loop ;
    : ks-insert ( kenv -- kenv' ) ks-keep  0 cinfos# ks-puts ;
    \ add-decl.fs, without puts
    : type-put ( kenv c k -- kenv' c' )   \ c: its first constructor's index in the step
      dup ctors-of# {: c k n :}  k 1 ks-puts  c n ks-puts  recs-from k + 1 ks-puts  c n + ;
    : nested-put ( kenv -- kenv' )
      ks-keep  own-types# dup 0 ?do i type-put loop drop
      recs-from own-types# +  ib-recs array-size own-types# - ks-puts ;

(The anchor of the fault tr4a-insert-not-the-kept and those of tr-own-4.toml change with it.)

**L2 (low, texts).**
- add-decl.fs, above `closure-stopped`: "kd holds what is owned until ks-insert, which does not recurse". It is now until `accepted`'s put
  (`ks-insert` or `block-put`); neither recurses.
- session.fs, above `ks-run`: "borrowed until ks-insert" and "A step that ks-insert does not follow is a branch no later set names": now `ks-keep`.
- docs/development/BRIDGE.md, "Every member is then inserted, or none": the order is not said there. One sentence is enough.

**L3 (low, tests).** The byte comparison (tests/elab/elab_output.py) has one safe nested mutual block. The other direction (a plain
mutual block entered type by type) and `unsafe` are held only by the unit test's double and by nothing. Files where the order does show, from my probes:
`mutual inductive EA0 : Prop | mk (h : And EA0 EB0) | z; EB0 : Prop | mk (h : EA0) | w (h : Or EA0 EB0)` (5 of 6 numberings
differ when always type by type), and an unsafe nested pair (review-977a/small/, see "Compared with pinned Lean").
Also: elab_output.py:6 is now 129 characters long.

## Question 2: trust

**The order is that of Lean 4.35.0** (src/kernel/inductive.cpp, `environment::add_inductive`).
- Without nested types Lean returns `aux_env`: `declare_inductive_types`, `declare_constructors`, `declare_recursors`, each over all types: `ks-insert`.
- With nested types it starts again from `*this`: for each type of the declaration the type, its constructors, `T.rec`; then `aux_rec_names` in order
  (`main.rec_1`, ...): `nested-put`.
- The test is Lean's too: `nnested` is not 0 exactly when there are more recursors than declared types.
- `unsafe` and indices take no other way in Lean, nor here. For ONE type with nested occurrences both orders are the same; only a mutual block shows it.

**Visible too early? No.** `block-put` is reached only through `judged-by`, after `stood?`, that is after the kernel's outcome for the whole block, the
look-up of the recursors' names and the warnings check. The map is a value: Lean gets it only as the answer of `kadd`, and no other task runs
between (`guarded`, `unswitched`).

**Left behind after a refusal? No.** The refusal branch drops the put and runs `give-back`, as before.

**A THROW half way?** As before the commit: `accepted` sets `kd-kenv` to 0 first, so a half-filled map is never returned (at worst it leaks). `ks-keep` has
then marked the block's slots, but `visible?` also asks `ks-finds?` of the caller's Environment, which lacks them. The new words between `ks-keep` and
the last put only read borrowed fields. The existing sweep that refuses each allocation (`nested-run`) goes through the new path and passes.

**Anything that reads the order?** The slots keep the step's order, and `ks-each`, the owners and the second check read slots. `build` cannot reuse a
module file with the old order: its record holds LeanForth's own sum (build-record.fs, `own-sum`). "Verdict version kept" is right.

## Compared with pinned Lean (whole module files, byte for byte)

| Files | this commit | parent (old order) | always type by type |
| --- | --- | --- | --- |
| 54 small ones: plain, indexed, mutual, one nested type, nested mutual, nested indexed, unsafe mutual, unsafe nested, Prop; 6 each | 54 same | 2 differ (nested indexed) | 7 differ (2 mutual, 5 Prop) |
| 60 more nested mutual ones with 2 to 5 recursors for nested types, 30 safe, 30 unsafe | 60 same | 7 differ (5 safe, 2 unsafe) | not run |
| the commit's own NESTED | same | differs at byte 2761 | not run |
| Order.lean, 60 blocks in one file, 2,316 declarations | same | same | same |

The differing 7 of the second row: Snestedm13 Snestedm16 Snestedm27 Snestedm29 Snestedm30 Sunestedm10 Sunestedm18 .
Order.lean shows nothing about the order (no two names of a block share a node there); it shows only that all else is equal.
Reports: for the 60 files the text before and after the commit differs only in the output folder's path. For Bad.lean (a nested block whose `W.rec_1` is taken, a
non-positive one, a name declared twice, an unknown constant) it is identical, and Lean's errors are the same as pinned Lean's.

## Tests and planted faults

tests/bridge/inductive.fs passes with gforth and gforth-fast 1.0.2, add-decl.fs too. 14 faults planted in a private copy, 13 caught, 1 missed (M1). Caught: the five
changed or new ones of the commit that touch add-decl.fs, "always nested", "never nested", the first recursor each time, recursor before the constructors,
the last nested recursor left out, constructor offset lost, only for one type, and `ks-put` without `counted`.
Classes: pass, refused, order, resources (sweep) are there; state after the add is M1; Lean compatibility is L3.

## Forth style

`forth-metrics.py --words 10`: add-decl.fs 245 words, 60% of 1-2 lines, 39% of 3-5, none longer; session.fs 230 words, 68% and 31%, none longer; no missing stack
comment. No new global, no new state (re-entrancy: nothing to name). `judged-by` with the put as an execution token is a good factoring. Style finding: L1.

## Reuse

Searched: `check-duplicates.py` (193 groups, none new or grown), `check-lib-callers.py` (clean), grep over src/ for ks-insert, ks-keep, ks-put, environment-add,
list-length, ind-ctors and the shape `bounds ?do i WORD loop`. `own-types#`, `ind-ctors`, `list-length`, `array-size` and `bounds` are reused. Found: L1 only
(two copies, both named there). The test's `names+` has no equal in tests/bridge/support.fs or env-double.fs.

## Not run

The planted fault tr4a-insert-not-the-kept as changed (only its near relative), `make tier`, `cover-changed`, `elab_output.py` as a whole (only its new file, by hand), Gforth 0.7.3, `--final`, `--no-machine-code`, a `module` header with nested
blocks, and Lean.Meta.Tactic.Grind.Arith.Cutsat.Types itself. The private copies (about 215 MB) are in .claude/work/own/review-977a/ and can go.

## Answer, 2026-12-31

All four taken as proposed: M1's test and planted fault (`nested-block-not-kept`), `ks-puts` in session.fs for both loops, the three texts, and an unsafe
nested and a plain mutual block in tests/elab/elab_output.py.
