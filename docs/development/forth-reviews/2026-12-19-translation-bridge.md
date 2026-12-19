# Forth review: tr-p4a, Lean's C++ expression functions (66872f49..9152994a)

Range reviewed: `66872f49..9152994a` (6 commits, worktree agent-a2a7bd8a3d1047da2).
Findings: **High 1, Medium 5, Low 5**, and the style ratchet ruling below (13 items, 9 REFACTOR).
Verdict: **CHANGES REQUIRED.** H1 gives wrong terms. M1-M4 block the merge under AGENTS.md
(tests, no coverage debt, re-entrancy, reuse).

What was run (all on gforth-fast 1.0 and pinned Lean 4.35.0; at most 2 processes; no suites):
- My own Lean probe: `probe/Probe.lean`, which is Bridge.lean's decoder plus my 111 cases and a `probeReport`.
  `lean` evaluated it, `scripts/dump_ir.lean --file` turned it into a seed, and the seed ran through
  `bin/leanforth run`. The probe is 3125 lines: 2220 term lines, 29 mvar expressions in a new context,
  7 levels, 10 sharing checks, 17 identity/truncation checks, one hasLooseBVar line and 36x36 pairs.
- 5 planted faults in a scratch copy, against the 5 unit tests, `run-bridge.py` and the probe.
- Depth limits measured for Lean and for Forth (`-m 1G -d 16M -r 16M -l 64M`).
- A live-blocks leak check over the fixture's contexts.
- `forth-metrics.py`, `check-duplicates.py`, `check-lib-callers.py` and `check-forth-quality.py`.
- Not run: `make cover-changed`, tiers, or the implementer's recorded runs.

## High

**H1 `src/bridge/mvars.fs:195` lift-cache: key and value are swapped, so pass 2 gives wrong terms.**
`2over 2over >r mv-lift r> -rot cache-put` leaves `e r k memo`. That stores the input e as the
*value* under the key (r, k). C++ (instantiate_mvars.cpp, lift_fn::apply) does `m_cache.insert({e,cutoff,amount} -> r)`.
- Consequence 1: a later lift of r itself, with the same k, returns the unlifted e. This happens when r is
  held only by its parent, so the origin redirect does not fire.
- Consequence 2: r is never retained, so origin and lift keys can be reused at a new address. C++ keeps r
  alive through m_cache.
- Consequence 3: the #14329 sharing is lost.

Reproduction:
- Context: `dA:=delayed [x] pA`, `pA := fun w => ?dB (G x)`, `dB := delayed [y] pB`, `pB := fun v => y`.
- Input: `instantiateMVars (fun z => ?dA (F z))`.
- Pinned Lean: `(fun z (fun w (fun v (G (F #2)))))`.
- Forth: `... (G (F #0)))`. #0 is bound by v, so the term is wrong.
- Probe lines that differ: pm 0, 4, 25, 27, 28.
- No committed test or planted fault catches it. The fixture's 600 mvar lines never lift a lifted value.

Fix (verified: the probe then gives 3125/3125 and run-bridge 6000/6000):
```forth
\ r cached under (e, k), e kept to the end: lift_fn's m_cache and m_saved.
: lift-remember ( e k m r -- e k m r ) {: e k m r :} e m save  r e k m mv-lift cache-put  e k m r ;
: lift-cache ( e k m -- r )
  3dup mv-lift cache-get if >r 3drop r> exit then  3dup lift-node lift-remember lift-origin ;
```
Also needed: the probe's `ctxP` chain as fixture cases, plus a planted fault for this line, for redirect and for origin!.

## Medium (each blocks the merge)

**M1 The tests miss whole classes of behaviour: all 5 of my planted faults survived every committed test.**

| Fault (scratch copy) | Unit tests, run-bridge | My probe |
|---|---|---|
| F1 mvars.fs:176 redirect guard `u>`->`u<` | all pass | 3125/3125 (only sharing changes) |
| F2 eq.fs:89 expr-equal ignores binder *info* (names still compared) | all pass | caught, 2 lines |
| F3 lt.fs:59 kvmap< end test reversed | all pass | caught, 12 lines |
| F4 bvars.fs:164 has-loose-bvar without the 32-bit cut | all pass | caught, 1 line |
| F5 level.fs:116 mk-max returns l2 when l1 = max l2 _ | all pass | 3125/3125 |

The missing classes:
- binder info under `equal`;
- the orders of data values and kvmaps (Int, Syntax, Bool, string, name; a shorter list);
- the C++ unsigned truncation of lift, lower and has_loose_bvar (s or i at or above 2^32, and 2^63);
- mk-max/mk-imax simplification branches, reached through instantiate-level-mvars;
- lift_fn's cache hits, redirect and origins, checked by pointer equality;
- the refusal sweep, which covers one input (d1-AB, 11 allocations) and none of the walks' memos
  (replace, eq, nmap!, scope-insert, lift cache).

Fix: fold `probe/Probe.lean`'s `pairTerms`, `probeExprs`/`ctxP`, `checks` and `hb` into Bridge.lean, add
F1-F5 to `faults.d/bridge.toml`, and sweep each walk with `tests/support/meta-sweeps.fs`.

**M2 `docs/development/BRIDGE.md:87-89` states coverage debt.** "Coverage debt remains... the differential test
runs those blocks, but as an end-to-end test it does not count". The owner rule of 2026-11-19 (AGENTS.md,
"No coverage debt") requires every never-run block of the branch's lines to be tested in the branch.
Pay it with unit tests, which M1's cases mostly provide.

**M3 Re-entrancy (FORTH_REVIEWER step 4a), `src/bridge/words.fs:61-62,82`.**
- `import-wids` (CREATE) and `import-count` (VARIABLE) are written by `bridge-import-from` while loading.
  No check stops a write after `context-sealed?`.
- Each import record's xt is written lazily at its first call, at run time, from any task. The header
  argues the value written is always the same, but rule 4a calls such a table blocking unless it is sealed.
- Fix: bind every import eagerly when the seed is loaded (`bridge-bind`, called by the IL loader after
  `load-seed`), and abort on a write once sealed. Or list the record in the sealed-globals set.
  The 12 `xt-table:` dispatch tables and the defers are filled at load time only: fine.

**M4 Reuse (step 3a). Each of these re-implements an existing or a general word.**
- `cell2 ( a b tag -- o )` (names.fs:26, 8 uses) is rt's `ctor-2 ( x0 x1 tag -- o )` (rt/ctor.fs:82).
- `some` (replace.fs:174) is rt's `option-some` (rt/ctor.fs:97).
- `var?` (bvars.fs:34) and `leaf2?` (mvars.fs:296) are the same word (check-duplicates 8acaacb7ba43).
  Make it one word in expr.fs, `local-var?`.
- Run-and-free-also-on-THROW is written three times: `guarded` (replace.fs:92), `eq-run` (eq.fs:136-138)
  and `mv-run` (mvars.fs:337-339). It is general: one library word, for example
  `: finally ( i*x xt x free-xt -- j*x )` in src/lib, with its tests and a fault, used by all three.
- `3dup`/`3drop` (words.fs:89-90) are general stack words. Gforth 1.0 has no 3dup. Move them to src/lib
  and replace `src/present/statement-forms.fs:167 lf-sf-copy` (check-duplicates 51b8f9fe036a).
- tests/bridge/support.fs:30 `list1` is `0 box list-cons`.
- level.fs:42 `by-lt` should be public and used for lt.fs's `entry<` pair (see the ruling, lt.fs).

What I searched: FORTH_LIBRARY.md, src/lib, src/rt (`ctor-2`, `option-some`, `list-cons`, `list-length`,
`name-hash`, `name-eq`), and grep for "also on a THROW" / `3dup` / `?room`. check-lib-callers passes.
- The Name map (names.fs: a memo of hash to a bucket List) is built on lib/memo, with Lean equality kept as
  Lean's. Accepted: lib/htab needs numbered records, and these entries are Lean objects.
- `cache-get`/`cache-put`/`cache-free` (replace.fs:83-86) are shared words over lib/memo. Accepted.
- The scope cache is instantiate_mvars-specific. Accepted.

**M5 Recursion depth: the native walks overflow at about 1/10 of Lean's depth.**
Measured on `F (F (... leaf))`:

| Function | Forth, -r 16M | Pinned Lean |
|---|---|---|
| instantiate1, abstract, eqv | ok at 300k, THROW -5 at 450k | ok at 4M |
| instantiateMVars | ok at 300k, THROW -5 at 450k | ok at 2M, "Stack overflow detected" at 4M |

Ruling: **ACCEPT native recursion** (the C++ order of visits is observable through caches and sharing, and
frames would add state), with three conditions:
1. Raise `-r` in scripts/leanforth-run.sh:140 to 128M (about 2.4-3.6M levels, Lean's own range;
   virtual memory only), or record the gap as a plan row.
2. Put the measured limits in BRIDGE.md "Recursion".
3. Add a test that an over-deep term ends in THROW -5 with the walk records freed. Counted objects on the
   data stack between levels leak on that path; that is acceptable only because the run ends.

## Low

- **L1 `bvars.fs:89` instantiate-core: rev variant with n = 0.** `instantiateRev #[]` and
  `instantiateRevRange b b` give back the input. C++ `lean_expr_instantiate_rev_core` tests only
  `has_loose_bvars`, so it builds a copy (probe `pc instRev0`, `pc instRevRange11`: Lean `~`, Forth `=`).
  Fix (verified): `2 pick 0= over 0= and 4 pick has-loose-bvars? 0= or if ...`, so n = 0 short-circuits only the forward variant.
- **L2 FORTH_LIBRARY.md (memo row).** `memo-each` has no planted fault (tests/mutants has none). Its row's
  callers column does not name the bridge or the sizes it passes (the library-profile rule). The change to
  memo.fs itself (lib/memo.fs:232-236) is fine: it walks entries oldest first and must not change the memo.
- **L3 Raw offsets** `8`/`16`/`24` in scope.fs:40-52 and mvars.fs:205-209, and `3 cells 8 +` / `4 cells 8 +`
  in expr.fs:79,82. Name them, e.g. `16 constant e-level-at`, `: past-data ( nobjs -- off ) cells 8 + ;`.
- **L4 Record fields used as registers.** mv-args/mv-fvars (mvars.fs:55-56, 267-274, 280) are set by
  `delayed` only to pass them to bind-fvars. Pass them on the stack (ruling, mvars.fs).
- **L5 Two edits outside the new folders.** scripts/leanforth-run.sh:140 and src/load/run.fs are fine: one
  entry loads rt, the bridge, then il, and the imports are bound lazily (M3). The FORTH_LIBRARY.md edit is
  fine apart from L2. The ratchet failures in src/rt/*.fs and src/lib/bounds.fs that check-forth-quality
  prints come from the base, not from this branch.

## Fidelity (step 1): branch by branch

These were read beside the 4.35.0 C++ and **match**:
- data.fs: expr.cpp 105-126 and level.cpp 44-52 (panic texts, cap 255, flags added).
- `lean_expr_instantiate_core`/`_rev_core`/`_range`/`_rev_range` (range panics, size_t lengths), apart from L1.
- `instantiate(a,s,n,subst)` as used by instantiate1 and apply_beta.
- `apply_beta_rec` (lam, let with zeta and i<n, mdata, rest by mk_rev_app).
- lift and lower: the 32-bit truncation, the overflow tests, and the `s < d` test on full words.
- `has_loose_bvar` (for_each_offset).
- `lean_expr_abstract_core`/`_range` (fvar and mvar by kind, the last first, min(n, size)).
- replace_rec_fn: caching of !is_likely_unshared, (node, offset), leaves cached.
- replace_fn: is_shared, no offset, Option unwrapping.
- for_each_fn<true>/<false> and find/findExt: atoms every time, the visited test before the step,
  apply_fn's spine.
- expr_eq_fn: hash, kind, atoms, the pair cache below the root on shared pairs, inner spine nodes not
  hashed, binder name and info, let nondep and name, kvmap and list_ref ==, data_value == with the eqp
  shortcut, literal ==, `compare` of levels.
- level operator==, is_lt for levels and lists, name::cmp_core.
- expr_lt is_lt: kind, hash, `a == b` by is_equal, field orders, let nondep first, fvars by name with no
  lctx; data_value and list_ref `<`.
- mk_max, mk_imax, update_max, update_succ, map_reuse (the last first, earlier cells rebuilt).
- Pass 1: get_assignment with the normalized set and write-back, visit_app_beta, the pending test in
  visit_app and visit_mvar, the cache.
- Pass 2: visit's early exit, lookup with result scope, fvar and mvar not cached, the binder and let depth;
  get_assignment in outer and inner mode; visit_delayed (args first, push, entries, inner visit, pop,
  clamp, restore in forward order, the duplicate-fvar quirk kept, apply_beta of the extras);
  is_resolvable_pending (states 0/1/2) and is_resolvable_expr; lift_fn's bvar case, redirect guard,
  cache_it and origin at cutoff 0, apart from **H1**.
- scope_cache push, pop, rewind, lookup and insert.

**Differs:** H1 and L1 only.

The probe gives 3118/3125 lines equal before the fixes and 3125/3125 after. Every big-range line
matches (bvars at 65535, 65536, 65537, 100000, 1048571; lifts to 1048574; instantiate at 1048570), as do
nat literals at 2^63 and 2^64 and above, levels with max/imax/params/mvars, and mdata, proj and let
with both nondep values.

Not checked:
- `expr-dbg-to-string` (not ported; documented).
- The C++'s rc -1 of multi-threaded objects (no MT runtime here).
- Lean's `lean_internal_panic` aborts the process, while the port THROWs -4310 (documented).

## Reference counts (step 3)

On the copy (H1 and L1 fixed), after a warm-up run, the live-blocks delta was **0** for each of:
- instantiate-expr-mvars on the 33 fixture expressions in all 8 contexts;
- instantiate-level-mvars on the 9 levels in all 8 contexts;
- all 33x33 pairs through eqv, equal, lt and quick-lt;
- instantiate1, abstract, instantiate, instantiate-rev, lift, lower and has-loose-bvar on the 33 terms.

The committed mvars.fs checks 3 runs and one malformed node. Panic paths: the records are freed under
CATCH (guarded, eq-run, mv-run). Partial results on the data stack leak on a THROW from depth (M5).
H1's swapped put is balanced for counts (it incs e, and the free decs it) but holds e rather than r.

## Style ratchet ruling (step 4). Apply it literally

| Item | Ruling | Reason / replacement |
|---|---|---|
| mvars.fs: 73 shuffles, 123 rstack | REFACTOR | Locals for the 4-5 item words. `delayed`, `written`, `assigned`, `redirect`, `origin!`, `lift-cache` and `s-entry`: code below. `lmap`, `args`, `bind1`/`bind-fvars` (a and fvars on the stack, not in mv-args/mv-fvars). |
| mvars.fs: 2 long words (`delayed` 7, `app2` 6) | REFACTOR | `delayed` below. `app2`: factor `delayed-of ( e m mid -- d true \| false )`, which gives d only when the arity is enough. |
| mvars.fs: 5 globals | ACCEPT | xt-table dispatch, filled at load. |
| bvars.fs: 19 shuffles, 29 rstack | REFACTOR | The repeated `tuck walk-f ! tuck walk-n ! tuck walk-s !` becomes `: walk-sets ( s n x w -- w ) tuck walk-f ! tuck walk-n ! tuck walk-s ! ;`, used by shift, inst-walk, expr-instantiate1 and abstract-core. `var-index` and `inst-bvar` use locals. |
| scope.fs: 17 shuffles, 42 rstack | REFACTOR | `scope-insert`, `re-find` and `entry` use locals (below). Named offsets (L3). |
| expr.fs: 25 shuffles | REFACTOR | The update words use locals. Drop `same2?`, `keep` and `4 roll` (below). |
| expr.fs: 18 globals | ACCEPT | They are `import:` records, after M3's eager bind and seal. |
| eq.fs: 37 rstack, 2 globals | REFACTOR rstack / ACCEPT tables | `eq-run` becomes the shared `finally` (M4). |
| lt.fs: kvmap< 6 lines | REFACTOR | `: entry<=> ( p1 p2 -- n ) ['] entry< by-lt ;` and `... 2dup ['] hd 2each entry<=> ?dup if nip nip 0< exit then ...` (3 lines). |
| level.fs: level-lt? 8, levels-lt? 7 | REFACTOR | Code below. |
| level.fs: mk-max 7 | ACCEPT | A 1:1 transcription of level.cpp's if-chain of 7 cases. Add a comment that says so. |
| data.fs: 16 rstack | ACCEPT | Straight-line bit packing that mirrors the C. |
| 61 lines over 90 chars | REFACTOR | All of them: wrap at 90. src/load/bridge.fs (2) and run.fs (1) too. |

Replacement code (Forth-2012 locals; `run` has a 64 MiB locals stack):
```forth
: written ( mid m a a' xt -- a' ) {: mid m a a' xt :}
  a a' <> if a m save  a' mid m xt execute then  a dec a' ;
: assigned ( x mid m xt -- ) {: x mid m xt :}
  m mv-mctx @  mid dup inc  x dup inc  xt execute  m mv-mctx ! ;
: redirect ( e k m -- r true | false ) {: e k m :}
  e likely-shared? 0= if false exit then  e m origin@ 0= if false exit then {: o s :}
  k cutoff s u> if false exit then  o  s k amount + $ffffffff and  m lift true ;
: origin! ( r e a m -- ) {: r e a m :}
  r 0 m mv-origin memo-at if exit then
  e dup inc a box 0 ctor-2 {: p :}  p r 0 m mv-origin cache-put  p dec ;
: lmap ( ls m -- ls' changed? ) over scalar? if drop dup inc false exit then {: ls m :}
  ls tl m recurse {: t' t? :}  ls hd m lvisit {: h' :}
  h' ls hd <> t? or if h' t' 1 ctor-2 true exit then  h' dec t' dec ls dup inc false ;
: args ( e m -- a ) {: m :} 0 box mk-empty-array-with-capacity swap
  begin dup app? while dup app-arg m pass-visit rot swap array-push swap app-fn repeat drop ;
: delayed ( e m d -- r ) {: e m d :}
  e m args {: a :}  m mv-scope scope-push  a d d-fvars m bind-fvars {: saved :}
  d m pending-value dup m visit2 swap dec {: v :}  m leave-scope  saved m unbind
  v  a array-size d d-fvars array-size -  a array-cptr apply-beta  v dec a dec d dec ;
: scope-insert ( r k1 k2 rs sc -- r' ) {: rs sc :}  sc claim {: slot :}
  slot sc fresh rs reuse rs cut slot !
  dup dup inc sc sc-gens @ dup inc sc sc-level @ rs entry  slot @ 1 ctor-2 slot ! ;
: update-app ( e f' a' -- r ) {: e f a :}
  f e app-fn = a e app-arg = and if f dec a dec e dup inc exit then  f a expr-mk-app ;
: update-binding-info ( e d' b' bi -- r ) {: e d b bi :}
  d e binding-domain = b e binding-body = and bi e binding-info = and
  if d dec b dec e dup inc exit then
  e 0 field+ d b bi  e expr-kind k-pi = if expr-mk-forall else expr-mk-lambda then ;
: update-let ( e t' v' b' -- r ) {: e t v b :}
  t e let-type = v e let-value = and b e let-body = and
  if t dec v dec b dec e dup inc exit then  e 0 field+ t v b e let-nondep expr-mk-let ;
: level-tests ( a b hash? -- n ) {: a b h :}
  a b lt-depth ?dup if exit then  a b lt-kind ?dup if exit then  a b h lt-hash ;
: level-lt? ( a b hash? -- flag )
  >r 2dup = if 2drop r> drop false exit then  2dup r@ level-tests ?dup if nip nip r> drop 0< exit then
  2dup level= if 2drop r> drop false exit then  over level-kind 4 < if r> lt-children exit then
  r> drop ['] level-id 2each name< ;       \ level-id: the param's or mvar's name, 0 ctor-get
: levels-lt? ( as bs hash? -- flag ) {: h :}
  begin over scalar? if nip scalar? 0= exit then  dup scalar? if 2drop false exit then
    over hd over hd level= while ['] tl 2each repeat  ['] hd 2each h level-lt? ;
```
(`bind-fvars` then takes `( a fvars m -- saved )`, and `bind1` reads a and fvars from its arguments.)

## Forth style: metrics summary

`python3 scripts/forth-metrics.py --words 10 src/bridge/*.fs`:
- 11 files, 469 words. Words of 1-2 lines 366 (78%), 3-5 lines 96 (20%), 6-10 lines 7, over 10 lines 0.
- Globals 32: 17 import:, 1 import-boxed:, 12 xt-table:, 1 CREATE, 1 VARIABLE. Locals 0.
- Deep shuffles 158; return-stack operations 370; lines over 90 characters 61.
- Longest words: level-lt? 8, mk-max 7, levels-lt? 7, delayed 7, kvmap< 6, app2 6, re-find 6.

`check-forth-quality.py`: the ratchet fails in all 11 bridge files and in src/load/{bridge,run}.fs, and no
logged review covers the 5 commits yet (this report is that review).

Remaining uncertainties:
- I did not run `make cover-changed`.
- The leak check used the fixture's contexts, not ctxP: a harness built on a second seed failed on Lean
  constants, which may be my harness's fault.
- Depths were measured on application chains only; binder chains also use the locals stack.

An AI review does not replace the owner's required human review.
Probe files: the reviewer's probe (Probe.lean, gen.py, cmp.py, lean.out), planted faults (faults.py) and depth
harness were kept outside the repository. The fix round took them in: the probe's 111 cases are
`scripts/bridge_fixtures.py`'s `probe_cases`, its lines `tests/bridge/fixtures/Bridge.lean`'s `probeLines`, the
faults `tests/mutants/faults.d/bridge.toml`, the depth harness `tests/bridge/deep.fs`.
