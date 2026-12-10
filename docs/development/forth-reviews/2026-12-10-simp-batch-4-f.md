# Forth review: simp-b4-f (getFunInfo exact for simp's congruence)
Range 8db06fdd..98a0f935 (head 98a0f935). Findings: Blocking 1, Major 1, Minor 3, Low 3.
Verdict: may merge AFTER FIXES (B1 and M1; known items a-c stay with the fix agent).

## Findings
B1 src/front/fun-info.fs:308 is 92 chars; `python3 scripts/check-forth-quality.py` on the head prints
   "src/front/fun-info.fs: long lines 1 > 0" (baseline 0), so make test fails. Introduced by 98a0f935.
   Fix: break after the stack comment (and see m1, which rewrites this word anyway).
M1 isProp's whnfD under a reducible ambient is untested. Planted: fun-info.fs:116 lf-meta-whnf-d -> lf-meta-whnf.
   Survives defeq.fs, simp-meta.fs and instances.fs. Simp, the discrimination keys and by-cases call isProp under
   reducible. Lean's whnfD still unfolds a default definition there (probe: b : Id Prop, Lean isProp = true).
   Fix: in simp-meta.fs, `s" Id" fresh prop lf-mk-app s" b" binder constant b0`
   `T{ b0 ' lf-meta-is-prop lf-with-reducible -> true outcome-ok }T`, plus this fault in faults.d/simp-b4-f.toml.
m1 fun-info.fs:305-308: fi-class-of's `else false` and fi-ho-class's `0= if false outcome-ok` cannot be reached.
   fi-ho-class runs only after lf-type-instance? answered true, and that needs lf-menv-class?, which is the same
   lf-menv-data-decl + elab-class-of lookup. So known item (a)'s proposed sweep tests cannot reach them. If they
   were reached, they would answer "no flag, ok" where Lean has `unreachable!`. Fix: one lookup, fail closed:
     \ meta-env.fs: lf-menv-class-of ( name -- k true | false ), lf-menv-class? = lf-menv-class-of dup if nip then
     : fi-ho-class ( -- flag outcome )
       fi-t fi-head-name lf-menv-class-of if fi-args-ho? else false outcome-unsupported then ;
   Record the else as "unreachable: fun-info.fs:<line>" in the baseline.
   Item (a)'s third block (fi-ho-inst's isInstance refusal, :311) is reachable, but by a constructed telescope,
   not a sweep. Example: defeq.fs ho-run with an implicit `h : DecidableEq fu` (a reducible head, so
   lf-type-instance? is unsupported). My fault turning that refusal into `false outcome-ok` survives all three files.
m2 fi-pi-type? (fun-info.fs:292) runs whnf at least at default, and no test covers that. Planted: fi-whnf -> lf-meta-whnf.
   Survives all three files. Lean flags an earlier argument whose type only a default unfolding makes a pi, under a
   reducible ambient. Fix: hand-filled telescope with fu : InvImage r f (a regular definition, a pi only at default)
   at HAdd's position 2, run under lf-with-reducible: expect unsupported.
m3 tests/front/instances.fs:567: the pinned refusal is now `-> outcome-ok`, but `nip nip` drops the path, so its keys
   are never compared with Lean. Fix: pin the key count or heads, as line 561 does (`outcome-ok 4 outcome-ok`).
L1 fun-info.fs:283-291 says the order "refuses least". But the any-position pass runs whnf on argument types at
   every position, and Lean never does that for non-out positions, so a whnf refusal there refuses where Lean
   evaluates nothing. Say so in the comment.
L2 fun-info.fs:96-98: fi-at, fi-type and fi-class are walk registers. They are per context (context-record,
   ADR 0009), and nothing between a write and its read re-enters fun-info: whnf.fs has no hook back to it, and
   lf-type-instance? runs no whnf. Acceptable and documented; passing them through ok-any? would take 4 stack items.
L3 fun-info.fs:157-160: fi-pi-or also sets fi-src to -1, which means kinds come only from the declaration from then
   on. The comment should say so.

## Probes (pinned Lean 4.35.0 probe.lean vs LeanForth probe.fs, simp slice, getFunInfo under withReducible)
23 heads, comparing m, each parameter's binderInfo/isProp/isInstance/hasFwdDeps/backDeps, resultDeps,
getCongrSimpKinds and lf-meta-fun-info's higher-order (ho) refusal:
- 21 agree in every field: HMul.hMul, GetElem.getElem (ho on 3, fun-info unsupported), GetElem?.getElem! (ho),
  Nat.decEq, Omega.IntList.get, Id.run, Function.comp (n=63 and 5), Classical.choose, Decidable.byCases,
  Nat.cast, InvImage (63 and 3), Pi.instInhabited (an instance of pi type), Ne, Nat.lt_irrefl n=1,
  Membership.mem n=3, Decidable.decide, DecidableRel, Omega.LowerBound.sat, Functor.map.
- 2 refused, 0 different: Nat.lt_irrefl and Nat.not_lt_zero at n=63. Lean has m=2 [D f; DP back[0]], kinds [eq, cast]
  (Not unfolds to a pi). LeanForth answers m=1 unsupported: the binder kind of a pi that whnf made.
- isProp/isProof of locals (a : Omega.IntList, b : Id Prop, d : DecidableEq Nat, e2 : e with e : Id Prop): 8/8 equal.
  isDefEq e2 e3 (proof irrelevance) is true at default and at reducible. I did not print Lean's isDefEq.
Clause by clause:
- Telescope: withAtLeastTransparency default, then forallBoundedTelescope with whnfType false. The original type is
  kept, and there is no whnf once n is reached. LeanForth's fi-whnf is the same.
- isProp: whnfD fixes default whatever the ambient; LeanForth's lf-meta-whnf-d matches.
- Higher-order rule (FunInfo.lean:111-132): non-explicit binder, getAppArgs with no pis, 0-based positions, an
  earlier fvar, whnf(inferType arg) at least at default. All match, and only ExprDefEq reads the flag (grep of Lean).
Q3: Lean's telescope uses `whnf` under withAtLeastTransparency default, not whnfD. Under simp (reducible) that is
default; under `all` it is all. LeanForth does the same, so it never unfolds further than Lean.
Local-function and whnf-made kinds: the refusal is real. The binder_kinds record holds only the syntactic leading pis
(scripts/export_elab.lean binderTexts), so an index past them gives false and then unsupported. The only default
answer is the existing rule for a store pi that the binder table does not name.
Known (b)'s proposed fix is sound: name it "at least", unlike lf-meta-whnf-d, which isProp needs.

## Faults (single-file copy in farm/, run on defeq.fs, simp-meta.fs, instances.fs)
caught: fi-ho-arg? without the pi test (defeq); fi-out? -1 -> false (defeq, simp-meta);
cf2-meta-param-swapped (all three). The re-point to defeq.fs is honest: its direct lf-meta-param test catches it,
and elab.fs used to catch it only incidentally, through the old guess.
survived: isProp with ambient whnf (M1); fi-pi-type? with ambient whnf (m2); isInstance refusal read as no
flag (m1, known a); fi-reduce's whnf failure ending ok (known a, where a sweep is the right tool).

## Reuse and re-entrancy
Searched src/ for whnf-at-least copies (infer.fs if-whnf-d, known b), class-record lookups (meta-env
lf-menv-class?, which m1 shares), and position membership (lib/bounds.fs cells-has?, used). I did not run
check-duplicates.py or check-lib-callers.py (budget). No new module-level state; the three new fields live in
fi-state (context-record).

## Style (forth-metrics.py --words 10 src/front/fun-info.fs)
71 words: 1-2 lines 44 (61%), 3-5 lines 27, over 5 lines 0. Globals 0, context members 1, deep shuffles 1,
return-stack operations 9 (baseline 10), lines over 90 chars 1 (B1). The longest word is lf-meta-is-prop
(5 lines); the new fi-ho? has 4. No CASE, PICK or ROLL issues.

## Not checked
An irreducible definition head (none in the slice), the cost of isProp's whnfD, gforth-fast and 0.7.3, elab.fs,
the branch's own faults.d entries, the harness count 569/787, .lf twins (known c). Tokens: about 112k.

## Resolution

Fixed on branch `simp-b4-f-fix` (from `98a0f935`, branch simp-b4-f's head), range `98a0f935..2e78b37e`, and
re-checked (below). The faults are in `tests/mutants/faults.d/simp-b4-f.toml`; two older faults whose text the fixes
changed were re-pointed: `fe-infer-proj-type-not-whnf` (`tests/mutants/faults.toml`) and `s4d-class-any-data`
(`tests/mutants/faults.d/simp-family-4d.toml`).

| Finding | Status | Commit |
| --- | --- | --- |
| B1 long line | fixed: the line broken, then the word rewritten by m1 | `cc0245fe`, `4a5eb33d` |
| M1 isProp's whnfD under reducible | fixed: `b : Id Prop` under `lf-with-reducible` is a proof (`tests/front/simp-meta.fs`); fault `sb4f-is-prop-ambient` | `28a2729e` |
| m1 dead branches, two lookups | fixed: `lf-menv-class-of ( name -- k true \| false )` in `meta-env.fs`, `lf-menv-class?` on it; `fi-class-of` removed; `fi-ho-class` fails closed (unsupported), its else recorded as `unreachable: fun-info.fs:313` in `tests/coverage-baseline.json`; isInstance's refusal in `fi-ho-inst` tested with `h : Eq.ndrec fu` implicit (`tests/front/defeq.fs`; `DecidableEq` is not in the slice, `Eq.ndrec` is a reducible definition too); faults `sb4f-ho-inst-refusal-ok`, `sb4f-class-of-no-data` | `4a5eb33d`, `2e78b37e` |
| m2 fi-pi-type?'s transparency | fixed with `fn : Not (a = b)` (not `InvImage r f`, whose value is a lambda, no pi) at HAdd's out-parameter position under `lf-with-reducible`: unsupported; fault `sb4f-ho-pi-ambient` | `28a2729e` |
| m3 the path's keys | fixed: 4 keys, Add, id, *, * (pinned Lean 4.35.0's `DiscrTree.mkPath` of the same hand-built term, 2026-12-10) | `c350ac43` |
| L1 the order's comment | fixed (comment) | `2e78b37e` |
| L2 walk registers | nothing to do (acceptable, documented) | - |
| L3 fi-src -1 | fixed (comment) | `2e78b37e` |
| known a, never-run refusals | room sweeps of isProp and of getFunInfo on `fne : Not (a = b)` reach both whnf refusals (`tests/front/defeq.fs`); faults `sb4f-is-prop-whnf-refusal-ok`, `sb4f-telescope-refusal-ends` | `28a2729e` |
| known b, the copied word | `lf-meta-whnf-at-least-d` public in `whnf.fs` (withAtLeastTransparency .default whnf); `infer.fs`'s `if-whnf-d` and `fun-info.fs`'s `fi-whnf` removed; test in `tests/front/whnf.fs`; faults `sb4f-at-least-d-reducible`, `sb4f-at-least-d-fixed` | `f4f116b5` |
| known c, `.lf` twins | not done (token budget) | - |

## Re-check

An independent forth-reviewer re-checked `98a0f935..892ab252` on 2026-12-10: may merge after R1. It planted the
review's four surviving faults again (all caught) and 11 more (caught, except one that opens the unreachable
else of `fi-ho-class`, as expected).

| Finding | Status | Commit |
| --- | --- | --- |
| R1 (blocking, reuse) `src/front/tactics/decide.fs` `tdc-whnf` was a third copy of whnf at least at default transparency | fixed: it calls `lf-meta-whnf-at-least-d lf-must`; fault `decide-whnf-reducible` re-pointed and caught | `1b80b341` |
| R2 (low) a short comment line in `src/front/fun-info.fs` | fixed (rewrapped) | `1b80b341` |
