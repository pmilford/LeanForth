# Forth and kernel review: Lean's Expr.Data in the term's data word (2026-12-18)

ADR 0022 (owner's approval of 2026-12-17 in docs/project/OWNER_DECISIONS.md): the term's 32-bit
data word holds Lean's Expr.Data without its hash for every node, built by one shared builder
(src/core/expr-data.fs); the kernel refuses a declaration that mentions a term or level
metavariable (Lean's check_no_metavar, diagnostic 102); the snapshot tier's version is 2; the
front end's walks skip subterms by the cached bits as Lean does with hasMVar, hasFVar and the
loose-variable range.

Range `739f407e..52fdd87d` (branch hasmvar, rebased on main before the merge by the orchestrator: two
textual conflicts in the converter, resolved to main's code with the data word's new reader
names). One independent review by the Forth reviewer (Opus) of the head before the fix round,
kernel first; the fix round's changes were not re-reviewed by an agent: they are tests, planted
faults and the reviewer's own proposed one-line changes, and the orchestrator read the kernel
part of that diff (the shared step of the metavariable rule and three readers through
`lf-term-loose`). An AI review does not replace the owner's human review.

## Outcome

- No way found for the checker to accept a declaration Lean rejects: every definition, theorem,
  opaque, axiom and inductive block passes the metavariable rule before the kernel's caches see
  it; quotient records skip it as Lean's add_quot does; a snapshot, a layer or a parallel job
  cannot carry a metavariable. The rule runs before the type is checked where Lean checks the
  type first: both reject, the reported reason can differ.
- The data word equals Lean's mkData for every constructor; every kernel and core reader of the
  word was traced (the table below); a fresh snapshot save equals the translated fixtures byte
  for byte apart from the build information.
- Findings: 0 blocking, 0 high, 4 medium (three untested places, one duplicated step), 5 low,
  and style points. All fixed in the fix round, each with a test and a planted fault.
- Answers that moved to Lean's, each cited in the code: `contradiction`'s test of free
  variables on a term that holds a metavariable (Contradiction.lean:200; pinned Lean confirms by
  a hand-run file, the LeanForth side is pinned at unit level); `decide`'s order of zetaReduce
  (Decide.lean:24-33); a metavariable under an annotation counts (Expr.lean's mdata data;
  WHNF.lean's withNatValue), found by tests/front/defeq.fs in the orchestrator's tier run and
  re-pinned.
- On the head before the rebase (the orchestrator's runs, 2026-12-18): `make tier` passed in
  every part but one target that read the main checkout's version 1 snapshot; with the version
  2 snapshot: `make reference-omega-init` 397 of 398 equal, 0 different;
  `make reference-hand-init` 29 proofs equal; `make reference-simp-init` 715 of 787 equal, 0
  different. The five slowest omega helpers: 188.7 s before, 52.2 s after on Gforth (the
  implementer's run), every verdict and digest unchanged.

## Open (plan 9.4.8z22)

- `lf-fvar-mvar-tag?` (src/core/mvar-leaves.fs) has no caller in src/ any more.
- An annotation over a child without a data word is not entered by the hasMVar walk; no word
  builds such a child.

## The review, as reported

**Range reviewed: 6a4e10c5..1153d2b2** (branch hasmvar, slices A1 and A2). **Findings: 0 blocking, 0 high, 4 medium, 5 low.**

**Verdict for gate item 3: open findings, none of them soundness findings.** I found no way for the checker to accept a declaration Lean rejects. Verdicts match Lean on every route I traced. Diagnostics can differ in order: M runs before the type is checked, while Lean checks the type first. Both give "rejected". The medium findings are test gaps plus one reuse finding.

## Kernel

**Step M covers every route.**
- Every definition, theorem, opaque and axiom passes through the audit, the first step of each table (check-declaration.fs:283-287, 201).
- A block's audit is its first step (check-block.fs:711, inductive-block.fs:581).
- Quotient records skip M, as Lean's `add_quot` does.
- The compact tier has no metavariable record kind, so a snapshot, a layer or a parallel job cannot carry one.
- The front end loads no src/kernel file; I intersected the kernel's word definitions with the front end's tokens and found none. Its declarations reach the kernel through export, stage and check.
- M reads both bits ($600), which equals Lean's `has_metavar` (expr.h:149, 357). It rejects with 102, never stores and charges no fuel.

**Data bits.** Every constructor matches Lean's `mkData`: bvar, fvar, mvar (term bit only), sort and const (OR of their levels' bits), app, lam/pi (body range minus one), letE (let range, flags and saturating depth worked through by hand), lit, proj, mdata. Depth saturates at 255. A concrete Sort with no data is sound: readers treat it conservatively, and no src word builds one.

**Snapshot.** A fresh save of v9 kinds at 1153d2b2 is byte-identical to the translated fixture except the build-information section (commit and engine) and its hashes. The ac4cb816 golden files changed only the `tier` hash. Keeping container version 1 is right: the container layout did not change, and tier version 1 is refused as unsupported (snapshot-tier.fs:564).

## Findings

**Medium**
1. **M before U2 in blocks is not pinned.** Fault: swap `lf-ind-m` and `lf-ind-u2` (inductive-block.fs:584). It **survives** tests/core/check-block.fs. With the swap, a hole beside an unsupported form in a constructor ends unsupported, where Lean rejects it. Fix: add that check-block case, expecting rejected 102, and add the fault.
2. **The spine-cell fix is not pinned.** Fault: revert `mv-spined?` to `mv-app?` (mvars.fs:790). It **survives** tests/front/mvar-bits.fs. The reverted code reads a cell that was allocated but never written (`mv-spine-block` does not erase it), so the test passes on whatever memory holds. Fix: a case whose skipped first part is an application, with that memory poisoned first, plus a fault.
3. **Contradiction's `!hasFVar` gate is not pinned** (contradiction.fs:155). Fault: delete the gate. It **survives** batch-a/test.fs. My unit probe catches it: with `h : ?m a` and `?m := fun _ => True ∧ False`, contradiction gives 449 with the gate and 0 without it. Fix: move my probe's four cases into batch-a and add the fault.
4. **Reuse: M's step is copied** between `lf-check-no-mvar`/`lf-check-mvar-dispatch` (check-declaration.fs:145-153) and `lf-ind-no-mvar`/`lf-ind-mvar-leaf` (inductive-block.fs:364-368). Factor into constant-term-scope.fs:
```forth
: lf-cts-leaf-no-mvar ( walk site -- outcome ) swap walk-node @ swap lf-cts-no-mvar ;
: lf-cts-root-word ( root site -- outcome true | root false )
  over lf-term-data@ if drop lf-cts-no-mvar true else drop false then ;
```

**Low**
1. `lf-meta-mvar-free?` (meta-spine.fs:137) answers by tag for an annotation whose word has the term-metavariable bit. Lean's `hasExprMVar` is true there, and `lf-meta-has-mvar?` now counts it. The walk fallback `abl-hole?` (app-builder.fs:380) misses the same case. The branch did not change this behaviour. Fix: read the word first.
```forth
: lf-meta-mvar-free? ( term -- flag )
  dup lf-term-data@ if nip lf-data-expr-mvar? 0= exit then
  dup lf-term-binary? if drop false exit then lf-term-tag@ lf-tag-mvar <> ;
```
2. `check-proj` and `check-mdata` (compact-exprs.fs:219, 256) apply `lf-data-deeper` to a child that may have no data. The result is "no data" plus depth bits, not the canonical unknown word, though `lf-data-deeper` documents a known word. It is harmless. Fix: a one-child builder, `: lf-data-over ( d -- d' ) 0 swap false lf-data-pair ;`.
3. `lf-cd-word` and `lf-cd-flags` (caches.fs:334-338) have no product caller. `lf-cd-word` also returns the unknown word for a range of 2^20-1. Move them to tests/support.
4. Untested: a heap refusal during M's walk, which should give full.
5. The surviving fault `terms-input-binder-store-node`: the guarded code does not read out of bounds. The fault does: `lf-tin-at` for an index at or above the base addresses past the input's records, so whether the fault survives depends on what memory holds. Fix: a test view with a binder record just past the end of the input, or list the fault as a gap.

## Readers of the data word (1b)

| Reader | Bits read | Answer on a kernel term |
|---|---|---|
| caches.fs 247/296 (`lf-term-facts`) | any word | Caches mvar nodes now; safe, since M runs first and no kernel input has a metavariable |
| check-declaration 152/179, inductive-block 367/377 (U2 shortcut) | known | Unchanged |
| constant-term-scope 69 (`lf-cts-word?`) | range, fvar | Exact |
| constant-term-boundary 379 (audit epoch) | known, fvar | Unchanged; an mvar fails the graph audit and is not memoized |
| whnf 248-251, mixed-open 233-239/342-345, mixed-rebuild 52, iota 142, mixed-infer 279/341/599 | range, fvar | Exact |
| mixed-level-substitute 164 | params | Same as Lean |
| mixed-compare 209 | whole word | Still a function of structure |
| convert-stored 118, expr-remap 79-84 | depth, range (tier only) | Unaffected |
| snapshot-tier 334 | whole word, recomputed | Includes the new bits |

## The three answers that became exact
- **Contradiction:** matches Contradiction.lean:200. I built no pinned-Lean twin. Lean closed the header form `(h : (fun _ => True ∧ False) a)`, probably by beta-reducing at elaboration. `refine (fun (h : (_ : Nat → Prop) a) => ?_) …` did not unify.
- **Decide's order:** matches Decide.lean:24-33 exactly.
- **Hole under an annotation:** matches Lean's mdata flag (but see Low 1).

## Probes and faults
- Kernel: 8 declarations, all rejected with 102 at the audit: an axiom's type, an opaque's value, a level metavariable under imax/max, a hole under an annotation, a hole in a let's value, a hole in a let's type, a theorem's type, a level-metavariable Sort under a root without data. Plus 3 data-word checks.
- Front end: 5 contradiction unit cases, all as Lean's source predicts.
- Faults: 9 planted, 6 caught (let depth, annotation without data, tier projection depth, declaration M after U2, decide's zetaReduce, checkAssignment's fvar test). Three survive the repository's tests: the block order, the spine fix and the contradiction gate.
- Not done: the brief's 12 surface texts compared with pinned Lean (budget).

## Forth style, reuse, re-entrancy
- `forth-metrics.py --words 10`, 17 files: 1617 words, 74% of 1-2 lines, 12 of 6-10 lines, none longer, no locals, globals 18, none new.
- The longest touched words are CASE tables: `lf-cterm-leaf-data` (10 lines) and `lf-level-params-of` (6 lines).
- `let-data` (compact-exprs.fs:212) uses `2 pick` and juggles the return stack. Factor:
```forth
: let-word ( top exprs -- d valid? ) 2dup lam-data 2swap child-b rot and >r swap lf-data-let r> ;
: let-data ( top exprs -- top exprs valid? ) 2dup let-word >r data! over record-let? r> and ;
```
- Reuse:
  - check-duplicates.py: 186 baseline groups, none new. check-lib-callers.py: passes.
  - Small reuse points: `lf-term-no-params?` is `lf-data-param-bit lf-term-word-free?`, and `lf-meta-has-fvar?` belongs with the other readers in terms.fs.
  - The kernel's `lf-term-data@ if lf-data-loose` copies could use `lf-term-loose`.
- No new module-level state: `tf-skip` is a field of the existing context record, and M uses the context's walkers and marks.

## What I ran and did not
I waited until `make daily` ended before running anything. I then ran at most 2 processes at a time, all on bundled Gforth from a `git archive` in `the scratch folder hasmvar-review/`:
- my probe files `tests/core/probe-m.fs` and `tests/front/tactics/batch-a/probe-contra.fs` there;
- pinned Lean on `the scratch folder probes/contra.lean`;
- the fault runs (expr-data, check-block, check-declaration, mvar-bits, batch-a, decide, defeq tests);
- one `--save-snapshot`;
- forth-metrics, check-duplicates and check-lib-callers.

Not run: any tier or suite, `make cover-changed`, gforth-fast, the pinned-Lean comparison targets. An AI review does not replace the owner's gate approval.
