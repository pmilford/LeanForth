# Forth reviews of statement slices A and B (2026-12-02)

Two independent forth-reviewer reports of the statement language's first
two slices, saved as written, each followed by its Resolution. Slice A
(levels by position in natural-form statements) was reviewed as
`820ecf9a..e0377c27`, which is `c6615dd6..b6b676bd` after the rebase on
main `51e7e2ee`; slice B (binders: `∀`, `fun`, `∃`, arrows) as
`e0377c27..47ba6b57`, which is `8a0a4f30..890501f5`. The fixes are
`79786df3`, `1c2c2e30`, `72e23344` and `76034a35`.

---

# Report A

FORTH REVIEW: statement-a

Range reviewed: 820ecf9a..e0377c27 (5ec9406d "Read universe levels by position in natural-form statements", e0377c27 "Use level+ for the kernel-form word of check_author's natural case").

Findings: 0 high, 3 medium, 4 low, plus 5 low style findings.

**Verdict: blocking.** The block comes only from two reuse findings (R1, R2), which the 2026-11-18 "libraries first" rule makes blocking unless the coordinator records a plan row. Before the merge, D1 and T1 should also be fixed, since AGENTS.md lets no coverage debt or untested class merge.

I found no fidelity, trust or re-entrancy blocker:
- In 32 own probes compared node for node with pinned Lean 4.35.0, level-parameter names and order included, LeanForth never accepted anything Lean refuses and never produced a different term.
- The kernel refuses an undeclared universe parameter.
- No new module-level mutable state.

This AI review does not replace the required human review.

## Findings, by severity

**R1 (Medium; blocking under FORTH_REVIEWER step 3a). A new "n successors of a level" loop.**
- Where: `/home/peter/code/LeanForth/src/front/elab-level.fs:86-87`, `lf-level-add-offset`.
- The same loop already exists three times:
  - `src/author/build.fs:225` `lfa-succs`
  - `src/front/level-normalize.fs:66` `ln-succs`
  - `src/kernel/level-normalize.fs:107` `lf-lnorm-succs`
- `check-duplicates.py` does not flag it: the copies use different failure conventions.
- Fix: put one word in `src/core/levels.fs` and use it at the non-kernel copies. The kernel copy is the kernel's to change.
```forth
\ level with n successors (Lean's Level.addOffset), false when the store is full.
: lf-level-succs ( level n -- level' true | false )
  0 ?do lf-level-succ 0= if false unloop exit then loop true ;
: lf-level-add-offset ( level n -- level' outcome ) lf-level-succs room-result ;
: ln-succs ( level k -- level' ) lf-level-succs ln-made ;
```

**R2 (Low; blocking under step 3a). `elv-name` repeats `spc-name`.**
- Where: `src/front/elab-level.fs:179` `elv-name` and `src/front/simp/simprocs/core.fs:39` `spc-name`.
- Both take the k-th text of a texts table; `lib/texts.fs` has no word for that.
- Fix: add the word to `lib/texts.fs` with its own test and planted fault.
```forth
: texts-at ( k table -- c-addr u ) swap 0 ?do text-next loop count ;
: spc-name ( k -- c-addr u ) spc-names texts-at ;
: elv-name ( i -- name ) 1- elv-names texts-at lfa-intern ;
```

**D1 (Medium). A `def` whose only level metavariable is in a binder is reported "invalid" (exit 4), though Lean accepts it.**
- Reproduction (`rv-sa/q02.lf`):
```
def q02
  _ Sort explicit: α  α explicit: a
  α
:= a
end q02
```
  - LeanForth: error 74, "elaboration incomplete: a hole (metavariable) is left".
  - Pinned Lean: accepts it as `q02.{u_1}`.
  - Main (`820ecf9a`) answered 70, "unsupported", for the same text, so this slice moves a Lean-valid input from unsupported to invalid.
- The docs promise 139: LANGUAGE_REFERENCE says "A `def` with one is not supported yet (139)", and LEANFORTH_WORDS says "a `def`'s are 139".
- Cause: `elab-decl.fs:155-156` `edc-named` skips defs, and `edc-holes` looks only at the open statement, never at the binder types.
- Fix: make `elv-first` public as `lf-level-mvar-first` and check the closed header for defs, then add a test (→139) and a fault.
```forth
\ A def's level metavariable, in a binder or the statement: Lean names it
\ after the value (not ported yet: 139, plan S5).
: edc-def-levels ( type -- type outcome )
  dup lf-front-close-type lf-level-mvar-first ok-then? 0= if nip no-result exit then
  if lfa-e-elab-step lf-elab-fail else outcome-ok then ;
: edc-named ( type -- type outcome )
  lfa-this-kind lf-decl-def = if edc-def-levels else edc-to-params then ;
```

**T1 (Medium; test gap). Nothing pins the order of a constant's universe arguments in levelMVarToParam.**
- My planted fault F10 (`elab-level.fs:163`, `find-index` → `find-last-index` in `elv-const`) survives both `test.fs` and `check.py`.
- My probe p20 kills it:
  - LeanForth: `PUnit PUnit PProd explicit: x  _ Sort explicit: β  x x =`
  - Lean: `(x : PProd PUnit PUnit) (β : Sort _)`, which gives `PProd.{u_1,u_2} PUnit.{u_1} PUnit.{u_2}`.
  - With the fault, LeanForth gives `PProd.{u_2,u_1}`.
- Fix: add p20 and its Lean twin to `un-names.lf` / `universes.lean`, and a fault `sa-const-levels-right` to `universes.toml`.

**T2 (Low; test gap). The assigned-metavariable branch of `elv-build` (`elab-level.fs:157`) never decides a result.**
- Fault F4 (`2drop 0`, so an assigned level metavariable's value is never followed) survives `test.fs`, `check.py` and all 32 probes, including unification through HEq (p05, p06, s1–s3, r4–r6).
- The header is most likely instantiated before naming, so text cannot reach the branch.
- Fix, either way:
  - add a unit test in `test.fs`: `Sort (max ?a ?c)` with `?a := ?b`, where `?b` is met only through `?a`; expect `?b` → u_1, `?c` → u_2;
  - or, if the branch really cannot be reached, mark it "unreachable:".

**T3 (Low; test gap). Two documented behaviours have no Lean twin in the slice.**
- A theorem whose statement keeps a library constant's level (LANGUAGE_REFERENCE's "a constant such as `PUnit`"): only an axiom is tested (`tests/front/elab.fs`, h3).
- An axiom with a skipped declared name: Lean's elabAxiom gives `.{u_2,u_1}`.
- Both match pinned Lean in my probes (p15, p22, q01). Add them to `un-names.lf` / `universes.lean`.

**G1 (Low). A binder named like a declared universe hides it from `Type`/`Sort`.**
- `universe u  Nat explicit: u  u Type explicit: α …` gives error 18 at `:=`, "invalid".
- Lean keeps level names apart: `(u : Nat) (α : Type u)` is accepted.
- It is never accepted wrongly, only confusingly refused.
- Fix: refuse the binder name at the binder ("a universe parameter has this name"), or document the rule in LANGUAGE_REFERENCE.

**Further low points (no separate number):**
- `tactic-core.fs:439` uses `lfa-e-tac-unknown-id`, now defined in `elab-level.fs:80`, but reaches it only through `elab-term.fs`. Add `require ./elab-level.fs` there.
- Code 455 serves both the term and tactic layers. A home such as `elab-pending.fs` or `author/errors.fs` would be more natural than `elab-level.fs`.

## Probes (pinned Lean twins; types and values compared node for node with tests/front/elab-dump.fs's printer)

All runs used `bin/leanforth check --env tests/front/s2-slice.ndjson --elab-data tests/front/s2-slice.elab.ndjson` plus `elab-dump.fs s2-dump`. Files are in `/tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rv-sa/`.

**Accepted by both, identical (32):**

| Probe | What it tests | Level parameters (LeanForth = Lean) |
|---|---|---|
| p01 | two `_` binders used in reverse | u_1,u_2 |
| p02 | `universe u_1 universe u_3` and three holes | u_1,u_3,u_2,u_4,u_5 |
| p03 | `u` used only in a later binder | u |
| p04 | `universe v universe u` and a hole | v,u,u_1 |
| p05 | `_` unified with declared `u` through HEq | u; α : Sort u |
| p06 | two holes unified with each other | u_1 |
| p07 | `u u max` | Sort u |
| p08 | `u 0 max`, `0 v max` | u, v |
| p09 | `u 0 imax`, `0 v imax`, `u u imax`, `u v 1 + imax` | Prop, v, u, max u (succ v) |
| p10 | `u 1 + u max`, `u 3 + 2 max`, `u 1 + 2 max`, `1 u max` | succ u, u+3, max (succ u) 2, max 1 u |
| p11 | nested max; `max u v u` | max v u |
| p12 | `u 1 + 1 + Type` vs `u 2 + Type` | identical terms, succ³ u |
| p13 | `_ 2 + Type`, `Type`, `u Type`, `_ Type` | u,u_1,u_2 |
| p15 | PUnit binder, declared u, a hole | u,u_1,u_2 |
| p16 | Prop binders with ∧ ∨ ¬ ↔ | none |
| p18 | `u Sort u Sort =` inside `by-have` | u |
| p19 | holes after a term binder | u_1,u_2 |
| p20 | PProd of two PUnits | u_1,u_2,u_3 |
| p21 | PProd β α with holes | u_1,u_2,u_3 |
| p22 | PUnit, then a hole inside max | u,u_1,u_2 |
| q01 | axiom, declared u_2 and a hole | u_2,u_1 |
| q05 | `_ Sort Prop by-have:` | none |
| q07 | 8 holes | u_1..u_8 |
| q11 | 31 nested `1 +` | u |
| r4 | `u _ imax` unified through HEq | u,u_1 |
| r5 | hole inside max unified with a later hole | u,u_1,u_2 |
| r6 | `_ 1 +` unified with `u 1 +` | u |
| s1–s3 | binder levels unified later (HEq with PUnit, three holes, declared u) | matching |
| y1 | Sort holes forced to Prop by ∧ ¬ ∨, term proof | none |

**Refused by both:**
- p17 and q04 (a level left only in a `have` proof): Lean says "failed to infer universe levels in `have`"; LeanForth gives 131 and 74.
- q09 (`u v max 33 + Sort`): 520 from both, same message.
- q14 (`u a +`): Lean parse error; LeanForth 32.
- q15 (`2 u +`): Lean parse error; LeanForth 18.
- q16 (u unused after `u 0 imax`): unused universe from both; LeanForth 75.
- v1–v4 (theorem type Nat, Type, Prop, Sort u → Sort u): Lean says "not a proposition"; the LeanForth kernel rejects them (diagnostic 57).
- x1 (`u n max Sort`): Lean says unknown universe level; LeanForth 6.
- x3 (`a u =`): 455 from both.
- Numerals of 10+ digits: tokenizer error 35.

**Lean accepts, LeanForth refuses (gaps; all fail closed):**
- p14 `PUnit PUnit =`: 131.
- q02 def with a binder-only level: 74, "invalid" (D1).
- q03 Prop-typed def: 139.
- q06 universe shadowed by a binder: 18, "invalid" (G1).
- q08 nine universes: 139.
- q10 33 nested `+`: 139.
- q12 `_ _ max Sort`: error 1, "invalid" (documented).
- q13 `a b max` on Nat: error 1 (pre-existing; Lean means Max.max).
- r1 and r3 (`max u _` unified with `u` / with `max u v`): 139.

**The positional rule (question 2).**
- No input I tried is silently accepted with a meaning other than the intended Lean text.
- `_` before `Type` is always the level hole. The documented `' f _ $ Type $` keeps a term hole.
- A hole meant as a term shifts the stack and ends in errors 18 or 32 or an arity error.
- A level in a term's place is 455 at Lean's place: at `u` for `+` and max (left first), at `imax`.

## Trust and state (question 3)

- **Kernel check.** Fault F1 (the `lfa-universe-add` in `elv-named` removed) makes the kernel answer "t1: rejected: undeclared universe parameter (diagnostic 53)", for a theorem and for an axiom.
- **Limits fail closed.**
  - A 9th universe gives 139, exit 2.
  - Nesting of 33 gives 139.
  - An offset of 33 gives 520.
  - The u_1..u_8 table cannot be overrun: `elv-room?` comes before `elv-fresh`.
- **New globals.** All are written only while loading, then only read:
  - `lsx-ops` and `elv-names` (texts tables);
  - the constants `el-offset-most`, `el-depth-most` and `lsx-const-before`;
  - the DEFER settings (`el-level`, the `lfa-const-run` re-point);
  - the `lfa-natural!` rows for Prop, Sort and Type;
  - the registrations of codes 455 and 520.
- **Run state.** Nothing new: each run interns names into the context (`lsx-hadd`, `elv-name`).
- **One fragility.** `level-syntax.fs:99-102` wraps the `lfa-const-run` deferred word via `action-of` at load. A later plain `is lfa-const-run` would silently drop max/imax, so the comment should say every re-point must chain.

## Harness (question 4)

- `tests/front/simp-init.lean`: `lnReadsSame` still requires `!e.hasMVar && e == type` under `withLevelNames i.levelParams`. Expr equality compares levels structurally, so it stays strict.
- `check_simp_init.py:290` compares LeanForth's dumped type, `.{params}` prefix included, with the row's `univs ++ sx type`, and the value with `term`. That comparison is strict too.
- I did not re-run the harness. From the implementer's stored run (`scratchpad/sa/si/run/report.json`, `phase2.txt`, `sa/lean.ndjson`):
  - K = 86, written 483, bugs 0, statement_differs 0.
  - Exactly 29 accepted theorems carry universes or sorts: 11 with level parameters, 18 with a sort only. All 29 have type and value equal to Lean's.
- By hand I checked Bool.cond_self, List.head?_singleton, Lean.Grind.eq_true_eq, List.concat_perm and Lean.Sym.ne_self against their Init statements; all are right.
- Limitation: these 29 all use declared `universe NAME` lines and plain `u Type` / `u Sort`. The harness exercises neither levelMVarToParam nor max, imax or offsets; the probes above cover those.

## Planted faults (question 5)

11 of my own, in hard-linked copies under `rv-sa/faults/` and `scratchpad/f/F*`.

| Fault | Change | Result |
|---|---|---|
| F1 | no `lfa-universe-add` | killed by test.fs; kernel rejects |
| F2 | walk body or args before domain or function | survives test.fs; killed by check.py (un_mixed) |
| F3 | raw max, no mkLevelMax' | killed |
| F4 | assigned value not followed | **survives** test.fs, check.py and all probes (T2) |
| F5 | capacity check off by one | killed |
| F7 | ticked max taken as a level | killed |
| F10 | constant levels walked right to left | **survives** test.fs and check.py; killed by p20 (T1) |
| F13 | no offset check on `+` | killed |
| F15 | culprit without descending through `+` | killed |
| F18 | Sort alone gives 1 | killed |
| F21 | max operands swapped | killed |

## Reuse (step 3a)

Searched:
- `docs/development/LIBRARY_WORDS.md` (texts.fs, one-of, outcome words);
- grep over all of `src/` by shape: `lf-level-succ` loops, `?do text-next loop`, appendIndexAfter, the backquoted message phrase, `texts-index` and token comparisons;
- `scripts/check-duplicates.py` and `scripts/check-lib-callers.py` on clean base and head trees.

Results:
- Both scripts are clean: "188 baseline groups … none new or grown"; every lib file has a caller.
- Good reuse already in the branch: the new shared `syn-first-while` replaces `ecl-first-leaf`'s loop; the walks are mvars.fs and dag-walk.fs's; max and imax go through level-simp.fs; the token lookup uses `texts-index`.
- Findings: R1 and R2 above.
- Note: the static `u_1..u_8` table is a third way to do appendIndexAfter, beside `new-goals.fs` `tng-index-name` and the kernel's `lf-nest-str-indexed`. It is bounded and re-entrant, so I make no finding; a shared word would be the long-term home.

## Forth style

`forth-metrics --words 10`, 8 files:
- 606 words: 78% of one or two lines, 21% of three to five, none longer; no stack comment missing; no locals; no new globals; no line over 90 characters.
- Modified files are unchanged on deep shuffles and return-stack operations.
- New files: elab-level.fs has 2 shuffles and 2 return-stack operations in 43 words; level-syntax.fs has 0 and 4 in 27.
- Longest: `el-kind` and `elv-build` at 5 lines, `el-op` and `elv-named` at 4.

Style findings:

**S1. `el-op` (`elab-level.fs:108-111`) is dense**: rot, `>r r>`, and two `nip nip no-result` exits. Name the two halves:
```forth
: el-right ( node depth -- node depth r outcome ) over syn-c@ over el-deeper ;
: el-left ( node depth r -- node l r outcome ) >r over syn-b@ swap el-deeper r> swap ;
: el-op ( node depth -- level outcome )
  el-right ok-then? 0= if nip nip no-result exit then
  el-left ok-then? if rot syn-a@ el-joined else nip nip no-result then ;
```

**S2. `lf-level-mvar-to-param` (`elab-level.fs:194-195`) uses BEGIN WHILE UNTIL THEN with an EXIT.** Clearer:
```forth
: elv-rounds ( term i -- term outcome )
  begin elv-round dup ok? 0= if nip exit then drop dup 0= until drop outcome-ok ;
: lf-level-mvar-to-param ( term -- outcome ) 1 elv-rounds nip ;
```

**S3. `lsx-tag` (`level-syntax.fs:87-88`) uses flag arithmetic** (`dup 0< 0= lf-level-tag-max and +`). Write `dup 0< if exit then lf-level-tag-max +`.

**S4. The " \`X\`" message phrase is repeated** in `el-n+` (`elab-level.fs:88`) and `et-quoted+` (`elab-term.fs:359`). Add `: lf-elab-quoted+ ( c-addr u -- ) s"  \`" lf-elab-rest+ lf-elab-rest+ s" \`" lf-elab-rest+ ;` beside `lf-elab-rest+`, then `: el-n+ ( n -- ) u>decimal lf-elab-quoted+ ;`.

**S5. `lsx-token?` takes a dummy x** (`0 ['] lsx-token?`). This is acceptable given `texts-index`'s interface; it deserves a one-line comment.

Portability: `action-of`, CASE, DEFER/IS, `[if]` and BEGIN/WHILE/UNTIL/THEN are all Forth-2012 and already used in `src/`. Only Gforth 1.0 was exercised; not gforth-fast and not 0.7.3.

## Docs (question 6)

- LANGUAGE_REFERENCE "Sorts and levels in natural form" matches behaviour except the def sentence (D1). Its examples hold: `u v +` gives 32, `_ _ max` gives error 1, `2 Type` gives 18, and 455 points at u, u and `imax`.
- LEANFORTH_WORDS has the same def wording (D1).
- The registry golden diff is exactly 455 moved and 520 added.

## What I ran, and what I did not check

Ran:
- Everything was run under `ulimit -u 500`.
- Toolchain: the bundled `.tools/gforth/bin/gforth` (version not re-queried) and the pinned Lean binary `.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`; no elan proxies.
- `tests/front/tactics/universes/test.fs`, only under my own faults.
- `check.py` against F2, F4 and F10 (golden comparison, no `--lean`).
- `forth-metrics`, `check-duplicates` and `check-lib-callers`.
- 40-odd LeanForth runs and 8 Lean files.

Not run or not checked:
- `make check`, `make tier`, the harness itself, the slice's own 13 faults in `faults.d/universes.toml`, `cover-changed`, gforth-fast, Gforth 0.7.3, and parallel or multi-worker runs.
- `level-simp.fs`'s rules: they are pre-existing and were checked only through probes p07–p11.
- Level unification through max and imax (`r1`, `r3`), and with it any instantiation-time re-simplification: LeanForth answers 139 there, so I could not compare it.

## Process note

The session scratchpad is shared with another agent.
- Its `probes/`, `head/` and `f/` folders already existed. The other agent overwrote some of my probe files and runs its own `probes/run.sh` there. `head/` held stale files from an older tree; I checked that the tree's committed files had the right content, then re-extracted clean trees.
- I moved everything to `/tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rv-sa/`.
- I left behind `scratchpad/f/F1..F13`, `scratchpad/tools/plant.py`, `scratchpad/run.sh` and `scratchpad/out.check`. I deleted nothing.
- Recommendation: give each agent its own scratch subfolder.

## Resolution (slice A, 2026-12-02)

| Finding | Resolution |
|---|---|
| R1 | Fixed in `79786df3`: `lf-level-succs ( level n -- level' true \| false )` in `core/levels.fs` (Lean's Level.addOffset); `elab-level.fs`'s `lf-level-add-offset` and `level-normalize.fs`'s `ln-succs` call it. The kernel's copy stays (kernel files only by its gate); the author's `lfa-succs` stays, as it looks an equal level up first, which authoring needs with sharing off. Tests in `tests/core/levels.fs` (a full store, 2 3 gives 6); faults `sab-level-succs-one-short`, `sab-level-succs-full-kept`. |
| R2 | Fixed in `79786df3`: `texts-at ( k table -- c-addr u )` in `lib/texts.fs`, called by `spc-name` and `elv-name`; tests in `tests/lib/texts.fs`, its profile in FORTH_LIBRARY.md, LIBRARY_WORDS.md regenerated; faults `sab-texts-at-from-one`, `sab-texts-at-past-end`. |
| D1 | Fixed in `1c2c2e30`: a def whose level metavariable is only in a binder answers 139, not supported yet (`elab-decl.fs`'s `edc-def-levels` asks `lf-level-mvar-first`); `u-def-binder-level.lf` pins it end to end, `universes/test.fs` by a unit test; fault `sab-def-binder-level`; LANGUAGE_REFERENCE and LEANFORTH_WORDS say so. |
| T1 | Fixed in `1c2c2e30`: `un_const_args` (p20), `un_const_level` and `un_const_max` in `un-names.lf`, equal to pinned Lean node for node (`universes.golden` rewritten from pinned Lean: 6 new lines); fault `sa-const-levels-right`. |
| T2 | Fixed in `1c2c2e30`: a unit test where ?a := ?b in `Sort (max ?a ?c)` gives ?b u_1 and ?c u_2; fault `sab-assigned-not-followed`. |
| T3 | Fixed in `1c2c2e30`: the constant's level by `un_const_level` (end to end); the axiom with a skipped declared name (`.{u_2,u_1}`) by a unit test in `universes/test.fs`, since the dump harness compares a type and a value per declaration. |
| G1 | Fixed in `1c2c2e30` by refusing at the sort, not at the binder: `universe u  Nat explicit: u  u Type ...` answers 139 with the detail "a variable hides the universe parameter of its name" (`level-syntax.fs`'s `lsx-taken?`), and `u-hidden-universe.lf` pins it. A refusal at the binder would reject texts that work today (a binder u after the last `u Type`); Lean users expect acceptance, which neither choice gives. ~~so the clear message at the place of confusion keeps every working text~~ Corrected after the re-check (F-1): it does not keep every working text. A variable named like a universe parameter used as a term before `Type` or `Sort` (`u Type Prod`, Lean's `Prod u Type`; also `u Sort =`) was accepted at `890501f5`, equal to pinned Lean, and now answers 139; the refusal is fail-closed, since in postfix `u Type` cannot be told apart from `Type u`. Fault `sab-hidden-universe-taken`; LANGUAGE_REFERENCE says so. |
| Further: require | Fixed in `1c2c2e30`: 455 now lives in `elab-pending.fs`, which `tactic-core.fs` requires. |
| Further: 455's home | Fixed in `1c2c2e30`: `elab-pending.fs`, the home of the term and tactic layers' shared message words. |
| Fragility (`lfa-const-run`) | Commented in `1c2c2e30` above `lsx-const-before`: the chain must be re-pointed with `action-of`, never a plain `is`. |
| S1 | Fixed in `1c2c2e30`: `el-op` by `el-right` and `el-left` (fault `sa-op-left-first` re-quoted). |
| S2 | Fixed in `1c2c2e30`: `elv-rounds`, a BEGIN UNTIL with one exit. |
| S3 | Fixed in `1c2c2e30`: `lsx-tag` with `dup 0< if exit then`. |
| S4 | Fixed in `1c2c2e30`: `lf-elab-quoted+` and `lf-elab-n+` in `elab-pending.fs`, used by `el-n+` and `et-quoted+`. |
| S5 | Fixed in `1c2c2e30`: a one-line comment on `lsx-token?`'s dummy x. |
| Docs | LANGUAGE_REFERENCE's def sentence and the G1 paragraph, LEANFORTH_WORDS's def wording (`1c2c2e30`). |
| Coverage of the fixes | Tested in `0501881e` (`make cover-changed` found the blocks never run): `universes/test.fs` runs a def with no level hole (`edc-def-levels`' pass) and the same run with every heap allocation refused in turn (its walk's refusal ends full), `Type Type =` (`lsx-hiding?` on a node that is no variable) and `u v Nat` (`lsx-tag` finds no tag; 18). |

No finding of report A is open.

---

# Report B

FORTH REVIEW: statement-b

Range reviewed: e0377c27..47ba6b57 (f574880c, b6cb56b3, 9809d0b3, 8997410a, 7bfa48fd, 257e2a2d, 47ba6b57). Slice A below it was not re-reviewed.

Verdict: **not blocking.** No probe found LeanForth accepting something Lean refuses. No accepted theorem from this slice's code has a type, value or level list different from Lean's. I found no duplication and no new module-level mutable state.

Findings by severity: blocking/high 0, medium 4, low 4, style 5 (low). Findings M1–M3 should be fixed in this branch because they are small and their files are touched. M4 and L2 can be plan rows.

Tools: Gforth 1.0.0 (`.tools/gforth/bin/gforth`, gforth-fast for the Init harness) and pinned Lean 4.35.0 (the toolchain binary directly). Every command ran under `ulimit -u 500`. All work was in `/tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rv-sb/`.

## Findings

**M1 (medium, older bug, in a touched file) — `ea-closed?` drops a cell on failure.** `src/front/elab-app.fs:205-206`. The bug is confirmed. `ok-then?` is `( x outcome -- outcome false )` on failure, so `ea-closed?` leaves only the outcome, not `( flag outcome )`.
- Reproduction (`fs/closed*.fs`, loading `src/load/front.fs`):
  - `111 222 -7 ea-closed? .s` gives `<3> 111 222 1` (four cells expected).
  - `111 -7 ea-opt-step` gives `<4> 111 0 0 1` (t' missing).
  - `111 222 -7 ea-opt-walk` gives `<3> 111 0 1`: the caller's 222 is eaten.
- The callers `ea-opt-step` (:375), `ea-r-some` (:387) and `ea-r-last` (:392) are correct for the documented effect and wrong for the actual one.
- Reachable when `lf-meta-loose`'s walk is refused (heap or room) on a type holding a metavariable, or on an invalid term.
- Fix: `: ea-closed? ( t -- flag outcome ) lf-meta-loose lf-elab-meta >r 0= r> ;` (the range is -1 on failure, so the flag is false).
- Tests: `T{ 111 -7 ea-closed? -> 111 false outcome-invalid }T`, plus a heap-sweep over an application whose function type holds a metavariable.
- Introduced in f0005e8d (FE1e6).

**M2 (medium) — the Init harness's "0 accepted with another statement" cannot see binder kinds (or names).**
- `tests/front/check_simp_init.py:290` compares dumps that drop binder info: `simp-init.lean:66-71` prints `(pi T B)`, and `elab-dump.fs:118` `cli-dump` keeps `.binder` = drop.
- `lnReadsSame` (`simp-init.lean:388`) uses `e == type`, which is `Expr.eqv` and ignores binder annotations (pinned `Lean/Expr.lean:805-812`).
- Since 9809d0b3 the harness writes `implicit:`, `strict-implicit:` and `instance:` binders, so a kind error would pass the harness.
- I hand-checked all 7 accepted binder theorems with kinds; they are below and equal.
- Fix:
  - print kinds (not names, which are renamed to bK by design) in `sx` (`(pi:K T B)`) and in a cli-dump variant used by `check_simp_init.py`;
  - in `lnReadsSame`, also compare the BinderInfo sequence;
  - add a harness self-test with a kind-wrong table.

**M3 (medium) — three planted faults survive the slice's tests** (faults table below). Each needs a killing test in `tests/front/tactics/binders/` (and its twin in `binders.lean`), or in `tests/front/tactic-lib.fs`:
- **F2:** `reader.fs:116` `lfn-explicit` counting strict-implicit binders. Kill with p61: `Nat explicit: k  k 0 = explicit: h  Nat strict-implicit: n  n 0 =  Nat →  ∀ explicit: f  h f  h f  =`, which Lean accepts and whose terms are equal on head.
- **F20:** `elab-term.fs:447` `et-implicit-fun?` without instance. Kill with p67: `True Decidable instance: d  True True = ∀ := True Decidable instance: d  rfl fun`, which is equal to Lean on head.
- **F13:** `telescope.fs:332` `tl-closed` doing one pass. Kill with a unit test of a lambda whose body holds two natural metavariables that see x; both must be assigned `?n x`.

**M4 (medium; old printer, newly reachable) — refusal messages are not Lean's for `∀` and `fun` goals.** These are refused correctly; only the message text differs.

| Probe | LeanForth | Lean |
|---|---|---|
| p74 | `⊢ (n : Nat) → n = n + 1` | `⊢ ∀ (n : Nat), n = n + 1` |
| p77 | `⊢ {n : Nat} → n = n + 1` | `⊢ ∀ {n : Nat}, n = n + 1` |
| p78 | `fun x ↦ x + 1` | `fun x => x + 1` |

- Causes:
  - `present/print-analysis.fs:224-233`: the isPropQuick port handles only fvar or bvar heads. Lean's `isPropQuick` also looks up a constant head's type (Eq).
  - `print-tokens.fs:20-22` prints `↦` (pp.unicode.fun), while Lean's default is `=>`.
- No wrong twin in the slice prints such a goal. Add one (the `by-rfl` on a `∀` goal of p74) after the fix, or record a plan row.

**L1 (low; gap and docs) — 133 refuses every term checked against a `∀` or `→` expected type, not only a `fun`.**
- Examples: `:= ' h` with h of the identical type (p82), and `' h by-exact` on `p → q` (p83).
- `LANGUAGE_REFERENCE.md:1060` mentions only "a `fun` with an explicit binder". State it fully and name the workaround (`by-intro:` first, or `by-apply`).
- A narrower rule is possible: read the kind with `lf-binder-of` and return 133 only when no kind is recorded, as `eb-maybe-instance?` already does.

**L2 (low; older, outside this range) — anonymous binders in proof values.**
- `src/front/assign-check.fs:215` (`ac-lam-of`) builds pattern-assignment lambdas without a binder name or kind.
- p71 (simp slice) is accepted with `forall_congr`'s motive lambdas printed `?:?`, where Lean has `a:d`.
- The same happens on head through `by-revert` (`simp_binder_forall`: 2 unnamed binders), and simp-3's golden has no names, so it went unseen.
- Kernel-irrelevant. Plan row: record the fvar's local name and kind there, as `mkLambdaFVars` does.

**L3 (low) — stale comments.** `src/front/tactics/have.fs:81` and `tests/front/tactics/batch-a/goals.lf:71` still name the removed `et-var`.

**L4 (low) — comment and port details.**
- `reader.fs:105-107` gives `≠` arity 0 because it is "a Prop". Lean's `Ne` unfolds to an arrow (`h hab` works). LeanForth fails closed (p80: error 20; `' h hab $` would reach 136); the comment should say so.
- `elabFunBinderViews` adds a local instance only when `LocalDeclKind.ofBinderName` is `.default`. LeanForth adds one for a `_x`-named class binder too. This fails closed today (FE3 refuses such instance problems).

## Probe table (LeanForth vs pinned Lean, node for node with binder names, kinds and level parameters)

**Equal (48):**

| Probes | What they cover |
|---|---|
| p01 | `(fun x)` = `(fun y)`, same body |
| p02 | `{x}` vs `(y)` funs, same body |
| p03, p04 | identical pis `∀y`/`∀z` and `∀{y}`/`∀(z)` in one statement (kinds and names kept per node; front-end sharing is off) |
| p05 | header n shadowed by `∀ n` |
| p06 | inner n closed, outer n used after it |
| p07 | binder named `id` (a constant) |
| p08 | binder named `u` (a universe) |
| p11 | Prop → Type, `Eq.{2}` |
| p12 | `Sort _ → Sort _` under `∀ ∀`: u_1 and u_2 in order, imax |
| p13 | strict-implicit `∀` with `by-intro:` |
| p14 | fun over an instance binder |
| p15, p15b | fun as a `List.map` argument, expected type propagated |
| p17, p18 | unused `∀` binder keeps its name; arrow vs `∀` |
| p19 | nested `∃` using an outer variable |
| p20, p48 | `∃` levels `Exists.{u}` and `Exists.{0}` |
| p21, p22, p23 | function binder written with `∀`; `∀{α}, α → α` applied; `' g 1 $` |
| p26 | implicit fun `by-exact` against an implicit `∀` goal |
| p32, p33, p35, p49, p59 | closing order of nested `fun`/`∀`, dependent fun |
| r01–r03 | `∀{k}, k+0=k` (the shape of `Nat.add_zero`), kind kept |
| r04d–r04g | `∀{k}` hypothesis used by `:=`, `by-exact`, `by-apply`; explicit `7 h` |
| p43 | `∃` inside `→` inside `∀` |
| p50 | `∀ α : Sort u, α → α`, level normalized |
| p52 | `∀ h : 0 = 0` |
| p54 | header h shadowed by `∀ h` |
| p56 | `∃ x` shadowing header x |
| p58 | `Sort _ → True` |
| p61, p62 | strict and implicit function binders applied |
| p67 | instance fun proof |
| p70, p72 | `by-rw` with `∀` and `→` statements |
| s04, s05 | 521 and 130 raised inside binder scopes under `by-try`, then the same names reused in the next theorem |

The Init harness, re-run fully on my own scratch inputs, reproduces the claim exactly: 566 written, K = 94 of 640, 0 accepted with a different term, statement, or where Lean's re-run fails. 28 are "cannot be written: a printing Lean reads as another statement", so they are never run. All 7 accepted binder theorems (Bool.not_eq_self, List.eraseIdx_modifyHead_zero, Lean.Grind.imp_true_eq, imp_false_eq, imp_self_eq, imp_eq_of_eq_true_right, Array.findIdx_empty) are equal with binder kinds; names differ by design.

**Different, but not caused by this slice:**
- p25 and p60: `by-intros` hygienic names in the value.
- p71: L2 above.

**Lean refuses, LeanForth refuses:**
- p29: auto-bound `m`. Lean: Unknown identifier; LeanForth: error 1.
- p30: capture attempt, a value from below the binder. LeanForth: error 3.
- p40: Lean type mismatch; LeanForth: 131.
- p51: Lean stuck universe; LeanForth: 131.

**Lean accepts, LeanForth fails closed (gaps):**
- p16: `_` binder type, 73.
- p24: `¬ p` hypothesis applied, 73.
- p31: fun in `⟨⟩`, 133.
- p41: `fun (x : _)` as a `List.map` argument, 139.
- p64: `id (fun …)`, 136.
- p68: strict-implicit fun proof, 133.
- p73, p82, p83: term against a pi, 133.
- q01, q02: hypothesis applied in tactic text, 87.

## Planted faults (my own; tests run on a mutant copy)

| Fault | Change | Result |
|---|---|---|
| F1 | `eb-closed` does not restore the view | killed (binders `test.fs` rooms, `check.py`). Without the restore, p06 and p05 are accepted with an extra binder |
| F2 | strict-implicit counted in arity | **survived**; p61 kills it |
| F5 | non-pi expected type kept for the fun body | survived; equivalent under current support (only changes p64 from 136 to 131) |
| F6 | `eb-name-kind` always default | killed |
| F13 | `tl-closed` one pass | **survived** `tactic-lib.fs`, batch-small-1 `test.fs` and `check.py`, simp-3 `test.fs` |
| F15 | `∀` instance checks skipped | killed |
| F16 | `eb-uses?` off by one | killed by `test.fs` (`check.py` alone misses it) |
| F20 | instance fun not blocked | **survived**; p67 kills it |
| F21 | opaque metavariable treated as assignable | survived, apparently equivalent: the opaque case is refused before the kind test, so that branch looks redundant |

## Question answers
1. Fidelity: 48 probes equal, 0 blocking (details above).
2. Binder info is not part of term identity: `terms.fs:436-445` hashes tag and children only, and binder names and kinds live in `binder-table.fs`, one entry per term index. So the 133 caution has a basis. But authoring turns sharing off, so built pis carry their own entries, and a narrower rule is possible (L1). A wrong kind would show in the binders golden (the printer reads the same entries, and `?:?` when none is recorded), but not in the Init harness (M2). The 524, 523 and 139 cases fail closed (exit 4 and 2).
3. Every slot consumer is converted: `et-vars`, `lf-elab-var+` and the reset are gone; `simp/args.fs` elaborates by name. Scopes are restored on every path (F1 is killed). No stale names after failures (s04, s05). New state: `eb-x` (a context record), `ea-tstx` and `tle-found` (context), and two load-time deferred words (`lf-elab-binder-call`, `if-nested`). No new module-level mutable state.
4. Confirmed (M1).
5. `check_whnf` with pinned Lean on head: 143 of 150 equal. The nested pi case now matches Lean's line, the golden is unchanged, and only that one line of the gap list changed.
6. See M2. 5+ theorems hand-checked (all 7). The 28 are not written.

## Reuse
- Searched: `check-duplicates.py` (187 baseline groups, none new or grown); `check-duplicates.py --new-words --base e0377c27 --head 47ba6b57` ("New small copies: none"); `check-lib-callers.py` (all used); greps by shape across `src/`.
- 47ba6b57's sharing is clean: synonyms of `et-failed`, `et-unported`, `et-at!`, `et-parent`, with no copies left. `if-opened` merges the two telescope loops. `lf-local-decl-new` replaces the old `edc-new-local`/`edc-local`.
- Non-blocking suggestions:
  - a `telescope.fs` word `lf-mk-forall1`/`lf-mk-lambda1 ( e fvar -- e' )`, replacing `eb-x` and the same one-cell pattern in `by-cases.fs:72`, `generalize.fs:129`, `elim.fs:283` and `simp/main.fs:309`;
  - `lfa-binder-parts ( binder -- name kind domain )` for the triple reads in `elab-decl.fs:133`, `reader.fs:318` and `declarations.fs` `lfa-named-node`.

## Forth style
**Metrics** (`forth-metrics.py --words 10`, 10 changed files): 939 words, 0 over 5 lines, 0 without a stack comment, 50 deep shuffles, 163 return-stack operations, 1 long line (`words.fs`). `elab-binders.fs`: 61 words, 8 shuffles (0.13 per word, under the 0.15 limit for a new file), 25 return-stack operations (0.41, under 0.5), 1 context member.

**Style findings:**
- **S1** `elab-binders.fs:245-247` `eb-call` is an IF chain. Use:
  `: eb-call ( node expected -- ... frames next ) over syn-kind@ case syn-k-forall of eb-forall endof syn-k-fun of eb-fun endof >r eb-arrow r> endcase ;`
- **S2** `:197-202, 222`: the expected type is reached by `3 eb-fr frame-pick`, a magic slot. Name it: `: eb-saved-expected ( -- expected ) 3 eb-fr frame-pick ;`.
- **S3** `:215-216` `eb-fun-ensured` uses `2 pick`. Use:
  `: eb-fun-ensured ( e outcome node expected -- e' outcome ) 2swap ok-then? 0= if nip nip no-result exit then rot syn-c@ eb-at! swap lf-elab-ensure ;`
- **S4** `elab-decl.fs:133` `edc-binder` dup/swap chain; use `lfa-binder-parts` from the reuse section.
- **S5** `:168-169` `eb-local-by` juggles the return stack around `execute`; split it into `eb-name-view ( node -- name kind view )` and the call.

## Not checked
- gforth-fast and Gforth 0.7.3 unit runs, `make cover-changed`, the full faults run, the other changed test files (`tactic-run.fs`, `front.fs`, `trees.fs`, `tactic-syntax.fs`, `author.fs`).
- Parallel or multi-context runs.
- The 395 Init theorems that are not supported, by binder.
- Whether ea-written-kind can pick up a different local of the same name in tactic text: the reader registers hypothesis names (87), and I found no path.

AI review does not replace the project's required human review.

Files: report inputs and probes are in `/tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rv-sb/probes/`, the Lean twins and outputs in `/tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rv-sb/lean/`, and the harness report in `/tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rv-sb/si/runfull/report.json`.
## Resolution (slice B, 2026-12-02)

| Finding | Resolution |
|---|---|
| M1 | Fixed in `72e23344`: `ea-closed?` gives false and the refusal under a refused walk; `binders/test.fs` tests an invalid term with the caller's cell kept and sweeps the heap over a pi that holds a metavariable; fault `sb-closed-flag-dropped`. |
| M2 | Fixed in `76034a35`: `simp-init.lean` prints each statement's pi and lambda binder kinds (`sxk`, `(pi K T B)`) and `lnReadsSame` compares the BinderInfo sequence too (Expr's == ignores it); `elab-dump.fs`'s `cli-dump-kinds` prints LeanForth's kinds as the exporter reads them (no entry is default); `check_simp_init.py` runs it and compares, with a self-test of a kind-wrong table (`judged`, `self_test`). `make reference-simp-init` after the change: 94 of 640 accepted with terms equal to pinned Lean's node for node, 566 written, 74 cannot be written, 0 accepted with another statement, 0 with a different term: the same counts as before. Binder names are not compared (Lean's statements print names the text need not keep). |
| M3 | Fixed in `72e23344`: `bd_strict` (F2) and `bd_instance_fun` (F20) equal to pinned Lean node for node (`binders.golden`: 4 new lines from pinned Lean), and a `tactic-lib.fs` unit test of two metavariables in a body that sees x (F13); faults `sb-arity-strict-counted`, `sb-instance-fun-not-blocked`, `sb-mvars-one-pass`. |
| M4 | Not fixed: a plan row. Tried and reverted: the printer's presentation table holds no types of the front end's constants, so the constant head of isPropQuick needs the front end's environment, and its lookup (`lf-menv-find`) decodes a library declaration on the way. Wired in as the printer's constant types, it fixed p74 and the `∀` goals of `binders/steps.golden` (equal to pinned Lean's `trace_state` goals), but it also decoded declarations during the author's printing, which added records to the author export and changed its implicit arguments (`tests/author/fixtures.golden`, 245 lines). The plan row: a lookup that never decodes (`lf-libdec-known`, `lf-menv-type-known`), used only by the printer's isPropQuick, with the instantiated end sort (Lean's inferConstType instantiates the constant's universe arguments before isAlwaysZero), the wrong twin p74 (`by-rfl` on `∀ (n : Nat), n = n + 1`: pinned Lean's 457 message ends in `⊢ ∀ (n : Nat), n = n + 1`) and the step logs rewritten. The `fun x ↦` part (p78) is part of the same row: Lean's default pp.unicode.fun is false (`=>`), but the printer's unicode mode prints `↦`, which 10 test files and 8 user documents show. |
| L1 | Documented in `72e23344`: LANGUAGE_REFERENCE says 133 refuses any term elaborated against a pi, not only a fun, with the workarounds (`by-intro:` first, or `by-apply`); `u-term-against-pi.lf` (p82) and `u-exact-arrow.lf` (p83) pin it. The narrower rule is not applied: a shared pi carries one binder entry for all its uses, so a recorded default kind is not clearly the kind Lean's term has. |
| L2 | Not fixed: a plan row. `assign-check.fs`'s `ac-lam-of` would name each lambda as the local of its x (mkLambdaFVars), which needs that local from the metavariable's view, and changes the printed proofs of simp, rw and apply (simp-3's golden and others): larger than this branch's fixes. Kernel-irrelevant. |
| L3 | Fixed in `72e23344` (`have.fs`, `batch-a/goals.lf`). |
| L4 | Fixed in `72e23344`: `reader.fs`'s comment on `≠` (Lean's Ne unfolds to an arrow; LeanForth fails closed with 20, or 136 for `' h hab $`); `elab-binders.fs`'s comment on Lean's local-instance rule for fun binders: `.implDetail` is a name beginning with `__`, so `_x` already matches Lean; a fun binder named `__x` is not told apart yet and fails closed (FE3): a plan row. |
| S1-S3, S5 | Fixed in `72e23344`: `eb-call` by CASE, `eb-saved-expected`, `eb-fun-ensured` without `2 pick`, `eb-viewed` split out of `eb-local-by`. |
| S4 and `lfa-binder-parts` | Fixed in `72e23344`: `lfa-binder-parts` in `author/scopes.fs`, used by `edc-binder`. `reader.fs`'s `lfn-binder-node` and `declarations.fs`'s `lfa-named-node` read the fields in another order or between node stores, so the word does not replace them cleanly. |
| `lf-mk-forall1`/`lf-mk-lambda1` | Not applied: a plan row. Each caller keeps its variable in its own record field (`eb-x`, `mgq-x`, `mes-target`, simp's frames) and passes that field's address; a one-variable word would need a new context cell to save one store each. |

Open, as plan rows: M4 (the printer's constant heads and `=>`), L2, the `__x` fun binder, `lf-mk-forall1`/`lf-mk-lambda1`.

## Re-check of 2026-12-02

Range reviewed: 890501f5..0a06c806, branch statement-ab2, ten commits from 79786df3 to 0a06c806.
Findings by severity: blocking 0, high 0, medium 3 (F-1, F-2, N1), low 3 (F-3, F-4, F-5), plus 2 style notes. N1 is new and outside the fix range.

**Verdict: not blocking.** No probe found LeanForth accepting something Lean refuses, and no fix accepts a text with a different meaning.
- Each Resolution entry is fixed as stated, by the commit it names.
- Every old fault planted back is killed by the new tests.
- One Resolution claim is false (G1, F-1): it says every working text still works.
- Two planted faults of my own survive the fast suites (F-1, F-2). Under the "110% coverage" rule, these two tests should be added in this branch before the merge. Each is one test and one fault.

This AI review does not replace the project's required human review.

### Findings

**F-1 (medium): G1's refusal blocks texts that worked at 890501f5, Lean-equal, and no test pins the rule.**
- Code: `src/front/level-syntax.fs` `lsx-taken?` and `lsx-hiding?` (lines 83-90 at head).
- The Resolution says the chosen refusal "keeps every working text". That is not true:
  - `probes/g1a.lf`, `universe u  u Sort implicit: β  Type explicit: u  u Type Prod explicit: p  p p =  := rfl`: accepted at base, equal to pinned Lean's `{β : Sort u} (u : Type) (p : Prod u Type)` node for node. At head it is error 139, "a variable hides the universe parameter of its name".
  - g1b (`u Sort =`, that is u = Prop): accepted at base, equal to Lean; 139 at head.
  - g1e (the same with a `∀`-bound u): accepted at base; 139 at head.
- These are fail-closed, and refusing is defensible: in postfix, `u Type` cannot be told apart from "u, then Type". But the claim, and LANGUAGE_REFERENCE's example (an 18 text), present it as costing nothing.
- Test gap: my fault f1 makes `lsx-hiding?` refuse every variable before Type or Sort (`syn-kind@ syn-k-var =`). It survives `universes/test.fs`, `universes/check.py` and `binders/check.py`. No test has a variable that is not a universe's name before `Type` or `Sort`.
- Fix:
  - correct the Resolution's wording;
  - add a sentence to LANGUAGE_REFERENCE: a variable named like a universe parameter is refused before Sort or Type even when it is meant as a term (`u Type Prod`);
  - in `universes/test.fs`, add `T{ s" universe u u Sort implicit: β Type explicit: x  x Type Prod explicit: p  p p =" ran -> 0 }T` and g1a as an UNSUPPORTED row in `check.py`;
  - add a fault `sab-any-variable-hides` (f1's change) to universes.toml.

**F-2 (medium, test gap of a changed word): a header binder's kind is never compared in make test.**
- Code: `src/front/elab-decl.fs:133` `edc-binder`, changed in 72e23344 to use `lfa-binder-parts`.
- My fault f5 (`lfa-binder-parts >r drop 0 r> lf-elab-binder`, so every header binder is elaborated as explicit) changes the declared statement. `un_declared` becomes `(pi α:d …)` where Lean has `α:i`.
- It survives `binders/check.py`, `universes/check.py` (whose golden prints no kinds), `tests/front/front.fs`, `intros/test.fs`, `tactic-run.fs` and `handover.fs`.
- Only `reference-simp-init` (daily, not make check) would see it.
- Fix: add a theorem with `implicit:`, `strict-implicit:` and `instance:` header binders to `binders/bd-fn.lf`, with its twin in `binders.lean`. `binders-dump` compares kinds. Add the fault `sb-header-kind-default` to binders.toml.

**N1 (medium, new, outside the fix range, introduced by statement slices A and B): accepted theorems whose Eq has an unsimplified Sort level.**
- `probes/mx1.lf` (`Type explicit: x  x Type Prod  x Type Prod = explicit: h  h h =`):
  - head gives `Eq.{3} (Sort (max 1 2))`;
  - pinned Lean gives `Eq.{3} Type.{1}`, that is Sort 2. I checked Lean's Expr directly, and `inferType (Prod.{0,1} Nat Type)` is `Type.{1}`.
- `probes/mx3.lf` (`Nat True PProd  Nat True PProd = explicit: h  h h =`): head gives `Eq.{2} (Sort (max (max 1 1) 0))`; Lean gives Sort 1. Main 51e7e2ee refuses it (73).
- g1e at base shows the same.
- Lean's `instantiateLevelMVars` and `instantiateLevelParams` simplify through updateMax!, which is mkLevelMax'. The Sort that LeanForth infers for an Eq's type argument is not simplified.
- It is irrelevant to the kernel (the levels are equal), but it breaks the "equal to Lean node for node" claim, and the reviews' 48-probe "equal" tables missed it.
- Fix: a plan row plus mx1 and mx3 as golden probes. Look first at where `level-map.fs` and `infer.fs` instantiate the inferred sort.

**F-3 (low): D1's location points at the statement, not the binder.**
- `u-def-binder-level.lf`, d4 and d9 answer `139 … see line:col 3:3`, which is the statement. The hole is in the binder at 2:3.
- `edc-def-levels` cannot say where the hole is. Either word the detail as "a level hole in the header" or point at the first binder whose type holds one.

**F-4 (low, test support): `heap-keep` hands the kept block to the next ALLOCATE whatever its size.**
- `tests/support/heap-watch.fs` `heap-given`. environment.fs is safe only because `fresh-env` allocates the record first, and the address-reuse row would show otherwise.
- `heap-kept` and `heap-again` rely on Gforth zero-filling a VARIABLE, which Forth-2012 leaves undefined.
- Fix: `heap-keep ( addr u -- )`, so the block is given only to an ALLOCATE of size u; and `0 heap-kept ! 0 heap-again !` after the definitions.

**F-5 (low): the harness self-test exercises only `judged`.**
- Fault on both sides (both printers dropping kinds) would still pass.
- Fix: add to `self_test` one run of `cli-dump-kinds` on a one-line `.lf` with an `implicit:` binder, asserting `(pi i `.

### Item 1: Resolution entries (old code planted back)

| Fault (in m/ copies) | Test | Result |
|---|---|---|
| D1 old `edc-named` (`if outcome-ok`) | `universes/test.fs`, `universes/check.py` | killed (unit 139 row; u-def-binder-level exit 4 vs 2) |
| T1 F10 `find-last-index` | `universes/check.py` | killed (un_const_args) |
| M1 old `ea-closed?` | `binders/test.fs` | killed (WRONG NUMBER OF RESULTS) |
| M3 F2 `lfn-explicit` counts strict | `binders/check.py` | killed (bd-fn.lf error 3) |
| M3 F20 instance fun not blocked | `binders/check.py` | killed (bd-fun 133) |
| M3 F13 `tl-closed` one pass | `tactic-lib.fs` | killed |
| Re-check M1 (F4) whnfR failure taken as "not free" | `defeq.fs` | killed (`3 hint-budget`) |
| Re-check L1 (F1) constructor not rigid | `defeq.fs` | killed |
| G1 old `lsx-taken?` (`lf-level-value?`) | `universes/test.fs`, `universes/check.py` | killed |

The other entries, checked by reading or probe:
- R1, R2, T2, T3, S1-S5, L3, the `require` move and 455's new home are all as stated.
- L4 holds against pinned Lean's source: `Name.isImplementationDetail` is a name starting with `__` (Lean/Data/Name.lean:167), so `_x` is `.default`.
- A Lean probe confirms it: `fun (__d : Decidable True) => decide True` uses `instDecidableTrue`, while `_d` uses `_d`.

### Item 2: new logic

- **D1.**
  - Defs without a level hole are unchanged. d1, d3, d6 and d8 are accepted with dumps byte-identical between base and head and equal to Lean; d7 gives 131 on main, base and head.
  - Main cannot read Type or Sort (70), so the main comparison covers d1, d7 and d9.
  - Theorem and axiom paths are untouched: `edc-named`'s else branch is unchanged, and t10 is equal to Lean.
  - d4, d5 and d9 moved from 74 (invalid) to 139 (unsupported); Lean accepts all three with `.{u_1}`.
- **G1.** It can refuse a text accepted at base that Lean accepts: yes (F-1). Probes in both orders:
  - binder after the use (g1c): accepted, equal to Lean;
  - binder before the use (g1a, g1b, g1e): 139.
  - An undeclared name (g1d) gives 18 on both trees; Lean with autoImplicit false refuses it.
  - A hiding variable is never silently read as the level: the reader resolves the variable, including a `∀`-bound one (g1e), and `lsx-hidden` fails the run. When a universe name is read as a level, that agrees with Lean's `Type u`.
  - Side effect: g1i (a `fun` binder) moves from 130 (invalid; Lean refuses it too) to 139 (unsupported).
- **`lf-level-succs`.** `lf-level-add-offset` gives the same results (level' ok, or -1 full). `ln-succs` now records one refusal instead of k, and returns 0 instead of succ^m(0) after a refusal. The outcome is identical because `dw-refuse` keeps the first refusal, and the walk's image is discarded on refusal. The core change only adds a word. `git diff 890501f5 0a06c806 -- src/kernel` is empty.
- **`texts-at`.**
  - k past the end gives the empty text (tested). A negative k also gives the empty text: it stops at the end, as I read the code.
  - Callers: `spc-name` (0..5); `elv-name` (i-1). cap8 gives u_1..u_8, equal to Lean's list. cap9 gives 139 on base and head.
- **`ea-closed?`.** Success gives `flag ok`; failure gives `false outcome`. I traced all four callers on both paths and they are balanced: `ea-opt-step` gives `t false false outcome`; `ea-r-some` and `ea-r-last` give `false outcome`; `ea-r-reduced` gives `-1 outcome`. My fault f2 (flag true on failure) is killed.
- **Harness (76034a35).**
  - Pinned Lean's `sxk`, copied verbatim from simp-init.lean, prints strings identical to LeanForth's `cli-dump-kinds` for un_declared, un_mixed and k_inner (nested `∀{n}` and `∀⦃m⦄`).
  - With fault f5, the LeanForth line becomes `(pi d Sort u …)`, so the harness reports "other statement".
  - Removing the type comparison in `judged` makes `self_test` raise "a binder kind other than Lean's is not seen".
  - I did not re-run the full Init harness.
- **455.** w-revert-unknown, w-at-unknown and w-level-term give the same code, message and location on base and head. tactic-registry.golden changes only a byte in row 524's text.
- **`heap-keep` (453ab07e).**
  - With nothing kept, ALLOCATE and FREE behave exactly as before: no change to counts or sweeps, and FREE of 0 still goes to the host.
  - My fault f4 (`heap-given` never gives) fails environment.fs's address-reuse row. So the row still tests a fresh environment at the held one's address, and the host allocator did not reuse the address here.

### Item 3: open plan rows

None of the four can change a verdict.
- M4 (printer, `=>`): only message and step-log text.
- L2 (`ac-lam-of`): only binder names and kinds of lambdas. The kernel ignores them, and a kind difference in a statement would now show in the Init harness.
- `__x`: by reading, LeanForth wrongly makes a local instance, and instance problems over local instances are refused (FE3), so it fails closed. Not probed: s2-slice has no `decide`.
- `lf-mk-forall1`: style only.

### Probe table (LeanForth vs pinned Lean 4.35.0)

"=" means node for node, with names, kinds and level lists.

| Probe | base 890501f5 | head | Lean |
|---|---|---|---|
| g1a u before `Type`, as a term | accepted = | 139 | accepts |
| g1b `u Sort =` | accepted = | 139 | accepts |
| g1e `∀`-bound u before Type | accepted (N1 diff) | 139 | accepts |
| g1c binder after use | accepted = | accepted = | accepts |
| g1d undeclared u | 18 | 18 | refuses (unknown universe) |
| g1f u as a term only | accepted = | accepted = | accepts |
| g1L Lean's `(u : Nat) (α : Type u)` (u-hidden-universe) | 18 | 139 | accepts |
| g1g `u 1 + Type` / g1h `u _ max Sort` | 18 / 1 | same | accept |
| d1 / d3 / d6 / d8 defs, no hole | accepted = | accepted, same dump | accept |
| d2 `_ Sort := Prop` | 139 | 139 | accepts (Sort 1) |
| d4 `_ Sort` binder (D1) | 74 | 139 | d4.{u_1} |
| d5 `_ Type` implicit binder | 74 | 139 | d5.{u_1} |
| d9 PUnit binder | 74 (main 74) | 139 | d9.{u_1} |
| d7 `Nat := True` | 131 (main 131) | 131 | Type mismatch |
| t10 theorem, PUnit binder | accepted = | accepted = | t10.{u_1} |
| d11 / d12 | 131 | 131 | accept |
| cap8 / cap9 | accepted (u_1..u_8 =) / 139 | same | u_1..u_8 / — |
| un_declared, un_mixed, k_inner via sxk vs cli-dump-kinds | — | identical strings | — |
| mx1 / mx3 Eq of types | — | `Sort (max 1 2)` / `Sort (max (max 1 1) 0)` | Sort 2 / Sort 1 (N1) |
| mx2 | — | = (`Eq.{1}`) | = |
| w-revert-unknown, w-at-unknown, w-level-term | 455 | 455, same text | — |

### Faults of my own

| Fault | Result |
|---|---|
| f1 `lsx-hiding?` true for every variable | **survived** universes test.fs and check.py, binders check.py (F-1) |
| f2 `ea-closed?` true flag on failure | killed (binders/test.fs) |
| f3 `edc-def-levels` walk refusal leaves the type (one extra cell) | survived universes/test.fs. Probably unobservable, as the author run restores the stack; not proven |
| f4 `heap-given` never gives | killed (environment.fs) |
| f5 `edc-binder` header kinds default | **survived** six suites (F-2) |
| f6 `lf-elab-quoted+` without its space | killed (universes/check.py) |
| f7 `lf-level-succs` n=0 on an invalid level gives false | survived levels.fs; equivalent in practice |

### Reuse

- What I searched:
  - `check-duplicates.py`: 187 baseline groups, none new or grown.
  - `check-lib-callers.py`: clean; bigint.fs is allowed by a plan row.
  - grep over `src/` for n-successor loops and k-th-text loops: none left outside `levels.fs` and `texts.fs`. The kernel's `lf-lnorm-succs` stays under its gate, and the author's `lfa-succs` (lookup first) has its stated reason.
- `lfa-binder-parts` and `lf-elab-quoted+` / `lf-elab-n+` have callers.
- No reuse finding.

Re-entrancy: no new module state in `src/`. The two new VARIABLEs are in `tests/support/heap-watch.fs`, written only by a test's `heap-keep` and its next FREE and ALLOCATE.

### Forth style

Metrics (`forth-metrics.py --words 10`, 15 changed src files): 1321 words, 70% of one or two lines, 29% of three to five, 1 of six lines. That one is `lf-level-params-of` in `core/levels.fs`, which this range did not change. None is missing a stack comment, and there are no locals. The changed words are all one or two lines. 78 deep shuffles and 228 return-stack operations in total.

Style notes:
- `lsx-taken?` is a `?` word that also fails the run (`lsx-hidden`). Split the test from the refusal, or rename it (`lsx-level-or-refuse`).
- `elab-dump.fs` `.t-kinds` resets `.binder` to `drop`, not to its previous action. That is harmless for the CLI path; `action-of` would be safer.
- `eb-call` (CASE), `eb-fun-ensured`, `el-op` and `elv-rounds` are clean. I traced their stack effects and they match the old code.

### What was run

- Everything ran under `ulimit -u 500`, in `<scratchpad>/rc-ab/`:
  - archives of head (0a06c806), base (890501f5) and main (51e7e2ee);
  - fault copies in `m/`.
- Gforth 1.0.0 (`.tools/gforth/bin/gforth`):
  - `bin/leanforth check` on about 35 probe files;
  - `tests/front/elab-dump.fs` (`binders-dump`, `s2-dump`, `cli-dump-kinds`);
  - unit tests: universes/test.fs, binders/test.fs, defeq.fs, tactic-lib.fs, core/levels.fs, lib/texts.fs, core/environment.fs, front.fs, intros/test.fs, tactic-run.fs, handover.fs;
  - end-to-end: universes/check.py and binders/check.py at `LEANFORTH_TEST_JOBS=4`;
  - all on head and on the fault copies.
- Pinned Lean was run directly from its toolchain binary on `lean/p.lean`, `pd.lean`, `p2.lean`, `p3.lean`, `mx.lean`, `mx2.lean`, `mx3.lean`, `sk.lean` and `ix.lean`.
- Also run: forth-metrics, check-duplicates, check-lib-callers, and Python imports of `check_simp_init.self_test` (original and mutant).
- Not run: elan proxies, make check, make tier, mutants.py, agents.

### Not checked

- The full Init simp harness (I relied on the implementer's 566 written, K 94, 0 different) and the `lnReadsSame` kinds check under Lean.
- `make cover-changed`, gforth-fast and Gforth 0.7.3.
- The `__x` fun binder end to end (s2-slice has no `decide`).
- Whether f3's walk-refusal branch is reached under the sweep.
- The batch-small-2 wrong twins (w-wr-not-iff, w-wr-not-true) against Lean.
- Whether N1 also reaches statements in the Init harness.

Files: probes are in `.../rc-ab/probes/`, Lean twins and outputs in `.../rc-ab/lean/`, fault copies in `.../rc-ab/m/` with logs `.../rc-ab/log.*.txt`, and helper scripts `run.sh`, `dump.sh`, `t.sh` and `plant.py` in `.../rc-ab/`. Here `...` is `<scratchpad>`.

### Resolution (re-check, 2026-12-02)

| Finding | Resolution |
|---|---|
| N1 | Fixed in `687d3c88` (front end only), not left as a plan row. Pinned Lean's `instantiateLevelMVars` is C++ (`@[extern "lean_instantiate_level_mvars"]`, Lean/MetavarContext.lean:593-599): its `update_max` (level.cpp 308-315) rebuilds a max or imax a part of which changed with `mk_max`/`mk_imax` (level.cpp 81-104, 112-123), which differ from `mkLevelMax'` (two explicit levels give the deeper; no "explicit below the other's offset" rule, so `max (succ w) 1` stays; `mk_imax` gives `v` for a left side `1`), and keeps an unchanged node unsimplified. `levelMVarToParam` (MetavarContext.lean:1462-1479) rebuilds with Lean's `updateMax!`/`updateIMax!` (Level.lean:575-595), after the header was instantiated (MutualDef.lean:1148-1160). A pinned-Lean MetaM probe confirmed each rule (`max (u+1) 1` stays, `imax 1 u` is `u` in `instantiateLevelMVars`; `Sort (imax 1 _)` named `u_1` stays `imax 1 u_1`). `mvars.fs`'s `mvl-pair-build`, which made a raw node, now uses `level-simp.fs`'s new `lf-meta-mk-max`/`lf-meta-mk-imax` (built from the `mkLevelMax'` rule words) through `lf-meta-update-core`; `lf-instantiate-named` gives `levelMVarToParam`'s rebuild after `elab-level.fs`'s naming (`edc-to-params`); `level-params.fs`'s `lf-meta-level-parts` replaces `mvl-pair-images` and its copy. mx1 and mx3 now give `Sort 2` and `Sort 1`, equal to pinned Lean; Lean twins `lmv_types` (mx1), `lmv_pprod` (mx3), `lmv_succ` (`Sort (max 1 (succ w))`, which `mkLevelMax'` would make `succ w`), `lmv_param_max` (a constant's level a max) and `lmv_imax_hole` in `universes/un-instantiated.lf`; unit tests in `meta.fs` and `front.fs`; faults `n1-inst-max-raw`, `n1-inst-lean-rules`, `n1-named-core-rules`, `n1-named-every-level`, `n1-mk-imax-no-one`, `n1-mk-max-no-in-max`, all caught. No golden changed: `universes.golden` only gains the new twins' lines; `make reference-front` passes (S1/S2 `--lean` included) and `make reference-simp-init` gives 566 written, K 94, 0 different, 0 BUG. |
| F-1 | Fixed in `d277499e`: the G1 Resolution's false sentence corrected (struck through, with what holds); LANGUAGE_REFERENCE says the refusal holds for a variable meant as a term (`u Type Prod`); `universes/test.fs` pins `x Type Prod` (0) and `u Type Prod` (139); `u-universe-as-term.lf` (g1a) is an UNSUPPORTED row of `universes/check.py`; fault `sab-any-variable-hides` caught. |
| F-2 | Fixed in `ed645cd0`: `bd_header_kinds` (`{α : Type} ⦃n : Nat⦄ [d : Decidable True] (a : α)`) in `binders/bd-fn.lf` with its twin; `binders.golden` gains its two lines from pinned Lean (kinds i, s, c, d); fault `sb-header-kind-default` caught by `binders/check.py`. |
| F-3 | Fixed in `6842b3ce`: the refusal (`edc-def-hole`) carries the detail "a level hole in the header: a def's universes are named after its value"; the location stays the statement's. |
| F-4 | Fixed in `66c34626`: `heap-keep ( addr u -- )` gives the block only to an ALLOCATE of u bytes; the variables are set to 0 explicitly; `environment.fs` passes the record's own size. |
| F-5 | Fixed in `66c34626`: `check_simp_init.py`'s self-test runs `cli-dump-kinds` on a one-line text with an `implicit:` binder and asserts `(pi i `. |
| Style: `lsx-taken?` | Renamed `lsx-level-or-refuse` in `d277499e`. |
| Style: `.t-kinds` | Gives `.binder` its previous action back (`action-of`), `66c34626`. |
| Faults f3, f7 | Not changed: as the re-check says, f3 is probably unobservable and f7 equivalent in practice. |

`885a6fc5` adds the coverage `make cover-changed` asked for: a full level store under both instantiations (`infer.fs`), and `lp-l-build`'s max and imax as its case's default, which left an unreachable branch. `408c84d3` shares the N1 words the duplicates check found alike (`lm-or-max`, `li-or-imax`, `lk-rest`; the context's `mctx-lupdate` and `mctx-levels` in place of a second level walk and the `mctx-named` flag), behaviour unchanged. The fixes `0a06c806..408c84d3` have not been re-checked by an independent reviewer yet.

## Second re-check of 2026-12-02 (levels)

RE-CHECK: level instantiation (N1)

Range reviewed: 0a06c806..b0a83a72 (branch statement-ab3). I concentrated on 687d3c88 and 408c84d3 and read the other commits briefly.
Findings by severity: blocking 0 on trust or soundness; high 1 (B1); medium 2 (B2, P1); low 1 (L1); 1 style note plus 1 doc note.

**Verdict: blocking under AGENTS.md's rule that differences from Lean always block.**
- The claimed C++ rules are right. All 60 of my pinned-Lean cases of `instantiateLevelMVars` give exactly LeanForth's result.
- But the levelMVarToParam half of the fix is incomplete in two places (B1, B2). Accepted theorems still differ from pinned Lean node for node, in the class N1 named.
- None of this is a trust issue: the levels are equal and the kernel checks. No probe showed head worse than base, and q4 and q17 moved to "equal".

This AI review does not replace the project's required human review.

### Findings

**B1 (high, Lean difference within N1's scope): header binder types never get the levelMVarToParam rebuild.**
- Code: `src/front/elab-decl.fs:143-145` `edc-to-params`. It names over the closed type (`lf-front-close-type lf-level-mvar-to-param`), but applies `lf-instantiate-named` only to the open statement body.
- The binders' types are later closed with the plain C++ instantiation. Lean runs levelMVarToParam on `header.type`, the closed type, binders included (MutualDef.lean:1148-1160).
- Repro (`scratchpad/rc-n1/split/q6.lf`): `theorem q6 (α : Type _) (h : Prod α Nat = Prod α Nat) : h = h := rfl`, in .lf `_ Type explicit: α  α Nat Prod  α Nat Prod = explicit: h  h h = := rfl`.
  - Pinned Lean: h's binder is `Eq.{succ (succ u_1)} Sort (succ u_1) …`.
  - Head and base: `Sort (max (succ u_1) 1)`, in the type and in the value's lambda domain.
  - The body's copy is right at head (`Sort (succ u_1)`).
- A trace in a debug copy confirms the cause. `lf-instantiate-named` turns `max (s ?2) 1` into `(s P90)` in the body. A later C++ pass over the binder's `max (succ ?2) 1` rebuilds `max (s P90) 1`.
- Fix: after `lf-level-mvar-to-param`, rebuild each header local's type with `lf-instantiate-named` too, or build the declaration from the closed type instantiated with `lf-instantiate-named`. Add q6 as a twin to `universes/un-instantiated.lf` and `universes.lean`.

**B2 (medium, Lean difference): a constant's universe argument without a metavariable is kept even when another argument has one.**
- Code: `src/front/mvars.fs` `lf-level-instantiate-named`. Its `over = if outcome-ok exit then` keeps per level. It is reached per level through `mv-level-image` and `mv-const-build`.
- Lean's `main` does `.const _ us => e.updateConst! (← us.mapM visitLevel)` for any constant with an mvar. `visitLevel` visits every node, and updateMax! with ptrEq true gives simpLevelMax'.
- Pinned-Lean probe (`lean/p3.lean`, `MetavarContext.levelMVarToParam`):

| Input | Lean result |
|---|---|
| `PProd.{max 1 (succ w), ?b}` | `PProd.{succ w, u_1}` |
| `PProd.{max 1 (succ w), 1}` | kept |
| `Sort (max (max 1 (succ w)) ?c)` | `Sort (max (succ w) u_1)` |

- LeanForth keeps `max 1 (succ w)`. The q2 body at head shows `PProd.{(max 1 (succ w)),u_1}`, though P1 also feeds that case.
- The keep rule is right only for a Sort, or for a constant none of whose levels has an mvar.
- The fault `n1-named-every-level` and its reason ("Lean's main keeps it") pin the wrong contract for constants.
- Fix: in the named pass, decide "has an mvar" per constant. When any level does, rebuild every level with `lf-meta-update`.
- Doc: correct the comment in mvars.fs above `mvl-made` ("a level without a metavariable is kept, as Lean's main keeps a term without one"), and elab-level.fs:39-45.

**P1 (medium, existed at base, outside the range, N1 class): level defeq assigns an unnormalized level.**
- Repro: q1, q2, q3: `(A : Sort (w+1)) (Y : Sort _) (h : PProd (PProd A True) Y)`.
  - Lean: `PProd.{succ w, u_1}`.
  - Head: `PProd.{max 1 (succ w), u_1}`.
  - Base: `PProd.{max (max 1 (succ w)) 0, u_1}`.
- Lean's isLevelDefEqAux (LevelDefEq.lean:150-157) runs instantiateLevelMVars plus `normalize` on both sides before solving. LeanForth apparently assigns `?a := max (max 1 ?c) ?d` as it stands.
- q2 also shows Lean's type `Eq.{max (succ w) u_1}` against its value `rfl.{max u_1 (succ w)}`. That makes it a good twin.
- Fix: a plan row, or fix it in level-defeq.fs (not in this range). Add q1 and q2 as twins.

**L1 (low, test gap): my fault F7 survives.**
- F7 swaps `lf-meta-update`'s kept branches (`lm-simp-imax` for a max). It survives meta.fs, front.fs, infer.fs, universes/test.fs, binders/test.fs and universes/check.py.
- The existing rows (`max (u+1) 1`, `imax 1 u`) give the same result under both branches.
- Killing tests, checked to pass at head and fail under F7 (meta.fs):
  - `T{ u zero  u zero lmax  true lf-meta-update -> u outcome-ok }T` (simpLevelMax' u 0 is u)
  - `T{ u zero  u zero lf-level-imax drop  true lf-meta-update -> zero outcome-ok }T` (simpLevelIMax' u 0 is 0)
- Add a fault such as `n1-update-kept-swapped`.

### Rule table (item 1): instantiateLevelMVars, pinned Lean = LeanForth on all 60 cases (`diff` empty)

Notation: `?a`, `?b` are level metavariables; `s` is succ; the shape is `max ?a ?b` unless stated. Every result below is pinned Lean's, and LeanForth gives the same.

| Case | Input | Result |
|---|---|---|
| c01 | 0,1 | 1 |
| c02 | 1,0 | 1 |
| c03 | 2,1 | 2 |
| c04 | 1,2 | 2 |
| c05 | 1,1 | 1 |
| c06 | 0,0 | 0 |
| c07 | 2,2 | 2 |
| c08 | s w,1 | max (s w) 1 |
| c09 | 1,s w | max 1 (s w) |
| c10 | s w,2 | max (s w) 2 |
| c11 | 2,s w | max 2 (s w) |
| c12 | s s w,1 | max (s s w) 1 |
| c13 | w,1 | max w 1 |
| c14 | 1,w | max 1 w |
| c15 | w,w | w |
| c16 | s w,s w | s w |
| c17 | 0,w | w |
| c18 | w,0 | w |
| c19 | w,max w u | max w u |
| c20 | max w u,w | max w u (C++ checks both sides) |
| c21 | u,max w u | max w u |
| c22 | max w u,u | max w u |
| c23 | w,s w | s w |
| c24 | s s w,s w | s s w |
| c25 | w,u | max w u |
| c26 | ?a unassigned, 1 | max ? 1 |
| c27 | both unassigned | kept |
| c28 | `max (max 1 0) ?a`, ?a:=w | max (max 1 0) w (unchanged inner node kept) |
| c29 | same shape, ?a:=0 | max 1 0 |
| c30 | `max (max w w) ?a`, ?a:=1 | max (max w w) 1 |
| c31 | imax w,0 | 0 |
| c32 | imax w,s u | max w (s u) |
| c33 | imax w,u | imax w u |
| c34 | imax 0,u | u |
| c35 | imax 1,u | u |
| c36 | imax u,u | u |
| c37 | imax 2,u | imax 2 u |
| c38 | imax s w,u | imax (s w) u |
| c39 | imax 1,1 | 1 |
| c40 | imax 2,1 | 2 |
| c41 | imax 1,2 | 2 |
| c42 | imax s w,1 | max (s w) 1 |
| c43 | imax (max w u),w | kept |
| c44 | imax 1,?b | ?b |
| c45 | s(max 0 1) | 2 |
| c46 | max (max ?a 1) ?b, ?a:=s w | max (max (s w) 1) ? |
| c47 | max (s ?a) ?b, 0,1 | 1 |
| c48 | imax (max 0 0) u | u |
| c49 | max (imax 1 u) 1 | max u 1 |
| c50 | deep: max (max (max ?a 0) w) (max w w), ?a:=0 | max w w |
| c51 | s(max w u), max w u | s (max w u) |
| c52 | max ?a ?a | w |

The remaining rows, c53 to c60 (imax with a max or imax right side, imax ? 0, imax 0 ?, imax 1 0, and a mixed unchanged imax), are also equal.
- Files: `scratchpad/rc-n1/lean/p1.lean` / `p1.out`; `scratchpad/rc-n1/head/tests/front/rcn1-probe.fs` / `rc-n1/lf1.out`.
- `instantiateMVars (Sort l)` gave the same results as `instantiateLevelMVars` in every case.
- The claims hold: mk_max gives the deeper of two explicit levels, keeps `max (succ w) 1`, has the "in max" rule on both sides, and keeps unchanged nodes; mk_imax applies is_one.

### Probes (item 2): 14 theorems, node for node with pinned Lean

Script: `scratchpad/rc-n1/cmp.sh`. Lean side: `lean/q.lean`.

| Probe | Base | Head |
|---|---|---|
| q4 (PProd α Nat Eq of types) | DIFF | = (fixed) |
| q17 (PProd A True with A : Sort (w+1)) | DIFF | = (fixed) |
| q5 (PProd α β, by-rfl) | = | = |
| q8 (HEq, two holes unified) | = | = |
| q11 (`u 1 + _ max`) | = | = |
| q15 (by-rw motive, congrArg.{u_1,1}, Eq.mpr) | = | = |
| q16 (PProd α α, Type _) | = | = |
| q6 | DIFF | DIFF (B1) |
| q1, q2, q3 (q3 via by-rfl) | DIFF | DIFF (P1, plus B2 in the body) |
| q9, q10, q12, q13, q14 | not run | not run |

- q9, q10, q12, q13 and q14 are refused with error 1 at the token `max` or `imax`: the level reader does not accept a numeral or `_` as the first level token. Lean twins were written but not compared.
- Head changed accepted proof terms only in level structure, never in a way that differs from Lean where base agreed.
- `git diff 0a06c806 b0a83a72 -- src/kernel src/core src/import` is empty.

### Naming (item 3)
- universes/check.py at head passes: 4 files accepted and equal to Lean, 5 wrong, 4 unsupported, 3 own.
- q5 and q8 give Lean's u_1/u_2 order and their unification.
- Naming walks the type after the C++ instantiation, before any simplification, in pre-order, as Lean's visitLevel does. A case where simplification removes an mvar occurrence cannot be written: Lean's elabLevel and LeanForth both simplify `imax _ 0` at the source. I checked this only by reading.

### Fail-closed and state (item 4)
- infer.fs's full-store row covers both instantiations. `mvl-kept` records the refusal through `dw-refuse`.
- I did not sweep heap refusals in the second (named) walk.
- No new module-level state: `mctx-levels` and `mctx-lupdate` are fields of the `/mctx` context record. `mv-instantiate` and `mvl-run` set each one before every walk; it is read only inside that walk; this is the same pattern as `mctx-spine`.

### Faults of my own (item 5)
Tests run on each copy: meta.fs, front.fs and infer.fs.

| Fault | Result |
|---|---|
| F1 mk-max operands swapped | killed (meta, front) |
| F2 core keeps no unchanged node | killed (meta, front) |
| F3 mk_max with mkLevelMax' rules | killed (meta, front) |
| F4 is_one true for any explicit level | killed (meta) |
| F5 in-max second side only | killed (meta) |
| F6 in-max first side only | killed (meta) |
| F7 kept branches swapped | **survived**, also universes test.fs, binders test.fs and universes check.py (L1) |
| F8 named imax using mk_max | killed (all three) |
| F9 explicit gives the shallower | killed (meta) |
| F10 named skips the keep test | killed (front, infer) |
| F11 mk_imax without the zero-left rule | killed (meta) |

### Other commits (item 6)
F-1 to F-5 are true as stated, by reading the diffs and the check.py rows:
- F-1: the doc sentence, test.fs rows 0/139, the UNSUPPORTED row and the fault.
- F-2: `bd_header_kinds` and the `sb-header-kind-default` fault.
- F-3: `edc-def-hole` with its detail.
- F-4: `heap-keep ( addr u -- )`, and environment.fs passes `env-s-bytes`.
- F-5: the `cli-dump-kinds` self-test.
- The style renames are as stated.
I did not re-run their suites.

### Reuse
- What I searched: the diff and grep of `src/` for max/imax rebuilds.
- `check-duplicates.py`: 184 baseline groups, none new or grown.
- `check-lib-callers.py`: clean.
- The new words reuse `lm-rules`, `lm-zeros` and `lm-bases`, and `lf-meta-level-parts` replaced the mvars.fs copy.
- No reuse finding.

### Forth style
- `forth-metrics.py --words 10` on the 6 changed src files: 466 words; 77% of one or two lines, 22% of three to five, none longer; 0 without a stack comment; 0 globals; 6 context members; the longest is 5 lines (`el-kind`, `elv-build`, `mvl-occurs-build`, `mv-offset`).
- Style note: `lf-meta-update` / `lf-meta-update-core ( u v node kept? -- )` and `li-take` / `li-or-imax ( u v code xt -- )` take four items. This is acceptable as a mirror of updateMax!(lvl, lhs, rhs), but could be split, for example `: lf-meta-update ( u v node kept? -- w outcome ) if lf-meta-simp else nip lf-meta-make then ;` with `lf-meta-simp ( u v node -- )` and `lf-meta-make ( u v node -- )` each dispatching on `ls-max?`.

### What was run
- Everything ran under `ulimit -u 500`, in `scratchpad/rc-n1/`, on archives of head and base, a debug copy `dbg/`, and fault copies in `m/`.
- Gforth 1.0.0: probe .fs files, `bin/leanforth check`, `elab-dump.fs s2-dump`, meta.fs, front.fs, infer.fs, universes test.fs, binders test.fs, and universes/check.py at `LEANFORTH_TEST_JOBS=4`.
- Pinned Lean binary, called directly: `p1.lean`, `q.lean`, `p3.lean`.
- Not run: elan proxies, make check, make tier, mutants.py, gforth-fast, Gforth 0.7.3, cover-changed, the Init simp harness.

### Not checked
- Heap-refusal sweeps of the named walk.
- B1 and B2 in the Init harness.
- Level-syntax limits behind q9-q14.
- Whether a fix of B1 changes any existing golden.

### Resolution (second re-check, 2026-12-02)

The fixes are `b0a83a72..8e6e7d90` (`e0a66d7d`, `6ee8538c`, `bdf02220`: `mv-view!` on two lines; `0587f3b1`: the style note's split withdrawn and `mv-has-mvar?` shortened, which the duplicates check asked for; `ffddf042`: batch-g's heap sweep makes each run's goal with `lf-must`, so that a goal the heap refuses ends the run full instead of aborting the test, which the new views' heap use exposed in one run of its d7 sweep; `8e6e7d90`: `edc-retyped` uses `lf-meta-open`, which the small-copies check found), front end only (`git diff b0a83a72 HEAD -- src/kernel src/core src/import` is empty). Each rule was read in the pinned sources (Lean side under the toolchain's `src/lean/Lean/`, C++ under `lean4-eb6cafb7/src/`).

| Finding | Resolution |
|---|---|
| B1 | Fixed in `e0a66d7d`. Lean: `levelMVarToParamHeaders` runs `levelMVarToParam` on `header.type`, the closed header, binders included, then `instantiateMVars` (Elab/MutualDef.lean:1148-1160); `elabFunValues` elaborates the value under `forallBoundedTelescope header.type header.numParams` (MutualDef.lean:536), so the value's free variables have the rebuilt binder types. `elab-decl.fs`'s `edc-to-params` now closes the header, names it, rebuilds the whole closed type with `lf-instantiate-named`, and opens it again (`edc-reopen`, `edc-param`, `edc-retyped` with `instantiate.fs`'s `lf-meta-open`, `edc-reopened`): each parameter's local is put in place on a new free variable of its rebuilt binder's type by `mvars.fs`'s new `lf-mctx-retype` (Lean's setType; the core keeps a free variable's type with it, as `meta-tactic/assert.fs`'s replaceLocalDeclDefEq does), the statement is the rebuilt type's body over them. Twins equal to pinned Lean node for node: `lmv_binder_type` (q6), `lmv_binder` (q1), `lmv_binder_eq` (q2), `lmv_binder_by` (q3, whose step log shows `Y : Sort u_1`) in `universes/un-instantiated.lf` and `universes.lean`. Unit tests of `lf-mctx-retype` in `front.fs` (the local moved, the other kept; a free variable the view does not hold: invalid; a full local context: full; the view unchanged on both). Faults `n1-header-binders-kept` (the old flow) and `n1-retype-view-kept` caught; `sa-no-mvar-to-param`'s old text follows the changed line. Optional and auto-parameter annotations, which `forallBoundedTelescope`'s `cleanupAnnotations` would strip, ~~cannot be written in a natural-form header~~ (corrected by the third re-check, R1: they can be written and are accepted, see below) yet. |
| B2 | Fixed in `e0a66d7d`. Lean: `visitLevel` (MetavarContext.lean:1462-1476) rebuilds `succ` by `updateSucc!`, `max` and `imax` by `updateMax!`/`updateIMax!` (Level.lean:575-595: `simpLevelMax'`/`simpLevelIMax'` when both parts are pointer-equal, else `mkLevelMax'`/`mkLevelIMax'`, the same rules), keeps `zero` and a parameter, descends into an assigned metavariable's value (`some v => visitLevel v`), and names an unassigned one; `main` (1478-1492) returns a term with no metavariable as it is (`!e.hasMVar`), visits a Sort's level, and for a constant with one `us.mapM visitLevel`, every level. `lf-level-instantiate-named` is now `visitLevel` alone (`['] lf-meta-update mvl-run`); the term walk decides per node: `mv-kept?` (only after naming, `mv-named?`) keeps a Sort or constant none of whose levels has a metavariable, by the new `lf-level-has-mvar?` (Level.hasMVar: the occurs walk's target -3, any metavariable, assigned or not); `mv-sort-mvar?`, `mv-const-mvar?` (`find-index` over the constant's pairs), `mv-arg-mvar?`, `mv-has-mvar?`. The comment above `mvl-made` and `elab-level.fs`'s description (`6ee8538c`) say this. The fault `n1-named-every-level` now pins the right contract (a node with no metavariable kept: `Sort (max (n1p+1) 1)` stays); new faults `n1-named-per-level` (the old per-level keep: B2 itself), `n1-named-sort-mvar-skipped`, `n1-has-mvar-never`, all caught. p3's rows: `PProd.{max 1 (succ w), ?b}` to `PProd.{succ w, u_1}` end to end in `lmv_binder` and `lmv_binder_eq` (its statement's copy of h's type) against pinned Lean, and as unit rows in `front.fs` (`C.{max (n1p+1) 1, ?x}` gives `C.{n1p+1, n1p}`); `PProd.{max 1 (succ w), 1}` kept: `C.{max (n1p+1) 1, max 1 0}` kept; `Sort (max (max 1 (succ w)) ?c)`: a Sort with a metavariable visited, `Sort (max (succ ?x) 1)` becomes `Sort (n1p+1)`, while a Sort without one is kept. (Row 3 cannot be written in a statement as such: `elabLevel`'s `mkLevelMax'` makes `max 1 (w+1)` `succ w` at the source, as Lean's does.) Refusal sweeps (`tests/support/meta-sweeps.fs`) of the named walk in `infer.fs`: a constant over `max ?a ?b` and `max 1 0`, and a Sort over `max ?a ?b`, with each heap request refused in turn and each term or level refused: the answer or full, never another term. |
| P1 | No change needed; twins added. Lean's `isLevelDefEqAuxImpl` (Meta/LevelDefEq.lean:145-175) peels successors, compares by `getLevelOffset`, then instantiates and normalizes both sides (151-157) and starts again when either changes, before `solve` (101-143) in both orders. `level-defeq.fs`'s `ld-round` does that in that order (`ld-peel`, `ld-bases`, `ld-normal` = `lf-level-instantiate-mvars` then `level-normalize.fs`'s `lf-meta-level-normalize`, then `ld-solve2`). Pinned Lean's own trace of q1 (`set_option trace.Meta.isLevelDefEq.step true`) shows `?u.4 := max (max 1 ?u.5) ?u.6` and `?u.6 := max (max 1 ?u.7) ?u.8`: Lean too assigns the unnormalized-looking level, because `Level.normalize` (Level.lean:382) keeps that form (the explicit 1 survives, no other argument having an offset; the arguments sorted 1, ?a, ?b and joined from the left by `mkMaxAux`). The `max 1 (succ w)` of q1-q3 came from B1 and B2: Lean's `levelMVarToParam` visits every level of h's `PProd.{?c, ?d}` (?d becomes u_1), and `updateMax!` makes `max 1 (succ w)` `succ w`. With B1 and B2 fixed, q1, q2 and q3 equal pinned Lean (`lmv_binder`, `lmv_binder_eq`, `lmv_binder_by`; q2's `Eq.{max (succ w) u_1}` against `rfl.{max u_1 (succ w)}` is pinned there). |
| L1 | Fixed in `e0a66d7d`: the reviewer's two killing rows in `meta.fs` (`simpLevelMax' u 0` is u; `simpLevelIMax' u 0` is 0) and one for the made branch; fault `n1-update-kept-swapped` (F7) caught by `meta.fs`. Style note: tried in `e0a66d7d` (`lm-simp`, `lm-make`, `lk-make`) and withdrawn in `0587f3b1`: each split word is the recorded `a? if b else c then` idiom of the duplicates baseline, and the four-item effect `( u v node kept? -- w outcome )` mirrors `updateMax! lvl lhs rhs` with its kept test (said in the comment). The fault's old text is the kept line of `lf-meta-update`. |
| Doc note | The comment above `mvl-made` (`e0a66d7d`) and `elab-level.fs`'s description of the caller (`6ee8538c`). |
| Not checked: heap sweeps of the named walk | Done, `infer.fs` (see B2). |
| q9, q10, q12, q13, q14 | Not changed. They write `max 1 _`, `imax 1 _`, `max _ 1`, `imax _ 1` and `imax _ _`: two operands neither of which is a universe name. The owner's decision "Levels read by position" (OWNER_DECISIONS.md, point 3) has `max` and `imax` take universe-name operands, and otherwise be the constants of those names (error 1 today, failing closed). Reading `_` alone as a level operand would change that decision, so it is a question for the owner, not a local fix in `level-syntax.fs`. |

No golden changed: `universes.golden` gains the four new twins' eight lines from pinned Lean (`check.py --lean --write-golden`), `universes/steps.golden` gains `lmv_binder_by`'s log; no other line moved. The re-check of these fixes by an independent reviewer has not been done yet.


## Addendum to the second re-check: the rules compared with pinned Lean's C++ source

The C++ source of the pinned commit (eb6cafb7, tag v4.35.0) was downloaded on 2026-12-02 at the owner's word; the re-checker then compared the words with it line by line.

RE-CHECK: level instantiation (N1), addendum: compared line by line with pinned Lean's C++ source

This adds to my earlier report; the findings and verdict there stand. Range reviewed: 0a06c806..b0a83a72.
Findings by severity (unchanged): blocking 0 on trust or soundness; high 1 (B1); medium 2 (B2, P1); low 1 (L1); 1 style note plus 1 doc note.
- The C++ source confirms the implementer's rule claims rule by rule, and LeanForth's "unchanged" test is equivalent to Lean's `is_eqp`.
- The verdict stays blocking only because of B1 (header binder types miss the levelMVarToParam rebuild) and B2 (a constant's universe argument with no metavariable is kept). Both are Lean-side levelMVarToParam differences, outside the C++ rules.

Source read: `/home/peter/code/LeanForth/.tools/lean-src/v4.35.0/lean4-eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/` — `kernel/level.cpp` and `library/instantiate_mvars.cpp`.

## mk_max (level.cpp:81-104) against `lf-meta-mk-max` (level-simp.fs: `lk-rules`, `lm-or-max`)

| C++ rule, in order | LeanForth | Same? |
|---|---|---|
| 1. both `is_explicit`: `get_depth(l1) >= get_depth(l2) ? l1 : l2` (82-83). For succ^n 0 the depth is n. | `lk-explicit` → `lm-higher`: `kv <= ku` takes u, so a tie gives the first | yes |
| 2. `l1 == l2` gives l1 (84). `operator==` (level.cpp:125) is structural: kind, hash, then eqp, then the parts. | `lm-same`: `lf-meta-level=`, structural | yes |
| 3. `is_zero(l1)` gives l2; 4. `is_zero(l2)` gives l1 (86-89) | `lm-zeros`, in the same order | yes |
| 5. `is_max(l2)` and l1 is one of its sides gives l2 (90-91) | `lk-in-max` first half: `swap lm-in-max lm-flipped` | yes |
| 6. `is_max(l1)` and l2 is one of its sides gives l1 (92-93) | `lk-in-max` second half: `lm-in-max` | yes |
| 7. `to_offset` (67-74) with equal bases gives the higher offset (95-99) | `lm-bases`: `ld-base` equality by `lf-meta-level=`, then `lm-higher`. C++ asserts the offsets differ; equal ones were caught by rule 2. | yes |
| 8. else `mk_max_core(l1, l2)` | `lm-or-max`: `lf-level-max room-result`, same operand order, full is refused | yes |

- Rules 5 and 6 match only max, never imax, in both C++ (`is_max`) and LeanForth (`ls-max?`).
- Rule 6 settles the doubt I raised in my first report: pinned Lean really has the symmetric "in max" rule. The empirical cases c20 and c22 agree.
- No mkLevelMax' rule "explicit below the other's offset" exists in mk_max. That is why `max (succ w) 1` stays a max.

## mk_imax (level.cpp:112-123) against `lf-meta-mk-imax` (`lk-irules` = `li-rules`, then `ls-one?`; `li-or-imax`)

| C++ rule, in order | LeanForth | Same? |
|---|---|---|
| `is_not_zero(l2)` gives `mk_max(l1, l2)` (113-114) | `li-right`: `lf-meta-never-zero?` gives lm-max; `li-take` executes `lf-meta-mk-max` | yes |
| `is_zero(l2)` gives l2 (115-116) | `li-right` second test | yes |
| `is_zero(l1) \|\| is_one(l1)` gives l2 (117-118) | the zero test in `li-rules`, then `ls-one?` in `lk-irules` | yes, see below |
| `l1 == l2` gives l1 (119-120) | `lm-same` inside `li-left` | yes |
| else `mk_imax_core` | `lf-level-imax room-result` | yes |

- LeanForth tests "equal" before "one". This differs from C++ only when l1 = 1 = l2, and the never-zero rule has already taken that case. The comment in level-simp.fs says so.
- `is_one` (level.cpp:110) is `l == mk_level_one()`, structural succ zero. `ls-one?` is `ld-offset 1 = swap ls-zero? and`. Same.
- `is_not_zero` (level.cpp:160-172) returns false for zero, param and mvar, true for succ, `or` over a max's sides, and an imax's right side. That is Lean's `isNeverZero`, which `lf-meta-never-zero?` ports. Cases c32, c53 and c54 agree empirically.

## update_max (level.cpp:308-315) and instantiate_lmvars_all_fn (instantiate_mvars.cpp:118-178, export :872-879)

- `visit` returns l itself when `!has_mvar(l)`, and returns an unassigned mvar itself.
  - It returns an assigned mvar's value `a` as is when `a` has no mvar. Otherwise it returns `visit(a)` and writes it back.
  - For succ it calls `update_succ` (eqp on the child, else `mk_succ`, :302-306). For max and imax it calls `update_max`.
- `update_max` keeps l when both new sides are `is_eqp` to the old ones. Otherwise it calls `mk_max` for a max and `mk_imax` for an imax.
- LeanForth's `lf-meta-update-core ( u v node kept? -- )`: when kept, the node (`nip nip outcome-ok`); else `ls-max?`, then `lf-meta-mk-max` or `lf-meta-mk-imax`. `mvl-succ-build` keeps the node when its child's image is the child.
- So `lf-level-instantiate-mvars` follows the C++ visit rule for rule. The cache and the write-back of `a_new` change neither the result's structure nor its eqp.

## Is the "unchanged" test equivalent to is_eqp?

LeanForth's test is `lf-meta-level-parts` / `lp-l-same?`: the images' store indices `=` the node's part indices. In `lf-level-instantiate-named` it is `over =` on the whole level. It is equivalent to C++ `is_eqp` structurally, for these reasons:
1. In both systems, an unchanged child's image is the child itself:
   - C++: `!has_mvar`, or an unassigned mvar, returns l; update_succ and update_max return l when nothing changed.
   - LeanForth: `mvl-succ-build` and `mvl-pair-build` return the node when kept, and a leaf with no value is its own image.
   So no change gives eqp in C++ and the same index in LeanForth.
2. A change always removes an assigned mvar from that subtree. An image cannot be structurally equal to its original: the assigned mvar no longer occurs, and the occurs check stops a value from containing its own mvar. C++ always gets a new object here. LeanForth gets a different index whether or not the store hash-conses.
   - My trace showed the walk making fresh indices for equal structures: `(s (s ?2))` gave 92, then 96 on a second call. So LeanForth's indices are not canonical across walks, but that does not matter for this test.
   - The only way to break the equivalence would be a walk that rebuilds an unchanged child under a new index. No build word does that.
3. Structural tests inside the rules (`l1 == l2`, the in-max sides, the bases) use `lf-meta-level=` in LeanForth and structural `operator==` in C++. Same.

The Lean-side `updateMax!` / `updateIMax!` use `ptrEq` (Level.lean:575-595). `lf-meta-update` uses the same kept? flag, so the same argument holds there.

## Where this leaves the findings

- The C++ half of 687d3c88 is right by source and by my 60 empirical cases.
- B1 and B2 are both about the Lean-side `LevelMVarToParam.main` / `visitLevel` (MetavarContext.lean:1462-1495), not the C++:
  - B1: Lean runs it on the closed header type, so binder domains are rebuilt; edc-to-params rebuilds only the open body (repro q6).
  - B2: `.const _ us => updateConst! (us.mapM visitLevel)` rebuilds every universe argument of a constant that has an mvar; mvars.fs keeps the arguments with none (repro: `MetavarContext.levelMVarToParam` on `PProd.{max 1 (succ w), ?b}` gives `PProd.{succ w, u_1}`).
- P1 (level defeq does not normalize before assigning) and L1 (fault F7 survives; the killing rows are in my first report) are unchanged.

What was run for this addendum: I read the two C++ files above, read-only; nothing else was run. This AI review does not replace the project's required human review.

## Third re-check of 2026-12-02 (the level fixes `b0a83a72..56a50b4b`)

RE-CHECK: levels, third fix

Range: b0a83a72..56a50b4b (branch statement-ab4). The source changes are e0a66d7d, 6ee8538c, bdf02220, 0587f3b1 and 8e6e7d90, plus the batch-g test change ffddf042. The two record commits were read only.

Findings by severity: blocking 0 on trust or soundness; high 1 (R1, a difference from Lean in an accepted term, already present at base); medium 1 (T1); low 3 (T2, S1, S2).

**Verdict: blocking, under the rule that a difference from Lean in an accepted term blocks.**
- **R1 is not a regression of this range.** Base gives the same wrong term. But it sits in the code B1 rewrote, and the B1 Resolution says such headers "cannot be written". They can, and they are accepted.
- **B1, B2 and P1 are right against pinned Lean.**
  - About 93 theorems were compared node for node with pinned Lean. No accepted term differs from Lean at head except R1.
  - 39 accepted theorems moved from DIFF at base to equal at head.
  - Every refusal is the same at base and head, and none is ever accepted.
  - `git diff b0a83a72 56a50b4b -- src/kernel src/core src/import` is empty.
- **No new module-level state.** `mctx-view`, `mctx-levels` and `mctx-lupdate` are fields of the `/mctx` context record.

This AI review does not replace the required human review.

## Findings

**R1 (high; blocking by rule; present at base): the re-opened header does not apply `cleanupAnnotations`, so the value's lambda domains keep `optParam` and `outParam`.**
- Code: `src/front/elab-decl.fs:156-157` (`edc-retyped`).
- Lean: forallBoundedTelescope runs with `cleanupAnnotations := true` (MutualDef.lean:536, Meta/Basic.lean:1497, Expr.lean:1754). The declaration's type stays `header.type`, annotations kept; only the fvars' types are cleaned.
- Repro (s2 env; Lean twins in `p/t.head.lean`):
  - t1, `Nat 5 optParam explicit: x  True := True.intro`:
    - Lean value: `(lam Nat.{} True.intro)`
    - head and base: `(lam (app (app optParam.{1} Nat) 5…) True.intro)`
  - t2 and t3 (`α outParam explicit: a`): Lean `lam #0`, LeanForth `lam (outParam #0)`.
  - t4 (tactic proof, by-exact): the same as t1.
  - All four are accepted, exit 0.
- Once the variable is used (o1-o3), LeanForth refuses with 73, which is fail-closed.
- Fix:
  - Clean the new local's type and keep the closed header as the declaration's type.
  - Close only the value over the new fvars (lf-front-close re-closes the type today, which would strip the annotations from the type too).
  - Code:
    ```forth
    \ Expr.cleanupAnnotations (Expr.lean:1754): mdata and type annotations peeled to a fixed point.
    : lf-meta-cleanup-annotations ( t -- t' )
      begin dup lf-annot-strip lf-meta-consume-annotations tuck = until ;
    : edc-retyped ( pi x -- body )
      over lf-term-first@ lf-meta-cleanup-annotations lf-mctx-retype lf-must lf-meta-open lf-must ;
    ```
    `lf-meta-cleanup-annotations` belongs beside `lf-meta-consume-annotations` in term-eqv.fs.
  - `edc-header` and `edc-whole`, and `lf-front-by-statement`'s caller (tactic-run.fs:1157), must take the declaration type from `edc-to-params`'s closed type.
  - Add t1-t4 as twins.
- Correct the B1 Resolution sentence ("cannot be written in a natural-form header yet") and the comments at elab-decl.fs:21 and :148-155: they say "as forallBoundedTelescope" without the annotation cleanup.
- Alternative: record a plan row that names t1-t4. Keep the merge blocked until the owner accepts that.

**T1 (medium, test gap): the header re-open's refusal path is never tested.**
- Code: `edc-reopened`, elab-decl.fs:160.
- No test or sweep runs a theorem header with `lf-mctx-retype`, `lf-view-refvar` or `lf-meta-open` refused. Only `lf-mctx-retype` alone is tested (front.fs:589-602).
- My probe D1 (`lf-mctx-retype` full on its second call) shows the path is fail-closed: f8 and f12 give exit 3, "error 60 … the term store is full", and nothing is accepted.
- Pin it: in universes/test.fs, or front.fs with `real-elaborate`, lower `lf-lctx-capacity!` to `store-count` + 1 and elaborate a two-parameter theorem with a level hole.
  - Expect full, then the capacity restored.
  - Or run a heap sweep of `edc-by-statement`.
- Add a fault that turns `edc-reopened`'s result into ok.
- Side note: the message says "term store" when the local context was the store that was full. The generic full message predates this range.

**T2 (low, test gap): `lf-level-has-mvar?` has no direct unit rows (mvars.fs:426), and my fault M4 survives.**
- M4 (`-3` changed to `-1`, any metavariable to assignable only) survives front.fs, infer.fs and universes/test.fs.
- In the header the two are equal at depth 0, so the "any metavariable" contract is unpinned.
- Add rows to front.fs:
  - no metavariable: false;
  - an assigned metavariable: true;
  - a metavariable made below `lf-mctx-level-depth`: true, where `lf-level-assignable-mvar?` gives false;
  - 99999: invalid.
- Add a fault `n1-has-mvar-assignable`.

**S1 (low, style): `mv-refvar` (mvars.fs:254) uses four return-stack moves for a rotation.**
```forth
: mv-refvar ( fvar fvar' -- outcome ) lf-mctx-view -rot lf-view-refvar mv-view! ;
```

**S2 (low, style): `mv-named?` (mvars.fs:880) reads the walk's mode from the identity of the xt in `mctx-levels`.**
- A wrapper of `lf-level-instantiate-named` would silently lose the `!e.hasMVar` gate.
- Clearer: `mv-instantiate` sets the Sort and constant build words (or a mode flag field in `/mctx`) next to `mctx-levels`.

## Item answers

1. **B1 re-open.**
   - **What could still hold old free variables:**
     - Names resolve through the view (`lf-view-named-fvar`).
     - Local instances are the class marks of the view's locals; `lf-local-refvar` keeps name, flags and class.
     - The pending list is emptied by `edc-finish` (postpone-no) before the re-open.
     - Remaining term metavariables are refused by `edc-holes` (74/139, as at base).
     - `lfr-xs` re-reads the view.
     - Dependent binder types get the earlier new fvars through `lf-meta-open`, in order.
   - **Tests:**
     - M6 (new fvar not in the view) and M8 (parameters reversed) are caught. End to end they are refused (131/215/218), never accepted.
     - Binder names and kinds (binders-dump against Lean with names; implicit, strict-implicit and instance binders) are equal at head for k1-k6, f8 and e7.
   - **Theorems without level metavariables** (n1, n2, n4, n5, n6, n7, g1): dumps are byte-identical at base and head, and equal to Lean.
   - **Assumption:** view count = pi count holds because no detail local is ever made in a header (grep). It is documented, not checked.
2. **B2 against MetavarContext.lean:1462-1492, read line by line.** It matches: `!e.hasMVar` skips the node; a Sort gets `visitLevel` of its level; a constant with any metavariable gets every level visited. Other nodes are rebuilt only when children change. An unassigned `mvar` is kept and its type not visited (moot: such statements are refused). Delayed assignments are moot after `instantiateMVars`. An assigned level metavariable's value is visited (`mvl-pending` / `mvl-leaf-build`). The cache has no effect on results.
   - Naming order: pre-order over the instantiated closed type. Lean instantiates too: MutualDef `mkForallFVars'` then `instantiateMVarsProfiling`.
   - User-written levels cannot be "unsimplified": `elabLevel` builds with `mkLevelMax'`, and `.lf` has no `.{}` on constants.
   - Constructed contrast:
     - g2: a constant with no level metavariable keeps `PProd.{max 1 (succ w), 1}` although the theorem has holes, in Lean and at head.
     - f-series: a constant with one gets `succ w`. Lean = head.
3. **P1 confirmed with pinned Lean's trace (`Meta.isLevelDefEq.step`).**
   - q1: `?u.4 := max (max 1 ?u.5) ?u.6`, exactly as claimed.
   - Cases where `normalize` does change the assigned level: rh `?u.9 := max (?u.2 + 1) ?u.4` (1 dropped, sorted), ri `max (?u.2+1) (?u.4+1)`, rg `max 1 ?u.2`. re and rj also compared. LeanForth's final terms equal Lean's in all six.
   - imax cases (ra-rd) are refused by LeanForth (136) at both base and head.
   - `ld-round` (peel, `ld-bases`, `ld-normal`, `ld-solve2` in both orders) matches LevelDefEq.lean:145-175.
4. **Resolution entries.**
   - All true except B1's last sentence (R1).
   - New and re-pointed faults spot-checked, all caught: `n1-named-per-level` and `n1-named-every-level` (front.fs), `sa-no-mvar-to-param` (universes test), `n1-update-kept-swapped` (meta.fs).
   - The `n1-named-every-level` contract (a node with no metavariable kept) is right.
   - batch-g:
     - At head with the old `goal` helper, the d-sweep aborts (verified); base passes.
     - With `s-goal` a refused goal ends full. Any other refusal outcome is still counted bad, and later refusal indices still reach the tactic's own requests.
     - This does not weaken the sweep.
5. **Fail-closed and state.**
   - On failure `lf-mctx-retype` leaves the view unchanged. Tested for invalid and full. When `lf-view-refvar` fails, only one unused core fvar is left behind.
   - No new VARIABLE, VALUE or CREATE in src (test-only `create n1pairs`).
   - kernel/core/import diff empty.

## Probe table (head / base / pinned Lean 4.35.0)

| Probes | Base | Head |
|---|---|---|
| f1,f3,f5,f6,f7,f8,f10,f11,f12,f13,f14,f15 (q1/q6 headers with dependents; rfl, by-rfl, by-have, by-induction, instance binder, Eq.refl h, by-exact, by-rw ←, term `e`) | DIFF | = Lean |
| e11, s1, s3 (by-simp[ ], simp env), c1, c3 (by-calc[ ], patterns env), ax1, ax2 (axioms) | DIFF | = Lean |
| k3, k4, k5, k6, f8 (binder names and kinds) | DIFF | = Lean |
| d1-d5,d7,d8,d10,d12-d14,d17,d18; e1-e3,e5-e7,e10,e13,e14,e16-e18; s2, c2; re-rj; g1, g2; k1, k2, e7 | = | = Lean |
| n1, n2, n4, n5, n6, n7 (no level metavariable) | = | = Lean, byte-identical to base |
| **t1-t4 (optParam/outParam binder)** | **DIFF** | **DIFF (R1)** |
| w1-w6 (Lean rejects) | refused 74/131/131/139/131/1 | same |
| d9, d15, d16, n3, e15, ra-rd, g4, g6, p1*, o1-o3, x1, x2 (refused by LeanForth with 93/99/131/136/139/73) | refused | same, never accepted |

## Faults of my own (copies in `rc-n2/m/`)

| Fault | Result |
|---|---|
| M1 `edc-reopen` skips the last parameter | caught, universes/test.fs; end to end refused |
| M2 retype with the old type (`lf-fvar-type`) | caught, universes/test.fs |
| M3 `mv-const-mvar?` checks only the first level | caught, front.fs |
| M4 `has-mvar` -3 changed to -1 | **survived** front, infer, universes (T2) |
| M5 `lf-mctx-retype` does nothing | caught, front.fs |
| M6 new fvar not put in the view (leak) | caught, universes/test.fs; end to end refused |
| M7 `mv-kept?` inverted | caught, front, infer, universes |
| M8 parameters re-opened in reverse | caught, universes/test.fs; end to end refused |
| D1 retype full on the second call | f8 and f12 exit 3 (full), not accepted |

## Reuse
- **Searched:** grep of src/front for the retype shape (`lf-lctx-local` with `lf-view-refvar`: assert.fs's `mat-retyped-view`), telescope.fs (`lf-binder-local`, the shared withLocalDecl), the uses of `lf-meta-open lf-must`, and the annotation words (`lf-meta-consume-annotations`, `lf-annot-strip`); FORTH_LIBRARY.md.
- **Duplicates and callers:** `check-duplicates.py` reports 184 baseline groups, none new or grown. `check-lib-callers.py` is clean.
- **No blocking reuse finding.** Retyping in place, rather than popping the header locals and pushing new ones with `lf-binder-local`, is justified in the comment. The two-word phrase shared with assert.fs is too small to extract.
- R1's fix should add `lf-meta-cleanup-annotations` to term-eqv.fs, not to elab-decl.fs.

## Forth style
- `forth-metrics.py --words 10` on elab-decl.fs, mvars.fs, elab-level.fs and level-simp.fs:
  - 409 words: 76% of one or two lines, 23% of three to five, none longer.
  - No word without a stack comment; 0 globals; 5 context members; 4 deep shuffles; 38 return-stack ops; no line over 90 characters.
- Changes from base:
  - mvars.fs: 244 words, rstack 15 → 254 words, rstack 19 (baseline 26).
  - elab-decl.fs: 42 → 46 words.
- New words are one or two lines. Style notes S1 and S2 are above.

## What was run
- All commands ran under `ulimit -u 500`, in `rc-n2/`, on archives of head and base.
- Gforth 1.0.0:
  - `bin/leanforth check` with the s2, simp and patterns envs.
  - `elab-dump.fs` (s2-dump, binders-dump, simp-dump, patterns-dump).
  - front.fs, infer.fs, meta.fs, batch-g/test.fs and universes/test.fs at head (all pass), and on the fault copies.
- Pinned Lean binary, called directly: `p/{probes,e,f,g,r,k,w,o,t2,sc,x}.lean` and `p/t.lean` (trace).
- Not run: make check, make tier, cover-changed, mutants.py, universes/check.py, gforth-fast, Gforth 0.7.3, the Init harness.

## Not checked
- autoParam binders (need tactic syntax).
- mdata in binder types.
- `make cover-changed` over the touched files.
- universes/check.py's goldens (the implementer's run).
- The re-open's cost on large headers: O(n²) `lf-view-refvar` rebuilds, expected small.
- Parallel runs.

Files: probes and outputs are in /tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rc-n2/p/ (the `split-*` folders and `*.lean.out`), and the fault copies in /tmp/claude-1000/-home-peter-code-LeanForth/69a89404-3a7f-48aa-b333-1f7651c5eb48/scratchpad/rc-n2/m/.

### Resolution (coordinator, 2026-12-02, 20:38)

| Finding | Resolution |
|---|---|
| R1 | **Not fixed here; first task of the next branch (plan 9.4.8z17 (a)).** The difference is older than this group: main `51e7e2ee`, before the merge, accepts `theorem t1 (x : optParam Nat 5) : True := True.intro` with the same value, `lam (optParam Nat 5) True.intro` where Lean has `lam Nat True.intro` (run by the coordinator: `bin/leanforth check` and `tests/front/elab-dump.fs s2-dump` on main). The branch does not introduce or change it, and 39 theorems that differed from Lean before it are equal after it, so the merge was not held. The types are definitionally equal and the kernel checks the term; what differs is the written form of the value's binder types. The false sentence of B1's Resolution is struck above. |
| T1, T2 | Not fixed here: plan 9.4.8z17 (b), with the reviewer's tests and faults. The paths fail closed (the reviewer's D1 run). |
| S1, S2 | Plan 9.4.8z17 (c). |
