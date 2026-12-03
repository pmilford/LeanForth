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
