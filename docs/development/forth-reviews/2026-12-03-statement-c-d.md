# Forth review: statement slices C and D (statement-cd)

Range reviewed: d9fcfe6a..90ab4d7f (d692c302 leftovers, 5db18064 slice C, 657bd475 slice D, 90ab4d7f docs). Findings by severity: blocking 2 (1 fidelity, 1 reuse), medium 1, low 7.
Verdict: **BLOCKING.** One accepted term differs from Lean's (finding 1). Slice D newly accepts a wrong term that base answered 93 for, and the same wrong term is accepted at base in a case without local instances. The reuse rule also blocks (finding 2).

Everything was read-only. The archives are in the session's scratch folder, rv-cd/{head,base}. My probes and their Lean twins are in .../rv-cd/probes/ (each harness file is listed under "Probes"). Faults were planted only in the copy .../rv-cd/mut. Engines: Gforth 1.0.0 (`.tools/gforth/bin/gforth`) and pinned Lean 4.35.0 (toolchain binary). Every command ran under `ulimit -u 500`.

## Findings

**1. BLOCKING (fidelity; also present at base): `by-cases:` produces a different Decidable instance than Lean when p is compound.**
- Where: `src/front/meta-tactic/by-cases.fs:55-56`, `lf-decidable-instance`.
- What the code does: it searches without `Classical.propDecidable` and falls back to `propDecidable p` when that search fails.
- What Lean does: `by_cases` is `open Classical in refine if h : p then ?pos else ?neg` (Init/ByCases.lean:25-26). That makes `propDecidable` a scoped instance of priority low (Init/Classical.lean:81). It is a candidate of every goal and subgoal of the search, tried last (SynthInstance.lean:214, 230-239).
- Reproduction with `(p q : Prop) [d : Decidable p] : True := by by_cases h : p ∧ q; trivial; trivial`:
  - Lean: `dite (p∧q) (instDecidableAnd p q d (Classical.propDecidable q)) …`
  - LeanForth accepts `dite (p∧q) (Classical.propDecidable (p∧q)) …`
  - Probe d_bc_and_local. Base answered 93 (not supported), so slice D introduced this acceptance.
- The same without `d` (probe d_bc_and_none): Lean gives `instDecidableAnd (propDecidable p) (propDecidable q)`. LeanForth accepts `propDecidable (p∧q)`, at base too (base dump checked).
- Even when the search succeeds, the answer can differ: a higher-priority candidate that needs propDecidable for a subgoal wins in Lean but is skipped by LeanForth.
- Fix: give the search scoped candidates for the length of the tactic, with propDecidable at priority 10 merged before `it-sort`, so subgoals can use it too. Until then, answer not supported (99) whenever the plain search fails and the candidate list of `Decidable p` (globals and locals) is not empty. Add twins for d_bc_and_local, d_bc_and_none, `p ∨ q` and `¬(p ∧ q)`, and a planted fault. `docs/user/LANGUAGE_REFERENCE.md:2284` describes the fallback as Lean's behaviour and needs the same correction.

**2. BLOCKING (reuse): `lfn-string-text` copies `lfa-note-text`.**
- `src/front/reader.fs:356-357` repeats the phrase `[char] " parse 2dup lfa-closed? <code> lfa-must lfa-read!` from `src/author/words.fs:113-114`. A variant is at `words.fs:20` (the paren comment).
- Factoring in words.fs, next to `lfa-closed?`:
```forth
\ The text up to char on this line, read; else error code.
: lfa-parse-closed ( char code -- c-addr u ) >r parse 2dup lfa-closed? r> lfa-must lfa-read! ;
: lfa-note-text ( -- c-addr u ) [char] " lfa-e-note-end lfa-parse-closed ;
```
- reader.fs then becomes `: lfn-string-text ( -- c-addr u ) [char] " lfn-e-string-end lfa-parse-closed lfn-escape-free ;`

**3. MEDIUM (style): the field `sy-local` is used as a register.**
- It is written by `sy-local!` (`synth.fs:454`) and read three words further down by `sy-order-note` (`:431-434`), to tell `sy-binder-mvar` that the candidate is a local.
- Lean computes a local's synthesis order separately, in getInstances (:231-238). Do the same and drop the field:
```forth
\ getInstances' synthOrder of a local: the places of its type's
\ instance-implicit binders (an unknown binder kind: 139).
: sy-order-step ( k pi -- k' pi' outcome )   \ push k when instance-implicit
: sy-local-order ( fvar -- outcome ) sy-lorder slab-clear lf-fvar-type 0 swap ... ;
: sy-local! ( v -- v outcome ) dup lf-inst-local? if dup lf-inst-local-fvar sy-local-order else outcome-ok then ;
```
- Alternatively, pass the flag on the stack through `sy-telescope`.

**4. LOW: error 525 is reported as Lean's verdict for input Lean accepts.**
- `reader.fs:350` gives 525 as `lfa-lean` (exit 4, invalid, Lean's message) for any `s"` without a closing quote on its line.
- Lean accepts a string that closes on a later line, and `LANGUAGE_REFERENCE.md:1166-1167` itself lists "a string over several lines" as not supported yet.
- Fix: make it LeanForth's own syntax error or not supported (exit 2), or say plainly in the docs that it is a LeanForth spelling rule.

**5. LOW: long strings fail with a misleading error.**
- A string literal containing about 240 non-blank characters in a row fails with error 62 ("the name store is full or the name too long", exit 3, pointing at the string text). 220 passes. Strings of 260 characters with blanks pass.
- It fails closed, but Lean accepts these, and `core/string-literals.fs` says "No fixed length".
- Reproduction: `.../rv-cd/probes/_len/l240.lf`. Find the name-store use, then remove or document the limit and give a string-specific message.

**6. LOW (test gap): planted fault M9 survives.**
- In `elab-binders.fs:283`, `lf-postpone-yes` → `lf-postpone-no` survives both `ascription/test.fs` and `ascription/check.py`.
- It is probably equivalent for every input LeanForth can write. Either add a type whose instance problem stays stuck until `e` is elaborated, or record it as equivalent in faults.toml with a reason.

**7. LOW (portability): `instances.fs:173` assumes 8-bit address units.**
- It computes `1 1 cells 8 * 2 - lshift`. Write `max-n 2/ 1+ constant lf-inst-local-tag` instead (2^(n-2) with no address-unit assumption).

**8. LOW (tooling and style): workarounds for `forth-metrics.py`.**
- `words.fs:208` uses `s" lfa-naturals :" evaluate` and `reader.fs:407` a plain `lfa-natural! :`: two different workarounds for one limitation of the metrics tokenizer.
- `[char] \` (or the `"`) in `reader.fs:354-357` misleads the tool as well: `lfn-escape-free` is reported as 4 lines and 13 words, and `lfn-string-text` is missing from the count entirely, so the ratchet under-measures reader.fs.
- Fix the tokenizer: skip the token after `[char]` and `char`, and after a parsing word such as `lfa-natural!` or `lfa-naturals`. Then write both reservations plainly.

**9. LOW (speed): every cache lookup re-walks every entry's local context.**
- `sy-same-locals?` (`synth.fs:646-647`) scans the entry's whole view for every entry on every lookup.
- Add a fast path, since equal view handles mean equal local instances: `sk-view @ dup lf-mctx-view = if drop true exit then …`

**10. LOW (doc):** `lf-synth-tried` (`synth.fs:87`) now also returns local-instance cells (`lf-inst-local`); say so. `tests/front/synth-init.fs` prints them as raw numbers.

Noted, not counted: shuffles grew in `elab-binders.fs` (9→10) and `elab-level.fs` (2→3), and return-stack operations in `elab-binders.fs` (27→29). Neither file has an entry in `forth-quality-baseline.json`.

## Probes (about 100, each theorem checked alone unless marked "one file"; "=" means type and value equal pinned Lean node for node)

**Slice D (52 probes)**
- Equal to Lean:
  - two locals with the same name;
  - a local `HAdd Nat Nat Nat` (out-param class) is used, not instHAdd;
  - a local `DecidableEq Nat` (a class reached through unfolding) beats instDecidableEqNat;
  - a Π-typed local with two instance binders, `h k m`;
  - explicit and implicit class-typed binders;
  - a parent class through a global projection instance (Semiring.toAdd), alone and with a local Add before or after it;
  - by_cases with a local `d`, and with both p and q decidable locals;
  - cache: the same goal before and after `intro i2`, sibling goals with different locals, a sibling with no local;
  - cache across theorems: 4 theorems in one file plus 3 separately;
  - clear of the newest local, clear after a cached search, revert then intro;
  - optParam-wrapped class binder;
  - BEq and Add locals in one statement;
  - a local named `instAddNat`;
  - `decide` with an unrelated Decidable False local;
  - a Π local used through its subgoal;
  - the newest local fails to unify, so the older one is used;
  - three locals of mixed classes;
  - the cache across the header re-open (lf-mctx-retype) with a term proof, an ascribed proof, `have`, and a later header local.
- Both refuse: `[d : Decidable True] … by decide` (LeanForth 253, Lean's message).
- Wrong accepted terms: d_bc_and_local and d_bc_and_none (finding 1).
- LeanForth not supported where Lean accepts: numerals with default instances under binders (139), OfNat locals (119), Π-local backtracking (119), simp only (99).
- My own probe errors: d_pi_local_backtrack (syntax error), d_infer_local_true (non-Prop theorem). Postponed instances under fun (d6): Lean stuck, LeanForth 73.

**Leftover (a)**
- Equal: `optParam (optParam Nat 5) 6`; `List (optParam Nat 5)` (nested annotation kept); `[i : outParam (Inhabited α)]` with `default`, by term and by tactic; r_val_reopen_opt.
- Not supported (73 or 139): a dependent binder over `outParam Type`, `x = x` over an optParam binder, `Nat → optParam Nat 5`, `outParam (Nat → Nat)` applied.
- autoParam and top-level mdata have no LeanForth spelling and were not tested.

**Slice C**
- Equal: `2 = (0:Int)` (the numeral outside the ascription takes Int); `(2:_) = (3:Int)`; nested ascriptions; `(rfl : 2 = 2)`; ascriptions in binder types, under ∀ (Nat and Int), inside a fun, with `_` and with a sort.
- Not supported or refused: an ascribed fun and a hypothesis ascribed a pi (133), coercions (131), `(0 : Bool)` (119), `(0 : True)` (127 with Lean's message).

**Strings**
- Equal: empty string, spaces, Forth punctuation, 4-byte and combining UTF-8, raw TAB, a hypothesis `"a" = "b"`, `("a" : String)`.
- Refused: 525 at line end, 526 for a backslash; `"a"="b" := rfl` and `("a" : Nat)` are 131 where Lean says type mismatch.
- Length: accepted up to 220 characters, error 62 from 240 (finding 5).

**(h)**
- Equal (9): `max 1 _`, `max _ 1`, nested max, `imax (max _ _) _` with a later `_` (u_1..u_4 in Lean's order), `+` offsets, `imax 0 _`, `imax _ 0`, numerals only, `max _ _` used by a variable, `universe u` with `max u _ + 1`.
- A term `max 1 2` is error 1 (the slices have no Max.max, as the docs say).

## Planted faults (in .../rv-cd/mut)

| Fault | Result |
|---|---|
| M1 cache locals matched as a prefix | killed (synth.fs) |
| M2 cache entry stores the empty view | killed (synth.fs) |
| M3 cache compares count only, not free variables | killed (local-instances check.py) |
| M4 class test without whnfR | killed (litest, licheck) |
| M6 `_x` taken as an implementation detail | killed (litest) |
| M7 exported strVal one byte short | killed (ascription test.fs and check.py) |
| M8 ascribed type not synthesized | killed |
| M9 ascribed type with postpone .no | **survived** (finding 6) |
| M10 header re-open skips the last parameter | killed |
| M11 level max with one operand | killed (universes test.fs) |
| M12 synthesis order of a local not cleared | killed (litest, licheck) |

## Trust and state
- `git diff d9fcfe6a 90ab4d7f -- src/kernel src/core src/import` is empty. String export touches only `author/export.fs` (`lfx-str`, reusing `core/string-literals.fs`), and `lf-name-root` is reused, not changed.
- Nothing is accepted without the kernel.
- No new module-level mutable state. New context state: the `sy-local` and `sk-view` fields and the `sy-lorder`/`sy-insts` slabs (synth.fs), `edc-type` (elab-decl.fs), `mctx-named` (mvars.fs). Written at load time only: `lf-inst-local-tag`, the 525/526 codes, the natural words `:` and `s"`.
- Free-variable nodes are never reused, so cache keys compare soundly. Views are immutable runs.
- Coverage (`scripts/coverage.py --file`): synth.fs 60 never-run blocks against a baseline of 74, instances.fs 2 against 5. No never-run block is on a line slice D changed.

## Reuse (searched)
- `check-duplicates.py`: 184 baseline groups, none new. `--new-words --base d9fcfe6a --head 90ab4d7f`: none. `check-lib-callers.py`: OK.
- grep of src/ for the parse-to-delimiter shape found the copy in finding 2.
- Confirmed: `lf-class-name` replaced local-instances.fs's own copy; reuse of `byte-scan`, `run-each`, `lf-meta-consume-annotations` and lib/sort.fs is correct.
- I did not read LIBRARY_WORDS.md in full; I searched src/ by name and shape instead.

## Forth style
`forth-metrics.py --words 10` on the 19 changed files: 1984 words, 74% of 1–2 lines, 26% of 3–5, none longer than 5. 70 globals, all load-time defining words (65 in words.fs). 74 deep shuffles, 202 return-stack operations, 1 line over 90 characters. Style findings are 3, 7, 8 and 9 above.

## Not checked
- The simp-init K claim (94→106).
- gforth-fast and Gforth 0.7.3.
- make test / make check (the implementer's runs were not repeated).
- Kernel expansion of string literals; `if-then-else` with Decidable locals; def headers (the dump covers theorems only); autoParam and mdata.
- Whether M9 is truly equivalent.
- The root cause of the error-62 limit.
- Parallel or 32-bit hosts.

This AI review does not replace the human review the project requires.

## Resolution (branch statement-cd3, 2026-12-03)

The fixes are `6ee3cc3a` (findings 1, 3, 7, 9, 10's documentation) and
`3bfb8f15` (findings 2, 4, 5, 6, 8 and the language reference), on
`90ab4d7f`; the commit that adds this report also prints finding 10's
cells in `tests/front/synth-init.fs`. `5e24c6d0` adds the test of
finding 9's walk (another view, the same local instances: a hit), and
`fdbb9ea4` folds `sy-own-val` into `sy-inst-val` and `it-data-priority`
into `lf-inst-priority`, whose two-word forms had joined two duplicate
groups of the same shape.

1. **Fixed in `6ee3cc3a`.** Lean's rule: `by_cases h : p` is
   `open Classical in refine if h : p then ?pos else ?neg`
   (Init/ByCases.lean:25-26); `Classical.propDecidable` is a scoped
   instance of priority `low`, which is 100, not 10 (Init/Classical.lean:81,
   Init/Notation.lean:137); getInstances sorts the global candidates,
   scoped ones included, stably by priority and puts the local instances
   last (Lean/Meta/SynthInstance.lean:202-241); `open ... in` changes the
   environment on entry and exit, which empties the synthesis cache
   (Lean/Elab/Tactic/BuiltinTactic.lean:205, Lean/Meta/Basic.lean:615).
   LeanForth: `lf-with-classical` (synth.fs) opens the scope around the
   whole of by-cases (p's elaboration included) and clears the cache on
   both edges, also when the tactic throws; `instances.fs` adds the
   candidate `lf-inst-classical` at priority 100 to every Decidable
   search in the scope, placed by the same stable sort; a data instance
   also at 100 answers unsupported (139); none exists in Init (all 212
   Decidable instances are at 1000). No second search and no new
   module-level state (the scope is a context record, `it-open`).
   by-contra does not open Classical (Batteries/Tactic/Init.lean:43-46),
   and by-decide never sees the scope (fault
   `tb2c-cases-scope-kept-open`). Twins, equal to pinned Lean node for
   node (`tests/front/tactics/batch-c/cases-classical.lf`): bc_and_local
   (`instDecidableAnd` of the local `d` and `propDecidable q`),
   bc_and_none, bc_or, bc_not_and, bc_atom (`propDecidable p`),
   bc_atom_local (the local, no axiom), bc_and_eq (`propDecidable p` and
   `instDecidableEqNat a b`); bc_dec, bc_tags and bc_classical unchanged.
   `p → q` (Lean: `forall_prop_decidable` with a subgoal under a binder)
   answers 93, not supported yet (`x-bc-imp.lf`). Only batch-c's goldens
   hold by-cases terms; they gain the new theorems and nothing else
   changes. Faults: 5 added, 4 re-targeted, all caught.
2. **Fixed in `3bfb8f15`.** `lfa-parse-closed ( char code -- c-addr u )`
   in author/words.fs; the ( comment, `note"` and reader.fs's string
   literal use it. Fault `sc-parse-closed-unchecked`.
3. **Fixed in `6ee3cc3a`.** `sy-local` is gone: a local is known by the
   value walked (`sy-local-val?`). Fault `sd-local-order-not-local`.
4. **Fixed in `3bfb8f15`.** 525 is unsupported, "a string literal that
   does not end on its line is not supported yet": LeanForth's own rule,
   not Lean's verdict; `u-string-line.lf` replaces `w-string-end.lf`.
5. **Fixed in `3bfb8f15`.** The cause was the runner's line look-ahead
   (`runner.fs`), which made a group word of each unknown token of a
   string literal's text; groups.fs's token limit (240 characters) gave
   error 62. The look-ahead skips the text of `s"` as it does a note's;
   `as_str_long` (300 characters) equals pinned Lean's term. Fault
   `sc-lookahead-string-token`.
6. **Fixed in `3bfb8f15`.** M9 is killed: `(rfl : _ + _ = _)` against
   `0 + 0 = 0` leaves `Add ?α` pending past the ascribed type, as Lean's
   `withSynthesize (postpone := .yes)` (BuiltinNotation.lean:430) does;
   with `.no` it is a stuck problem at the ascription. Fault
   `sc-ascription-type-not-postponed`.
7. **Fixed in `6ee3cc3a`.** `max-n 2/ 1+ constant lf-inst-local-tag`.
8. **Fixed in `3bfb8f15`.** `scripts/forth-metrics.py` reads the word
   after `[char]` (and after `char` and `lfa-natural!` outside a
   definition, the rest of the line after `lfa-naturals`) as text, with
   `tests/scripts/test_forth_metrics.py`; words.fs reserves `:` plainly,
   reader.fs's `lfa-natural! :` was already plain. The corrected count
   found two return-stack operations after `[char] \` in
   `src/present/name-text.fs` (12 against its entry of 10): `nt-shown`
   was rewritten without the return stack (now 8); no baseline changed.
9. **Fixed in `6ee3cc3a`.** `sy-same-locals?` answers at once when the
   entry's view is the current one.
10. **Fixed.** synth.fs's header documents `lf-synth-tried`'s cells
    (`6ee3cc3a`); `tests/front/synth-init.fs` prints a local's cell as
    `<local>` and the scoped one by name (this report's commit).

## Re-check of 2026-12-03

The independent re-check of the fixes (range `90ab4d7f..56abbd5b`), in full.

**RE-CHECK: statement-cd fixes**
**Range:** 90ab4d7f..56abbd5b (branch statement-cd3: 6ee3cc3a, 3bfb8f15, 13bd5991, 5e24c6d0, fdbb9ea4, 9377896e, 56abbd5b).
**Findings:** blocking 0, medium 2 (test gaps), low 4.

**Verdict: NOT BLOCKING.**
- 46 by-cases probes are accepted by both LeanForth and pinned Lean 4.35.0. In every one the type, the value (node for node) and the axiom list are equal.
- Every other probe fails closed in LeanForth (exit 2 or 4), so no accepted term or axiom list differs from Lean.
- The original finding 1 exists at main d9fcfe6a and is fixed by this branch:
  - Lean builds `by_cases h : p ↔ q` from the parts: `instDecidableIff (propDecidable p) (propDecidable q)`. Head does the same.
  - Main accepts `Classical.propDecidable (p ↔ q)` for the whole proposition. `p ∧ True` behaves the same way (main term dumped with `decide-dump`).
- No finding below changes an accepted term. Medium findings 1 and 2 are tests that prove they would catch it if one did.

Everything was read-only. I worked only in `.../rc-cd/`:
- trees `head` (56abbd5b), `base` (90ab4d7f), `main` (d9fcfe6a) and `mut` (fault copy, restored after every fault);
- probes in `rc-cd/probes/` (`run.py` is the earlier harness plus an axiom-list comparison through `Lean.collectAxioms`; `p1`–`p7`, `m7`, `m7b`, `s2/`, `str/`, `nt/`);
- the fault runner in `rc-cd/tools/` (`mut.py`, `faults1.json`, `faults2.json`).

Engines: Gforth 1.0.0 (`.tools/gforth/bin/gforth`) and the pinned Lean toolchain binary, every command under `ulimit -u 500`. At most 4 test jobs ran at once. No make targets and no elan proxies were used, and nothing outside rc-cd was written.

### Lean's rule, checked against the source

- **The macro:** `by_cases h : p` is `open Classical in refine if h : p then ?pos else ?neg` (Init/ByCases.lean:25-26).
- **The scoped instance:** `propDecidable` is `scoped instance (priority := low)` (Init/Classical.lean:81), and `low` is 100 (Init/Notation.lean:137).
- **Candidate order:** getInstances (SynthInstance.lean:202-241):
  - stably insertion-sorts getUnify's result by ascending priority;
  - drops erased instances;
  - appends the locals last.
  - The generator starts at `currInstanceIdx := instances.size` (:254) and walks down, so the highest priority is tried first, locals before globals, and propDecidable last among the globals.
  - LeanForth refuses a priority-100 tie (139), so where Lean puts the scoped instance among equals never matters.
- **Data:** in the decide slice all 212 Decidable instances (12 exported, 200 left out) are at priority 1000.
- **Other scoped instances:** Init has no other scoped instance in namespace Classical, and neither do Batteries or the Mathlib checkout (no `scoped[Classical]` either). Fixing the candidate by name is therefore exact there. The exporter records global instances only (`scripts/export_elab.lean:15`).
- **Cache:** evalOpen (BuiltinTactic.lean:205-213) runs pushScope, then elabOpenDecl (activateScoped), then the tactic, then popScope in `finally`. Each step calls `modifyEnv`, and MetaM's `modifyEnv` empties the whole `Meta.Cache`, synthInstance included (Meta/Basic.lean:615).
  - So Lean really clears the cache on entry, on exit and on a throw.
  - `SavedState.restore` does not restore the cache (:624-626), so after a failed `try` it stays empty. LeanForth's cache is not in the tactic state chain either, so the two match.
- **by_contra:** Batteries' `by_contra` (copied in `batch-c.lean:16-24`) does not open Classical, as the Resolution says.

### Findings

**M1. MEDIUM (test gap): nothing tests that p's elaboration runs inside the scope.**
- What the code does: the scope covers the whole tactic, p's elaboration included (`src/front/tactics/by-cases.fs:40`, `tbs-open` wraps `tbs-tac`). This is correct: twin `r_decide_in_p` is equal to Lean.
- Fault M15 moves `lf-with-classical` around `lf-decidable-instance` only. It survives `batch-c/test.fs` and `batch-c/check.py`.
- With M15, `q Decidable.decide Bool.true = by-cases: h` answers 125 ("failed to synthesize Decidable q"). Lean accepts `by_cases h : decide q = true` with `@decide q (Classical.propDecidable q)`.
- Fix:
  - add `r_decide_in_p` to `tests/front/tactics/batch-c/cases-classical.lf` and `batch-c.lean`;
  - add `w_ite` (`q 1 2 ite 1 = by-cases: h`) and `w_ite_after`, also equal to Lean;
  - add M15 to `faults.d/batch-c.toml`.

**M2. MEDIUM (test gap, fix 3): only a Π-local whose instance binder comes first is tested.**
- Where: `sy-local-val?` (`src/front/synth.fs:443`).
- Fault M10 (`: sy-local-val? ( val -- flag ) lf-meta-fvar? ;`, without `lf-meta-head`) survives `synth.fs`, `local-instances/test.fs` and `local-instances/check.py`.
- It is not equivalent: `sy-binder` applies `val` to each new metavariable, so from the second binder on `val` is an application.
- With M10 these two probes, both equal to Lean at head, become not supported (fail closed):
  - `d_pi_two` (`h : ∀ [i : Inhabited Nat] [j : BEq Nat], Add Nat`) becomes 139;
  - `s_pi_and` (`d : ∀ (q : Prop) [i : Decidable q], Decidable (q ∧ q)`, by_cases on `p ∧ p`; Lean: `d p (propDecidable p)`) becomes 93.
- Fix: add both as twins (local-instances and batch-c) and add M10 as a fault.

**L1. LOW (regression, fails closed): by-cases refuses every proposition in an environment without `Classical.propDecidable`.**
- Where: `synth.fs:694` `sy-classical-decl` calls `lf-must`.
- Reproduction: `a b ≤ by-cases: h` against `tests/front/s2-slice.ndjson`.
  - Head: exit 2, error 93, whose message ("a type inference … FE1c") is misleading.
  - Base and main: accepted with `Nat.decLe`, as Lean gives.
- No test runs by-cases outside the decide slice.
- Fix: no declaration means no scoped instance. Use `: sy-classical-decl ( -- d|0 ) s" Classical.propDecidable" lfa-intern lf-menv-find? 0= if 0 then ;` (0 means closed). Prefer finding it in the library rather than among the user's own declarations. Add the s2 probe as a test.

**L2. LOW (test gap): emptying the cache when the tactic throws is untested.**
- Fault M7 (on throw, restore the scope without emptying the cache) survives T1, T3 and T5. The unit test `open-throw` (`batch-c/test.fs:171-172`) searches nothing.
- It cannot be reached from LeanForth text today: every error I could raise inside the scope is "not supported" and ends the check (probes `m7_*`: 131, 99, 93).
- Fix:
```forth
: open-search-throw ( -- ) dec-ne found? drop thrown-full throw ;
T{ ' open-search-throw ' lf-with-classical catch nip dec-ne found? -> thrown-full false }T
```

**L3. LOW (test gap): the tie check passes even if it reads only the first value.**
- Fault M3 (`it-out slab-count 1 min ['] it-low-at? any?`, `instances.fs:457`) survives. The unit test's `OfNat Nat 0` (`tests/front/instances.fs:430`) has its priority-100 value first.
- Fix: add a case where a priority-100 value is not the first getUnify value (for example Add's candidates, where `instAddNat` is 1000 and `Lean.Grind.*.toAdd` is 100, if that is their order).

**L4. LOW (differs from Lean on input Lean accepts; also at main): names in p are not opened by `open Classical`.**
- Probe `t_em_open_name`:
  - LeanForth: `p em p em = by-cases: h` gives error 1 (exit 4).
  - Lean accepts `by_cases h : em p = em p`, resolving `em` to `Classical.em`.
- The reader resolves p's names before it meets `by-cases:`. With `Classical.em` written out (`t_em_explicit`) the term equals Lean's.
- Fix: say so in `docs/user/LANGUAGE_REFERENCE.md:1625` (write `Classical.X`), or answer not supported.

**Already present at base, fails closed, not counted** (Lean accepts all of these):
- `q_not_local` (`[d : Decidable p]`, `¬p`): 93, also at base and main;
- `s_pi_and_inst` / `s_pi_and_inst_local` (Π instance binder): 139, also at base;
- `q_exists`, `q_forall`, `q_imp_local`, `s_pred` (`[d : ∀ x, Decidable (P x)]`), `v_str_eq`, `v_list_eq`: 93;
- `v_int_le`, `x_beq_tyvar`, `x_beq_nat`: 119 (left-out instance).

### Probes, by-cases (LeanForth / Lean; "=" means type, value and axiom list equal node for node)

| Group | Equal to Lean | Other outcomes |
|---|---|---|
| Search order, p1 | True, False, `p ↔ q`, `¬p`, `¬¬p`, `a ≠ b`, `a < b`, a local of the whole `p ∧ q` (the local, no axiom), `p ∨ q` with only q local, `a = b` over α without a local (propDecidable), `a = b` over α with a local DecidableEq (the local), `Nonempty Nat ∧ a ≤ b`, `p = q` on Props, `b = true` on Bool, `p ∧ True`, `2 ≤ 3` and `0 = 0` (numerals defaulted, `Nat.decLe` / `instDecidableEqNat`, no axiom), `p ↔ a = a`, `p ∨ (q ∧ r)` with q local | 93: `¬p` with a local, ∃, ∀, `p → q` with locals |
| Scope and cache, p2 | infer_instance inside `try` in both branches (fails, as in Lean), a failed search before by_cases (plain, and `p ∧ q` with a local), nested by_cases (p then q; p then p again), `decide q` inside p, `decide q` after (fails), `decide q` before (fails) then inside, `first` with a failing alternative then a passing one, `first … \| skip` then infer_instance | `decide` in a branch: both refuse with the same message (251) |
| Π-locals, p3 | `s_pi_and`, `s_pi_atom` (`∀ q, Decidable q`), `s_pi_wrong_shape`, two locals (the newest wins) | 139 (also at base): `s_pi_and_inst`, `s_pi_and_inst_local`; 93: `s_pred`, `s_pred_and` |
| intro and have, p4 | `intro p d` (instance binder and explicit binder), `have d : Decidable p := …` then by_cases on p and on `p ∧ q` (Lean uses d), explicit `Classical.em` | finding L4 |
| Relations, p5 | `≥`, `>`, `b = true ∧ p`, `a + b ≤ b`, `Nonempty Nat ∨ True`, `p ≠ q` on Props | 93: strings, lists; 119: Int; `dvd` not in the slice |
| ite, hole, BEq, p6/p7 | `ite` in p, `ite` with a local, `ite` after (fails) | hole: LeanForth 93, Lean "stuck"; BEq: 119 |
| s2 slice | | `a b ≤`: head 93, base and main accepted (finding L1) |

- Also re-run: the first review's slice D probes `d1 d2 d3 d5 d7 d8 d9 d10` (38 theorems) on head. Results are identical to that review's (finding 3's change keeps Lean's synthesis order).

### Planted faults (my own, in rc-cd/mut)

| Fault | Result |
|---|---|
| M1 `it-prio-low` 1000 (ties everything) | killed (`instances.fs`) |
| M2 scoped priority 999 | killed (`instances.fs`) |
| M3 tie check reads only the first value | **SURVIVED** (finding L3) |
| M4 scope left open, cache emptied | killed (`batch-c/test.fs`) |
| M5 cache not emptied on entry | killed (`batch-c/test.fs`) |
| M6 cache not emptied on exit | killed (`batch-c/test.fs`) |
| M7 cache not emptied on throw | **SURVIVED** (finding L2) |
| M8 scoped instance appended after the locals | killed (`instances.fs`) |
| M9 `sy-order` uses the data's order for the scoped instance | killed (`batch-c/test.fs`) |
| M10 `sy-local-val?` without `lf-meta-head` | **SURVIVED** the tests; killed by my twins `d_pi_two` and `s_pi_and` (finding M2) |
| M11 `sy-same-locals?` always true | killed (`synth.fs`) |
| M12 fast path inverted | killed (`synth.fs`) |
| M13 scoped instance also offered to Add | killed (`instances.fs`) |
| M14 scope left open after a throw | killed (`batch-c/test.fs`) |
| M15 scope only around the search | **SURVIVED** the tests; killed by my twin `r_decide_in_p` (finding M1) |
| M16 `lfa-parse-closed` checks for `"` whatever the char | killed (`tests/author/author.fs`) |
| M17 `lfa-rest-has?` does not restore `>IN` | killed (`author.fs`) |
| M18 ascribed type with postpone `.no` (first review's M9) | killed (`ascription/test.fs`) |

### The other fixes (item 4)

- **2:** `lfa-parse-closed` (`words.fs:24-25`) serves the ( comment, `note"` and `s"`. Its stack effect is correct and M16 and M17 are killed. Unterminated ( comment gives 42; a string over a line end gives 525.
- **3:** see above (correct; test gap M2).
- **4:** 525 is now not supported (exit 2) with LeanForth's own message (probe `u5`). The docs agree.
- **5:** the look-ahead change is correct.
  - A 300-character `s"` text is accepted, `(` inside the text is fine, and `s"` inside a ( comment or after `\` is fine.
  - `abs"` gives error 1; it is not a string opener.
  - A `note"` text ends at the first `"` in both the look-ahead and the real reader.
  - The look-ahead and the reader cannot disagree for lower-case `s"`.
  - Upper-case `S"` is no LeanForth word (error 1). Because `lfa-token=` is case-sensitive, a long `S"` text still reports 62 before that 1. That is trivial and fails closed.
- **6:** `elab-binders.fs:283`'s postponement is now pinned (M18 killed).
- **7:** `max-n 2/ 1+` is 2^(n-2) for any cell width. `lf-inst-classical` is the tag minus 1, below every local's cell and above every instance index.
- **8:** `tests/scripts/test_forth_metrics.py` passes (7 tests). `git diff 90ab4d7f 56abbd5b -- tests/forth-quality-baseline.json 'tests/duplicates-baseline*'` is empty, so no baseline was raised.
  - Within the entries: synth.fs return-stack operations 32→34 (≤35), instances.fs shuffles 9→10 (≤15), name-text.fs 12→8.
  - Tokenizer edge: `postpone ;` resets its "inside a definition" flag. That affects only the three `postpone ;` sites, and none of them has a `char` or `lfa-natural!` after it.
- **9:** the fast path keeps the key's meaning (the same view holds the same local instances); M11 and M12 are killed. `nt-shown`/`nt-put-char` is behaviour-preserving: `nt-text` gives byte-identical output at head and base for 17 names (backslash, `»`, `«q»`, dots, π, control characters, invalid and truncated UTF-8, zero-width space, emoji, empty).
- **10:** documented.

### Trust and state (item 5)

- `git diff 90ab4d7f 56abbd5b -- src/kernel src/core src/import` is empty.
- **New mutable state:** only `it-open`, a `context-record:` in instances.fs. Only `lf-with-classical` writes it, during one by-cases run, and restores it however the run ends.
- **New load-time constants:** `lf-inst-classical`, `it-prio-low`, and the changed `lf-inst-local-tag`. No new VARIABLE, VALUE or CREATE.
- The scoped candidate is not checked against the data (`sy-own?`); the kernel checks the finished term, and its axioms are reported.

### Reuse

- `scripts/check-duplicates.py`: 184 baseline groups, none new or grown. `--new-words --base 90ab4d7f --head 56abbd5b`: no new small copies. `scripts/check-lib-callers.py`: OK.
- Grep by shape:
  - The `x@ >r x! catch r> x! throw` binder pattern appears 8 times in src (`lf-with-view`, `lf-meta-with`, `in-base`, the term printer). Each is a one-liner with its own setter, and no library word does this generically. `lf-with-classical` follows the `lf-with-*` pattern and must also empty the cache, so it is not a copy.
  - `lfa-rest-has?` has no other copy.
  - `it-low-tie?` reuses `any?`, and the sort reuses `lib/sort.fs`.
- I did not read FORTH_LIBRARY.md in full; I searched by name and shape instead.

### Forth style

- `forth-metrics.py --words 10` on the 8 changed src files: 624 words, 70% of 1–2 lines, 29% of 3–5, none longer.
  - 71 globals, all load-time defining words (65 lfa-word tables in words.fs, 5 CREATE, 1 name-table); 5 context records.
  - 31 deep shuffles, 94 return-stack operations, 1 line over 90 characters (words.fs, already there).
- New words are 1–3 lines with correct stack comments.
- Cell kinds (instance, left-out, local, classical) are now tested in `sy-own?`, `sy-inst-val` and `lf-inst-priority`, each with 2–3 guarded exits. That is acceptable; a `lf-inst-kind` table would be the next step if a fifth kind appears. No style finding.

### Not checked

- gforth-fast and Gforth 0.7.3; `make test`, `make check`, `make cover-changed`, `scripts/pre-tier.sh` (the implementer's runs were not repeated). The unit tests T1–T4 and `batch-c/check.py` pass on head in my own runs.
- The implementer's own faults (not re-run).
- A data instance actually at priority 100 for Decidable (none exists; unit test only).
- by-cases under `<;>`.
- Mathlib-scale environments, parallel and 32-bit hosts.

This AI review does not replace the project's required human review.

### Resolution (branch statement-cd4, 2026-12-03)

All six findings are closed in `e2a6e9c7`. The tests and the Lean twins are in
that commit too, and so are the five new faults; each fault is caught.

- **M1. Fixed in `e2a6e9c7`.** Three twins were added to
  `tests/front/tactics/batch-c/cases-classical.lf` and `batch-c.lean`:
  `r_decide_in_p`, `w_ite` and `w_ite_after`. The golden was regenerated
  from pinned Lean with `check.py --lean --write-golden`: 8 lines added,
  none changed. Each twin's type and value equal Lean's, and the axioms are
  `propext`, `Classical.choice` and `Quot.sound`. Fault
  `tb2c-cases-scope-search-only` is the reviewer's M15 and is caught by
  `batch-c/check.py`.
- **M2. Fixed in `e2a6e9c7`.** `d_pi_two` was added to
  `local-instances/li-statement.lf` and `local-instances.lean`, and
  `s_pi_and` to batch-c. Both goldens were regenerated from pinned Lean,
  with lines added only. Fault `sd-local-val-no-head`
  (`faults.d/local-instances-d.toml`) is the reviewer's M10 and is caught
  by `local-instances/check.py`.
- **L1. Fixed in `e2a6e9c7`.**
  - Change: `sy-classical-decl` (`src/front/synth.fs`) now answers
    `d|0`, and 0 means the scope stays closed. It takes the declaration
    only from the library (`d` below `lf-libdec-count`), so a user's own
    declaration named `Classical.propDecidable` is no scoped instance.
  - Test: `batch-c/test.fs` now ends over the S2 slice. There
    `lf-with-classical` opens nothing, and `a b ≤ by-cases: h` is accepted
    with `Nat.decLe` again.
  - Fault: `tb2c-cases-no-classical-refused` puts back the refusing word,
    and the test catches it.
  - Not tested: a user's own declaration of that name. No test declares
    one.
- **L2. Fixed in `e2a6e9c7`.** The reviewer's `open-search-throw` test was
  added to `batch-c/test.fs`. Fault `tb2c-cases-throw-cache-kept` is the
  reviewer's M7 and is caught.
- **L3. Fixed in `e2a6e9c7`.** In the whnf slice, getUnify gives Add Nat's
  values in the order -1 (100), -2 (100), 0 (1000), and OfNat Nat 0's in
  the order -418 (100), -419 (300), 17 (1000). Neither has a priority-100
  value after the first, so the test builds the case itself:
  `tests/front/instances.fs` refills `it-out` with the instance 0 (1000)
  first and -1 (100) second, and checks that the tie is still seen. Fault
  `tb2c-cases-tie-first-only` is the reviewer's M3 and is caught.
- **L4. Documented in `e2a6e9c7`.** `docs/user/LANGUAGE_REFERENCE.md`'s
  by-cases entry now says that `open Classical` covers only the instance
  search, not the names in p: write `Classical.em`, not `em`. It also says
  that a library without `Classical.propDecidable` opens no scoped
  instance.
