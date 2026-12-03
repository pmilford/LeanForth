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
