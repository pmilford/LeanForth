# Forth review: simp family slice 3 (2026-12-05)

The independent forth-reviewer's report on branch `simp-family-3c` (plan 9.4.8z19, slice 3), in full; its scratch paths are described in words (machine-local, not in the repository) and its worktree paths shortened to paths in the repository. The fixes are under [Resolution](#resolution), on branch `simp-family-3d`.

## The review

**Range reviewed:** `2e63067f..3bf98881`. This is branch simp-family-3c: 17 commits, head 3bf98881, tree fc737b17. I reviewed it in a read-only worktree of its own. All my probes and faults ran in scratch copies outside the repository.

**Findings by severity:** Blocking 1, Major 1, Minor 3, Low 9 (14 in all; style findings S1-S5 are included in these counts).

**Verdict: may merge after fixes.**
- Finding 1 must be fixed before the merge, or cite a plan row with a named slice.
- Finding 2 must be fixed before the merge.
- The Minor findings can be fixed in the branch or recorded as plan tasks.

**No difference from Lean was found:**
- In 52 probes run against pinned Lean 4.35.0, LeanForth never accepted something Lean refuses.
- All 30 accepted probes produce Lean's term, node for node, with the same helper names and numbers.
- Every refusal is either Lean's own error or "unsupported" (99/73), which fails closed.

Nothing in `src/kernel`, `src/core` or `src/import` changed, so the kernel's owner gate is not triggered. This AI review does not replace the human review gates of AGENTS.md.

### Findings (actionable, most severe first)

#### 1. Blocking (reuse, library-first rule): the new `cells-each` leaves its exact copies in src/

`cells-each` (src/lib/bounds.fs:98-99) replaced only eqns.fs's `eqs-each`. Its profile (docs/development/FORTH_LIBRARY.md:1397-1420) names eqns.fs as the only caller. AGENTS.md requires every existing copy in src/ to be replaced in the same branch. These hand loops are the same fold, for n >= 0:
- `src/front/app-builder.fs:153` `abl-fold ( f addr n -- e ) 0 ?do dup i cells + @ >r swap r> lf-mk-app swap loop drop ;`. This is exactly `['] lf-mk-app cells-each`. The file is in this range and already requires lib/bounds.fs.
- `src/front/elab-data.fs:608-609` `ed-key-hash`: `ed-key-cells bounds ?do i @ hash-step 1 cells +loop`
- `src/lib/memo.fs:112-113` `memo-hash`: `0 swap memo-kcells @ 0 ?do over i cells + @ memo-mix loop nip`
- `src/author/export.fs:308-310` `lfx-params`: `0 ?do dup i cells + @ lfx-u loop drop`
- `src/import/snapshot-tier.fs:157-158` `tier-sections-free`: `0 ?do dup tf-blocks i cells + @ free drop loop`
- `src/front/app-builder.fs:333` `abm-synths` is a candidate only: it re-reads `abm abm-insts` on each pass, so replace it only if `abm-synth` cannot move that array.

To find them: `grep -rn "0 ?do .*i cells + @\|bounds ?do i @" src`.

Suggested replacements:
```forth
: abl-fold ( f addr n -- e ) ['] lf-mk-app cells-each ;
: ed-key-types@ ( key -- addr n ) dup ed-key-types @ swap ed-key-types# @ ;
: ed-key-cells ( key -- addr u ) ed-key-types@ cells ;
: ed-key-hash ( key -- h ) dup ed-key-kind @ hash-fmix swap ed-key-types@ ['] hash-step cells-each ;
: memo-hash ( key memo -- h ) memo-kcells @ 0 -rot ['] memo-mix cells-each ;
\ lfx-params: ... dup lf-fdecl-universe swap lf-fdecl-universes @ ['] lfx-u cells-each lfx-w jw-close-array ;
: tf-block-free ( a -- ) free drop ;
: tier-sections-free ( tf -- ) dup dup tf-blocks swap tf-owned @ ['] tf-block-free cells-each 0 swap tf-owned ! ;
```
Then update the profile's callers and measured sizes.

#### 2. Major (tests): simpa's check for open metavariables in e is not told from its mutants

simpa must refuse a `using e` term that leaves a metavariable open (Lean's logUnassignedAndAbort). Two planted faults on this check survive simpa/test.fs and simpa/check.py:
- **`rv-simpa-unassigned-not-logged`:** in `tsa-close` (src/front/tactics/simpa.fs:133-134), the phrase `swap lf-fresh-mvars lf-tac-log-unassigned` is replaced by `2drop`.
- **`rv-simpa-count-after-elab`:** `tsa-elab` (simpa.fs:100-101) reads `lf-mvar-count` after the elaboration instead of before it.

Reproduction is probe p68, `' And.left _ $ by-simpa-using` with h : p ∧ True and goal p:
- At the head, LeanForth answers error 95 at `by-simpa-using`: "don't know how to synthesize: the term leaves a metavariable it made unassigned".
- Lean answers "don't know how to synthesize implicit argument `b`" (exit 1).
- With either fault, LeanForth answers error 74 at `end` ("elaboration incomplete").

It still fails closed, but Lean's error and where it is reported are lost, and nothing pins these words.

Fix:
- Add p68 as a wrong twin (`w-hole.lf` with its twin in simpa-wrong.lean), with check.py expecting 95 at `by-simpa-using`.
- Add both faults to `tests/mutants/faults.d/simp-family-3c.toml`. Their old/new texts are in my fault list.

#### 3. Minor (tests, state class): nothing tests that simp's default set is emptied after by-simp or by-simpa

The fault `rv-default-guard-set-kept` drops `lf-simp-set-new` from `lf-simp-default-guard` (src/front/simp/default-set.fs:98-99). It survives all of these:
- the unit tests of simpa, simp-1, simp-2, simp-3, simp-4, simp-5, simp-unfold, simp-procs, simp-disch and simp-rw;
- tests/front/test_simp_data.py.

So the headers' claim "simp's set is emptied after each run" (simpa.fs:62-63, tactics/simp.fs) is untested. The gap already existed for by-simp and is now shared by simpa.

Fix:
- Use simp-rw/test.fs:76-80's `emptied` check for `by-simpa`, `by-simpa-using` and `by-simp`, once accepted and once refused (a 517 and a 500).
- Add the fault.

#### 4. Minor (an unknown name LeanForth refuses where Lean accepts; docs)

Probe p01 is `' foo by-simpa-using` with `foo` unknown, on goal `a = a`, which simp closes alone.
- LeanForth answers error 1 at read (exit 4).
- Lean accepts: evalSimpaCore never elaborates e once simpGoal closes the target.

This fails closed, because LeanForth's reader resolves names before any tactic runs. But D.15 (docs/user/LANGUAGE_REFERENCE.md:3960) says "(then `e` is never elaborated, as in Lean)".

Fix: say that e's names must still be known to the reader (error 1) where Lean accepts any identifier. List it with D.15's differences.

#### 5. Minor (test harness): simp-disch/test.fs never exits on its own

tests/front/tactics/simp-disch/test.fs:140 ends without `bye`; simpa/test.fs and simp-rw/test.fs both end with it. The Makefile (:1289-1290) runs `$(GFORTH) tests/front/tactics/simp-disch/test.fs`. When stdin is open, Gforth stops at its prompt after the tests.

I saw this in this review: under an agent shell whose stdin is a socket, the process sat at 0.5% CPU for 8 minutes until I killed it. With `</dev/null` it ends in 3 s.

Fix: add `bye` as the last line.

#### 6. Low (tests): the lctxInitIndices bound in `dis-assumed` cannot be tested today

`dis-assumed` (discharge.fs:84-86) searches only the locals that existed when the simp run began. My fault `rv-disch-lctx-bound-ignored` makes it search every local; it survives. As far as I can tell no test can catch it today:
- A local opened by a binder visit whose type could fit an equation-theorem hypothesis (a pi ending in False) is refused earlier, by `sm-dsimp` (simp/main.fs:309, called from `sm-bind` at :365).
- With a `¬ (y = y)` domain, `lf-defeq!` refuses first (meta-tactic/assumption.fs:57).
- My scratch unit probe (a Forth file outside the repository) reaches neither.
- The implementer's fault `simp-disch-lctx-init-zero` covers the other direction.

Fix: record the fault as known-equivalent with this reason. Add the unit test when simp's dsimp accepts a proposition-pi domain.

#### 7. Low (docs): an example in D.12 points to the wrong theorem

LANGUAGE_REFERENCE.md:3653-3654 says "With `' Nat.le_add_right` instead of `' h`, the nested simp proves `a ≤ a + c`". It reads as a variant of d_hyp (a - b + b = a), where that rule proves nothing. It is d_nested's example (a + c - a + a = a + c). Name d_nested and its statement.

#### 8. Low (messages): error text prints some types differently from Lean

The error codes agree; only the printed types differ:
- p13 (error 517): LeanForth prints h's type as `∀ (a : True), q`; Lean prints `True → q`.
- p28 (error 89): LeanForth prints `Nat → True`; Lean prints `∀ (n : Nat), True`.
- p54 (error 517): LeanForth prints the target as `@id Prop p`; Lean prints `id p`. This is the opposite of what D.15 (:3969-3971) describes.

D.15 lists Lean's `@` and `⟨..⟩` printing differences but none of these. Fix: add them to the list, or plan a fix to the printer's arrow-or-∀ choice and to the "expose differences" choice in `lf-has-type-after-term.`.

#### 9. Low (tests): twins worth adding from probes that already pass

- simp_rw `at[ * ]`: D.16 (:4061) says it has no twin of its own; probe p47 is equal node for node and can be that twin.
- `by-try` rollback: no suite test runs simpa or simp_rw under `by-try`. Probes p70, p71, p72, p75 and p76 (one and two goals) all match Lean.

### Probes (LeanForth vs pinned Lean 4.35.0)

How they were run:
- LeanForth: `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson pNN.lf` on Gforth 1.0.0.
- Terms: dumped by `tests/front/elab-dump.fs simp-dump` and compared line for line with pinned Lean's dump of the twin `pNN.lean`.
- Files: in my scratch folder outside the repository (each probe a .lf file and its .lean twin, with their outputs and a summary table).

| Probe | Lean source (short) | LeanForth | Lean | Terms |
|---|---|---|---|---|
| p02 | two `this`, `simpa` (newest used) | accepted | accepted | equal |
| p04 / p05 | `simpa using h` (h : p; h : False) | accepted | accepted | equal |
| p06 | `simpa using And.left h` (a term that is not a local) | accepted | accepted | equal |
| p08 | `simpa only [hq, h]`, h : q → p (discharger) | accepted | accepted | equal |
| p10 | `simpa only [hq, and_true] using h` | accepted | accepted | equal |
| p14 | `simpa only [*] using h` | accepted | accepted | equal |
| p69 | `this` with a dependent hypothesis | accepted | accepted | equal |
| p70 / p76 | `try simpa using h` (mismatch rolled back; 1 and 2 goals) | accepted | accepted | equal |
| p77 | `a = a` by `simpa using Eq.refl _` (simp closes alone) | accepted | accepted | equal |
| p21, p22 | two conditions; `if_pos` with an instance | accepted | accepted | equal |
| p23 | dischargeRfl under a ∀ telescope | accepted | accepted | equal |
| p30, p31 | `Nat.sub_add_cancel` + `Nat.le_refl`; helper numbering with an unused rule | accepted | accepted | equal |
| p73, p74 | discharge cache preserved, both orders | accepted | accepted | equal |
| p40, p41, p42, p43 | simp_rw at two hypotheses; at h ⊢; h at itself; `←` at h | accepted | accepted | equal |
| p44, p45, p46 | simp_rw plain step tidies `a = a`; one helper; two helpers | accepted | accepted | equal |
| p47, p49, p51 | simp_rw `at *`; h becomes False and closes; `simp_rw []` | accepted | accepted | equal |
| p72, p75 | `try simp_rw` that fails (1 and 2 goals) | accepted | accepted | equal |
| p03 | only the older `this` fits | 381 | assumption failed | both refuse |
| p60 | inaccessible `this` | 381 | assumption failed | both refuse |
| p12 | `simpa using foo`, target not closed | 1 | Unknown identifier | both refuse |
| p13, p54, p62, p78 | type mismatch after simp (rules in h; `id p`; `[-and_true]`; `Or.inl hp`) | 517 | 517 text | both refuse (finding 8) |
| p67 | `simpa using ?_` | 461 | synthesize placeholder | both refuse |
| p68 | `simpa using And.left _` | 95 at the tactic | synthesize implicit argument | both refuse (finding 2) |
| p71 | `try simpa only [and_true]` closes; next tactic | 90 | No goals | both refuse |
| p20, p24 | condition unprovable; rfl with an escaping variable | 500 | no progress | both refuse |
| p28 | `∀ n, n - n + n = n` | 89 | unsolved goals | both refuse (text: finding 8) |
| p50 | rule after the goal closed (simp_rw) | 90 | No goals | both refuse |
| p61 | simp_rw `at nosuch` | 455 | Unknown identifier | both refuse |
| p65 | proof binder used in a ∀ body (lctx bound) | 3 (statement syntax) | no progress | both refuse |
| p07 | `simpa using h`, h with an optParam binder | 73 (statement) | accepted | unsupported |
| p09 | h : ∀ {n}, ... (implicit binder) | 99 (documented) | 517 | unsupported |
| p25 | higher-order rfl condition `∀ n, ?g n = n + ?a` | 99 (nested simp: simp/congr.fs:161-163, a metavariable head; covered by D.12's "nested simp reaches a step not ported") | accepted | unsupported |
| p48 | simp_rw with a term rule | 99 (documented) | accepted | unsupported |
| p63 | `simpa using h` needing a Nat simproc | 99 (documented) | accepted | unsupported |
| p01 | `simpa using foo`, target closed by simp alone | 1 at read | accepted | refuses (finding 4) |

Totals: 52 probes. 30 accepted with equal terms; 16 refused by both; 5 unsupported in LeanForth where Lean accepts or errs; 1 refused at read where Lean accepts. No acceptance where Lean fails, and no term or helper that differs.

### Planted faults

16 faults ran through `scripts/mutants.py` (`--root` the worktree, `--tmpdir` a scratch folder, `--jobs 2`, `--timeout 600`), from a fault list and with a log kept in my scratch folder outside the repository. I ran 4 more, plus follow-ups, in two scratch copies of the source, which I put back to the head's src afterwards.

| Fault | Word (file) | Result |
|---|---|---|
| rv-disch-lctx-bound-ignored | dis-assumed (discharge.fs) | survived: equivalent today (finding 6) |
| rv-disch-try-no-assign | dis-try | caught (simp-disch/test.fs) |
| rv-disch-eqn-falls-through | dis-default | caught |
| rv-disch-true-of-e | dis-of-true | caught |
| rv-disch-rfl-level-zero | dis-rfl-of | caught (check.py) |
| rv-simpa-unassigned-not-logged | tsa-close (simpa.fs) | **survived** (finding 2; p68 tells it apart) |
| rv-simpa-count-after-elab | tsa-elab | **survived** (finding 2; p68 tells it apart) |
| rv-simpa-fits-default | tsa-fits? (default transparency) | caught (simpa/test.fs) |
| rv-note-occurs-always-true | lf-occurs-check (note.fs) | caught (simpa/test.fs) |
| rv-note-intro-unnamed | mnt-intro1 | caught (simpa/test.fs) |
| rv-srw-plain-no-builtins | srw-plain (simp-rw.fs) | caught (simp-rw test.fs and check.py) |
| rv-simp-rule-symm-lost | lf-simp-rule (args.fs) | caught (simp-rw/test.fs) |
| rv-infer-above-all | if-above (infer.fs) | caught (tests/front/infer.fs) |
| rv-infer-pi-last-no-pop | if-pi-last | caught |
| rv-cells-each-negative | cells-each (bounds.fs) | caught (tests/lib/lib.fs) |
| rv-frame-at-max-off-by-one | frame-at-max? (frame.fs) | caught (tests/lib/lib.fs) |
| rv-args-from-no-min | lf-tac-args-from (tactic-core.fs) | caught, by timeout (the past-the-end test loops) |
| rv-tac-args-each-from-one | lf-tac-args-each | caught |
| rv-rename-assigned-goal | gl-rename (goals.fs) | survives simpa/test.fs; caught by tests/front/goals.fs |
| rv-default-guard-set-kept | lf-simp-default-guard | **survived** 11 test files (finding 3) |

Score: 20 faults; 16 caught; 4 survived (2 are finding 2, 1 is finding 3, 1 is equivalent today).

### Forth style section

**Metrics.** `python3 scripts/forth-metrics.py --words 10` on the 32 changed src files gives:
- 2161 words: 78% of 1-2 lines, 21% of 3-5 lines, none longer;
- no word without a stack comment;
- 10 globals, all `lf-tactic:` registrations;
- 30 context members; 124 constants; 0 locals;
- 114 deep shuffles; 341 return-stack operations;
- 2 lines over 90 characters, both already there (frame.fs:259 and 274).

The new files:

| File | Words | Short (1-2 lines) | Deep shuffles | Return-stack ops |
|---|---|---|---|---|
| discharge.fs | 24 | 75% | 2 | 4 |
| simpa.fs | 34 | 76% | 5 | 0 |
| simp-rw.fs | 10 | 100% | 1 | 2 |
| note.fs | 4 | 100% | 0 | 0 |

`check-forth-quality.py` says the ratchet holds. It warns of 11 unlogged commits, which is expected until this review is logged.

**Baseline raises:**
- **infer.fs shuffles 2→3:** justified. It is the `-rot` in `if-dom-over` (infer.fs:319), forced by `ok-apply3`'s argument order; the alternatives cost the same.
- **tactic-core.fs shuffles 2→3:** not justified (S1).
- **bounds.fs return stack 12→14 with decimal.fs 8→6:** justified; `cell-with` moved, net zero.
- **New simpa.fs and simp-rw.fs entries:** justified. They are within the new-file allowance (0.15 shuffles and 0.5 return-stack operations per word); only the registration globals need listing.
- **small-copies-allowed.txt:** both excuses are justified. `et-unknown?` is Lean's `isUnknown`, a different function that happens to share the body today; `tsa-using?` is simpa's own flag bit.
- **duplicates-baseline.json:** unchanged.

**Style findings:**
- **S1 (Low): `lf-tac-args-from` uses PICK** (src/front/tactic-core.fs:307-308, `2 pick`). The `>r`/`r>` pair stays outside the loop:
  ```forth
  : lf-tac-args-from ( i k0 xt -- )
    swap >r over lf-tac-args# r> over min ?do 2dup i swap execute loop 2drop ;
  ```
- **S2 (Low): words taking more than about three stack items** (simpa.fs:128-134): `tsa-mismatch` takes five, `tsa-close` four.
  ```forth
  : tsa-mismatch ( e hType gType -- )
    3 ['] lf-has-type-after-term. lf-tac-detail-n lfa-e-simpa-mismatch lf-tac-stop ;
  : tsa-check ( e g3 h -- e g3 h )
    tsa-types 2dup tsa-fits? if 2drop exit then 2>r 2drop 2r> swap tsa-mismatch ;
  : tsa-log ( saved e -- ) swap lf-fresh-mvars lf-tac-log-unassigned ;
  : tsa-close ( saved e g3 h -- ) tsa-check 2swap tsa-log lf-goal-checked-assign ;
  ```
  The other words with four inputs are acceptable: `gl-rename`/`gl-renamed` (one input is an xt), `lf-goal-simp-with` (a flag), `dis-mpr` (mirrors mkApp4).
- **S3 (Low): `tsa-using`'s shuffle chain** (simpa.fs:136-138). Name Lean's gCopy-plus-note step:
  ```forth
  : tsa-noted-copy ( g e -- h g' ) swap tsa-copy swap tsa-noted ;
  : tsa-using ( g node -- )
    tsa-elab -rot tsa-occurs tuck tsa-noted-copy tsa-simp-local
    ?dup if tsa-closed else 2drop then ;
  ```
- **S4 (Low): layering** (simp/default-set.fs:46-47). Simp's data layer now requires `author/errors.fs` and `tactic-run.fs` only for `lf-simp-default-guard` and error 504, which moved there from tactics/simp.fs. Put that guard and the 504 code beside `lf-simp-only-guard` in simp/args.fs, which already faces the tactics, or in a small simp/guards.fs that both tactic files require.
- **S5 (Low): a magic `-1`** (simpa.fs:123, `-1 0 lf-binder-kind-at`). The `-1` is telescope.fs's "no declaration" (telescope.fs:77). Name it, for example `: lf-pi-kind ( pi -- kind true | false ) -1 0 lf-binder-kind-at ;` in telescope.fs.

Otherwise clean: no new VARIABLE used as a register, no emulated locals, no raw field offsets (fields and `begin-structure` throughout), no IF chain that needs CASE, no new per-module status codes, and every word has a stack comment.

### Reuse (step 3a: what was searched)

- **Library inventory:** docs/development/FORTH_LIBRARY.md (cells-each, cell-with, frame limits, find-last-index, sort) and the "each" words of the generated index: run-each, ok-each, ok-each-of, listed-each, name-table-each, sec-each, columns-each.
- **Greps of all src/ by name and by shape:**
  - `cells bounds ?do`, `cell +loop`, `0 ?do .. i cells + @`: found finding 1;
  - `begin dup lf-term-pi? while`: only telescope.fs and discharge.fs's walk; meta-spine.fs:146 counts binders, a different job;
  - `lf-meta-head lf-mvar?`: only `et-unknown?`, excused;
  - `catch lf-simp-set-new throw`: now the shared `lf-simp-only-guard`;
  - `tso-builtin`: now `lf-simp-only-set`, no other copy;
  - forallTelescope; the rename words (they reuse `lv-change`); assumption's `find-last-index` (reused).
- **note.fs** reuses `lf-goal-assert`, `lf-goal-intro-names` and `lf-mvar-occurs?`, and has simpa as its caller.
- **`scripts/check-duplicates.py`:** "182 baseline groups, each with a reason, none new or grown". With `--new-words --base 2e63067f --head 3bf98881`: "new small copies: none (4 excused)".
- **`scripts/check-lib-callers.py`:** ok.
- **Branches in flight:** none named, none compared.

### Re-entrancy (step 4a)

There is no new module-level mutable state. The new state is all per context:
- `dis-depth`, a context record (discharge.fs:64), set and restored by `cell-with`, also when a throw passes through;
- `dis-xs`, a context slab (:65), emptied at each dischargeRfl;
- `sm-lctx0`, a field of the `sm` context record, written by `sm-ready` at each run's start;
- `frame-max`, a field in each context's frames record, set by the `context-setup` hooks at simp/main.fs:137 and transform.fs:80. Standalone `frames:` records get `max-n` at load.

Written only at load:
- six `lf-tactic:` registrations in simpa.fs and one in simp-rw.fs;
- `lfa-code:` 517 (simpa.fs:71) and 504 (default-set.fs);
- the defers `if-lam-head` and `lf-simp-discharge`, each set by `is` at load.

### Coverage classes (TEST_COVERAGE_REVIEW.md) for the changed words

- **discharge.fs:** outcomes (depth 1/2/3, rfl, newest local, none leading to 99, unfold); stack effects; resources (heap sweep); state (depth after a throw); Lean twins (8 plus 4 wrong). Gap: finding 6.
- **simpa.fs:** outcomes (13 twins, 7 wrong twins); malformed input (453, no term); stack effects; resources (heap sweeps). Gaps: open metavariables in e (finding 2); state (set emptied, finding 3; by-try).
- **simp-rw.fs:** outcomes; malformed input (83, 86, 455); stack effects; resources; state (set emptied); Lean twins. Gaps: an `at[ * ]` twin and by-try (finding 9).
- **note.fs, infer.fs's lambda head, cells-each, cell-with, frame-limit!/frame-admit-max, lf-tac-args-from/each, lf-goal-rename-fresh:** tested; my faults are caught.
- **lf-has-type-after-term.:** tested in tactic-lib.fs.

### Other checks of the brief

- **Fail-closed:** every refusal seen is Lean's error code or 99/73. The 3a simproc guard (simp/args.fs `sar-simproc?`, which decides by type where Lean asks its registry) answers 99 in both of Lean's cases, so it fails closed. It is documented in D.10's list and in args.fs's header, with the test u-erase-simproc.lf.
- **Docs:** the D.12, D.15 and D.16 console commands run as written. All theorems are accepted: disch.lf 8 including d_nested's helper, simpa.lf 13, simp-rw.lf 6. The golden terms match the examples' prose (sa_and_true is `Eq.mp (and_true p) h`). The diff never says "LeanForth proved".
- **Kernel:** `lf-meta-mvar-headed?` replaced copies in src/front/defeq.fs, nat-offset.fs and a front-end word. The bodies are identical; that is front-end code, not src/kernel. No kernel, core or import file changed, so there is no owner gate.

### What I did not check

- I did not repeat the suites (make test/check/tier or cover-changed: the tier passed on 3bf98881), gforth-fast, Gforth 0.7.3 or a 32-bit host.
- I did not re-run the Init harness counts (240 of 666 / 196, 0 different) or `make reference-eqn-moves`.
- I did not check Mathlib's real `simp_rw`. The twins copy its two definitions; I used the same copy, so my simp_rw probes inherit the header's single check against pinned Mathlib on 2026-12-04, which I did not repeat.
- I could not reach the binder-visit local path end to end (finding 6).
- I did not check optParam or autoParam binders on a `using` term's type (`tsa-applies?` only treats implicit and instance binders): the statement reader refuses optParam (p07), so it is unreachable today.
- Recursion depth of the new lambda-head inference on deeply nested beta-redex heads (native recursion, as Lean's) was not stress-tested.

### Exactly what was run

All runs used `ulimit -u 500`, at most 3 threads, between 23:30 and 00:30 local time (no runs in the 03:45-06:15 window):
- forth-metrics, check-duplicates (also `--new-words`), check-lib-callers and check-forth-quality.
- 52 probe pairs, with the pinned Lean binary (never the elan proxies) and the bundled Gforth 1.0.0.
- `scripts/mutants.py` on my 16-fault list (exit 1: 11 caught, 5 not as listed), plus the follow-ups in scratch copies listed above.
- tests/front/simp-init.fs to get p25's backtrace of its unsupported throw.
- The three documentation console commands.

My two scratch copies of the source (61 MB each, outside the repository) can be deleted by name.

## Resolution

The fix agent's commits on branch `simp-family-3d`, from `3bf98881`: `4e5eb042`, `c2e94274`, `b884cd49`,
`ad78d064`, `c7a01e13`, `98af9548`, `8878f73d`, and the commit that adds this record; not yet re-checked by
an independent reviewer. Every fault named below was run with `scripts/mutants.py --only` and caught, except
where it is said to survive. The fix round changes one file of `src/import` (`snapshot-tier.fs`), as
behaviour-preserving refactoring only (owner, 2026-11-19: ordinary work with the Forth review and the full
tier).

- **1 (Blocking)** — fixed in `4e5eb042`. `abl-fold` is `['] lf-mk-app cells-each`; `ed-key-hash` runs
  `hash-step` over `ed-key-types@`, which reads the key's two adjacent fields with `cell-pair@`
  (`lib/bounds.fs`; a word of its own body would duplicate `tactic-run.fs`'s `lfr-todo@`); `memo-hash` is
  `memo-kcells @ 0 -rot ['] memo-mix cells-each`; `lfx-params` runs `lfx-u` through `cells-each`;
  `tier-sections-free` runs `tf-block-free` over `tf-owned-blocks` (`tf-block-free`'s body, `free drop`,
  equals `core/literals.fs`'s `lf-lit-arena-free`; excused in `tests/small-copies-allowed.txt`, as the step
  of another owner's blocks). `snapshot-tier.fs` now requires `lib/bounds.fs`. To keep `memo.fs` at three
  deep shuffles, `memo-place` drops the key with `nip` after `memo-value-at` instead of `rot drop` before
  it. `abm-synths` keeps its loop, with the reason in a comment: `lf-synth-instance!` reaches `defeq.fs`'s
  deferred hooks, which may open a nested mkAppM frame and grow `abm-frames`, whose `RESIZE` may move the
  frame, so its address cannot be held across the loop. The review's grep, run again, finds no other fold:
  `elab-app.fs`'s position search, `task.fs`'s job search and `bounds.fs`'s `cells=` and `cells-index` leave
  early, and `kernel/inductive-block.fs`'s check reads the index. `cells-each`'s profile in
  `FORTH_LIBRARY.md` names the five callers with the sizes their code bounds (not counted on a run). Faults
  re-pointed, the fault the same: `ndjson-index-repeat-ignored`, `lib-memo-overwrite-lost`,
  `lf-export-level-params-reversed`.
- **2 (Major)** — fixed in `c2e94274`. Wrong twin `tests/front/tactics/simpa/w-hole.lf` (probe p68) with
  `w_hole` in `simpa-wrong.lean`. Lean's text and LeanForth's differ, so `check.py` compares each side's
  own: plain mode, LeanForth's error 95 at `line:col 11:18 (token by-simpa-using)`; with `--lean`, pinned
  Lean's "don't know how to synthesize implicit argument \`b\`" (both runs exit 0). `simpa/test.fs` pins the
  95. Faults `sf3c-simpa-unassigned-not-logged` and `sf3c-simpa-count-after-elab` (the review's two) are in
  `simp-family-3c.toml`, caught by `simpa/test.fs`.
- **3 (Minor)** — fixed in `c2e94274`. `simpa/test.fs`'s `emptied` checks: `lf-simp-thms#` is 0 after
  `by-simpa`, `by-simpa-using` and `by-simp`, each once accepted and once refused (381, 517 and 500). Fault
  `sf3c-default-guard-set-kept`, caught.
- **4 (Minor)** — documented in `ad78d064`: D.15 says `e`'s names must still be known to the reader (error 1)
  where Lean, never elaborating `e` once simp closes the target, accepts, and lists it among D.15's
  differences from Lean.
- **5 (Minor)** — fixed in `b884cd49`: `bye` ends `simp-disch/test.fs`. Of the range's other changed Forth
  tests, `tests/front/simp-data.fs` also ended without one and now has it; `tests/front/tactics/batch-e/test.fs`
  (outside this range) also ends without `bye` and is not changed here.
- **6 (Low)** — recorded in `c7a01e13`: fault `simp-disch-lctx-bound-ignored` in `simp-family-3a.toml`
  with an `equivalent` reason (the review's), as `batch-h2.toml`'s `rule6-no-commit` records an input no test
  can reach today; `mutants.py` reports it survived as known equivalent. Its unit test comes when simp's
  dsimp accepts a proposition-pi domain.
- **7 (Low)** — fixed in `ad78d064`: D.12 names `d_nested` and its statement `a + c - a + a = a + c` for the
  `Nat.le_add_right` example.
- **8 (Low)** — documented in `ad78d064`: D.15 lists the three printing differences (`@id Prop p` for
  Lean's `id p`, `∀ (a : True), q` for `True → q`, `Nat → True` for `∀ (n : Nat), True`); the printer is
  not changed.
- **9 (Low)** — fixed in `98af9548`: `sr_at_star` (probe p47, `simp_rw [h1] at *`) and `sr_try` (p72, a
  `simp_rw` step refused under `try` and rolled back) in `simp-rw.lf`, `sa_try` (p70, a `simpa` mismatch
  under `try`) in `simpa.lf`, each with its Lean twin; the goldens written by pinned Lean 4.35.0 (lines
  added only) and the step logs; D.15 and D.16 name them, and D.16 no longer says `at[ * ]` has no twin.
  Probes p71, p75 and p76 are not added (one twin each was asked).
- **S1-S5** — fixed in `8878f73d`, each rewritten to keep the file's return-stack count:
  - S1: `lf-tac-args-from` keeps its xt as the index of an outer loop run once, read with `J` (the idiom
    `lf-tac-args-fold` uses), its range from `tcr-args-from`; the review's `>r`/`r>` form would have raised
    the file's return-stack count from 11 to 13. No `PICK`; `tactic-core.fs`'s baseline is 2 shuffles again.
    Fault `sf3c-args-from-zero` re-pointed.
  - S2: `tsa-mismatch ( e hType gType -- )` takes three; `tsa-check` drops the goal and h with `2swap 2drop`
    (the review's `2>r ... 2r>` would have given `simpa.fs` its first two return-stack operations);
    `tsa-log ( saved e -- )` is logUnassignedAndAbort. Fault `sf3c-simpa-unassigned-not-logged` re-pointed.
  - S3: `tsa-noted-copy ( g e -- h g' )`, as proposed.
  - S4: `lf-simp-default-guard` and error 504 are in `simp/args.fs` beside `lf-simp-only-guard` (`ds-refused`
    is `sar-refused`); `args.fs` requires `default-set.fs`, which requires neither `author/errors.fs` nor
    `tactic-run.fs` any more (it requires `meta-must.fs`, whose `lf-unported` it uses). A new
    `simp/guards.fs` was not made: it would be confused with `simp/simprocs/guards.fs`. The error catalogue's
    order is unchanged (`check_author.py`'s catalogue check agrees). Faults `sg4r-ranks-not-reported` and
    `sf3c-default-guard-set-kept` re-pointed to `args.fs`.
  - S5: `telescope.fs`'s private `tl-node-kind` is public as `lf-pi-kind ( pi -- kind true | false )` (what
    `-1 0 lf-binder-kind-at` answered: no declaration, the node's own record), used by `lf-binder-kind-at` and
    `tsa-applies?`. Fault `sf3c-applies-never` re-pointed.

## Re-check of 2026-12-05

The independent forth-reviewer's re-check of the fix round, in full; its scratch paths are described in words (machine-local, not in the repository) and its worktree paths shortened to paths in the repository. Its title was "Re-check: simp family slice 3 fixes (3bf98881..73294590)".

**Range reviewed:** `3bf98881..73294590`, branch simp-family-3d, 8 commits. The head's tree is 5e4bdc17d540, which matches the tree the tier passed on. I reviewed it read-only in a worktree of its own. All my probes and faults ran in scratch copies outside the repository.

**New findings by severity:** Blocking 1, Major 0, Minor 0, Low 7 (8 in all).

**Verdict: may merge after fixes.**
- N1 (Blocking) needs two one-line replacements, or a cited plan row with a named slice.
- The Low findings can be fixed in the branch or recorded as plan tasks.

**State of the first review's findings:** all 14 are closed. Finding 1 is closed for the five copies it listed. But the grep it gave (mine) was too narrow, and a wider search finds two more copies (N1).

**Lean comparison:** no difference from Lean found. All 16 re-run probes give byte-identical results, and 2 new probes match pinned Lean. No kernel or core semantics changed. The only change in src/import (`tier-sections-free`) is behaviour-preserving, so the owner's gate is not triggered. This AI review does not replace the human review gates of AGENTS.md.

### The 14 earlier findings

| # | Closed? | Evidence |
|---|---|---|
| 1 Blocking (cells-each copies) | yes, as listed (more copies: N1) | All five copies are replaced: `abl-fold`, `ed-key-hash`, `memo-hash`, `lfx-params`, `tier-sections-free`. Checks below. |
| 2 Major (simpa's open-metavariable check) | yes | Faults `sf3c-simpa-unassigned-not-logged` and `sf3c-simpa-count-after-elab` are caught by simpa/test.fs. With the count fault planted, plain check.py also fails: LeanForth answers 74 at `end` instead of 95. |
| 3 Minor (set emptied) | yes | Fault `sf3c-default-guard-set-kept` is caught. My `rc-default-guard-flag-after-new` is caught too. |
| 4 Minor (D.15, unknown name) | yes | D.15 now lists it as a difference. p01 is unchanged (error 1 at read). |
| 5 Minor (no `bye`) | yes | simp-disch/test.fs ends in 2.7 s with stdin held open. Related harness issue outside the range: N8. |
| 6 Low (lctx bound) | yes | `simp-disch-lctx-bound-ignored` reports "survived (known equivalent)", with the review's reason. |
| 7 Low (D.12 example) | yes | It names d_nested, whose statement `a + c - a + a = a + c` matches disch.lf:19-25. |
| 8 Low (printing) | yes | The three printing differences are listed in D.15. |
| 9 Low (twins) | yes | Twins `sr_at_star`, `sr_try` and `sa_try` were added. Their golden lines equal pinned Lean's earlier dumps of p47, p72 and p70, node for node. |
| S1 (PICK) | yes | `tcr-args-from` plus a loop that keeps the xt as an outer index read with J. The stack trace matches the old word. `sf3c-args-from-zero` and my `rc-args-from-last-dropped` are caught. |
| S2 (too many inputs) | yes | `tsa-mismatch` now takes `( e hType gType )`. `tsa-check`'s `2swap 2drop swap` gives the old order (traced). `tsa-log` is named. Test gap: N3. |
| S3 (shuffle chain) | yes | `tsa-noted-copy` expands to exactly the old phrase. |
| S4 (layering) | yes for direct requires | No require cycle in all of src (graph check). `default-set.fs` no longer requires `author/errors.fs` or `tactic-run.fs` directly. Comment precision: N4. |
| S5 (magic -1) | yes | `lf-pi-kind` is the former `tl-node-kind`, which is what `-1 0 lf-binder-kind-at` answered. `sf3c-applies-never` and my `rc-pi-kind-name` are caught. |

**Are the cells-each replacements behaviour-identical?** Yes:
- **`memo-hash` and `ed-key-hash`:** old and new bodies were compared in one Gforth image, 200 comparisons, 0 differences. Memos had 0-5 key cells; keys had 0, 3, 5 and 8 types, kind -1, and cells with high bits set (a scratch equivalence script).
- **`ed-key-types@`:** relies on `ed-key-types` and `ed-key-types#` being adjacent `field:`s (elab-data.fs:313); see N6.
- **`tier-sections-free`:** old and new were run with a logging `free` at 0, 1, 3, 7 and 12 owned blocks. Both free the same blocks in the same order and zero `tf-owned` (a scratch equivalence script).
- **`abl-fold` and `lfx-params`:** traced by stack. The old loops also held addr across the steps, so the behaviour is the same if the array changes during a step. `lf-export-level-params-reversed` is caught.
- **n = 0:** runs no step, old and new.
- **Negative n:** old `0 ?do` ran almost forever; new runs none. No caller can pass a negative count.
- **`memo-place`:** `swap memo-value-at nip` equals the old `rot drop swap memo-value-at` (traced). `lib-memo-overwrite-lost` and `ndjson-index-repeat-ignored` are caught, and so is my `rc-memo-place-key-cells`.

**`abm-synths`: is the stated reason sound?** Yes, as a defensive rule:
- `abm` is `abm-frames slab-last`, and slabs grow with `resize` (slab.fs:203), so a frame address held across a nested `lf-with-record` could go stale.
- I found no path today from `lf-synth-instance!` to `abm-of`: synth.fs does not load app-builder.fs, and its defeq hooks are its own. So "may open" is forward-looking. Keeping the loop is the right call.

**`tf-block-free` excuse:** justified. Its `free drop` step is needed as an xt, quotations are not Forth-2012, and `lf-lit-arena-free` is a different owner's interface.

**w-hole's two-sided expectation:** both sides bite.
- Plain mode runs `hole()`, which needs exit 4 and the full text "error 95 at line:col 11:18 (token `by-simpa-using`) ...". With the count fault planted it fails (74 at 12:1).
- `--lean` mode checks pinned Lean's text. With the expected text changed to "argument `a`" it failed with `missing [...]`; the unchanged control passes. Its pinned Lean output was replayed from the Lean cache. I also ran pinned Lean directly on simpa-wrong.lean: "don't know how to synthesize implicit argument `b`" at 21:63, exit 1.

**Re-pointed faults:** all still mean what their names say. Only the old texts moved; the new texts are the same mutants (`sf3c-args-from-zero` and `sf3c-applies-never` keep their meaning in their new words).

### New findings

#### N1. Blocking (reuse): two more copies of the cells-each fold
Finding 1's grep (`0 ?do .*i cells + @` and `bounds ?do i @`) missed two loop shapes: a pointer-walking loop and a fold seeded with `false -rot`.
- **src/core/input.fs:284** `lf-fp-cells ( h addr n -- h' ) 0 ?do dup @ rot swap fnv-step swap cell+ loop drop ;`. This is exactly `['] fnv-step cells-each`. input.fs already loads lib.fs, which loads bounds.fs.
- **src/lib/task.fs:530** `jobs-any? ( addr n -- flag ) cells bounds false -rot ?do i @ 0<> or 1 cells +loop ;`. This is `cells-zero? 0=` from bounds.fs, which task.fs already requires. It is also safe for n < 0, where the current word loops almost forever.

```forth
: lf-fp-cells ( h addr n -- h' ) ['] fnv-step cells-each ;
: jobs-any? ( addr n -- flag ) cells-zero? 0= ;
```

Old and new forms were compared on 0..16 cells (random, all zero, one cell set): 0 differences (a scratch equivalence script). Add both callers to cells-each's profile. A core change that keeps behaviour is ordinary work, and this branch already runs the full tier.

#### N2. Low (tests, state class): resetting `tf-owned` in `tier-sections-free` is untested
- My fault `rc-tier-free-owned-kept` (replace `0 swap tf-owned !` with `drop`) **survives** tests/core/snapshot-tier.fs.
- No fault on `tier-sections-free` existed before. My `rc-tier-free-last-kept` (last block leaked) is caught.

Fix: after a `tier-save`, test that `tf tf-owned @` is 0, then call `tf tier-sections-free` a second time: it must be a no-op, and with the fault it is a double free. Add both faults.

#### N3. Low (faults): S2's argument order in `tsa-check` (simpa.fs:130-131) has no fault
My `rc-tsa-mismatch-types-swapped` (drop the `swap` before `tsa-mismatch`) **survives** simpa/test.fs. Only check.py's w-mismatch catches it: LeanForth then prints "has type p … expected p ∧ q".

Fix: add the fault with test `GFORTH=$GFORTH python3 tests/front/tactics/simpa/check.py`, or pin the 517 detail in simpa/test.fs.

#### N4. Low (comment): the layering claim at simp/args.fs:43-44 holds only for direct requires
The comment says the data layer "requires no tactic file". But default-set.fs still loads:
- `tactic-run.fs`, through theorems.fs → aux-lemma.fs;
- `author/errors.fs`, through main.fs → meta-tactic/goal.fs.

Fix: say "directly", or record the remaining layering as a plan task.

#### N5. Low (library profile): the five new callers' sizes are "not counted on a run"
At FORTH_LIBRARY.md:1415-1417 the sizes are bounds from the code. The owner's profile rule asks for sizes measured on a real run.

My measurement of the hottest caller, `memo-hash`, old inline loop against new (ns per call, 5M calls, load about 2.3):

| Engine | 1 key cell | 2 key cells | 3 key cells |
|---|---|---|---|
| gforth-fast | 5-6 → 8 | 11 → 11 | 14-15 → 15 |
| gforth | 29-31 → 35-37 | 54 → 62-65 | 83-84 → 86-87 |

So the cost is about 2 ns more for 1-cell memos on the default engine, none for the kernel caches' 2 cells, and 4-20% more under `--checked`.

Fix: count the sizes on an Init run (or cite a plan row), and add these numbers.

#### N6. Low (comment): the field adjacency `ed-key-types@` relies on is not stated at the structure
`ed-key-types@` reads the two fields with `cell-pair@`, but the structure (elab-data.fs:312-314) does not say they must stay adjacent. Add, for example, `\ ed-key-types and ed-key-types# adjacent: ed-key-types@ reads them as a pair`.

#### N7. Low (reuse, outside the range): searches written by hand where library words exist
The resolution rightly says these are not folds. They are the shapes of `any?` and `find-index` (outcome.fs:166, find.fs:49):
- `ea-outs-hit?` (front/elab-app.fs:331-333) is `any?`:
  ```forth
  : ea-out-hit? ( j addr k -- j addr flag ) over cell-at@ >r over r> ea-pos-hit? nip ;
  : ea-outs-hit? ( j addr n -- j flag ) ['] ea-out-hit? any? nip ;
  ```
- `jobs-done` (lib/task.fs:527-529) is `find-index`.

Record a clean-up plan row.

#### N8. Low (harness, outside the range): more directly-run tests without `bye`
Finding 5's issue exists in three more files: tests/front/eqn-data.fs (Makefile:1096), tests/front/transform.fs (:1206) and tests/front/simp-meta.fs (:1215), besides batch-e/test.fs. transform.fs with stdin held open: timeout 124 after 60 s, against 0.19 s of work.

Fix: add `bye` to each. Better, add `</dev/null` to `RUN` in the Makefile, or a pre-tier check that every directly-run Forth test ends with `bye`.

### Probes (head 73294590; LeanForth `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data tests/front/simp-slice.elab.ndjson` and the `simp-dump` dump)

| Probe | Area | Result at the head | Compared with the first review |
|---|---|---|---|
| p02, p06, p10, p70 | simpa: accepted | accepted, terms equal pinned Lean's | identical |
| p13, p68 | simpa: 517; 95 at the step | refused, same text | identical |
| p01 | simpa: unknown name | error 1 at read | identical |
| p21, p23, p31, p74 | discharger: accepted | accepted, terms equal Lean's | identical |
| p24 | discharger: 500 | refused, same text | identical |
| p43, p47, p72 | simp_rw: accepted | accepted, terms equal Lean's | identical |
| p50 | simp_rw: 90 | refused, same text | identical |
| q01 (new) | `try simpa using And.left _; exact hp` | LeanForth accepts; pinned Lean exit 0 | terms equal |
| q02 (new) | `True` by `simpa using And.left _` (simp closes the goal first) | both accept | terms equal |

All 16 re-run probes are byte-identical to the first review's outputs (both the .chk and the dump). The probe files are in the reviewer's scratch folder.

### Planted faults (`scripts/mutants.py`, `--jobs 3`, `--timeout 600`, on a scratch copy)

| Fault | Word | Result |
|---|---|---|
| rc-tier-free-last-kept | tf-owned-blocks | caught (snapshot-tier.fs) |
| rc-tier-free-owned-kept | tier-sections-free | **survived** (N2) |
| rc-memo-place-key-cells | memo-place | caught (tests/lib/memo.fs, exit 139) |
| rc-args-from-last-dropped | tcr-args-from | caught (simpa/test.fs) |
| rc-tsa-mismatch-types-swapped | tsa-check | **survived** simpa/test.fs; caught by check.py (N3) |
| rc-default-guard-flag-after-new | lf-simp-default-guard | caught (test_simp_data.py) |
| rc-pi-kind-name | lf-pi-kind | caught (simpa/test.fs) |
| rc-ed-key-types-swapped (`1 min`) | ed-key-types@ | caught (tests/front/elab-data.fs) |
| implementer's 10, re-run with `--only` (the finding 2/3/6 faults and the re-pointed ones) | | 9 caught, 1 known equivalent (simp-disch-lctx-bound-ignored) |

The fault list (recheck-faults.toml), the run logs and the check.py plants' logs are in the reviewer's scratch folder.

### Forth style

**Metrics.** `forth-metrics.py --words 10` on the 10 changed src files:
- 1321 words: 79% of 1-2 lines, 20% of 3-5; two of 6 lines (`kind-data?`, `tf-fresh?` in snapshot-tier.fs, untouched);
- 0 without a stack comment; 0 locals;
- 84 globals: unchanged per file, the 6 `lf-tactic:` registrations and older CREATEs;
- 100 deep shuffles, 263 return-stack operations;
- 2 long lines, both older.

Changes against the base:
- tactic-core.fs: shuffles 3→2 (the baseline is lowered);
- app-builder.fs: return-stack operations 36→34;
- word counts: args.fs +2, default-set.fs -2, simpa.fs +2, elab-data.fs +1, snapshot-tier.fs +2;
- nothing grew.

**Checks:**
- `check-forth-quality.py`: "ratchet holds; review log covers Forth changes since 3ac0558".
- `check-duplicates.py`: 182 baseline groups, none new or grown. With `--new-words --base 3bf98881 --head 73294590`: no new small copies (1 excused).
- `check-lib-callers.py`: ok.

**Style findings:** none beyond N4 and N6. The new words are 1-2 lines with simple stack effects; there is no PICK or ROLL, no register VARIABLEs, and no raw offsets.

### Reuse (step 3a: what was searched)

- **Searched:** FORTH_LIBRARY.md, the library words (`cells-each`, `cells-zero?`, `cells-index`, `any?`, `all?`, `find-index`, `cell-pair@`, `heap-release`), and grep of all of src by name and by shape: `?do i @`, `?do dup @`, `i cells + @`, `free drop`, `lf-mk-app-m`.
- **Found:** N1 and N7.
- **Not new or changed:** the other loops that hit these patterns (elab-calc, checker-input, sha256, bignum, kernel files) either read the index or push cells, so they are not cells-each folds.
- **Branches in flight:** none named, none compared.

### Re-entrancy (step 4a)

No new module-level state. The new words are stateless. 504 is a load-time `lfa-code:` that moved files.

### Coverage classes of the changed words

Every changed word has outcome and interface tests, and a fault that is caught, except:
- `tier-sections-free`'s repeated call (state class: N2);
- `tsa-check`'s order, which is pinned only end to end (N3).

### What I did not check or run

- I did not run the suites, `make tier`, cover-changed, gforth-fast unit runs, Gforth 0.7.3, `LEAN_CACHE=0` comparisons, the Init harness or a 32-bit host.
- simp-rw's `--lean` was not re-run: its goldens were compared with the first review's pinned-Lean dumps instead.
- I did not prove whether any path today nests an mkAppM call inside `abm-synths`.
- N8 was confirmed by running transform.fs only. The other two files were checked by their last line.

**Exactly what was run:** all under `ulimit -u 500`, at most 3-4 threads, 01:34-01:51 local time, with the pinned Gforth 1.0.0 and Lean 4.35.0 binaries by absolute path:
- 18 probe pairs;
- 18 faults through mutants.py, plus 3 check.py plants and their controls;
- 4 equivalence scripts;
- 1 microbenchmark;
- metrics, duplicates, library-callers and quality checks.

The scratch copies (two of 69 MB each and a copy of the base's source, outside the repository) can be deleted by name.

## Resolution of the re-check

The closing agent's commits on branch `simp-family-3e`, from `73294590` after a merge of `main` (`bf46d470`,
documentation only): `d59a48e0`, `53309ad2`, `894ab172`, `c5a1cfe6`, `9cdafe58`, `20f23cfd`, `8df9dce6`, and
the commit that adds this record. These commits are not themselves re-checked by an independent reviewer: two
behaviour-preserving one-line replacements (`core/input.fs`, `lib/task.fs`), two comments (`simp/args.fs`,
`elab-data.fs`), tests, `bye` at the end of directly-run tests, a check in `scripts/test-classes.py` and
documentation. Every fault named below was run with `scripts/mutants.py --only` and caught.

- **N1 (Blocking)** — fixed in `d59a48e0`, the re-check's two lines: `lf-fp-cells` is
  `['] fnv-step cells-each` and `jobs-any?` is `cells-zero? 0=`. `cells-each`'s profile in `FORTH_LIBRARY.md`
  names `lf-fp-cells` (the input fingerprint, once when the input is sealed, over every cell of the loaded
  stores, bounded by the input's size); the range-checks row names `cells-zero?`'s callers, `jobs-any?` among
  them. No fault's text moved. A further search of `src/` for the fold in any loop shape (pointer-walking
  `cell+ loop`, `+loop` over `cells bounds`, `begin ... while` walks, `?do` lines followed by `i @` or
  `dup @`) finds one more non-leaving fold, listed and not replaced: `kernel/mixed-open.fs`'s `lf-open-all?`,
  a `true`-seeded `and` of an xt over n cells, which is also `all?`'s shape (N7's clean-up; a kernel file,
  and this round is not re-checked). The other hits are not folds over the cells' values alone:
  `program/ir-run.fs`'s copy pushes the cells; `task.fs`'s `zone-intact?` compares each cell with its own
  address; `sd-increasing?`, `ed-below?`, `et-hetero-scan`, `lf-lmk-choose`, `inductive-nested.fs`'s
  builders and `check-block.fs`'s tests leave early or pass the address; `environment.fs`'s `lf-axd-or` and
  `bignum.fs`'s limb loops write a second array; `elab-data.fs`'s step list and `print-forth.fs` walk lists
  ended by 0.
- **N2 (Low)** — fixed in `53309ad2`: `tests/core/snapshot-tier.fs` saves a stage and then checks that the
  record owns no block and that a second `tier-sections-free` frees nothing. Faults
  `sf3e-tier-free-last-kept` and `sf3e-tier-free-owned-kept` (the re-check's two, in
  `simp-family-3e.toml`), caught (the second by an abort on the double free).
- **N3 (Low)** — fixed in `894ab172`: `simpa/test.fs` pins 517's detail for `simpa only [] using h` with
  `h : a + 0 = b` against `a = b`: h's type first, then the goal's. Fault `sf3e-tsa-mismatch-types-swapped`,
  caught by `simpa/test.fs`.
- **N4 and N6 (Low)** — fixed in `c5a1cfe6`: `simp/args.fs` says the data layer requires no tactic file
  directly (it still loads `tactic-run.fs` through `theorems.fs` and `aux-lemma.fs`); `/ed-key` says
  `ed-key-types` and `ed-key-types#` stay adjacent because `ed-key-types@` reads them with `cell-pair@`.
- **N5 (Low)** — fixed in `9cdafe58`: the re-check's `memo-hash` numbers are in `cells-each`'s profile, and
  it says the callers' sizes are bounds read from the code, to be counted on an Init run (plan 9.4.8z19,
  clean-up list).
- **N7 (Low)** — plan 9.4.8z19, clean-up list (with `lf-open-all?` from N1's search).
- **N8 (Low)** — fixed in `20f23cfd` and `8df9dce6`. `bye` now ends the four files named and every other
  Forth test a recipe runs directly: `tests/front/menv-run.fs` and seventeen tactic tests in all (batch-b,
  batch-c, batch-d, batch-d2, batch-e, batch-f, batch-g, batch-h, batch-h2, batch-small-1, batch-small-1b,
  batch-small-2, blocks-1, blocks-2, blocks-3, local-instances, rec-depth); each ran to its end with stdin
  held open. batch-e's stray stack item was a test bug: `s" a" nm` before `lf-lctx-local`, which takes only
  the type, left the name's number; it is dropped. `scripts/test-classes.py` (`make check-test-classes`, run
  by `scripts/pre-tier.sh`) fails on a Forth test file that a recipe runs directly (the last argument of a
  Gforth command) and that does not end with `bye`, itself or through the file its last line includes (the
  `-serial` wrappers); tested in `tests/scripts/test_test_classes.py`, faults `sf3e-bye-include-ignored` and
  `sf3e-bye-last-argument-ignored`, caught. `TESTING_STRATEGY.md` describes the check.
