# Forth review of simp family slice 1 and data piece D (2026-12-03)

The independent Forth reviewer's report on `5b91c50c..cdbf836c` (branches simp-family-1 and
simp-family-d), kept in full below; `simp-sd-review/` is the reviewer's scratch folder of probes
and planted faults (not kept; what the fixes use is copied into the tests). The fixes are on
branch simp-family-d2; each finding's resolution is at the end.

## Forth review: simp family slice 1 and data piece D (2026-12-03)

**Range:** `5b91c50c..cdbf836c` (main..`simp-family-d`, which contains `simp-family-1`; 8 commits). **Findings:** 3 BLOCKING, 7 MEDIUM, 9 LOW.

**Verdict: not ready to merge.**
- B1 is a difference from pinned Lean. LeanForth refuses a proof Lean accepts.
- B2 and B3 are reuse findings. Under the owner's rule they block the merge.
- The MEDIUM items are cheap. Fix them in the branch or give each a plan row.
- An AI review never replaces the human review that AGENTS.md requires.

### BLOCKING

**B1. `simp only [*] at h` (and `simp [*] at h`) rewrites h with h itself. Lean erases `.fvar h` while it simplifies h.**
- **Where:**
  - `src/front/simp/goal.fs:87-90`: `sg-hyp` and `sg-hyps` simplify each hypothesis against the whole set.
  - `src/front/simp/goal.fs:25-28`: the comment says ".fvar never" occurs. It became false when this branch added `'*` with `.fvar` origins.
- **Lean:** `Meta/Tactic/Simp/Main.lean:886`, `ctx.simpTheorems.eraseTheorem (.fvar localDecl.fvarId)`, applied to each hypothesis being simplified.
- **Reproduction** (`simp-sd-review/probe3.lf` and `probe3.lean`):
  - Statement: `theorem p_star_at (p q : Prop) (hq : q) (h : p ∧ q) : p ∧ True := by simp only [*] at h; exact h`.
  - Pinned Lean accepts it with `fun p q hq h => Eq.mp (congrArg (And p) (eq_true hq)) h`.
  - LeanForth gives exit 4, error 96, "h has type True ∧ True". The parts of h rewrote h itself.
- **Impact:** the common idiom `simp [*] at h` turns h into `True` or gives a different proof.
- **Fix:** erase the origin for the duration of each hypothesis's simp, then put its flags back. For example, in `simp/theorems.fs`:
  ```forth
  : so-flags! ( o flags -- ) swap so-entry so-flags ! ;
  \ eraseTheorem (Main.lean:886) for one hypothesis's simp, its flags put back after
  : lf-simp-without ( o xt -- )
    over so-flags@ >r over lf-simp-erase-core execute r> so-flags! ;
  ```
  - `sg-hyp` would then call `fvar lf-simp-o-fvar lf-simp-origin ['] … lf-simp-without`.
  - Correct the comment at goal.fs:25-28.
  - Add probe3 and a `simp only [*] at h` twin with `h : a = b` to simp-5. Plant the fault "eraseTheorem skipped".

**B2. Reuse: `aux-bodies` (`src/front/aux-lemma.fs:136`) is a fifth copy of `lf-term-second@ swap lf-term-second@ swap`.**
- The other copies:
  - `src/present/print-forth.fs:543` `lf-pf-bodies`
  - `src/present/print-analysis.fs:132` `lf-pp-seconds`
  - inline at `src/kernel/defeq.fs:382` and `:446`
- The excuse in `tests/small-copies-allowed.txt` ("src/front does not load src/present") does not hold. `core/terms.fs` is loaded by every one of these files.
- **Fix:** add `: lf-terms-second@ ( a b -- a' b' ) lf-term-second@ swap lf-term-second@ swap ;` to `core/terms.fs`.
  - Replace the three named copies and drop the allowance.
  - The kernel's two inline uses may follow under the owner's 2026-11-19 refactor rule.

**B3. Reuse: `simp-origins` (`src/front/simp/theorems.fs:108-145`) is a hand-written map from a one-cell key to flags.**
- It is a slab searched linearly with `find-index` (`so-find`, `so-entry`).
- `lib/memo.fs` provides exactly this (`memo-at`, `memo@`, `memo!`, `memo-clear`). `eqn-data.fs` already uses it through `sd-index`.
- **Fix:** make `simp-origins` a context memo with one key cell and one value cell. Then:
  - `so-flags@` becomes `simp-origins memo@ 0= if 0 then`;
  - `so-set` and `so-clear` become memo writes;
  - `lf-simp-set-new` calls `memo-clear`.

### MEDIUM

**M1. `docs/user/LANGUAGE_REFERENCE.md:2975` describes the wrong behaviour.**
- It says a helper "is written to the export even when the proof that made it failed and another was taken".
- The code drops it (`aux-cut`), as Lean does. Only the counter is kept. Probe `p_restore3` showed that only `_simp_1_3` is exported and accepted.
- Reword it: "is dropped with a failed alternative; the number is kept".
- `:2983`'s example `-' Nat.add_zero ' Nat.add_zero` in `simp only` shows nothing. The erase is a no-op there, because the rule is not in the set. Use `' Nat.add_zero -' Nat.add_zero ' Nat.add_zero`.

**M2. Six of my planted faults survive both the branch's unit tests and simp-5's end-to-end check.**
Details are in the fault table below.
- **r01 (`spp-defeq` dropped)**, `simp/preprocess.fs` `spp-defeq`.
  - No test has `<-` on a defeq-tagged rule.
  - Add `p_rev_defeq` (`by-simp-only[ ' Nat.add_succ <- ]`). It is equal to Lean node for node and catches r01.
- **r03 (un-erase skipped)**, `simp/args.fs:58-59`.
  - `simp_unerase` cannot observe un-erasing, because `-'` of a rule not in the set changes nothing.
  - Add `p_unerase2`: `simp only [Nat.add_zero, -Nat.add_zero, Nat.add_zero]`. It is equal to Lean and catches r03.
- **r08 (eraseFwdIfBwd only for `<-`)**, `simp/theorems.fs` `sth-origin!`.
  - Add `p_fwd_bwd`: `simp only [← Nat.not_lt, Nat.not_lt] at h`. It is equal to Lean and catches r08.
- **r06 (meta-env texts not cut on rollback)**, `aux-lemma.fs:218-219`.
  - After a failed alternative, the dropped helper stays visible. Its text then points at a record slot that is reused: a stale handle.
  - Add a unit test: after `first-text`, `s" t._simp_1_1" lf-menv-find?` is false.
- **r11 (`lfh-aux` left on)**, `handover.fs:136`.
  - Add a unit test: a `def` with an unused universe parameter, after a theorem that made a helper, still gets error 75.
- **r12 (checkBadRewrite in term mode)**, `preprocess.fs` `spp-check`.
  - Add a unit test: `lf-simp-add-term` of a hypothesis `h : (fun x => x) a = a` gives no 506. Lean runs the check in global mode only.
- **Also:** the end-to-end case `simp_star_erase` does not discriminate. Lean's proof is the same with or without the erase.
  - Replace it with `p_star_erase2` (`(hq : p) (hp : p) : p := by simp only [*, -hq]`, whose proof is `hp`).
  - r02 (star ignores erased) is equivalent, because the rewrite step's inErasedSet check also skips the erased rule. Record it as a known equivalent.

**M3. One fault from the plan's list is missing.**
- "`defeq := inv && tag` dropped" (plan §4 S1 faults) is not in `faults.d/simp-family-1.toml`. My r01 is that fault, and it survives (M2).
- Add it, together with the B1 fault and r06, r11 and r12, once tests catch them.

**M4. Two encodings of Lean's `Origin`, with a translation, magic numbers and negative keys.**
- The two encodings:
  - `src/front/simp-set-data.fs:259` `ssl-key ( d inv -- key ) 1 and swap 2* or`;
  - `src/front/simp/theorems.fs` `lf-simp-origin ( key code -- o ) swap 8 * +`.
- `so-data?` translates between them (`dup 3 rshift swap 1 and simp-lemma-of?`).
- Raw `7 and 2 <` and `3 rshift` are scattered through the file.
- A text declaration's key is `invert`ed (negative). This forces `dup 0<` guards in `so-data?`, `so-unfold-name?` and `lf-simp-erase-core`, because `3 rshift` of a negative cell is a logical shift.
- **Fix:** one encoding in `simp-set-data.fs` (which `theorems.fs` loads), with non-negative keys:
  ```forth
  0 constant so-k-data  1 constant so-k-text  2 constant so-k-fvar  3 constant so-k-stx
  4 constant so-k-none  5 constant so-k-unfold
  : lf-simp-origin ( key kind inv? -- o ) 1 and >r 3 lshift or 1 lshift r> or ;
  : so-key ( o -- key ) 4 rshift ;   : so-kind ( o -- kind ) 2/ 7 and ;
  : so-inv? ( o -- flag ) 1 and 0<> ;  : so-decl? ( o -- flag ) so-kind 2 < ;
  ```
- Make `simp-lemma-of? ( o -- flag )` take the origin directly.

**M5. Context-record fields used as registers to pass values between words** (FORTH_STYLE §2).
- **`handover.fs:135-136`:** `lfh-aux` is set before a `catch` and cleared after it. That is a mode leak, which is why r11 matters. Pass the mode on the stack instead:
  ```forth
  : lfh-begin ( decl aux? -- ) lfh lfh-aux ! lfh lfh-decl ! lfa-e-malformed lfh-why! ;
  : lfh-hand ( type value decl aux? -- outcome )
    lfh-begin dup lfh-shaped? if lfh-marked else 2drop outcome-invalid then ;
  : lf-handover ( decl type value -- outcome ) rot false lfh-hand ;
  : lf-handover-aux ( decl type value -- outcome ) rot true lfh-hand ;
  ```
- **`theorems.fs`:** `sts-origin` is written by `sth-origin!` and read by `sth-flags!`. Store it on the record right after `sth-claim`:
  ```forth
  : sth-origin-of ( t o -- t ) over sth sth-origin ! ;
  ```
  `sth-origin!` then keeps only the lemmaNames update and returns o.
- **`preprocess.fs`:** `spp-source`, `spp-post`, `spp-origin` and `spp-global` hold the request of `lf-simp-add-const`. Pass post and origin down instead:
  ```forth
  : spp-helpers ( post o -- ) spp-out slab-count 0 ?do 2dup i spp-helper loop 2drop ;
  ```
  with `spp-helper ( post o i -- )`.
- **`args.fs`:** `sar-skip` exists only to skip the NAME argument after `-'`. Have the reader store NAME's node in the `-'` item itself (`lft-w-erase`), so the item is one argument and `sar-skip` goes away.
- **`aux-lemma.fs:166-178`:** `auxr` holds the five arguments of `lf-aux-lemma`. It is acceptable as documented: it replaces a five-item stack effect.

**M6. Raw field offsets.** `aux-lemma.fs:93` and `:214-219` declare `3 cells context-slab: aux-saves` and use `cell+` and `2 cells +`. Use a structure:
```forth
begin-structure /auxs  field: auxs-decls  field: auxs-texts  field: auxs-cache  end-structure
/auxs context-slab: aux-saves
: aux-fill ( addr -- )
  lfa-decl-count over auxs-decls !  lf-menv-texts# over auxs-texts !
  aux-cache slab-count swap auxs-cache ! ;
: aux-keep ( -- outcome ) aux-saves slab-claim-one ok-then? if aux-fill outcome-ok then ;
: aux-cut ( addr -- )
  dup auxs-decls @ lfa-decls-cut  dup auxs-texts @ lf-menv-texts-cut
  auxs-cache @ aux-cache slab-cut ;
```

**M7. A library with no caller.**
- None of `src/front/eqn-data.fs`'s questions has a caller in `src/`: `lf-recursive?`, `lf-eqns-for`, `lf-unfold-eqn-for`, `lf-match-eqns-for`, `lf-ext@` and the others.
- The owner approved the data piece before slice 2 (OWNER_DECISIONS.md, 2026-12-03). The log row must still cite slice 2's plan row as the first caller, or the reuse rule makes this blocking.

### LOW

- **L1. `lfa-decls-cut` (`author/constants.fs`) and `lf-menv-texts-cut` can loop forever.** If n is below the store's base, `store-drop` does nothing and the loop never ends. Add `store-above-base?` (or `lfa-decl-count n >`, base-aware) to the loop test.
- **L2. The simproc guard in `sar-erase-decl` (`args.fs`) is never tested true.**
  - It is written branch-free (`dup sar-simproc? outcome-unsupported and lf-must`). The slice has no constant of simproc type, but Init does (`-' Nat.reduceMul`).
  - Add a fixture, or an entry in the baseline file that starts with "unreachable:".
  - The other branch-free guard, `aux-sides`, is truly unreachable. I accept it.
- **L3. The Init harness does not model the counter across a restore.** `tests/front/simp-init.lean` `runCore` runs with async off, so nothing bumps the counter after a failed alternative. It matters only for `first` or `try` in a harness tactic text; say so in the harness header.
- **L4. An `eqns_left_out` record beside an `eqns` record for the same declaration is not refused.** The questions answer unsupported, which fails closed. Refusing it at read time, like error 53, would be more consistent.
- **L5. The segfault-caught fault is not a product crash.** The exit 139 of `prop-shapes-taken` happens in the test's own helper `bound-arg?` (`tests/front/tactics/simp-2/test.fs:135-137`). It reads simp theorem 1 with the unchecked `lf-simp-thm-proof` when the faulty code made only one. No user can reach this. Have the test assert `lf-simp-thms# 2 =` before reading.
- **L6. `lf-prop-hyps` and `mtg-nondep` share a loop shape** (`meta-tactic/goal.fs:225`, `:230`). Factor it out: `mtg-locals ( xt -- fvars )`.
- **L7. The `≠` form of the 503 message prints differently.** `← Nat.succ_ne_zero` gives 503 as Lean does, but the note prints `Nat.succ n = 0` where Lean prints `n.succ = 0`. This is the existing pretty-printer limitation, and simp-5 has no twin for the `≠` form.
- **L8. `lf-front-aux-handed` is a module-level hook.** It is a DEFER that only tests set, at load time, but nothing stops a later write (no `context-sealed?` check).
- **L9. `lf-tac-args-fold` keeps xt as a DO index read with J.** This is legal Forth-2012 and follows the precedent of `ok-each`. Note it in FORTH_STYLE as an accepted idiom.

### The implementers' stated deviations, judged

- **Cache key by `lf-meta-eqv`:** correct. Lean's `BEq Expr` is `Expr.eqv`, which ignores binder names and binder information. The plan review's suggestion of `lf-meta-equal?` was wrong.
- **One pass instead of two phases:** I found no difference for any supported item. My probes, all equal to Lean, covered:
  - helpers made in argument order;
  - un-erase, erase and add applied in order;
  - `'*` applied last;
  - `-' h` after `'*`;
  - the converse erased in both directions.

  The only difference: Lean in recover mode logs an argument's error and goes on. Both systems still end with an error.
- **Strict defeq tag (93 for `n + 0 = n`):** fails closed, and fault r16 is caught.
- **"Left-out origins":** fails closed. A left-out lemma stays a candidate after an erase and answers unsupported if it is reached.
- **Raised quality baselines:**
  - `words.fs` globals 65 to 67: the two reserved-word entries `-'` and `'*`, made at load time.
  - `telescope.fs` return-stack 33 to 35: `tl-open-pi`, which removed congr.fs's copy.

  Both are justified.
- **Three small copies:**
  - `lf-tac-arg-mod`: fine.
  - `aux-bodies`: see B2.
  - `ssl-key`: see M4.
- **17 re-targeted faults in fbad91d1:** fine. The segfault is test-side (L5).
- **Format 4.2 reader:** fails closed on 26 malformed fixtures, and my faults r14 and r15 are caught. A 4.1 file holding a 4.2 kind is error 11 at its line.
- **Private module name for matcher templates:** only `LeanForthEqns` is accepted (r15 is caught). The rule for a `.lf` file's module matches `Lean/Shell.lean:542-551`. No code uses it yet.

### Trust boundary

- Each helper reaches "accepted" only through the kernel. It gets its own verdict line before its theorem's, and the axiom report is transitive (`p_have=propext`).
- A rolled-back helper leaves neither the declarations nor the export (`p_restore3` exports only `_1_3`).
- An unused helper is exported as Lean keeps it (`p_unused`).
- An elaboration failure stops the whole run (exit 4) before anything is exported.
- A plain `by-sorry` in the simp slice gives "unknown constant". `sorryAx` is missing from that environment, so this is not caused by the branch.

### Lean comparison probes

All compared node for node against pinned Lean 4.35.0 (githash eb6cafb7). **All equal, apart from B1.**
- Helper names across a `first` restore with two helpers made (gives `_1_3`).
- Nested `by-have-by:`, and its cache.
- Two simp calls.
- `try`.
- `all_goals` (cache shared).
- `'*` order.
- Forward and backward of the same rule (`p_fwd_bwd`).
- `<-` on a defeq-tagged rule.
- Un-erase.
- Erase after `'*`.
- An unused helper.
- A text theorem's `∧` split into `_1_1` (`.1`) and `_1_2`.
- Wrong twins: 503 for `← Nat.succ_ne_zero`, 59 for a bare `-'`, 99 for `-' NAME <-`.

### Planted faults (17, list in `simp-sd-review/mylist/faults.toml`)

| Fault | Branch's unit test | simp-5 end to end | My probes |
|---|---|---|---|
| r01 spp-defeq dropped | survived | survived | caught |
| r02 star ignores erased | survived | survived | survived (equivalent) |
| r03 un-erase skipped | survived | survived | caught |
| r04 helpers after theorem | caught | | |
| r05 decls not cut | caught | | |
| r06 texts not cut | survived | survived | survived (real gap) |
| r07 cache not cut | caught | | |
| r08 converse only for `<-` | survived | survived | caught |
| r09 erase without converse | caught | | |
| r10 library names not taken | survived | not run | in practice unreachable |
| r11 aux flag left on | survived | survived | survived (real gap) |
| r12 bad-rewrite in term mode | survived | survived | survived (real gap) |
| r13 rewrite tries erased | caught | | |
| r14 eqn index unchecked | caught | | |
| r15 module any | caught | | |
| r16 strict at transparency all | caught | | |
| r17 decls cut off by one | caught | | |

### Reuse (searched)

- **Tools:** `scripts/check-duplicates.py` (183 baseline groups, none new or grown; three groups gained a member, all false positives); `scripts/check-lib-callers.py` (no new library without a caller).
- **Searched:** `docs/development/LIBRARY_WORDS.md` and `FORTH_LIBRARY.md` for maps, memos, bits and slab saves; grep across `src/` for:
  - the two-`lf-term-second@` phrase;
  - `slab-keep` and `slab-kept`, against `aux-keep`. The library words copy a slab; aux needs count cuts, so they correctly did not use them;
  - `find-index` uses;
  - the loop shapes of `lf-prop-hyps`.
- **Findings:** B2, B3, M4 and M7.
- **Good reuse:**
  - `lf-forall-open` replaced congr.fs's `sc-forall` copy;
  - `lf-tac-args-each` and `-fold` replaced seven hand-written argument loops;
  - `find-index` serves `aux-hit` and `aux-made`;
  - `lf-dt-reduce-root` reuses `dk-reduce`.

### Re-entrancy (new state)

- **Context records and slabs, written during elaboration:**
  - `aux` (counter, name part), `aux-cache`, `aux-saves`, `auxr`;
  - `sar`;
  - `sts-origin` and `sts-stx`, `simp-origins`;
  - `spp-global`, `spp-origin`, `spp-source`, `spp-post`;
  - `lfh-aux`;
  - `lfa-decl-owner` (a field of the context store);
  - the `eqd-*` slabs and `sd-index` roles 3-8;
  - `elab-v42`.
- **Load-time only:**
  - the `aux-fresh` chain on `lfa-declaration-fresh`;
  - the `tac-state:` registration;
  - `eqn-data.fs`'s form tables;
  - `elab-add-kind42` (sealed by `ed-added-open`);
  - the two reserved words.
- **Not sealed:** the `lf-front-aux-handed` DEFER (L8).
- No new plain VARIABLE or VALUE.

### Forth style

`python3 scripts/forth-metrics.py --words 10` on 15 changed files:
- 1,826 words: 82% one or two lines, 18% three to five, none over five lines.
- 81 globals: 71 CREATE and 10 ME-TABLE, none new except the two words.fs entries.
- 18 context members, 82 deep shuffles, 235 return-stack operations.
- The longest definitions are five lines (`export.fs` and `elab-data.fs`).

Style findings: M4, M5, M6, L6 and L9, with the factorings written out above. Otherwise the new words are short and well named.

### What was run, and what was not

- **Run:**
  - Pinned Gforth 1.0.0 (`.tools/gforth/bin/gforth`) and pinned Lean 4.35.0;
  - `bin/leanforth check --env tests/front/simp-slice.ndjson --elab-data …` on my probes;
  - tactic_check's dump and comparison;
  - `scripts/mutants.py` with my own fault lists;
  - check-duplicates and check-lib-callers.
- **Not run:** gforth-fast, Gforth 0.7.3, the Init harness (`make reference-simp-init` needs the snapshot), and the implementers' tier (already recorded on this head).
- **Not verified:** the claimed strict defeq tags for `n = n` and `id n = n` against Lean, and the 4.2 export scripts beyond reading them.

Files are in `simp-sd-review/`:
- probes and Lean twins: `probe.lf`/`.lean`, `probe2`–`probe6` (`.lf`/`.lean`), `w1`–`w5.lf`, `t1`–`t3.lf`;
- goldens: `probe.golden`, `probe4.golden`, `probe5.golden`, `probe6.golden`;
- runners: `check.py`, `check2.py`;
- fault lists: `mylist/`, `mylist2/`, `mylist3/` (`faults.toml`);
- scratch tree: `tree/` (currently has r03 applied).

## Resolution

Fixed on branch simp-family-d2 (from `cdbf836c`), commits `f786ce70..5472ea42`, not yet re-checked. Each planted
fault named below is in `tests/mutants/faults.d/simp-family-1.toml` and caught by the test it names
(`scripts/mutants.py --only ...`, run on the branch).

- **B1, fixed in `f786ce70`.** `theorems.fs`'s `lf-simp-without ( i*x o xt -- j*x )` runs xt with o erased
  (eraseCore) and puts o's flags back after; `goal.fs`'s `sg-simp-hyp` simplifies each hypothesis without
  `.fvar h` (Lean's `eraseTheorem (.fvar localDecl.fvarId)`, `Meta/Tactic/Simp/Main.lean:886`). The comment at
  goal.fs:25-28 is corrected. Twins: `simp_star_at` (the review's probe3, equal to pinned Lean node for node,
  axioms `propext`) in simp-5, and the wrong twin `w_star_at_self` (`h : a = b`, `simp only [*] at h`: Lean's
  and LeanForth's error 500, made no progress). Fault `simp-hyp-erase-theorem-skipped`, caught by simp-5's
  `test.fs`. The fixes moved no number of `make reference-simp-init` (2026-12-03, on `5472ea42`'s tree):
  587 of 640 written, 186 equal to pinned Lean's re-run node for node, 0 different, 80 helpers equal; with
  `SIMP_INIT_EQNS=1` 217 equal, 0 different, 110 helpers equal.
- **B2, fixed in `ec9862c2`.** `core/terms.fs`'s `lf-terms-second@ ( a b -- a' b' )` replaces `aux-bodies`,
  `lf-pf-bodies` and `lf-pp-seconds`, and the allowance in `tests/small-copies-allowed.txt` is dropped; a unit
  test in `tests/core/terms.fs`, and printer tests in `tests/author/author.fs` reach `lf-pf-def-next`'s two
  branches. The kernel's two inline copies (`src/kernel/defeq.fs:382`, `:446`) are left as they are: this
  branch does not touch the kernel (the brief's instruction); they can follow under the owner's rule of
  2026-11-19 in a kernel clean-up with its full tier.
- **B3, fixed in `09a35bd2`.** `simp-origins` is a context memo of `lib/memo.fs` (one key cell, one value cell),
  made at its first write, cleared by `lf-simp-set-new`, freed at teardown; `so-find` and `so-entry` are gone.
  Fault `simp-origin-clear-keeps-bits`; the heap sweep of simp-5 refuses the memo's allocations in turn.
  FORTH_LIBRARY.md lists the caller.
- **M1, fixed in `1cc15785`.** LANGUAGE_REFERENCE.md says a helper made by a failed alternative is dropped
  with it and its number kept (only `_simp_1_2` exported in the example), and the un-erase example is
  `' Nat.add_zero -' Nat.add_zero ' Nat.add_zero`.
- **M2, fixed in `3e18da84`.** Each surviving fault is now caught: r01 as `simp-helper-defeq-dropped` (twin
  `simp_rev_defeq`, `<-` on a defeq-tagged rule), r03 as `simp-unerase-skipped` (twin `simp_unerase2`), r08 as
  `simp-converse-only-for-inv` (twin `simp_fwd_bwd`), r06 as `aux-texts-not-cut` (unit test: the dropped
  helper's name is no longer visible), r11 as `handover-aux-left-on` (unit test: a `def` with an unused
  universe parameter after a theorem that made a helper still gets error 75), r12 as
  `simp-bad-rewrite-in-term-mode` (unit test: a hypothesis `a = a` given to `simp only` is refused as
  unsupported, 99, not with checkBadRewrite's 506; the review's `(fun x => x) a = a` cannot be written yet,
  its elaboration step is not ported, error 139). `simp_star_erase` is replaced by the discriminating
  `(hq : p) (hp : p) : p := by simp only [*, -hq]` (proof `hp`); r02 is recorded as the known equivalent
  `simp-star-ignores-erased`. All twins are equal to pinned Lean node for node
  (`tests/front/tactics/simp-5/check.py`).
- **M3, fixed in `f786ce70` and `3e18da84`.** The plan's "defeq := inv && tag dropped" is
  `simp-helper-defeq-dropped`; the B1 fault and r06, r11, r12 are planted (above).
- **M4, fixed in `ab653aa7`.** One encoding in `simp-set-data.fs`: `lf-simp-origin ( key kind inv? -- o )`,
  `so-key`, `so-kind`, `so-inv?`, `so-decl?` and the kinds `so-k-data` ... `so-k-unfold`, all keys
  non-negative (a text declaration is a kind of its own, not an inverted key), so the `dup 0<` guards and raw
  `7 and` / `3 rshift` are gone; `simp-lemma-of? ( o -- flag )` takes the origin; `lf-simp-fvar-origin`
  replaces `lf-simp-o-fvar lf-simp-origin`. The review's sketch shifted the kind, not the key (`1 and >r 3
  lshift or ...`): the code shifts the key, and fault `simp-origin-kind-in-key` plants the sketch's form;
  `simp-text-origin-is-data` plants a text origin read as a data one. The duplicate check then found
  `find-index dup if nip then` (simp-lemma-of?, mrn-shadowed?), which is `outcome.fs`'s `any? nip`: all eight
  copies in `src/front` use it now.
- **M5, fixed in `17fa4adb`.** `handover.fs`: `lfh-hand ( decl type value aux? -- outcome )` sets the mode
  from the stack on every hand-over, so none outlives a helper. `theorems.fs`: `sth-origin-of ( t o -- t )`
  puts the origin on the record; `sts-origin` is gone. `preprocess.fs`: post and the origin go down on the
  stack (`spp-request`, `spp-helpers ( post o -- )`, `spp-helper ( post o i -- )`); `spp-post`, `spp-origin`
  are gone (`spp-inv`, `spp-global` and `spp-source` stay: the walk reads them deep inside, a mode of one
  call). `args.fs`: the review's reader change cannot be made as proposed: `-'` runs before NAME is read
  (`reader.fs:165-167`, `author/form.fs:85` `lfa-tick!` only sets the tick) and NAME's value is pushed later,
  when it is interpreted, so the item cannot hold NAME's node; instead `sar-named?` knows the argument after
  an erase item by the item before it, and `sar-skip` is gone. Fault `simp-erase-name-taken-as-rule`.
  `simp-target-before-hyps` (simp group 2) no longer told the orders apart in simp-2's unit test (it
  survives there on `cdbf836c` too); it now names simp-2's end-to-end check, which catches it.
- **M6, fixed in `77a11c71`.** `aux-saves` is a slab of `/auxs` records filled by `aux-fill`, as the review
  wrote; faults `aux-decls-not-cut` and `aux-cache-not-cut` (the review's r05 and r07) are added.
- **M7, recorded.** `eqn-data.fs`'s first caller is simp family slice 2 (plan 9.4.8z19, slice 2), whose
  equation lemmas and unfolding read it; the owner approved the data piece before it (OWNER_DECISIONS.md,
  2026-12-03). The log row cites it.
- **L1, fixed in `5472ea42`.** `lfa-decls-cut` stops at the store's base (`lfa-decls-over?`,
  `store-above-base?`). `lf-menv-texts-cut` cannot loop: each pass drops a text, and an empty slab throws
  `slab.fs`'s underflow; its comment says so. Tests in simp-5.
- **L2, not done.** A fixture needs a constant whose type is `Lean.Meta.Simp.Simproc`: the slice export
  (`tests/front/simp-slice.ndjson`) has none, and a text axiom of a text type gives error 73 (a text constant
  used as a type, plan FE1c). Not "unreachable" (Init's `-' Nat.reduceMul` reaches it). Planned: add a
  simproc's type to the slice export in simp family slice 2 (plan 9.4.8z19, slice 2), with the test of
  `sar-erase-decl`'s guard.
- **L3, fixed in `5472ea42`.** `tests/front/simp-init.lean`'s `runCore` says the counter across a restore is
  not modelled, which matters only for `first` or `try`; each harness text is one simp call.
- **L4, not done.** An `eqns_left_out` record beside an `eqns` record for one declaration still reads, and the
  questions answer unsupported (fails closed). Planned for simp family slice 2 (plan 9.4.8z19, slice 2),
  the data's first caller:
  refuse it at read time with error 53's check.
- **L5, fixed in `5472ea42`.** simp-2's test asserts `lf-simp-thms# 2` before `bound-arg?` reads either
  theorem.
- **L6, fixed in `5472ea42`.** `meta-tactic/goal.fs`'s `mtg-locals ( i*x xt -- i*x fvars )` runs one step per
  local (outcome.fs's `ok-each`) for `mtg-nondep` and `lf-prop-hyps`; faults `nondep-used-kept` and
  `prop-hyps-detail-kept`.
- **L7, recorded.** The `≠` form of error 503's note prints `Nat.succ n = 0` where Lean prints `n.succ = 0`:
  the pretty-printer's known limitation (no field notation), not this slice's; no twin added.
- **L8, recorded in `5472ea42`.** `lf-front-aux-handed` is a test's hook like `lf-front-closing`: set before a
  run starts, never by a run or a worker. No seal check, because `tests/front/elab-dump.fs`'s `cli-dump` sets
  both hooks when it is called; handover.fs says so.
- **L9, fixed in `5472ea42`.** FORTH_STYLE.md §2 accepts an xt kept as the index of a loop run once and read
  with `J` (`ok-each`, `all?`, `any?`, `find.fs`, `lf-tac-args-fold`).

## Re-check of 2026-12-03

Independent forth-reviewer, range `cdbf836c..f9aeae87`; its report follows with headings demoted and scratch paths shortened.

**Range reviewed:** `cdbf836c..f9aeae87` on branch simp-family-d2: nine fix commits plus the review record. Read in the worktree `the branch's worktree`.
**Findings:** 1 BLOCKING, 1 MEDIUM, 6 LOW.
**Verdict:** may merge: **no**. Both open items are cheap:
- record plan row 9.4.8z19 (documentation only);
- add the restore twins described in the MEDIUM finding, or give them a plan row.

The code fixes themselves are sound. They match pinned Lean in every probe I ran, I found no new trust or rollback problem, and the quality ratchet holds. An AI review does not replace the human review that AGENTS.md requires.

### BLOCKING

**R1. The deferrals cite a plan row that does not exist.**
- The Resolution entries L2 and L4, M7's first caller of `eqn-data.fs`, and the LOG.md row (line 183) all cite "plan 9.4.8z19, slice 2".
- No such row exists on the branch or on main. `docs/project/PLAN_DRAFT.md` ends at 9.4.8z18 (lines 856-857), and nothing under `docs/project/` mentions z19.
- B2 also leaves the two remaining copies of the phrase that `lf-terms-second@` now names, with no row at all: `src/kernel/defeq.fs:382` and `:446`.
- Under the reuse rule ("fixed before the merge or cites a plan row, never left as a note"), and under the original review's own condition for M7 (a library with no caller), this blocks the merge.
- **Fix:** add row 9.4.8z19 to PLAN_DRAFT.md. It should name four items:
  - slice 2's simproc fixture and the test of `sar-erase-decl`'s guard (L2);
  - the read-time refusal of `eqns_left_out` next to `eqns` (L4);
  - `eqn-data.fs`'s first caller;
  - the two kernel copies.
- For the kernel copies there is a cheaper alternative: replace the two lines with `lf-terms-second@` now. The branch already touches `core/terms.fs`, so its tier is the full one anyway.

### MEDIUM

**R2. B1's restore half is untested. Lean's "erase only while h is simplified" is only half pinned.**
- In `src/front/simp/theorems.fs:176-177`, `lf-simp-without` erases o, runs xt, then puts o's flags back.
- Every repository test of `'*` with a location has a single hypothesis and no target. The cases are `test.fs:292-295`, `simp-5.lf:102` and `w-star-at-self.lf`. A grep of `tests/` for `'* .*at[` finds nothing else. So nothing observes the restore.
- Two of my planted faults survive both simp-5's unit test and its end-to-end check. My probes catch both:
  - **x01** (`2r> 2drop`): the flags are never restored;
  - **x14** (`2r> nip 0 swap so-flags!`): the flags are restored to zero.
- **Reproduce:** plant x01, then, from the worktree, run
  `python3 .../simp-sd-recheck/check2.py .../simp-sd-recheck/r1.lf .../simp-sd-recheck/r1.golden r_tgt r_two=propext`
  - `r_tgt` gets no progress (500);
  - `r_two` gets "has type q ∧ r but is expected to have type True ∧ r".
- **Fix:** add these twins from `simp-sd-recheck/r1.lf` and `r1.lean` (all equal to Lean node for node) to simp-5:
  - `r_tgt`: `(h : p) : p := by simp only [*] at h ⊢`. The target uses h's rule, and Lean's proof is just `h`.
  - `r_two`: `(h1 : p ∧ q) (h2 : q ∧ r) : True ∧ r := by simp only [*] at h1 h2; exact h2`. h2 is rewritten with the original h1's rule, `eq_true h1.2`.
  - optionally `r_wild` (`simp only [*] at *`).

  Then plant x01 as a fault in `faults.d/simp-family-1.toml`.

### LOW

- **L-a. A duplicates group grew, unmentioned, and its reason is now stale.**
  - The rewrite added the new `so-unfold-name?` to group `aca78af72b77` (`tests/duplicates-baseline.json:1330`) and dropped a stale member, `lft-alt?`. The count therefore stayed at 10.
  - The reason still says "nine times … in nine files". It should say ten.
  - The Resolution says only that the rewrite "dropped groups no longer in the code".
  - The member is a fair false positive (`key true | false` then `if … else false then`).
- **L-b. Three survivors show interface gaps in the origin encoding.** Each needs one unit line in `test.fs`:
  - **x03** (`so-kind` reading 2 bits): equivalent today, because no code applies `so-kind` to a `so-k-none` or `so-k-unfold` origin. Add a round trip of kind 5.
  - **x04** (`so-data-key` accepting text origins): this would let `-' text_thm` reach the unfold flags of a data declaration whose index equals the text handle. Add `o-t so-data-key -> false`.
  - **x13** (left-out origin encoded as data key 0): erasing data declaration 0 would then skip every left-out lemma, where today they answer unsupported. Add a test that the left-out origin is not `0 so-k-data false lf-simp-origin`.
- **L-c. x06 cannot be reached with the slice.** x06 drops inv in `simp-lemma-o`. All 194 of the slice's data lemmas have `"inv":false`. Add an inv data lemma with slice 2's fixture (R1's row).
- **L-d. Two style points:**
  - `so-converse-erased` (`theorems.fs:188`) uses a raw `1 xor`, the last bit-level operation outside simp-set-data.fs. Add `: so-converse ( o -- o' ) 1 xor ;` next to `so-inv?`.
  - `lf-simp-add-const`'s `>r nip r>` is `rot drop`.
- **L-e. A refusal at restore is not in the heap sweep.**
  - The `so-flags!` that puts the flags back calls `memo!`. That can ask the table for memory even for an existing key (memo.fs:37-39).
  - It fails closed, with a throw after the hypothesis was simplified.
  - The sweep `p-star` (`test.fs:325-330`) has no `at[ h ]`. Add a `p-star-at` heap sweep.
- **L-f. Key width is unstated.**
  - `lf-simp-origin` shifts the key left by 4 bits, and the old encoding shifted it by 3.
  - On 64-bit cells this is safe. On a 32-bit Forth, keys from 2^27 up collide.
  - State the bound in the encoding's comment (`simp-set-data.fs:52-59`).

### The checks asked for

**1. B1 is faithful to Lean.**
- Lean's `simpGoal` rebinds `ctx` inside the loop (`Meta/Tactic/Simp/Main.lean:886`, pinned source). So:
  - each hypothesis erases only its own `.fvar`, from the unerased context;
  - the target uses the original `ctx` (`:903`);
  - rules come from the original fvars, because `applyStarArg` runs before `simpGoal`, and new hypotheses are asserted only after the loop.
- LeanForth restores the flags exactly. For an `.fvar` origin, `lf-simp-erase-core` touches only that origin's entry.
- On a throw or unsupported answer the flags are not restored. Both entries, `tso-run` (`simp-only.fs:47`) and the simp tactic (`simp.fs:55`), call `lf-simp-set-new` after `catch`, and these are the only callers of `lf-goal-simp`.
- My twins, all equal to pinned Lean node for node, with the same axioms:
  - `r_two` and `r_two_rev` (`at h1 h2` and `at h2 h1`, with the old-fvar rule);
  - `r_three`;
  - `r_tgt` (`at h ⊢`);
  - `r_wild` (`at *`);
  - `r_default` (`simp [*] at h` with the default set);
  - `r_erased_kept` (`[*, -hq] at h ⊢`).

**2. M4 and M5 preserve behaviour.**
- Traced by hand:
  - `lf-simp-origin`, `simp-lemma-o`, `so-data?`, `so-unfold-name?`, `lf-simp-erase-core`, `sth-v-origin`;
  - `lf-simp-add-decl-as` and `lf-simp-add-hyp-as`. Their origin is now written after the claim; no word in between reads the flags.
  - `spp-request`, `spp-helper(s)`, `lf-simp-add-term`, `lfh-hand`.
  - `sar-named?`. It equals the old `sar-skip` for every input where `sar-erase` does not throw. An erase item is always followed by its NAME, and a chain of erase items already throws 99.
- Probes, all equal to Lean:
  - `o_bf` (`[not_lt, ← not_lt]`, both helpers);
  - `o_un_bwd`;
  - `o_erase_bwd_twice`;
  - `o_star_un` (`[*, -hq, hq]`);
  - text rules: `t_erase_text` (Lean's "does not have the [simp] attribute" warning), `t_text_un`, `t_text_erased`, `t_text_star`, `my_t` and `my_and`, with their helpers.
- I also re-ran the original reviewer's probes on this head (`probe`, `probe4`, `probe5`, `probe6`; 34 declarations): all equal.
- **Planted faults (15 of mine; list in `simp-sd-recheck/list/faults.toml`, outcomes in `outcomes.txt`):**
  - Caught by the branch's tests (6): x02 (inv bit unmasked), x05 (data lemmas counted in `simp only`), x08 (aux never set), x09 (source not stored), x12 (one text too many saved), x15 (text key read as data).
  - Caught by the 200 s timeout of simp-5's unit test (1): x11 (`lfa-decls-over?` without the base check; the infinite loop).
  - Caught only by my probes, real gap R2 (2): x01 and x14.
  - Survived, equivalent (2): x07 (`sar-named?`'s k=0 guard dropped; it reads the previous argument slot, never an erase item) and x10 (helpers forced to post; there is no `↓` syntax).
  - Survived, test gaps L-b and L-c (4): x03, x04, x06, x13.

**3. Baselines.**
- `check-duplicates.py` finds the same 183 group keys in `cdbf836c`'s code and in the head's.
- The 7 dropped entries and 5 dropped members were already absent from `cdbf836c`'s code; they were stale.
- No group was added. One group gained `so-unfold-name?` (L-a).
- `tests/forth-quality-baseline.json` is unchanged, and `check-forth-quality.py` says the ratchet holds.
- All 8 `find-index dup if nip then` copies became `any? nip`. That is the same flag, with x dropped. No copy is left, and each file still loads `lib/lib.fs`, which requires `outcome.fs`.

**4. The Resolution entries.**
- Each cited commit does what its entry says.
- `scripts/mutants.py --only` on the branch's 16 new and 3 retargeted faults: 18 caught, and `simp-star-ignores-erased` survived as its listed equivalent.
- r12 is really caught by its own test. In a scratch copy the fault makes `test.fs:163-164` fail: it expects 99 and gets 506, because `spp-check` runs before the perm-rule 99. The test pins a not-supported answer where Lean accepts, but it still tells the fault apart.
- The L2 and L4 wording is honest apart from the missing row (R1).
- The "no number moved" claim for `make reference-simp-init` was not re-run.

**5. Nothing broken.**
- A helper still reaches "accepted" only through the kernel. `lfh-aux` now only relaxes error 75 for helpers, and is set on every hand-over.
- Rollback: `aux-cut` keeps its order, the base stop of `lfa-decls-cut` is tested, and an empty `me-texts` throws `slab-underflow` (slab.fs:275).

### Reuse
- Searched: `check-duplicates.py` (base and head), `check-lib-callers.py` (it passes), and `src/lib` for a save-run-restore word. None exists, so `lf-simp-without` is specific to simp.
- Grepped `src/` for the `lf-terms-second@` phrase (the two kernel copies, R1), for `find-index dup if nip then` (none left) and for raw `1 xor` in simp (L-d).
- The memo use of `lib/memo.fs` is correct: it is made at first write, cleared by set-new and freed at teardown.

### Re-entrancy
- No new VARIABLE, VALUE or CREATEd table.
- `simp-origins` is a context record (`/memo context-record:`) and its heap is freed at teardown.
- `sts-origin`, `sar-skip`, `spp-post` and `spp-origin` are gone.
- `lf-front-aux-handed` is unchanged (L8, a test hook that is set before a run).

### Forth style
- `forth-metrics.py --words 10` on the 20 changed files: 1,721 words. 77% are one or two lines, 22% three to five.
- 8 words have 6-7 lines, all old and untouched: `print-analysis.fs` `lf-pp-same-by` and `lf-pp-lsame-by`, three in `terms.fs`, two in `print-forth.fs`.
- 24 globals (none new), 26 context members, 110 deep shuffles, 474 return-stack operations.
- The new words are short and well factored. Style findings: L-d only.

### What was run, and what was not
- **Run:**
  - pinned Lean 4.35.0 (the toolchain binary) on `r1`, `r2` and `r3.lean`: 17 theorems and 11 helpers, all equal node for node;
  - pinned Gforth 1.0.0 through `bin/leanforth check` and tactic_check;
  - `scripts/mutants.py`: my list at 3 jobs, the branch's ids at 1 job;
  - check-duplicates, check-lib-callers, check-forth-quality and forth-metrics.
- **Not run:** the tier, gforth-fast, Gforth 0.7.3, `make cover-changed` and `make reference-simp-init`.
- **Left behind:** I stopped my first fault run at 22:21 to lower the job count. It left `/tmp/leanforth-mutants-q2hi5yzx` (303 MB), very probably mine judging by its time. I did not delete it; remove it by name if you agree.
- **Scratch files:** everything is in `.../simp-sd-recheck/`:
  - `r1`, `r2`, `r3` `.lf`, `.lean`, `.golden`;
  - `check2.py`;
  - `list/faults.toml`, `outcomes.txt`;
  - `mutants-mine.log`, `mutants-branch.log`;
  - `tree/`, a pristine copy of the head.

### Resolution of the re-check (coordinator, 2026-12-03, 22:50)

- R1: plan row 9.4.8z19 is added to `docs/project/PLAN_DRAFT.md` in the commit that adds this section. Its slice 2 carries L2's simproc fixture, L4's read-time refusal, `eqn-data.fs`'s first caller and the kernel's two copies of the phrase `lf-terms-second@` names (`src/kernel/defeq.fs:382`, `:446`).
- R2 and L-a to L-f (tests of the restore half with the twins `r_tgt`, `r_two` and `r_wild` and the fault x01; the stale reason of the duplicates group; unit lines for the origin encoding; an inv data lemma in the fixture; `so-converse` and `rot drop`; a heap sweep with `at[ h ]`; the key-width comment): not fixed before the merge; they are the first task of slice 2 in plan row 9.4.8z19, on the branch that continues this one. The code they test equals pinned Lean in every probe of the re-check.
- The scratch folder the re-check names under `/tmp` is left as it is.
