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
