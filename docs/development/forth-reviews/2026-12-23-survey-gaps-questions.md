# Forth review: the questions to the kernel (`Lean.Kernel.check`, `whnf`, `isDefEq`), 2026-12-23

Range: `a91a7ddb..951464e3` (branch `tr-survey-gaps`), read and run from an export (`git archive`). Untrusted notes read: the writer's, the design review.

**Findings: 1 blocking (reuse), 3 medium, 4 low.** No way was found to get a wrong declaration accepted.

Probes: `/tmp/claude-1000/s/685752176226/scratchpad/p2/` (`el.sh FILE` runs `bin/leanforth elab`, `le.sh FILE` pinned Lean; `r2` is the export,
`m2` a copy for faults and tried fixes).

## Blocking

- **B2. A Nat from limbs is a runtime operation, written again in the bridge, and quadratic** (`src/bridge/read-back.fs:87-91`, `limb+`,
  `limbs>nat`). `src/rt/nat.fs:74-80` (`mpz-from`, `>nat`) already makes the object by one copy. The new loop shifts and adds one limb at a
  time through two or three new objects each: 1,000 limbs 4 ms, 4,000 27 ms, 16,000 (a number of a million bits) 368 ms on gforth-fast. By the reuse rule this
  belongs in `rt/nat.fs`, public. Tried in `m2`: `tests/bridge/ask.fs` passes, 16,000 limbs take 0.06 ms.

      \ The Nat of n limbs, the lowest first, the top one not 0.
      : limbs>nat ( addr n -- x )
        dup 2 < if if @ cell-to-nat else drop 0 box then exit then
        dup cells /mpz + tag-mpz 0 rot alloc-small {: a n o :}
        n o mpz-count !  a o mpz-count cell+ n cells move  1 o mpz-sign !  o ;

## Medium

- **M3. A question over an altered environment makes a right import "rejected", status 1** (`src/bridge/ask.fs:147`, `cl-again`;
  `closure.fs:300-308`). `cl-again` keeps the failure under the ConstantInfo's address, and an environment that file code made shares those objects with
  the file's own. `p2/q2.lean`: `Claim := True`, `useC : Claim := trivial` imported; a question over the environment with `Claim := False`; then two
  honest theorems over `useC`. Lean: status 0. Without the question (`q2n.lean`): accepted, status 0. With it: `honest: rejected: it uses the
  imported 'useC', which LeanForth's kernel rejected`, status 1. The sentence is false, and "never worse than not supported" does not hold.
  It fails closed. Fix: a refusal met in a question is not remembered. Tried in `m2` (first draft, in `closure.fs`, called by `need-refused` for `cl-again`):

      : met-off ( a-addr -- ) dup @ 1 = if off else drop then ;
      : cl-forget ( -- )   \ after a question's refusal: what was met and not written is unmet
        cl-ok? if exit then  cl cl-why held-go  cl cl-about held-go
        outcome-ok cl cl-status !  ['] met-off cl cl-marks memo-each ;

  Then q2 ends with the true reason ("LeanForth has checked another constant of that name, of another environment ..."), status 2. One leak test of
  `tests/bridge/ask.fs` (line 307, `e-bad`) then fails: something is left at each asking of a rejected import. I did not trace it.
- **M4. In a `module` file a question can fix the wrong index of hidden constants for the whole first check** (`recheck.fs:213-215`,
  `parts-ready`, called by `shown-hidden`). It fills the index once, from the environment of whoever asks first. Before this branch that was
  always a declaration's. A question over an environment without the file's modules, holding a constant that names a missing one, now comes first;
  afterwards an honest declaration that needs a hidden constant is refused. Shown at the unit level, `m2/tests/bridge/zz.fs` (the world `with-e1` of
  `tests/bridge/recheck.fs`): `by-e1` is added without a question and after one over the same environment; after one over the other environment
  `it uses the imported 'hid2', which LeanForth cannot check without the hidden parts of the imports`, code 2. A real file reaches
  `parts-ready` that way (`p2/r2x.lean`, traced), but its declarations needed no hidden constant, so I have no real file that is refused. Tried, `zz.fs` and `recheck.fs` pass:

      : parts-ready ( -- )   \ the parts of the Environment asked about: once for a header
        ks ks-kenv @ kenv-header  dup rv rv-header @ = if drop exit then  rv rv-header !
        rv rv-hidden held-go  mk-empty-array rv rv-hidden !
        ks ks-kenv @ rv rv-kenv !  index-filled ;

  (`rv-header` a new field of `/rv`. To be looked at: constants borrowed from the index let go, and a header freed and its address used again.)
- **M5. An answer without an mdata of a constant's value is given silently** (`ask.fs`, `bare-answer?` looks at the question's term only).
  `p2/q4.lean`: `md := (mdata 3, 3)`; `Kernel.whnf env {} md == value`: Lean `true`, LeanForth `false`, status 0 and no line in the report.
  BRIDGE.md:200 admits only "the type of a constant"; ELAB.md and `kernel-bare-each`'s comment ("or an mdata, is missing in it") promise the line. File code
  that compares answers runs another way than in Lean, unseen. Fix: the closure sees every node it writes (`dep-step`): a sticky flag there for an mdata,
  `cl-mdata? ( -- flag )`, and `mdata-in? read-binders? or cl-mdata? or` in `bare-answer?`; the line then says "may lack". A corpus case with q4.

## Low

- **L6. The document says less than happens** (ELAB.md, "Questions to the kernel", last sentences). Not only a constant that *the file* declares later:
  after a question about an environment with another value of an *imported* constant, every later declaration that uses that import is `not supported`
  (`q2c.lean`, `q5b.lean`, status 2).
- **L7. A leak that no test sees**: with `kd kd-detail held-go` taken out of `let-go-of` (`ask.fs:232`) `tests/bridge/ask.fs` passes. Reached when a
  local's type names a constant without a verdict (the second `scan` of `const-refused`). Add a `leaked-by` case and a planted fault.
- **L8. ADR 0012 Amendment 4 says "proposed".** The kernel's verdicts do not change, but whether this is one of the owner's gates is the coordinator's
  to settle and to write there before the merge.
- **L9. A question that throws in a kernel word ends the session**: later declarations are "not checked". Documented and closed; by reading only. No test
  shows an honest declaration *after* such a question.

## The questions

1. **Can a question's slot count? No way found.** Two false theorems asked and then declared: refused with Lean's messages; a right one accepted
   (`q1.lean`). Questions in a tactic of a theorem with lets: the theorem accepted, axioms none. A declaration named `num anonymous 1`, the question's own name, and
   one that uses it: accepted as in Lean. `--json --compare` (`q7.lean`): 2 accepted, 2 constants equal, no line for the question. `module` file (`m1`, `mEmpty`,
   `mInit`): the same verdicts as without the question (`m1n`). By reading: owner 0 is skipped by `visible?`, `ks-each`, `unit+`; `kss-slot-ok?` takes no rejected slot.
   What does change: imports counted, the status when a question was refused, M3, M4.
2. **Can file code get something accepted? No way found.** `T : Claim := trivial` put into a module past Lean's kernel, a question over
   `Claim := True` so that `T` is checked and right there, then `p : P := T` (`q5.lean`; `q6.lean` with `T : P`, where only the last check can see it): not supported,
   status 2 or 1, never accepted; pinned Lean accepts both. **Is every honest declaration still accepted? No**: M3 (status 1), M4 and L6 (status 2).
3. **Answers.** `q1.lean`, about 30 answers (struct eta, projections, levels, `imax u 0`, literals, strings, lets, loose variables, wrong terms): equal but for
   refusals (`other`, noted) and the mdata of M5. A universe metavariable and a term with a local whose type has a metavariable are refused, noted, status 2.
   Towers of 1,000 and 20,000 applications: `true` as Lean. The missing names and mdata in a tactic cannot make a declaration valid: the kernel checks the proof.
4. **The rest.** `kernel-debug.fs` has no user left (grep over src, tests, scripts, docs, Makefile). `check-layers.py`: one file, one kernel module, already loaded
   through `session.fs`'s `check-declaration.fs`; the rule is no weaker in effect. New state: `aq`, `bare`, `rb` are context records; the two dispatch tables, the texts and
   four `defer`s are written while loading only. The two entries in `small-copies-allowed.txt` are right: two Lean structures, a reader each.
5. **First part.** The eight leaks of M2 planted again: all eight noticed, and a ninth (`fixed-name`). B1, M1, L1-L5 closed by reading.

## Forth style

`forth-metrics.py`: `ask.fs` 64 words, `read-back.fs` 34, `session.fs` 109; none longer than five lines, none without a stack comment. One line over 90
characters in `session.fs`, a text. `ask.fs` reads in the order of the work; the job words are small and one outcome vocabulary is used. No finding beyond B2.

## Reuse

Searched by name and shape in `src/lib`, `src/rt`, `src/bridge`, LIBRARY_WORDS.md: limbs to a number (B2), collecting level parameters (none exists),
walks (`walked` used), closing over locals (`lctx.fs` used), memo by number (`cache-get` used), bit masks (`mask-bit?` used), name lists (`member?` used), binder names.
`check-duplicates.py`, `check-lib-callers.py` and `check-layers.py` pass; none of them sees B2.

## Tests and planted faults

26 faults of mine on `m2`: nine leaks in `print.fs` and 17 in `ask.fs`, `session.fs`, `read-back.fs`. 23 noticed (two of them by a crash, "Invalid memory address", not by a
result). Missed: L7; `flag-decided` with `outcome-rejected =` for
`lf-minfer-no?` (`ask.fs:177`), so no test has a comparison that is rejected without the kernel's own no: add one; and `question-type` one universe higher, which is harmless (such a theorem is refused as well). The writer's faults were read, not run.
Missing cases: M3, M4, M5, L6, L7, L9.

## Run and not run

- Run: `tests/bridge/ask.fs`, `print.fs`, `lctx.fs` on Gforth 1.0 and 0.7.3 (exit 0), `tests/rt/io.fs` on 1.0; 19 probe files (q*, m*, r*) through `elab`, with pinned Lean beside.
- No answer: `q3c.lean` (a comparison without end) stopped at 400 s here and at 50 s in Lean, so a question that uses up its fuel was seen in the unit test only.
  `q3d.lean` (200,000 applications deep): `true`, the theorem after it accepted, status 0; pinned Lean gave no answer in 300 s, so not compared.
- Not run: `make tier`, pre-tier, coverage, the corpora, Mathlib files, a memory limit in a question, the writer's planted faults, quotients in a question of my own.

## Answers (the writer, 2026-12-23, branch tr-survey-gaps)

- **B2** fixed: `limbs>nat` is public in `src/rt/nat.fs`, on `mpz-of`, which `mpz-from` shares; the bridge's copy is gone. Tests in `tests/rt/nat.fs`.
- **M3** fixed, by not entering the constants at all: the runtime keeps the Environment that the front end imported
  (`runtime-first-marked`), and a question over other imports, or over a constant that the file neither imported nor declared, is refused
  before anything is written (`imported-here`, `strange?`). What was met until then is forgotten (`cl-forget`). `q2.lean`: the question is noted, status 2,
  `honest`, `honest2` and `other` accepted, as without it. Why the proposed draft leaked: it also forgot an import that the kernel itself had
  rejected, which each asking then wrote again; and the session held a constant once more at each look-up (since the first part; `cl-new?`). A refusal by
  the kernel is therefore kept, all others are not.
- **M4** fixed: `parts-ready` reads the modules of the file's own imports, whoever asks first. A real file that shows the old fault
  (a question over a forged import, then a theorem that needs a hidden constant) is the case `kernel-asked-first` of `tests/elab/modules.txt`; the unit
  tests are in `tests/bridge/recheck.fs`.
- **M5** fixed, not by a sticky flag: 357,800 of the 417,766 constants that `TrapezoidalRule.lean` imports rest on one with an mdata, so a flag
  would give status 2 to every honest question. `src/bridge/mdata.fs` compares the answer with the terms under the mdata of the constants that the
  check looked up; for `check`, on a match, a second step that only infers the type decides. A match can still be chance; what it does not notice is in BRIDGE.md and ELAB.md. `q4.lean` is a case of `tests/elab/corpus.txt`.
- **L6** fixed by M3: ELAB.md says what remains. **L7** fixed: `leaked-by` case and the fault `question-detail-leaked`. **L8**: the
  status is "in force; no change of what is accepted, so no approval gate". **L9** fixed: a declaration after a question that throws is tested: not checked,
  neither accepted nor called wrong.
- The two real faults that went unnoticed are planted (`question-detail-leaked`, `question-no-from-exception`) and caught.
- The fixes have had no independent review yet.

# Re-check of the fixes: 951464e3..a4f1e8b4e

Range: `951464e3..a4f1e8b4e` (7 commits), read and run from an export (`r3`).

**Findings: 0 blocking, 2 medium (both need a small source change), 1 low.** No way was found to get a wrong declaration accepted.

Probes: `/tmp/claude-1000/s/685752176226/scratchpad/p2/*.lean`, outputs in `p3/`; `u3` a copy with the tried fixes.

## Medium

- **M6. "The hook refused the last unit" is never cleared, so a question can leave constants met and unwritten** (`src/bridge/closure.fs:210`, `:317-323`).
  `cl-unit-refused` changes only at the next emit. After any import that the hook refused, a question whose walk throws before an emit ("recursed
  too deep") reaches `cl-forget` with the old flag: it calls `cl-again`, which returns at once, as the closure is ok. The marks stay 1. A
  later declaration takes the constant for written and is refused. Shown in `u3/tests/bridge/zy2.fs`: an environment with a rejected import `bad` and a
  right one `deep2` (400 applications deep); a question about `bad`; a question about `deep2` with 3,000 to 3,750 more cells on the return stack; then an honest
  declaration over `deep2` from the ordinary depth: `'q3' is not checked: the kernel's step ended without a verdict: invalid`, code 4
  (malformed). Without the question about `bad` it is accepted. `bin/leanforth` runs with stacks of 64 to 128 MB, so a real
  file needs a far deeper term, or a THROW for lack of memory; I have none. It fails closed, but breaks "a question changes nothing". Fix, tried: the declaration is accepted at
  every depth, `tests/bridge/ask.fs` passes:

      : cl-again ( -- )
        cl-ok? if exit then
        failure+ ['] failed-mark cl cl-marks memo-each
        outcome-ok cl cl-status !  false cl cl-unit-refused ! ;

- **M7. Looking for a lost mdata takes exponential time on a shared term** (`src/bridge/mdata.fs`, `like?`). It walks two terms as trees. `whnf` of
  `a (mdata t)` with `t(n+1) = t(n) t(n)` (`u3/tests/bridge/zd.fs`, gforth-fast): n = 16 9 ms, 20 141 ms, 22 530 ms, twice as much a level;
  without the mdata 1 ms. A term of 45 nodes would take days, in a step that has no fuel, where Lean answers at once. Every pattern is compared
  with every node, so any shared value under an mdata of a constant looked up is enough. One "no" ends a comparison, so only pairs found alike need
  remembering. Tried: 0.5 ms at every n, `tests/bridge/ask.fs` passes:

      /memo context-record: alike
      : free-alike ( -- ) alike cache-free ;
      ' free-alike context-teardown
      : walked-like? ( e p -- flag )
        2dup dup expr-kind likes xt-table@ execute dup if true 2over alike cache-put then nip nip ;
      :noname ( e p -- flag )
        peeled 2dup kinds-like? 0= if 2drop false exit then
        2dup alike cache-get if drop 2drop true exit then  walked-like? ;
      is like?

  with `free-alike` at the end of `mdata-lost?`, and also after a THROW (`too deep`): `asked-free` is the place. A unit test with n = 60.

## Low

- **L10. A leak that no test sees**: without `aq aq-mdata memo-free` in `asked-free` (`ask.fs`) all tests pass. One `leaked-by` case over a term with an mdata, and a planted fault.

## The questions

1. **M3 and M4.** Closed, but for M6. `q2.lean`, `q2c.lean`: the question noted, status 2, the honest theorems accepted. The two attacks (`q5`, `q6`): the question noted, then
   `rejected`, status 1, as without a question. `r1.lean` (an environment without modules, `module` file): accepted. `s1.lean`, all in one file: the
   file's environment plus one definition put in without the kernel (terms of the file and imports are answered, `true true`; the foreign one is refused and noted),
   a definition of the file replaced, forged imports, one after the other, then the same names declared: 11 of 11 declarations accepted. A tactic that makes an auxiliary theorem and asks about it at
   once, inside another proof: answered, no note. `grind` over `UInt8` and `Fin 7`, `simp`, `omega`: accepted; I did not trace which of the file's notes they caused.
   Is something needed forgotten? By reading: a mark 1 never outlives a declaration, written (2) and failed marks stay, held objects stay, and
   `meant` is not touched (`nobody's`). The other way round, something kept that should be forgotten, is M6. A throw in a kernel word stops the session, as documented.
2. **M5.** Works, but for M7. `b1.lean`: `check` and `whnf` of 77 constants of Nat, List, Array, Int, BitVec, String and others, of their types, and `check` of their values, 341 answers,
   each compared with pinned Lean by the expression's hash and traced for its note: 320 equal without a note, 17 different and all noted, none different without a note, **4 equal but noted**
   (`whnf` of `String.length`, `String.append`, `Int.natAbs`; `check` of `Int.emod_nonneg`). `b2.lean`: goals and hypotheses inside `constructor`, `induction`, `cases`,
   `obtain`, `simp`, `omega` proofs, 72 answers equal, no note of lost mdata; 8 refused, noted, status 2: six where Lean's `check` refuses the goal too, two on a local
   whose type in the context still has an assigned metavariable (documented). So about 1 in 80 questions about library constants gives an honest file a needless status 2; the text says "can lack", which is true.
3. **Can a question change what a later honest declaration gets?** Only by M6 and the documented name clash in a `module` file. Nothing else found.
4. **Closed**: B2 (`limbs>nat` in `rt/nat.fs`, `mpz-from` on the same word), L6, L7, L8, L9 and the two faults.

## Forth style, reuse, tests

No word longer than five lines, none without a stack comment. New state: `apart` and a field of the runtime's heap record; no plain global. The dispatch tables of `mdata.fs`
follow the style guide. Reuse: no other matcher of terms with holes in `src` (`eq.fs` compares equal terms only); `memo-once`, `walked`, `cache-get` are used.
`check-duplicates.py`, `check-lib-callers.py`, `check-layers.py` pass. Reference counts of the new words: right by reading (`look-mdata`, `file-kenv`, `found-in`, `cl-new?`).
19 faults of mine in the new words: 18 noticed, L10 not. `tests/bridge/leaks.fs` now takes the smaller of two runs, so a leak in every second call goes unseen; acceptable, and its comment says why.

## Run and not run

- Run: `tests/bridge/ask.fs`, `recheck.fs` on Gforth 1.0 and 0.7.3, `tests/rt/nat.fs` on 1.0, all exit 0; q2, q2c, q5, q6, r1, s1, b1, b2 through `elab`, pinned Lean beside s1, b1, b2.
- Not run: `make tier`, pre-tier, coverage, the corpora, Mathlib files, the writer's planted faults, a kernel THROW through a real file.

## Answers to the re-check (the writer, 2026-12-23, a8494098)

- **M6** fixed as proposed: `cl-again` clears `cl-unit-refused`. Test in `tests/bridge/ask.fs`: a question about an import that the kernel rejects, one that recurses
  too deep, then a declaration over the same constant gets what it gets without them. Planted fault `closure-refusal-not-cleared`.
- **M7** fixed with the proposed memo of the pairs found alike. It is freed in `mdata-lost?` itself, also when that throws, not in `asked-free`: one place, on every path. Tests in
  `tests/bridge/mdata.fs`: 19 pairs for a term of 18 levels, n = 60, and a THROW in the middle with nothing left. Faults `mdata-alike-forgotten`,
  `mdata-alike-after-a-throw`, `mdata-alike-kept`.
- **L10** fixed: a `leaked-by` case over a term with an mdata, and the fault `question-mdata-leaked`.
- The reviewer read a4f1e8b4e. a8494098 holds only what the re-check proposed, with the one difference named under M7; it has not been read again.
