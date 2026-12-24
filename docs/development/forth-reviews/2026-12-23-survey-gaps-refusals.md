# Re-check: a4f1e8b4e..956dd349d (src, tests) and 1e0dc2ef9..ec0ba6946, branch tr-survey-gaps, 2026-12-23

**Findings: 0 blocking, 2 medium, 3 low.** M6, M7 and L10 are closed. The kernel's own refusals are now told. Two kinds of silent other
answer are left, both before the kernel runs, so "never a silent other answer" (done check, claim 2) does not hold yet. Nothing found that
makes a declaration count.

Probes in `/tmp/claude-1000/s/775357754714/scratchpad/p` (P): `order.lean` through pinned Lean and through `elab` of an export of ec0ba6946
(the done checker's seeds, 7 min 23 s), `t-order/tests/bridge/zq.fs` (the notes of each question alone), `t-fix` (the fix below).

## Medium

**N1. With two faults in a term, `Lean.Kernel.check` gives another exception than Lean, untold** (`src/bridge/ask.fs:147-160`).
The audit looks for metavariables, loose and free variables and constants in the whole term before the kernel runs; Lean gives the first fault it comes to.

| `Kernel.check` of (`bad` = `Nat.succ "a"`) | pinned Lean | LeanForth |
|---|---|---|
| `bad ?m` | appTypeMismatch | other "... does not support meta variables" |
| `bad gone` | appTypeMismatch | unknownConstant gone |
| `bad nobody` (unknown free variable) | appTypeMismatch | other "unknown free variable" |
| `bad Nat.{0}` | appTypeMismatch | other "incorrect number of universe levels ..." |
| `gone ?m`, `gone nobody` | unknownConstant gone | other "... meta variables", other "unknown free variable" |
| `?m #0` | other "... loose bound variables ..." | other "... meta variables" |

In the unit probe the like terms (rows 1, 2, 3, 5 and 7) each leave no note of either kind, so by reading the status stays 0. (`order.lean` itself ended with 2, but
its cases 9 and 10 are kernel refusals, which give that. I made no run of `elab` that ends with 0.) A file can act on it exactly as in `q12.lean`.
BRIDGE.md:224 knows it ("the exception can be the other one"); ELAB.md, the report and the header of ask.fs do not say it.

**N2. An error where Lean answers, untold** (`ask.fs:108-118`, `:150`). A local `x : Fin y` whose `y` the context lacks: Lean's `check x` is `ok Fin y`
(infer_fvar never looks at the type); LeanForth gives `other "unknown free variable"` as Lean's own, no note. By reading, a let value is the same.

Fix of both, tried in `P/t-fix`: `tests/bridge/ask.fs` passes on Gforth 1.0; every row probed is told, noted or Lean's own. Loose variables go first, as in Lean:

    field: aq-astray          \ true: only a local's type or value has one
    : reach-inner ( e -- )   \ of a local's type or value, which Lean's check never looks at
      aq aq-lost @ >r  reach-locals  aq aq-lost @ r@ <> if true aq aq-astray ! then
      r> aq aq-lost ! ;                      \ local-new calls it in place of reach-locals
    : one-node? ( e -- flag )
      peeled expr-kind  dup k-app k-let 1+ within  swap k-proj = or 0= ;
    \ A fault that the audit found: Lean's own exception when the term is that one node; else
    \ Lean can come to another fault first, and it is told.
    : audit-refuses ( exc -- r )
      aq aq-ask @ asked-check =  aq aq-term @ one-node? 0= and if lost-noted then  lean-refuses ;
    : locals-refused ( e -- r | 0 )
      reach-locals
      aq aq-lost @ if s" unknown free variable" kexc-text audit-refuses exit then
      aq aq-astray @ dup if
        drop s" a local variable's type or value has a free variable that the context lacks"
        no-answer then ;
    : term-refused ( e -- r | 0 )
      dup has-loose-bvars? if drop loose-exc lean-refuses exit then
      dup has-expr-mvar? if drop mvar-text kexc-text audit-refuses exit then
      locals-refused ;

and `audit-refuses` for `lean-refuses` in `missing-refused` (:155). Cost: a term with one fault below its root gets status 2 although the exception is Lean's;
to be exact there, compare with the first node that Lean comes to. Add the table's rows and N2 as unit tests, one corpus case, and planted faults for
`one-node?`, the order of the two tests and `aq-astray`.

## Low

- **N3. Texts that say more than is true** (until N1 and N2 are fixed, and some after):
  - `ask.fs:11-12` "Lean's own when Lean.Kernel.check refuses e before the kernel runs"; BRIDGE.md:182 "Lean's own refusals"; ADR 0012 Amendment 4, "never a made-up answer".
  - The report's line and ELAB.md:234-240 say an error "lacks terms". It is another constructor (`other`). Write: `its answer can lack metadata or be another
    error than Lean's: the run may differ from Lean's`. ELAB.md should also say that of two faults LeanForth can name the other.
  - Plan row 9.4.9zj: "done-checked" without the result, which was MIXED; its open limits lack N1 and N2. The answer in the done check, "Claim 2 ... fixed", covers the kernel's refusals only.
- **N4. BRIDGE.md:545** says that `tr-survey-gaps.toml` plants 76 faults; it has 77 since ec0ba6946.
- **N5. The guard `asked-check =` in `kernel-refused` (`ask.fs:258`) is not tested**: with `lost-noted` always, `tests/bridge/ask.fs` passes. It matters for `whnf` alone (`told-each` does
  not list isDefEq), which would get two lines. Add a `whnf` that the kernel refuses by a rule, or, if none exists, drop the guard. The phrase `aq aq-ask @ asked-check =` stands
  in three words (four with the fix): name it, `: of-check? ( -- flag ) aq aq-ask @ asked-check = ;`.

## The questions

1. **Every way to `except-error`.** `unanswered-of` (all the "has no answer" paths, `busy-answer`, `too-deep`): noted. `kernel-refused`: told for `check`, noted for the other two.
   `lean-refuses` for whnf and isDefEq: always noted, none silent. For `check`, `lean-refuses` from the audit: the texts are Lean's letter for letter (type_checker.cpp 97, 106-108, 111, 115,
   327, 342; unknownConstant with environment and name); `check_level` is not reached, as `check` without names ignores undeclared parameters (type_checker.h:146). Right for a term with
   one fault, wrong for N1 and N2. A constant missing for LeanForth's own reason is noted (`missing-refused`). Not looked at: terms that LeanForth accepts and Lean refuses (`Nat` size limits).
2. **The note.** A bit for each function: it cannot come twice. Set before the text is made, so a THROW after it does not lose it; cleared before the front end runs (elab.fs:275), so it does not
   reach the next file; it is meant to last through the file. `inferred?`'s second step never comes to `kernel-refused`. A successful question sets it only for a lost mdata, as before. A file
   whose tactic asks `check`, is refused by the kernel in Lean too and goes on now ends with status 2: intended, and in ELAB.md.
3. **M6** as proposed; its test and fault are there. **M7**: the memo is by address, and all terms live through one `mdata-lost?` (the answer in `aq-answer`, the patterns held by the term and the
   environment); a pattern's loose variable matches without context, so a pair found alike is alike everywhere. Freeing it in `mdata-lost?`, also after a THROW, is sound and better than in
   `asked-free`: `inferred?` runs a second question's step in between. **L10**: test and fault are there.
4. Wording: N3, N4. ELAB.md on binders (explicit, named x, equal by `==`) is true. PROJECT_PROGRESS.md:36 agrees with the done check.

## Forth style

`forth-metrics.py --words 10` on ask, mdata, closure, elab: 450 words, 62 % of 1-2 lines, 37 % of 3-5, none longer; none without a stack comment; no line over 90 characters. New state: `alike`, a
context record with a teardown; no global. No finding but the phrase in N5.

## Reuse

New general words: none. `alike!`, `walked-like?` use `cache-put`, `cache-get`, `cache-free` (replace.fs). Searched by reading replace.fs, lib/memo.fs and mdata.fs.
`check-duplicates.py`, `check-lib-callers.py`, `check-layers.py`: exit 0.

## Run and not run

- Run, Gforth 1.0: `tests/bridge/ask.fs`, `tests/bridge/mdata.fs`, `tests/cli/elab.fs`, exit 0. Planted: `question-refusal-untold` (caught), the guard always true (not caught, N5).
  `order.lean` through pinned Lean and `elab` (status 2).
- Not run: suites, coverage, gforth 0.7.3, the corpus case `kernel-refuses`, the planted faults of M6, M7 and L10, the fix of N1 and N2 through `elab`.

## Answers (2026-12-23)

- **N1, N2** fixed with the proposed words: `reach-inner`, `one-node?`, `audit-refuses`, `locals-refused` (split: `astray-refused`), the field `aq-astray`. The table's rows and N2 (a type and a let value) are in `tests/bridge/ask.fs`; corpus case
  `kernel-two-faults`; `kernel-types`, which asks about refused terms on purpose, now gives status 2. Planted faults `question-second-fault-untold`, `question-one-node-told`, `question-loose-after-mvar`, `question-astray-as-lost`.
- **N3** the texts say "be another error"; ask.fs, BRIDGE.md, ADR 0012 Amendment 4, ELAB.md, plan row 9.4.9zj and the done check's answers follow.
- **N4** 81 planted faults.
- **N5** the guard is gone: six tries of `whnf` found none that the kernel refuses by a rule, and if one exists its report has one line more. The phrase is `of-check?`.


# Last look: ec0ba6946..b42aa3d81, 2026-12-23

**Findings: 0 blocking, 0 medium, 3 low.** N1 to N5 are closed. No silent error of `check`, `whnf` or `isDefEq` found any more (by reading, and the unit tests).

- **The two changes are right.** `reach-inner`: the same stores in the same order as proposed; nested locals save and restore `aq-lost` each for itself; a variable met first in a local's type and
  again in the term is noted as "no answer", never silent. `astray-refused` is asked only when the term itself lacks none, as before the split.
- **The guard dropped** (N5): isDefEq's bit is never listed (`told-each`), and a `whnf` refused by a rule would get a second true line and the same status 2. Fine.
- **`kernel-types` with status 2** follows from its `bad-app`, a refusal by the kernel.

Low:

- **R1. `one-node?` is tested for an application alone** (`src/bridge/ask.fs:153`): with `peeled expr-kind k-app <> ;` in its place `tests/bridge/ask.fs` passes, and a fault under a `fun`, a pi, a `let`
  or a projection would be silent again. These rows, after the one with the loose variable, pass on the head and fail with that fault:

      : mv-below? ( e -- flag ) s" does not support meta variables" two-faults? ;
      T{ bad s" ?" mv lam mv-below?  bad s" ?" mv all mv-below? -> true true }T
      T{ s" x" nm bad s" ?" mv a0 0 expr-mk-let mv-below? -> true }T
      T{ s" S" nm 0 box bad s" ?" mv app expr-mk-proj mv-below? -> true }T

- **R2. A comment has lost its word** (`ask.fs:102`): "(The exceptions made here are check's ...)" belongs to `lean-refuses`, and `of-check?` now stands between. Move `of-check?` above it.
- **R3. Plan row 9.4.9zj** says that the done check found both untold; it found the kernel's refusals, this review the two faults. Write "since the done check, MIXED, and the review found them untold".

Run, Gforth 1.0: `tests/bridge/ask.fs` (exit 0); the four new planted faults, each caught; the fault and the rows of R1. The file has 81 planted faults, as BRIDGE.md says. `check-duplicates.py` 0; metrics of
ask.fs: 85 words, none over 5 lines. Not run: `tests/cli/elab.fs`, the corpus cases, the other 77 faults, suites, 0.7.3.

Answer: R1 to R3 taken as proposed; planted fault `question-one-node-but-for-application`.
