# Review of fc4227ca8 (branch tr-survey-gaps), 2026-12-23

Commit range `2d06a9411..fc4227ca8`. **Verdict: fix first.** Findings: 0 blocking, 4 medium, 6 low. The commit does what it says and what it changed is right; but
"where an answer is, or can be, another than Lean's, the report says so and the status is 2" is still not true. Three more kinds of answer of `check` and `whnf` differ
with status 0 (M1 to M3), and the first of them is the commonest of all. Nothing found by which a question makes a declaration count.

Evidence in `int/review-mdata/`: `cases/NAME.lean`, `.lean.out` (pinned Lean 4.35.0), `.lf.out` (elab of an export of fc4227ca8, `tree`), `.fix.out` (the remedies tried);
`tree/tests/bridge/zz*.fs` unit probes; `tree-fix`, `tree-fix2` copies with remedies.

## Medium

**M1. A `have` comes back as a `let`: status 0, unsaid; a theorem that Lean rejects is accepted** (`src/bridge/export.fs:159`, `let-line` writes `nondep` always false; so
`read-back.fs:82` never sees it). Lean's `==` compares the flag (`expr_eq_fn.cpp:109`). `cases/s2.lean`: `def viaHave : Nat → Nat := fun y => have x := y; x + x`,
`Kernel.whnf` of `viaHave`, the flag read, `sawHave` defined from it: `theorem haveNotSeen : saw = false := rfl` is rejected by pinned Lean (status 1); `elab` accepts it, **status 0**. The only
line is the one on binder names. Also with the question's own term (`a2.lean`, `whnf lamlettrue`) and in a type that `check` gives (unit probe `zz1`, 8). In Lean's library 8,082 definition
values and 541 types have such a let; 454 and 258 have the metadata around a parameter that this commit is about (`cases/count.lean`, 207,958 constants).
Remedies, both tried with `tests/bridge/ask.fs` passing:
- best, the right answer: the flag written as it is for the kernel's session (`e let-nondep 0<>` in `let-line`; the stores and `read-back.fs` keep it). The file writer (`export`) and
  `tests/bridge/add-decl.fs:108,169` want false, as lean4export does, so it needs a mode in the `bx` record. It changes what the kernel is given: look at the verdict version and the review gate.
- or tell it, in `mdata.fs`, no more than this:

      \ (A `have`: the stores drop its nondep flag, for which Lean's == asks.)
      : have? ( e -- flag ) dup expr-kind k-let = if let-nondep 0<> else drop false then ;
      : note-node ( e use notes -- ) {: u notes :}
        dup marked? over have? or if peeled u notes note else drop then ;

**M2. The metadata of a binder's type is matched with binders' types alone, but `check` takes a type out of its binder** (`src/bridge/mdata.fs:11-12,45-46`: "stays the type of a binder" is
not so). `cases/s1.lean`, **status 0**, unsaid:

| `Kernel.check` of | pinned Lean | LeanForth |
|---|---|---|
| `s.1`, `structure S where k : @& Nat` | `mdata Nat` | `Nat` |
| `(fun x : mdata Nat => x) 3` | `mdata Nat` | `Nat` |

Two ways out: the type of a lambda's variable (`infer_lambda`), and a field's type in `infer_proj`. A Pi's own domain never leaves. Remedy tried (unit probes 4, 5 told; a plain
`P a` not; one count in `tests/bridge/mdata.fs:20` changes from 2 to 1):

      : lam-domain ( e -- use ) expr-kind k-pi = 1 and ;   \ in binding-noted, for the 1
      : fields-kept ( e -- )   \ in ask.fs: a projection's type is a field's, out of its binder
        begin dup expr-kind k-pi = while dup binding-domain mdata-kept binding-body repeat drop ;
      \ in cinfo-mdata:  k info-ctor = if v val-type fields-kept then

**M3. Metadata that stops one of Lean's own steps** (`src/bridge/mdata.fs:97-100`). `infer_lambda` and `infer_let` put the type through `cheap_beta_reduce` (`instantiate.cpp`), which looks at the
syntax: an mdata around the function, or around the application, stops it. The stores have no mdata, so LeanForth reduces, and nothing in its answer looks like the pattern. `cases/a1.lean`, **status 0**, for a local `z`:

| type of `z` | `check (fun y : Nat => z)`, Lean | LeanForth |
|---|---|---|
| `(mdata (fun _ => Nat)) 0` | `Nat → (mdata (fun _ => Nat)) 0` | `Nat → Nat` |
| `mdata ((fun _ => Nat) 0)` | `Nat → mdata ((fun _ => Nat) 0)` | `Nat → Nat` |

The same with a `let` in place of the `fun`. (`(fun x => mdata x) A` is told since this commit.) Rare: 1 type and 19 values in the library. Remedy tried, unit probes 1 to 3 told:

      \ A function under mdata, or one applied, stops Lean's cheap_beta_reduce: what it would
      \ have become can be any node.
      : stops-beta? ( p -- flag ) peeled-spine drop expr-kind k-lam = ;
      : node-like? ( e p -- flag ) dup stops-beta? if 2drop true else like? then ;
      \ matches: node-like? for like?

  By reading, no other rule of `whnf` or `check` gives another shape for an mdata: `whnf_core` strips it at every head, and `reduce_nat`, `infer_app`, `infer_proj` look only after `whnf`.

**M4. The same kernel's errors reach a file through `Environment.addDeclCore`, and there they are not told** (not of this commit; `src/bridge/kexc.fs:22-27`). `cases/e1.lean`: the code matches
`.error (.declTypeMismatch ..)`; Lean gives that, LeanForth `.other "declaration type mismatch in declaration 'bad'"`. The theorem on what it saw is rejected by Lean, accepted here, **status 0**. The report says
`bad: wrong as written ...` and `wrong attempts Lean went on without: 1`, not that the file's code got another error. BRIDGE.md:234 knows it, ELAB.md does not. Fix: `declTypeMismatch` has the
declaration at hand, only the given type is missing; until then a line and status 2 when the file's code gets such an error, or, if the owner accepts it as a limit, a sentence in ELAB.md and in the line.

## Low

- **L1. The report's line on binders is said where there is no binder** (`ask.fs:276`, `mdata-in? read-binders? or`): `whnf` of `mdata (P a)` gives `P a` and "every binder in what LeanForth gave is explicit and
  named x". True of nothing. Since this commit the metadata is told by itself; drop `mdata-in?` (and its fault `question-mdata-not-said`, and the test at `ask.fs` 71).
- **L2. `whnf` of `(mdata f) a`, `f` a local or a constant, is told though the answer is Lean's** (`mdata.fs:97`; the head's mdata is stripped, but the node `f` matches; `zz5.fs`). Status 2 for
  nothing. Seldom; leave, or skip the head's spine of a normal form.
- **L3. Two texts say more than is true until M1 to M3 are done:** ADR 0012 Amendment 4 ("An answer that may lack an `mdata` node ... is given with such a line and that status"), `ELAB.md:214-216` ("equal to Lean's by
  Lean's `==`": not for a `have`). `PLAN_DRAFT.md` 9.4.9zj, "Open limits", lacks M1 and M4.
- **L4. `BRIDGE.md:548`** says that `tr-survey-gaps.toml` plants 82 faults; it has 87.
- **L5. The unfold counters**: with `set_option diagnostics true`, `Kernel.getDiagnostics` after `addDecl` has 8 names in Lean, none here (`cases/a4.lean`, **status 0**, no line). The three questions
  themselves count nothing in Lean either (no `diagnostics` is given to their checker, `elab_environment.cpp:48-67`). No page says it.
- **L6. `LEAN_NAT_MAX_SIZE`** is not read (comments in `nat-ops.fs:57`, `reduce-nat.fs:16`, `bignum.fs:42` name it as if it were). Set to 8, pinned Lean gives `whnf (2 ^ 100)` and `check` of that literal as errors
  (`cases/n1.lean`); by reading, LeanForth answers, status 0. A setting of the user's shell, not of the file.

## The questions on the commit

- **`own-kept` is complete for what it says.** `locals#` counts every local reached, also one reached only through another's type or value (`met-new` makes a local for each); types and values of all are noted; the second look of `check`
  frees the memo and `may-lack?` notes them again. A constant's patterns come from the look-ups, a generated recursor's rule too (`cases/s3.lean`, told).
- **A free variable by name is right.** The answer is read back with the question's own variables (`locals-array`); a let variable unfolded gives its value's own nodes, and the value is noted. Another variable does not match (unit probe 11 and the test).
- **Needless status 2.** Of 207,958 constants, 258 types and 454 definition values have an mdata around a parameter outside a binder's type, 5 and 3 in one. About one in 300, so not a common case; an answer made of one is always told. L2 is the other.
- **Ownership, cost.** The patterns are borrowed from `aq-term`, `lx` and the environment, all alive until `asked-free`; `memo-free` before the second step lets go of no object. The term is walked at most twice more. No finding.
- **Tests, planted faults.** Every changed word has a passing and a failing row; the five new faults and the changed one are caught (run). Missing classes: M1 to M3.
- **Line and pages.** The line is true in each case where there is a binder; not enough for a user in M1 (it is the only line of a file whose answer is not `==` Lean's). ELAB.md on what has no answer agrees with the runs.

## Part 2: every way in which an answer or an error can differ

From `type_checker.cpp`, `instantiate.cpp`, `level.cpp`, `local_ctx.cpp`, `inductive.h`, `quot.h`, `kernel_exception.h`, `elab_environment.cpp`, `runtime/interrupt.cpp` of the pinned source against `ask.fs`, `mdata.fs`,
`read-back.fs`, `lctx.fs`, `export.fs` and the kernel's headers. **S0** = status 0 and no true word. "told" = the line `its answer can lack metadata or be another error`; "no answer" = the line `LeanForth refused it to the file's code`; both status 2.
Tests: `ask` = `tests/bridge/ask.fs`, `md` = `tests/bridge/mdata.fs`, corpus = `tests/elab/corpus.txt`; my own cases are in `cases/`.

| # | What can differ | How it is told | Status | Test |
|---|---|---|---|---|
| 1 | mdata of the term, a local's type or value, a constant's type, value or rule, and the answer has the node under it | told | 2 | ask, md, corpus `kernel-variable-mdata`; `s3` for a recursor's rule |
| 2 | mdata of a binder's type that leaves the binder: a lambda variable's type, a field's type in a projection's (`check`) | **nothing** | **0, S0** | none; `s1` (M2) |
| 3 | mdata at a function or a redex in the type of a `fun`'s or `let`'s body (`cheap_beta_reduce`) | **nothing** | **0, S0** | none; `a1` (M3) |
| 4 | mdata at a head, at the root, inside a literal's argument | same answer | 0 (L2: 2 for nothing) | ask; `zz5.fs` |
| 5 | `let`: the nondep flag of a term, a type or a value (`have`) | **nothing** | **0, S0** | none; `s2`, `a2` (M1) |
| 6 | `let` made by `infer_let`, or a local declared nondep | same: Lean gives false too | 0 | ask; `a2` (`let`, `let2`, `loclet`) |
| 7 | binder names and infos | the line on binders | 0, as stated | ask, `tests/cli/elab.fs` |
| 8 | shape of levels: `mk_max`, `mk_imax` in types and in instantiation, parameters nobody declared | same | 0 | ask; `a2`: 60 random levels in five uses |
| 9 | levels where Lean keeps or simplifies a `max` by whether two objects are one in memory (`update_max`, `is_eqp`) | no answer ("ended without one: unknown") | 2 | `a2` (`check L..`); kernel/level-substitute.fs:168 says why |
| 10 | equality of levels (`is_equivalent`, not complete in Lean) | same: 45 x 45 pairs | 0 | `a2` (`eq` rows) |
| 11 | a universe metavariable, which Lean takes | no answer | 2 | ask |
| 12 | Nat literal against `Nat.zero`, `Nat.succ`; the 14 operations with open arguments; String literal against `String.ofList`, a NUL, a projection of it | same | 0 | `a2`: 17 operations by 8 arguments |
| 13 | a numeral over 128 MiB | Lean an error, LeanForth no answer | 2 | by reading (`reduce-nat.fs`) |
| 14 | `LEAN_NAT_MAX_SIZE` set in the shell | **nothing** | **0, S0** (by reading) | none; `n1` for Lean's side (L6) |
| 15 | how far `whnf` goes: stuck recursors, projections, `Quot.lift`, K, structure eta, theorems, opaque constants, matches, well-founded recursion, too many arguments | same up to 1, 5, 7 | 0 | `a2` (80 terms), `a5` (121 library functions, the hash of up to five answers each) |
| 16 | projection against projection function | same: `Prod.fst p` gives `p.1` | 0 | `a2` |
| 17 | `whnf`, `isDefEq` of an ill-typed term that the audit passes | same answer, or no answer where Lean throws | 0 or 2 | `a2`: 80 terms, all pairs, no other difference |
| 18 | `whnf`, `isDefEq` with a metavariable, a loose or unknown variable, an unknown or unsafe constant, a wrong number of levels: Lean answers | no answer | 2 | ask |
| 19 | `isDefEq`: false against an exception; the order of unfolding, hints, caches, eager reduction | same; a limit is no answer, never a false | 0 or 2 | ask (`eq-tally`); `a2`: 8,425 answers, 784 of them errors on both sides |
| 20 | `isDefEqGuarded` (an error gives `false`) | no answer, told under `isDefEq` | 2 | none; by reading (`Environment.lean` 2799) |
| 21 | error of `check`, the kernel's own: another constructor, no terms, no local context | told | 2 | ask, corpus `kernel-refuses` |
| 22 | error of `check`, the audit's, of one node | Lean's own | 0 | ask |
| 23 | the same with more nodes: which fault first | told | 2 | ask, corpus `kernel-two-faults` |
| 24 | a local's type or value with a variable or constant that is missing | no answer | 2 | ask |
| 25 | fuel, memory, a term too deep for LeanForth | no answer | 2 | ask |
| 26 | `deepRecursion` of Lean where LeanForth has an answer | nothing, if it exists | open | none; not reached: Lean answers a `let` nested 100,000 deep; at 200,000 it had not ended after 7 minutes (`d1`) |
| 27 | `deterministicTimeout`, `interrupted`, the recursion limit | none: the limits are set only inside `addDecl` (`scope_max_heartbeat`, `scope_cancel_tk`, `scope_max_rec_depth`) | - | by reading |
| 28 | names that Lean makes for free variables (`_kernel_fresh`) | none leaves an answer (closed by `mk_pi`); in an error's local context: 21 | - | by reading |
| 29 | environment: other imports, a constant put in without the kernel or not checked, imports without hidden parts, a question inside a declaration's check | no answer | 2 | ask, corpus `kernel-asked-of-another-constant` and others |
| 30 | the same object or an equal one (`ptrEq` of the answer and the question) | nothing | 0; only unsafe code sees it | none |
| 31 | `Meta.checkWithKernel` | through `Kernel.check`: as 21 to 25 | 2 | by reading (`Meta/Check.lean` 379) |
| 32 | the same errors through `addDeclCore`, caught by the file | a line on the declaration, none on the error | **0, no true word** | none; `e1` (M4) |
| 33 | unfold counters after `addDecl` | **nothing** | **0, S0** | none; `a4` (L5) |

After the remedies: `s2.lean` with the flag kept (`tree-fix`) gives Lean's own answer and Lean's error, status 1 as pinned Lean; `s1`'s field alone (`s4.lean`, `tree-fix2`) is told, status 2.
With M1 to M3 done, the entries left with status 0 and no true word are 14, 32 and 33, none of the three functions but for a shell setting, and 26, open. Tests to add: the rows of `s1`, `a1`, `s2`
in `tests/bridge/ask.fs` (probes in `zz3.fs`, `zz4.fs`), one corpus case with the four answers, a planted fault for each new word.

## Forth style

`forth-metrics.py --words 10` on ask, mdata, elab: 359 words, 59 % of 1-2 lines, 40 % of 3-5, none longer, none without a stack comment, no line over 90 characters. No new state: no global, no
context record. `own-kept`, `local-kept`, `fvar-like` are short, named after what they do and in place. No finding.

## Reuse

New general words: none. `fvar-like` is `const-like` for `fvar-name`, both one line over `2each name-eq`; eq.fs has the same phrase as `name-fields=` (private, over `name=`): not worth a word. Searched: `mdata.fs`, `eq.fs`,
`replace.fs`, `lctx.fs`, `lib/memo.fs` by reading, `src/bridge` by grep. `check-duplicates.py` and `check-lib-callers.py`: exit 0.

## Run and not run

- Run on Gforth 1.0: `tests/bridge/ask.fs`, `mdata.fs`, `tests/cli/elab.fs` (each to its end); the six planted faults of the commit, all caught; my unit probes `zz1`, `zz3`, `zz4`, `zz5`; `ask.fs` on both remedies.
- Run through pinned Lean and `elab` (gforth-fast, the done checker's seeds): `a1 a2 a4 a5 e1 s1 s2 s3`; with remedies `s2` and `s4`. Lean alone: `a3 d1 n1 count`.
- With the flag kept, `tests/bridge/add-decl.fs` fails on the rows that want false (expected).
- Not run: suites, coverage, 0.7.3, the project's corpus cases, M3's remedy through `elab`, L6 on LeanForth's side, a `module` file of mine, the remedies' cost on Mathlib files, the kernel's verdicts with the flag kept beyond
  the 10,949 imported constants of `s2`. Nothing written to a seed or the worktree; nothing committed.

## Answers (2026-12-23)

- **M1** told, not changed: each `have` is noted like a term under an mdata (`have?` in `mdata.fs`), so what the kernel is given stays as it was
  and no gate is touched. Faults `mdata-have-not-noted`, `mdata-have-every-let`.
- **M2** in part otherwise than proposed. The type of a `fun`'s variable is noted as a node in the question's own term and its locals alone
  (`mdatas-of-own`): Lean infers the types of those terms only, never of a constant's value, and the values of library definitions are full of
  `fun (n : @& Nat)`, so with the proposal every answer that has a `Nat` and looked such a constant up would be told. A field's type as proposed
  (`fields-kept`). Faults `question-mdata-of-variable-types`, `question-mdata-of-fields`, `mdata-of-own-every-binder`.
- **M3** as proposed (`stops-beta?`, `node-like?`). Faults `mdata-beta-not-stopped`, `mdata-beta-one-applied`.
- **M4** not on this branch: plan row 9.4.9zw, and ELAB.md says it. Status 2 whenever a file catches such an error would also reach right files
  whose elaborator tries a declaration and goes on.
- **L1** done: `mdata-in?` and its fault `question-mdata-not-said` are gone. **L2** row 9.4.9zx. **L3** ELAB.md, ADR 0012 and the plan row say it.
  **L4** 93 now. **L5**, **L6** row 9.4.9zx, and ELAB.md says both.
- The report's line is now "its answer or its error can be another than Lean's: the run may differ", which is true of each of these.
- Corpus: `kernel-have-and-field`, whose two lines can come from M1 and M2 alone.

## Re-check of 705f408b9

Range `fc4227ca8..705f408b9` (one commit). `af0c9d70b`, which is the branch head now (two lines in
`tests/small-copies-allowed.txt`), was not reviewed.

**Verdict: merge.** Blocking 0, medium 0, low 3. M1, M2 and M3 are answered: each of my cases for them ends with status 2 and a
true line now. M4, L2, L5 and L6 are plan rows.

### Findings

- **R1, low, not new, cheap to mend: `whnf` is told needlessly because of the TYPES of constants** (`src/bridge/ask.fs:216-221`).
  This, and not `fields-kept` or `have`, is what makes a common right file end with 2. `Nat.add`, `Nat.mul`, `Nat.beq` and others
  have `@&` in their types, that is `mdata [borrowed] Nat` as a binder's type, so any open normal form with a `fun (_ : Nat)` in it
  is told. `whnf (Nat.add x 3)` gives exactly Lean's term and status 2. By the paths below nothing of a constant's type can come into a normal
  form, so the types need noting for `check` alone. Tried in `tree3-q`:

      \ (A normal form has nothing of a constant's type: whnf infers types for K and structure
      \ eta alone, whose parameters the rule drops.)
      : type-kept ( v k -- )
        over val-type mdata-kept  info-ctor = if val-type fields-kept else drop then ;
      ... of-check? if v k type-kept then  v k val-value ?dup if mdata-kept then

  On `a2` (9,051 questions): normal forms told 82 -> 30 of 220, `check` and `isDefEq` as before, all answers the same, and no
  question that differs from Lean goes untold. `whnf` takes the place of the types of constants only: the question's own term and its locals
  stay noted. One test needs a change with it: the `ctor-lost?` row of `tests/bridge/ask.fs` (line 256) looks at a constructor
  outside any `check` question and fails in the variant. Needs a planted fault (types noted for `whnf` too). A plan row is enough.
- **R2, low: ELAB.md:245 "Three differences are not in the report" is not the whole of my table.** Rows 14, 32 and 33 are there. Row 30
  (whether an answer is the same object, `ptrEq`; only unsafe code sees it) and row 26 (Lean's `deepRecursion` where LeanForth
  answers; never reached, so unproved) are not. Fix: "Three differences are known that ..." and half a sentence for row 30.
- **R3, low: `mdatas-of-own` on the locals is more than Lean needs** (`src/bridge/ask.fs:266-269`). `infer_fvar` gives a local's type
  as it stands and never infers it or the value, so the type of a `fun`'s variable inside a local's type or value reaches an answer
  only as a binder type, which `mdatas-in` notes already. It can only tell needlessly, and rarely; leaving it is safe.

### M2: is it right to leave out the values of constants? Yes

By reading `type_checker.cpp`, `inductive.h`, `inductive.cpp:88-112`, `quot.h`:

| path | what it infers | can the domain of a constant's `fun` get into the answer as a node? |
|---|---|---|
| `check` = `infer_type_core(e, false)` | nodes of the question's own term, opened | from the own term, yes: noted (`mdatas-of-own`) |
| `infer_constant` | nothing: takes the declared type | no `fun` is inferred |
| `infer_fvar` | nothing: takes the local's type | no |
| `ensure_pi_core`, `ensure_sort_core`, `infer_proj` | `whnf` of a type; this is where values come in | the value comes in as it stands; its `fun` domains stay binder types: noted with use 1 |
| `to_cnstr_when_K` | type of the major, infer-only | `mk_nullary_cnstr` takes parameters from that type; the rule drops them (`nparams = args - nfields`, only fields are applied) |
| `to_cnstr_when_structure`, `expand_eta_struct` | type of the major | same; the fields are `proj i e`, with `e` itself |
| `is_prop`, `is_def_eq*`, `try_eta_*`, unit-like | types | only a yes or no comes out |
| `quot` reduction | nothing | no |

A second reason for the `whnf` rows: `infer_app` in infer-only mode infers the head and not the arguments, and drops the domain of a `fun` head by
`instantiate`, so a parameter of the major's type is never itself an inferred `fun` type.

Tried in pinned Lean (`cases/k1.lean`): constants with `fun (x : mdata Nat) => ...` in their values as the major of `Eq.rec` (K) and of a
structure's recursor (eta), applied and not. `check` had no mark in any of the 8 answers. `whnf` had one in 3, each time a piece of the
value itself (`fun (x : [mdata] Nat) => x`), which is the noted case. On our side (`tree3/tests/bridge/zz6.fs`) `whnf vf` is told, and `check` of
`vf a`, of a term whose type unfolds such a constant and of `fun y : F a => y` are not told, rightly. I found no counterexample; this is reading plus 8 terms, not a proof.

### `fields-kept` and `have`

- After `import Lean`: 4,769 constructors. None has a field whose type is marked at its root, none a field over a marked parameter; 2 have a
  mark anywhere (`LawfulGetElem.mk` and a private one of `Std.Sat.AIG`), 5 a `have` (one private, four of `Std.Packages`). `fields-kept` cannot trouble a common
  file of core Lean. Mathlib was not counted.
- `a2` (9,051 questions), old head against new, question by question: 897 told before, 898 now, none lost. The new one is
  `whnf` of `fun x => have y := x; F y`, where the answer does differ (nondep).
- `a5` (121 functions, 605 questions): 66 before, 68 now. The two new ones are `whnf` and `whnf-1` of the value of `Classical.em`, which holds 13
  `have`s, also in Lean's normal form. Both right. The hashes are equal because Lean's hash leaves the flag out.
- In `a2`, no question whose answer differs from Lean's was left untold.

### The new line

True in the cases run, and it covers M1, where the answer and not only an error differs. `s2`: "its answer or its error can be another than Lean's", status 2; the
theorem `haveNotSeen`, which Lean rejects, is still accepted, as any theorem over an evaluated answer is after a told difference.

### Style, reuse, state, tests

- `forth-metrics.py` on `ask.fs`, `mdata.fs`, `elab.fs`: 367 words, none over 5 lines, none without a stack comment, no line over 90 characters.
- Reuse: `check-duplicates.py` none new or grown; `check-lib-callers.py` clean; `peeled`, `peeled-spine`, `mdatas-in` are used
  again, no second walk was written. No new module-level state in `ask.fs` or `mdata.fs`.
- Planted faults: the 7 new and 6 of the edited ones run, 13 of 13 caught. The file has 93, as `BRIDGE.md` says.

### Run and not run

- Run on private copies, Gforth 1.0: `tests/bridge/ask.fs`, `tests/bridge/mdata.fs`, `tests/cli/elab.fs` (pass); `zz3` (probes 1 to 4, silent before,
  told now; the others as before), `zz4`, `zz5`, `zz6`; through `elab`: `s1`, `a1`, `s2`, `a2`, `a5` on the new head, `a2` and `a5` on the old, `a2` on the variant.
- The `elab` runs used copies in which `lost-noted` also prints the question's number to stderr (`tree-p`, `tree3-p`, `tree3-q`); nothing else was changed in the first two.
- The Lean outputs of `s1`, `a1`, `s2`, `a2`, `a5` are those of the first review.
- Not run: any suite, `make tier`, coverage, gforth-fast, 0.7.3, `corpus` case `kernel-have-and-field` by itself, Mathlib.
- This is an AI review; the owner's gate for what the checker answers stays open.

### Answers to the re-check

- **R1** plan row 9.4.9zx, with the code; ELAB.md says that the line is also there for some answers that are Lean's.
- **R2** done in ELAB.md. **R3** left as it is: safe, and rarely told needlessly.
- `af0c9d70b` adds two reasons to `tests/small-copies-allowed.txt` and changes no source.
