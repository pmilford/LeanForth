# ADR 0012: the checked environment — implementation design

Status: **design accepted** by the owner on 2026-11-02 (G8–G11; [gate](../reviews/FIRST_CHECKER_GATE.md#owners-answer-second-set)); its implementation v0 (plan task 2.2.2, with Amendment 1) passed its [kernel] gate: **approved by the owner on 2026-11-03** ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md#gate-answers-and-working-guidelines-2026-11-03)). Previously: proposed, 2026-11-02 (plan task 2.1.3). A checker design: it
passes the [kernel] and [import] gates in `AGENTS.md` only with the owner's
approval of the plain-language summary in
[the gate document](../reviews/FIRST_CHECKER_GATE.md#second-set-of-questions)
(questions G8–G11). Nothing here is implemented. It implements the contract
of [ADR 0006](0006-constant-environments.md) for the first checker
([ADR 0011](0011-definite-rejection.md), rules approved) on the re-entrant
structure of [ADR 0009](0009-reentrant-state-and-parallel-checking.md)
(accepted), and answers questions 2, 5 and 6 of
[the checked-environment review packet](../reviews/CHECKED_ENVIRONMENT_REVIEW.md).

Approval status: accepted 2026-11-02, gate: design (G8-G11), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Legacy retirement and the first checker's rules (2026-11-02, evening)"; kernel gate (v0 with Amendment 1) approved 2026-11-03, section "Gate answers and working guidelines (2026-11-03)"

Amended 2026-11-02 ([Amendment 1](#amendment-1-2026-11-02-after-the-independent-review-of-v0)):
stricter or clarifying changes after the independent review of the
implementation, and clarifications after its second, third, fourth and
fifth rounds, including the threat model (items 15, 17 and 21); the
status above is unchanged.

## Summary in plain words

The checked environment is LeanForth's library of accepted declarations.
Each declaration of the input gets one numbered entry, in input order. An
entry is written exactly once, by one part of the program (the
*publisher*), after the declaration's check has ended, and never changes
afterwards. Only an *accepted* entry can be used by later declarations, and
only by declarations that come later in the input. A check works in its own
scratch space; whatever happens to it — rejected, unknown, out of memory, a
crash — that space is thrown away and the library is unchanged. The proof
that was checked is the proof that is stored: the publisher does not copy
or translate it. Each accepted entry lists the statements assumed without
proof (axioms) it depends on, directly or indirectly; in the first checker
that list is always empty, and is computed rather than assumed. When checks
run in parallel, each still sees only finished earlier entries, so the
verdicts and the library are exactly those of a one-at-a-time run.

## What is already decided

- **ADR 0006** (contract): one immutable snapshot per check; exact universe
  arity; simultaneous substitution in the callee's scope; transactional
  registration that publishes nothing on failure; handles and caches bound
  to snapshot identity; an empty axiom allowlist with transitive reporting.
- **ADR 0009** (accepted): all per-check state in records; one context per
  worker, reached through the `USER` pointer `lf-context`
  (`src/lib/context.fs`); the environment append-only, then read-only and
  shared without locks; one scheduler publishing in dependency order;
  Forth tasks (`src/lib/task.fs`); parallel verdicts equal to serial ones.
- **ADR 0011** (rules approved): unknown, forward and self references are
  rejected (N1); a second declaration with an accepted declaration's name is
  rejected (N2); a constant naming an undecided earlier declaration makes
  its user *unknown*, or *unsupported* if that one was (K5); axioms are
  *unsupported* (U1); acceptance (A1) publishes, nothing else does.
- **Owner decisions of 2026-11-02**
  ([evening record](../project/OWNER_DECISIONS.md#legacy-retirement-and-the-first-checkers-rules-2026-11-02-evening)):
  theorem mode (a theorem's statement must be a proposition) is rebuilt in
  phase 2; the environment needs a *per-declaration universe scope*; checking
  open terms under a supplied context waits for a Lean-style local context;
  axioms are *unsupported* in the first checker (gate answer G3). And
  ([planning answers](../project/OWNER_DECISIONS.md#planning-answers-2026-11-02-later-the-same-day)):
  saved results may be reused only in development and research runs,
  labelled, and a final run re-checks everything (OQ-3); the checker runs as
  its own program (OQ-1).

## Facts from Lean 4.35.0

Read from tag `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
at `raw.githubusercontent.com/leanprover/lean4/v4.35.0/` on 2026-11-02.
`type_checker.cpp`, `environment.cpp`, `declaration.h`, `declaration.cpp`,
`level.cpp` and `Lean/Environment.lean` have the SHA-256 hashes ADR 0011
records; the others are under *Reproduction*.

1. **Lean's kernel environment is a value that is never changed.**
   "Environments are never destructively updated" (`src/Lean/Environment.lean`
   194–207); its constructor is private "to protect against modification
   that bypasses the kernel" (208–213). `addDeclCore` returns either a new
   environment or a kernel exception (295–298); `environment::add` builds
   the new value only after every check of the declaration has passed
   (`src/kernel/environment.cpp` 192–209 for theorems, 160–190 for
   definitions, 271–282), and the private `add` inserts one constant
   (`Environment.lean` 310–312). A failed check therefore leaves the caller's
   environment exactly as it was.
2. **Additions are linear.** "The kernel environment type
   `Lean.Kernel.Environment` enforces a linear order on the addition of
   declarations" (`Environment.lean` 32–73). Lean's elaborator works on
   branches in parallel, but the kernel environment has one history.
3. **Names are unique** (`check_name`, `environment.cpp` 102–105), and a
   declaration's universe parameters are distinct (111–121).
4. **Universe parameters belong to one declaration.** The checker is given
   the declaration's own parameter list (`type_checker::check`,
   `type_checker.cpp` 364–367), and every level must use only those
   (`check_level` 85–91). A reference supplies exactly as many levels as its
   target has parameters (`infer_constant` 103–108); the levels are checked in
   the caller's scope (118–120); the target's stored type is then
   instantiated by replacing each of the target's own parameters by the
   level in the same position (`instantiate_type_lparams`,
   `src/kernel/instantiate.cpp` 232–254). The replacement is simultaneous: a
   substituted level is not searched again (`instantiate`, `level.cpp`
   317–339).
5. **Axioms are collected transitively** over the constants named in a
   declaration's type and value: an axiom contributes itself and its type's
   axioms; a definition, theorem or opaque declaration its type's and its
   value's (`collect`, `src/Lean/Util/CollectAxioms.lean` 37–74; this is
   `#print axioms`).
6. **Lean's kernel unfolds theorems, last** (agent I's finding, recorded in
   ADR 0011 fact 2 and gate question G5). `is_delta` accepts any constant
   whose `has_value` holds (`type_checker.cpp` 555–563), which includes
   theorems (`declaration.h` 466–468); a theorem's reducibility hint is
   `opaque` (`constant_info::get_hints`, `declaration.cpp` 294–299), and when
   two different hints meet, the non-opaque side is unfolded first
   (`compare`, `declaration.cpp` 24–49). ADR 0006's "theorems ... must not
   be unfolded" therefore differs from Lean; the owner decides in phase 4
   (G5). This design keeps every theorem's value and hint, so either answer
   remains possible.

## Decision (proposed)

### E1 Three kinds of storage

| Storage | Holds | Written by | Read by |
| --- | --- | --- | --- |
| **Input** | the names, levels and terms decoded from the input (export records), unchecked | the importer, before checking starts; then never | every check |
| **Environment** | one slot per input declaration: its verdict and, if accepted, its record (E2) | the publisher only, once per slot | every check, within its snapshot (E3) |
| **Context** | everything one check builds: scratch terms, walk records, fuel, the candidate record, the derivation log, diagnostics | its own task | its own task; the publisher reads the candidate after the check ends |

- Environment records point only into the input (their type and value roots
  and names) and at earlier slots; never into a context. A context may hold
  input indices and slot numbers, never addresses of shared records
  (addresses can change when storage grows).
- **The checked claim is the stored claim.** An accepted record points at
  the very input terms that were checked; nothing is copied or translated
  at publication, so no copying mistake can make the library hold a
  statement other than the one checked. This requires the input to stay
  unchanged once loading ends (gate question G10, [import]).
- **Phase 2.** The input is today's term, level and name stores, filled by
  the test-only transport before checking starts. Loading ends with a store
  mark (plan task 1.1.3); each check allocates above the mark and is rolled
  back to it afterwards, whatever its outcome. No word writes a record below
  the mark after loading; the failure-path suite checks this with a digest
  of the input region before and after every check. Phase 7 moves scratch
  into per-context stores (`context-store:`), which needs a tier mark on
  child references; that is a no-behaviour-change [kernel] review (plan
  task 7.2.1).

### E2 The record of an accepted declaration

| Field | Contents |
| --- | --- |
| `slot-state` | empty, or final (set last, E4) |
| `slot-outcome` | the check's outcome (ADR 0008): ok for accepted, else rejected, unknown, unsupported, invalid, exhausted or full |
| `decl-name` | the input name |
| `decl-kind` | definition or theorem (later: inductive types and their parts, the allowlisted axioms) |
| `decl-params` | its universe parameter names, in order, distinct (L3) |
| `decl-type`, `decl-value` | the input term roots that were checked |
| `decl-hint` | a definition's reducibility hint from the export; `opaque` for a theorem, as Lean's `get_hints` gives (fact 6) |
| `decl-deps` | the slot numbers of the declarations named in its type and value, sorted and distinct |
| `decl-axioms` | its transitive axiom set (E6) |
| `decl-provenance` | checked in this run, or loaded from saved results and not re-checked (E8) |

Only `slot-state` and `slot-outcome` are meaningful for a declaration that
was not accepted. A record is complete before its slot is final and is never
changed afterwards.

**Per-declaration universe scope** (owner decision; review question 2).
A record's own parameter list is the only universe scope of its type and
value (fact 4). A reference `c.{l₁,…,lₙ}` inside another declaration is
checked in three steps, as Lean does: exactly as many levels as `c` has
parameters (L1), each level within the *caller's* parameters (L2), then
`c`'s stored type with each of `c`'s parameters replaced by the level in the
same position, all at once. The names of `c`'s parameters are matched only
inside `c`'s stored type, and the caller's levels are substituted as values
and never searched again, so a caller parameter that happens to share a
name with one of `c`'s cannot be confused with it. The existing
`tests/reference/constant-environment-oracle.lean` cases (swapped
two-parameter substitution, nested `max`/`imax` arguments, unbound
parameters) become LeanForth differential rows in task 2.2.2. Level
equality stays as ADR 0011 approved it: identical, or both concrete with
the same value, is equal; a witness assignment shows apart (D1); anything
else is *unknown* (K4) until Lean's level normalisation (plan task 4.1.2).

### E3 Snapshots and handles

- **Slot numbers follow the input.** Declaration `i` (counting from 0 in
  input order) owns slot `i`. Numbers therefore never depend on timing.
- **Environment identity.** Each environment gets a number from a counter
  that only grows and never repeats; when it runs out, no further
  environment can be made (like the store serial in `src/lib/store.fs`).
  There is no reset and no rollback: starting over means a new environment
  with a new identity, so no generation numbers are needed.
- **A check's snapshot** is (environment identity, `i`): the check of
  declaration `i` may read slot `d` only if `d < i` and slot `d` is final.
  In a serial run every slot below `i` is final when the check starts, so
  the snapshot is exactly "the verdicts of the first `i` declarations",
  ADR 0006's prefix snapshot. In a parallel run only the slots the check
  needs are guaranteed final (G-P5 below), and it reads no others. Every
  snapshot stays valid for the life of its environment, because slots are
  written once and never removed.
- **A handle** to an accepted declaration is (environment identity, `d`). In
  a check with snapshot (identity′, `i`) it is valid only if the identities
  are equal, `d < i`, slot `d` is one the check may read (in a serial run
  any slot below `i`; in a parallel run those its readiness made final,
  G-P5), and its outcome is ok. Every other handle — from another or a
  freed environment, from the future (`d ≥ i`), to a declaration that was
  not accepted, or a forged number — gives *invalid*
  ([expected-results table](../reviews/FIRST_CHECKER_EXPECTED.md), "Cases
  with no Lean counterpart"). Checking a handle reads only the handle, the
  check's context and slots it may read, never freed memory or a slot still
  being written.
- **Caches** (none in phase 2; plan task 4.2.7) are keyed by environment
  identity and snapshot as well as by context, universe substitution and
  policy (ADR 0006). Because slots never change, a *success* found under one
  snapshot stays true in every later one; *unknown*, *invalid*, *exhausted*
  and *full* are never cached as success.

### E4 Staging, then publishing only after full success

A check of declaration `i` runs entirely in its context:

1. It records its snapshot (identity, `i`) in the context.
2. It audits and checks in ADR 0011's order. Everything it builds — scratch
   terms, the dependency list, the axiom set, the derivation log — is in the
   context.
3. It ends with one outcome and, if the outcome is ok, a complete
   *candidate record* in the context.
4. It hands the outcome and candidate over to the publisher (in a serial
   run, the same task). Once the publisher has taken them, the context is
   rolled back to its mark, whatever the outcome.

The publisher then fills slot `i`:

1. For ok, it re-checks the candidate's cheap invariants against the
   environment: every slot below `i` with the same name is final and
   *rejected* (N2 with K5: an accepted, undecided or unsupported one, or
   one not yet final, fails the re-check; amended 2026-11-02, see
   [Amendment 1](#amendment-1-2026-11-02-after-the-independent-review-of-v0));
   every dependency is below `i`, final and accepted; the axiom set is the
   union of the dependencies' sets; kind and safety are in scope. A failure
   means a fault in LeanForth, and the outcome becomes *invalid*.
2. It writes the record fields (ok) or only the outcome (anything else).
3. Last, under the publisher's lock, it marks the slot final. This is the
   single point at which a result becomes visible.

A `THROW` in the publisher before step 3 leaves the slot not final, so no
check reads it; the run then stops with an internal fault, and the
declaration is reported *invalid*. (A `THROW` inside a check is handled at
the job boundary instead, G-P6.)
Running out of room for the dependency list or records gives *full*, with
nothing made final as accepted. No path other than an ok check followed by
steps 1–3 can make a slot final with outcome ok, and no path changes a
final slot.

### E5 Finding a constant

To resolve a constant named `X` in declaration `i`, the checker itself (not
the scheduler) looks at the earlier declarations whose input name is `X`:

- one of them is final and accepted: use it (by N2 there is at most one);
- otherwise, if one is final with *unknown*, *exhausted*, *full* or
  *invalid*: the user ends *unknown*; with *unsupported*: *unsupported*
  (K5). When there are both an undecided and an unsupported one, the user
  is *unknown*, whatever their order: unknown first, the cautious answer
  (amended 2026-11-02, see
  [Amendment 1](#amendment-1-2026-11-02-after-the-independent-review-of-v0);
  the owner is asked to confirm);
- otherwise (none, or all *rejected*): `X` is unknown to Lean too, and the
  user is *rejected* (N1).

Phase 2 finds these by scanning the input names below `i` (names are in the
input, which never changes). Comparing names is structural (ADR 0005);
sharing of equal names is an optimisation that correctness never assumes.
A later name index (plan task 6.2.1) is checked against the scan in tests.
If a needed slot is not final when the checker looks, the scheduler started
the check too early: the check ends *invalid*, never accepted. The same
lookup on the declaration's own name decides N2: an accepted earlier
declaration of that name makes it *rejected*, an undecided one *unknown*
and an unsupported one *unsupported* (K5, unknown first), and a rejected
one is no conflict.

### E6 The transitive axiom set

- A record's axiom set is the union of the sets of the declarations named in
  its type and value, plus the record itself if it is an allowlisted axiom
  — Lean's own rule (fact 5). Dependencies are final before their users, so
  each set is computed once, from direct dependencies only.
- The set is a bit set over the owner-approved, versioned allowlist (at
  most `propext`, `Classical.choice` and `Quot.sound`, owner decision 4).
  The allowlist and its version are fixed when the environment is made; an
  environment never mixes versions. Nothing outside the allowlist can be
  accepted, so nothing else can appear.
- **Phase 2:** the allowlist is empty (version 0); axioms are *unsupported*
  (U1) and so is everything that uses one (K5). Every set is therefore
  empty, and every accepted result prints *axioms: none* — computed from
  the records, not assumed (ADR 0011, *Accepted results*). Checking the
  union itself needs a test-only allowlist bit on synthetic records, never an
  accepted axiom.

### E7 Per-task contexts and the single publisher

How ADR 0009's contexts fit, phase 7 in view (phase 2 has one task):

| State | Kind | Written by | Read by |
| --- | --- | --- | --- |
| scratch stores, walk records, fuel | context members (`context-store:`, `context-walk:`) | its task | its task |
| snapshot, current declaration's universe parameters, candidate record, dependency list, axiom set being built, derivation log, diagnostics | one context record (`context-record:`) | its task | its task; the publisher after the check |
| input | shared | the importer, before tasks start | all |
| environment header, slots, records, dependency lists | shared, reached through one pointer set before tasks start | the publisher | all, within their snapshots |
| allowlist and version, run mode, capacities | shared | set before tasks start | all |
| job queue, readiness counts | shared | the scheduler, under its lock | the scheduler |

- A bound variable's type is part of a walk (de Bruijn context inside the
  check), not of the environment. A Lean-style local context for checking
  *open* terms supplied by a caller is not in phase 2 (owner decision); when
  it comes it is a context member, never shared.
- `src/lib/context.fs` seals the context layout at the first `context-new`
  and forbids `ALLOT` and compiling after tasks start, so the environment's
  storage exists before tasks start: in phase 2 fixed-capacity stores made
  at load time; later heap storage that never moves a slot already written
  (for example a directory of fixed chunks), because checks read slots
  without a lock and `RESIZE` could move memory under them.
- The environment is owned by the task that made it and freed only after
  every task using it has been waited for (`task-wait`).

**What the single publisher must guarantee** (review question 5):

- **G-P1 One writer.** Only the publisher writes slots, records,
  dependency lists and the environment header; only the scheduler writes
  the queue. Checks write only their own context and job record.
- **G-P2 Complete before visible.** A slot's fields are written before it
  is marked final; marking final happens under the lock, and a check is
  handed out under the same lock after the slots it needs are final. On
  Gforth 1.0's threads the lock gives the required memory ordering; on the
  cooperative tasker (Gforth 0.7.3) and the serial host no task switch can
  happen inside these words, provided they neither pause nor print (the
  tasker switches tasks in `PAUSE`, `TYPE`, `EMIT` and `KEY`,
  `src/lib/task.fs`).
- **G-P3 Only full successes.** A slot becomes final with outcome ok only
  for an ok outcome of a complete check of exactly that declaration against
  its snapshot, after E4's re-check. Every other outcome is recorded as
  that outcome and publishes nothing usable.
- **G-P4 Same result as one at a time.** A check reads only slots below its
  own number that are final (E3, E5); slot numbers follow the input. So the
  verdicts and the environment do not depend on how many tasks run or in
  which order they finish (ADR 0009 decision 5).
- **G-P5 Readiness.** A check is started only when every earlier
  declaration whose name it uses — and every earlier one with its own name —
  is final. The scheduler may only delay a check; it never decides what a
  lookup finds, and starting a check too early ends it *invalid* (E5).
- **G-P6 Failures stay inside the job.** A `THROW` in a check is caught at
  the job boundary (`job-run` in `src/lib/task.fs`); the declaration ends
  *invalid* (internal fault), the worker's context is freed and replaced
  rather than reused, and no slot is affected. The same holds for the
  serial driver of phase 2, which catches the `THROW` itself (amended
  2026-11-02, see
  [Amendment 1](#amendment-1-2026-11-02-after-the-independent-review-of-v0)).
- **G-P7 No speculation.** No check uses a declaration that is not final
  and accepted (question G9).

### E8 Saved results and the two run modes

The owner's answer to OQ-3: development and research runs may reuse saved
results; a final run re-checks everything and reads no saved results.

- The run mode is fixed when the environment is made: *final* or
  *development*.
- A final run's environment holds only declarations checked in that run;
  any attempt to load saved results into it fails closed.
- In a development run, a record loaded from saved results has provenance
  *not re-checked in this run*, and so does every record that depends on
  one, directly or not (propagated like the axiom set). Output prints the
  label; only a final run's results support a claim.
- The format of saved results is a [format] decision for later (plan tasks
  2.2.5 and 3.4.3). Phase 2 implements the final mode only.

### E9 Outcomes

ADR 0008's vocabulary, with ADR 0011's meanings. Specific to the
environment: an invalid, stale, cross-environment or future handle gives
*invalid*; no room for a record or dependency list gives *full*; a failed
re-check by the publisher or a `THROW` in a check gives *invalid* (internal
fault). None of them is ever accepted, stored as accepted or cached as
success.

## Answers to the review packet's questions 2, 5 and 6

- **Question 2** (universe arity, scope, simultaneous substitution,
  caller and callee names; which symbolic rules to trust first): E2,
  *Per-declaration universe scope*, following Lean's `check_level`,
  `infer_constant` and `instantiate_lparams` (fact 4); the trusted level
  rules are ADR 0011's (identical or equal concrete values; witnesses for
  apart; otherwise *unknown*), and theorem mode uses ADR 0011's exact
  proposition test (S3).
- **Question 5** (identity, ownership, lifetime, invalidation, overflow,
  concurrency, recovery): identity and lifetime E3; no invalidation is
  needed because nothing is ever removed or changed; overflow only of the
  identity counter, which stops instead of wrapping; ownership and
  concurrency E7 (G-P1–G-P7); atomic publication and recovery E4 (a
  failure before the final mark leaves nothing visible; nothing is kept on
  disk, so a crashed run is simply rerun).
- **Question 6** (evidence and review before use or merge): the test matrix
  below, the [kernel] gate's four parts (Lean's behaviour, agreeing pinned-Lean
  differential tests reaching every outcome, an independent AI review of the
  exact change with no unresolved findings, owner approval of a plain
  summary), and the [import] gate for the input (E1).

## Test matrix (plan tasks 2.2.2–2.2.5)

Task 2.2.2 filled rows 2, 3, 5, 7, 9 and 10 and parts of 4, 6 and 8;
task 2.2.3 (check-declaration, 2026-11-02) rows 1 and 4; allocation
failure injection (row 6) and replay (row 8) remain for tasks 2.2.4 and
2.2.5. See
[the checked-environment page](../programming/CHECKED_ENVIRONMENT.md#tests-and-evidence).

1. **Every row of the first checker's table** (60 Lean kernel cases: 14
   accepted, 28 rejected, 1 invalid, 9 unknown, 8 unsupported) run through
   the environment, plus the binder-domain table (ADR 0003, Amendment 1):
   accepted rows are published and get valid handles; no other row makes a
   slot final with outcome ok.
2. **Nothing changes on failure.** After every outcome other than accepted,
   the digests of all final slots, the dependency lists and the input region
   are unchanged; after acceptance exactly one slot changed.
3. **Names:** unknown, forward, self and duplicate references (N1, N2);
   reusing a rejected name (no conflict); using an undecided one (K5).
4. **Universe scope:** zero, exact, too few and too many levels; undeclared
   and repeated parameters; same-named caller and callee parameters in
   swapped order; nested `max`/`imax` arguments.
5. **Handles:** from another environment, from a freed one, from the future,
   to a rejected or undecided declaration, forged — all *invalid*; an old
   handle stays valid in later snapshots.
6. **Atomicity:** allocation failure injected at every allocation during the
   check and during publication (plan task 1.4.6), fuel exhaustion at every
   step, no room at publication, a `THROW` inside the publisher before the
   final mark: nothing published, digests unchanged.
7. **Axiom sets:** *none* computed for every accepted row; the union and the
   provenance label checked on synthetic records with a test-only allowlist
   bit.
8. **Determinism and replay:** the same input twice gives byte-identical
   verdicts and environment digests (plan task 2.2.5).
9. **Interleaving:** two contexts checking interleaved — cooperatively on
   Gforth 0.7.3, as threads on 1.0 — give the serial verdicts and
   environment (ADR 0009 step 3); a check started before a slot it needs is
   final ends *invalid*.
10. **Planted faults** (plan task 1.4.2), each of which must be caught:
    publishing an *unknown* outcome; marking final before writing the
    record; skipping the N2 re-check; accepting a handle with `d ≥ i`;
    dropping a dependency's axiom bit; reading a slot that is not final.

## Consequences

- The first checker needs: store marks (task 1.1.3), the slot table and
  dependency lists, the scan of E5, a digest helper for tests, and the
  publisher's re-check. In phase 2 the scheduler is a loop over the input.
- ADR 0006 stays the contract. Its sentence that theorems are never
  unfolded is not relied on here (fact 6); phase 4 settles it (G5).
- The untrusted experiments that hold *unchecked* candidate signatures
  (`src/kernel/mixed-signature-probe.fs` and its index token,
  `src/core/generation-handles.fs`) are not the environment. Once the
  environment exists, acceptance never consults them; task 2.2.2 retires or
  repurposes them.
- Plan section 6.11's "a job records the published count when it starts"
  becomes "a job is bound to its own slot number and reads only final
  slots below it": the same guarantee without making every job wait for all
  earlier declarations.

## Rejected alternatives

- **Copy accepted terms into a separate environment store.** Two copies of
  every term, and a copying mistake could store a different claim from the
  one checked; a re-comparison would then be needed. Keeping the input
  unchanged is simpler (E1).
- **Lean's persistent maps for snapshots.** They allow branching
  environments, which Lean's elaborator needs (fact 2); the checker needs
  one history, and write-once numbered slots give every snapshot for free.
- **A published count: publish strictly in input order and let each job
  read below the count at its start.** Also deterministic, but one slow
  declaration would hold back every later check that needs anything after
  it.
- **Publish in the order checks finish, numbering by completion.** Fast, but
  numbers, handles and receipts would depend on timing.
- **Speculative checking** against declarations not yet accepted, accepting
  all of them only when the whole chain passes (the scale assessment's
  closure pass). It would make "accepted" rest on a second mechanism, a
  [bypass] risk, before any measurement shows it is needed (G9).
- **Locks on every read.** Unneeded for write-once data, and they serialise
  the hot path (ADR 0009).
- **Resetting or rolling back the environment.** Brings back stale handles
  and generation counters; a new environment is cheap.
- **Checks writing their own results into the environment under a lock.**
  More writers and harder review than one publisher.

## Amendment 1 (2026-11-02): after the independent review of v0

Approval status: accepted 2026-11-03, gate: kernel, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Gate answers and working guidelines (2026-11-03)"; the entry approves checked environment v0, ADR 0012 with Amendment 1

The independent review of the first implementation (plan task 2.2.2,
`src/kernel/environment.fs` and `env-publish.fs`) found two faults and
several gaps. The changes below are stricter than, or clarify, the design
the owner accepted; they leave its status unchanged. The owner is asked
to confirm item 3.

1. **The publisher's name re-check (E4 step 1).** The design said "no
   accepted slot below `i` has the same name". That let an ok claim
   through when an earlier declaration of the same name was *undecided*
   or *unsupported*, where the check's own N2 lookup (E5) gives *unknown*
   or *unsupported* (K5): Lean may have accepted that earlier declaration
   and would then reject this one as already declared. The re-check now
   requires every same-named slot below `i` to be final and *rejected*,
   exactly the case in which the check's own N2 lookup says ok. A claim
   that fails it is a fault in LeanForth and is recorded as *invalid*.
2. **Replacing the context after a `THROW` (G-P6), also in the serial
   driver.** A `THROW` in a check can leave a context's state
   inconsistent (for example, walk frames still marked busy). The
   declaration is *invalid*, and the context is *spent*: it can begin no
   further check, and is freed and replaced rather than reused. In v0 the
   input is per context (E1, `src/core/input.fs`), so the serial driver
   gets a replacement from a maker the caller supplies, which must load the
   same input; the environment's input fingerprint (item 4) refuses any
   other. The driver frees the contexts it made and never frees the
   caller's. A parallel scheduler does the same at the job boundary. Once
   the input is a shared tier (plan task 7.2.1) the maker needs no reload.
3. **K5's tie-break (E5).** When the earlier declarations of a name
   include both an *undecided* and an *unsupported* one and none is
   accepted, a use of the name, and N2 on it, give *unknown*, whatever
   their order. This is the cautious choice: *unknown* says that more work
   might decide the question; neither answer is ever accepted.
   Recommendation to the owner: confirm unknown first.
4. **The input fingerprint: purpose and limits (E1).** Because the input
   is per context in v0, an environment records a fingerprint of the input
   it was made over, and is usable only in a context whose input is intact
   and has that fingerprint. The fingerprint covers every input store's
   records, identities, count and generation below its mark, and, since
   this amendment, the name bytes and their count (before, two inputs
   differing only in the text of their names had the same fingerprint).
   It guards against mistakes, such as checking in a context that loaded
   another input; it is not a defence against forgery (its FNV-style
   mixing is not a cryptographic hash, and two inputs can share one). It is
   computed once, when loading ends; later changes to the input are caught
   by the store marks as far as counts and identities show, and by the
   tests' digests, never by the fingerprint.

The same review led to further implementation fixes that change no rule
of this design: only the publisher's entry may publish, and environments
are made, chosen and freed only outside jobs (G-P1); a check that begins
another declaration is a fault; results and handles are read within the
check's snapshot (G-P4); a pool that cannot be marked is a fault; and the
test-only fault-injection hook is compiled only into tests.

**Clarifications after the second review round (2026-11-02).** The
independent review of those fixes found no path by which a failed check
is published or read as accepted, but guard gaps. The guards below close
them. Each is a clarification of how the implementation keeps G-P1 to
G-P6; none adds or changes a rule of this design.

5. **The check owner (G-P1).** A check that the serial driver runs is
   inside the one-writer rule just as a job is: it holds an owner token,
   `context-check-owner` (`src/lib/context.fs`), that no job and no
   context has, so every guard that refuses a job refuses it too. Inside
   such a check nothing publishes, steps, runs, makes, chooses or frees an
   environment or a context, and the task's context and token are
   restored afterwards, as the job pool does for a job.
6. **The balance check (G-P6).** A check's stack effect is `( -- )`. The
   serial driver checks, as the job pool does for a job's word, that the
   stack depth and the cell right below the check (a copy of its
   declaration's number) are unchanged when it returns; otherwise the
   check counts as one that threw: the declaration is *invalid* and the
   context spent. The driver's own check word and maker wait on the return
   stack meanwhile, out of reach of a word with a wrong stack effect.
7. **Validating the maker's context (G-P6).** After a `THROW` the serial
   driver adopts a replacement only if it is a context, idle, neither the
   main nor the current one, and not spent, and only a maker that leaves
   exactly its two results; it checks this before freeing anything.
   Refusing spent contexts protects the caller's, which the run leaves
   only after a check threw in it. Any other answer stops the run.
8. **One entry for schedulers (G-P6).** A parallel scheduler hands a
   job's candidate over through one word, `lf-env-hand-over-job`, which
   records the job's `THROW`, checks that the snapshot is still of the
   job's declaration, and then hands over, so that neither step can be
   forgotten.
9. **Internal words (G-P1; coordinator decision).** Until a word list
   hides the internal words (plan task 1.1.7, the planned ADR 0010), each internal
   word that writes shared state refuses inside a job or a check by a
   `THROW`, which the job's or the driver's `CATCH` turns into an
   *invalid* declaration and a spent context; the scheduler's readiness
   test says *not ready* there.
10. **A fault after the final mark (E4).** A `THROW` that arrives after
    the final mark (only an asynchronous one can) leaves the published
    slot and its dependencies as they are; a publication that ends
    without a final slot is *invalid*, recorded, and undone like a
    `THROW`.
11. **What the fingerprint records, and a spent main context (item 4,
    G-P6).** The fingerprint covers the input stores' identities and
    generations, so it records how the input was loaded, not only what it
    holds: a context that loaded the input twice can be continued only by
    one that did the same. A context in which a check threw stays spent;
    the main context, which can never be freed, then serves no further
    check for the rest of the program.

**Clarifications after the third review round (2026-11-02).** The
independent review of those guards again found no path by which a failed
check is published or read as accepted. It found internal words that
could still change a final slot from inside a check, a maker's answer
validated outside the driver's `CATCH`, and a run that could answer *ok*
in an environment the maker had switched away from. None of the changes
below adds or changes a rule of this design.

12. **A final slot never changes (E4, G-P1).** The words that undo a
    publication, end one, and mark the pool refuse inside a job or a check
    like every other internal word that writes shared state (item 9).
    Undoing a final slot aborts, outside a job too. A slot that is undone
    is left not final with outcome *invalid*, so that no interleaving of
    an undo with a final mark can leave a final slot that reads *ok*.
13. **The maker's answer (G-P6).** The serial driver checks the context
    a maker gives under its `CATCH`: an address that cannot be read is
    refused like any other wrong answer, and the run stops with
    *invalid*, freeing the contexts it made and returning to its caller's.
14. **The run's answer (G-P6; coordinator decision).** The serial driver
    answers *ok* only when, at its end, the environment it started in is
    still current and every slot is final; a maker that leaves another
    environment current, or none, stops the run before any check runs
    there. The coordinator also asked to run the maker under the check
    owner token; that token refuses `context-new` and `context-use`,
    which a maker needs, so the maker instead keeps its caller's token and
    is documented as trusted harness code (item 15).
15. **Threat model.** The check is [kernel] code under review: the
    environment's guards are defence in depth against its bugs, not a
    defence against a hostile check in the same image. The maker and the
    scheduler are trusted harness code. `docs/programming/CHECKED_ENVIRONMENT.md`
    (*Threat model*) lists exactly which misuse by each is detected and
    fails closed, and which is not; reviews judge the implementation
    against that list.

**Clarifications after the fourth review round (2026-11-03).** The
independent review of those changes again found no path by which a
failed check is published or read as accepted. It found that a check
could still claim and release contexts, and gaps in the threat model, a
test and the docs. None of the changes below adds or changes a rule of
this design.

16. **Claiming and releasing contexts (G-P1).** Inside a job or a check,
    `context-claim` gives false and `context-release` aborts, as the
    words that make, select and free contexts already refused there.
    Before, a check could claim an idle context with its own token and
    select it, release another job's context, or claim the serial run's
    home context after a `THROW`, so that the run threw to its caller and
    the home context could never be freed. The job pool claims and
    releases only outside jobs, so it needs no unguarded copy.
17. **Library words on an environment's addresses (threat model).** A
    check that applies a library word, such as `store-rollback`, to the
    environment's pool and the publisher's mark writes outside its own
    context as a plain store does, and no guard sees it: the pool
    shrinks, a later publication overwrites an accepted slot's
    dependencies, and the run still answers *ok*. It is listed with the
    other undetected writes. A possible follow-up, not implemented: the
    run's end could check that each accepted slot's dependencies lie
    within the pool.
18. **Slots not yet published (E2).** A new environment's slots start not
    final with outcome *invalid*; before, they held 0, which is *ok*.
    Nothing read the outcome of a slot that is not final, so no result
    changes; the change removes an *ok* that a mistake could read.
19. **The maker's answer (item 13).** An address that cannot be read is
    refused only where the host turns the memory fault into a `THROW`,
    as Gforth does; Forth-2012 leaves reading such an address undefined.
    The run frees the contexts it made, never one a maker gave that it
    refused.

**Clarifications after the fifth review round (2026-11-03).** The
independent re-review of those changes found nothing that blocks and
again no path by which a failed check is published or read as accepted.
It found three low gaps between the code and its documentation. None of
the changes below adds or changes a rule of this design.

20. **The scheduler's entry inside a check (G-P1, item 8).**
    `lf-env-hand-over-job` refuses inside a job or a check before it
    does anything else. Before, called there with a nonzero ior, it
    recorded the `THROW` and spent the check's own context before the
    hand-over refused, where the documentation promised "refused,
    nothing changed".
21. **The maker's owner token (G-P6, item 15).** The serial driver
    restores the caller's owner token after the maker, as it restores the
    current context; before, a maker that left another token selected
    made the run abort to its caller with that token still selected. The
    threat model now names two misuses that are not detected: a check
    that stores into its owner token, `lf-owner`, which every G-P1 guard
    reads (0 switches them off until the check returns), and a maker that
    frees a context the run uses (its caller's or the current one), after
    which the run reads or selects freed memory.
22. **Claiming inside a job (item 16).** `context-claim` tests whether it
    runs inside a job or a check before it reads the address it is
    given, so there it gives false for any address, as documented,
    instead of a memory fault for one that cannot be read.

## Amendment 2 (2026-11-11): the parallel scheduler

Approval status: accepted 2026-11-12, gate: kernel and runtime, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Approval round of 2026-11-12"; the entry names S7 (check --jobs N) (gate recorded 2026-11-12 night: kernel and runtime, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Approval round of 2026-11-12, night (approval pack)")

E7's scheduler is built (`src/kernel/env-schedule.fs`, plan task 7.3.1;
`check --jobs N`, default 1; [kernel] [runtime] review pending). It adds
no typing rule and changes no verdict; how it keeps G-P1 to G-P7:

1. **Workers (E1, G-P6).** The input was per context: each of N
   worker contexts was fed the same sealed stage. Since 2026-11-11 (ADR
   0016 Amendment 2, the shared input) the workers read the driving
   context's fed input in place, as E7's table has it (shared, written by
   the importer before tasks start, read by all), keeping only their own
   scratch, caches, memos and marks; each must still have the run's
   input fingerprint (`cli/check-run.fs`). A check is a job of the job
   pool; `lf-env-begin` runs in the worker's context in the driving task
   before the job is submitted, and after the job the driving task, with
   the worker's context selected, calls `lf-env-hand-over-job`, rolls the
   scratch back and keeps the facts, as `lf-env-step` and the serial
   command line do (G-P1: one writer, outside every job). A worker in
   which a check threw is freed and replaced. When the workers cannot all
   be made (no heap, or a driving context whose stores were used before,
   so that a new context's input has another fingerprint), none is kept
   and the run is the serial one.
2. **Readiness (G-P5).** Before any check, each declaration (a block as
   its first member) gets a readiness set: the earlier slots of every name
   its check may look up -- constants and projections' structures in its
   type, value and recursor rules, its inductive data's names, its own and
   its block's members' names, and the names the checker looks up itself
   (`Nat`, `Bool`, `Char`, `List`, `String` and their constructors, `Eq`,
   `Eq.refl`, the quotient's names, the allowlisted axioms) -- and of every
   earlier type whose generated recursor may hold such a name. A
   declaration is handed out (lowest first) once its whole set is final,
   and then `lf-env-ready?` must also hold for each of its names; a
   refusal is a fault of the plan (counted; the declaration then waits for
   every earlier slot).
3. **In time (G-P5, G-P7).** A name a check meets only after unfolding a
   definition is in no set. So `lf-slot-final?` notes, in the candidate,
   every slot of the current environment below the check's declaration
   that it finds not final (`lf-env-early?`), whatever word asked. A check
   that noted one is never handed over: it is rolled back and run again
   once every earlier slot is final. The publisher also refuses a claim of
   ok from such a candidate after its re-checks pass (re-check part 9,
   `lf-recheck-early`): a serial run never makes one. So every check that
   is published read only final slots, which are the serial run's (G-P4).
4. **Independence.** A check begins in a context rolled back to the
   input's marks with empty caches and memos, so its verdict, diagnostic
   and fuel do not depend on which checks its worker ran before. One memo
   did outlive its check (the level scope memo of `level-compare.fs`, a
   fuel difference of 1-8 units in 63 of 9,202 declarations); it now lasts
   one check (ADR 0009 Amendment 2).
5. **Stops (G-P6).** The serial run stops at the first declaration whose
   check throws or whose publication fails. The parallel run stops handing
   out declarations after the lowest such one, finishes every earlier
   one, and the command line keeps only the serial run's part (the later
   kept facts cleared, the steps begun set as the serial run's).
6. **Order and memory (G-P2).** The verdicts are printed from the slots
   after the run, in file order. A publication happens in the driving task
   between jobs; `job-submit`'s lock orders it before every check handed
   out later. A check may read a slot published while it runs only after
   reading its final mark, whose fields were written first; x86-64 keeps
   stores and loads in program order, a weakly ordered host would need
   barriers (not done; the parallel host is Gforth 1.0 on x86-64), and item
   3 catches a slot read before it is final.

**Measured** (2026-11-11, `check --fast --json`, a 10-core WSL2 machine
shared with other agents' runs; [COMMAND_LINE.md](../user/COMMAND_LINE.md#parallel-checking---jobs)):
all of `Init` (59,349 declarations, all accepted) checks in 1,136 s
serially and 536, 334, 374, 183 and 209 s with 2, 4, 6, 8 and 10 workers
(the 6-worker run met the heaviest outside load), every JSON report equal
to the serial one but for `measured`; peak memory 543 MB serially, about
210 MB more per worker; feeding is serial, about 2.5 s per worker. The
first sixth of Mathlib (119,472 declarations) with 8 workers: 1,130 s
wall (check 1,025 s, CPU 7,303 s, feeding 9 contexts 64 s), peak 7.8 GB;
119,374 accepted, 96 unknown, 2 exhausted. No serial run of the same
build was made for it (a serial run of an earlier build, e3399df, took
8,685 s to check on the same machine).

Planted faults, each caught: every declaration handed out at once
(readiness refuses), readiness skipped too (the in-time witness reruns
them, the output stays the serial one), early checks handed over anyway
(the output differs: caught by the comparison), facts kept in the order
checks ended instead of file order (caught by the comparison), a check
that writes a shared cell (the dictionary check), and a check that throws
(the run stops where the serial run stops, the worker replaced). Tests:
`tests/cli/leanforth.fs`, `tests/cli/test_leanforth.py` (`Jobs`),
`tests/core/contexts-main.fs`, `tests/core/environment.fs`,
`tests/lib/task.fs`.

## Reproduction

The Lean files were read from
`https://raw.githubusercontent.com/leanprover/lean4/v4.35.0/` on 2026-11-02
(`git ls-remote https://github.com/leanprover/lean4 refs/tags/v4.35.0`
shows the commit above). SHA-256 of the files not listed in ADR 0011:
`src/kernel/instantiate.cpp`
`42527c96f4053fb3cbf4c26fbd544b1c4e0399e5c41b0fd792935d1d42f8916a`,
`src/Lean/Util/CollectAxioms.lean`
`64f340d42f18c51ee83527f03fa69cc26415dd71dcf7fe71031b7760be90007d`.
No LeanForth test exercises this design yet; the Lean-side evidence for
the first checker is `make reference-first-checker` and
`make reference-binder-domains`.

## Amendment 3 (2026-12-19): the input grows a step at a time; visible sets (slice 6a1, plan 8.2.1g)

Approval status: accepted 2026-12-21, gate: kernel, [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "The kernel's input may grow during a run; Lean's relaxed mode for unsafe and partial (2026-12-19)" for building it, and section "The growing kernel input may merge, and `check --olean` stays (2026-12-21)" for the merge, on condition of the full tests, which passed on 2026-12-22

Approved to build by the owner on 2026-12-19 (`docs/project/OWNER_DECISIONS.md`, "The kernel's
input may grow during a run"); the merge still needs the owner's sight of the evidence below and an
independent review of the exact change (the gate of `AGENTS.md`).

**What changes.**

- **E1 (storage).** The input may be a *session*: a sealed base (Init's snapshot, or any staged and
  sealed export) and one open tier of names, levels and expressions over it (import/stage-session.fs's
  `stage-session`), as Lean's `SMap` keeps `map₁` (imported) and `map₂` (local)
  (`src/Lean/Data/SMap.lean:36-41`). A step adds one declaration, or one inductive block whole (Lean's
  `addDecl` of a block, `src/kernel/environment.cpp:225-269`), above the input's marks
  (core/input-session.fs's `lf-input-open`, `lf-input-step`, `lf-input-unstep`); a LIFO mark on the session
  tier moves up at each step, and each check's scratch above it is rolled back after the check, as
  every check's scratch is now. Records below the mark never change. The input's fingerprint is chained:
  the old one mixed with all the step added: its stores' records, its names, the expressions read in place
  and the literals' limbs and bytes. (Until 2026-12-21 the names, expressions and literals were left out
  by mistake: `def c` and `def e` of one body gave one fingerprint. Within one run only, as before: it
  mixes an address and the stores' generations.)
- **No address in a context.** The session's record is a heap block of its own (`kss`,
  kernel/env-session.fs), and the name view keeps a session tier's address or 0, never its own scratch
  tier's: a module loaded later that declares a context member moves the main context (lib/context.fs).
  tests/core/context-move.fs scans the context for such addresses.
- **E3 (snapshots).** The environment grows by the step's slots (`lf-env-grow`), in its
  block while that has room, else in a new block with room for a quarter more, the record copied, made
  current in one cell, the old freed; identity, slots and pools kept, the input's
  new fingerprint bound. A check may carry a *visible set* (`/lf-vset`, `lf-env-begin-in`): every base
  slot and a bit for each session slot; a slot outside it is no read (`lf-env-readable`) and no match of
  a name query (`lf-env-passes?`, `lf-env-match?`). A check with no set (0) reads every slot, which only
  an environment no session step has grown allows: every run outside a session is unchanged, and once a
  step has grown the environment (`lf-envh-grown`) every way to begin a check without a set is invalid.
- **E4 (publishing).** Unchanged rules; `lf-env-step-in` is `lf-env-step` with a set, and a dependency
  outside the set is not readable, so the publisher's re-check refuses it.
- **E5 (finding a constant).** Within a set only. The kernel admits a set (kernel/env-session.fs's
  `kss-set`) only if (i) it holds at most one declaration per name, (ii) it holds every imported
  declaration, (iii) no session declaration has an imported name, and (iv) every name lookup recorded
  when a session declaration was checked gives the same answer in the set (ADR 0020's I1.3, the test for
  reusing a verdict, asked again with `lf-env-replay` at the slot's limit, at its block's first for a
  member). An inductive block counts as one declaration: all its slots or none. Only accepted slots join
  a set; rejected and abandoned slots stay final in the log, outside every later set. A set is a number,
  never given twice; `kss-add` takes only the number of a set that passed the rules and was not freed.

**B1: the first version was unsound (2026-12-21).** It had a set 0, "every slot", which `kss-add` took
without asking the rules. The kernel review proved `forall p : Prop, p` with it, no axiom used:
`P : Two -> Prop`, true at `Two.first` and false at `Two.second`; in one branch `c := Two.first` and
`d1 : P c`, in another `c := Two.second` and `d2 : P c -> forall p, p`; then `bad := d2 d1` with the set 0.
Each of the five steps is right in its own set. In `d2 d1` the two types are the one stored term `P c`, so
the kernel compares them without looking `c` up and never meets the two declarations of that name. The
design had said that two slots of one name "make every lookup invalid: never a wrong acceptance"; that is
false, since a type can mention a name its user never looks up. No command used a session, so no verdict
reported by LeanForth was affected. The repair is not a guard on that case: there is no longer a set that did
not pass (i)-(iv). In an admitted set `d1` and `d2` cannot both be: only one `c` may be there (i), and
the other's proof recorded the lookup of `c`, which then gives another slot or none (iv). The attack is
`tests/core/session-sets.fs`, with the clash in a definition, in an inductive block, in a name under a base
name, between two and among three branches, and with a right twin that must be accepted. For each it tries
every subset of the steps as a set, and for each admitted one compares every step's verdict with a fresh
session that adds only that set's steps, one after another.

**Asking only what is new.** `kss-set ( addr n like -- set outcome )` is handed an admitted set `like` of the
caller's choice: the last set of the line the new one grew from (the library's, or the user's branch). The
rules are asked only of the slots from `from` on, the first slot where the new set B and `like` = A
differ, taken back to its inductive block's first slot. Below `from` they need no asking:

1. A and B hold the same slots below `from`; a slot is final when it joins and is never changed.
2. A block's slots lie side by side and `from` is a block's first slot, or the environment's length. So a
   block with a slot below `from` lies below it whole; A holds it all or not at all, and so does B.
3. (i), (iii): two slots of one name, or a slot with a base slot's name, both below `from`, would be in A too,
   which was admitted. A pair with one slot at `from` or above is asked from that slot's side: its name's
   whole chain is walked, older and newer slots.
4. (iv): the lookups of a slot d below `from` are asked with the slots below d (below its block's first)
   that the set holds. By 1 these are the same in A and in B, so the answers are A's: the recorded ones.
5. Each slot joins once and only if accepted: asked for every slot of B, every time.
6. By induction A itself passed the rules as if asked in full.

`like` = 0, or a set since freed, asks everything. So a wrong or missing `like` costs time and never changes the
answer; the kernel remembers no line of its own (a difference in form from the review's proposal, which had
it remember the last set of two lines). `tests/core/session-sets.fs` admits every subset with every admitted
set as `like` and with 0, and the answers are equal.

**Growing a set and freeing the pools' old blocks (proposed 2026-12-22, with [ADR 0025](0025-library-checked-once.md) D11; not
part of the approval above).** `kss-set-grow ( set first n -- set' outcome )` adds the slots of the last step to an admitted set, for a
caller whose set takes every step in turn. `first` may not lie below the length the set covers, so the points above hold with
`from` = `first`: nothing below changes, and only the new slots are asked (i)-(iv). A refused growth takes the new slots' bits out
again, as they would lie below the next `first`, where no rule is asked. And once a session step has grown the environment, a pool
that grows (`lf-pool-grow`) frees its old blocks at once instead of with the environment: they were kept for parallel checks, and a
session's input is lent to no other context; growing already frees the environment's own old block. Every reader takes a pool's
address anew (`lf-env-pool`, `lf-env-looks`), and a slot holds places, not addresses. Neither changes what is accepted.

**Lean.** Lean never meets the cases the rules refuse: one constant per name (`SMap.insert`), a
declared name refused (`containsOnBranch`, `src/Lean/AddDecl.lean:135`), and branches that meet only
by checking a declaration again (`replayKernel` calls `addDeclCore`,
`src/Lean/Environment.lean:2594-2615`). So a set that breaks a rule is refused, never repaired.
Differences from Lean's `Kernel.Environment`: the session keeps every slot (Lean drops a failed
branch's environment; here its slots stay, outside later sets, measured below); `replayKernel` checks
with no fuel limit (`addDeclCore 0 0`), here every check has the run's fuel.

**Measurements (2026-12-19, gforth-fast, this machine).**
- M1: the design's shape fits with no third tier: the session tier serves as the name view's tier and
  the term view's second source (core/names.fs `lf-name-session`, core/terms.fs `lf-term-session`,
  2^22 expression numbers reserved above the base so the store's own records keep theirs).
- M5: `check --resources --snapshot init-eqns.lfsn tests/author/07-add-comm.lf`: 14.7 s wall, 663 MB
  peak (the snapshot alone 12.2 s, 656 MB); 78,996 declarations, 13.2 M term nodes, 345,314 names.
- Cost on whole runs: `check --jobs 1` of whnf-slice.ndjson (400 declarations), interleaved, check
  seconds old 0.458 (mean of 4), new 0.474: about 3 %, inside the run-to-run spread.
- M3, time per add over a 6-declaration base: 146, 140 and 149 µs per add at 10, 100 and 1,000 session
  declarations (flat); memory about 1.3-1.7 kB per kept slot (peak RSS 22.5, 23.8, 25.5 MB at 0, 1,000,
  2,000 adds).
- M2 and M3 over Init (2026-12-21, gforth-fast, the 78,995 declarations of an Init snapshot, other work on
  the machine): a check's scratch rolled back in 6.7 µs, after 1,000 adds 6.3 µs; a step staged, fed and
  given back in 0.25 ms, after 1,000 adds 0.19 ms; an add 0.52 ms (11th to 100th) and 0.36 ms (101st to
  1,000th), the first ten 5.1 ms each on average, one of them moving the environment's 78,995 slots to a
  block with room to spare (copying at every step had cost 19-29 ms an add); peak memory 664 MB.
- M4 (2026-12-21, gforth-fast, small definitions with two or three constants, other work on the machine; two
  lines alternating, three library steps to one user step, each step with a new set; one run of the table,
  another gave 0.063, 0.264 and 0.835 ms):

| session slots | a new set, given its line's last | the same set with every rule asked | the add itself |
|---:|---:|---:|---:|
| 1,100 | 0.07 ms | 15 ms | 0.28 ms |
| 8,100 | 0.36 ms | 99 ms | 0.27 ms |
| 25,100 | 1.1 ms | 518 ms | 0.51 ms |

  What still grows with the session is point 5 (a bit read and set for each slot listed) and the comparison of
  the bits, 64 slots a step. 1,328 library steps, each with a new set: 0.06-0.09 s for all the sets, against
  0.27-0.40 s for the adds (three runs). A branch that drops an early slot pays for every slot after it.
- Not incremental: rule (i) walks every slot of the asked slot's name, so a set that holds one of
  thousands of `example`s walks them all once (0.74 ms at 5,000, measured by the review of 2026-12-21).

**Rejected alternatives.** A third tier for a check's probes (the session tier serves); dependencies as
the admission test (aside queries record none: only the lookup list says what a verdict read);
repairing a set (Lean never builds one, so the kernel only refuses); deleting rejected slots (a new
rollback rule; their memory is measured instead); a set 0 that joins every accepted slot under the rules
(once two branches exist it can only be refused, and it would hide the choice from the caller).

**Limits.** A session is serial: `lf-input-pristine?` refuses to lend a session's input to another context
(workers read the context's tier only), so `--jobs` does not apply to it. A name nobody declared makes a step
invalid with no slot; one that only another branch declared is found missing by the check: rejected, with a
slot. So those two outcomes depend on branches since left, an acceptance never. A step with an
`mdata` record that a check reaches is unsupported, as in a whole run; exports leave `mdata` out by
default. Three more the caller must know (the re-check of 2026-12-21, R2-R4):

- *A dependant of an unsupported or unknown declaration is rejected.* A set holds accepted slots only, so
  the check misses the constant, where a run of the whole file answers unsupported or unknown. The caller must
  remember its declarations that were not accepted and report such a step as not checked, never as wrong or
  refused by Lean.
- *The name of a declaration that was not accepted is free again*, that of a skipped unsafe one among them; the
  whole run refuses a later block of that name. Not unsound: no set holds the first. Lean's elaborator refuses the
  second name before its kernel sees it, and so must the caller.
- *A producer writes only what its declaration reaches.* A constant nobody declared refuses the step even in a
  record nothing uses. So `Quot.lift` alone, whose type names `Quot`, is refused in a session where no step declared
  `Quot`, as in an export without it; the four quotient records go in Lean's order. (Once `Quot` is declared on any
  branch, a set of `Eq` and `Quot.lift` without it is admitted: any one quotient record holds all four names, as Lean's
  one `quotDecl` does, so a user's own `Quot` is rejected there.)

The first caller is `leanforth elab` (slice 6a2, 2026-12-22).

**Evidence.** In `make test-environment`: `tests/core/env-session.fs` (outcomes of an add, the session as
before after a refused one, each rule, the design review's attacks Q1 a-f, a heap refusal sweep);
`session-sets.fs` (B1 and its variants, above; unknown and unsupported adds; sets freed, blocks);
`session-refusals.fs` (each guard refusing, each part of a step's fingerprint, heap refusals of steps, sets and
openings); `session-random.fs` (600 steps in one session, a part of them starved of heap or fuel, each other
one equal in outcome, lookups, dependencies, axioms and fuel to a session of its own); `context-move.fs` (no
address in the context). `tests/author/test_stepwise.py`: library files' declarations one at a time against
the whole run. Planted faults: `tests/mutants/faults.d/session-6a1.toml`, one for each rule, for each step of
the shorter asking and for each guard.

## Amendment 4 (2026-12-23): questions of Lean's code, always rejected (plan 9.4.9zj)

Approval status: proposed; in force: no change of what is accepted, so no approval gate; reported to the owner 2026-12-23

**Why.** Lean's elaborator asks its kernel three questions about terms that are no declarations:
`Lean.Kernel.check` (the type of a term), `Lean.Kernel.whnf` and `Lean.Kernel.isDefEq`. The kernel here checks
one candidate declaration in one slot. A question is therefore asked in a slot of its own, and a slot of a
session need no longer be a declaration's.

**The rule.** *A question's slot always ends rejected, and one word says so.* The check word that a session is
given (`kss-ready`) is a dispatcher in `src/bridge/session.fs`: when a question waits it takes it, clears the
place it waited in, runs it, and then ends the check with `rejected`, whatever the question found, as the last
thing done. When none waits it is `lf-check-declaration`, unchanged. The code of the questions
(`src/bridge/ask.fs`) never ends a check. No file of `src/kernel` changes.

**A second reason for the same outcome.** The question is written as a theorem whose stated type is `Prop` and
whose value holds the term. Were the dispatcher ever to miss it, the ordinary check would reject it: a
theorem's type must be a proposition, and `Prop` is not one.

**What a question may not leave behind.**

- No accepted slot, no slot that a later set can hold (`kss-set` takes accepted and relaxed slots only, and a
  theorem is never relaxed), and no slot that a report, `--json`, `--compare` or the second check of a
  `module` file shows. The slot has no owner.
- No answer read from an outcome: the outcome is always the same. The answer is a Lean object left in a cell
  that is cleared before the question; an empty cell means that a limit was met.
- Nothing in the first check's map of what each name means, and no session base made from an environment that
  a question brought and that has no quotient.
- **A question changes nothing for a later declaration**: with the question or without it, a declaration gets the same
  verdict. So a question is asked over the imports of the file alone. Lean code can make an environment of the same objects with
  one constant changed; what the kernel found over it would then be held against an honest import (review of
  2026-12-23, M3: a right theorem was called rejected). An environment whose map of the imports is not the file's gets no answer (but
  for a term without constants), a constant that the file neither imported nor declared is refused before it is
  written, and what a refused question had met is forgotten. Only what the kernel itself refused of the file's own imports is remembered, as after
  a declaration. The hidden constants of a `module` file are looked for in the modules that the file imported, whoever
  asks first. Tests: `tests/bridge/ask.fs` ("A question changes nothing for a later declaration"), `tests/bridge/recheck.fs`,
  and the cases `kernel-asked-of-another-constant`, `kernel-asked-of-a-forged-import` and `kernel-asked-first` of `tests/elab/modules.txt`.
  Two limits, neither of which can end in `rejected` or accept anything: the room a slot takes, and, in a `module` file, a declaration with the name of a
  hidden constant that a question needed, which is not supported, as after a declaration that needed it.
- No exception hidden: a THROW out of a kernel word breaks the session as before. Only the conversion of the
  answer into Lean's objects, which is no kernel code, may fail by itself.

**What stays.** The slot itself with its lookups (a session keeps every slot, Amendment 3), and the imported
constants the question needed, which were checked as for any declaration and count among the imported ones.

**Trust.** The answers go to Lean's elaborator, which is untrusted. A wrong answer can make a file fail or
take another way; it cannot make a declaration valid, since each one is still checked in a slot of its own. A
question that cannot be answered gives an exception to Lean's code, a line in the report and the status "not
decided", never a made-up answer. An answer that may lack an `mdata` node of Lean's, which the kernel's stores do not
keep, is given with such a line and that status; so is an error of `check` that can be another than
Lean's: a refusal by the kernel itself, whose terms Lean's exception has, and a fault that the audit finds below the term's root,
where Lean can come to another one first (2026-12-23, after the done check and the review: these were given as Lean's own, unsaid,
and a file could act on them). An `mdata` around nothing but a parameter of a constant or a local variable of the question's own term is
told like any other since the second done check of that day; so are, since the [review](../development/forth-reviews/2026-12-23-survey-gaps-mdata.md)
that listed every way in which an answer can differ, a `have` (the stores keep no nondep flag), the type of a `fun`'s variable or of a
field that comes out of its binder, and metadata that stops a reduction of Lean's (`cheap_beta_reduce`).

**Rejected alternatives.** A kernel entry that answers without a slot (a second way into the kernel beside the
publisher); a definition whose missing type is filled in (it could be accepted); an answer read from the
diagnostic.

## Amendment 5 (2026-12-23): no other task runs while the kernel is at work (plan 9.4.9a)

Approval status: proposed; in force: no change of what is accepted, so no approval gate; the owner is told with the slice

**Why.** The session and the bridge's records are one per context, and Lean's tasks share its one thread. A task that ran
inside a check could add a declaration there. Nothing excluded it; the stacks of their own that waiting tasks are to get
([SUSPENDABLE_TASKS.md](../design/SUSPENDABLE_TASKS.md)) would make it easier.

**The rule.** *From the first step of an entry into the kernel to its last, no other task runs.* The entries are an add
(`guarded`), a question once it has its Environment (`questioned`) and the whole second check of a `module` file (`recheck`). Each runs in
`unswitched` (`src/rt/tasks.fs`), and so must every new one.

**How it is held.** While `unswitched` runs, a wait for an unfinished task is refused before the task leaves its queue, a look
only reads, and a `sync` task is queued instead of run. Apart from these, the count of tasks run and the running task are
compared before and after. Either alarm sets a cell that nothing clears, and the report asks for it first: status 5, no verdict of
the file, also when Lean's code or the bridge caught the THROW.

**What it does not change.** No verdict, and no order of tasks outside a check but one: a `sync` task that the kernel's own freeing of a
promise wakes runs at the next wait, not at once. Woken after the task manager has ended, for example in the second check of a `module` file, it
never runs; no verdict rests on that, as the elaboration is over and Lean's own program would have ended. A wait inside a check that could never have ended
gave status 2 and gives 5 now. No Lean function that the bridge calls inside a check waits for a task.

**Rejected alternatives.** Records saved and given back around each task (a session cannot be); a refusal of the inner add (it
is a right declaration, and Lean accepts it); the count alone (it tells of the harm after it was done).

## Amendment 6 (2026-12-28): one question for a walk that only reads slots (plan 9.4.9zzr)

Approval status: proposed; merged with the owner's yes of 2026-12-28 to the speed steps ([OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Kept proofs, module files, the converter and faster runs merged (2026-12-28)"). No change of what is accepted, so no approval gate

**What changes.** A slot is read only in an environment that is live and whose input is intact (Amendment 1, item 4). Outside a check, each read asked that anew. Two walks
that only read slots now ask once before and once after: the replay of a slot's recorded look-ups, and `elab`'s walk from a declaration to its axioms. Between the two
questions a stamp in the candidate stands for the answer, compared with the environment's address, its identity and the input's fingerprint at each read.

**The rule.** *The stamp is held by `lf-env-steady` for one word alone and falls when that word ends or throws; no word run under it may run Lean's code, change the input or make a
slot; and what a broken input or environment could have spoiled is asked for again before anything rests on it.* The events, one by one, and why each is harmless:
[KERNEL_VALIDITY_CHECKS.md](../design/KERNEL_VALIDITY_CHECKS.md), slice 1b.

**Axioms that cannot be read are a fault, never "none".** Every report that tells a declaration's axioms, or "NOT PROVED", ends with status 5 when the bits of an accepted
slot cannot be read, or when a slot cannot be read of which it is not known whether it was accepted (`decl-axioms`, `src/cli/tally.fs`).

**What it does not change.** No verdict, count of steps or message. A store of ours broken in the middle of such a walk is found at its end, not at the next read.

**Rejected alternatives.** The stamp for a whole view (`elab`'s view lasts for the report, in which Lean's code runs); a flag that a caller sets and clears (a THROW would leave it).
