# Independent kernel review of slice 6a1 (tr-6a1-fin, head c152c23a, base 9b6ba52f), 2026-12-21

**Verdict: do not merge. The session accepts a false statement** (finding B1). The visible-set rules (i)-(iv) held in
every attack I made on an *admitted* set. The hole is the set 0, "every slot", which skips all four rules.
All work was done in a copy of the head (`git archive`); nothing in the worktree was changed or built.

## B1 (blocking, soundness): `kss-add` with set 0 after a branch accepts False
- Where: `src/kernel/env-session.fs` `kss-set-ok?` (`?dup 0= if true exit then`), used by `kss-add`; the header
  (interface, "set (0: every slot)") and ADR 0012 Amendment 3 (E3, "The set 0 is every slot") state it as intended.
- Reproduction (base `tests/cli/inductive.ndjson`; run on gforth-fast and Gforth 1.0, same result):

| Step | Set | Outcome |
|---|---|---|
| `P : Two -> Prop := fun x => Two.rec (forall p, p -> p) (forall p, p) x` | base only | accepted, slot 6 |
| `c : Two := Two.first` | {P} | accepted, slot 7 |
| `d1 : P c := fun p h => h` | {P, c(7)} | accepted, slot 8 |
| `c : Two := Two.second` | {P} | accepted, slot 9 |
| `d2 : P c -> (forall p : Prop, p) := fun h => h` | {P, c(9)} | accepted, slot 10 |
| **`bad : forall p : Prop, p := d2 d1`** | **0** | **accepted, axiom set 0 (none)** |
| `anything : Two -> forall p, p := fun _ => bad` | 0 | accepted |

- Why: `d2 d1` is typed from the two stored types, both the one node `P c`. The name `c` is never looked up, so
  "two usable declarations of one name" (`lf-env-decide`) is never noticed. step6-design-v2.md section 2 says that without
  rule (i) two same-named slots "make every lookup invalid: never a wrong acceptance". That is wrong: a type can mention
  a name its user never looks up.
- The rules themselves do their work: the set {P, c, c', d1, d2}, the set {P, d1, d2} and the set {bad} are all refused,
  and `bad` in {P, c, d1} is rejected.
- Exposure: no command calls the session today. The next slice does exactly this mixture: slice-k-design.md section 2 item 4
  has "Library steps use set 0 (every slot)" while user declarations use chosen sets. Its argument (a library constant that
  read a user's name "would fail rule (iv) in every later set") does not cover the step's own verdict, which is what is
  reported as accepted.
- The branch's own test does it too: `tests/core/env-session.fs:178` on (`dep-eq` and later, set 0) runs when two accepted
  `c` and two accepted `example` slots exist.
- Fix: set 0 in a session must mean "every accepted slot, admitted under (i)-(iv)", refused when the rules fail. Prototype
  in my copy (join every accepted session slot to a new set, run `kss-rules?`): `bad` and `anything` become invalid. It
  breaks env-session.fs:178 and part of session-refusals.fs (it allocates and checks at each add), which then need
  sets of their own. The cost is linear in the slots, so slice K's prefix admission should land with it, or the library
  steps should carry a real set. A flag "a set other than 0 was used, so 0 is refused" is cheaper and also closes it.
  Either way: correct the ADR, the header, the design text and slice K; add this table as a test and a planted fault.

## M1 (medium, fails closed): a block step refused half way leaves the session unable to add anything
- Where: `src/import/feed-session.fs` `feed-step-back` does not reset `feed-members` (`src/import/feed.fs:115`).
  `feed-header-record` stores the member count even when the header's own record was refused.
- Reproduction: random steps in one session, some with the k-th heap request refused. At step 2,176 (2,434 slots) the step
  `dep-eq` (an inductive block) was refused as full. `feed-members` stayed 3, and every later add was
  invalid, with `kss-ready?` still true and count, fingerprint, length and intactness as before.
- This breaks the claim "a step refused before its checks leaves the session exactly as before". The refusal sweep misses
  it because in a fresh session no request falls between the header and the last member (my 19-run sweep missed it too).
- No wrong acceptance follows: a later step always starts with a header or an ordinary declaration, and both are refused.
- Fix: `0 over feed-members !` in `feed-step-back`. With it: 4,000 random steps, 48 of them refused, no difference. Test it
  with a refusal at a slab's growth in a long session, or by forcing the fields; add a fault.

## Low
- L1. A base type whose recursor the export leaves out: a session step that uses `T.rec` is invalid ("unknown constant") where
  the whole run accepts it. `generated-name?` (`src/import/stage.fs`) looks for the type in the session's declarations
  only. Seen in tests/core/check-block-cases (`after.*-left-out-then-use-rec`). Real exports hold recursors, so it matters only
  for hand-made bases. Fix: ask the base's names too, or document it.
- L2. A constant that no step has ever declared makes the step invalid with no slot; one declared on another branch makes it
  rejected with a slot. So an outcome depends on dropped branches. Never an acceptance; document it.
- L3. `feed-bits-back` can be removed with no test failing (K14). From reading, a stale bit costs only an extra copy.

## Answers to the brief
1. **Visible sets.** Tried and refused as they should be: both c's; one proof with the other c; dependencies left out;
   `One` without its recursor together with a user's `One.rec`, in both orders (N2 rejects `One` in {One.rec}). Slot order
   cannot matter, as the set is a bit array. Duplicates, rejected and exhausted slots are covered by the branch's tests, which I ran.
2. **Steps taken back.** 4,000 random steps of 18 kinds in the base-only set (accepted, rejected, unsupported, invalid,
   exhausted): each add not deliberately starved gave the outcome, lookups, dependencies, axioms and (if accepted) fuel of
   a fresh session. With refusals the only failure was M1.
3. **Verdict reuse.** By reading: the result caches are emptied when a check begins; the audit, level and reference memos are
   keyed by an epoch renewed at each check; environment.fs's candidate, with its set, is erased by `lf-env-clear`. I found no
   result that crosses from one check, so from one set, to another. The random run agrees.
4. **The next use.** 1,428 steps from 260 exports of tests/ (nested and mutual blocks first), one declaration or block a step,
   set 0, first declaration as base: 230 exports gave the whole run's outcome, axioms, dependencies and lookups. In the
   other 30 a step was refused. I sorted these by file name (17 "left-out") and the endings of the 13 others: every one I saw
   was a refused step, as L1, but I traced only one of the 30. Slice K must not use set 0 as designed (B1).
   A session of 4,588 slots worked. The room of 2^22 expressions was not reached.
5. **Ordinary runs.** My own sample: 90 exports, this head against 9b6ba52f, JSON reports equal apart from times and memory, 30
   of them with `--jobs 2` (exit codes 0: 34, 1: 25, 2: 3, 4: 28). I did not repeat the 654 exports or the Init run. "Same as main"
   is supported for verdicts and reports; it says nothing about sessions, which no command opens.
6. **Unsupported and unknown on an add** (both run, session ready and intact after them):
   - unknown: `S : Type 1 := Type`, then `inductive W : S | mk : W` without its recursor, then a definition by `W.rec`: unknown, slot
     final. A `False` "proved" by `W.rec`: unknown. A definition using that slot: unknown. A set with it: invalid. An unrelated step
     after it: accepted.
   - unsupported: the fixture `one.ndjson` renamed `Mx`, its constructor marked unsafe and its type safe: unsupported, two
     slots. A definition using it: unsupported.
   These should become tests of the branch; the gate asks for them.

## Planted faults (18 of mine; the branch's env-session, session-refusals and context-move tests)
Caught (14): replay's answers ignored; replay at the slot instead of its block's first; slots past the set's length visible;
`lf-env-readable` without the set; the name chain without the set; the set not kept in the candidate; leaf entries kept; binder
entries kept; live end not lowered; name index not unlinked; a throw not breaking the session; level context kept; replay
scratch kept; a key outside the base's names not renamed.
Survived (4): K3 the number of replayed lookups not compared (`kss-replayed?`); K4 a set longer than the input accepted
(`kss-set-ok?`); K14 the copied bits not given back (L3); K17 "asked too early" ignored in a replay (`kss-all-asked?`). I found no
input that turns one of these into a wrong acceptance; K3, K4 and K17 look like second defences. Give each a test
or a comment saying why it cannot be reached.

## Not done
The branch's 22 faults, the tier, `make test`, pinned-Lean comparisons, Init and Mathlib were not run. No session over an Init
snapshot. Quotient records as session steps, a throw inside a check, and forged or freed sets were read or left to the branch's
tests, not attacked. Programs (machine-local): the reviewer's scratch folder gen.py, sw.py, ord.py, mut.py and
`rk/tests/core/atk1.fs` to `atk7.fs`.

## Outcomes (fix round, branch tr-6a1-fix, 2026-12-21; not yet re-checked by the reviewer)

- **B1 fixed** by taking the set 0 away, not by giving it the rules: `kss-add` takes only the number of a set that
  passed (i)-(iv) and was not freed, and an environment that a session step has grown refuses every check with no set
  (`lf-env-begin`, `lf-env-step` and the replay included). The attack and its variants (three branches, the clash in
  an inductive block, in a name under a base name) are `tests/core/session-sets.fs`, over every subset of the steps, with
  a right twin; faults `session-zero-is-every-slot`, `session-no-set-added`, `session-numbers-reused`.
  ADR 0012 Amendment 3 and the header say that the first version was unsound and why this one is not.
- **M1 fixed** (`feed-members` reset in `feed-step-back`); `tests/core/session-random.fs` (600 random steps, a fixed
  sequence) and a block refused at its second declaration in `session-refusals.fs`; fault `session-members-kept`.
- **L1 fixed**: a step may use the generated recursor of a base type, as a whole run does. **L2** documented (header, ADR).
  **L3** tested; fault `session-bits-kept`.
- **Survivors.** K3 tested (one query recorded twice over), fault `session-lookups-uncounted`; K14 as L3. K4 removed: an
  admitted set belongs to this session's environment, and the declarations never fall below a set's length (a step
  is given back only before its slots exist). K17 removed: a replay reads base slots, final since `kss-ready`, and slots
  of an admitted set, accepted.
- **Answer 6**: unknown and unsupported adds, and the session after them, are in `session-sets.fs`.
- Found besides, by the coordinator's trial of the next slice: a step with a new universe parameter and an `mdata` record
  below another term was refused as full (a stale level generation). Fixed; fault `session-renewed-late`.
- The cost of a set (the Forth review's M7): the rules are asked from the first difference to an admitted set the caller
  names. This is a new argument in trusted code (ADR 0012 Amendment 3, "Asking only what is new"): **the re-check should judge it.**
