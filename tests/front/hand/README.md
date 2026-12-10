# Hand-translated Lean proofs

Plan row 9.4.8z20 (owner, 2026-12-04): significant proofs of Lean's own
library, translated into LeanForth text by hand, tactic by tactic, as a
second kind of test beside the generated ones; one comes with every
feature batch. Each `NAME.lf` has its Lean text beside it in `NAME.lean`,
which pinned Lean 4.35.0 accepts. LeanForth checks the hand-written `.lf`
text and hands the resulting term to its kernel, which checks it; a run
that stops shows what the front end cannot do yet.

## How to run

The proofs use Init's lemmas, so they run against Init's export with its
equations and that export's snapshot, which are machine-local (not in the
repository): `tests/front/simp-init.sh` with `SIMP_INIT_EQNS=1` writes the
export and its format-4.2 elaboration data, `make parallel-init` the
snapshot. On the development machine they are under `.claude/work/simp-d/`:

```sh
GFORTH=.tools/gforth/bin/gforth bin/leanforth check \
  --snapshot .claude/work/simp-d/init-2.lfsn \
  --elab-data .claude/work/simp-d/init-eqns.elab.ndjson \
  tests/front/hand/zipidx_eq_append_iff.lf
.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  tests/front/hand/zipidx_eq_append_iff.lean
```

A run takes about 20 seconds (the snapshot's load). Because the inputs are
machine-local, there is no make target and no row in
`tests/test-classes.txt`: these are manual runs.

## The proofs

| Proof | Lean | Result (2026-12-09, simp batch 3 task C) |
|---|---|---|
| `zipidx_eq_append_iff.lf` | `List.zipIdx_eq_append_iff`, Init/Data/List/Nat/Range.lean:399, 13 tactic lines | stops at the statement: exit 2 |

### zipidx_eq_append_iff

Where it stops: at the statement, before any tactic runs. LeanForth exits
2 with `error 139 at line:col 48:1 (token end): not supported yet: an
elaboration step (plans FE2-FE5, S2); see line:col 11:10`, the second
place being `Prod` in `α Nat Prod List implicit: l₁`, the type
`List (α × Nat)` of l₁ and l₂. Lean elaborates that type and accepts the
whole proof (`zipidx_eq_append_iff.lean`, exit 0).

Why: a `Prod` application (whose sort is `Type (max u v)`) is refused as
the argument of a universe-polymorphic type such as `List` or `Prod`.
The smallest case runs on the S2 slice in the repository, without Init:
`Nat Nat Prod List explicit: p  p p =` with `:= rfl` (Lean: `(p : List
(Nat × Nat)) : p = p := rfl`) exits 2 with the same 139, its second
place `Prod`, and so does `Nat Nat Prod Nat Prod`; `Nat Nat Prod`, `Nat
List List` and `Nat List Nat Prod` are accepted.

```sh
GFORTH=.tools/gforth/bin/gforth bin/leanforth check \
  --env tests/front/s2-slice.ndjson \
  --elab-data tests/front/s2-slice.elab.ndjson FILE.lf
```

The likely cause (not confirmed by a trace) is level unification:
`src/front/level-defeq.fs` answers unsupported for a pair Lean postpones
or solves with a rule not ported there (a `max` against a metavariable or
a successor).

Lean's source writes no type for l₁ and l₂ (auto-bound implicits); the
same with LeanForth's holes, `_ implicit: l₁` and the names written `' l₁`
(a bare name of unknown type is error 73), stops at the statement too:
139 with its second place `HAppend.hAppend` (the default instance
`instHAppendOfAppend` for `HAppend ?β ?γ (List (α × Nat))`).

The tactic lines after `:= by` follow the language reference
(`docs/user/LANGUAGE_REFERENCE.md`, D.5, D.8, D.9, D.10, D.12 and the
blocks), each with the Lean line it translates; none of them has run yet.

### The alternative: List.find?_flatten_eq_some_iff

`Init/Data/List/Find.lean:382`, 30 tactic lines. Its statement elaborates
against Init (with `by-sorry`: exit 0, one open part; the type not yet
compared with Lean's); the proof is not translated yet. Lean's coercions
of `p a` and `!p x` to propositions are written as Lean elaborates them
(`= Bool.true`; `!` is `Bool.not`):

```forth
theorem hand_find?_flatten_eq_some_iff
  universe u_1
  u_1 Type implicit: α
  α List List implicit: xs
  α Bool → implicit: p
  α implicit: a
  ' p xs List.flatten List.find?  a Option.some =
    a p Bool.true =
    α List List explicit: as  α List explicit: ys  α List explicit: zs
    α List List explicit: bs
      xs  as  ys a zs List.cons HAppend.hAppend  bs List.cons  HAppend.hAppend =
      α List explicit: l  as l Membership.mem
        α explicit: x  l x Membership.mem  x p Bool.not Bool.true =  →  ∀  →  ∀
      α explicit: x  ys x Membership.mem  x p Bool.not Bool.true =  →  ∀
      ∧ ∧
    ∃ ∃ ∃ ∃
    ∧
  ↔
:= by
  by-sorry
end hand_find?_flatten_eq_some_iff
```
