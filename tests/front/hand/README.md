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

| Proof | Lean | Result (2026-12-09, simp batch 3 task D) |
|---|---|---|
| `zipidx_eq_append_iff.lf` | `List.zipIdx_eq_append_iff`, Init/Data/List/Nat/Range.lean:399, 13 tactic lines | stops at its first tactic line: exit 2 |

### zipidx_eq_append_iff

Where it stops: the statement elaborates; the first tactic line, line 24,
`by-rw[ ' List.zipIdx_eq_zip_range' ' List.zip_eq_append_iff ]` (Lean:
`rw [zipIdx_eq_zip_range', zip_eq_append_iff]`), stops at its second
rewrite. LeanForth exits 2 with `error 99 at line:col 24:3 (token
by-rw[): not supported yet: this case of the tactic (FE1G_TACTICS.md 5
names its step); see line:col 24:40`, the second place being
`' List.zip_eq_append_iff`. Lean accepts the whole proof
(`zipidx_eq_append_iff.lean`, exit 0).

Until simp batch 3 task D it stopped at the statement: error 139 at
`Prod` in `α Nat Prod List implicit: l₁` (the type `List (α × Nat)` of
l₁ and l₂). The cause, found by a trace: Prod's sort is stored as
`Sort (max (u+1) (v+1))`, and List's expected `Sort (?w+1)` meets it
before Prod's arguments are elaborated; Lean's level `solve` compares
`?w` with `decLevel?` of the max, `max ?u ?v` (Meta/LevelDefEq.lean,
Meta/DecLevel.lean), which `src/front/level-defeq.fs` answered
unsupported. Task D ported that rule; the smallest cases, `Nat Nat Prod
List explicit: p  p p =` with `:= rfl` and `Nat Nat Prod Nat Prod`, are
now accepted twins of pinned Lean's, node for node
(`tests/front/tactics/universes/un-prod-args.lf`). They run on the S2
slice in the repository, without Init:

```sh
GFORTH=.tools/gforth/bin/gforth bin/leanforth check \
  --env tests/front/s2-slice.ndjson \
  --elab-data tests/front/s2-slice.elab.ndjson FILE.lf
```

Lean's source writes no type for l₁ and l₂ (auto-bound implicits); the
same with LeanForth's holes, `_ implicit: l₁` and the names written `' l₁`
(a bare name of unknown type is error 73), stopped at the statement too
(task C, not run again since): 139 with its second place
`HAppend.hAppend` (the default instance `instHAppendOfAppend` for
`HAppend ?β ?γ (List (α × Nat))`).

The tactic lines after `:= by` follow the language reference
(`docs/user/LANGUAGE_REFERENCE.md`, D.5, D.8, D.9, D.10, D.12 and the
blocks), each with the Lean line it translates; only the first rewrite
of the first line has run yet.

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
