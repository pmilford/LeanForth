# Snapshot fixtures of verdict version 7

Written by `scripts/write-snapshot-fixtures.sh 7301204` (plan step 6.2.5c2;
[SNAPSHOT_COMPATIBILITY.md](../../../docs/design/SNAPSHOT_COMPATIBILITY.md)
section 6): the build of commit `730120437964302f5798bce3f1d28843af2134b6`, run on
`gforth 1.0.0 amd64`, checked this checkout's exports
(paths below are relative to `tests/`) and saved each snapshot; `dependent`
is a layer on `inductive`. Each build that bumps the verdict version writes
its own set; a set that leaves the window of two versions is deleted by name.

| File | Command |
| --- | --- |
| `inductive.lfsnap` | `check --save-snapshot inductive.lfsnap cli/inductive.ndjson` |
| `nested.lfsnap` | `check --save-snapshot nested.lfsnap cli/nested.ndjson` |
| `kinds.lfsnap` | `check --save-snapshot kinds.lfsnap --no-manifest core/reexport/kinds.ndjson` |
| `unfold.lfsnap` | `check --save-snapshot unfold.lfsnap cli/unfold.ndjson` |
| `let-b.lfsnap` | `check --save-snapshot let-b.lfsnap cli/let-b.ndjson` |
| `init-slice.lfsnap` | `check --save-snapshot init-slice.lfsnap author/init-slice.ndjson` |
| `dependent.lfsnap` | `check --save-snapshot dependent.lfsnap --snapshot snapshots/v7/inductive.lfsnap cli/dependent.ndjson` |

Translated to tier format 2 on 2026-12-17 ([ADR 0022](../../../docs/adr/0022-expr-data-word.md)) by
`python3 tests/support/translate-tier-v2.py tests/snapshots/v*/*.lfsnap`: each level's and
expression's data word in Lean's Expr.Data layout and the tier's version 2, with the
SHA-256 of those sections and of the header written again, and `dependent`'s base
identity (`inductive`'s new header SHA-256); nothing else changed (a fresh
save by the build of the translation gives set v9's bytes but its information section).

SHA-256 of each file:

```text
b1b88176fa0059d483a31554051f2cef7bdd4ea6a46560aa2cf24d9e4958036e  inductive.lfsnap
f9275f9428ff5f0a8b7279265e8b0cc4cfa9dda630148a396ffb155c876253ec  nested.lfsnap
c1979b546b122f271937995df19566b67de32b8065572b8f7f32c6aac4c95e79  kinds.lfsnap
4620e5653bd639d671cbf102fe7f929a543de39b9e10238dddb218ef537b253b  unfold.lfsnap
d270b753d28c976a6323f882c62fb7960f78b754923dffc591a90f8e92b10bc8  let-b.lfsnap
bed4a765c21dd95f493dea26d0037a5f93e8eb98bf53ad4b7f1f6cfa30b56c6d  init-slice.lfsnap
3e45b64480db9b6a7759380f934fe7a236d7a44f7a95c0a658e583667446c12d  dependent.lfsnap
```
