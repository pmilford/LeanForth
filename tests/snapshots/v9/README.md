# Snapshot fixtures of verdict version 9

Written by `scripts/write-snapshot-fixtures.sh HEAD` (plan step 6.2.5c2;
[SNAPSHOT_COMPATIBILITY.md](../../../docs/design/SNAPSHOT_COMPATIBILITY.md)
section 6): the build of commit `025f4ebb9f14d4cebd974815fb1303971f161bf1`, run on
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
| `dependent.lfsnap` | `check --save-snapshot dependent.lfsnap --snapshot snapshots/v9/inductive.lfsnap cli/dependent.ndjson` |

Translated to tier format 2 on 2026-12-17 ([ADR 0022](../../../docs/adr/0022-expr-data-word.md)) by
`python3 tests/support/translate-tier-v2.py tests/snapshots/v*/*.lfsnap`: each level's and
expression's data word in Lean's Expr.Data layout and the tier's version 2, with the
SHA-256 of those sections and of the header written again, and `dependent`'s base
identity (`inductive`'s new header SHA-256); nothing else changed (a fresh
save by the build of the translation gives set v9's bytes but its information section).

SHA-256 of each file:

```text
a27ca59edc5aba38f295e8e4eba80aff9fe1099f81e6aded8f8d1d37e34d10d8  inductive.lfsnap
ed9e12ccde83206e636b93ef3357ec1e2fdbc19f742c9a3a3a9f4e5bc3c9e97f  nested.lfsnap
1826c10a3c507abfc52c49ce1f153b3382a33a48a136a3170aef8c5a49c78088  kinds.lfsnap
171a85cc396350a8bf1f55d50aa40b06716e2c4018106c8045008424d15c88bd  unfold.lfsnap
f7eb0b251fd5d24c54bf6f0b544b14402d9902d5c339e0928b4d91a4bcc25d91  let-b.lfsnap
2fcf095cf81482d6d16ed3e041e30bc96626d2b87610c4bb392dabf405f456fc  init-slice.lfsnap
8744173bb432b458452c009e565c375cb18dd905989bb14be8b935e3c186ffbd  dependent.lfsnap
```
