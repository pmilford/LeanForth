# Snapshot fixtures of verdict version 8

Written by `scripts/write-snapshot-fixtures.sh 2ad871e` (plan step 6.2.5c2;
[SNAPSHOT_COMPATIBILITY.md](../../../docs/design/SNAPSHOT_COMPATIBILITY.md)
section 6): the build of commit `2ad871ec31cbd97f5a8c6662c0717a8bd8c395a5`, run on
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
| `dependent.lfsnap` | `check --save-snapshot dependent.lfsnap --snapshot snapshots/v8/inductive.lfsnap cli/dependent.ndjson` |

Translated to tier format 2 on 2026-12-17 ([ADR 0022](../../../docs/adr/0022-expr-data-word.md)) by
`python3 tests/support/translate-tier-v2.py tests/snapshots/v*/*.lfsnap`: each level's and
expression's data word in Lean's Expr.Data layout and the tier's version 2, with the
SHA-256 of those sections and of the header written again, and `dependent`'s base
identity (`inductive`'s new header SHA-256); nothing else changed (a fresh
save by the build of the translation gives set v9's bytes but its information section).

SHA-256 of each file:

```text
89b76af9c21c4512818d1068b3e39f3ce12763dbd709aeaadf819a7d099c105b  inductive.lfsnap
064648f898fcb6c1872334ff6ddd0cc573b85cc7dd000802457a0117505303fe  nested.lfsnap
f6c14cf4206393e81791192421af300e4cb11e349861bd9c990c2f716cd2a27f  kinds.lfsnap
f96668b4e62ebce60e4155121c9beac0188e91dcdd2d5faaf4ad1508c1f976f7  unfold.lfsnap
e5c04f0b1f895415273c34d932fcbdb6a2dd5a6ddcb6013672483ef075d76e8c  let-b.lfsnap
c7f053be2df2182241e33e0af7cbc86e003ca0c181ff81d06570629ab7ef7f4b  init-slice.lfsnap
b864d7cab94de3effc32f0a24c95f4f2866192c8b1c62def2754941540446230  dependent.lfsnap
```
