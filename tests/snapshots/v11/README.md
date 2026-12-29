# Snapshot fixtures of verdict version 11

Written by `scripts/write-snapshot-fixtures.sh HEAD` (plan step 6.2.5c2;
[SNAPSHOT_COMPATIBILITY.md](../../../docs/design/SNAPSHOT_COMPATIBILITY.md)
section 6): the build of commit `b9c0707f69a6bf8e39d84b15983db0be0faddd7c`, run on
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
| `dependent.lfsnap` | `check --save-snapshot dependent.lfsnap --snapshot snapshots/v11/inductive.lfsnap cli/dependent.ndjson` |

SHA-256 of each file:

```text
a88b857d3c2323fecc5609c08d90560a0e94e26361cb6e4fee224fc6f478afef  inductive.lfsnap
93d2c5bcdca232a652c4724f7059904217fd7a66d5a707b9aef6edec87865e52  nested.lfsnap
2eab627d85220d289f04a095191fa9ef78bea78551b430f9283774bb15256c03  kinds.lfsnap
0fad3192116644b08054b87b31e07a036d1a1538ddaae2e6cff0abffc2124937  unfold.lfsnap
2681e84c571db4e0a51182b37cbcca62290ff488d08dfe3c66056aacec9d7512  let-b.lfsnap
cceabdd37eb8e48b7a8d4fc7cb3705b9a9bcd9dc37f178a994b1c59ecf9e8cfb  init-slice.lfsnap
6b1de3ee782669c73b67d89240344cd8d73f78eba82e48d98fe20dc511bba191  dependent.lfsnap
```
