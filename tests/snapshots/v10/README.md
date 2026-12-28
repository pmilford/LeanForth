# Snapshot fixtures of verdict version 10

Written by `scripts/write-snapshot-fixtures.sh HEAD` (plan step 6.2.5c2;
[SNAPSHOT_COMPATIBILITY.md](../../../docs/design/SNAPSHOT_COMPATIBILITY.md)
section 6): the build of commit `d26ee82b543d2bafd9abd5adb1d257b0e9b9e1fb`, run on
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
| `dependent.lfsnap` | `check --save-snapshot dependent.lfsnap --snapshot snapshots/v10/inductive.lfsnap cli/dependent.ndjson` |

SHA-256 of each file:

```text
432ea76b137f06d8fafbd10037b6a7ea7afac8e6c5319b3cc933b7bb747751a8  inductive.lfsnap
bd66c58cd5d5e29978bbf4f840f75048d27b0401b097cb9d0df7f2ed735dd2d2  nested.lfsnap
70cf3c3d7ed9dda288428273350408b76368a87ba848d43b6133a5b88195c8e5  kinds.lfsnap
bb16c47962302b8cbb0bb98673a39fb5af36ebc4d61abb41ce739d9fbc934749  unfold.lfsnap
4f737ab294844eb0e39783ff685f0bc5fa728c0267b10cd18f52be78bacfc350  let-b.lfsnap
92df96b2b7122c2790e87d22e1e83cab5f0ab916b454769715363eae8e80b68c  init-slice.lfsnap
4cf2b7beaff147d13dfdf6323362a51c42b2ca4cc59960f3ffb4083f635cf398  dependent.lfsnap
```
