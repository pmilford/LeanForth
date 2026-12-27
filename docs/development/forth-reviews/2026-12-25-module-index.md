# Forth review of the index of a file's modules, when its making stops half way

Reviewer: independent Forth review (AI), 2026-12-25. The findings come from the review, and two re-checks, of a slice that was left out
([ADR 0025](../../adr/0025-library-checked-once.md), "Slice 3: built, measured, left out"); its whole review is on the branch `tr-next3-fix`. Here is what concerns
code that stayed: `src/bridge/recheck.fs`, and two reuse findings. All of it is older than that slice.

## Findings and answers

| Finding | Outcome |
|---|---|
| Beside M1: `parts-ready` set its mark before the work, so an index whose making threw was used as if it were whole | **Fixed:** a throw undoes it, and who asks next begins anew. Fault `trnext4-half-an-index` |
| Beside M1: `rest-read` likewise. A second constant of a name (ADR 0024 R7) could be missed after a throw | **Fixed:** every name is refused after such a throw (`rest-stopped`). Fault `trnext4-rest-half-read` |
| R1 (medium): a throw in `parts-made` let go of `rv-hidden` only. The modules read so far and `rv-paired` stayed, and when no declaration asked again, the file's end (`replaced.fs`, `modules-replaced`) took half an index for the whole: at 2 of 14 places of the throw a replaced import was not told | **Fixed** as proposed (`parts-gone`: the mark, `rv-paired` and the modules go together). Test in recheck.fs with two modules and a throw at each request of memory in turn; faults `trnext4-half-the-modules` and `trnext4-half-paired`. The helper that refuses one request is shared with units-library.fs, tests/support/short-room.fs |
| R2 (low): a making of the index that is refused without a throw (a later module does not pair with its regions) kept the modules before it, and the file's end took them for all when a declaration had asked before. No way there with Lean's own import is known | **Fixed** as proposed (`parts-made` lets them go). Test in recheck.fs with a region lost, asked before and not; fault `trnext4-unpaired-kept` |
| M5, in part: `1 cells dup slab-limit-max X slab-init ?room` written out where `0 X cells-zeroed` (`src/bridge/words.fs`) says it | **Fixed** at the three older places, in `session.fs` and `closure.fs` |
| Reuse: `memo-or-0` (`src/lib/memo.fs`), in place of the copies of `memo@ 0= if 0 then` | No finding: no copy left, well placed |

The repair of R1 was re-checked on cd005ae8e: GO, with R2. The repair of R2 is as proposed there.

M1 itself, a half-opened session taken for a whole one, does not exist without the slice: with a throw at each of the 69 requests of memory while
a session opens, the next opening is a whole one (41 times, a right declaration accepted) or is told as broken (28).

Not reviewed: how the pieces were brought over to `tr-next4`, and the first cause of a status 2 in a list's line (`src/cli/elab.fs`).
