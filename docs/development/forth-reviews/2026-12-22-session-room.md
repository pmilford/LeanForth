# Review: room for 2^28 expressions in a kernel session (branch tr-kmem)

Range: `36912551..d301c279` (752b08d7 the fix, d301c279 a page). Reviewer: forth-reviewer (Opus 5.6), 2026-12-22, Forth and kernel.
Findings: 0 blocking, 0 high, 1 medium (tests), 6 low, 1 question of procedure (the owner's gate).

## In plain language

**Verdict: not yet, for two small things; the code itself may merge as it is.** I found no way to make a malformed or
unread term pass, and no place where an expression number between 2^22 and 2^28 is cut short. Before the merge:

1. add the test of M1: today nothing fails if two expressions come to share one audit mark, and that is the mistake that
   could let an unread term through;
2. get the owner's yes to a short summary (G1): declarations that were "not checked" are now accepted.

The low findings can go in the same commit or become plan rows.

## Findings

### M1, medium (test gap, trust): no test notices two input nodes sharing a mark
`src/core/constant-term-boundary.fs`, `lf-input-mark-at`. A marking walk skips a node whose unit holds its run and a depth
no greater (`lf-mark-held?`): the unit keeps no node number there. So two nodes with one unit would mean one of them is
skipped unread. The code is right today, but the branch makes the page number 64 times larger, and nothing pins it.
- Reproduction: plant `dup lf-mark-page-bits rshift 16383 and dup lf-mark-pages ...` (the old room's pages), or
  `1048575 and` (2^20). Both pass `core/session-room.fs`, `session-refusals.fs`, `env-session.fs`, `session-sets.fs` and
  `bridge/session.fs`. (I ran those five, not the whole suite.)
- Fix, tried: it passes on the branch (gforth) and catches both faults (gforth-fast). In `tests/core/session-room.fs`:

```forth
\ No two input nodes share a unit of the marks: the last one's, and one 2^k numbers below.
: apart? ( node node' -- flag ) lf-input-mark-at swap lf-input-mark-at <> ;
: far-apart? ( -- flag )
  true 30 9 do lf-term-base 1- dup 1 i lshift - apart? and loop ;
T{ far-apart? lf-marks-release -> true }T
T{ lf-term-base 1- lf-input-mark-at lf-mark-spare = lf-marks-release -> false }T
```
  Plant both masks as faults. The last line (the last node has a page, not the spare unit) passes on the branch and catches a
  directory one page short (`lf-mark-pages#` without `lf-mark-page-mask +`), both run in a file of its own. That fault
  passes `session-room.fs` and `session-refusals.fs` today, because `directory-covers?` asks `lf-mark-pages#` itself; it
  costs time only, never a verdict.

### L1, low: a declaration of the file's own that passes the room still says "out of memory"
`src/bridge/session.fs` `run`, `src/bridge/add-decl.fs:517` `limit-exc`. Only `library-step` has the new reason.
- Reproduction: `feed-session-room` set to 200, `elab` on a theorem of 150 conjuncts: Lean's message is
  `(kernel) excessive memory consumption detected`, the report's `big: not checked: out of memory`. Status 3, so it fails closed.
- `DIAGNOSTICS.md` says so honestly ("when an imported constant meets it"); `ELAB.md` speaks of "own constants" in the
  limit and then only of an import.
- Fix: in `limit-exc`, when `ks-code` is `lf-diag-session-room`, give the same reason (`unchecked-exc` with
  `exit-limit`), or say it in `ELAB.md` and add a plan row.

### L2, low (test gap): the cleared diagnostic is not pinned
`src/bridge/session.fs:185`. Without the new `lf-diag-clear` in `library-step`, `tests/bridge/session.fs` still passes. A
unit refused for another cause before its check starts could then be given the reason of an earlier refusal.
Fix: after `roomless-need`, a unit refused otherwise whose reason is not the room's; plant the fault.

### L3, low (test gap): the exact limit is not pinned
`src/import/feed-session.fs` `feed-live`. `lf-term-input-records 1- >` passes both session tests. Fix: in
`session-refusals.fs`, set the base to exactly the step's need (ok), and to one expression less (full).

### L4, low (wording): "the imported constants need N expressions"
`src/bridge/session.fs` `roomless-reason`. N is `feed-exprs#`: all the session holds with this step, the file's own
declarations included; and a smaller import may still be checked after it (seen with a room of 200: refused at 311, then
at 299, limit 289). Suggested: "with it this run would hold N expressions, and LeanForth's kernel numbers at most M".

### L5, low (reuse): `ks-code` and `ks-numbers` exist
`roomless-reason` and `with-reason` read the diagnostic's fields again; `src/bridge/session.fs` has both words further
down. Move the two up and use them:

```forth
: roomless-reason ( -- s )
  ks-numbers swap s" the imported constants need " msg-new swap msg-u+
  s"  expressions, more than the " msg+ swap msg-u+
  s"  LeanForth's kernel numbers in one run" msg+ ;
: with-reason ( outcome -- outcome )
  ks-code lf-diag-session-room = if roomless-reason over cl-refuse then ;
```
(`tests/bridge/session.fs` passes with it.)

### L6, low (comments): the directory is 8 MB, then 16 MB
`constant-term-boundary.fs` and `feed.fs` say 8 MB. It is 1,048,577 cells at the opening; the first growth, after at most
256 more leaf entries (projections, lets), doubles it to 2,097,154 cells, 16 MB (measured). It is erased then, once.

### G1, procedure: does this need the owner's gate?
No rule of the kernel changes, and no verdict: a limit on resources moves. But by the letter ("a change to what the
checker accepts") a declaration that was "not checked" is now accepted, and `WORKING_RULES.md` names kernel integrity
and declaration import. I read it as a small change under the gate: point 1 holds (no rule; ADR 0016 is amended), point 2
has the author's two Mathlib files (5 of 5 and 7 of 7 constants equal to Lean's) and the session tests' rejected and
invalid steps, point 3 is this review once M1 is closed, and point 4 is open. The default fuel of
100,000,000 was the owner's decision too (`src/kernel/verdict-version.fs`, version 3). Unless a standing approval covers
it, ask with three lines: what it does, the evidence, "recommended: yes, no rule changes".

## The questions

1. **Trust.** Not erasing is safe exactly when every cell of the directory that is not 0 is named in `lf-mark-made`.
   - `lf-mark-listed` pushes the page before it makes it, and the release empties each named cell. No other word of `src/`
     writes a cell. A refused allocation leaves the cell 0 and the page listed; it may be listed twice, and the release
     then finds 0 the second time.
   - Growth comes after the release and is erased whole. When it is refused, the old block stays, all 0, and the step
     is given back. A node past the directory gets the spare unit, which is never held.
   - Every new view, session, step and check releases the pages first, as before. Directory, list and pages belong
     to one context and are freed with it.
   - Tried: the 600 random steps of `session-random.fs` (wrong, false and unknown steps, little fuel, refused
     allocations) after 2^22 and after 2^25 other expressions, in a directory 17 earlier sessions had used. Each judged
     step gave what it gives alone in a new session, and after no step was there a set cell the list does not name.
2. **Numbers cut short.** None found in `src/core`, `src/kernel`, `src/import`, `src/bridge/session.fs` and the library
   tables they use. The highest term number, 2 x (2^28 + base) plus the store's, stays below 2^31 plus the store's
   records, and `lf-term-numbered?` stops the store at 2^32 - 2.
   - Term fields and table slots are 32 bits. Hashes only choose a slot; the full key is compared. Memo keys are whole cells.
   - The 27-bit payloads hold names, and the lookup keys names and slots, never expressions.
   - Tables sized by `lf-term-base` (`reach.fs`, `dag-walk.fs`, `assign-check.fs`, `env-schedule.fs`: up to 2 GB
     there) are used by the front end, the author's export and `check`'s workers; I found no use of them over a session.
   - A room of 2^30 is refused when the session opens. Snapshots are not written from sessions; no new verdict version is needed.
3. **Failing closed.** At the limit: full, diagnostic 109, step given back, status 3. With little memory
   (`ulimit -v` 60 to 150 MB on a step of 2^22 expressions): full, session ready and intact, the next small step
   accepted; no diagnostic there, so `elab` keeps saying "ran out of memory", which is then true. If Linux itself ends
   the process, there is no report; that is as before.
4. **Cost.** `elab` on two small declarations, two runs each, before and after in turn: 985 MB before, 993 MB after.
   Processor time 11.2 and 11.0 s before, 10.7 and 12.3 s after: no difference beyond the noise (load about 17).
5. **Style.** See below.
6. **Documents.** ADR 0016 and `DIAGNOSTICS.md` are true. `ELAB.md`: both rows agree with the logs (44,049 and 47,304
   constants; 1,243 and 1,673 s); its last sentence is incomplete (L1).

## Forth style and reuse

`forth-metrics.py` on the 5 files: 464 words; 1-2 lines 312 (67%), 3-5 lines 147, 6-10 lines 4, over 10 lines 1; no word
without a stack comment. No changed word is over 5 lines. No new module-level state. The two lines over 90 characters
were there before.
- `lf-mark-pages-grown` is called only when the directory is too small, then asks again through `slab-hold`:
  `slab-reserve` is enough. A note, not a finding.
- **Reuse searched:** `check-duplicates.py` (none new or grown), `check-lib-callers.py` (fine), `src/lib/slab.fs` by name
  and shape (`slab-zeroed` erases once and wants a count, so it does not fit), and `src/bridge` for the diagnostic's readers (L5).

## Planted faults

The author's five (four new, one changed): all caught, run again. Mine:

| Fault | Result |
|---|---|
| the release leaves the cell set | caught (room, refusals, env-session) |
| a page made and not listed | caught (room) |
| only half of a grown directory erased | caught (room) |
| a session record's number cut to 22 bits | caught (room) |
| room 2^30 | caught (room) |
| the two numbers of diagnostic 109 swapped | caught (refusals) |
| page number cut to 14 bits; to 20 bits | **not caught** (M1) |
| directory one page short | **not caught** (M1; time only) |
| limit one too low | **not caught** (L3) |
| diagnostic not cleared before a library step | **not caught** (L2) |
| room 2^29 | not caught; harmless, a larger valid room |

## What I ran, and what I did not

Ran, on gforth-fast unless said, in a copy of `d301c279`: the four changed test files; the faults above against one to five
test files each; the two crowded random sessions; the memory limits; `elab` before, after and with a room of 200; M1's
`far-apart?` test on gforth. Scratch files: `/tmp/claude-1000/s/332615979086/scratchpad/kmem-review/`.

Not done: PosLog and SmoothApprox (the author's logs read only); any session past about 2^25 expressions, so 2^25 to
2^28 rests on reading and on the mark probe at the last node; no suites, no Gforth 0.7.3 (the author's log says passed);
no comparison with pinned Lean of my own; parallel sessions. `pre-tier` in the author's log ends FAILED: the
diagnostics catalogue (fixed since: I ran that check, and it passes) and what his report calls earlier faults of tr-s2.

## Re-check of the fixes

Range: `77e30f94~1..1b0d2db6` (four commits). Reviewer: forth-reviewer (Opus 5.6), 2026-12-22, read-only.
Findings: 0 blocking, 0 high, 0 medium, 3 low (test gaps; none is a fault in the code).

**Verdict: may merge, as far as this review goes. The owner's first condition holds: the test of M1 is in
`tests/core/session-room.fs`, passes, and fails under each of the faults it was asked for. The second condition, the full
tests, I did not check.**

| Finding | Closed? | How I know |
|---|---|---|
| M1 | yes | page number cut to 8, 14, 19 and 20 bits, unit number cut to 28 bits, directory one page short: all caught |
| L1 | yes | a theorem, axiom, mutual group and inductive block of the file's own past the room: each refused, code 3, not marked as Lean's refusal, with the new text |
| L2 | yes for a library step; not for the opening (R1) | fault `session-room-stale-reason` caught |
| L3 | yes | limit one lower and one higher: both caught |
| L4, L5, L6 | yes | read; 8 MB and 16 MB agree with the measurement of the first review |

**Trust.** A declaration past the room is never accepted: `limit-exc` only chooses the text, and `judged` accepts only ok
or a passed relaxed check, which `run` resets first. After the refusal the slot count, the live end and the stage's
declaration count are as before, and the session is ready. A wrong proof under the same name is then rejected for its own
reason (declaration type mismatch), and the good one is accepted once there is room. (State compared after the theorem;
after the others only that the session was ready and took them once there was room.) A declaration that needs no new
expression (tried: a definition, an opaque) is still checked and accepted when the room is used up, which is right.

### R1, low (test gap): the clear at the opening is not pinned
`src/bridge/session.fs`, `opened-on`. The message of 5cfc1d85 says the test pins the clear diagnostic of "each library step
and a new session"; without `lf-diag-clear` in `opened-on`, `tests/bridge/session.fs` still passes. Case: a second
session of the process that cannot open for lack of memory, after a refusal for room, would be given the room's reason
(`unopened`, `limited`). Status 3 either way. The older clear in `run` is not pinned by that file either.
Fix: after a refusal for room, `ks-close`, `ks-enter`, then `ks-code -> 0`; plant the fault.

### R2, low (test gap): the two numbers of the reason may be swapped unnoticed
`ks-roomless` without its first `swap` passes `tests/bridge/session.fs`, whose comment says "with both numbers": it looks
for the words only. Fix: compare the text with the one built from `ks-numbers`, or check the first number is the larger.

### R3, low (test gap): the mark test covers the page number, not the place in the page
`far-apart?` starts at 2^9 numbers, one page, below the last node. A place in the page cut to 7 bits (`lf-mark-page-mask 2/
and` in `lf-mark-in-page`), or one lost middle bit of the page number (bit 17), passes `session-room.fs`. The branch does
not change that word, so this is no condition of the merge. (I did not run the other audit tests against it.) Tried: passes
on the branch, catches both, and still catches the 20-bit cut:

```forth
: far-apart? ( -- flag )
  true 30 1 do
    lf-term-base 1- dup 1 i lshift - apart? and
    1 1 i lshift 1+ apart? and loop ;
```

**Style and reuse.** Metrics on the 7 files: no changed word over 5 lines, none without a stack comment, no new module
state. `ks-roomless ( -- s | 0 )` is right and says who consumes the string. It replaces the second reading of the
diagnostic (L5); both callers share it. Searched `src/lib`, `src/bridge` for the text helpers;
`check-duplicates.py` (none new or grown) and `check-lib-callers.py` pass.

**Ran** (gforth-fast, a copy of `1b0d2db6` in the scratch folder `kmem-recheck`): the three test files, all passed;
15 faults of mine or the author's; a probe of the refusals above. **Not run:** suites, gforth, 0.7.3, `elab` on real files,
Lean, the commits after `1b0d2db6`.
