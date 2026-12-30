# Trust review: `warm` `after` (go on from an earlier attempt) — tr-warm-2

2026-12-29. Branch `tr-warm-2`, range `139655586..16c43b6bb` (one commit). Independent reviewer, Opus, high effort; an AI review alone does not satisfy the gates.
Read-only; private copy of `16c43b6bb` in `.claude/work/speed/review-after/` (archive, Gforth source), tiny import `M`, private stores. `QUIET` absent while I ran; only my own processes, `nice -n 10`, `ulimit -u 1200 -v 8000000`, a timeout each; my servers exited (drivers reported `exit 0`). (The `warm-run Start.lean` processes under `/tmp/.../scratchpad/review-after/c` are a concurrent agent's, not mine — different tree — left alone.) Shared seeds/`.tools` never written; no signal sent.

## The claim, and why it holds
`after` lets attempt N+1 reuse the elaborating process of attempt N (its code has run there). The verdict still comes from C, a copy of the clean P0 that ran no attempt's code, and C checks **every** declaration the attempt's file has, the unchanged ones too. Two independent safeguards make this sound, both confirmed live:

1. **Editor incrementality.** Going on reuses only the byte-identical command *prefix* of the current text; the first divergent command and all after it are re-elaborated from the *new* text (`same-header?`/`stx-equal?`, Lean's `process` with the kept snapshot). So any state an earlier attempt's code left — a declaration, an instance, an env extension, an `IO.Ref`, a `set_option` — reaches a later attempt only through a command that is byte-identical in the later text, hence present in that text and in its `textSha256`. There is no *invisible* carry-over.
2. **C re-checks against its own imports.** C builds the import set from the module files on disk, not from the shared process; everything else in the final environment is handed over and checked by C's kernel.

## Tried live (on the running `warm`)
- **Leftover not laundered / not leaked.** a1 `axiom cheat : False` (kept); a2 `after:a1` with text `theorem t : False := cheat` -> **rejected, "Unknown identifier cheat"**, identical to the same text alone: `cheat` is not in a2's divergent text, so it is gone. Where `cheat` *is* present (a1 itself), C reports it `accepted` with `axioms:[cheat]`, status `not-proved` — checked as an axiom, never believed as an import.
- **C checks the unchanged prefix declaration.** Chain c1 -> c2 (`after:c1`, prefix theorem `base` unchanged, only `t`'s proof changed): c2 is `accepted` with **both `base` and `t` in the report as checked/accepted**; the same text alone gives the identical verdicts (only `importedChecked`/`importedKept` counts differ, as WARM.md/W9 disclose). c3 (`after:c2`, `base` changed) re-checks both. So no declaration is trusted from the shared process.
- **Statement swap** (F2 machinery): each accepted declaration carries `checked.statement` (kernel term) + `statementSha256`; a swap under a name is both blocked by the prefix model (the rewriter must be in the later text) and revealed by the sum. (My `elab_rules` probe did not compile in this seed set, so this rests on the prefix result + the F2 second-look.)
- **Expiry / ids.** An `after` whose step was replaced (I re-based on c1, dropping c2) restarts at the start file with `"after":null` — costs nothing, no false reuse. An `after` naming a never-seen id is `line-refused`. The attempt is never told any id (P0 maps `after`->step count; confirmed in the warm F1 second look that P0/P1 are non-dumpable), so it cannot name another's id; attempts are one-at-a-time (slice 5 not built), so no cross-answer.

## Read, not run live
C's import set from module files and the handover of all final-env declarations (`recheck.fs kept?`, ADR (a)/(b)); `debug.skipKernelTC`/instance/env-extension poisoning is harmless because C's kernel re-checks the term independently (consistent with my wrong-proof rejections `0=1`, `2=3`, but no dedicated `skipKernelTC` run); duplicate-name `addDecl` cannot shadow an imported constant in C's env; the 20 faults `after-*` (incl. `after-kept-run-again`, `after-gone-not-retried`, `after-not-told`, `after-any-id`, `after-itself`, `copies-memory-over-own`, `task-mark-not-inherited`) exist on the branch — I did not run the mutants.

## Is an `after` answer worth the same as one asked alone?
Yes for the verdict, axioms, statements and messages (confirmed equal); the `restsOn` counts differ and the answer carries `"after":ID` and `"kept":true`, so the difference is visible and disclosed in WARM.md. The one non-soundness residual, disclosed in the ADR: CPU that a kept attempt's leftover code keeps running until the base is replaced or `warm` ends (availability, not a verdict).

## Live poison: process-global state survives the fork (safeguard 1 covers the ENV only)
Run on the server, the attack the GO must answer. Safeguard (1) rolls back Lean's *environment* to the common command prefix, but **process-global state outside the environment is not rolled back** — a `fork` inherits it at the earlier attempt's *final* value:
- *Survival, direct:* r1 `#eval gRef.set 77` (kept, `gRef` a global `IO.Ref` from an imported `initialize`); r2 `after r1`, whose text omits the `set`, printed **`GREF=77`**; the same text alone printed `GREF=0`.
- *Statement bent:* with an imported elaborator `mystmt` that reads `gRef`, the identical text `theorem t : mystmt := trivial` is **accepted, `checked.statement:"True"` after** a1's `gRef.set 1`, but **rejected (`2 + 2 = 5`) alone**. So an `after` answer is **not** worth the same as one asked alone, against WARM.md's "same verdicts, axioms, statements and messages." (This matches Lean's own server, which also keeps process-global `IO.Ref`s/builtin tables across edits.)
- *Not a silent false-accept:* C re-checks the term and reports the statement from the kernel's store, so `checked.statement:"True"` is truthful — C never certifies a false proposition; only the mapping from the asker's text to the statement can drift, and `checked.statement`/`statementSha256` expose the real one. For a literal statement (`theorem t : 2 + 2 = 5`) a bend would show as a `statementSha256` that differs from the asker's expected — caught hard; for opaque custom syntax the asker must read `checked.statement`. A leftover background task of a1 could mutate such a ref *during* a2 (I did not run this): same consequence — non-determinism, not a false-accept.

## Smallest sound repair (within sight)
Fork each `after` attempt from a copy taken **before the first command of a1 that differs** (so nothing of a1 from the divergence on — the code that mutated the global — ever ran in a2's process), not from a1's final process; env *and* process state then match the common prefix, which is exactly the editor semantics the docs claim. Cheaper alternative if that is too costly now: state plainly in WARM.md, ADR 0035 and the answer that with `after` the verdict/statement can differ from the same text alone because of process-global state set by earlier attempts and not present in this text, that `checked.statement`/`statementSha256` (not the surface text or equivalence-to-alone) are authoritative, and drop the "same ... as the text has by itself" wording.

## Verdict
**GO WITH CHANGES** (was GO before the live poison run). The verdict stays C's and is kernel-sound — C re-checks every declaration, reports the true `checked.statement`, and never certifies a false proposition; a leftover declaration is checked, not laundered (editor-incrementality + imports-from-module-files). But process-global state (an `IO.Ref`, and by the same route a builtin table) set by an earlier attempt **does** survive the fork and can make an `after` answer differ from the same text alone, which WARM.md currently denies. Before the GO: either the fork-before-first-divergent-command repair, or the disclosure above (docs + the answer), so the "worth the same as alone" claim is not relied on. Minor doc nit: a *never-used* `after` id is refused while a *replaced/expired* one restarts at the start file. Slice 3 changes nothing of what the kernel accepts; the owner's yes is still required for the warm feature as a whole.

## Answered
By the author, on the branch (commit "Call an attempt of leanforth warm accepted only after a run of its text alone"); no reviewer has seen it.
- **The live attack is closed for `accepted`.** A run that goes on from an earlier attempt gives quick errors only. When Lean reports none, the same text is run again as a copy of the first waiting process, which ran no attempt's code, and that run is the whole answer (`"judged":"alone"`). No run that went on has the status 0; with `"quick":true` its answer is given as `accepted-after`, status 2.
- Neither of the two repairs named above was taken as it is; ADR 0035 says why not the copy before the first command that differs.
- *Tests* (`tests/elab/elab_warm.py`, part `after`): a global reference, a task left over, a task that never ends, a write inside a function, a changed table of Lean's, each before a text whose statement is `True` with the leftover and `False` alone. Four of the five reached the next text (`quick` says `accepted-after`, statement `True`); the attempt with the endless task was not kept. The ordinary answer was the text's own in all five.
- *Lean's server*, asked on the same day: with the line that sets the reference taken out again it reports no error, though the text opened anew has one. WARM.md says so.
- *What stays:* a leftover can make a right text fail in the quick run. The answer says `judged` `after`; the same request without `after` gives the text's own answer.
- The wording "same verdicts, axioms, statements and messages" is gone from WARM.md; that a never-used id is refused and a gone one is not stands there as it was.

## Second look — repair of the live poison (16c43b6bb..692be89e5), LIVE

Head `692be89e5`. Private clone `.claude/work/speed/review-after2`, reusing `lib/M2.olean`
(imported elaborator with a process-global `IO.Ref gRef` and a macro `mystmt` that reads it:
gRef>0 -> `True`, else `2 + 2 = 5`). Server `leanforth warm Start.lean`, day mode, two
procs max, `ulimit -v 20000000 -u 1200`. All results below were RUN, not read.

The repair (read in `src/cli/warm.fs`): `goes-again?` fires when an attempt went on from
another, was NOT `quick`, and Lean reported no error in the gone-on run; `tried-alone` then
re-runs the same text from the START file with `wm-steps=0`, and THAT run is the answer
(`judged:"alone"`). `answer-code`/`quick-yes?` turn a went-on status-0 into `exit-undecided`
(code 2, word `accepted-after`) only when `quick:true`. So a status-0/accepted verdict is
only ever produced by an alone run of the clean start process.

**My poison no longer reaches accepted (RESOLVED — was the GO WITH CHANGES finding).**
- `a1` = `#eval gRef.set 1` + a kept `base` (kept). `a2` after `a1`: `theorem t : mystmt := trivial`.
  Old head: `accepted`, checked.statement `True`. New head: **`status=rejected code=1
  judged=alone after=p1 declarations=0`**, with note "going on from the earlier attempt Lean
  found no error, in the text alone it does". The verdict is the alone run (gRef=0 ->
  `mystmt`=`2+2=5` -> `trivial` fails). Pinned Lean rejects the text alone; agrees.
- Survival probe: `r1` sets gRef=77 (kept); `r2` after `r1` prints `GREF={gRef.get}` + a valid
  `rfl` theorem. **`GREF=0`** in the answer (old head printed 77): the answer's run is a fresh
  copy of the start process, not the gone-on one. This also covers a leftover background task of
  `a1` — the alone copy forks from the start process, so `a1`'s task/state cannot reach it.

**`quick:true` is the labelled fast path, never status 0 (as designed).** `q2` after `q1`
(poison base), `quick:true`: **`status=accepted-after code=2 judged=after`**. Opt-in, code 2,
not 0. No way found from `quick` to a status-0 verdict on a went-on process.

**No other path to status 0 on a gone-on process (probed live).** id used twice -> second
`line-refused code=4`. A `keep`+no-`after` attempt is itself alone (wm-steps=0), status 0 legit.
The alone re-run is forced un-kept (`asked-ok?`: `rq-keep AND wm-again=0`), so it cannot become a
base carrying poison forward. C still reports the honest `checked.statement` throughout.

## H1 of the Forth review — examples now judged, LIVE
- `#guard_msgs(drop warning) in / example : 1 = 2 := sorry`: old head accepted with no
  declaration. New head: **`status=not-proved code=0 declarations=1`** (the example is judged,
  not silently accepted); plain `example : 1 = 2 := sorry` the same. Agrees with Lean (a `sorry`
  example elaborates but proves nothing).
- Nothing-proved: `#check Nat` and a header-only text -> **`declarations=0`** with note "the
  kernel accepted no declaration or example of this text: nothing is proved" (status accepted, as
  Lean accepts an empty file, but the note is explicit).
- Count is faithful: two theorems + an example -> **`declarations=3`** (`a`, `b`, `example`);
  a theorem + a bad `sorry` example -> `not-proved declarations=2`. No declaration or example of
  the text was left out of the judgement in any case I ran.

## Second look — verdict: GO
The repair closes the live poison I filed: every status-0/accepted verdict now rests on an alone
run of the clean start process, confirmed by `GREF=0` and by the poison text turning to
`rejected`. `quick` is an opt-in, code-2, labelled `accepted-after`. H1 is fixed; the declaration
count and the nothing-proved note are honest. My earlier GO WITH CHANGES is superseded.

## Answered: the second look
Nothing was asked for.
