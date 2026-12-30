# Trust review of two repairs for batch 5

2026-12-30, read only, by the reviewer of REVIEW-build-trust.md (an independent AI review; it does not replace the owner's gate). Private exports of both commits, Gforth 1.0.2, pinned Lean 4.35.0.
Kept beside this file, in `repairs-trust/`: `Mk.lean` (makes all forged modules named below), `ways.sh`, `a1-repair.diff`.

- **A, tr-second-proofs 94d454538: not yet. GO once A1 is repaired** (four lines, tried here) with its test and planted fault. No false theorem is accepted; it is better than `main` in every case tried.
- **B, tr-own-1 7729810d7: GO.** No finding.
- The two do not merge by themselves: one conflict in `src/bridge/session.fs`, in a comment only (`ks-run-apart` beside `ks-run-quot`); keep both texts. The joined tree was not tested here.

## A. Second proofs in `check --olean X --session`

### A1 (medium): a circle through a helper that both modules have word for word is accepted
`second-met` drops a later theorem whose proof is the first's ("nothing is left to check"). The way back then ends at the first one's slot, which is older than this module (`way-to`, `standing ... sp-from @ <`). But the same words mean something else here: its `tw` is this module's.

    R.One:  tw : T := T.mk    h : T := tw
    R.Loop: tw : T := h       h : T := tw      (alone: both refused, status 4)
    R.OL imports both, `check --olean R.OL --session`: 10 accepted, 0 refused, "1 with another proof there: 1 accepted", status 0

With the helper under a name of its own (`h2`, R.LoopNew) it is refused as it should be. So the text at the head of second-proofs.fs ("no way may lead back to the name") is not true yet. The theorem is true, as the first proof stands; what is wrong is "this module's proof was checked".
*Repair, tried:* remember the first slot of each theorem dropped so (`sp-same`), and do not end the way at such a slot. R.OL is then refused ("comes back to it"), the other cases and `tests/cli/library.fs` stay as they were. All of Init with the repair (`check --olean Init --session`): 65,371 constants accepted, 128 theorems in two modules, 16 with another proof, all 16 accepted, 0 refused: no right module is hit (285 s of processor time).
*Test and planted fault:* R.One/R.Loop as fixtures; the way ended at such a slot again.

### A2 (low): what rests on a second proof does not get its axioms
R.AxU: `axiom cheat : T`, `tw := cheat`, `u := tw`. Beside R.Good (`tw := T.mk`) `cheat` and "`tw` (its proof in R.AxU)" are told NOT PROVED, `u` is not; R.AxU alone would have three. The same for a module that imports only R.Ax (R.GUA: 2 told; `check` without `--session`: 4).
Each statement does have a proof without `cheat`, and `tw` itself is always named and gives status 6 with `--strict-axioms`, so nothing is hidden. Say it in COMMAND_LINE.md in one sentence: a theorem that uses `tw` is told with the axioms of the first proof.

### A3 (low, not new): a name is looked up among all modules read so far, not among the module's imports
R.Stray has `tw := h` and does not import R.One, which has `h`: alone "unknown constant 'h'", after R.One accepted. The same for an ordinary theorem (R.Stray1), with and without `--session`, and before this commit. So "over the names of ITS module" holds only as far as names are unique in the run; any two different constants of one name end the run, so the meaning cannot change.
It is M1 of REVIEW-build-trust.md; the build needs it, this command can wait.

### A4 (low): two gaps in the tests
Own faults in `tests/cli/library.fs`: the slot of a proof refused by the way kept (`-1 s sd-own !` left out) is not seen: a refused proof's axioms would be told too. Of `ks-deps` and `ks-looked` in `way-on` either one alone is enough for every test; keep both, and say so.
Seen: the proof's needs not asked; the way ended one slot too early.

### What was asked

| Case (all with `--session`) | Result |
|---|---|
| good then wrong proof (R.GB) | refused, module named, status 1 |
| wrong then good (R.BG) | the first refuses the name and what rests on it, status 1; the second is told accepted |
| comes back to its own name: directly (R.GS), by a new helper (R.OLN) | refused, status 1 |
| ... by a helper that both have (R.OL) | **accepted: A1** |
| another axiom, both orders (R.GA, R.AG) | accepted, NOT PROVED told with its module; 6 with `--strict-axioms` (`sorryAx` goes the same way; not run apart) |
| three copies (R.G3, R.G3b) | each other proof judged for itself; the equal one is not counted as another |
| second constant a definition, an axiom, a theorem of another type | the run ends, both modules named, status 2 |
| a constant with the step's own name, the number 2 | refused ("already declared", or unknown) |

*The same hole elsewhere?* No. A file importing E.Good and E.Bad (the wrong proof of `tw`), in both orders, and each alone: `elab`, lists with `--no-kept`, `--kept` twice, `--final`, and `warm`: refused when the wrong proof is the later one or the only one (the one that Lean keeps), accepted when the good one is.
In the last case the wrong proof is not mentioned; that is right, as `elab` speaks of the file's declarations and what they rest on, never of a module as accepted.
`check --olean` *without* `--session` checks the later proof and not the earlier, and says so ("the later checked, the earlier's proof not").

**Correction to REVIEW-build-trust.md, M7:** I wrote that the way without `--session` finds the wrong proof. It does so only when that proof is the later one. After A1 the way *with* `--session` is the better second check of a built library.

## B. An assumed group of unsafe definitions, audited whole

*Members that do not belong together:* no. Given to `ks-run-mutual` under `ks-assuming`, past the closure: two safe members; first unsafe, second safe; first safe, second unsafe; unsafe with partial; other universe parameters; one name twice: all "invalid", no slot relaxed or accepted. A member with the name of a slot: refused.
The audit itself does not ask add_mutual's rules (`lf-mut-ruled`), but the kernel's publisher asks them again of each member (`lf-recheck-grouped?`, env-publish.fs), and before both the closure takes only members that are marked and have the same list and safety (`in-group?`).
*An unsafe member seen by a safe check:* no. The good group ends rejected and relaxed, both slots, none accepted; the commit's own tests give a safe definition over it to the kernel (refused) and a forged safe import over it in every way of `elab` (status 4). Which names a check may see is untouched, and so is the check that gives the verdict.
*Layers:* `kernel/check-mutual.fs` was loaded in every command that has the session already (`load/kernel.fs`, `cli/check-run.fs`); nothing new is reached.
*Own faults, both seen by `tests/bridge/session.fs`:* the first member audited each time; the span not set. `tests/elab/elab_ways.py` was read, not run.

## Answers (the author, 2026-12-30, branch `tr-repairs`)

- **A1, repaired**, by the reviewer's idea in another form: a theorem that this module has word for word *stands for itself*
  in the table that already says which slot has this module's proof (`stands-itself`, `sp-stands`), and the way ends only
  at a slot that has no entry there and was not made for this module. No second table. *Longer circles in one module:* all
  found. A circle has at least one theorem with another proof here, since the new constants and the first proofs were each
  checked in an order; from that one's step the way goes through new slots, other proofs and proofs word for word alike,
  and those are all the kinds of constant that a module can have. A block's members share one list of what they use
  (`lf-span-fill`), so a circle through an inductive type is seen from any of them. Fixtures `SmallLoop` (one step),
  `SmallLong` (two new theorems, then two that both modules have) and `SmallThrough` (the same, but right: accepted);
  planted fault `second-same-elsewhere`. *Circles over several modules:* they need a module that uses a name which it does
  not import; that is A3. Tried: four forged modules, still accepted; plan row 9.4.9zzzo has them.
- **A2:** the sentence is in COMMAND_LINE.md.
- **A3:** plan row 9.4.9zzzo.
- **A4:** `second-refused-slot-kept` is a planted fault now, seen by the tests of `SmallLoop` and `SmallLong`; that either of the
  two lists is enough for the tests is said at `way-on`.
