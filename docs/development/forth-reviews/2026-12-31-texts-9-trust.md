# Trust review: the class "made-up number in its own name" of --compare, and `check FILE.lf` as a final run

Reviewed: branch `tr-texts-9` at f2854ba11 (two later commits touch only `src/text`; not looked at). Private copy, seeds of
`.claude/work/seed-format2` only read. Cases: `review-compare-class/cases/` (`NAME.pair`: Lean's file, `=====`, the text's
commands; `pair.py` runs one, results in `cases/run/NAME/`).

Reviewer: an independent AI reviewer (Opus 5.6). This does not take the place of the owner's yes, which was given on 2026-12-31. The cases are
in `.claude/work/text/review-compare-class/`. The answers, in commit 38d707b3c, stand below each finding.

## Verdict: FIX FIRST (part B, one finding). Part A: GO, with one false refusal worth repairing.

## B. `check FILE.lf`

### B1, high: a text with `sorry` or an axiom of its own gets status 0; `elab --final` gives 6
`cases/s1.lf`: `lean[ theorem fermat : (2 : Nat) = 3 := sorry ]lean`

| Command | Status |
| --- | --- |
| `check s1.lf` | **0** (1 declaration, NOT PROVED; "NOT PROVED declarations keep Lean's exit status") |
| `check --strict-axioms s1.lf` | 6 |
| `elab --final s1.lf` | 6 |

The same with an axiom `cheat (P : Prop) : P` (`k6.lf`). With `--json` too: `"final":true,"notProved":1,"status":0`. The report names the
declaration as NOT PROVED; the status, which a script reads, is wrong. COMMAND_LINE.md promises "the same report and exit status" and "the
axioms counted as with `--strict-axioms`".
Cause: `--final` sets three things (`final-word` in `elab-all.fs`: `el-final-run`, `cli-strict-axioms!`, `ks-text!`); `text-check-run` sets only
the first. So the constants do not reach the kernel as text either, as they do in the final run.
Repair: one word that sets all three, called by both, and for `check` **after** the command line has begun: set in `text-check-run`, before
`elab-cli`, the strict counting had no effect (tried). Set in `?the-file`, both texts give 6 and an honest text 0 (tried, `review-compare-class/repair.patch`).
Test that was missing: `checked` in `elab_text.py` compares `check` with `elab --final` only for `box.lf`, where everything is proved. Add a text with `sorry` and one with an axiom.

**Answer: repaired.** One word, `final-run!` in `src/cli/elab.fs`, sets all three; `--final` calls it, and `check` at the start of its command
line, behind the resets that undid it. `tests/elab/elab_text.py` runs seven contents (honest, `sorry`, an axiom of its own, `native_decide`, a `False` of its
own, a notation of its own, a proof that breaks off) through `check`, `elab --final` on the text and `elab --final` on the Lean file. The first two print the
same bytes; the third has the same status and the same verdicts, without the statements that only a text's report shows. Faults `check-text-final` and `check-text-*`, `final-sorry-is-0`, `final-without-text`: caught.

### B2, medium: the file picks the older reader, which is the weaker one
A first word `kernel-form` sends the file to the older reader, whatever the user meant. There:
- `k7.lf` (an axiom `cheat`, and `fermat` from it): status 0, NOT PROVED named. After B1 is repaired the new way gives 6 for this.
- `k8.lf` defines its own `False` and proves it: `fermat: accepted; axioms: none`, status 0. The older report prints neither the statement nor that
  `False` is the file's own. The new way on the same trick (`n8.lf`, with `prelude`) prints `proved ..: False` and `uses of this file: False`.
Nothing wrong is accepted by the kernel, but the user who runs `check` on somebody else's file gets the weaker report by the author's choice.
Repair: the older way counts strictly as well when the file chose it, and its report begins with a line that says so ("an older text, kernel-form:
statements are not shown"); or it is taken only by a switch.

**Answer: repaired, by a switch.** The command line chooses the reader. `check FILE.lf` always takes the new one; a text that begins with `kernel-form` is refused
there (status 1) with "this begins an older text, which check --old-text FILE.lf reads". With `--old-text`, the older reader's report begins with the line that it is
the older reader's, prints below each verdict the statement of each declaration of the text's own, and counts as `--strict-axioms` does: `k7.lf` gives 6. `k8.lf`
gives 1 by the new way. Our own callers have the switch. Faults `old-text-*`, `check-text-switch`: caught.

### Held
`--trust-imports`, `--kept`, `--own-seeds`, `-o x.lf`, `--all`, `--fast`, `--fuel`, `--record`, two files: status 4. `--no-kept`, `--rested-on`, `--closed`,
`-D debug.skipKernelTC=true`, `-o x.olean` change no verdict on an honest text. A changed `init.seed`: refused, 4. A changed `seeds.index`: not used, seeds read whole.
`LEANFORTH_LOADERS=0`, `LEANFORTH_ENGINE`, `LEANFORTH_COMMIT`, `LEANFORTH_SAME_FILES`: no change; `LEAN_NAT_MAX_SIZE=1`: status 2.
BOM or `( kernel-form )` in front: the new reader, status 1. `\word` without a blank is a comment for the launcher and an unknown word for the older reader: status 4.

## A. The class of --compare

No text was found that is in the class and is not Lean's but for such numbers. (In the tables "other number" means: the same command with a comment in it.)

### A1, medium, false refusal: an `initialize` with a `match`, a `for` or a nested `←` is not in the class
`cases/honest/{X,Y,Z}.lean`, turned by `convert` and compared: status 7, `different: 1 (initFn..)`, `only in Lean's: 1`, plain, `--no-kept` and `--final`. For example

    initialize lifted : IO.Ref Nat ← do
      let n := (← IO.mkRef 3)
      return n

Cause: the program's bound variables that Lean names carry a **second** made-up number (seen in Lean's module file of a `match`: 1162284403 in `x✝`, 1456167323 in the constant's name). Only the
numbers of constants' names are paired; an unpaired one must be the same. One such command also puts every other renamed constant of the file out of the class.
Conditions 1 and 3 on the page would allow these texts.
Repair: in the strict pass a number met for the first time on both sides makes a pair (one to one, for the whole file), instead of having to be equal. Tried: X, Y and Z have status 0 in all three modes, and
`r-order`, `v-bname`, `v-which` still 7. As tried it breaks one check of `tests/bridge/paired.fs` (`1 fn 2 fn name-renamed?` with no pair), so it needs a state of its own for that pass, not the
general rule. Until then say on the page that such programs are not in the class.

**Answer: repaired, narrower than the trial.** `src/bridge/renamed.fs` has a table of its own for numbers met first inside a compared pair. They pair one with one
for the whole file, and only in names of bound variables: with the trial's rule a made-up name that is *data* would have been paired too. `paired.fs`'s check holds
as it was. X, Y and Z give status 0 in all three modes, run from their folder; `r-order`, `v-bname`, `v-which`, `own-*` still 7. Faults `renamed-met-data`, `-many`, `-huge`, `renamed-lines-variable`, `quoted-by-variables`: caught.

### A2, medium: what `initialize` leaves is compared only when some constant is renamed
`cases/fill.pair`: `p1`, `p2` with other values; Lean's file has `@[init p1] opaque a`, `@[init p2] opaque b`, the text has them exchanged: **"the file's constants are all Lean's", status 0** (plain, `--final`, `--json`). With one
more nameless `initialize` in the file (`fill2.pair`) it is 7. `order.pair`: two nameless `initialize` with the same characters, in the other order: status 0 as well; with other characters (`r-order`) 7.
The page does say that the comparison covers constants and not attributes, and this is so for Lean files since before; but for a text the list is now at hand, and the answer should not depend on an unrelated command.
Repair: compare the list for every `.lf` file when both have it; say it on a line of its own, status 7.

**Answer: repaired.** The two lists are compared for every LeanForth text, whether or not a constant is renamed. Where they differ, or one cannot be read, a line of the
report says which, the JSON has the key `initialize`, and the status is 7. `fill`, `fill2` and `order` give 7, `ctl` 0. The page says so. Faults `inits-unasked`,
`inits-unread-same`, `inits-line-lost`, `inits-lean-file`: caught.

### A3, low
- A number that the file's own code wrote (`addDecl` of ``foo._@.X.7._hygCtx._hyg.1`` against 8, `own-num.pair`) is in the class. The page: "A name that a person wrote is never taken for another". Say "a name in Lean's made-up form".
- `implemented_by` on a renamed constant is not seen (`v-impl.pair`: `bar` is `renamed`; status 7 only for the macro itself), as for any constant. One word on it beside condition 3.
- `` ``foo `` of a renamed constant as data (`v-quote.pair`) is refused although condition 3 names it: here Lean writes the name with `Name.num`, not `mkNum`. Honest, status 7.
- A common constant that mentions a renamed one (`m-common.pair`) is `different`, though the pairing explains it. Honest, status 7; not on the page.
- Two equal nameless `initialize` commands (`same2.pair`): `different`, as the page says.

**Answers.** The page now says "a name in Lean's made-up form" and that a program can write one itself; it names `implemented_by` as not compared, and the constant of
both files that mentions a renamed one as `different`. That last one happens in Mathlib: the program of `#pibase_tags` (`Tactic/CrossRefAttribute`) uses the
`match` function of an `initialize` before it. The quoted ``` ``foo ``` and the two equal commands stay `different`: the owner approved the narrow class, and these are
refusals, not wrong acceptances. No code was changed for the five.

### Held (status 7, unless said)
Values exchanged (`r-value`), types exchanged (`r-type`), order of side effects with other numbers (`r-order`), `init` for `builtin_init` (`builtin`), another option default (`option-x`);
own numbers exchanged, a cycle of three and a chain (`own-num-x`, `own-cycle`, `own-chain`); an axiom with another statement (`m-axiom-x`); behind a renamed name: binder kind, variable name, hints by `abbrev`,
theorem for axiom, `opaque` for `def`, `unsafe`, `partial`, another proof, another universe, which of two helpers is used. An axiom equal but for the number is renamed, status 0, and named NOT PROVED.
Module files (`module` header): control 0, exchanged values and order 7, by `--no-kept` and `--final`. `--all --compare-all`, also with `--final` and `--separate`: control 0, order 7. `--json`: the same counts as the text.

## Faults planted by me (13, `tests/bridge/paired.fs` on a private copy)
Caught, 11: either list of `init` lost, number of members, program or filled constant not compared, two to one, one to two, loose left on, made-up form not asked, pairs of a try not removed, rivals by one side only.
Not caught, 2: `entries-count` (the count of entries in `entries-paired?`; the ordered list catches it later, so it may be redundant) and **`kinds-any`** (`simple-pair?` removed: inductives and the like let into the class, whose other parts are not compared). Add a test for the second.
The missing strict counting of B1 is a fault that the branch's tests do not catch either.

**Answer.** `kinds-any` has a test, a renamed quotient (fault `paired-any-kind`). `entries-count` is not redundant: a list with one entry more on Lean's side than the
text's passes without it. It is kept, with that test (fault `paired-more-entries`). Both caught.

## Not tried
A `.lean`-reader comparison on Mathlib files; a renamed inductive end to end (a macro that makes one is refused by Lean itself in the form tried); `extern`; stopping a comparison in the middle (`with-names?` in `staged.fs` sets its flag back by a plain store, read only);
a file whose code changes the list of `init` (the page admits it); a changed `LEAN_PATH`; the older reader's own rules; `--kept` with stored results that were tampered with. Gforth-fast only. No recorded suite was run again; the trial repairs were run on the cases named, not on the suites.
