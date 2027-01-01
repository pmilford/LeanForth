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
same bytes; the third has the same status and the same verdicts, without the statements that only a text's report shows. Faults `check-text-final` and `check-text-*`, `final-sorry-is-0`, `final-without-text`: caught. (2027-01-01: that "caught" came from the author's own runner and proves nothing; run anew with `scripts/mutants.py` on batch ten's joined head, and caught: see "The planted faults, run anew" below.)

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
gives 1 by the new way. Our own callers have the switch. Faults `old-text-*`, `check-text-switch`: caught. (2027-01-01: that "caught" came from the author's own runner and proves nothing; run anew with `scripts/mutants.py` on batch ten's joined head, and caught: see "The planted faults, run anew" below.)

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
as it was. X, Y and Z give status 0 in all three modes, run from their folder; `r-order`, `v-bname`, `v-which`, `own-*` still 7. Faults `renamed-met-data`, `-many`, `-huge`, `renamed-lines-variable`, `quoted-by-variables`: caught. (2027-01-01: that "caught" came from the author's own runner and proves nothing; run anew with `scripts/mutants.py` on batch ten's joined head, and caught: see "The planted faults, run anew" below.)

### A2, medium: what `initialize` leaves is compared only when some constant is renamed
`cases/fill.pair`: `p1`, `p2` with other values; Lean's file has `@[init p1] opaque a`, `@[init p2] opaque b`, the text has them exchanged: **"the file's constants are all Lean's", status 0** (plain, `--final`, `--json`). With one
more nameless `initialize` in the file (`fill2.pair`) it is 7. `order.pair`: two nameless `initialize` with the same characters, in the other order: status 0 as well; with other characters (`r-order`) 7.
The page does say that the comparison covers constants and not attributes, and this is so for Lean files since before; but for a text the list is now at hand, and the answer should not depend on an unrelated command.
Repair: compare the list for every `.lf` file when both have it; say it on a line of its own, status 7.

**Answer: repaired.** The two lists are compared for every LeanForth text, whether or not a constant is renamed. Where they differ, or one cannot be read, a line of the
report says which, the JSON has the key `initialize`, and the status is 7. `fill`, `fill2` and `order` give 7, `ctl` 0. The page says so. Faults `inits-unasked`,
`inits-unread-same`, `inits-line-lost`, `inits-lean-file`: caught. (2027-01-01: that "caught" came from the author's own runner and proves nothing; run anew with `scripts/mutants.py` on batch ten's joined head, and caught: see "The planted faults, run anew" below.)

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
text's passes without it. It is kept, with that test (fault `paired-more-entries`). Both caught. (2027-01-01: that "caught" came from the author's own runner and proves nothing; run anew with `scripts/mutants.py` on batch ten's joined head, and caught: see "The planted faults, run anew" below.)

## Not tried
A `.lean`-reader comparison on Mathlib files; a renamed inductive end to end (a macro that makes one is refused by Lean itself in the form tried); `extern`; stopping a comparison in the middle (`with-names?` in `staged.fs` sets its flag back by a plain store, read only);
a file whose code changes the list of `init` (the page admits it); a changed `LEAN_PATH`; the older reader's own rules; `--kept` with stored results that were tampered with. Gforth-fast only. No recorded suite was run again; the trial repairs were run on the cases named, not on the suites.

## Second look: `tr-texts-9` at 1d55ffc50

Private copy `review-compare-class/tree3`; cases in `review-compare-class/second/` (texts) and `cases/*.pair`. One process, nice 15, while `QUIET` stood.

### Verdict: FIX FIRST, one small change (C1). The answers to B1, B2, A1 and A2 hold.

### C1, medium: `struct[ field a ]` in an alternative of a match does not always open a
`second/v5.lf` (status 0, `surprise` accepted):

    lean[ inductive Mode | fast | slow ]lean
    lean[ structure Job where (fast : Mode) (size : Nat) ]lean
    open[ Mode ]
    def cost  Job explicit: j  Nat := match[ j | struct[ field fast .. ] => 1 | _ => 0 ] end cost
    theorem surprise  ' .slow 9 Job.mk cost 0 = := rfl end surprise

Read by LF_TEXT.md ("`field a` opens a"): the first alternative takes every job, so `cost` is always 1. For Lean `fast` is here the constructor `Mode.fast`: the alternative takes only fast jobs, and `cost` of a slow one is 0.
The same with a field `zero` and `open[ Nat ]` (`q1.lf`), and `q3.lf`, where `=> zero` then is `Nat.zero` and not the field. The general comparison cannot see it: both readings have the same words.
The paragraph on names in patterns does say that constructors stay what they are; but `field NAME` names a field, so a reader does not look for a constructor there. (`| zero =>` and `field zero := zero` are as that paragraph says.)
Behind `let:=`, `do-let←`, `for:` and `var:` Lean refuses it, "Missing cases" (`q4`, `u7`, `x1`, `p3`), where the type has another constructor.
Repair, tried (`review-compare-class/repair-2.patch`): in a pattern, a field without a value whose name is not `pattern-variable?` is refused: "say the field's pattern, `field NAME := p`". Then `q1`, `q3`, `v5` have status 1, and `p2`, `p4` and
`tests/elab/convert/values.lf` are as before; `tests/text/arms.fs` and `programs.fs` pass. `convert` writes `field zero` for Lean's `{ zero, .. }` (`v1.lean`) and must then write `field zero := zero`; that part was not tried.

**False refusal, low:** `| struct[ field px field py ] => ..` in a match, without `..` or `:=` (`w1.lf`): "Lean does not read this command as its words say it"; Lean's tree is written back as `set[ px py ]`. Lean itself accepts `| { px, py } =>` (`w1.lean`). Fails closed.

### 1. B1 and B2: hold
- `sorry` and an own axiom: 6 by `check`, also with `--json`, `--no-kept`, `--jobs 2`, `--no-machine-code`, `--loaders 0`, `--final`, `-D warn.sorry=false`. A text that imports a module file of a text with `sorry`: 6, by `check` and by `elab --final`.
- No file chose the reader: BOM, comments and blank lines, a tab and CR, `KERNEL-FORM`, `( c )`, `open[ Nat ]` or `import Init` before `kernel-form`, `\ --old-text` as first line, a file named `x --old-text .lf`: new reader each time, status 1 (6 for the text with the comment and `sorry`).
- Two files: 4, in both readers. A folder, a missing file: 4. `--old-text` or `--env` in the place of a value (`--rested-on --old-text s1.lf`): the older reader, which then refuses the option, 4; only the command line can do it.
- The older report: statement below each verdict, for texts with and without `--env`; an axiom gives 6, also over a library, and with `--fast`, `--checked`, `--jobs 2`; out of fuel 3; `--json` refused. `k8.lf` (own `False`) is 0 with `False : Prop` and
  `fermat : False` both shown, as the page says; it prints no "uses of this file", so the reader has to see it. Low.

### 2. A1, A2: hold
Second numbers (`b-*`, `c-*`): a consistent pair 0; two to one, one to two, over two constants, and a command's own number as a variable's: 7. **Data cannot hide there**: a name written out with `Name.mkNum` that carries the variable's number is `different` (`c-data`), while the same constant with an equal number in the data is in the class
(`c-same`, so the test is not empty). Objects and, for `c-same`, `c-data`, `b-one`, lines. Strings and numbers are compared as they are; a syntax kind is a name as data. By reading: a pair met in variables is never asked for a constant's name or for data.
X, Y, Z: 0. `fill`, `fill2`, `order`, `r-order`, `r-matchx`: 7, with the new line; `fill` by `--final` too. Controls 0.

**What of the same weight is still not compared** (status 0, "all Lean's", each exchanged or left out in `t-*.pair`, tried):

| What | What it changes | On the page |
| --- | --- | --- |
| `implemented_by` | what a program computes | yes, but only inside condition 4 |
| `extern`, `csimp`, `never_extract` | the same | only as "other attributes that a later file reads" |
| `export` | the name for other programs | the same |
| `instance` (which of two) | what a later file's statement means | yes, "instances" |
| `reducible`, `irreducible` | what a later file's tactics and instances find | only as "other attributes" |
| `simp` | later proofs | yes, "simp sets" |
| `noncomputable` | whether a program exists | no |
| `@[expose]` in a `module` file | whether importers see a body | no |

Not tried, by reading the same: `default_instance`, `macro`, `elab` and parser tables, `inline`, `specialize`, the compiled code itself. None was compared before this branch either. Recommendation: no code now; one sentence beside "It covers constants and imports" that names
`implemented_by`, `extern`, `csimp`, reducibility, `noncomputable` and `@[expose]`. Comparing `implemented_by`, `extern` and `csimp` as the init lists are is a plan row: they alone change a program whose constants are all equal.

### 3. The two commits in `src/text`, and `x of[ T ]`
`x of[ T ]` behind `do-let←`, `do-mut←` and `for:`, shadowing, changed by `do-to:=`, used in Lean text: each value as the words say (`p4`, `p6`, `x2`, `x3`). A name that is a constant of the file (`zero`) is the variable. `do-to← x of[ T ]` and `do-let:= x of[ T ]`: refused.
`5 3 % .succ` is `(5 % 3).succ`; `@sz.{1, 0} Type $ Nat $` and a notation ending in `%` read as written. No wrong reading found in `u Type` beside an earlier `variable u`, `decl_name%.` or the priorities by reading the change; of these only the first was run, in a text whose own mistake stopped it.

### Not tried
A kept folder that was tampered with; `LEAN_PATH` changed; `check` on Gforth 0.7.3; the character `'«'` (my text for it had a mistake of its own); the trial repair on the suites and on `convert`.

### Answers to the second look

- **C1 repaired**, a little more strictly than in `repair-2.patch`: in every pattern a field needs its `:=`, whatever its name, so that a text does not turn wrong when a later `open` makes the name a constructor's. `convert` writes `field zero := zero`; the message for the short form names the right one; LF_TEXT says why. The spelling `struct[ field a field b ]`, which the owner had approved, is changed by this for patterns; a value keeps it. Lean's `{ a }` and `{ a := a }` are a seventh difference that the round trip lets through by name and counts (`src/text/same.fs`). Faults `pattern-field-alone` and seven more.
- **The same trap elsewhere.** `tests/text/every-word.fs` finds by running them the words that bind what stands behind them (46 take a name, 60 a pattern) and holds them against two lists; a new one fails the test. What Lean does with a constructor's name at each form was asked of pinned Lean: one name alone is bound (`tests/elab/text/bound-names.lf`, a proof for each form); a name inside a pair or a structure outside an alternative is refused, "Missing cases" (`no-names.lf`); in an alternative it is the constructor, as the page says and as Lean's own text reads.
- **One more found by it:** `p by-obtain[ x ]` and `p by-rcases[ x ]` with a variable p give no new name in Lean (`rcasesCore`), and x behind them is whatever had the name before: `by-obtain[ fast ] fast by-exact` gave `Mode.fast`. Refused now, with the right word in the message, unless what is taken apart is surely no variable (faults `obtain-names-variable` and three more).
- **False refusal, low**: `| struct[ field px := px field py := py ]` is read.
- **A2**: ELAB names what is not compared; `implemented_by`, `extern` and `csimp` are plan row 9.4.10s.

## Third look: `tr-texts-9` at d4d4ba34b

Private copy `review-compare-class/tree4`, cases in `review-compare-class/third/`. One process, nice 15, while `QUIET` stood.

### Verdict: FIX FIRST. One wrong reading, high (D1); one of the same kind in `by-obtain[ ]`, medium (D2).

### D1, high: `var: struct[ field a := a ]` with one field gives the whole structure the name a
`third/c1.lf` (status 0, no axioms):

    lean[ structure W where a : Nat ]lean
    lean[ class Weight (α : Type) where weight : α → Nat ]lean
    lean[ instance : Weight Nat := ⟨fun n => n⟩ ]lean
    lean[ instance : Weight W := ⟨fun _ => 0⟩ ]lean
    open[ Weight ]
    def f  W Nat → := var: struct[ field a := a ] a weight fun end f
    theorem surprise  7 W.mk f 0 = := rfl end surprise

By the words a is the part, 7, and f gives 7. With the name b (`field a := b`, `c2.lf`) f does give 7. So renaming a variable changes the program. `a1.lf`: `W W →` with `a fun` is accepted too and is the identity.
Cause: `field-by-name` in `patterns.fs` writes the short `{ a }` for `a := a`, and `fun { a } => ..` is for Lean a function with an **implicit variable** a, no pattern. With `..` or a second field it is a pattern.
The comparison with Lean's reading does not stop it: an implicit variable is one of Lean's own kinds. **It is worse than before this round**: at 1d55ffc50 `field a := a` was read rightly (refused `surprise`), and only the short `field a` had the fault (`c4.lf`).
The same cause gives two false refusals: `let:= struct[ field a := a ]` with one field ("Lean does not read .."), and `fun { a := a }` stays Lean text in `convert` (`c3.lean`).
Repair, tried (`review-compare-class/repair-3.patch`; its variable is for the trial only): a field that stands alone in the braces, without `..`, is written in full, `{ a := a }`. Then `c1` and `a1` are refused, `c2`, `a3` and all of `a2` (`var:`, `let:=`, match, two fields) have the right values,
`c3.lean` is translated in full, `convert` of `values.lean` gives the sample byte for byte, and `tests/text/arms.fs`, `steps.fs`, `every-word.fs` pass. Writing every field in full is no way: three commands of `values.lean` then stay Lean text.
Add `c1` with its fault, and one-field structures to `bound-names.lf`: its structure has two fields, so it cannot see this.

### D2, medium: a name between `<< >>` that Lean gives to nothing
`third/s1.lf` and `r3.lf`, status 0, with `fast` an opened constructor as in C1:

    def f  Unit explicit: u  Mode := by u by-obtain[ << fast >> ] fast by-exact by-end end f
    def g  Mode Unit × explicit: p  Mode := by p by-rcases[ << m << fast >> >> ] fast by-exact by-end end g

`f` and `g` always give `Mode.fast`; by the words `fast` is a part of what is taken apart. Also `by-rintro[ << fast >> ]`. `rcases` drops names for which the constructor has no argument, without a word. The new rule looks at a lone name only, and by the value's form, not by what Lean did.
Repair that closes the class: in `by-obtain[ ]`, `by-rcases[ ]`, `by-rintro[ ]` refuse a name that already is something without the pattern, a constant of one part that Lean can see or a variable of the command, where it is used later; or ask Lean's goal behind the step whether the name is there. Not tried. At the least, a sentence on the page now.
Related, low: the rule lets a name with a dot pass as `h.1`. A variable `«a.b»` is taken for no variable, and `«a.b» by-obtain[ fast ]` gives `Mode.fast` (`r4.lf`).

### 1. C1 as built: holds
`v5`, `q1`, `q3`: refused, with the message that names the right form. With `:=` in an alternative, one and two fields: right values (`a2.lf`). In `for:` and `do-let←`: right (`a3.lf`).

### 2. The words that bind a name
**The list is not complete.** It has the 106 that the script's eight and six places can show; a word that needs something else around it is not seen, and the test does not say so: it binds "otherwise than listed" only where a place fits. Of the table's 339 words I looked through the other 275 or so (and the step words made by rows). Missing:

| Word | What Lean does |
| --- | --- |
| `do-result←`, `do-result<-` | binds the name (run, `d2.lf`) |
| `membership:` | names a fact; the loop's variable behind it is bound (run, `d2.lf`) |
| `do-let[`, `do-let←[`, `if-let[`, `if-let←[`, `else-if-let[`, `if:[`, `matches[`, `\|` of `match[` and `fun[` | patterns: a constructor's name is the constructor, as the page says (not run again here) |
| `\|` behind `by-cases-with` and `by-induction-with` | binds; too many names are refused (run, `d1.lf`) |
| `by-case:` | binds; too many names are refused (run, `d1.lf`) |

No entry of the list was found wrong but for `var:` with one field (D1) and the three of D2. Asked of Lean with the built Mathlib: `by-set:=`, `by-set:` bind the value (`m1.lf`); `by-choose[ ]` binds functions, and too many names are refused (`m6.lf`). `by-next`, `by-rename-i[ ]` with too many names: refused.
`by-ext[ ]`, `by-ext1[ ]`, `by-funext[ ]`, `by-introv[ ]` and `with[ ]` were not asked: they were passed over because they name things in proofs.
Recommendation: the test should also hold the two lists against every word of the table, so that each word is either listed or named as binding nothing.

**The newly refused `p by-obtain[ x ]` is right** for a variable: also through parentheses, a type, a notation, a macro of the file's own (`r6`, `r7`, `s3`, `s4`) and for two values (`r8`). With `equation: h` it is allowed, and Lean binds the name (`s2`).
What a correct text loses, low: a **constant**, `ex by-obtain[ h ]`. Lean's `obtain h := ex` with a theorem `ex` gives the name; `convert` keeps the command as Lean text (`o1.lean`), and the message speaks of a variable. `ex by-have:= h` says the same, so nothing is lost but the count.

### 3. The seventh difference, `{ a }` = `{ a := a }`: no set came through
With a `Singleton` instance for a structure L without the field and for W with it: `struct[ field a ]` as a value is refused, with an expected type, with a type behind it and without one, "Lean's reading, in words: `set[ a ]`" (`b1`, `b3`, `b6`); `struct[ field a := a ]` is the structure only (`b2`);
`set[ a ]` for W is refused by Lean as ambiguous (`b4`). The rule is asked only inside a field of Lean's structure, so a set never meets it. The loss, low: `struct[ field a field b ]` as a value, where `{ a, b }` can be a set too, is refused (`b5`), though the page gives `field b` alone for values; with `:=` once it is read.
Not tried with Mathlib's `Set`. The danger of the short form is the implicit variable, D1, and not the set.

### 4. The plan rows
- 9.4.10p (9.4.10s since the merge of batch 9): true. ELAB.md now names all that the table of the second look found.
- 9.4.10q: true; `by-intro[ x ]`, `by-intros[ x ]`, `by-rintro[ x ]`, `by-rename-i[ x ]` are refused as it says (`i1.lf`, `d4.lf`).
- Open and in no row that I found: the constant behind `by-obtain[ ]`, and `struct[ field a field b ]` as a value (`b5`).

### Not tried
The rest of the Forth review's changes (44 words without locals) as such; the trial repair on the full suites; `tests/text/same-leaf.fs` ends with status 1 in my copies with and without the repair, so it was run wrongly by me and says nothing.

### Answers to the third look

- **The kind is closed, not the cases.** What Lean made of each name is asked of Lean's own record, the info trees that an editor shows (`src/text/recorded.fs`; LF_TEXT, "Every name that a text gives is asked of Lean"). Refused is a name that the text gives or uses as given where Lean has a constant, and one that is used though Lean gave it to nothing. So the lists of `every-word.fs` need not be complete; they stay as a help for the writer of a new word.
- **Not built as "every name given must be recorded as given".** Lean does not elaborate the alternatives of `first` that it does not reach, steps without a goal, or quotations; measured, this rule would refuse right texts. A name that Lean gives to nothing and that the text then uses is always seen at its use.
- **Silent steps.** `wlog`, `injection`, `split_ifs` and a name without a type that is there already (`variable (R)`) record nothing. So a name that Lean gave to nothing is refused at its use only if it hid an older variable (the reader notes that when the word gives it, `binding-over`; `this` always counts as there); where none is older, Lean can mean only the new one. `wlog`, `wlog!` and `injection` are not asked even where they hide one: each gives its name or fails (read in their source). `split_ifs` drops a name with a warning only, so it is asked: a right text whose `split_ifs with h` hides an older h is refused, and a new name helps. This is the one place where a list still counts, and a missing row refuses a right text, never the other way round.
- **D1**: `{ a := a }` is written as it stands, the seventh difference is gone from the round trip, and one field alone without `:=`, which is no pattern for Lean behind `fun` and `let`, is refused with the right form (fault `field-alone-implicit`). With the guard `struct[ field a field b ]`, is read in patterns again.
- **D2**: refused by the guard, with the name and the place where the word gave it; `r4` (`«a.b»`) too.
- `v5`, `q1`, `q3`, `s1`, `r3` are in `tests/elab/text/other-names.lf` and refused by the guard alone; `c1` is there and is refused by Lean, since the text means now what it says. `own-binders.lf` has what must not be refused. Of the words of the table above, `do-result←`, `membership:`, `do-let[`, `do-let←[`, `if-let[`, `if:[`, `matches[` and the two `|` are in `bound-names.lf` with a theorem each or in `other-names.lf`; `by-case:` was there.
- The constant behind `by-obtain[ ]` and `struct[ field a field b ]` as a value are in plan row 9.4.10q.
- **Checked on this head:** of the cases of this look `v5`, `q1`, `q3`, `s1`, `r3`, `r4` and `m5` are refused by the guard, `c1` and `a1` by Lean (the text now means what it says), `c4` by the reader; `a2`, `a3`, `c2`, `c3`, `d2`, `d3` and `m1` are accepted, rightly; `m6` is refused by Lean as before; `m3` and `m4` are no texts for the reader; `m2` was not run, a module of Mathlib is not built here. False refusals, time and memory: [the design](../../design/LEANFORTH_TEXTS_9.md), "Measured" under "Names are asked of Lean".

## Fourth look: c3be12e5e..ddb002e10, `src/text/recorded.fs` (2026-12-31)

**FIX FIRST.** E1 (a name given for one goal and lost for another) and E2 (right texts refused, 5 of 23 files of
Mathlib) before the merge; both repairs are small, and that of E1 was tried. The launcher patch closes `check`.

Run on a private copy of ddb002e10 (`tree5`), one process at a time. Cases: `review-compare-class/fourth/`.
The eight named cases `v5 q1 q3 s1 r3 r4 m5` (guard) and `c1` (Lean, 7) are refused; `a2 a3 c2 d3` accepted, rightly.

### E1, medium: one place, two goals (or two alternatives)

The guard adds up what Lean recorded at a place. Lean reads one place several times: a step behind `<;>` or in
`by-all-goals` once for each goal, the value of `| p | q => v` once for each pattern. If the name is given in one and
lost in the other, the sum has both, and nothing is refused. All with status 0:

| Case | Text (Mode and Box as in s1) | Reads as | Is | Shown by |
| --- | --- | --- | --- | --- |
| `h3`, `h3b` | `by by-constructor <;> by-rintro[ << fast >> ] <;> fast by-exact` for `Unit Mode → Box Mode → ×` | both give back their part | the first is the constant Mode.fast | the definition's value only |
| `h1`, `g3b` | `u by-rcases[ << << fast >> >> \| fast ] <;> fast by-exact` | the same | the same | the definition's value only |
| `h2`, `g5` | the same with an older variable m in place of fast | the part of u | the older m | the definition's value only |
| `h17` | `match[ u \| m Sum.inl \| _ Sum.inr => m ]` | the m of the pattern | in the second, the older m | the definition's value |
| `g4` | the same **in a theorem's statement** | n of the pattern | the n outside | the statement as Lean and the kernel have it |
| `j1` | `o if:[ m some ] m m then-else` | the reader takes both for the new m | the second is the older m; LF_PROGRAMS line 188 says so | the value or the statement |

`g3` (the lost one last) is refused and `g3b` (the lost one in the middle) is not: the order decides.

**Weight.** A theorem's proof cannot be harmed: the kernel checks the statement. In h1 to h3 a *definition* made by
steps has another value than its words say, and a theorem about it (`ft` in each case, by rfl) is true of that value;
its own statement does not show it, the definition's value printed does. In h17, g4 and j1 the printed term shows it.
Lean's own text has the same trap. So medium, not high; but LF_TEXT says "every name that a text gives is asked of
Lean", and that is not so.

### Can the approach hold? Yes, in the same place, with another question

`recorded.fs` is the right place: only Lean knows, and the info trees say it. What does not hold is the question by
place and kind (a sum of three flags, and the reader's guess whether an older name was there). Ask by **identity**:
each record of a variable has Lean's own id. A use is wrong if, in **any** of its records,

1. it is a constant, and the name in the text has no dot (`h.symm` is two things at one place); or
2. it is a variable whose id Lean recorded at a place before the word's name, and not at that name itself. Places of
   names that the same word gives count as the name itself (`by-rcases[ h | h ]`).

Tried: `repair-5.patch` (a trial, with slow loops; not to be merged as it is). h1, h2, h3, h3b, g3b, g4, g5, h17 and
j1 are refused, `own-binders.lf` and `bound-names.lf` are accepted, and of 23 files of Mathlib it refuses none that the
branch accepts. Silent steps need no list for rule 2, since their new variable has no record before them; the exemption
of names without a type (`_ implicit: k`) is still needed. For j1 the reader should also end the names of `if:[` before
the second value, or the page should say that an older one of that name is refused.

### E2, medium: right texts refused

Files that `convert` writes and the head before the guard (d4d4ba34b) accepts are refused now. 5 of the 23 files of
Mathlib that I took: `Logic/Relation`, `Order/Defs/PartialOrder`, `Data/List/Chain`, `Data/Set/Finite/Basic`,
`Data/Nat/Init`. Three kinds:

- **A label of an alternative that is called like a hypothesis** (`k1`): `| fast => fast by-exact` behind
  `m by-induction-with`, with a hypothesis fast. The label is the case's name and stands for no variable; the reader
  notes it as a use of the hypothesis. Common in Mathlib (`refl`, `single`, `empty`).
- **Labels side by side** (`Data/List/Chain`, lines 226 and 950): `| nil | singleton =>` with `using:
  twoStepInduction`, "| gives the name 'singleton' here, and Lean reads the constant List.singleton".
- **A default for an inherited field** (`k2`, without Mathlib): `structure B extends[ A ] where field n := 3`. This
  gives no name either; Lean's `n` is A.n.

Repair: labels of `by-induction-with` and `by-cases-with` are neither given nor used, and `field NAME :=` without a
type in a structure is `name-known`. A test for each. The measurement over 129 files did not meet these: sweep again
with files that have `induction .. with` and `extends`, and keep the five.

### E3, low: an older variable that the reader does not know

- `h8`, `g6`: `n Vec explicit: v  Unit explicit: u .. u by-obtain[ << n >> ] n by-exact`, n bound by Lean itself
  (auto-bound): the n given back is that of `Vec n`. Status 0. In a definition's value; its type shows n. The trial does
  not see it: in the body n has another id. Repair: a name of the header that the words do not bind and that Lean
  records as a variable counts as there (`binding-over` not 0) for the words behind it. Not tried.
- `g1`, `g2`: the older name comes from a macro with `set_option hygiene false`, or from `tactic.hygienic false`. Only
  with such a Lean text in the file; say so on the page beside `this` ("Only `this` is known to come so" is not true).

### The named gaps

- `injection`: no hole. Lean's source fails with "too many identifiers" for each name it does not give, also when the
  goal is solved; `w1` is refused so.
- `wlog`, `wlog!`: no hole by their source (`MVarId.wlog` introduces h in both goals); not run.
- Steps not tried and steps without a goal: no harm found; no record, and no part of the result. Quotations: read only.
- Macros of the file (`g7`): `macro_rules` for `exact` gives Mode.fast for `p by-exact`, status 0. Named in
  LF_TEXT ("they can make something else of a sign"), stands in Lean text in the file; no matter of this guard.

### The launcher (`launcher-texts-9.patch`)

Run before and after, with real Gforth. **With the patch `check` on `bin/leanforth-checker` never starts the front
end**: 4 for `t.lf`, `./t.lf`, `'a b.lf'`, `./-d.lf`, a folder `d.lf`, a missing file, a link named `.lf`, options before the
file (`--jobs 2`, `--lean-path /x`, `--final`, `--old-text`), `--`, two files; 4 as an export that is none for `T.LF`,
`x.txt`, a link without `.lf`, `/dev/stdin`, `-`; the same through the PATH, a link called `leanforth`, from `/` and
with `bash`. `bin/leanforth check t.lf` stays 0.

One thing is left, low and older than the branch: `bin/leanforth-checker elab t.lf` still runs the front end (0), and so do
`convert`, `run`, `warm`, `build` and `seeds`. `launcher-5.patch` puts the same line behind the `esac`, for all commands:
then each gives 4 ("an unknown command: elab"), `check`, `version` and `help` as before. I recommend it in place of the other.

### Not done

Mathlib's own steps beyond m5 (`choose`, `lift`, `peel`, `ext` with a name too many: my texts `h18`, `h18b` were not
well formed), `do-trace`, files with `--final`, parallel proofs beyond what the 23 files have, time and memory of the
trial. No suite of the repository was run.

### Answers to the fourth look

- **E1: by the variable's id, as the trial showed, and with the context besides** (`src/text/older.fs`). A use is wrong if the variable that Lean has there is not at the name that the text gives, and was there by the same name in the last context that Lean recorded up to the word that gives the name: for a step the goals before it, for a term its own. The trial asked for a record of the variable at an earlier place; the context has the variable of a `variable` command too, which no name in the command need have mentioned (`v3` in `tests/elab/text/two-goals.lf`).
- **A constant** is refused in any reading, as in the trial. For `h.symm` it is not asked whether the text has a dot: Lean records `Eq.symm` at the whole and h by itself below it, and a whole without h below it is a constant's name. So `fast.toNat` is refused where one goal has Mode.fast (`c5`).
- **All cases of `fourth/`:** `h1`, `h2`, `h3`, `h3b`, `g3`, `g3b`, `g4`, `g5`, `h17`, `h6` are refused; so are `h8` and `g6` (E3: the step's own goals have the n that Lean bound) and `g1` and `g2` (the variable of a macro, `tactic.hygienic false`), which the look had left open. `h10`, `k1`, `k2`, `k3`, `j1`, `j3` and `g7` are accepted; `k4` asks for `' List.singleton`, as before; `w1` and `j2` are Lean's errors. In the tests: `two-goals.lf` and the end of `own-binders.lf`.
- **E2:** the label of a case stands for no variable and gives none, also the second of two side by side (`tag+`); a field without a type is an inherited one and no new name.
- **Found by the sweep, after the trial's 23 files:** a name of one alternative only (`a b lt_or_ge by-rcases[ h | h' ]`, in the second goal the older h is meant: `SetTheory/Ordinal/Notation`), a name behind `by-clear[ h ]` (`Topology/Instances/CantorSet`) or `h by-obtain[ .. ]` (`LinearAlgebra/RootSystem/GeckConstruction/Basic`, where h is then a function of the file), and `by-split-ifs at[ h ] with[ p q ]`, whose `h` Lean reads again when p is there (`Basic/Sign/Defs`, `Measure/Typeclasses/ZeroOne`). Repaired, each with tests and faults; the first one leaves a gap that the design names.
- **What fell away:** the list of silent steps, the reader's guess whether an older name was there, `this`, and a name twice in one list.
- **`if:[`:** the first of the two ways that the look names: the names end before the second value (`named-outside`, `src/text/terms.fs`), so `j1` is accepted and means what the page says. Refusing it, as first built here, refused `outer` of `tests/elab/convert/values.lean`, a text that was right.
- **The launcher** is the reviewer's second patch, with a test for each of the six commands (`test_checker_launcher.py`, fault `checker-elab-runs`).
- **Measured again:** 251 files of Mathlib read on one commit with the code of these answers, 152 of them those of the looks before and 99 new ones with `induction .. with`, `extends`, `<;>` or many patterns: 249 accepted on trust (`--trust-imports`); `RingTheory/WittVector/MulP` stops in the checker as before, with no name refused; `Topology/EMetricSpace/Paracompact` is refused, and was accepted before. There `rfl` in a pattern takes the i of the fact `Hgt` away, and the i behind it is for Lean an older one, from around the fact: the text, as Mathlib's own, reads as if it were the fact's. With another name for the fact's i the file is accepted.
- **What was run.** On the last commit before the merge of batch 9: the 251 files, all of `tests/elab/text` (Mathlib's own two parts not), 96 quick test files, each changed fault (2027-01-01: by the author's own runner, which proves nothing; see "The planted faults, run anew" below). On the merge: the quick files (but not `tests/text/every-word.fs`, which was red there, as the fourth Forth look found), eight texts of `tests/elab/text`, eleven files of Mathlib, the faults whose text had moved, and `tests/cli/test_leanforth.py`: 169 of 170 pass, and `test_elab_listed` fails on batch 9's own head 4d19ac111 too (the test does not know how `build` reads `--source` and `-o` now). Three files of Mathlib, twice each with the code before and after: 62.8 s and 62.1 s, the same memory.
- **Not run:** `pre-tier.sh`, `cover-changed`, the other faults that the branch reaches, Gforth 0.7.3, the 465 files of programs.

## Fifth look: 4d19ac111..c52fe01ca (2027-01-01)

**FIX FIRST**, for F1 alone: a theorem's statement can still have an older variable where its words give a new one. The
repair is one rule from Lean's own record, and it was tried. F2 and F3 are low: a sentence on the page is enough.

Run on a private copy of c52fe01ca, one process at nice 15. Cases: `review-compare-class/fifth/`. The Forth is the
other reviewer's; I read `older.fs`, `recorded.fs` and the five words named for what they let through only.

### The fourth look

- **E1: answered.** h1, h2, h3, h3b, g3, g3b, g4, g5, h17 are refused. Asking by id and by the goals before the step is
  better than my trial: it needs no list and no guess.
- **E3: answered**, and more than asked: h6, h8, g6, and g1, g2 too.
- **E2: answered.** `Logic/Relation`, `Order/Defs/PartialOrder`, `Data/List/Chain`, `Data/Set/Finite/Basic` and
  `Data/Nat/Init` are accepted again, k1, k2, k3 too; so are 15 more files of Mathlib, most with `rfl` in patterns.
- **Launcher: answered.** `elab`, `convert`, `run`, `warm`, `build`, `seeds` and `check t.lf` all give 4 on
  `bin/leanforth-checker`; `bin/leanforth check t.lf` gives 0.
- j1 (`if:[`): accepted and as the page says. Good.

### F1, medium: Lean renews a variable in a `match`, and it has a new id (`s7`, `s8`)

```text
theorem s
  Nat explicit: n   n Fin explicit: i   i.val 3 < explicit: h
  match[ n tuple[ ] Sum.inr n Fin Unit ⊕ : | k ' .inl i $ | k ' .inr _ $ => i.val 3 < ]
:= h end s
```

Status 0. As with g4 the words read as the i of the pattern; in the second alternative it is the i of the header. g4 is
refused and this is not, because the type of i depends on n, which is matched: Lean takes the older i away and gives
it back with a new id (`generalizing`), which no context before the word has. Ordinary for dependent types, and it is
**in the theorem's statement**; the kernel's statement is right and shows it, when printed: there i is matched too.

**Repair (tried):** Lean records each such renewal, `FVarAliasInfo` (new id, old id; Lean/Elab/Match.lean, and the steps
`induction`, `cases`, `replace`, `generalize`). Ask `there-before?` of the variable, then of what it was before, and so
on; stop where the variable is at the name that the text gives. Without that stop the parameters of a class are refused
(`Order/Hom/Bounded`), for Lean renews those too. Trial: `repair-6.patch` (not to be merged as it is).

### F2, low: a step renews it and does not say so (`q1`, `q3`, `q4`, `t4`)

`a b = True ∧ explicit: h .. h by-obtain[ << rfl << j >> >> ] j.val by-exact`, with an older j in `b Fin`: True has no
part for j, `rfl` replaces b, and the older j comes back with a new id. Status 0. The same with `<< m >>` of a Unit u when the
type of the older m names u, and when a later `by-subst` renews it. `rcases` records no renewal, so F1's rule does not help.
Only inside a proof or the value of a definition made by steps, never in a statement.

Either name it on the page (today it says that an older variable is found wherever it comes from), or ask one thing more:
`rcases`, `obtain` and `rintro` tell Lean every name that they give (`RCases.lean`, `.one`), so a name of theirs that Lean
has in no goal, and that is used, was lost. Tried in the same patch: all four are refused. `this` must be exempt: without that
`later` of `own-binders.lf` is refused wrongly.

### The gap that the author names

Real (`a1`): `by-constructor <;> by-rintro[ << << m >> >> | k ] <;> m by-exact` for a Unit in one goal and a Box in the other
gives the older m in the first; status 0. With a constant it is refused (`a2`). **No statement can have it:** the exemption is
given only to a pattern `p | q` of a step; the alternatives of a `match` are asked one by one. So it is inside a proof, which cannot be
harmed, or in the value of a definition made by steps, which shows it when printed. It needs a name too many, an older variable
of that name and type, and two goals for one step. **Naming it is enough**, but on the user's page (LF_TEXT) and not
only in the design.

### Paracompact

The refusal is right by the page's rule. `rfl` of `z = i` takes the i of Hgt away, and `H n (by lia) i` has the i of the
step before: a reader of the words, and of Mathlib, takes it for that of Hgt. It is inside a proof, so nothing false was proved
before either.

**F3, low:** `convert` writes that file, says "LeanForth file written" and nothing of this, and `elab` then refuses it. It fails closed,
but a user is left with a text that cannot be read. `convert` should name the place, or write such a command as Lean text; a plan row
will do.

### The trial, measured

s7, s8 and the four of F2 are refused; h10, k1, k2, j1, a4 accepted; `bound-names` and `two-goals` as on the branch; 20 files of
Mathlib accepted as on the branch, Paracompact refused by both; `own-binders` has the one wrong refusal named in F2. Time was not measured.

### Also seen

- `a3`: behind `m by-rcases[ .. ]` the name m is the older m, and the text may use it. The page says so; steps only.
- `constant-met` refuses a constant also for a name of one alternative (`[ h | h' ]` with an open constant h in the second
  goal). A right text could be refused there; a new name helps. Read only.

Not run: `ext`, `choose`, `lift` and `peel` of Mathlib with a name too many, programs (`do`) beyond j3's kind, `--final`, any suite.

### Answers to the fifth look (2027-01-01)

- **F1: by Lean's own record, written anew** (`src/text/older.fs`, `recorded.fs`). Each `FVarAliasInfo` is kept as a map from the new id to the old one; where a use is asked about, the ids that the variable had are asked about too, the newest first. It stops at the first one that Lean has at the name that the text gives (then the word gave it) or that was there before the word (then it is an older one). `s7` and `s8` are refused, as `r1`, `r2` and `r3` of `tests/elab/text/two-goals.lf` (a statement, a value, a match in another one); `r4` and `r5` are right and accepted. Unit tests for both outcomes, for a variable renewed twice and for the stop; faults `renewal-unrecorded`, `renewal-once`, `renewal-past-the-name`, `renewal-turned`.
- **F2 and the gap `a1`: named** in [LF_TEXT](../../user/LF_TEXT.md#every-name-that-a-text-gives-is-asked-of-lean), with the text of each and what a reader sees. The further question of the trial (a name of `by-rcases[`, `by-obtain[` or `by-rintro[` that Lean has in no goal) is not built.
- **F3:** plan row 9.4.10t.
- **Found by the sweep: programs.** Lean's `do` notation records an alias too, from each value that a variable of `do-mut:=` gets to its first one. With the rule above, as first built, `Tactic/ITauto` and `Tactic/Sat/FromLRAT` were refused, which were accepted before: the words said that `decs do-to:= ..` gives `decs`, and the first `decs` is older than that word. Now `do-to:=` and `do-to←` give no name: the name there, and every one behind it, stands for the variable of `do-mut:=` (`changed-target`, `src/text/actions.fs`), which is what they do for Lean and for the reader of the text. Lean has the first value's id there, so the walk over the ids ends at it. Tests `r6` to `r8` of `two-goals.lf` and in `recorded.fs`; faults `changed-a-new-one`, `changed-names-stay`, `changed-place-stays`. The trial would have refused both files as well: the 21 files of the look have no such program.
- **Measured:** with `56bea6604`, before the repair for programs, the 251 files of the answers to the fourth look and the reviewer's own copies of 21 files. Of the 251, 247 are accepted on trust, `ITauto` and `FromLRAT` refused as said, `MulP` stops in the checker as before, and `Paracompact` is refused as before; of the 21, 20 are accepted and `Paracompact` is refused. With `c78b33e73`, after that repair, the 26 of the 251 that have `do-to`: all accepted, those two too. The other 225 were not read again; the repair changes only what stands behind `do-to`. The cases of `fifth/`, at `56bea6604`: `s7` and `s8` refused; `h10`, `k1`, `k2`, `j1` and `a4` accepted; `q1`, `q3`, `q4`, `t4` and `a1` accepted, which is what the user's page names now.
- **Not run:** `pre-tier.sh`, `cover-changed`, the other faults that the branch reaches, Gforth 0.7.3, the 465 files of programs.

## Sixth look (F1 and do-to only): c52fe01ca..16285c2a7 (2027-01-01)

**FIX FIRST**, for G1 and G2, two small repairs in the same two words (`repair-7.patch`, tried). The rest holds: F1 is answered
for statements, and I found no text with `do-to` whose name means another variable. With these two and their tests in,
no further look from me is needed.

Run on a private copy of 16285c2a7, one process at nice 15. Cases: `review-compare-class/sixth/`.

(My fifth look stood for some hours in the wrong folder, `review-compare-class/REVIEW-compare-class.md`; it is above now.)

### 1. F1: following `FVarAliasInfo`

- s7, s8, s6 are refused. Chains: `c1` (renewed twice, the name lost in the inner match) and `c2` (lost in the outer, used in the
  inner) are refused; `c3` (i given by the first match, renewed by two more, and two in a statement) is accepted, rightly; `c4`
  (the same as s8 in a program's `match-with`) is refused.
- `met-as` changed while asking: sound. Each record (one variable at one place) is asked once, by `met-each`, and has its own
  `met-as`; the map is found by the variable's id and the place, not by `met-as`. Several goals give several ids, so several records.

#### G1, medium: a ring hangs the command

`ring2.lf`, a whole file: an `elab` of its own pushes two renewals that name each other. `elab` did not end; stopped
after 280 s. Nothing is accepted, but a check that never ends and says nothing is no answer. It is R1 of the Forth look,
now with a real text. I found no ring made by Lean's own steps (`e4` was my try: x = y in one goal, y = x in the other; it ends).

#### G2, low: the newest record hides the one that counts (`e2`, `e3`)

This is what the direction does. Lean's `cases` on `z = m` writes a record too: the variable that stays is the id, the one that
went is its base. One that stays can have a record already, from when it was renewed. The map keeps one base for
each id, and the later one wins. So the older m, renewed by `k by-cases-with` (Lean says so), then joined with a z, is no longer
known as the older m:

    u by-rcases[ << m >> ]   k by-cases-with ..   by-intro[ z h ]   h by-cases-with | refl => m.val by-exact

Status 0. `e1`, the same without z and h, is refused. Only behind steps, so in a proof or in a value made by steps; no statement: a `match` in
a term gives each renewed variable a fresh id and one record.

#### The two questions

(a) **The direction alone** lets no wrong name through and refuses no right one that I could find or think of. When the newer variable is named as "the one before",
the two are equal by the very equation that was taken apart, and the own id is asked first. `e4` and `e5` (`h by-cases-with | refl =>` with
x and y in both orders, then the name x or y) are accepted. `e6` is refused: an x given by `by-intro[ x h ]` with `h : x_old = x`, then
`cases`; Lean keeps the older x. That is the page's rule and has nothing to do with the records (the own id decides); another name helps.
The harm is in the overwriting, G2.

(b) **The bound is needed and is enough for G1. It does not repair G2.** The direction need not be known: keep the **first** record of an id
and drop later ones. A renewed variable's first record is that of its making, for Lean writes it when it makes the variable.

Tried together (`repair-7.patch`: one line in `renewal-met`, and the bound as the Forth look has it): `ring2` ends, e2 and e3
are refused, e1, e4, e5, e6 as before; `own-binders`, `bound-names`, `two-goals` as their `.out`; the 20 files of Mathlib accepted,
Paracompact refused; all cases of this look and h10, k1, k2, j1, j3 as on the branch. ITauto and FromLRAT were not run with it: run
the 26 files with `do-to` again. Correct the comment "the new id is made after the old one" and add e2 and a ring as tests.

### 2. `do-to:=` and `do-to←`

No wrong name found. Lean itself closes most of it: a `mut` variable cannot be shadowed by `do-let`, `if-let[`, `match-with`, `do-let[`, `for:`, a
pair, `catch:` or a second `do-mut` (d1, d2, d4, d10, d11, d16, d17, d22, d23, d24: all Lean errors), and nothing but a `mut` one can be
changed (d7; d9 in a nested `do[ ]do`).

- Right, and accepted: a mut s in a branch with the s of the header behind `then` (`d5`, value 9 checked by `rfl`); a mut from `do-lean[ ]lean`
  with an older s in the header (`d6`); an older `do-let` s before the mut one (`d12`); a function's own s between two changes (`d13`, value 10);
  two blocks with a mut s each (`d8`); loops, `while`, `try`, pairs, one name in sibling blocks (`m0`), and the same with Lean's older `do`
  (`backward.do.legacy`, `m0l`).
- Refused, rightly: a name lost in a pattern behind a change, where Lean has the mut s (`d19`, in a loop `d20`, in a match `d21`), and the older m
  of `| m Sum.inl | _ Sum.inr => m do-to:= s` (`d18`).
- Lean does let the name of a **proof** hide a mut one: `membership: s` (`d25`) and `do-if: s` (`d3`). d25 is refused with "do-to:= gives the
  name 's' here", which is no longer how `do-to` is described; d3 is Lean's type error. Nothing wrong is accepted; not worth a change.

### 3. The page

The two cases on LF_TEXT are true: `t4` and `a1` are accepted on this head as it says, and neither can be in a statement. One addition: a
step can renew the older variable also without an equation, when its type names the value that is taken apart (`q1`: `u by-rcases[ << m >> ]` with an
older m whose type depends on u). "`rfl` in the pattern itself does this too" could become "`rfl` in the pattern, or taking apart a value that
the type of the older one names, does this too". If G2 is not repaired it belongs there as well.

Not run: any suite, Mathlib's own steps with silent names together with `cases`, time and memory.

### Answers to the sixth look (2027-01-01)

- **G1:** the bound, in the form of the Forth look's R1. `ring2` is `tests/elab/text/renewal-ring.lf`.
- **G2:** the first record of an id counts, a later one is dropped (`renewal-met`). `e2` and `e3` are `r10` and `r11` of `two-goals.lf`, both refused; by hand in `tests/text/recorded.fs`, in both orders; fault `renewal-last-counts`. The patch asked `nmap-of`, here it is `nmap-has?`, which answers the same.
- **The comment** in `older.fs` no longer says that the new id is always made after the old one.
- **The page** has the addition. `d3` and `d25` stay as they are, as the look says.

## The planted faults, run anew on batch ten's joined head (2027-01-01)

On this branch the author ran the planted faults with a runner of their own. It counted any error as "caught", a missing test file and a time-out too, and never ran the test on the unchanged source first. So no
"caught" of the author on these pages, or in the branch's commit messages, is evidence. It came to light by `text-end-elaborated`, whose test was a file that nobody had written; its test is `tests/text/lean.fs` now.

The integrator of batch ten ran all 257 faults that the two branches of the batch added or changed with `scripts/mutants.py`, which first sees each test pass on the unchanged copy: 127 at `360e01bc0`, 129 at `8fad04ca9`, and
`text-end-elaborated` with its right test: **257 caught, none survived.** Seven ended otherwise than with status 1, and were read one by one. Six are an invalid memory address (139), each where the fault lets
a wrong object through, or at the line of the test that asks for what the fault breaks: `imports-unshaped`, `imports-no-array`, `imports-lengths-unasked`, `quoted-one-side`, `texts-told-dropped`, `text-end-elaborated`.
One is the endless loop that the fault `renewal-ring-unbounded` makes, ended by the limit of 20 s in its own test.
`scripts/mutants.py --check` names a fault whose test file is not there from now on. The faults that the reviewers planted by hand are not meant here: they were run by the reviewers.
