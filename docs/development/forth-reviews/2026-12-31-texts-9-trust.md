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
- **A2**: ELAB names what is not compared; `implemented_by`, `extern` and `csimp` are plan row 9.4.10p.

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
- 9.4.10p: true. ELAB.md now names all that the table of the second look found.
- 9.4.10q: true; `by-intro[ x ]`, `by-intros[ x ]`, `by-rintro[ x ]`, `by-rename-i[ x ]` are refused as it says (`i1.lf`, `d4.lf`).
- Open and in no row that I found: the constant behind `by-obtain[ ]`, and `struct[ field a field b ]` as a value (`b5`).

### Not tried
The rest of the Forth review's changes (44 words without locals) as such; the trial repair on the full suites; `tests/text/same-leaf.fs` ends with status 1 in my copies with and without the repair, so it was run wrongly by me and says nothing.

### Answers to the third look

- **The kind is closed, not the cases.** What Lean made of each name is asked of Lean's own record, the info trees that an editor shows (`src/text/recorded.fs`; LF_TEXT, "Every name that a text gives is asked of Lean"). Refused is a name that the text gives or uses as given where Lean has a constant, and one that is used though Lean gave it to nothing. So the lists of `every-word.fs` need not be complete; they stay as a help for the writer of a new word.
- **Not built as "every name given must be recorded as given".** Lean does not elaborate the alternatives of `first` that it does not reach, steps without a goal, or quotations; measured, this rule would refuse right texts. A name that Lean gives to nothing and that the text then uses is always seen at its use.
- **Silent steps.** `wlog`, `injection`, `split_ifs` and a name without a type that is there already (`variable (R)`) record nothing. So a name that Lean gave to nothing is refused at its use only if it hid an older variable (the reader notes that when the word gives it, `binding-over`; `this` always counts as there); where none is older, Lean can mean only the new one. `wlog`, `wlog!` and `injection` are not asked even where they hide one: each gives its name or fails (read in their source). `split_ifs` drops a name with a warning only, so it is asked: a right text whose `split_ifs with h` hides an older h is refused, and a new name helps. This is the one place where a list still counts, and a missing row refuses a right text, never the other way round.
- **D1**: `{ a := a }` is written as it stands, the seventh difference is gone from the round trip, and one field alone without `:=`, which is no pattern for Lean behind `fun` and `let`, is refused with the right form (fault `field-alone-implicit`). With the guard `struct[ field a field b ]`, the spelling that the owner approved, is read in patterns again.
- **D2**: refused by the guard, with the name and the place where the word gave it; `r4` (`«a.b»`) too.
- `v5`, `q1`, `q3`, `s1`, `r3` are in `tests/elab/text/other-names.lf` and refused by the guard alone; `c1` is there and is refused by Lean, since the text means now what it says. `own-binders.lf` has what must not be refused. Of the words of the table above, `do-result←`, `membership:`, `do-let[`, `do-let←[`, `if-let[`, `if:[`, `matches[` and the two `|` are in `bound-names.lf` with a theorem each or in `other-names.lf`; `by-case:` was there.
- The constant behind `by-obtain[ ]` and `struct[ field a field b ]` as a value are in plan row 9.4.10q.
- **Checked on this head:** of the cases of this look `v5`, `q1`, `q3`, `s1`, `r3`, `r4` and `m5` are refused by the guard, `c1` and `a1` by Lean (the text now means what it says), `c4` by the reader; `a2`, `a3`, `c2`, `c3`, `d2`, `d3` and `m1` are accepted, rightly; `m6` is refused by Lean as before; `m3` and `m4` are no texts for the reader; `m2` was not run, a module of Mathlib is not built here. False refusals, time and memory: [the design](../../design/LEANFORTH_TEXTS_9.md), "Measured" under "Names are asked of Lean".
