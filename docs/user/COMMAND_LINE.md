# The command line: `leanforth`

Plan tasks 3.4.1 to 3.4.3, and the command line's part of 6.5.2.
`bin/leanforth` checks a Lean export with LeanForth's first checker,
which has not passed its review gate (`AGENTS.md`): every result it
accepts is printed *accepted* with the axioms it depends on. Until the owner
approves the checker, Lean's own kernel is the referee. `check` takes
exports of any size: it stages the export with the importer stage and
feeds it to the checker, whose stores grow to fit, so a whole library is
checked from the command line — all of Lean's `Init`, 59,349
declarations, in [about twelve minutes](#a-whole-library-leans-init). Most
of a real library may still end *unsupported* or *unknown*: metadata and some
recursor reductions are not built yet (`capabilities` lists them); nested
inductive types are (they are accepted). `check` also checks LeanForth text
(`FILE.lf`, since 2026-11-12: [checking LeanForth text](#checking-leanforth-text), plan
8.2.1c-d); unsafe and partial declarations are
*skipped*, as Lean's own checker skips them (below). The
counts of Init below are a snapshot of 2026-11-04, before `let`,
literals, projections, quotients and mutual blocks were merged; on
build `b74a04d`, after this snapshot, all 729,263 Mathlib declarations were accepted (not re-run since). Two commands keep the first,
small path —
`check --record` and `replay` hold 64 names, 64 levels, 64 term
nodes and 32 declarations per export ([small exports](#small-exports-check---record-and-replay)).

Every example on this page is run by `make test` (the shell and Forth
examples) and `make check` (the Lean ones), and must print exactly what is
shown; the `text` blocks are measured runs, shown as they were printed.

## Checking a Lean export

From the repository root:

```console
$ bin/leanforth check tests/reference/composition.ndjson
composition: accepted; axioms: none
1 declaration: 1 accepted
accepted: 1; axioms: none
```

`check` reads the export with LeanForth's own reader, written in Forth;
no Python or Lean runs. It checks the export against its *manifest*,
`tests/reference/composition.ndjson.manifest.json`, which LeanForth's
export step wrote beside it (see [Manifests](#manifests)), while it
stages it into the importer's compact store
([staging](../development/NDJSON_READER.md#staging-into-the-compact-store)),
and hands the staged declarations to the checker in file order
([feeding the checker](../development/NDJSON_READER.md#feeding-the-checker)).
Then it checks every declaration in file order, each with the same
checker and rules as [the first check](FIRST_CHECK.md) — and an inductive
type's declarations together, as [one block](../programming/INDUCTIVE_BLOCKS.md)
— and prints one line per declaration with its verdict, then a summary.

## The example in three forms

**Mathematics.** For all propositions *A*, *B*, *C*: if *A* implies *B*
and *B* implies *C*, then *A* implies *C*,

$$\forall A\, B\, C : \mathrm{Prop},\ (A \to B) \to (B \to C) \to A \to C,$$

proved by $\lambda f\, g\, a.\ g\,(f\,a)$. It uses no axiom.

**LeanForth Forth.** The command line is a thin wrapper: `bin/leanforth`
runs `src/main.fs` and its word `cli-main`. The same check from a Forth
session is one word, `cli-check ( c-addr u -- code )`, which prints what
the command prints and leaves the exit code. `cli-options` restores the
defaults (manifest checked, fuel 100,000,000 per declaration):

```forth
cli-options
```

```forth
s" tests/reference/composition.ndjson" cli-check .
```

```text
composition: accepted; axioms: none
1 declaration: 1 accepted
accepted: 1; axioms: none
0
```

**Lean.** Lean 4.35.0 accepts the same theorem and lists its axioms:

```lean
theorem composition {A B C : Prop} (f : A → B) (g : B → C) : A → C :=
  fun value => g (f value)
#print axioms composition
```

```text
'composition' does not depend on any axioms
```

## Checking LeanForth text

`bin/leanforth check --seeds SEEDS --lean-path "$(lean --print-prefix)/lib/lean" FILE.lf` checks a [LeanForth text](LF_TEXT.md), the kind that `convert` writes
(built on branch `tr-texts-9`, 2026-12-31). It is [the final run](ELAB.md#the-final-run) of `elab` on that file: the same report and exit status, the
checking done in a process that ran none of the file's code, and the axioms counted as with `--strict-axioms`. It takes the options of `elab --final`.
A proof that interrupts itself is still not seen: the status is 0 and the theorem is missing from the report (Lean issue 17691). So look for your theorem's name in the report.

The command line alone chooses the reader, never the file: `check` of somebody else's text is always the final run, unless you say otherwise. A text for the older reader is refused by
it (status 1) with a message that names the switch. It gets that far only with the seeds and Lean's module files: without seeds `check` ends before it reads the text (status 4,
`no seeds`), and without `--lean-path` with status 1 and `unknown module prefix 'Init'`; neither message names the switch.

**Older texts** still go through the older reader, which needs neither seeds nor anything of Lean's, with **`--old-text`**, or when a library or its data is given, by `--env`, `--snapshot`
or `--elab-data`. Its report begins with a line that says so, and gives below the verdict of each declaration of the text what it says: look there whether the text proves what you think, or
defines a `False` of its own. The status goes by the text's own declarations, as in the final run: 6 when one of them rests on `sorryAx` or on an axiom of the text's own, also through a
theorem of the library. What else the library holds does not count, and a note says so if something in it is NOT PROVED (most exports hold `sorryAx` itself); with `--strict-axioms` it
counts too. The rest of this section is about these texts.

**Status, 2026-11-12: integrated, review gates pending** (plan tasks 8.2.1c and
8.2.1d; [ADR 0017 Amendment 2](../adr/0017-leanforth-syntax.md#amendment-2-leanforth-text-checked-by-the-kernel-2026-11-12)).
`check` also takes a file of [LeanForth text](LEANFORTH_SYNTAX.md), whose
name ends in `.lf`: theorems, definitions and proofs written as Forth
words. LeanForth's words build each declaration's terms, the terms go to
the same checker as an export's, and the report is the same: one line per
declaration with its verdict, the
axioms and the [exit status](#exit-status). No Lean tool runs. Such a
file is in the **kernel form** (proof terms written in full), which its
first word says: `kernel-form`. Without it the text is read as natural
LeanForth, the default since 2026-11-12 (ADR 0021; plan FE1), which is
read into syntax trees and elaborated at each `end` (plan S1, branch
`s1-elab`: written and tested alone; [the elaborator](ELABORATION.md)):
with the library's elaboration data (`--elab-data`; without it every
natural declaration stops with error 139), names, applications, `=`,
binders, numerals, `+`, term proofs and tactic proofs work today (plan S2,
integrated 2026-11-17): `by-rfl`, `by-exact`, `by-induction` with
`by-case:`, `by-induction-with` with its `|` cases, `by-rw[ ]` and
`by-rewrite[ ]`, with Lean's smart unfolding of recursive definitions such
as `Nat.add`. A kernel-form word such as `Prop` stops with error 70, "not
supported yet" (exit 2), and nothing is checked
([two forms](LEANFORTH_SYNTAX.md#two-forms-kernel-form-and-natural-leanforth),
[tactic proofs](LEANFORTH_SYNTAX.md#tactic-proofs-read-and-run-once-statements-are-elaborated)).
FE1's theorem $0 + n = n$ in natural LeanForth, by induction and
rewriting, against S2's slice of `Init` and its elaboration data:

```console
$ bin/leanforth check --env tests/front/s2-slice.ndjson --elab-data tests/front/s2-slice.elab.ndjson tests/front/01-zero-add-rw.lf | grep "^zero_add"
zero_add'': accepted; axioms: none
```

Without the elaboration data the same file stops where its declaration
ends:

```console
$ bin/leanforth check --env tests/front/s2-slice.ndjson tests/front/01-zero-add-rw.lf; echo "exit status $?"
note: an older text, read by the older reader; below each verdict, what it says
error: unsupported: the LeanForth text was not checked: error 139 at line:col 17:1 (token `end`): not supported yet: an elaboration step (plans FE2-FE5, S2)
exit status 2
```

```console
$ bin/leanforth check --old-text tests/author/02-composition.lf
note: an older text, read by the older reader; below each verdict, what it says
composition: accepted; axioms: none
  composition : ∀ {A B C : Prop}, (A → B) → (B → C) → A → C
1 declaration: 1 accepted
accepted: 1; axioms: none
```

The words have no types, so they build a wrong proof without complaint;
the checker rejects it. Here `g` gets `value`, a proof of `A`, where it
needs one of `B` (pinned Lean refuses the same theorem):

```console
$ bin/leanforth check --old-text tests/author/wrong/02-composition.lf; echo "exit status $?"
note: an older text, read by the older reader; below each verdict, what it says
composition: rejected
  composition : ∀ {A B C : Prop}, (A → B) → (B → C) → A → C
  rejected: argument type mismatch (D1-D5); diagnostic 59 at mixed-infer lf-mixed-infer: 0 0
1 declaration: 1 rejected
exit status 1
```

**Lean's library.** `--env EXPORT` names an export of Lean's library that
the text may use: its constants are named by their Lean names, exactly as
spelt (`Nat`, `Eq.refl`, `HAdd.hAdd`, `Nat.add_comm`), and Lean decides
which constant a name means ([LeanForth syntax](LEANFORTH_SYNTAX.md#checking-a-file)).
The library's declarations are checked first, then the text's; their lines
are all printed. `tests/author/init-slice.ndjson` holds 59 declarations of
Lean's `Init`: those that `Nat.add_comm`, `Eq.refl`, `Nat.rec`,
`congrArg` and a few more need, exported by pinned Lean with
`scripts/export.sh` (`make check` reproduces it byte for byte). The
proof of $n + 0 = n$ below is `Eq.refl n`: the checker must see that
`n + 0` reduces to `n`:

```console
$ bin/leanforth check --env tests/author/init-slice.ndjson tests/author/19-add-zero.lf | tail -4
add_zero': accepted; axioms: none
  add_zero' : (n : Nat) → n + 0 = n
60 declarations: 60 accepted
accepted: 60; axioms: none
```

$0 + n = n$ is true too, but not by `Eq.refl`: `0 + n` does not reduce
while `n` is a variable, and Lean and LeanForth both refuse that proof
(`tests/author/20-zero-add.lf` proves it by induction instead):

```console
$ bin/leanforth check --env tests/author/init-slice.ndjson tests/author/wrong/19-add-zero.lf | tail -5
zero_add_refl: rejected
  zero_add_refl : (n : Nat) → 0 + n = n
  rejected: declared type mismatch (D1-D5); diagnostic 60 at check-declaration lf-check-declaration: 0 0
60 declarations: 59 accepted, 1 rejected
accepted: 59; axioms: none
```

A whole `Init` export works the same way, but checks all of `Init` first,
one declaration at a time (`--jobs` does not yet go with a text; 964 s on
the development machine, 2026-11-12);
`--snapshot FILE` instead takes the library from a
[snapshot](#snapshots---save-snapshot-and---snapshot) written by
`check --save-snapshot FILE` of it, as for a dependent export: its
declarations are taken from the snapshot, labelled so, and only the
text's are checked (development and research only, like every snapshot
run). Measured on 2026-11-12 with a snapshot of all of `Init` (59,349
declarations, written by `check --jobs 2 --save-snapshot`): each of
`07-add-comm.lf`, `19-add-zero.lf` and `20-zero-add.lf` accepted, and the
wrong twins of the first two rejected, in 16 to 19 s and 0.6 GB each
("59350 declarations: 59350 accepted; 59349 from the snapshot, 1 checked
in this run"). `--env` and `--snapshot` do not go together.

**The library's elaboration data** (`--elab-data DATA`, plan row FE1d).
Several facts are not in an export: Lean's classes, its instances (with
their order in Lean's instance tree), default instances, reducibility, the
eliminators of `induction` and `cases`, and the tags, matchers,
projection functions and smart-unfolding bodies (the `f._sunfold`
definitions, by which Lean's whnf unfolds a recursive definition such as
`Nat.add`) that Meta's whnf reads. `scripts/export-elab.sh` writes them
for the export's modules with pinned Lean, beside the export
([ELABORATION_DATA.md](../programming/ELABORATION_DATA.md), format 3;
formats 1 and 2 are refused as another format version: export the data
again). A library some of whose smart-unfolding bodies hold metadata
LeanForth does not carry (Mathlib: 11 of 1,844) gets format 3.1, in which
each such body is marked and never used: where a proof would need it, the
run answers "not supported" rather than anything Lean would not
([format 3.1](../programming/ELABORATION_DATA.md#format-31-inert-metadata)).
A library whose export gives some declarations another declaration's
binder kinds (lean4export writes one node for types equal up to them;
`Init`: 687 declarations, such as `Nat.lt_one_iff`, whose `{n}` the export
writes `(n)`) gets format 3.2, which carries Lean's own kinds for those
declarations, so that a text applying them takes its arguments as Lean
does ([format 3.2](../programming/ELABORATION_DATA.md#format-32-binder-kinds));
an older LeanForth refuses format 3.2 as another format version.
With `--elab-data DATA` and a library (`--env` or `--snapshot`), DATA is
read after the library and before the text runs, and checked against the
library:

- it is written for its export (the SHA-256 that its manifest, its
  snapshot or, with `--no-manifest`, the file itself gives);
- every name is one of its declarations, of the right kind;
- instance keys are well formed;
- ranks have no gap;
- matchers and projections fit their types;
- each smart-unfolding body is a closed term of its definition's universe
  parameters, written as Lean writes it;
- nothing is missing, added or changed.

The values themselves (which class an instance serves, ranks, priorities,
reducibility) are pinned Lean's, taken on trust
([what is checked](../programming/ELABORATION_DATA.md#what-it-is-and-why)).
An instance record is also checked against its declaration's type when
an instance problem first needs it (its class, root key and keys; a
default instance's class): one that differs stops the text, exit 4, with
the data error and the record's name on the next line, and no
declaration of the text is reported accepted. A record no problem needs
is never checked. For example, with `tests/front/mul-wrong.elab.ndjson`,
whose `instMulNat` is recorded as an instance of `Add` under `Mul`'s root,
a text whose second theorem multiplies (`tests/front/check_elab.py`):

```text
error: invalid: the LeanForth text was not checked: error 115 at line:col 14:1 (token `end`): elaboration data refused: an instance is filed under another root key than its class; see line:col 11:15
  instMulNat
```
The counts read are printed first. Natural text needs the data: the
elaborator and the tactics read it ([above](#checking-leanforth-text)). A
kernel-form text, such as this one, does not use it, and its verdicts are
those of the same run without the data:

```console
$ bin/leanforth check --env tests/author/init-slice.ndjson --elab-data tests/front/init-slice.elab.ndjson tests/author/19-add-zero.lf | head -2
note: an older text, read by the older reader; below each verdict, what it says
elaboration data: 3 instances, 2 default instances, 18 reducibility statuses, 0 eliminators, 54 instances left out, 3 classes, 10 tags, 4 matchers, 3 projections, 1 smart-unfolding bodies
```

Refused data stops the run before the text runs, with the line, the
[error code](../programming/ELABORATION_DATA.md#errors), the reason and
the outcome's exit status (4 malformed, of another export, or not the
library's; 2 another format or Lean version; 3 a line over 1 MB). The
test file `tests/front/cut-off.elab.ndjson` lacks its last record:

```console
$ bin/leanforth check --env tests/author/init-slice.ndjson --elab-data tests/front/cut-off.elab.ndjson tests/author/19-add-zero.lf
note: an older text, read by the older reader; below each verdict, what it says
error: invalid: the elaboration data was refused at line 102 (error 20): records differ in number from the header; the LeanForth text was not checked
```

`--elab-data` without `--env` or `--snapshot`, with an export instead of
a text, or with a layered snapshot (`--snapshot BASE --snapshot LAYER`:
the data would be checked against the base's hash only) is refused
before anything runs (exit 4).

**A text that stops is not checked at all.** A mistake in the text is
printed at its line and column, with its code from the
[catalogue](../programming/LEANFORTH_WORDS.md#errors), and nothing is
checked, not even the declarations before it; the exit status is the
error's: 4 for a mistake, 2 for a form not supported yet, 3 for no room:

```console
$ bin/leanforth check --old-text tests/author/10b-typo.lf; echo "exit status $?"
note: an older text, read by the older reader; below each verdict, what it says
error: invalid: the LeanForth text was not checked: error 1 at line:col 8:27 (token `valeu`): unknown name: no syntax word, bound variable, universe parameter or constant has it
exit status 4
$ bin/leanforth check --old-text tests/author/07-add-comm.lf; echo "exit status $?"
note: an older text, read by the older reader; below each verdict, what it says
error: invalid: the LeanForth text was not checked: error 1 at line:col 7:3 (token `Nat`): unknown name: no syntax word, bound variable, universe parameter or constant has it
exit status 4
```

(`Nat` is Lean's: with `--env tests/author/init-slice.ndjson` the same
file is accepted.) Further rules of a checked text: `import-stub`, which
declares a constant no one checks, is refused (error 48); a text that
declares nothing is refused (error 49); a declaration may not take a
library constant's name (error 28, Lean's "already declared"); and
because Lean's export does not say which constants are *protected*, a
one-part name that would reach a library constant through a namespace
stops with "write the full name" (error 55, exit 2), a temporary refusal
where Lean decides; so does `open` of a namespace only the library has,
such as `open Nat` (error 26, "unknown namespace", exit 4: write the
library's names in full). If the text runs but its records are refused
before the check (no room for them, say), the error says "the records
written for the LeanForth text were refused; the text was not checked",
with the refusal's exit status. An axiom gets Lean's verdict and is labelled NOT
PROVED, with what depends on it, as in an export. `--json`, `--record` and
`--save-snapshot` do not go with a text yet. `--jobs N` (N above 1) with a
text checks one declaration at a time and says so before the verdicts (no
worker can share the input a text's run leaves; `--resources` says "workers:
none could be made"); the verdicts and the exit status are those of
`--jobs 1`, and a text that stops before its check gets no such note:

```console
$ bin/leanforth check --jobs 2 --env tests/author/init-slice.ndjson tests/author/07-add-comm.lf | head -3
note: an older text, read by the older reader; below each verdict, what it says
note: --jobs does not apply to LeanForth text yet; checking one declaration at a time
Nat: accepted; axioms: none
```

**The step log** (`--steps FILE` or `--steps -`, plan S2, branch
s2-steps). With a text whose proofs use tactics, `--steps FILE` writes,
after the report, one JSON line per tactic step of every declaration the
kernel accepted, and `--steps -` writes the same lines to standard output
after the report. For each such declaration there is first a header line,
which says whether it is proved: `axioms` lists every axiom it depends on,
as `#print axioms` names them, and `open_parts` counts its `by-sorry`
parts. Accepted is not proved: a declaration is proved only when
`open_parts` is 0 and its axioms are among `propext`, `Classical.choice`
and `Quot.sound`; a `by-sorry` proof shows `"axioms":["sorryAx"]` and
`"open_parts":1`, as the report calls it NOT PROVED. Then come its
steps in the order they took effect: the step's number, the step
of the block it ran in (an induction's `with`, an alternative `|`, a
`by-case:`; 0 for the proof's own), the tactic, the LeanForth word and
its `line:column`, the main goal before the step and the goals in focus
after it, each goal printed as `.goals` prints it (null before a step
that runs with no goal in focus, an alternative taking its case). The
tactic is named as Lean or Mathlib names it, and the schema takes any
well-formed name (a lower-case letter, then lower-case letters, digits
and `_`, then any of `?`, `!` and `'`: `norm_num`, `exact?` and `cases'`
validate) and any
non-blank LeanForth word, so a later tactic needs no new format. The
format is `leanforth-tactic-steps` version 1, described by
[schemas/tactic-steps-1.schema.json](../../schemas/tactic-steps-1.schema.json).
A rejected declaration, a term proof and a text that stops write no
lines. Nothing reads the log to decide, and it changes no verdict and no
exit code: when keeping it finds no room while the text runs, the log is
cut (nothing more is logged in the run) and says so, with `"cut":true`
and no step lines in the header of each declaration it reaches after
that (a declaration whose header finds no room at all is missing), while
the run goes on as without the log. The one exception is exhausted
memory: the log's text shares room with the open parts' text, so a later
`by-sorry` may then find no room (error 88, exit 3) where a run without
`--steps` would have had it. Only a log that cannot be written
(the file, or an axiom's name, finds no room) is an error (exit 3); then
nothing more is written, and a FILE is cut back to its last whole line,
which the error message says (since 2026-11-18, review N14: before, a
failed write could leave half a line). When the cut itself fails (the
flush, the cut or the close of the file), the message says instead that
the file may end inside a line; the exit status is 3 either way. The file
holds no mark of its own that it was cut (format version 1 has no record
for one). Each header's `steps` count is followed by that many step lines
in a whole declaration, so a reader can find a cut inside a declaration;
a cut between declarations leaves a log that looks whole with the later
declarations missing, and only the exit status shows that a log is
complete. Version 1
does not yet carry each tactic's rule (the eliminator, the rewrite rule
and its place, the closing term), the constants and hypotheses a step
used, or the goals in kernel form; a later version adds them. `--steps`
goes only with a text (exit 4 otherwise, as `--elab-data`):

```console
$ bin/leanforth check --env tests/front/s2-slice.ndjson --elab-data tests/front/s2-slice.elab.ndjson --steps - tests/front/02-add-zero-rfl.lf | tail -2
{"tactic_steps":{"axioms":[],"cut":false,"declaration":"add_zero'","format":"leanforth-tactic-steps","format_version":1,"open_parts":0,"steps":1}}
{"goal_before":"n : Nat\n⊢ n + 0 = n","goals_after":[],"parent":0,"source":"5:58","step":1,"tactic":"rfl","word":"by-rfl"}
```

`tests/front/s2-steps.golden` holds the logs of S2's proof set
(`tests/front/check_s2.py` checks them, with the schema).
`scripts/showcase-steps.sh` lays the log out for a person, each theorem of
the proof set in four parts: A, its LeanForth text; B, the same theorem in
Lean (its pinned-Lean twin, named in `tests/front/lean-twins.json`; copied by
the script, not LeanForth's output); C, what LeanForth did: its reading of
the statement (the first goal, in Lean's notation) and each step its tactics
took, with the goal before and the goals after; D, the verdict of LeanForth's
kernel. Explanations are comments on the right (`\` or, in the Lean part,
`--`). Lean is not run. By default it runs on S2's slice of `Init` (a second a
file; `make test-showcase` compares the output with
`tests/front/showcase.golden`); with
`SHOWCASE_LIBRARY="--snapshot INIT.lfsnap --elab-data INIT.elab.ndjson"`
it runs on all of `Init` (11 to 17 s a file alone, nearly all of it loading the
snapshot; measured 2026-11-19).
[examples/s2-showcase.txt](examples/s2-showcase.txt) is its output on all
of `Init`, run on 2026-11-19.

What runs: the file runs through Forth's own interpreter with only
LeanForth's words visible ([ADR 0017 Amendment 1, A5](../adr/0017-leanforth-syntax.md#a5-sealed-text-what-must-be-shut-and-the-probes));
the declarations it makes are written as export records (in the export
format, by LeanForth, `src/author/export.fs`) into the importer stage,
after the library's, and checked as an export holding the same
declarations would be. The whole file is checked when it ends, not each
declaration at its `end NAME` (plan 8.2.1g). The words are untrusted: a
wrong word builds a different term, which the checker checks as it is.

**What this does not do.**

- In kernel-form text there is no elaborator: every implicit argument,
  universe level and instance is written by hand; `+` and `=` are refused
  as words of natural LeanForth (error 58, exit 4) and a numeral is not
  supported (error 50, exit 2). Natural text has them
  ([above](#checking-leanforth-text)).
- In kernel-form text there are no tactics: `by` stops as "not supported"
  (error 51). Proofs are kernel terms written by hand; an induction is a
  `Nat.rec` term with its motive spelled out. Natural text has the tactics
  listed above.
- `Init`'s definitions (`Nat`, `Nat.add`, `Nat.rec`, `Eq`, `HAdd`,
  `Nat.add_comm` with its proof) come from pinned Lean's export;
  LeanForth re-checks them but did not write them.
- A text cannot hold inductive types, structures, `let`, holes or string
  literals. The whole file is checked at its end; there is no prompt or
  inline use.
- `--json`, `--record` and `--save-snapshot` do not go with a text, and
  `--jobs` runs serially (with a note that says so).
- The owner's gates [parser], [bypass] and [import] are open.

## Commands

| Command | What it does |
| --- | --- |
| `check [--env EXPORT \| --snapshot FILE] [--no-manifest] [--fuel N] [--resources] [--checked] [--strict-axioms] [--any-lean-version] [--jobs N] [--progress[=SECONDS]] [--memory-per-check MB] [--elab-data DATA [--simp-hide NAMES]] [--elab-fuel N] [--steps FILE\|-] FILE.lf` | Check a [LeanForth text](#checking-leanforth-text): its declarations built by LeanForth's words and checked as an export's, against the library export EXPORT (its manifest checked unless `--no-manifest`) or a snapshot FILE when one is given; a text that stops with an error is not checked; DATA, the library's [elaboration data](../programming/ELABORATION_DATA.md), is checked against the library first, and refused data stops the run; NAMES, a file of declaration names one a line (`Nat.zero_xor`; a private name's number part as digits), are left out of `simp`'s default set, as if the library ended before a theorem that came before them (the converter's yardstick, [CONVERT.md](CONVERT.md#measured)); a name the data lacks, an empty line or a file that cannot be read stops the run (exit 4), only with `--elab-data` |
| `check [--no-manifest] [--fuel N] [--resources] [--json] [--checked] [--strict-axioms] [--any-lean-version] [--jobs N] [--progress[=SECONDS]] [--memory-per-check MB] [--machine-code \| --no-machine-code] [--save-snapshot FILE] EXPORT` | Check every declaration of a Lean export of any size, in file order; with `--resources`, also print the [resource report](#the-resource-report); with `--json`, print [one JSON report](#json-output) instead of text; with `--jobs N`, check with [N workers at once](#parallel-checking---jobs) (default 4); with `--memory-per-check MB`, give each check [at most MB megabytes of scratch](#memory-per-check---memory-per-check); with `--progress`, write [a status line](#progress-and-partial-results---progress) to standard error every minute; with `--save-snapshot FILE`, also write the checked environment to FILE ([snapshots](#snapshots---save-snapshot-and---snapshot)) |
| `check --olean MODULE --lean-path DIR [--jobs N] [--json] [--resources] [--no-machine-code] [--save-snapshot FILE] [...]` | Check the constants of Lean's module files: MODULE's and its imports', from DIR, written as an export's records, unsafe and partial constants left out and counted ([module files](#leans-module-files---olean)) |
| `check --snapshot FILE [--snapshot LAYER ...] [--fuel N] [--resources] [--json] [--checked] [--strict-axioms] [--any-lean-version] [--no-manifest] [--jobs N] [--save-snapshot LAYER] [--snapshot-stale-ok] [EXPORT]` | Report the verdicts a [snapshot](#snapshots---save-snapshot-and---snapshot) and its layers hold, each labelled as taken from it and not re-checked (of one of the two previous verdict versions, [carrying](#older-snapshots-two-verdict-versions-back) what this build's changes cannot reach and checking the rest); with EXPORT, check it against them, taking what they vouch for and checking the rest, and with `--save-snapshot`, write what was checked as a layer; without EXPORT, `--save-snapshot NEW` writes the snapshot again with this build's versions (an upgrade): for development and research only |
| `check [--no-manifest] [--fuel N] [--checked] [--strict-axioms] --record RECORD EXPORT` | Check a small export (read straight into the checker's stores) and also write its [run record](#run-records-and-replay) |
| `replay [--no-manifest] [--fuel N] [--checked] EXPORT RECORD` | Check the export again and compare the new run record with RECORD; print the replay report |
| `print [--no-manifest] [--fuel N] [--checked] [--detail] [--name NAME] [--latex] [--statement FORMS] [--kernel] [--any-lean-version] EXPORT`, or `print --lf [--no-manifest] [--fuel N] [--checked] [--any-lean-version] EXPORT` | Check the export and print each accepted declaration's [readable proof](#printing-a-readable-proof), or with `--detail` every step of the checker's log; `--name` prints one declaration; `--lf` writes the whole export as one [LeanForth text](#writing-an-export-as-leanforth-text) |
| `elab [--seeds DIR \| --own-seeds DIR] [--lean-path DIR] [-D NAME=VALUE] [--strict-axioms] [--trust-imports] [--json] [--times] [--compare FILE.olean] [-o FILE.olean] [--package NAME] [--loaders N] [--no-machine-code] [-o FILE.lf [--write-over]] [--kept [--jobs N] \| --no-kept \| --final [--jobs N] [--rested-on LIST]] FILE.lean` | Elaborate a Lean file with Lean 4.35.0's own front end, compiled to Forth, and check every declaration it makes and the imported constants they rest on; one report line each. Needs the seeds and Lean's module files; with other seeds than those that LeanForth was made for the report says so, and `--final` refuses them ([ELAB.md](ELAB.md#other-seeds)); status 7 with `--compare` when the constants are not Lean's, 6 at best with `--trust-imports` (for a file with a `module` header), which believes what the imports hide. `--final` is [the final run](ELAB.md#the-final-run) of a finished proof: checked by a process that ran none of the file's code, status 6 with a `sorry` left, and one SHA-256 over the list of the files it rested on (`--rested-on` writes it). `bin/leanforth` only. The manual is [ELAB.md](ELAB.md). `--kept` remembers which proofs of the imports were checked, so that the next run is faster ([ELAB.md](ELAB.md#kept-proofs)). |
| `elab --all LIST [--jobs N] [--results F] [--separate] [--compare-all] [--max-memory MB] [--max-seconds S] [--free MB] [-o DIR] [--final] [options of elab]` | The same for every file that `LIST` names, one path a line, in one run that reads Lean's module files once and checks each library constant that they need once; with `--separate` each file is checked from nothing by a process of its own, with `--final` by a final run of its own. A file that crashes or passes a limit costs only itself; one that never ends needs `--max-seconds`. The status is the most severe of the files'. `bin/leanforth` only. [Many files in one run](ELAB.md#many-files-in-one-run) |
| `warm [--max-seconds N] [--max-memory MB] [--jobs N] [options of elab] START.lean` | The imports of START.lean loaded once; then each line of standard input, a Lean file's name or a request in JSON, is an attempt, judged as by `elab --kept` and answered by one line of JSON: for trying a proof again and again. `bin/leanforth` only. The manual is [WARM.md](WARM.md) |
| `build [--seeds DIR \| --own-seeds DIR] [-D NAME=VALUE] [--limit N] [--jobs N] [--max-seconds N] [--max-memory MB] [--free MB] [--final] [--as-stage0] [--strict-axioms] [--json] [--no-machine-code] (--source DIR \| --packages FILE) -o DIR MODULE..` | The module files of each MODULE and of all that it imports, elaborated from the sources below DIR alone (or, for several packages, below the folders that a list names), every constant checked before a file is written; the same command goes on from what is there; tried on all 653 files of Lean's `Init` and all 494 of `Std`, whose bytes are Lean's. `bin/leanforth` only. The manual is [BUILD.md](BUILD.md). |
| `seeds [--seeds DIR \| --own-seeds DIR] [--json] [--no-machine-code] --from DIR --out NEW-DIR` | The three files with Lean's code from which `elab` and `build` start, and their index, made anew from the module files of Init, Std and Lean below DIR; each is told as known or other, with its SHA-256. `bin/leanforth` only. The manual is [BUILD.md](BUILD.md#the-seeds-made-anew). |
| `parse FILE.lean --syntax SYNTAX.ndjson [--all]` | Print Lean's syntax tree of each theorem command of a Lean source file (every command with `--all`), node for node as pinned Lean parses it, from the [syntax data](../programming/SYNTAX_DATA.md) SYNTAX; errors with Lean's line and column, exit 4; forms not parsed yet exit 2. `bin/leanforth` only. The manual is [PARSE.md](PARSE.md) |
| `convert [option of elab]... FILE.lean -o FILE.lf`, `convert --all LIST -o FOLDER` | `elab`, and the Lean file written as a [LeanForth file](LF_TEXT.md#from-lean-to-leanforth), which `elab` reads. What has no words yet stays Lean text between `lean[` and `]lean`; the last lines say whether the file is translated in full, and how many commands are translated, have a picture, are mixed or still Lean. Not with `--final`, and with `--kept` only for a list. `bin/leanforth` only |
| `convert FILE.lean --syntax SYNTAX.ndjson (--env EXPORT \| --snapshot SNAP) [--elab-data ELAB] [-o FILE.lf] [--decl NAME]` | Write each theorem of a Lean source file as LeanForth text for `check`, from the syntax data and the library; a theorem it cannot write is a comment line and a line on standard error naming why, the form and where (exit 2), never a guess. `bin/leanforth` only. The manual is [CONVERT.md](CONVERT.md) |
| `count [--no-manifest] EXPORT` | Count the export's records by kind ([the reader's counter](../development/NDJSON_READER.md#using-it)), for exports of any size |
| `reexport [--no-manifest] EXPORT COPY` | Write the export again into COPY, byte for byte as Lean's exporter writes it ([re-export](../development/NDJSON_READER.md#re-export)); after an error COPY is incomplete and must be discarded |
| `verify SOURCE.fs --contract CONTRACT [--out DIR] [--json] [--detail] [--write-ir] [--fuel N] [--jobs N] [--memory-per-check MB] [--checked] [--lean-time-limit S] [--keep-export] [--paths-limit N] [--search-limit N]`, or `verify --replay RECEIPT [--rerun] [--json]` | Check one Forth word against its contract: pinned Lean writes the proofs, LeanForth's checker re-checks them, a receipt (schema 0.3) records the result; `--replay` rebuilds a receipt from its files and evidence. Needs Python 3 and the pinned Lean 4.35.0 (owner, 2026-11-13: for V1 only). The manual is [PROGRAM_VERIFY.md](../programming/PROGRAM_VERIFY.md) |
| `version` (or `--version`) | Versions of LeanForth, its Forth host, the export format it reads, and the git commit |
| `capabilities` | What this build supports, what it does not, and its limits |
| `help` (or `--help`, `-h`) | The usage text |

Options:

- `--no-manifest` reads the export without checking its manifest. It is
  an explicit choice, and `check`, `count` and `reexport` say so in their
  first line.
- `--fuel N` gives each declaration's check N steps (default 100,000,000 since 2026-11-11, when the Lean Kernel Arena's Θ(n²) perf tests needed it: Lean's own kernel takes 20-91 million of the same steps on them; 20,000,000 earlier that day, when all of `Init` needed it; 2,000,000 from 2026-11-10; 100,000 before). A
  check that runs out ends *exhausted*. N is decimal digits, at most
  2^53 − 1 = 9,007,199,254,740,991, the largest integer every JSON reader
  holds exactly, so that reports and run records hold it; a larger N is a
  command-line mistake (status 4).
- `--record RECORD` writes the run record of the check to RECORD
  ([run records and replay](#run-records-and-replay)); RECORD must not be
  the export ([files written](#files-written-are-never-files-read)). Run records 0.3 hold at most 32 declarations, so `check
  --record` reads the export straight into the checker's default
  sizes ([small exports](#small-exports-check---record-and-replay)).
- `--resources` (`check` only) adds the [resource report](#the-resource-report)
  after the summary: time, memory, the input's size and fuel.
- `--json` (`check` only) prints the whole result as one
  [JSON report](#json-output) instead of text. Neither goes with
  `--record` (status 4).
- `--strict-axioms` (`check` and [`elab`](ELAB.md)) makes a run whose declarations are all
  accepted, some of them NOT PROVED, exit with status 6 instead of Lean's
  0 ([axioms and NOT PROVED](#what-check-prints)). `elab --final` and `check FILE.lf` do so without it; for an older text only its own
  declarations count so, and the switch adds those of its library. A library theorem that the
  kernel rejects gives 1 in any case, whether the text uses it or not.
- `--any-lean-version` (`check` and `print`, not with `--record`) reads an
  export whose metadata names another exporter or Lean version, as long as
  its format version is 3.1.0, the format LeanForth reads; by default only
  lean4export 3.1.0's exports of Lean 4.35.0 (githash `eb6cafb…`) are read,
  anything else is *unsupported* (status 2). The verdicts are still those
  of Lean 4.35.0's kernel rules, which another Lean version's kernel may not
  share, so a note says what the export named:

  ```text
  note: export made by Lean 4.29.1 (githash 2fcce7258eeb6e324366bc25f9058293b04b7547), written by handcrafted 0.1.0; verdicts are Lean 4.35.0's
  ```

  The texts are escaped as names are, so a crafted version cannot forge a
  line. With a manifest, its `exporter`, `exporter_version`, `lean_version`
  and `lean_githash` then need only be strings (they are labels: they are not
  compared with the export's own header, and the SHA-256 binds the manifest
  to the file); `export_format` must still be 3.1.0. The [JSON report](#json-output) adds `settings.anyLeanVersion`
  and, when the metadata named other versions, `exportMeta`.
- `--checked` (`check`, `replay`, `print`) runs on Gforth's checking engine,
  `gforth`, instead of the default `gforth-fast` ([the engine](#the-engine)).
  `--fast` is still accepted and changes nothing (it cannot be combined with
  `--checked`).
- `--jobs N` (`check` only, not with `--record`) checks with N workers at
  once ([parallel checking](#parallel-checking---jobs)); N is at least 1,
  and 1 checks one declaration at a time; the default is 4 (owner,
  2026-11-23), one for a LeanForth text and with `--record`. The output is the
  same whatever N is. N is cut to the number of cores (and to the job
  pool's queue of 1024): more workers could not run at once. The workers
  share one copy of the input; each adds only its own scratch and caches
  (the resource report says how many were made). On a host that is not x86-64
  (threads without memory barriers) or where the thread pool cannot start,
  the check runs one declaration at a time and the resource report says why;
  where the system starts only some of the threads (near its process
  limit), the workers share those, and the report says how many started.
- `--memory-per-check MB` (`check` only, not with `--record`) gives each
  declaration's check at most MB megabytes (of 2^20 bytes) of scratch; a
  check that would pass it is *full* ([memory per check](#memory-per-check---memory-per-check)).
  MB is at least 1; without the option there is no limit but the heap's.
- `--progress[=SECONDS]` (`check` only, not with `--record`) writes a status
  line to standard error every SECONDS (60 without a value; 0: after every
  report) and one at the end ([progress](#progress-and-partial-results---progress)).
  It changes nothing on standard output or in the exit status.
- `--save-snapshot FILE` (`check` only, not with `--record`) writes the
  run's checked environment to FILE after a run in which every declaration
  was decided; FILE must not be the export. `--snapshot FILE` (`check`
  only, not with `--record`) reports a snapshot's verdicts, a further
  one loads a layer on it, and with an export checks the export against
  them; `--save-snapshot` with one `--snapshot` and an export writes a
  layer ([snapshots](#snapshots---save-snapshot-and---snapshot)).
  `--snapshot-stale-ok` (with `--snapshot`, not with `--save-snapshot`)
  loads a snapshot of an older verdict version, its results labelled
  stale ([stale snapshots](#stale-snapshots---snapshot-stale-ok)).
- `--detail` (`print` only) prints every step of the checker's log
  instead of the outline; `--name NAME` (`print` only) prints only the
  declaration named NAME.

### Lean files (`elab`)

`bin/leanforth elab [-D NAME=VALUE]... [--lean-path DIR]... [--seeds DIR | --own-seeds DIR] [--strict-axioms] [--trust-imports] [--json] [--times] [--compare FILE.olean] [--kept [--jobs N] | --no-kept | --final [--jobs N] [--rested-on LIST]] FILE.lean` elaborates a Lean file
with Lean's own code and checks its declarations with LeanForth's kernel: [ELAB.md](ELAB.md).
`bin/leanforth elab --all LIST` does so for many files ([options](ELAB.md#many-files-in-one-run)).
What is not supported yet ends with status 2; a file is accepted only when all its
declarations are (status 0). As for `check`, a
declaration that rests on an axiom or `sorry` is marked NOT PROVED, and gives 6 with `--strict-axioms`.
`--trust-imports` leaves the hidden proofs of a `module` file's imports unchecked: faster, but no full check, so each line says
`accepted on trust` and the status is 6 at best ([the risk](ELAB.md#trusting-the-imports)).
`--no-machine-code` runs everything as Forth: slower, the same answers ([options](ELAB.md#usage)).

**`check` and [machine code](../design/MACHINE_CODE.md).** On `gforth-fast` 1.0.2 and x86-64 `check` runs the checker as machine code for an export of 2 MB or more,
with `--olean`, and with `--machine-code`; a smaller export is checked before the machine code would be made. Verdicts, reasons and numbers of steps are the same. The
report has the line `note: the checker ran as machine code; to check all of it as Forth: --no-machine-code`, with `--json` `"machineCode":true` and the number of words
in `measured`. The machine code is made by a part of LeanForth, in which a fault could make such a run accept a false proof; with `--no-machine-code` that part is not
used. `--save-snapshot`, `--record`, a LeanForth text and `--checked` run
as Forth always: `--machine-code` with one of the first two is refused, status 4.

### The engine

`check`, `replay` and `print` run on `gforth-fast` by default (owner's
decision of 2026-11-11, replacing that of 2026-11-04), which leaves out
Gforth's stack and memory checks and is about 2.4 times quicker than the
checking engine, `gforth`. `--checked` runs them on `gforth`, which stops
at a stack or memory fault where it happens, so a fault in LeanForth's
own Forth is reported as an internal fault at its source; use it to
investigate a surprising result. `make test` and `make check` run on the
checking engine, and `make engine-gate` compares both engines on all of
`Init` and the arena tests. For reference, all of Lean's `Init` took all of Lean's `Init` in 4 minutes 5 seconds instead of 9
minutes 59 seconds, on the checking engine and 4 minutes 5 seconds on `gforth-fast`, for one build of 2026-11-04
([below](#a-whole-library-leans-init)). Both engines give the same
verdicts in every test (`make test` compares the text and the JSON
reports of the command-line fixtures on both), and the JSON report is
the same but for `measured`, which names the engine. `count` and
`reexport`, which check no proof, use `gforth-fast` (about 3.3 times
faster on large exports). The engine is the one `GFORTH` names when it
is set, used as it is (with `--fast`, the `gforth-fast` in the same
folder, on `PATH` when `GFORTH` names no folder) — else the pinned one
in `.tools/gforth`, else one on `PATH`. When no `gforth-fast` is found,
the run uses `gforth` and says so on standard error:

```text
leanforth: note: no /opt/forth/gforth-fast found; checking with /opt/forth/myforth
```

`bin/leanforth-checker` is a launcher of the export-only tests, not a user
command: use `bin/leanforth`. It takes the same commands and options for an
export or a snapshot and prints the same bytes with the same exit status, on
the checker's load alone (`src/load/cli-checker.fs`: no front end, authoring
words or program track). Its help text is the product's, so it still lists
`check ... FILE.lf`; it refuses a LeanForth text (exit 4). `make
test-cli-checker` compares the two on every such command.

`EXPORT` and `COPY` are file names relative to the current folder; the
tool works from any folder, and gives the same bytes on every run:

```console
$ cd tests && ../bin/leanforth check reference/composition.ndjson
composition: accepted; axioms: none
1 declaration: 1 accepted
accepted: 1; axioms: none
```

## What `check` prints

One line per declaration: its name, a colon and its verdict, read from
the declaration's published slot in the checked environment. An accepted
declaration always reads `accepted; axioms: …`, with the axioms its slot records (always `none`
today: the first checker accepts no axiom). Any other verdict is one of
the [outcomes](CONCEPTS.md#outcomes): *rejected*, *unknown*,
*unsupported*, *invalid*, *exhausted* or *full*, followed by an indented
line with the first reason the checker recorded: the reason's name, its
[diagnostic code](../programming/DIAGNOSTICS.md), the place in the checker
and two numbers that the catalogue explains. Then the summary: a line
that counts the verdicts, and, when anything was accepted, one that
counts the accepted declarations and gives their axioms; then notes
explain a limit that was reached.

**Names.** A declaration's name is shown as Lean's `Name.toString` shows
it (`src/present/name-text.fs`): its components joined by dots, numeric ones
in decimal, a component that is not an identifier between `«` and `»`
(`ReexportKinds.«with space»`; an empty component is `«»`), and the
anonymous name as `[anonymous]`; names of any depth. A first component
that is a word of Lean's syntax is bare here, as `Name.toString` writes
it (`fun`, `inferInstanceAs`, `Prop`). Since 2026-11-18 (review PB1)
`print`, the goals of `.goals` and every other term the printer writes
spell names by the same rule, with one more, as Lean's term printer
(`ppExpr`) does: a first component that is a word of Init's syntax is
between `«` and `»` too (`«fun» = «fun»`, but `Foo.fun`); words that a
file's own imports add, such as Mathlib's notation, are not known.
Before, a component holding a dot printed bare, so `Foo.«a.b»` showed as
the different name `Foo.a.b`, and a bidirectional control in a goal's
name reached the output raw. `tests/cli/odd-names.lean` holds 22 such
names with what pinned Lean prints for each, which the tests compare
with `check`, its JSON and `print` in plain text and LaTeX. Three differences
from Lean's text make the line show exactly what the name holds, so that
no name, however crafted, can start a line of its own, look like the
start of another declaration's line, move the cursor or reorder the
text after it:

1. A component that is not an identifier is always between `«` and `»`.
   Lean leaves them out for a component that holds `»`, and for a whole
   name with macro scopes (`x._@._hyg`), an inaccessible name (one holding
   `✝`) or pseudo-syntax (`_`, or a root that starts with `#` or `?`); its
   spaces and colons would then pass through, and a line could begin
   `fake: accepted (…)`. Here `x._@._hyg` is `x.«_@»._hyg`.
2. Inside `«»`, every character the [text rule of run
   records](../programming/RUN_RECORDS.md) bans — control characters (C0
   and C1, line feed and carriage return among them), format characters
   such as the bidirectional controls, and the line and paragraph
   separators — and `»` itself are shown as `\u{X}`, the code point in
   hexadecimal, so a component ends at its first `»`; a byte that does
   not start UTF-8 is shown as `\x{X}`.
3. A backslash is shown as `\\`, so that the text of an escape in a name
   is never read as an escape.

A theorem named `composition: rejected` + line feed + `forged: accepted …`
is one line, `«composition: rejected\u{A}forged: accepted …»: accepted …`,
and one named `fake: accepted …✝` is `«fake: accepted …✝»: …`. Identifiers
are as Lean's `isIdFirst` and `isIdRest` have them, subscript digits and
letters (`x₁`, `xₐ`) included and subscript signs not (`«x₊»`). The JSON
report's `name` holds the same text, and its `export` member the export's
file name with the escapes of 2 and 3; both are display text, not the
name's bytes, and a declaration is identified by its `index`, its place
in the export.

**Axioms and NOT PROVED.** The axioms are read from each accepted
declaration's slot: the axiom set the checker joined from everything the
declaration uses (plan task 5.3.1). An axiom gets Lean's verdict: Lean's
kernel accepts any axiom whose type is well formed, and so does
LeanForth. Only `propext`, `Classical.choice` and `Quot.sound`, each with
exactly Lean 4.35.0's statement (the versioned allowlist,
`src/core/axiom-allowlist.fs`, version 1), count as proved, and only
when the constants their statements name are Lean's own: `Quot` and
`Quot.mk` the quotient constants, and `Eq`, `Iff` and `Nonempty` the
inductive types exactly as Lean's `Init` declares them (universe
parameters, type, parameters, a block of their own, one constructor of
Lean's name and type, accepted without a warning). `propext` with
Lean's exact statement about an `Iff` the file declares otherwise is
therefore unlisted. The allowlisted names follow `axioms:` on the line,
in the order `#print axioms` sorts them, and `unlisted` stands for any
other axiom. Under the owner's rule,
an accepted declaration that depends on an unlisted axiom -- `sorryAx`,
an axiom the file declares, or `propext` with another statement -- is
marked `NOT PROVED: depends on` with those axioms named (in file order;
also one reached only through an inductive type whose recursor alone was
refused, which later declarations may use as in Lean; with no memory left
for the list the line says so and the exit status is 3, a resource limit;
if the list were not what the declaration's check recorded, the line would say
`internal fault` in place of the names, exit status 5)
and counted apart in the summary, never as proved. The summary names
the allowlisted axioms the accepted declarations use, then the count:
`axioms: none` when they use no axiom, else for example `axioms:
propext, Classical.choice, Quot.sound (allowlisted); none NOT PROVED`
or `axioms: 2 NOT PROVED (they depend on an axiom)`. Every report reads
"accepted" with the kernel's own test (final and ok) and an accepted
declaration's axiom set under that same test, so the set of an accepted
declaration is always known. Should it ever not be, that is an internal
fault, exit 5 (`internal fault: a Forth exception (THROW -4135)`), in
the text and the JSON alike, never a report with axioms unknown (since
2026-11-18, review F2; no report schema has a value for them).
`print`'s outline marks the declaration the same way (`accepted; axioms:
unlisted; NOT PROVED: depends on an axiom`). The mark is
presentation, never a different verdict. So, by the
owner's decision of 2026-11-04, a
run whose declarations are all accepted, some of them NOT PROVED, keeps
Lean's exit status, 0, and says so in a note after the summary:

```text
note: NOT PROVED declarations keep Lean's exit status; --strict-axioms
note: makes it 6
```

With `--strict-axioms` the same run exits with status 6, below every real
failure ([exit status](#exit-status)), and the JSON report's
`settings.strictAxioms` is true. `make test` reaches both with an
export's own axiom and by planting an axiom in an accepted slot.

**Unsafe and partial declarations: skipped.** Lean's own checker for
exports, its replay (`Lean/Replay.lean` 180–183), never checks an
unsafe constant (a definition marked `unsafe`, or an axiom, opaque
constant, inductive type, constructor or recursor with `isUnsafe`) or a
`partial` definition: it skips them, so a file that holds one is still
accepted, and a later declaration that uses one meets an unknown
constant. LeanForth does the same (plan task 5.2.7): such a declaration
is *skipped*, nothing of it checked, with Lean's exit status 0; it is
never labelled accepted, nothing can use it (a use is *rejected*, as
Lean's checker rejects it), and its name stays taken. Here `composition`
is declared as an unsafe definition:

```console
$ bin/leanforth check --no-manifest tests/core/check-declaration-cases/composition-unsafe.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
composition: skipped
  skipped: unsafe or partial, as Lean's replay skips it; diagnostic 97 at environment lf-env-skip: 1 1
1 declaration: 1 skipped
exit status 0
```

Files that LeanForth itself writes can mark such a declaration for Lean's
*relaxed* check (the member `"group"`, `alone`, `more` or `last`;
[ADR 0023](../adr/0023-relaxed-mode.md), proposed, not approved yet; no
command adds one today, `reexport` keeps those it reads); an inductive block with unsafe members can have `alone`. One that passes is shown as `relaxed (unsafe);
proves nothing` or `relaxed (partial); proves nothing`, counted apart
(`"relaxed"` in the JSON report, only when there are some) and with exit
status 0, as in Lean. It is never accepted: `unsafe def u : False := u`
passes this check. A safe declaration that uses one is rejected. A
snapshot or a run record of such a file is refused as unsupported.
`print` shows its type and that line, each member of a mutual group by
itself, without an outline or steps (also with `--detail`).

An inductive block whose members are all unsafe is skipped the same way, unless it has the mark: then every rule but
positivity is asked, and it is *relaxed*, whole, or refused, whole.
One with both safe and unsafe members, which Lean never writes, is
*unsupported* (task 5.2.7, part b), and malformed with the mark. `print` shows a skipped declaration's
slot as *rejected*, with diagnostic 97.

A broken copy of `composition`, whose proof applies `g` to `value`
instead of to `f value`, is rejected for the reason Lean's kernel gives
(Lean's definitional equality says no: the argument has type `A`, `g`
needs a `B`). The copy has no manifest, so it is read
with `--no-manifest`:

```console
$ bin/leanforth check --no-manifest tests/core/check-declaration-cases/composition-wrong-argument.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
composition: rejected
  rejected: argument type mismatch (D1-D5); diagnostic 59 at mixed-infer lf-mixed-infer: 0 0
1 declaration: 1 rejected
exit status 1
```

A file whose check needs a definition unfolded:

```console
$ bin/leanforth check tests/cli/unfold.ndjson; echo "exit status $?"
Implies: accepted; axioms: none
impliesSelf: accepted; axioms: none
2 declarations: 2 accepted
accepted: 2; axioms: none
exit status 0
```

Checking `impliesSelf` needs the definition of `Implies` unfolded by
Lean's lazy delta reduction, which the checker does since plan task
4.2.2d (before, it was *unknown*); Lean accepts it too:

```lean
def Implies (A B : Prop) : Prop := A → B

theorem impliesSelf {A : Prop} : Implies A A := fun a => a

#print axioms impliesSelf
```

```text
'impliesSelf' does not depend on any axioms
```

### An inductive type

An inductive type is a block of declarations — the type, its
constructors and its recursor — checked together by the first member's
check, as Lean's kernel adds them together ([inductive blocks](../programming/INDUCTIVE_BLOCKS.md),
plan task 5.2.1a: blocks that are not recursive, indexed or mutual). Each
member gets the block's verdict. `tests/cli/inductive.lean` declares a
type with two values, proves a theorem with its recursor and defines a
function with it:

```lean
inductive Two where
  | first
  | second

theorem Two.cases (motive : Two → Prop) (a : motive Two.first) (b : motive Two.second)
    (t : Two) : motive t :=
  Two.rec a b t

noncomputable def Two.swap (t : Two) : Two :=
  Two.rec (motive := fun _ => Two) Two.second Two.first t

#print axioms Two.cases
```

```text
'Two.cases' does not depend on any axioms
```

```console
$ bin/leanforth check tests/cli/inductive.ndjson; echo "exit status $?"
Two: accepted; axioms: none
Two.first: accepted; axioms: none
Two.second: accepted; axioms: none
Two.rec: accepted; axioms: none
Two.cases: accepted; axioms: none
Two.swap: accepted; axioms: none
6 declarations: 6 accepted
accepted: 6; axioms: none
exit status 0
```

In mathematics: a set *T* = {first, second} and, for every property *P*
of its elements, *P*(first) ∧ *P*(second) → ∀ *t* ∈ *T*, *P*(*t*), proved
by cases; and the map swap: *T* → *T* that exchanges the two values,
defined by cases (`noncomputable` because Lean's compiler does not compile
a recursor; Lean's kernel checks it all the same). In LeanForth's Forth,
the same check is
`s" tests/cli/inductive.ndjson" cli-check`, which prints the lines above
and leaves 0. An export that uses every kind of record Lean writes,
`tests/core/reexport/kinds.ndjson`, shows the mix a real library gives
today: blocks such as `Prod`, `Eq` and `Iff`, recursive types such as
`Nat` and `List` (plan task 5.2.1b), projections (plan task 5.2.2) and
natural-number literals (plan task 5.2.3), axioms (5.3.1), opaque
declarations (4.2.6), quotients (5.2.4) and nested types (5.2.5b) are
accepted; the unsafe definition `risky` is skipped, as Lean's replay skips it
(below); string literals and what uses them are not yet:

```console
$ bin/leanforth check --no-manifest tests/core/reexport/kinds.ndjson | tail -n 2; echo "exit status ${PIPESTATUS[0]}"
106 declarations: 94 accepted, 1 skipped, 11 unsupported
accepted: 94; axioms: propext (allowlisted); none NOT PROVED
exit status 2
```

### A whole library: Lean's `Init`

`check` holds an export of any size: the importer stage reads it once,
with its manifest, into a compact store (a loading stage only: the
checker does not read it in place, it copies the staged names, levels,
terms and declarations into its own stores, which grow to take them). Lean's own `Init` library, exported with
`scripts/export.sh` (345.7 MB, 59,349 declarations), checked on
2026-11-04 with the default fuel (a snapshot; later merges changed some verdicts and the
numbers were not re-measured since):

```text
$ bin/leanforth check --fast --resources init.ndjson | tail -n 29
59349 declarations: 2503 accepted, 5056 unknown, 51579 unsupported, 180 exhausted, 31 full
accepted: 2503; axioms: none
note: a check ran out of room; its diagnostic names the limit: memory, or
note: 16 dependencies per declaration, 65536 per export, 512 constructors per
note: inductive block (plan task 6.2.0)
note: a check ran out of fuel (100000 steps each); --fuel N gives each more
resources:
  time (s)     wall      cpu
  stage      30.902   29.019
  feed       17.062   17.062
  check     676.073  658.932
  total     724.465  705.442
  memory: peak resident 1237.9 MB; the stage's heap blocks 179.7 MB
  engine: gforth-fast
  input: 59349 declarations, 6099054 term nodes, 578 levels, 56957 constant references, 295432 names
  fuel: 31876309 steps in all, at most 100000 per declaration
  fuel not known for 29203 declarations: a failed inference gives its
    counter up (their checks are not in the fuel above)
  most fuel used:
    100000 Lean.Omega.Constraint.add_sat (exhausted)
    100000 ByteArray.utf8Decode?.go._unary.eq_def (exhausted)
    100000 String.Slice.Pos.copy_eq_append_get (exhausted)
    100000 _private.Init.Grind.Config.0.Lean.Grind.instBEqConfig.beq.match_1 (exhausted)
    100000 Array.map_attach_eq_pmap (exhausted)
    100000 Std.IterM.step_filterMapM (exhausted)
    100000 Std.IterM.toList_filterMapM_map (exhausted)
    100000 Std.Iter.forIn'_eq_match_step (exhausted)
    100000 Std.IterM.step_filterMap (exhausted)
    100000 Std.IterM.toList_filterMap (exhausted)
```

Nothing was rejected and nothing was invalid. The 2,503 accepted
declarations include `id`, `Function.comp`, whole inductive blocks such
as `Bool`, `Option`, `Prod`, `Sum`, `And`, `Or`, `Exists`, `Eq`, `HEq`
and `Decidable`, and since task 5.2.1b the recursive types `Nat`, `List`
and `Array` with their recursors. Almost everything else is
*unsupported* or *unknown* because it needs features not built yet —
each a gap to close, not an answer that differs from Lean's, which
accepts all of `Init`: literals, projections and other term forms
(5.2.3, 5.2.2, 4.2.3; 25,703 declarations), axioms, opaque, unsafe and
partial declarations and quotients (252; axioms, opaque declarations
and quotients since 5.3.1, 4.2.6 and 5.2.4; unsafe and partial ones
were unsupported in that run and are skipped, as Lean's replay skips
them, since plan task 5.2.7), mutual
and nested inductive blocks (5.2.5; 8), comparisons that need
definitions unfolded (4.2.2; 951 *unknown*, codes 30–32), and
everything that uses one of those (25,616 *unsupported* and 4,105
*unknown* only for that). *full* meant a declaration with more than 16
dependencies (31, such as `Lean.Grind.CommRing.Expr.toPoly.match_4.congr_eq_1`),
a limit gone since plan task 6.2.0 (below), and *exhausted* a check that
needed more than 100,000 steps (180; `--fuel N` gives more). No term is too deep any more: since
the depth work of plan task 6.2.0 (part (b)) the 55 declarations that
ended *full* at a walk's 64 levels in the first run of 2026-11-04 get
other verdicts. 183 names, most of them notations such as `«term_+_»`,
are shown with `«»`, as Lean shows them.

Since part (c) of plan task 6.2.0 (2026-11-04) nothing in a check has a
fixed number any more: a declaration's dependencies, the environment's
dependency pool and an inductive block's constructors grow with the heap,
like its terms and its depth. A check is *full* only when the heap
refuses, or when it needs more than its scratch above the input, as the
note after the summary then says. That scratch grows since step S5 of the
compact-store plan (2026-11-11; plan task 6.2.2), up to about 2^31 term
nodes, levels and constant references each, or the limit a context sets
with the Forth word `lf-input-room!` (`src/core/input.fs`); before, it
was fixed at 1,048,576 term nodes, 65,536 levels and 262,144 constant
references. The same build with
part (c), checked with `--resources --json` and `gforth-fast`, gave
2,503 accepted, 5,083 *unknown*, 51,583 *unsupported*, 180 *exhausted*
and none *full*: of the 31 declarations above that ended *full*, 27 are
now *unknown* (a comparison that needs a definition unfolded, plan task
4.2.2) and 4 *unsupported* (a dependency unsupported, such as
`Sum.isRight_iff`), and every other declaration kept its verdict and
diagnostic.

The run above used the `gforth-fast` engine
([the engine](#the-engine)), on a 10-core WSL2 machine that other agents'
test runs shared; its checks took 11 minutes, against under 4 for the
build of the morning, which accepted 1,618 declarations and checked
fewer that far. The checking engine (`--checked`) gives the
same output, byte for byte but for the times, memory and engine lines,
in about 2.4 times as long (9 min 59 s against 4 min 5 s for the
morning's build; not yet measured on this one). Freeing the stage's
export-index maps once it is staged gives back 35.7 MB of its 215.1 MB;
on three runs of the morning's build, the same verdicts, fuel and
diagnostics for every declaration, the peak was 1,263 MB without it and
1,218 MB with it (peaks vary by about 20 MB from run to run). The ten
declarations that used the most fuel all ran out of it. Half the declarations' fuel is not known: their check
failed inside inference, which gives its counter up, so neither the
total nor the list counts them ([fuel](#the-resource-report)); a later
step of plan task 6.5.2 can keep it, with a change to the checker.

### Lean's module files (`--olean`)

`check --olean MODULE --lean-path DIR` checks the constants of Lean's own module files
(`.olean`) with no export: it reads MODULE's files from DIR (`lean --print-prefix` followed
by `/lib/lean` for pinned Lean's), and those of every module it imports, writes each
constant as the record `lean4export` writes for it, and checks the records as it checks an
export. The other options of `check` go with it (`--jobs`, `--json`, `--resources`,
`--save-snapshot`, `--fuel`, `--strict-axioms`); an EXPORT, `--snapshot` and `--record` do
not, and `--lean-path` goes only with `--olean` (status 4, said so). DIR is one folder or several
parted by colons, as in Lean's `LEAN_PATH`: each module comes from the first that has its
file (a second `--lean-path` replaces the first), so a module of your own is checked from its
folder and those of everything it imports. The kernel checks what the files say: a file changed
into another well-formed, well-typed set of constants is accepted for what it then says, as
nothing compares the files with a source or a published hash.

```text
$ bin/leanforth check --olean Init.Prelude --lean-path "$(lean --print-prefix)/lib/lean" \
    --save-snapshot prelude.lfsn
module files: 1 modules from .../lib/lean: 2340 constants, 2287 written for the kernel, 0 theorems in two modules (the later checked, the earlier's proof not)
note: export made by Lean 4.35.0 (githash none), written by leanforth 0.1.0-dev; verdicts are Lean 4.35.0's
...
2287 declarations: 2287 accepted
accepted: 2287; axioms: Classical.choice, Quot.sound (allowlisted); 1 NOT PROVED
snapshot: written to prelude.lfsn
left out: 53 unsafe or partial constants, not checked: 32 partial definitions, 11 unsafe definitions, 2 unsafe opaque constants, 8 unsafe axioms, 0 unsafe of the other kinds
```

- **Not every constant is checked.** Unsafe constants (of any kind, the `lc` axioms of the
  compiler among them) and partial definitions are left out, counted and named by kind in
  the last line; the summary counts only what was written. For `Init`: 65,371 of its
  65,972 constants, 601 left out (522 partial definitions, 62 unsafe definitions, 9 unsafe
  opaque constants, 8 unsafe axioms). Lean's own kernel checks the partial ones too.
- **A theorem in two modules** (Init has 128, such as `dite.congr_simp`) is kept once, the
  later, when the two have equal types, universe parameters and `all` lists, as Lean's
  import keeps it. The later one is checked; the earlier one's proof is not, and the first
  line counts these theorems and says so. Any other two constants of one name are refused
  (status 2).
- **The snapshot's identity is the files read**: a text of pinned Lean's githash and each
  file's path, size and SHA-256 (a module has up to three files, `.olean`, `.olean.server`
  and `.olean.private`; the constants come from the last). The run is refused when one of
  them cannot be hashed. Its records were written by LeanForth (githash "none"), so it is
  read back with `--any-lean-version`:
  `bin/leanforth check --snapshot prelude.lfsn --any-lean-version`.
- **Refusals**: a missing file (`error: module files: object file 'DIR/No/Such.olean' of
  module No.Such does not exist`), a file the region reader refuses, an ill-formed name, an
  import cycle, a safe constant that uses an unsafe or partial one, a module whose public or
  server part has another constant than its private part (`the exported and the private part of 'x'
  (module M) differ`; an axiom of the same type in place of a proof or a body is not another one),
  or one that this lacks (`the private part of its module M lacks x`), or other imports, or a malformed or
  inconsistent constant stop the run before anything is checked (status 4; 2 for something
  not supported, 3 when memory runs out). The reason is always printed, with the constant's
  name when there is one; when the reader of the records refused one, its own error follows
  on a second line. `--json` prints the reason on standard error, and the report, its `run`
  `not-run`.
- With `--json`, the two lines of its own (`module files:` and `left out:`) go to standard
  error. Time and memory for Init: [MODULE_FILES.md](../development/MODULE_FILES.md#constants-written-for-the-kernel).

#### A library in one session (`--session`)

`check --olean MODULE --lean-path DIR --session [--constants N]` checks the same constants another way: one after
another, module by module in import order, in one session of the kernel, as `elab` checks the imported constants a
file needs. It shows what a whole library costs in one process, and keeps nothing. With `--constants N` it stops once
N constants are accepted (a few more when the last one needed others).

```text
$ bin/leanforth check --olean Init.Prelude --lean-path "$(lean --print-prefix)/lib/lean" --session
 constants     steps  memory MB  ms a step: written       set     check
      2287      1997         55                     1.8       0.1       4.0
largest growth of memory at one constant: 13 MB, at HXor.recOn
sorryAx; NOT PROVED: depends on sorryAx
2287 constants of 1 modules accepted in one session, 0 refused; 1 NOT PROVED (an axiom outside the allowlist); 0 theorems in two modules, 0 with another proof there: 0 accepted, 0 refused
left out: 53 unsafe or partial constants, not checked: 32 partial definitions, 11 unsafe definitions, 2 unsafe opaque constants, 8 unsafe axioms, 0 unsafe of the other kinds
```

- A line comes at every 10,000 constants and at the end. A step is one constant or one inductive block; the three
  times are processor time a step since the line before: its records written and fed to the kernel, the set of
  constants it may see, and the kernel's check. The memory is the process's, the module files read so far included.
- A constant that is not accepted is named (`refused: NAME: why`), and so is one that rests on it; the others go on, and
  the exit code is `check`'s. That includes a constructor or a recursor that the block of its type does not have: it is
  never given to the kernel, so it is refused (`the constant 'NAME' was not written`, status 4), as without `--session`.
- **A theorem in two modules** (Init has 128). The first stands for the name, and what uses the theorem is checked over it:
  when its proof is wrong the theorem is refused, though the second may be right. The second module's proof is checked
  too, by itself, unless it is the same proof. When it is wrong, or rests on its own name within its module, it is refused by
  name (`refused: tw: its proof in the module Q.G2 is not accepted: ...`), and the exit code is as for any refusal. When it rests on an axiom
  outside the allowlist it has a line of its own (`tw (its proof in Q.G2); NOT PROVED: depends on AXIOM`) and is
  counted there. The names inside it stand for the first theorems too. A theorem that *uses* `tw` is told with the
  axioms of the first proof, also in Q.G2: that `tw` rests on another axiom there, only the line of `tw` itself says.
  (Without `--session` the *earlier* proof is not checked, as said above.) Two other constants of one name end the run (status 2).
- "Accepted" is counted from the kernel's own verdicts. A constant that rests on an axiom outside the allowlist is named
  with that axiom (`NAME; NOT PROVED: depends on AXIOM`), as `check` names it; the one in Lean's own library is `sorryAx`
  itself. Unsafe and partial constants are left out and counted by kind.
- When not everything was checked, the last line says so:
  `PARTIAL: stopped at --constants 100; not checked: 2187 constants of the modules read`, with
  `, and all that come after them, not read or not counted` when the run ended before the last module. (How many those
  are is not known, as their files are not read.) The status of a run stopped by `--constants` is that of what it checked.
- An inductive type that the kernel accepts with a warning only (flags or counts in its module, such as "is
  recursive", differ from those the kernel computes) is refused here, with its constructors, its recursors and what rests on them (`the kernel accepts it with a warning only`,
  status 1): `elab` does so too, as Lean would go by what the module says. Without `--session` it is accepted.
- The first module of a library should hold `Eq` and the quotient, as `Init.Prelude` does, the first one read for every
  module that imports `Init` first: when a `prelude` module that imports nothing is read before `Init`, the quotient is refused later (status 2),
  with what rests on it.
- The run compares its counts: accepted, refused, left out and not checked must add up to the constants it met. When they
  do not, it gives no totals but `error: internal fault: the counts do not add up: ...`, and status 5.
- It goes without `--json`, `--save-snapshot`, `--jobs`, `--resources` and `--fuel`. Each constant's check has 1,000,000,000 steps, as in
  `elab`, not the 100,000,000 of the other forms of `check`.

### Parallel checking (`--jobs`)

`check --jobs N` checks with N workers at once (plan tasks 6.5.4 and
7.3.1, 2026-11-11; the plan's row 7.3.1 gives the scheduler's review status
as "review rvS7 not blocking, owner-approved 2026-11-12"; the default of 4
workers is the owner's decision of 2026-11-23, below). The output is the
same as with `--jobs 1`, one declaration at a time, byte for byte but for
the resource report's times, memory and workers lines, and the JSON
report but for `measured`: every verdict, diagnostic and fuel count, the
counts and the exit status.

**The default is 4 workers** (owner, 2026-11-23: "make the jobs default 4,
so the rest of the computer is still ok to run"; until then it was 1):
`check EXPORT` and `check --snapshot FILE [EXPORT]` without `--jobs` run 4
workers, or as many as the machine has hardware threads when that is
fewer (the count Linux lists in `/sys/devices/system/cpu/online`; a host
without that file counts one, and so checks one at a time, as it would
with any `--jobs`). These "cores" are the CPUs Linux has online, not the
CPUs the process may run on (its affinity, as `taskset` sets it) nor a
container's CPU quota: a run limited to fewer still starts that many
workers, which then take turns. `--jobs N` still sets the count, `--jobs 1` one at a
time. Three runs stay one at a time without `--jobs`: a LeanForth text
(`FILE.lf`, whose input no worker can share; the note "--jobs does not
apply to LeanForth text yet" is printed only when `--jobs N` above 1 is
given), `check --record` (whose reader is serial; an explicit `--jobs N`
above 1 with it is still a mistake, exit 4), and `print` and `replay`,
which take no `--jobs`. The resource report's workers line says where the
count came from: `workers: 4 (the default), on 10 cores`, or
`(--jobs)`; with fewer cores than asked for it says what was asked and the
cores, also when that leaves one worker and the run is serial:
`workers: 2 (the default 4, 2 cores)`, `workers: 1 (--jobs 4, 1 core)`.

Why 4: on this machine (Ryzen 5 7600X, 5 cores of 2 threads each, 39 GB)
the speed-up per CPU second falls past 4 workers, because two threads
then share a core, and the stage and the feed stay serial. All of `Init`
(59,349 declarations, 345 MB, all accepted; `check --resources --jobs N`
on gforth-fast, load about 0.1, measured 2026-11-23,
[PARALLEL_REVIEW.md](../development/PARALLEL_REVIEW.md)):

| workers | wall s | user CPU s | speed-up | check CPU against 1 worker | peak memory | feed s |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 969.8 | 969.0 | 1.00 | 1.00 | 614 MB | 1.4 |
| 2 | 524.1 | 1,020.5 | 1.85 | 1.06 | 783 MB | 2.7 |
| **4** | **279.3** | **1,035.1** | **3.47** | **1.07** | **907 MB** | **4.1** |
| 8 | 188.6 | 1,297.7 | 5.14 | 1.34 | 1,025 MB | 7.0 |
| 10 | 176.1 | 1,442.9 | 5.51 | 1.49 | 1,111 MB | 8.4 |

So 4 workers give 3.5 times the speed for 7% more CPU and leave half the
cores free; 10 are the fastest here (`--jobs 10`). Small exports are not
slower with the default (2026-11-24, gforth-fast, median of 7 runs each,
`check --no-manifest`, `--jobs 1` against the default): `chain.ndjson` (1
declaration) 0.282 against 0.290 s, `jobs/wide60.ndjson` (60) 0.281
against 0.284 s, within the runs' spread; `nested.ndjson` (107) 0.383
against 0.316 s; the tests' 579-declaration slice 0.98 against 0.56 s and
the 1,291-declaration slice 4.26 against 1.97 s; all of `Init` 1,014.8 s
(`--jobs 1`) against 287.0 s (the default), 3.5 times faster, at a load of
2 to 5 from other runs. No input is so small that
the workers cost more than the noise, so the default does not depend on
the input's size.

How the run is parallel:

- each worker is a context of its own that reads one shared input in
  place, the one the run fed (the staged export, its declarations, the
  tables of its leaves and binders, its constant references; nothing a
  check does writes them), keeps only its own scratch, caches, memos and
  marks (and its levels, a few thousand), and checks one declaration at a
  time as a thread of Gforth 1.0 (cooperative tasks on Gforth 0.7.3, which
  gives the same output, no faster);
- a declaration is handed to a worker only when every earlier declaration
  its check may look up by name is published, and results are published
  by one task, in the order checks end, into the checked environment's
  slots, from which the report is printed afterwards in file order;
- a check that still finds an earlier declaration it needs unpublished
  (a name met only after unfolding a definition) is thrown away and run
  again later, never published; each check starts from the input alone,
  with empty caches, so its fuel does not depend on the other checks its
  worker ran;
- the input the workers read in place is checked during the run (plan
  9.4.8p, 2026-11-18): its blocks and counts are kept when the workers are
  made and compared before each declaration is handed out and around each
  report of what became final. The task that publishes never writes it
  while workers run; if it ever did (a fault of LeanForth, never of the
  export), the run stops as an internal fault, exit 5: "internal fault:
  the run stopped: the input the workers read in place changed during the
  run", the declarations not final at the last comparison that found no
  change listed "not checked (not reached: the run stopped)", none reported
  from a check that could have read the changed input, and no snapshot
  written. The limit: a change undone before the next comparison (a record
  made and given back between two of them) is not seen; the tests also
  compare a digest of that input before and after a run.

`bin/leanforth` runs Gforth with its start-up file turned off
(`GFORTH_ENV=off`), so a file Gforth 1.0 would load first (the one
`GFORTH_ENV` names, or `~/.config/gforthrc0`) cannot change a run.

How this is tested: the command-line tests compare `--jobs 2` to `4`, and
the default, with `--jobs 1` on every small export, text and JSON
(accepted, rejected, unsupported, unknown, out of fuel, over the memory
limit per check, malformed), and an internal fault in the last
declaration's check (until 2026-11-24 a run with workers then ended with
exit 4 and without the line "the run stopped", where the serial run gives
5 and the line; found when the default became 4); `make
test-parallel-stress` checks 5,000 generated declarations 5 times (20 in
the daily run) with twice as many workers as cores against the serial run; and the daily run
(`make parallel-init`, [TESTING_STRATEGY.md](../development/TESTING_STRATEGY.md)) checks all of
`Init` at `--jobs 8` and `--jobs 1` and requires the same exit status,
verdict lines, JSON report but for `measured`, and snapshot but for its
information section, recording both wall times and the speed-up.

All of `Init` (59,349 declarations, all accepted), `check --fast --json
--jobs N`, on this 10-core WSL2 machine, which other agents' runs shared,
2026-11-11, every report the same as the serial one but for `measured`.
With the shared input (wall and CPU seconds of the whole run, peak
resident memory, the load average; the wall times are noisy at such
loads, the CPU times and memory much less so):

| workers | wall | CPU | peak memory | load |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1,354 | 1,249 | 658 MB | 12-18 |
| 4 | 511 | 1,439 | 957 MB | 18 |
| 8 | 263-346 | 1,428-1,477 | 1,166-1,175 MB | 17-21 |
| 10 | 244-481 | 1,421-1,479 | 1,221-1,280 MB | 15-23 |

More workers than the cores are not made (`--jobs 12` here runs 10): in a
copy of LeanForth whose pool was forced to 12 threads, `Init` took
233-326 s, 1,429-1,461 s CPU and 1,314-1,356 MB, no gain over 10 beyond
the noise. Mathlib's first sixth (119,472 declarations) at 8 workers took
2,773 s at load 15-22 and 4,688 MB (7,710 MB when each worker held its
own copy of the input, the same run otherwise); for all of Mathlib, 8
workers are expected to hold about 13 GB (ADR 0016, Amendment 2).

Before the input was shared (each worker fed its own copy; load average
10-13; wall, the check phase's wall time, its speed-up, CPU, peak memory):

| workers | wall | check wall | speed-up (check) | CPU | peak memory |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1,157 | 1,136 | 1.0 | 1,146 | 543 MB |
| 2 | 557 | 536 | 2.1 | 1,088 | 1,030 MB |
| 4 | 367 | 334 | 3.4 | 1,307 | 1,478 MB |
| 6 | 407 | 374 | 3.0 | 1,481 | 1,809 MB |
| 8 | 215 | 183 | 6.2 | 1,400 | 2,219 MB |
| 10 | 249 | 209 | 5.4 | 1,512 | 2,564 MB |

The run with 6 workers met the heaviest load from other runs; the times
vary by that much from run to run on a shared machine. Each worker then
cost about 210 MB and its feeding about 2.5 seconds, one worker after
another (the "feed" phase: 25 seconds for 10 workers); sharing the input
brings a worker of `Init` down to about 64 MB (its scratch, caches and
marks) and its feeding to a fraction of a second (the "feed" phase at 8
workers: 2.3 seconds, against 16.3). When no worker can be
made (no memory; or, from a Forth session, a context that ran checks
before, whose input then has another fingerprint than a new worker's),
the run checks one declaration at a time, and the resource report says
so. When the system refuses threads (near its process limit, `ulimit
-u`), the run uses the worker threads it could start, with the same
output, and `--resources` says how many under the workers line, for
example `worker tasks started: 6 (the system refused 2 more)` for
`--jobs 8`; when it refuses every one, the run checks one declaration at
a time and the report says "the thread pool could not start (code
-4100)". With `--resources` the
report adds a line naming the workers and how many checks were handed
out, run again, refused by readiness or forced (the last two are 0 unless
LeanForth's plan of which declaration needs which is wrong).

### Memory per check (`--memory-per-check`)

`check --memory-per-check MB` limits the scratch of each declaration's
check to MB megabytes (MB × 2^20 bytes): the term nodes, levels and
constant references it makes above the input, the limbs of the number
literals and the bytes of the string literals it makes, its local context
and its result caches, all of which it gives back when it ends. A check
that would pass the limit stops and is *full*, exit status 3, as when
memory runs out; it is never accepted, and declarations that depend on it
are unknown, as after any other *full*. Its diagnostic is code 101,
"memory limit per check", with the bytes the check asked for and the
limit, and a note follows the summary. With `--json` the settings hold
`"memoryPerCheck": MB`. The limit applies to every worker of `--jobs N`
alike, so a check gets the same verdict serially and in parallel; the
bytes are counted per record made, not read from the heap, so the same
check under the same limit is full in every run; and what a check is
charged does not depend on the other declarations of the export or of a
snapshot it is checked against: a reference that another declaration
made, and that this check has not reached, costs it the room of a new one
(review rvRS, 2026-11-12). The count is exact: a check is full exactly
when a record it makes would take its scratch past the limit (a record it
finds already made costs nothing), so with a limit at least the most its
scratch held it gets the verdict it gets without one.

Like fuel, the limit is LeanForth's own resource bound, never a Lean
verdict: Lean's kernel has neither. Its use is a long parallel run such
as all of Mathlib with a large `--fuel`: the workers of `--jobs` share
one process's memory, so without a limit one huge check could take the
memory the others need and make their checks *full* too. Each record a
check makes counts a fixed number of bytes, an upper bound on a 64-bit
host of what the record itself takes (96 per term node, 176 per level,
64 per reference and 16 per universe argument, 8 per literal limb and 1
per string byte, 64 per cache entry, 48 per local-context entry). The
heap holds more than the count: stores and tables grow by doubling, and a
worker keeps what its largest check grew; the walks' stacks and memos,
the arenas in which arithmetic on literals computes (given back when the
operation ends), the input, the stage and the checked environment are not
counted. Measured on the doubling export (`gen.py
double 14` and `double 16`, 2026-11-11), a check that needed 11 and 44
MB by the count grew the process by 14 and 59 MB: about 1.3-1.4 times.
So give each check at most about half of the memory the run has left
after the input, divided by the workers. A snapshot written with a limit holds such checks as *full*;
an export checked against it checks them again (*full* is never taken
from a snapshot).

```
$ python3 tests/cli/jobs/gen.py double 12 > /tmp/double12.ndjson
$ bin/leanforth check --no-manifest --memory-per-check 1 /tmp/double12.ndjson
...
big: full
  memory limit per check; diagnostic 101 at check-declaration lf-check-declaration: 1048624 1048576
...
18 declarations: 17 accepted, 1 full
accepted: 17; axioms: none
note: a check ran out of room; its diagnostic names the limit: memory, or
note: each check's scratch above the input grows, up to 2147483647
note: term nodes, levels and constant references each (plan task 6.2.2)
note: a check passed its memory limit (1 MB each); --memory-per-check MB gives each more
```

With `--memory-per-check 4` (or none) `big` is accepted: Lean accepts it
after unfolding 2^12 - 1 definitions.

### Progress and partial results (`--progress`)

A check of a library takes hours (all of Mathlib is a run of a day or
more), and the report used to appear only at the end. Two changes let you
watch a run and keep what it found (2026-11-11, untrusted reporting; no
verdict, fuel count, exit status or byte of a finished run's standard
output changes):

- **The text report's lines are written as the run goes.** A declaration's
  line is written once it and every declaration before it are final (the
  serial run: when its check ends; `--jobs`: when the scheduler's frontier
  passes it), in file order, so a run that is stopped (killed, timed out,
  the machine going down) leaves the lines of the declarations before the
  stop, a correct prefix of the report. Standard output is flushed every
  2000 lines or ten seconds (the progress interval, if it is shorter), so
  a stop loses at most that much: `timeout 600 leanforth check EXPORT >
  lines.txt` keeps the prefix. The summary, the notes and the resource
  report come at the end, so a stopped run has no summary: count the
  lines (`grep -c ': accepted'`). `--json` is one text, written at the
  end, and is not affected. With `--jobs` the lines written are always a prefix of the
  serial run's: nothing at or after a declaration whose check threw is written
  while the run goes (the run then ends with the internal-fault message and code 5).
  Gforth does not flush its output when it is killed by SIGTERM (`timeout`): the
  lines since the last flush are lost, at most 2000 lines or ten seconds' worth.
  Measured: `timeout 60` on all of Init left 3354 lines, a byte-for-byte prefix
  of the full output, ending at a line end.
- **`--progress[=SECONDS]`** writes one line to standard error each time
  SECONDS seconds (default 60) have passed when a declaration becomes final
  (a single check longer than the interval delays its line), and one when
  the run ends:

```text
progress: 754 s elapsed; 120000/729263 declarations final (16%); 119990 accepted, 10 other; 159 declarations/s; eta 3830 s; resident 8123 MB
```

  the seconds since the check began, the declarations final of the total
  (all below that number, in file order) and their share, how many were
  accepted and how many were anything else, the average rate so far, a
  rough estimate of the seconds to go at that rate (declarations differ
  very much in cost, so it can be far off; `unknown` before the first), and
  the process's resident memory (`? MB` where the host has no
  `/proc/self/status`). `--progress=0` writes a line after every
  report, for tests. The lines go only to standard error, in text and
  `--json` mode alike; `--progress` does not go with `--record` (status 4)
  and `replay` and `print` do not take it.

### The resource report

`--resources` adds a report after the summary (plan task 6.5.2, the
command line's part): the wall and CPU time of each phase — staging,
feeding, checking, saving a snapshot when one is written — and of the
whole run so far, in seconds; for a run with workers, the plan's and the
jobs' run's seconds and each task's busy and waiting seconds ([the
workers' time](#the-workers-time)); the
process's peak resident memory (`VmHWM` in `/proc/self/status`; on a host
without it, `not measured on this host`) and the bytes of heap blocks the
stage holds while the checks run (its export-index maps, which only
loading needs, are freed once it is staged: `stage-unmap`); the engine
that ran ([the engine](#the-engine): the file name of the Gforth
program, such as `gforth` or `gforth-fast`, or `not known` outside
`bin/leanforth`); the size of the input as fed (declarations, term
nodes, levels, constant references, names); the fuel all checks used;
and the ten declarations that used the most, most first, those of equal
fuel in file order. Times and memory differ from run to run, and the
engine with how the tool is run; everything else is the same on every
run, as in this example, where the time, memory and engine lines are
left out, and one worker runs (`--jobs 1`; [the workers' time](#the-workers-time)
shows what 4 add):

```console
$ bin/leanforth check --resources --jobs 1 tests/cli/inductive.ndjson | grep -v -E "^  (stage|feed|check|total) |^  (memory|engine): "
Two: accepted; axioms: none
Two.first: accepted; axioms: none
Two.second: accepted; axioms: none
Two.rec: accepted; axioms: none
Two.cases: accepted; axioms: none
Two.swap: accepted; axioms: none
6 declarations: 6 accepted
accepted: 6; axioms: none
resources:
  time (s)     wall      cpu
  input: 6 declarations, 92 term nodes, 3 levels, 5 constant references, 31 names
  fuel: 395 steps in all, at most 100000000 per declaration
  most fuel used:
          237 Two.cases (accepted)
          100 Two.swap (accepted)
           58 Two (accepted)
```

With `--save-snapshot`, a row `save` between `check` and `total` gives
the time writing the snapshot took; without it there is no such row.

#### The workers' time

A run with workers (the default, or `--jobs N` above 1) adds, under the
workers line, the wall seconds of the plan (which declaration waits for
which) and of the jobs' run, both parts of the check phase, and what each
task spent in the jobs' run: the driving task, which hands the checks out,
publishes each result and rolls the worker's scratch back, is busy doing
that and waiting for a job to end; each worker is busy checking and
waiting when it has no check to do (the rest of the run); `total` adds the
workers up. "Workers stalled" is their waiting time. All of `Init`, 4
workers (the default), gforth-fast, 2026-11-24, at a load of about 5
from other runs:

```text
  workers: 4 (the default), on 10 cores
    checks handed out 57919, run again 0, not ready 0, forced 0, workers replaced 0
    plan 2.947 s, jobs' run 281.181 s
    time (s)      busy  waiting
    driving     23.461  257.719
    worker  1  273.475    7.705
    worker  2  272.800    8.381
    worker  3  273.419    7.761
    worker  4  273.281    7.900
    total     1092.976   31.748
```

So on `Init` the workers stall 2.8% of the jobs' run (about 8 of 281
seconds each), and the driving task, which publishes every result, is
busy 8% of it: neither limits 4 workers.

Each worker's busy and waiting seconds add up to the jobs' run (to the
millisecond shown), and so do the driving task's; the plan and the jobs'
run lie within the check phase, and the phases within the total. These
hold also when the host's clock is set back during a run (WSL's clock
sync does so several times a day, and no Gforth engine offers a clock
that cannot go back): LeanForth's readings never go back; a step back
costs at most the time between the two readings around it (a phase or a
check with no reading inside it can lose its whole time), every other
interval counts in full, and the
jobs' run is taken to last at least as long as its longest part, a
worker's busy time or the driving task's waiting. A clock set forward is
not seen: it counts as time. The workers time their
own checks (two clock readings a check, in the worker); the driving task
times its waits; the plan and the run are timed around them. A worker
replaced after a THROW counts only its replacement's time. Each
declaration's own check is timed as well, one at a time too (two more
readings a check; the JSON report's `declarationMicroseconds` with
`--resources`, [below](#json-output)). Counting
costs two clock readings a declaration (about 119,000 on `Init`) and one a
wait, well under a second of the run's 1,100 CPU seconds; it runs whether
or not `--resources` is given, so the option only prints: the text, and
with `--json` the `workers` member of `measured`, which a JSON report
without `--resources` does not have. Measured on
`Init` at 4 workers on 2026-11-24, with other runs loading the machine:
287.0 s without `--resources` (load 2 to 5), 306.8 and 316.1 s with it
(load 5), and 415.3 s for the build before the counters (load 8 to 10):
the differences are the machine's load, not the counting.
A LeanForth text is checked one declaration at a time under the default, so
`--resources` shows no workers lines for it. In the JSON report
(`measured.workers`) the same times are microseconds, with the workers under
`each` in their order. On a small export the workers wait more: on the
1,290-declaration `tests/front/decide-slice.ndjson` three of four workers
waited about 40% of the run (measured 2026-11-24: 1.89 s against 4.13 s at
`--jobs 1`), because close dependencies leave fewer declarations ready at once.

**Fuel**, a check's unit of work, is one *step*: one visit of a node of a
term or of a universe level by a walk of the checker (a node that a walk
meets again costs its visit, not its parts). A declaration's number is the
same on every machine, in every run and with any `--jobs`. It is
LeanForth's own count, not Lean's, and moves with the verdict version:
since version 11 (2026-12-28) putting universe levels into a term is one
walk, so most checks report fewer steps than before for the same work.
The number is read from the checker's own counters after each check. For an accepted declaration it is exact: with a budget
of exactly that much (`--fuel N`) it is accepted, with one less it is not
(`make test` checks this on the fixtures). An exhausted check used the
whole budget, and the text and JSON reports both say so, wherever in the
check it ran out (before 2026-11-18 one that ran out in its first step
was reported with too little). The block's fuel is counted on its first member (`Two`
above); its other members show none of their own. A check that failed
inside inference gives its counter up (the checker sets it to zero), so
its fuel is *not known*: the report counts those declarations apart and
leaves them out of the total and the list. The report reads the counters
only; nothing it prints is fed back into a check.

### JSON output

`--json` prints the whole result as one JSON text, then a line feed, in
the format `leanforth-check-report`, version 0.4
([`schemas/check-report-0.4.schema.json`](../../schemas/check-report-0.4.schema.json),
JSON Schema draft 2020-12 within the subset of
[`tests/support/schema_subset.py`](../../tests/support/schema_subset.py)).
It holds what the text holds and the resource report, with the times and
memory apart in `measured`; every other member is the same on every run
of the same export with the same options and build. Here the `measured`
member is cut off:

```console
$ bin/leanforth check --json tests/cli/unfold.ndjson | sed "s/,\"measured\":.*/}/"; echo "exit status ${PIPESTATUS[0]}"
{"schema":"leanforth-check-report","schemaVersion":"0.4","export":"tests/cli/unfold.ndjson","manifest":"checked","settings":{"fuel":100000000,"dependencyPool":65536,"strictAxioms":false},"read":{"outcome":"ok","phase":null,"line":null,"field":null,"reason":null,"at":null},"run":"ok","stopped":false,"declarations":[{"index":0,"name":"Implies","verdict":"accepted","axiomBits":0,"notProved":false,"fuel":33},{"index":1,"name":"impliesSelf","verdict":"accepted","axiomBits":0,"notProved":false,"fuel":67}],"counts":{"declarations":2,"accepted":2,"skipped":0,"rejected":0,"unknown":0,"unsupported":0,"invalid":0,"exhausted":0,"full":0,"notChecked":0,"notProved":0},"fuel":{"perDeclaration":100000000,"total":100,"unknown":0,"top":[{"index":1,"name":"impliesSelf","fuel":67,"verdict":"accepted"},{"index":0,"name":"Implies","fuel":33,"verdict":"accepted"}]},"input":{"declarations":2,"terms":28,"levels":1,"references":1,"names":10},"exitStatus":0}
exit status 0
```

| Member | Contents |
| --- | --- |
| `schema`, `schemaVersion` | `leanforth-check-report`, `0.4` (since 2026-11-12, when the owner withdrew the member `label`, at the top and on each accepted declaration: a [format] change the owner decided; [`0.2`](../../schemas/check-report-0.2.schema.json), which has it, and [`0.1`](../../schemas/check-report-0.1.schema.json), which has no *skipped*, are kept unchanged for earlier reports) |
| `export`, `manifest` | the file name given, as escaped display text (the escapes of [names](#what-check-prints)); `checked`, or `not-checked` with `--no-manifest` |
| `settings` | the fuel per check, `dependencyPool`, the room the environment's dependency pool starts with (it grows: not a limit since plan task 6.2.0), and `strictAxioms` (true with `--strict-axioms`); `anyLeanVersion`, true, only with `--any-lean-version` |
| `read` | the read's outcome and, for a failure, its `phase` (`open`, `stage`, `feed`), `line`, `field`, `reason`, and for the feed the number `at` which it stopped |
| `exportMeta` | only when the export's metadata named another exporter or Lean version (with `--any-lean-version`) and it was staged: `exporter` (`name`, `version`), `format` (`version`) and `lean` (`githash`, `version`), as the export's own metadata record has them, each as escaped display text. Optional members added within version 0.1 (2026-11-10): a report without the option is as before |
| `run` | the run's outcome: `ok` when every slot ended final and the run did not stop, `invalid` when it stopped, `not-run` when the export was not read |
| `stopped` | true when the run stopped on an internal fault (a check threw, or publishing failed), as the text's `internal fault: the run stopped` line says; the run is then `invalid` and the status 5 |
| `declarations` | each declaration in file order: `index` (its place in the export, which identifies it), `name` (escaped display text, as the text shows it), `verdict` (`accepted`, `skipped`, an outcome, or `not-checked`), `fuel` (null when not known); an accepted one's `axiomBits` (0: none; 1 `propext`, 2 `Classical.choice`, 4 `Quot.sound`, each with Lean's statement, 8 any other axiom) and `notProved` (bit 8 set), with `notProvedBy`, the unlisted axioms' names, when it is true (empty when there was no memory for the list: exit status 3; or when the list is not what the check recorded: 5); any other's `diagnostic` (code, reason, site, two numbers, step) |
| `counts` | the declarations by verdict (`skipped` among them since version 0.2), `notChecked` and `notProved`; null when no verdict could be read |
| `fuel` | `perDeclaration`, `total` (of the known), `unknown` (how many are not known) and `top` (the ten that used the most) |
| `input` | declarations, term numbers (two per expression record read in place: the record and the lambda or leaf a let or projection carries; then the store's own nodes), levels and constant references fed, and the stage's names; null when nothing was fed |
| `exitStatus` | the command's [exit status](#exit-status), 0 to 6 |
| `measured` | `microseconds` (wall and CPU of `stage`, `feed`, `check`, `save` (only with `--resources` and `--save-snapshot`) and `total`; null on a host without clocks), `peakResidentBytes` and `stageBytes` (null when not known), and `engine`, the file name of the Gforth program that ran ([the engine](#the-engine); null outside `bin/leanforth`); `workers`, only with `--resources`, for a run with workers on a host with clocks: `plan` and `run` (wall and CPU of the schedule's plan and of the jobs' run, both within `check`), `driver` and each worker in `each` (`busy` and `waiting` microseconds in the jobs' run: [the workers' time](#the-workers-time)), and `busy` and `waiting`, all workers' together; `declarationMicroseconds`, only with `--resources` on a host with clocks, when the declarations are listed: the wall microseconds each declaration's own check took, one number a declaration in file order (entry *i* is declaration *i*), 0 for one not checked in this run (a block's member after its first, whose time is its first's, as its fuel is; one taken from a snapshot; one after the run stopped; a check that threw); with workers they add up to a little less than the workers' `busy` (each job's clock readings), so that the slowest declarations can be listed by time and not only by fuel (`scripts/slowest-declarations.py -n 30 REPORT.json` lists them with their fuel and nanoseconds per fuel unit; an optional member added within versions 0.4 and 0.5 on 2026-11-25, as `workers` was). `save` and `workers` are optional members added within versions 0.4 and 0.5 on 2026-11-24 that appear only with `--resources`, as `anyLeanVersion` and `memoryPerCheck` appear only with their options: a report without `--resources` is as before, member for member (a test validates it against the schemas without these members and `declarationMicroseconds`). A `--resources --json` report with any of them is refused by the schemas as they were before 2026-11-24, whose `measured` allows no other members |

The engine is in `measured`, not in `settings`: it says how the run was
made, not what it found, and keeping it apart makes the report of a
check on either engine the same but for `measured`.

The parts of a report agree, and the schema states what its keywords
can: status 0 only for a run that ended `ok`, did not stop and listed at
least one declaration, every one accepted or skipped, with every other count 0 and
every fuel known, and under `--strict-axioms` none NOT PROVED; status 6
only under `--strict-axioms`, when every declaration was accepted and at
least one is NOT PROVED; a rejected or invalid declaration, or one not
checked, never leaves the status 0. What it
cannot state, `make test` checks on every report it makes (the schema's
`$comment` lists it): `counts.declarations` is the number of
`declarations` and the sum of the nine verdict counts, each count the
number of declarations with that verdict, `notProved` the number marked
so, and `input.declarations` the same number; `fuel.unknown` is the
number of declarations whose fuel is null and `fuel.total` the sum of
the others'; `fuel.top` is in order of fuel, most first, each entry the
name, fuel and verdict of the declaration at its index.

The report is written out as it is made, one declaration after another
(`Init`'s is 13.8 MB, and the schema accepts it). The exit status is the
same as without `--json`. A report is untrusted
output, not a [run record](#run-records-and-replay): it names no commit
and no SHA-256, and nothing reads it back into a check. A command-line
mistake is still reported as text (status 4), and an internal fault
(status 5) can leave a report cut short: read the report only when the
status is 0 to 4 or 6. The format has not passed the owner's [format] gate;
version 0.4 (2026-11-12) is version 0.2 without the member `label`, which the
owner withdrew (results carry no label): a [format] change the owner
decided.

### Snapshots (`--save-snapshot` and `--snapshot`)

*Plan task 6.2.5, step SN3 (ADR 0020); a [kernel] and [format] decision
for the owner, not yet through its gate.* Checking all of Lean's `Init`
takes minutes and all of Mathlib hours; a **snapshot** saves a run's
result in one binary file: every name, level, expression and declaration
of the export as the importer stored them, and each declaration's
verdict with what the checked environment keeps for it (its
dependencies, its axioms, the names its check looked up and what each
lookup answered), its fuel and its diagnostic.

```text
leanforth check --save-snapshot two.lfsnap tests/cli/inductive.ndjson
leanforth check --snapshot two.lfsnap
```

The first is an ordinary, final check that also writes `two.lfsnap`
(written as `two.lfsnap.partial`, or `two.lfsnap.1.partial` and so on
when a file has that name, then renamed, so a failure never
leaves a file that looks complete): the text ends with `snapshot: written
to two.lfsnap`, or `error: the snapshot was not written: …` with that
outcome's exit status when the run did not decide every declaration or
the file could not be written. `--jobs 1` and `--jobs 4` write the same
bytes, and so do two runs of one build. The snapshot's information text
names the build: the checkout's git commit and whether its tracked files
differed from it when the run started. A run started after an edit or a
commit in the checkout therefore writes another information text, and so
another identity (the header's SHA-256), with every other section the
same.

The second reads no export: it loads the snapshot (every section's
SHA-256 and every record checked; the publisher re-checks every saved
verdict's dependencies, axiom set and names as it publishes it again)
and reports its verdicts, each labelled:

```text
Two: accepted (from snapshot, not re-checked in this run); axioms: none
Two.first: accepted (from snapshot, not re-checked in this run); axioms: none
...
6 declarations: 6 accepted
accepted: 6; axioms: none
snapshot: two.lfsnap (sha256 d8e13691…), export sha256 5c14b3b4…, verdict version 11, written by LeanForth 990733d3…: 6 results taken from it, not re-checked in this run
note: development and research mode: a final run re-checks everything from the
note: export and reads no snapshot; only its results support a claim
```

A declaration not accepted reads, for example, `rejected (from snapshot,
not re-checked in this run)`. The snapshot's SHA-256 is its header's,
which holds every section's: a
user can record it to recognise the file again. A saved verdict is
never a claim: only a final run, which re-checks everything from the
export and reads no snapshot, supports one (the owner's answer to
OQ-3). The exit status follows the verdicts as in a final run. A
snapshot is refused (nothing reported as checked) when it is damaged,
altered or cut short (status 4, `error: invalid: the snapshot was
refused: …` naming the section, and the record when there is one), when
it was written by a verdict version newer than this build's or more than
two older (check the export again, or see
[older snapshots](#older-snapshots-two-verdict-versions-back) and
[stale snapshots](#stale-snapshots---snapshot-stale-ok))
or format version or is a layer given without its base (status 2), or for other
settings: `--fuel N` other than the snapshot's (by default its own
fuel is used) or another axiom allowlist (status 4). A snapshot of an
export read with `--any-lean-version` needs that option again. Measured on
all of `Init` (59,349 declarations, `gforth-fast`, a loaded machine): the
file is 132.9 MB, writing it adds about 3 s to the run, and `check
--snapshot` takes 10 s (4.9 s to read and check the file, 1.8 s to feed
the tier to the checker, 2.1 s to publish and compare every slot) at a
peak of 0.69 GB, against 6 minutes to check it with four workers.

With `--json`, a run of a snapshot prints report version 0.5
([`schemas/check-report-0.5.schema.json`](../../schemas/check-report-0.5.schema.json);
0.3 with the label, kept unchanged): version 0.4's members, `export` null (the export's name when one is
checked against the snapshot), `mode` `development`, a `snapshot`
member (the file, its `sha256`, `formatVersion`, its `verdictVersion`,
`stale` (null, or [for a stale one](#stale-snapshots---snapshot-stale-ok)
this build's verdict version and how many results are stale), the
`export` it was written from with its SHA-256, bytes and lines, the
`manifestSha256`, `base` null, `layers` (each layer loaded on it: its
`file`, `sha256`, `exportSha256`, `base` and `verdictVersion`), the
`information` text of the build that wrote it, and `import`: null, or
with an export the counts `taken`, `checked` (the declarations whose
verdict this run gave) and `otherContent`; null too when the snapshot
was refused), and on each declaration its `provenance`: `snapshot`
(taken from it), `uses-snapshot` (checked in this run but resting on its
results), `checked`, or with a stale snapshot `stale-snapshot` and
`uses-stale-snapshot`. A refused snapshot is a read that failed with
`phase` `snapshot` and lists no declaration. Final runs keep writing
version 0.4.

#### A dependent export checked against a snapshot

*Plan step SN4 (ADR 0020 D5); a [kernel] and [import] decision for the
owner, not yet through its gate.* A library built on another -- a
project on Mathlib, say -- is exported with every declaration it uses,
its base's among them. Given a snapshot of the base, `check --snapshot
FILE EXPORT` checks only what the snapshot cannot vouch for:

```text
leanforth check --save-snapshot two.lfsnap tests/cli/inductive.ndjson
leanforth check --snapshot two.lfsnap tests/cli/dependent.ndjson
```

The export is read on into the snapshot's records, so that a record equal
to one of the snapshot is the same number; then, before any check, each
declaration is **taken** from the snapshot when one of the snapshot's
declarations of its name has exactly its content (an inductive block
only whole), a verdict that does not depend on memory or fuel (not
*full*, *invalid* or *exhausted*), and gives the same answer to every
lookup its check made, each asked again here by the checker's own code
over what was taken so far (a lookup that meets a declaration not taken
is no match). Every other declaration is checked as in a final run (with
`--jobs N` too), and labelled as resting on the snapshot when it uses a
taken one. On the test exports the verdicts and counts are those of a
final check of the export (the tests compare both, field by field, and so
did all of `Init` against its own snapshot); only the labels differ.

**Fuel too** (since 2026-11-11, review rvSN4 B1, ADR 0014 Amendment 7):
the fuel a check uses depends only on its declaration and what it reads,
not on what else the run's tier holds (before, it could, through binders
equal up to their names and through terms a check made that matched
other declarations' records, and until review rvRS on 2026-11-12 through
lets equal up to their names), so a taken declaration's fuel, the
snapshot run's, is a final check's, and so is a verdict near the fuel
budget (`tests/cli/cross_snapshot.py` checks nine fixtures, each fresh
and against the others' snapshots, and a pair of fixtures whose lets
differ only in their names; on Mathlib's first million lines
against `Init`'s snapshot all 13,023 declarations used the final check's
fuel). An exhausted verdict is still never taken:

```text
Two: accepted (from snapshot, not re-checked in this run); axioms: none
...
Eq: accepted; axioms: none
Two.swap_swap: accepted (checked in this run, uses results from the snapshot); axioms: none
...
13 declarations: 13 accepted; 6 from the snapshot, 7 checked in this run
...
import: 7 checked in this run; 0 with the name of a declaration of the snapshot, not its content
```

A declaration whose check made names of its own beyond the export (the
auxiliary types `_nested.Array_1` of a nested inductive block) is taken
too since plan step SN5: the snapshot holds those names, written after
the export's, and their lookups are asked again as any other (verdict
version 2; a snapshot of version 1 kept such declarations, and everything
whose lookups reach them, to be checked again). A snapshot refused before
the export is read is reported as above; the export's own failures are
reported as a final run reports them.

Measured (`gforth-fast`, `--jobs 3`, a loaded 10-core machine): all of
`Init` against its own snapshot takes every one of its 59,349
declarations, with every verdict, count and fuel as the fresh check's,
in 49 s against 749 s fresh (most of the 49 s reads the export again:
an exact check always reads it whole). Mathlib's first million lines
against `Init`'s snapshot take 1,108 declarations, 69 s wall against 89 s
fresh but 164 s of CPU against 139 s: loading `Init`'s records and
feeding them cost more than the few checks saved, so a snapshot pays off
for an export that shares much of it.

#### Layered snapshots

*ADR 0020 amendment 1, the owner's decision F5.* With `--snapshot BASE`,
`--save-snapshot LAYER EXPORT` writes a **layer**: only what the run
added to BASE -- the records the export added and the declarations
checked in the run -- numbered on from BASE's, with BASE's identity (its
header's SHA-256) in its header. Further `--snapshot` options load layers
on the first, in order, with or without an export:

```text
leanforth check --snapshot two.lfsnap --save-snapshot dep.lfsnap tests/cli/dependent.ndjson
leanforth check --snapshot two.lfsnap --save-snapshot sib.lfsnap tests/cli/sibling.ndjson
leanforth check --snapshot two.lfsnap --snapshot dep.lfsnap --snapshot sib.lfsnap
```

Base and layer report what the run that wrote the layer reported, and
two layers written on one base load together: a declaration both hold
(here `Eq` and `rfl`) is loaded once when its content and verdicts agree.
With an export, a layer's declaration equal to a loaded one but whose
lookups differ (a nested block the layer's run checked again, its
auxiliary names asked in a tier that held other names) is kept beside it,
and the export's declaration is taken from whichever of the two its
lookups replay (review rvSS, plan task 6.2.5b); loaded alone, it is
loaded once.
The report names each layer loaded, after the snapshot's line (and in
JSON in `snapshot.layers`):

```text
snapshot: two.lfsnap (sha256 d8e13691…), export sha256 5c14b3b4…, verdict version 11, written by LeanForth 990733d3…: 13 results taken from it and its layers, not re-checked in this run
layer: dep.lfsnap (sha256 18805f0a…), export sha256 0a286479…, verdict version 11, on the snapshot above
```

Refused (status 4, nothing listed): a layer written on another base
(`base snapshot of the layer`), a declaration two loaded snapshots hold
with other verdicts, a name two of them declare with other content
(`a name of two snapshots with other content`; any member of an
inductive block counts, a constructor too), as Lean refuses an import
that declares a name twice, and a layer that holds one of its records
twice; a layer given first is refused as `layer`
(status 2). A layer is written on one snapshot only (`--save-snapshot`
with several `--snapshot` options is refused, status 4), and FILE must not
be the snapshot read.

#### Older snapshots (two verdict versions back)

*Plan steps 6.2.5c1-c3 ([SNAPSHOT_COMPATIBILITY.md](../design/SNAPSHOT_COMPATIBILITY.md),
ADR 0020 Amendment 5); the [format], [kernel] and [import] gates are
owed.* A snapshot written under one of the two verdict versions before
this build's loads without a flag. Each change of the verdict version
has a **reach** in `src/kernel/verdict-version.fs`: the declarations it
can possibly affect (all of them, inductive blocks, nested blocks, ...).
LeanForth **carries** a saved result -- verdict, fuel, axioms, lists --
only when the declaration lies outside the reach of every change since
the snapshot's version, its saved outcome is not *full*, *invalid* or
*exhausted*, and every result its lookups reach was carried too or,
checked again in this run, gives the same answers (its verdict, axioms,
warnings, recipe, shape and marks; plan step 6.2.5c4: decided on the
declaration's turn, or with `--jobs` before it is handed to a worker); it
checks everything else again, so every result shown is this build's
(the owner, 2026-11-12: exact verdict and fuel). Before checking, the
text report says how many it will check again and why ("at most" while
some wait for their turn):

```text
carry: a snapshot of verdict version 10, this build's 11: 0 results carried; to check again: 2 (2 inside the reach of verdict version 11's change)
Implies: accepted (checked in this run: inside the reach of verdict version 11's change); axioms: none
...
snapshot: unfold.lfsnap (sha256 05635db8…), export sha256 99b7bfa6…, verdict version 10 (this build: 11), written by LeanForth d26ee82b…: 0 results carried from it, not re-checked in this run
carried: this build's changes since that verdict version cannot affect them
checked again: 2 (2 inside the reach of verdict version 11's change)
```

A carried result reads `accepted (from snapshot of verdict version 10,
carried: this build's changes since cannot affect it; not re-checked in
this run)`; in JSON it is `provenance` `snapshot`, with
`snapshot.verdictVersion` the file's (the report's members for the
carried and checked-again counts come with its next version, a [format]
decision). Today's steps 11, 10 and 9 (and 3-5) reach every declaration, so a
snapshot of version 9 or 10 is checked again whole, as the tests show on
the fixtures in `tests/snapshots/` (every result equal to a fresh
check's); narrower steps carry more. With an export (`check --snapshot
OLD EXPORT`) the same rule decides what the import pass takes.

**Upgrading a snapshot** (plan step 6.2.5c5): `check --snapshot OLD
--save-snapshot NEW`, with no export, writes NEW as a base of this
build's versions over OLD's records and export (no export is read), its
carried results marked as taken from OLD (slot provenance 2), the rest
as checked in this run; NEW then loads as this build's version. On the
fixtures every field the verdict version covers in NEW equals this
build's own snapshot of the export. It is refused with layers (status 4)
and with `--snapshot-stale-ok`. Not yet: layers on an older base or older
layers (plan step 6.2.5c7: refused, `older base with layers` or `older
layer`, status 2, or all stale with `--snapshot-stale-ok`), and a layer
written after an export checked against an older base (`the snapshot was
not written: invalid`, status 4: upgrade the base first). A snapshot
older than the window (`note: this build reads snapshots of verdict
versions 7 to 9`) or newer than this build is refused (status 2). After
a change of how LeanForth reads exports (a step whose reach holds
`reach-reading`; none so far), an older snapshot is refused alone
(`export reading`, status 2): its records are the older build's reading
of the export, so check the export, or check it against the snapshot,
whose import pass reads it again; `--snapshot-stale-ok` shows it stale.
With `--snapshot-stale-ok` nothing is checked: what is not carried at
once, users of results not carried included, is shown stale.

#### Stale snapshots (`--snapshot-stale-ok`)

*A development flag the owner approved (2026-11-11; ADR 0020 amendment
3).* A snapshot written under a verdict version older than the window
above is refused by default. With `--snapshot-stale-ok`
it loads, and every result taken from it is labelled stale, never as
this build's verdict: `from a stale snapshot (an older verdict version),
not this build's verdict` in the text, with `stale:` lines that count
them, and `stale-snapshot` (or `uses-stale-snapshot` for one checked here
but resting on them) in JSON, where `snapshot.stale` gives the count.
Inside the window the flag means "carry, and show the rest stale instead
of checking it": carried results as above, every other one shown with its
saved result, labelled stale (with an export, or layers, every result is
stale, as before). A
snapshot of a newer verdict version than this build's is refused still,
the flag needs `--snapshot`, and it does not go with `--save-snapshot`
(a stale verdict is never written into another snapshot). Use it to look
at an old run's results while a new snapshot is being made; only a final
run supports a claim.

#### The snapshot workflow

1. **Save the base once.** A final run of a library writes its snapshot
   (`check --jobs N --save-snapshot mathlib.lfsnap mathlib.ndjson`; every
   full Mathlib run saves one, owner 2026-11-11). The snapshot is valid
   for every LeanForth build of the same verdict version; the next two
   verdict versions load it and check again what their changes can reach
   ([older snapshots](#older-snapshots-two-verdict-versions-back)), and
   `check --snapshot OLD --save-snapshot NEW` writes it again with the new
   version (an upgrade, without reading the export); later ones need it
   written again from the export (or `--snapshot-stale-ok` for a look in
   the meantime).
2. **Check a dependent library or a slice against it.**
   `check --snapshot mathlib.lfsnap physlib.ndjson` reads the dependent
   export (which holds every Mathlib declaration it uses) on into the
   snapshot's records and checks only what the snapshot cannot vouch for:
   new declarations, edited ones and everything whose lookups reach them.
   A slice of Mathlib itself (an edited file's export) is checked the same
   way.
3. **Keep the dependent result as a layer.** Add `--save-snapshot
   physlib.lfsnap`: the layer holds only what the run added, and
   `--snapshot mathlib.lfsnap --snapshot physlib.lfsnap` loads both; two
   layers on one base load together.
4. **Claims come from final runs only.** A run with `--snapshot` is a
   development and research run; the results it reports, taken or
   checked, are labelled, and fuel and verdicts near the fuel budget are
   not yet guaranteed equal to a final check's (see above).

## Printing a readable proof

`print` checks the export as `check` does (staged and fed to the checker,
so any size: it prints a chosen theorem of Lean's `Init` as well as a
fixture), one declaration at a
time with the checker's [derivation log](../programming/DERIVATION_LOG.md)
on, and prints each declaration right after its check: the verdict with
its label and axioms, the statement, and a short readable proof (the
[proof outline](PROOF_OUTLINE.md)) whose every line names the checker
steps it covers. The formulas and step numbers come from the checker's
log; the English sentences are fixed templates, labelled
`structured-template` at the end:

```console
$ bin/leanforth print tests/reference/composition.ndjson; echo "exit status $?"
Theorem composition
  accepted; axioms: none
  Statement in Lean:        ∀ {A B C : Prop}, (A → B) → (B → C) → A → C
  Statement in math text:   ∀ {A B C : Prop}, (A → B) → (B → C) → A → C
  Statement in mathematics: $\forall \{A\ B\ C : \mathrm{Prop}\},\ (A \to B) \to (B \to C) \to A \to C$
  Statement in LeanForth (as an axiom declaration; the checker did not assume it, running it would):
    axiom composition
      Prop implicit: A
      Prop implicit: B
      Prop implicit: C
      A B -> explicit: f
      B C -> explicit: g
      A C ->
    end composition
  Input:     tests/reference/composition.ndjson line 35
  Checker log: 48 steps, complete. The statement is a proposition: s20 (from s3).

Proof (reconstructed from the proof term).
  1  Let A, B, C be propositions.                  [∀-introduction]                   s21–s23
  2  Assume f : A → B.                             [assumption]                       s26
  3  Assume g : B → C.                             [assumption]                       s29
  4  Assume value : A.                             [assumption]                       s30
  5    Then f value : B,                           [→-elimination ← 2, 4]             s36
         because f turns any proof of A into a proof of B.
  6    Then g (f value) : C,                       [→-elimination ← 3, 5]             s39
         because g turns any proof of B into a proof of C.
  7  Discharging 4, 3, 2 and 1 gives               [→/∀-introduction ← 1, 2, 3, 4, 6] s40–s45
       ∀ {A B C : Prop}, (A → B) → (B → C) → A → C.
  8  This is the statement.                        [definitional equality ← 7]        s46
∎
Rules, formulas and step numbers come from the checker's log; the sentences are
fixed templates (structured-template), not checked reasoning.
Templates: let-props/v0, assume/v0, implies-elim/v0, discharge/v0, statement/v0.

exit status 0
```

The header shows the statement in four forms (plan tasks 8.6.2 and 4.4.3): in
Lean's notation, in mathematics as Unicode text ("math text"), in mathematics
as LaTeX (between `$` and `$`) and in LeanForth words. The first three write
`n + 0 = n`, not `Eq (HAdd.hAdd n (OfNat.ofNat 0)) n`: they follow the
[notation table](TERM_PRINTER.md#notation-the-table-and-the-modes), which hides the
arguments Lean fills in and uses Lean's precedences; `--kernel` prints the
terms as the checker has them instead. The Unicode math text writes `ℕ`, `·`
and `n²`, and is left out of LaTeX outlines. The page [five small proofs](DEMOS.md)
shows the forms side by side. The LeanForth block states the type as the `axiom` of
the same name does, because that is the one form of the words that states
a type with no proof. Printing it assumes nothing, and the verdict printed
above it is the checker's (also for an `Axiom` declaration and for a
rejected one, whose block is printed all the same); running the words would
make an axiom in the authoring program, never in the checker. The words run through
the [authoring words](../programming/LEANFORTH_WORDS.md) to the identical
statement (checked by `tests/present/check_outline.py` for the five pinned
examples; the `Init` example below was not run back). The statement is printed whether or not the declaration was
accepted. A block can be run only after the declarations it mentions: the
constants of an earlier declaration are defined by running that
declaration first (an `import-stub` line stands for one of Lean's).

`--statement FORMS` chooses the forms: `lean`, `text` (math text),
`mathematics` (LaTeX) and `leanforth`, joined by commas (`--statement lean,leanforth`), or `all`
(the default). `--latex` prints the outlines as LaTeX fragments instead
(see [the proof outline](PROOF_OUTLINE.md#latex)), without the math-text
line, which the LaTeX `mathematics` line already shows, even when `text` is
asked for; with `--detail` the step list is always plain text.

NAME is matched against the name as the term printer spells it, components
joined by dots without « »: `a.b` selects a declaration whose name is the
two components `a` and `b` and also the one-component name `«a.b»`, and a
numeric component matches the same digits as a string component. The name
is shown escaped in the output (so a name holding a line end or a
bidirectional control cannot be written as an argument).

### Writing an export as LeanForth text

`print --lf EXPORT` writes every declaration of the export, in file order,
as one LeanForth text on the standard output: each theorem, definition and
axiom with its statement and value (the proof), as the
[authoring words](../programming/LEANFORTH_WORDS.md) read it back to the
identical terms (checked node for node for the pinned examples, for
`Nat.add_zero` and for a slice of `Init`; see [the proof of
`Nat.add_zero` in LeanForth](PROOF_OUTLINE.md#natadd_zero-in-leanforth)).
The text is in the kernel form, so its first line is the word
`kernel-form` (since 2026-11-12, when natural LeanForth became the
default; [two forms](LEANFORTH_SYNTAX.md#two-forms-kernel-form-and-natural-leanforth)),
and `leanforth check --old-text` reads it back as written.
The export is not checked and the text is no evidence of anything: it is
untrusted presentation. `--lf` takes `--no-manifest`, `--fuel` and `--fast`,
not `--detail`, `--name`, `--latex` or `--statement` (exit 4).

What the words cannot write yet is never dropped silently and never written
wrongly. Such a declaration becomes a comment line
`\ not written: NAME (reason)` and, so that later declarations that use the
constant still read back, an `import-stub` of the same name, universe
parameters and, when it prints, type (the stub the authoring words use for a
constant of Lean's library: an assumption, not a proof). Each one is also
listed on the standard error with its reason, followed by the counts.
Such a text is not the export: it reads back only with `--env EXPORT`,
which gives the stubbed constants. So, since 2026-11-18 (review N3), the
standard error then ends with `note: the text is not the export: N
declarations not written; ...` and `print --lf` exits 2 (unsupported),
not 0; it exits 0 only when every declaration was written. A concrete
`Sort` is written as the words of the symbolic `Sort` of the same level,
which read back as that node: equal in meaning, not the same node. The
reasons today (the gaps are follow-ups of plan task 8.6.3):

| Reason | Why |
|---|---|
| an inductive type, constructor, recursor, quotient constant, block header | no inductive declarations in the words yet (ADR 0017, section 14); the stub stands in |
| an opaque constant, an unsafe or partial declaration | the words make safe, regular definitions only |
| more than 8 universe parameters | `lf-decl-universe-capacity` |
| a name, literal or term form the words cannot write | a numeric part in the name of a declaration (Lean's `_private.Init.Prelude.0.x`), a part with a dot, a literal beyond one cell, a string literal (no authoring word for one yet, a follow-up of plan task 5.2.3), a name the text rule bans |
| a term the input does not hold | `let` and metadata, which the checker's input does not store yet (the checker says unsupported) |
| the printer ran out of fuel or room | try a larger `--fuel` |

A declaration that uses a constant with neither text nor stub (a private
name) is itself listed as not written. A constant that no declaration of the
export defines (an invalid export) gets no stub: reading the text back
reports it. A definition's reducibility hint and safety are not in the text
(the words make a regular, safe, unprotected definition).

A limit still to lift: the LeanForth block takes at most 8 universe
parameters (print-forth's `lf-decl-universe-capacity`); a declaration with
more prints "(not complete: unsupported)" instead of the block.

`--name NAME` prints only the declaration named NAME (the declarations
before it are checked too, since it may use them; the ones after it are
not); `--detail` prints every step of the log instead of the outline.
No outline is ever printed for a declaration that was not accepted, nor
from a log that ran out of room; the printer says why, and the exit status
says what happened:

```console
$ bin/leanforth print --no-manifest tests/core/check-declaration-cases/composition-wrong-argument.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
Theorem composition
  rejected
  Diagnostic: rejected: argument type mismatch (D1-D5) (0, 0)
  Statement in Lean:        ∀ {A B C : Prop}, (A → B) → (B → C) → A → C
  Statement in math text:   ∀ {A B C : Prop}, (A → B) → (B → C) → A → C
  Statement in mathematics: $\forall \{A\ B\ C : \mathrm{Prop}\},\ (A \to B) \to (B \to C) \to A \to C$
  Statement in LeanForth (as an axiom declaration; the checker did not assume it, running it would):
    axiom composition
      Prop implicit: A
      Prop implicit: B
      Prop implicit: C
      A B -> explicit: f
      B C -> explicit: g
      A C ->
    end composition
  Input:     tests/core/check-declaration-cases/composition-wrong-argument.ndjson line 35
  Checker log: 42 steps, complete. The statement is a proposition: s20 (from s3).

No proof outline: the declaration was not accepted.

exit status 1
$ bin/leanforth print --name fixtureUse tests/reference/constant-fixture.ndjson | head -3
Theorem fixtureUse
  accepted; axioms: none
  Statement in Lean:        ∀ {P : Prop}, P → P
$ bin/leanforth print --name noSuch tests/reference/constant-fixture.ndjson; echo "exit status $?"
error: no declaration named noSuch
exit status 4
```

A statement that ends with `?` could not be printed to its end: what stands
before the `?` is only its first part, not what was checked. `print` does this
where a statement has a `let` (plan 9.4.9zzzzh); the verdict does not depend
on it.

Exit status of `print`: the status `check` gives, from the
[verdicts](#exit-status) of the declarations printed — 0 when every one is
accepted, whether or not its outline could be printed (an accepted
declaration whose log ran out of room says `No proof outline: the
declaration is accepted, but the checker's log was truncated at step N
(...)`; no status is free to tell that apart, so the text does) — 4 for a
name no declaration has, and 5 when the run stopped (a check threw,
publishing failed, or the printer itself threw; the log is switched off
and the checked environment freed all the same). The outline is
untrusted presentation: the verdict comes from the checked environment,
as `check`'s does, and nothing `print` writes can make a declaration
accepted.

Two things can differ from `check`. A diagnostic's two numbers that are
identities or serials (codes 8, 21, 25 and 27) can differ for a later
declaration, because printing an outline builds and discards scratch
terms between checks and so advances the serials; the verdicts do not
change. And with `--no-manifest` the export is read twice (once to check,
once for binder names), so if the file changes in between, binder names
(only names) can come from the newer bytes; with the manifest checked,
both reads check it.

## Exit status

| Status | Meaning | Comes from |
| --- | --- | --- |
| 0 | Every declaration accepted or skipped (or, for the other commands, done); NOT PROVED ones too, as Lean, unless status 6 is for them | every verdict *ok* or *skipped* |
| 1 | Something rejected: Lean's kernel rejects it too | *rejected* |
| 2 | Unsupported or unknown: LeanForth cannot decide it yet | *unsupported*, *unknown* |
| 3 | A resource limit: out of fuel or out of room, also a Forth stack, the dictionary or the heap running out inside a LeanForth text's run (error 300) | *exhausted*, *full* |
| 4 | Malformed input: a broken export, a missing or wrong manifest, a file that cannot be opened or created, or a malformed command line | *invalid* |
| 5 | An internal fault: a Forth exception (also inside a LeanForth text's run, error 41: never "invalid text"), a check that threw, a failed publication, or Gforth ending in an unexpected way; also no Gforth 1.0.2: none found, or Gforth 1.0.0, which is no longer supported, or Gforth 0.7.3 for `elab`, `warm`, `build` and `convert`, which it cannot run (the message says how to install 1.0.2) | — |
| 6 | With `--strict-axioms`, with `--final`, and always for a LeanForth text with `check` (of either reader): every declaration accepted, but some NOT PROVED (they depend on an axiom); for a text only its own declarations count, those of its library with `--strict-axioms` and the older reader alone; or with `elab --trust-imports`: accepted on trust | *ok* with an axiom |
| 7 | Only with `--compare` (`elab`, and `check FILE.lf`): accepted, but the constants are not all those of Lean's module file | — |

### Files written are never files read

Before anything runs, a command that writes a file — `check --record
RECORD`, `--save-snapshot FILE`, `--steps STEPS` (not `-`), `reexport
EXPORT COPY` — refuses one that is a file it reads (the export or
`FILE.lf`, `--env`, `--elab-data`, every `--snapshot`, and the manifest
read beside the export and beside `--env`, `EXPORT.manifest.json`, even
under `--no-manifest`) or another file it writes, with status 4 and
`error: STEPS must not be FILE.lf` or `error: RECORD must not be EXPORT's
manifest` (the names as in the usage; review B1, B2 and F1 of
2026-11-18). The files a command writes, all of them: `check` writes
RECORD (`--record`), FILE and `FILE.partial` (`--save-snapshot`: the
snapshot goes to `FILE.partial` first and is renamed to FILE when
complete, the partial deleted on failure; a file that is there under
that name already stays, and `FILE.1.partial`, `FILE.2.partial` ... is
taken) and STEPS (`--steps`, not
`-`); `reexport` writes COPY. `FILE.partial` is checked like the rest:
`check --save-snapshot y y.partial` is refused with `error: FILE.partial
must not be EXPORT` (review R2). Two names are one file
when they are the same text or the same file by device and inode, so a
relative name (`./x`, `../d/x`) or a symbolic link to the file is refused
too; options before the file name, such as `--jobs N`, change nothing.
`bin/leanforth` finds the names of one file (`test -ef`) and passes them
on by position; which option takes a value is known only to the Forth
side's option table.

When the declarations end differently, the most severe status wins, in
the order 5, 4, 1, 3, 2, 6, 7, 0: an internal fault or a malformed export puts
every verdict in doubt; a rejection is Lean's definite "no"; a limit or a
missing feature leaves a declaration undecided; a NOT PROVED declaration
is Lean's "yes" resting on an axiom. By the owner's decision of
2026-11-04 ([owner decisions](../project/OWNER_DECISIONS.md), "0 like
Lean, flag for 6"), a NOT PROVED declaration keeps Lean's status — 0
when everything is accepted — and is marked on its line, in the summary,
in a note and in the JSON report; `--strict-axioms` gives such a run
status 6, so that a script can refuse anything resting on an axiom. Here
`composition` is declared as an axiom, so it rests on itself; then
examples of other statuses, the first a proof that is the string literal
`"3"`, which Lean's kernel rejects too (the file declares no `String`):

```console
$ bin/leanforth check --no-manifest --strict-axioms tests/core/check-declaration-cases/composition-postulate.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
composition: accepted; axioms: unlisted; NOT PROVED: depends on composition
1 declaration: 1 accepted
accepted: 1; axioms: 1 NOT PROVED (they depend on an axiom)
exit status 6
$ bin/leanforth check --no-manifest tests/core/check-declaration-cases/composition-literal.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
composition: rejected
  rejected: unknown constant; diagnostic 50 at environment lf-env-lookup: 13 0
1 declaration: 1 rejected
exit status 1
$ bin/leanforth check --fuel 30 tests/reference/composition.ndjson; echo "exit status $?"
composition: exhausted
  fuel exhausted; diagnostic 1 at mixed-infer lf-mixed-infer: 0 0
1 declaration: 1 exhausted
note: a check ran out of fuel (30 steps each); --fuel N gives each more
exit status 3
$ bin/leanforth check --no-manifest tests/core/check-declaration-cases/composition-loose.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
composition: invalid
  invalid input: out of scope; diagnostic 23 at constant-term-scope lf-constant-term-scope: 7 6
1 declaration: 1 invalid
exit status 4
$ bin/leanforth check --fule 30 tests/reference/composition.ndjson; echo "exit status $?"
error: an unknown option: --fule
try: leanforth help
exit status 4
$ GFORTH=false bin/leanforth check tests/reference/composition.ndjson; echo "exit status $?"
leanforth: internal fault: Gforth ended with status 1
exit status 5
```

The Forth entry point leaves Gforth with status 100 plus the code, and
`bin/leanforth` turns that back into the code. Any other status — Gforth
failing on its own, as `false` does above, or a crash — is an internal
fault, never a verdict. A Forth exception inside the tool is caught and
reported the same way (`internal fault: a Forth exception (THROW n)`);
`make test` injects one while an export is fed to the checker and one
inside a check, and checks that the stage is freed either way.

A check that throws *spends* its checker context for good
([ADR 0012](../adr/0012-checked-environment.md), G-P6): the run stops,
its declaration is *invalid* (diagnostic 29) and the ones after it are
`not checked (not reached: the run stopped)` (verdict *not checked*,
never to be read as *skipped*), and every later check in that context also ends *invalid*
with diagnostic 29. `bin/leanforth` runs one command per process, so this
matters only in a Forth session, which runs its next command in a new
context (`context-new`, `context-use`). It fails closed: nothing is ever
accepted in a spent context.

## Small exports: `check --record` and `replay`

Run records 0.3 hold at most 32 declarations, so these two commands
keep the first path: the export read straight into the checker's stores
at their default sizes, 64 names, 64 levels and 64 term nodes — the
export's own and each check's working terms together — and 32
declarations, with inductive types refused while reading. The fixtures
fit. `tests/cli/chain.lean` chains twelve implications (Lean accepts it,
without axioms); its export has 81 expression records, so `check` accepts
it and `check --record` does not hold it:

```console
$ bin/leanforth check tests/cli/chain.ndjson; echo "exit status $?"
chain: accepted; axioms: none
1 declaration: 1 accepted
accepted: 1; axioms: none
exit status 0
$ bin/leanforth check --record /dev/null tests/cli/chain.ndjson; echo "exit status $?"
error: full: too many expression nodes or constant references for the check's stores (line 97)
note: check --record and replay hold at most 64 names, 64 levels,
note: 64 term nodes and 32 declarations per export; check without --record holds any size
exit status 3
$ bin/leanforth check --no-manifest --record /dev/null tests/core/reexport/kinds.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
error: unsupported: an inductive type (not supported yet) (line 51)
exit status 2
```

Nothing is checked then: the export did not fit, so no verdict is given.
`count` and `reexport` have no such limit; they read all of Mathlib.
`capabilities` lists every limit and every unsupported feature, each with
the plan task that lifts it:

```console
$ bin/leanforth capabilities
leanforth 0.1.0-dev: what this build can do
supported:
  check: Lean 4.35.0 exports (lean4export 3.1.0 NDJSON) of any size, such as
    all of Lean's Init, staged and fed in Forth; the manifest checked unless
    --no-manifest; a summary, --resources (time, memory, fuel), --json;
    gforth-fast, or Gforth's checking engine with --checked; --jobs N checks
    with N workers (threads on Gforth 1.0), the same output as one
  check: Lean's kernel rules as built so far: definitions, theorems, opaque
    declarations and axioms (an axiom outside Lean's standard three is NOT
    PROVED, as Lean's exit status 0); fun, forall, application, let,
    number and string literals, projections, unfolding of definitions;
    proof irrelevance and eta; quotients; inductive types, recursive,
    indexed and mutual ones, with their recursors; unsafe and partial
    declarations skipped, as Lean's replay skips them (5.2.7); several of
    these are merged but their review gates are open
    (docs/project/PROJECT_PROGRESS.md)
  check FILE.lf: a LeanForth text as the final run of elab; it needs the
    seeds and Lean's module files (docs/user/LF_TEXT.md)
  check --old-text FILE.lf, or with --env EXPORT or --snapshot FILE: an older
    text (kernel-form): its declarations built by LeanForth's words and
    checked as an export's, one at a time (--jobs does not apply yet); not
    with --json, --record or --save-snapshot
  elab: a Lean file elaborated by Lean 4.35.0's own front end, compiled to
    Forth, each declaration checked by this checker's rules with the imported
    constants it rests on; needs the seeds and Lean's module files
    (docs/user/ELAB.md)
  warm: the same for one attempt after the other, the imports loaded once
    (docs/user/WARM.md)
  build: Lean's module files made from the sources of a library alone, each
    constant checked before a file is written (docs/user/BUILD.md)
  seeds: the files with Lean's code from which LeanForth starts, made anew
    from the module files that come with Lean (docs/user/BUILD.md)
  check --record, replay: run records 0.3 and their replay (plan task 2.2.5)
  print: a readable proof outline of each accepted declaration, from the
    checker's derivation log (plan tasks 2.4.1, 2.4.4; untrusted presentation)
  count, reexport: exports of any size, up to all of Mathlib
  verify: one Forth word against its contract (plan 8.4.1, V1): pinned Lean
    writes the proofs, this checker re-checks them, a receipt records it;
    needs Python 3 and the pinned Lean 4.35.0 (owner, 2026-11-13: V1 only)
Mathlib: this build makes no claim; the dated runs on all of Mathlib and
  their builds are in docs/project/PROJECT_PROGRESS.md
not yet supported (check answers unsupported or unknown, exit 2):
  a block with both safe and unsafe members (5.2.7 part b),
  metadata (mdata) in a term (4.1.3);
  recursor reductions on a variable (a follow-up of 5.2.2),
  so a correct proof can still end unknown;
  check --record and replay (the old reader) refuse inductive types, and
  answer unsupported for let, literals, projections and metadata;
limits (check answers full or exhausted, exit 3):
  check: stores, walks and lists that grow with the export (memory), any
    depth and number of dependencies or constructors (plan task 6.2.0);
    each check's scratch above the input grows, up to 2147483647
    term nodes, levels and constant references each (plan task 6.2.2)
  check --record, replay: 64 names, 64 levels, 64 term nodes,
    32 declarations per export
  universe parameters per declaration and universe arguments per constant:
    no fixed limit (memory)
  fuel 100000000 steps per declaration (--fuel N, at most 9007199254740991)
  memory per check: none but the heap's (--memory-per-check MB)
planned, not built: program, serve and --record on any size,
  every axiom name of each accepted declaration, as #print axioms
    (plan task 5.3.2; today: the allowlist's names and NOT PROVED's)
```

## Manifests

Lean's export carries no checksum, so a file cut off between two lines
would read as a shorter, valid library. LeanForth's export step,
`scripts/export.sh OUT.ndjson MODULE... [-- DECLARATION...]`, therefore
writes `OUT.ndjson.manifest.json` beside each export: its SHA-256, its
line and byte counts, its record counts and the Lean version
([manifests](../development/NDJSON_READER.md#manifests)). `check`,
`count` and `reexport` compare the export with it while reading, by
default, and refuse a missing or different manifest as malformed input.
`check` reads the export once, while it stages it, and compares what it
read with the manifest at the end, before anything is checked; a change
anywhere in the file, a line cut off or a line added is refused as invalid
(`make test` checks each). `check --record`, `replay` and `print` read the
export in two passes (names first, then terms and declarations) and
compare each with the manifest. With the manifest or without it
(`--no-manifest`), the two passes must also have read the same bytes,
else the export is refused as invalid with "the export changed between
the two passes" (line 0), so a file replaced while they read it cannot
pair the names of one file with the terms of another:

```console
$ bin/leanforth check tests/core/check-declaration-cases/composition-loose.ndjson; echo "exit status $?"
error: invalid: manifest missing, unreadable or too large (line 0)
note: the export is checked against EXPORT.manifest.json, which scripts/export.sh writes;
note: --no-manifest skips that check
exit status 4
```

## Run records and replay

`check --record RECORD` also writes the *run record* of the check
([run records](../programming/RUN_RECORDS.md), format 0.2, plan task
2.2.5): which file was checked (its SHA-256, size, lines, whether its
manifest matched, and whether the check enforced it: true by default,
false with `--no-manifest`), which Lean and exporter wrote it, which LeanForth
commit and Forth system checked it (the commit `bin/leanforth` finds with
git, or null), with which fuel and limits, and each declaration's verdict,
read from its published slot. The printed verdicts and the exit status are
those of the check alone; a record that cannot be written is reported and
the status is then at least 4. A record holds at most 32 declarations, so
`check --record` reads the export into the checker's default sizes
([above](#small-exports-check---record-and-replay)); what a later record
version for exports of any size would need is written down in
[run records](../programming/RUN_RECORDS.md#records-of-any-size-a-proposal-not-built),
and needs the owner's [format] gate. A record costs reads: with
`--record` (and in `replay`) the export is read before the check for its
SHA-256, its metadata and its manifest, and once more after the check to
see that it did not change, besides the checker's own two passes.
Without `--record`, `check` reads the export once, as the importer stage
needs it, so a plain check of a large export pays nothing for records
(`tests/cli/leanforth.fs` checks that no record read happens then).
`replay EXPORT RECORD` checks the export again as `check --record` does
and compares the new record with RECORD, field by field; its output is
the replay report, one JSON line:

```console
$ bin/leanforth check --no-manifest --record /dev/null tests/core/check-declaration-cases/composition-wrong-argument.ndjson; echo "exit status $?"
note: the export's manifest is not checked (--no-manifest)
composition: rejected
  rejected: argument type mismatch (D1-D5); diagnostic 59 at mixed-infer lf-mixed-infer: 0 0
1 declaration: 1 rejected
exit status 1
$ bin/leanforth replay tests/reference/composition.ndjson tests/cli/no-such-record.json; echo "exit status $?"
{"schema":"leanforth-replay-report","schemaVersion":"0.1","result":"refused","findings":[{"code":"unreadable","path":"$"}],"findingsTotal":1}
exit status 4
```

Replay exits 0 when the record is confirmed (`"result":"confirmed"`), 1
when anything differs (each difference a finding with its code and JSON
path, such as `accepted-not-established` for a record that claims
*accepted* where the new run did not accept), and 4 when the record cannot
be compared or the export cannot be checked again. A record names the
commit, so after a new commit replay finds `tool-differs`. Give replay the
same `--fuel` and `--no-manifest` as the check; `make run-record` writes
records without the manifest check, so replay those with `--no-manifest`.

## What a verdict does and does not tell you

- *accepted* is printed only by the checker's own report of a
  declaration's published slot, and status 0 only when every slot says
  *accepted*. Reading the file, the command line and the printing are
  untrusted; they could hand the checker a wrong claim or misreport a
  failure, never make a declaration accepted. The checked statement is not
  yet printed for you to compare with your source (plan task 2.4.4).
- *rejected* means Lean's kernel rejects the declaration too, by one of
  the rules of [ADR 0011](../adr/0011-definite-rejection.md); *unknown*
  and *unsupported* mean LeanForth cannot decide it yet, not that it is
  wrong. Where Lean accepts such a declaration, that is a gap the plan
  closes (the plan tasks are in `capabilities`), never a difference
  LeanForth keeps.
- A declaration that uses one that was not accepted is never accepted:
  it ends *unknown* or *unsupported*.
- An accepted declaration that depends on an axiom outside `propext`,
  `Classical.choice` and `Quot.sound` with Lean's statements is marked
  NOT PROVED ([axioms](#what-check-prints)).
- The resource report and the JSON report are untrusted output, like the
  text; fuel, time and memory never change a verdict.

## Gforth

`bin/leanforth` runs the Gforth named by the `GFORTH` environment
variable; otherwise the pinned one in `.tools/gforth` of its checkout
(`scripts/install-gforth.sh`), otherwise `gforth` on the `PATH`. `count`
and `reexport` prefer `gforth-fast`, about 3.3 times faster on large
exports; `check`, `replay` and `print` use `gforth-fast` too, and `--checked` runs
them on Gforth's checking engine, whose stack and memory checks turn a
fault in the checker into an internal fault where it happens
([the engine](#the-engine)). Standard input is closed.
`bin/leanforth version` adds the checkout's git commit to the versions:

```console
$ bin/leanforth version | sed -n '1p;3p'
leanforth 0.1.0-dev
reads: lean4export 3.1.0, format 3.1.0, Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc)
```

## Not built yet

`program` (a program receipt), `serve` (the JSON-RPC interface for AI
tools, plan section 3.5), receipts that carry each theorem's statement
(task 3.4.3 beyond the check report), `--record` on exports of any size,
the names of the axioms each accepted declaration uses (task 5.3.2), the
resource report in run records and in `print` (task 6.5.2), and Markdown
and JSON forms of `print`'s outline (task 2.4.4).

## Tests

`make test-cli` runs `tests/cli/leanforth.fs` (the Forth side: every
outcome's code, the order of severity, NOT PROVED with Lean's status and
with `--strict-axioms`, the record hook, the
fuel each check used, the stage freed and the stores' sizes given back
after every check, two injected internal faults, `print`'s codes, and a
THROW at each of `print`'s store allocations, after which the log is off
and no environment is left) and `tests/cli/test_leanforth.py` (the tool
itself: every exit status with its exact output, from other folders,
tampered and cut exports, every JSON report against its schema and
against the text, the resource report, exact fuel, against the counter and
the re-exporter, with a broken Gforth, the same text and reports on both
engines (`--fast`), and `print`'s outlines against the outline printer's
golden file). `make reference-cli`, part of `make
check`, has pinned Lean accept `tests/cli/chain.lean`, `unfold.lean` and
`inductive.lean` and has `scripts/export.sh` reproduce their committed
exports and manifests byte for byte. The examples on this page run in
`make test` and `make check`.

## See also

- [First check](FIRST_CHECK.md): the same check from the inside, step by
  step.
- [For AI tools](AI_TOOLS.md): the command line among the other
  interfaces, and the rules for reporting its results.
- [Diagnostics](../programming/DIAGNOSTICS.md): every reason code.
