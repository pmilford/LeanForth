# Elaboration data: Lean's attributes for LeanForth's front end

Plan rows FE1d, FE1e1 and slice S2 ([plan](../project/PLAN_DRAFT.md#phase-8-front-end-fe1fe12-2026-11-12-replaces-831-and-832);
[ADR 0021](../adr/0021-front-end.md) D10; [front-end design](../design/FRONT_END.md#49-elaboration-data);
[FE1e design](../design/FE1E_APPLICATIONS.md#31-elaboration-data-format-2) §3.1;
[S2 design](../design/S2_INTERFACE.md#3-the-smart-unfolding-records-and-their-markers) §3).
Status (2026-11-13), in the stages of
[DONE_CHECKER.md](../development/DONE_CHECKER.md#stages):

- Format 1 (FE1d) was **integrated**: the implementer ran
  `check --snapshot INIT.lfsnap --elab-data init.elab.ndjson tests/author/19-add-zero.lf`
  on a snapshot of all of `Init`. The data was read whole, in 13.7 s and
  0.6 GB in all; the slice's data was refused there as another export's.
  The done checker has not run it.
- Format 2 (FE1e1) was **tested alone**; it is now refused, as format 1
  is (a format-2 file says `"sunfold":0`, which would read as "no
  definition has a smart-unfolding body").
- Format 3 (S2 merge A, branch `s2-unfold`) is **tested alone**: format 2
  plus every smart-unfolding body (`sunfold`) and the `match_pattern`
  tag. The exporter, the reader and `leanforth check --elab-data` write,
  read and check it; Meta's whnf (`lf-menv-smart?`) answers from it. The
  sections below are format 3's.
- Format 3.1 (slice MF1 of [MATHLIB_FRONT.md](../design/MATHLIB_FRONT.md),
  2026-11-18, the owner's [format] approval of that day) is format 3 with
  [inert nodes](#format-31-inert-metadata); the same reader also takes a
  default instance named twice and, from the exporter, an anonymous
  binder, so that the data of all of Mathlib is written and read whole.
  Works end to end on all of Mathlib (run by the implementer on
  2026-11-18, under [Format 3.1](#format-31-inert-metadata)); the done
  checker has not run it.
- Format 3.2 (plan FE1c-bk, 2026-11-18, the owner's [import]/[format]
  approval of that day; branch `data-bk`) is format 3.1 with
  [Lean's own binder kinds](#format-32-binder-kinds) of the declarations
  whose export gives others: **written** (the exporter, the reader and the
  front end's use, tested; three `Init` statements elaborated node for
  node as pinned Lean's); no review or done check yet.
- `leanforth check` reads the data, and the verdict of a LeanForth text
  uses it: the elaborator and the tactics read the instances,
  reducibility, eliminators and matchers; `by-simp-only[ ]` reads the
  congruence lemmas and defeq tags (format 4) and the realized
  congruence theorems (format 4.1).

## What it is and why

A Lean export (lean4export, [NDJSON_READER.md](../development/NDJSON_READER.md))
holds the declarations of a library: their types and values, which is all
the kernel needs. Lean's *elaborator*, which turns what a user writes into
those terms, needs more:

- which declarations are **instances** of which **classes**, with what
  priority, and in which order Lean's instance search tries them (so that
  `0 + n` finds `Nat`'s addition exactly as Lean does);
- which instances are **default instances** (so that the numeral `0` is a
  `Nat` when nothing else says so);
- how readily each declaration unfolds (its **reducibility**);
- which **eliminator** the `induction` and `cases` tactics use for a type
  (`Nat.recAux` rather than `Nat.rec`);
- which definitions are **matchers**, **auxiliary recursors** or
  **projection functions**, which Lean's own weak-head normal form
  (Meta's whnf) unfolds in special ways.

Lean keeps these as attributes and environment extensions in its
`.olean` files, not in the export.

The elaboration data is a second file, written beside the export. A
small Lean program writes it, run with pinned Lean when the library is
exported (the owner approved it as a development tool on 2026-11-12,
"Front-end syntax", answer 8). LeanForth reads it and checks it against
the export. A user who only checks LeanForth text needs no Lean.

The same fact in three forms:

- In mathematics: *addition on ℕ is a binary operation*.
- In Lean: `instance instAddNat : Add Nat := ⟨Nat.add⟩`, so that
  `#synth Add Nat` answers `instAddNat`.
- In the elaboration data, the line

```json
{"instance":{"class":["Add"],"keys":[{"arity":1,"const":["Add"]},{"arity":0,"const":["Nat"]}],"name":["instAddNat"],"priority":1000,"rank":17,"synth_order":[]}}
```

The line says three things:

- `instAddNat` is an `Add` instance of priority 1000.
- Lean's instance tree files it under the path `Add Nat`.
- It is the 18th value (rank 17) of the tree under `Add`.

Once FE1e is built, the LeanForth text `0 n +` finds it the way Lean's
`0 + n` does.

**Trust.** The data is untrusted and never reaches the kernel: nothing in
it can make a declaration accepted, since every term the front end builds
is checked by the kernel ([ADR 0021](../adr/0021-front-end.md) D1). It can
change what a statement *means* (a wrong instance would make `+` mean
something else). What LeanForth checks and what it takes on trust:

- **Checked against the export, when it is read:**
  - the file's form: every line, member, key and number, and the records
    of each kind and their SHA-256 as the header states them;
  - that the header names the library's export by its SHA-256;
  - that every name is exactly one declaration of the library, of the
    right *kind*:
    - a class is an inductive type;
    - an instance, eliminator, tagged declaration or projection function
      is not one;
    - a matcher is a definition;
    - a projection's constructor is a constructor;
    - a projection key names an inductive type (in a left-out instance,
      a constant or structure the library lacks is kept as a foreign
      key instead);
  - that no declaration is named twice;
  - that an instance's or default instance's class has a class record;
  - that an instance's keys make one term, as Lean's paths do;
  - that the ranks under each root key of Lean's instance tree run 0, 1,
    2, ... without a gap or a repeat, so that every value of the tree is
    an instance or an instance left out;
  - that a left-out instance the export is said to lack is no declaration
    of the library;
  - that a matcher's and a projection's numbers fit the declaration's
    type: a matcher's type has exactly as many leading Pi binders as its
    arity, a projection's at least its parameters and the structure; an
    elimination universe is among the universe parameters, the field among
    the constructor's;
  - that a class's out-parameters are among its parameters and its
    out-levels among its universe parameters.
- **Taken on trust from pinned Lean:** everything the export cannot
  confirm by names, kinds and types alone. These are pinned Lean's
  output, bound to the export only by its SHA-256, which is not a key:
  anyone can write a file with the right hash and other values.
  - that an instance belongs to the class its record names and has those
    keys (Lean computes both from the instance's type), until the first
    instance problem checks them (below; an instance whose check cannot
    finish stays on trust, unverified);
  - the ranks themselves (the order of Lean's tree depends on 64-bit name
    hashes and on import order, which the export does not hold);
  - priorities and synthesis orders;
  - which default instance a class has, and its rank (its class is
    checked at the first instance problem, below);
  - which of a class's parameters are out-parameters (within range, as
    above); the synthesis orders' positions (they count the binders
    after unfolding, which the reader does not do: FE1e3 does);
  - reducibility statuses and tags;
  - the matchers' alternatives and discriminant names;
  - whether a projection's structure is a class;
  - which eliminator Lean's `induction` and `cases` use.
- **Checked at the first instance problem** (FE1e3, branch `s1-synth`,
  tested alone; [FE1e design](../design/FE1E_APPLICATIONS.md#4-the-instance-class-check-fe1d-review-m1) §4):
  each instance's root key is its recorded class's constant (error
  115) and its class is its type's conclusion's (error 112); each
  default instance's type ends in its recorded class (error 116); each
  instance's keys, recomputed by FE1e2's `mkPath`, equal the record's
  when its root is first queried (error 113). A difference refuses the
  data at that query and every later one. A record whose check cannot
  finish is unverified: kept on trust, and a search that tries it
  answers unsupported (S1 note §9).
- **Still to come:**
  - Plan row FE1e3b recomputes each class's out-parameters.
  - For the rest, the guard is that every statement is printed back in
    three forms and compared with Lean's ([parser] gate).

## Making it: `scripts/export-elab.sh`

```text
$ scripts/export.sh init.ndjson Init                     # the export and its manifest
$ scripts/export-elab.sh init.elab.ndjson init.ndjson Init
init.elab.ndjson: 290 class, 2938 instance, 31 instance_left_out, 34 default_instance, 7609 reducibility, 6 eliminator, 3813 tag, 2553 matcher, 975 projection, 387 sunfold; left out (not declarations of the export): 0 class, 0 instance, 0 default_instance, 114 reducibility, 0 eliminator, 45 tag, 78 matcher, 12 projection, 2 sunfold; 25 sunfold bodies naming what the export lacks
```

The example above is shown, not run by `make check-doc-examples`, because
it needs pinned Lean; `make reference-elab-data` runs it. The console
examples further down are run.

`scripts/export-elab.sh OUTPUT EXPORT MODULE...` works in three steps:

1. It checks the Lean version and revision as `scripts/export.sh` does.
2. It runs `scripts/export_elab.lean` (`lean --run`) on the modules.
3. It runs `scripts/export_elab.py`, which does the following:

- It keeps the records whose every name is a declaration of EXPORT, so
  that a slice of a library (`scripts/export.sh OUT Init -- NAMES`) gets
  the data of its own declarations. For a whole module, the records left
  out are those of declarations leanexport does not write: internal names
  (a part starting with `_`, such as private declarations) and unsafe
  ones, unless an exported declaration uses them (249 for `Init`).
- It keeps Lean's instance tree whole under every root key the export can
  reach. A value of the tree whose declaration the export lacks, or which
  Lean has erased, becomes an `instance_left_out` record with its keys,
  rank, priority and the reason. A root key whose own names the export
  lacks is left out with all its values: no query of the export can
  reach it.
- It refuses, with exit status 1 and nothing written:
  - a record whose names are all there but of the wrong kind, or an
    instance of the export whose class or keys name what the export
    lacks: the export and the modules do not belong together;
  - anything not as the Lean program writes it, such as a key that is not
    one of Lean's, keys that are not one term, or ranks under a root that
    are not 0, 1, 2, ...;
  - another Lean;
  - an export whose SHA-256 differs from its manifest's.
- It keeps a smart-unfolding body when its definition is in the export,
  whatever the body names, and counts the bodies that name a constant the
  export lacks (25 of `Init`'s 387 kept: each names a `f._proof_N` lemma
  that lean4export does not write); LeanForth answers *unsupported* where
  it would use one (S2 merge B).
- It sorts the records and writes the header, so the same input always
  gives the same bytes.

Measured on 2026-11-12 (development machine), `Init` takes about 12 s:
about 6 s for Lean and 6 s for reading the 346 MB export; the file is
2.6 MB. The init slice of the tests (`tests/author/init-slice.ndjson`, 59
declarations) gives `tests/front/init-slice.elab.ndjson`:

- 3 classes (`Add`, `HAdd` with out-parameter 2, `OfNat`);
- 3 instances (`instAddNat`, `instHAdd`, `instOfNatNat`);
- 54 instances left out: the rest of `Add`'s, `HAdd`'s and `OfNat`'s
  trees, such as `Zero.toOfNat0`;
- 2 default instances (`instHAdd` for `HAdd`, priority 1000;
  `instOfNatNat` for `OfNat`, priority 100);
- 18 reducibility statuses;
- 10 tags (of `Nat.casesOn`, `Nat.brecOn`, `Nat.below`, and
  `match_pattern` of `Add.add`, `HAdd.hAdd`, `Nat.add`, `Unit.unit`, `rfl`);
- 4 matchers (`Nat.add.match_1` and three private ones);
- 3 projection functions (`Add.add`, `HAdd.hAdd`, `OfNat.ofNat`);
- 1 smart-unfolding body (`Nat.add`'s);
- no eliminator (`Nat.recAux` is not in the slice).

What the Lean program reads, after `importModules` with the extensions
loaded (global entries only: nothing scoped is active after an import):

| Record | Lean 4.35.0 source | Count in `Init` |
| --- | --- | --- |
| `class` | `classExtension` (Class.lean:14): the classes and the positions of their out-parameters and out-level parameters | 290 |
| `instance`, `instance_left_out` | `Meta.instanceExtension`'s discrimination tree (Instances.lean:95), walked depth first per root key, children and values in their stored order: each value's name, class (as `Meta.addInstance` finds it: `forallTelescopeReducing`, `isClass?`), priority, `synthOrder`, keys (`InstanceEntry.keys`) and rank; the program stops if the tree and Lean's table of instance names disagree | 2,969 (0 erased) |
| `default_instance` | `Meta.defaultInstanceExtension`: class, instance, priority, and the rank in `getDefaultInstances` (most recent first) | 34 |
| `reducibility` | every constant whose `getReducibilityStatusCore` is not `semireducible`: `reducible`, `irreducible`, `implicit_reducible` or `instance_reducible` (Lean 4.35.0's five statuses) | 7,723 (4,491 reducible, 2,782 instance_reducible, 343 implicit_reducible, 107 irreducible) |
| `eliminator` | `Meta.customEliminatorExt`: `@[induction_eliminator]` and `@[cases_eliminator]`, keyed as Lean keys them by the head constants of the explicit targets' types | 6 (`Nat.recAux`, `Nat.casesAuxOn`, `BitVec.cons_induction`, `Decidable.falseTrueCases` twice, `Std.PlausibleIterStep.casesOn`) |
| `tag` | per constant: the tag attributes `elab_as_elim` and `elab_without_expected_type` (Elab/App.lean:28, 1123); `aux_recursor` (`isAuxRecursor`, AuxRecursor.lean:31, which also holds for `Eq.ndrec` and `Eq.ndrecOn`); `no_confusion` (`isNoConfusion`); `cases_on`, `rec_on`, `brec_on` (`isCasesOnRecursor` and its siblings: an auxiliary recursor named `casesOn`, `recOn`, `brecOn`); `match_pattern` (`hasMatchPatternAttribute`, Meta/Match/MatchPatternAttr.lean:41) | 3,858 (1,496 aux_recursor, 886 no_confusion, 604 cases_on, 584 rec_on, 244 elab_as_elim, 23 match_pattern, 21 brec_on) |
| `matcher` | per constant, `Meta.getMatcherInfoCore?` (Meta/Match/MatcherInfo.lean:141) | 2,631 |
| `projection` | per constant, `getProjectionFnInfo?` (ProjFns.lean:37) | 987 |
| `sunfold` | every constant `f._sunfold` (`mkSmartUnfoldingNameFor`, Meta/WHNF.lean:50), a definition: `f`, its universe parameters, its value as tables of levels and nodes, and `getStructuralRecArgPos? f` (WHNF.lean:46, which is `getStructuralRecArgPosImp?`, Elab/PreDefinition/Structural/Eqns.lean:191) | 389 |

The order of the instance tree cannot be recovered from the export: Lean
orders a node's children by `Key.lt` (DiscrTree/Basic.lean:40), which
compares constants by `Name.quickLt`, a comparison of 64-bit name
hashes. Lean orders the values of a leaf by insertion, which follows the
import order of modules and the order of declarations in each. So the
data carries each value's rank: its place in the depth-first walk of its
root key's tree. Lean's `DiscrTree.getUnify` returns the matching values
in exactly that order, filtered to the matches (probe p6 of the FE1e
design). `getInstances` then sorts them stably by priority, and Lean
tries them from the last.

## The format, versions 3 and 3.1

One JSON object per line ([schema](../../schemas/elab-data-3.schema.json),
which every line satisfies). Names and keys are written as follows:

- A name is the JSON array of its parts, root first, each a string or a
  natural number (`Nat.add` is `["Nat","add"]`; a private name keeps its
  numeric part).
- A key is one of Lean's discrimination-tree keys (`DiscrTree.Key`):

| Key | JSON | Lean's `Key.arity` (the terms that follow it in a path) |
| --- | --- | --- |
| star (any term) | `"star"` | 0 |
| other | `"other"` | 0 |
| arrow (a Pi type) | `"arrow"` | 1 (its domain) |
| constant `c` applied to `n` arguments | `{"const":NAME,"arity":n}` | n |
| natural-number literal | `{"lit":"DIGITS"}`, the decimal digits as a text (as lean4export writes `natVal`; `Init` has 2^64) | 0 |
| string literal | `{"lit_str":S}` | 0 |
| projection of field `i` of structure `s`, applied to `n` arguments | `{"proj":NAME,"idx":i,"arity":n}` | n + 1 |

An fvar key is not one: no global instance has it, so the exporter stops
and the reader refuses it as malformed.

Line 1 is the header:

```json
{"elab_data":{"export_sha256":"5f906a8e...","format":"leanforth-elab-data","format_version":3,"lean_githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","lean_version":"4.35.0","modules":["Init"],"records":{"class":3,"default_instance":2,"eliminator":0,"instance":3,"instance_left_out":54,"matcher":4,"projection":3,"reducibility":18,"sunfold":1,"tag":10},"records_sha256":"..."}}
```

- `export_sha256` is the export's SHA-256 as its manifest records it.
- `records` gives the number of each kind of record that follows.
- `records_sha256` is the SHA-256 of every later line with its line feed,
  so that a file cut off between two lines, or changed, is refused.

Then the records, sorted by kind in the order of this table, and within a
kind by text:

| Kind | Members |
| --- | --- |
| `class` | `name` (the class), `out_params` (the positions of its out-parameters), `out_level_params` (the positions of its universe parameters that occur only in out-parameters) |
| `instance` | `name` (the instance), `class`, `priority` (natural, below 2^32), `synth_order` (naturals: the order in which its instance arguments are synthesized), `keys`, `rank` (its place under its root key, the first of its keys) |
| `instance_left_out` | a value of Lean's instance tree that is no `instance` record: `name`, `keys`, `priority`, `rank`, and `reason`, either `erased` (in Lean's tree but never a candidate) or `not_exported` (the export lacks its declaration; Lean would try it, so FE1e answers *unsupported* when it is a candidate, design §2.7). Its keys may name a constant, or project a structure, that the export lacks: the reader keeps such a key as a *foreign* key, which no query of the library can equal |
| `default_instance` | `class`, `name` (the instance), `priority`, `rank` (its place in Lean's `getDefaultInstances` of the class, the most recent first; at most 65,535, error 40). An instance may have two records, of one class at two ranks: Lean conses each `default_instance` attribute onto its class's list (`addDefaultInstanceEntry`, Meta/Instances.lean:390-394) and `synthesizeUsingDefaultPrio` tries both (Mathlib makes `instHSMul` one in `Init/Prelude.lean` and again in `Mathlib/Algebra/Notation/Defs.lean`); both are kept and `lf-default-instances` gives both cells. Two of one class may not share a rank, but the ranks may have gaps: a default instance whose declaration the export lacks has no record of its own (format 2 has no `default_instance_left_out`), so its rank is missing, and refusing gaps would refuse every slice that lacks one. FE1e3's `lf-default-instances` gives a gap there (`lf-default-gap?`), and a caller that reaches it answers *unsupported* |
| `reducibility` | `name`, `status`: one of `reducible`, `irreducible`, `implicit_reducible`, `instance_reducible` |
| `eliminator` | `kind` (`induction` or `cases`), `name` (the eliminator), `types` (the names of the explicit targets' types) |
| `tag` | `name`, `tag`: one of `elab_as_elim`, `elab_without_expected_type`, `aux_recursor`, `no_confusion`, `cases_on`, `rec_on`, `brec_on`, `match_pattern` |
| `matcher` | `name` (the matcher), `num_params`, `num_discrs`, `u_elim_pos` (the place of the universe parameter it eliminates into, or `null` when it eliminates only into `Prop`), `alt_infos` (each alternative's `num_fields`, `num_overlaps` and `has_unit_thunk`), `discr_names` (each discriminant's `h :` name, or `null`). Lean's `overlaps` map, which only the splitter reads, is not written |
| `projection` | `name` (the projection function), `ctor` (the structure's constructor), `num_params` (the structure's parameters), `idx` (the field), `from_class` (whether the structure is a class) |
| `sunfold` | a [smart-unfolding body](#smart-unfolding-bodies-format-3): `name` (the definition `f`), `level_params` (the universe parameters of `f._sunfold`, which are `f`'s), `levels` and `nodes` (its value, as tables), `value` (the root, a node's place), `rec_arg` (`f`'s structural recursion argument, or `null`). Every `f._sunfold` of the modules has one, so a definition with no record has none |
| `binder_kinds` | format 3.2 only: [Lean's own binder kinds](#format-32-binder-kinds) of a declaration whose export gives others: `name`, `kinds` (one text per leading Pi binder of its type: its kind's digit, then its domain's leading binders') |

A default instance the export lacks leaves a gap in its class's ranks
(none does in `Init`); the instance tree's ranks have none, since every
value of the tree has a record.

Format versions 1 ([schema](../../schemas/elab-data-1.schema.json): the
`instance` record without `keys` and `rank`, the `default_instance`
record without `rank`, and only the four kinds `instance`,
`default_instance`, `reducibility` and `eliminator`) and 2
([schema](../../schemas/elab-data-2.schema.json): no smart-unfolding
body and no `match_pattern` tag, its header saying `"sunfold":0`) are
refused as "another format version" (unsupported, error 7): a format-2
file read as format 3 would say that no definition has a smart-unfolding
body, and `Nat.add` would unfold by its `brecOn` value, unlike Lean.
Export the data again with `scripts/export-elab.sh`.

Format 3.1 (`"format_version":"3.1"`, a text: LeanForth's JSON formats
hold no fractions) is format 3 with one more node form, the
[inert node](#format-31-inert-metadata). The exporter writes 3.1 only
when a body holds one, so the data of `Init` and of every slice made so
far is format 3, byte for byte as before. The reader takes both: in a
format-3 file an inert node is malformed (error 10), as it is to the
readers of format 3 before 3.1, which refuse a 3.1 file as another format
version (error 7, unsupported) and read format 3 alike.

Format 3.2 (`"format_version":"3.2"`; plan FE1c-bk, the owner's
[import]/[format] approval of 2026-11-18) is format 3.1 with one more
record kind, [`binder_kinds`](#format-32-binder-kinds), counted in the
header's `records` (formats 3 and 3.1 have no such member). The exporter
writes 3.2 only when it writes such a record, so data whose export holds
Lean's own kinds stays format 3 or 3.1, byte for byte. A `binder_kinds`
record in a format-3 or 3.1 file is an unknown record kind (error 11);
readers before 3.2 refuse a 3.2 file as another format version (error 7).
The rule that a 3.2 file holds at least one `binder_kinds` record is the
writer's alone: the reader accepts a 3.2 label with none (its header then
counts 0), which is harmless, since such a file means exactly what the
same records labelled 3.1 mean (review data-bk L4).

## Reading it: `leanforth check --elab-data`

```console
$ bin/leanforth check --env tests/author/init-slice.ndjson --elab-data tests/front/init-slice.elab.ndjson tests/author/19-add-zero.lf | head -2
note: an older text, read by the older reader; below each verdict, what it says
elaboration data: 3 instances, 2 default instances, 18 reducibility statuses, 0 eliminators, 54 instances left out, 3 classes, 10 tags, 4 matchers, 3 projections, 1 smart-unfolding bodies
```

`--elab-data DATA` goes with a LeanForth text and its library (`--env
EXPORT` or `--snapshot FILE`). After the library is read and before the
text runs, `src/front/elab-data.fs` reads DATA. It checks DATA against the
library's names and against the SHA-256 of its export: the manifest
check's, the snapshot's, or, with `--no-manifest`, the file's, hashed
then. When the export's manifest names the data's records SHA-256
(`elab_records_sha256`, which `scripts/export-elab.sh` adds after writing
the data: S1 note M6), DATA's header must have that `records_sha256`
(error 39), so an edited or other data file is refused even when its own
header was rewritten to match its records. With `--no-manifest` or a
snapshot the binding is the header's export SHA-256 alone. The verdicts are those of the same run without `--elab-data`:
nothing uses the data yet. A refusal stops the run before the text runs.
It prints the line and the reason, and exits with the outcome's status (4
invalid, 2 unsupported, 3 full). Here the test file
`tests/front/cut-off.elab.ndjson`, the eliminators fixture with its last
record cut off, is refused:

```console
$ bin/leanforth check --env tests/author/init-slice.ndjson --elab-data tests/front/cut-off.elab.ndjson tests/author/19-add-zero.lf
note: an older text, read by the older reader; below each verdict, what it says
error: invalid: the elaboration data was refused at line 102 (error 20): records differ in number from the header; the LeanForth text was not checked
```

What the reader checks, each failure refused with its reason:

| Check | Reason printed | Outcome |
| --- | --- | --- |
| line 1 is a header of this format | `no header`, `not elaboration data` | invalid |
| its format version, Lean version and revision | `another format version`, `another Lean version` | unsupported |
| its members, each well typed | `malformed line` | invalid |
| its export SHA-256 is the library's | `elaboration data of another export` | invalid |
| every line is one JSON object of a known kind with exactly its members | `not one JSON value within the limits`, `unknown record kind`, `malformed line` | invalid |
| a smart-unfolding body: its definition a definition, once; its universe parameters the definition's, in order, and every `param` level one of them; every table entry naming only earlier ones, the root a node; a constant with as many universe arguments as its declaration has parameters; no loose bound variable at the root; an annotation one entry `sunfoldMatch`, `sunfoldMatchAlt` or `borrowed` with the value true; an inert node (format 3.1 only) of one of its three keys; a projection's structure an inductive type. A constant, or a projection's structure, that no declaration has makes the body foreign, and an inert node makes it inert: kept, and *unsupported* where it would be used | `a smart-unfolding body named twice`, `universe parameters other than the definition's`, `an index to no earlier entry`, `numbers that do not fit the declaration's type`, `a loose bound variable`, `an annotation this reader does not know`, `a declaration of the wrong kind` | invalid; unsupported for an annotation |
| every name is exactly one declaration of the library (a left-out instance's key constants and projected structures: or none, kept as foreign keys) | `unknown name`, `a name several declarations have` | invalid |
| of the right kind: a class an inductive type; an instance, eliminator, tagged declaration or projection function not one; a matcher a definition; a projection's constructor a constructor; a projection key's structure an inductive type | `a declaration of the wrong kind` | invalid |
| an instance's and a default instance's class has a class record before it | `a class without its class record before it` | invalid |
| every key one of Lean's forms (a literal's digits canonical), and an instance's or left-out instance's keys one term | `malformed line`, `keys that are not one term` | invalid |
| no declaration named twice as one kind (a default instance may be, of one class at two ranks, as Lean keeps it); no tag twice; one eliminator per kind and types | `an instance named twice`, `a default instance of two classes`, `a reducibility named twice`, `a class named twice`, `a tag named twice`, `a matcher named twice`, `a projection named twice`, `two eliminators for the same types` | invalid |
| no two values under one root key with one rank, no two default instances of one class with one rank | `two values of one root key with one rank`, `two default instances of one class with one rank` | invalid |
| a default instance's rank is at most 65,535 (`elab-default-rank-most`): FE1e3's `lf-default-instances` answers one cell per rank, so a larger rank (no Lean library has a class with that many default instances) would ask for gigabytes | `a default instance's rank beyond 65535` | invalid |
| a left-out instance whose reason is `not_exported` is no declaration of the library | `a left-out instance the library has` | invalid |
| a matcher's type has exactly a leading Pi binder for each parameter, the motive, each discriminant and each alternative (lets among them not counted), and its elimination universe is one of its universe parameters; a projection function's type has one for each parameter and the structure, and its constructor's type one for each parameter and field up to `idx` (written out, without unfolding); a class's out-parameters are among its type's Pi binders and its out-levels among its universe parameters | `numbers that do not fit the declaration's type` | invalid |
| as many discriminant names as discriminants | `malformed line` | invalid |
| priorities, ranks, arities, positions and other numbers fit 32 bits | `a number beyond 2^32 - 1` | unsupported (no Lean library has one; the field widens if one appears) |
| after the last line: the records of each kind and their SHA-256 are the header's | `records differ in number from the header`, `records differ from their SHA-256` | invalid |
| after the last line: the ranks under each root key have no gap (every value of rank r > 0 has a value of rank r - 1 beside it) | `ranks of a root key with a gap` | invalid |
| every line ends with a line feed and is at most 1 MB | `no line, or a line without its line feed`, `a line longer than the limit` | invalid, full |
| the file opens | `file missing or unreadable` | invalid |

A refused read keeps nothing. Each refusal has a stable error code,
printed with its text (`at line 2 (error 12): unknown name`):

## Errors

| Code | Text | Outcome | When |
| --- | --- | --- | --- |
| 1 | `file missing or unreadable` | invalid | the file cannot be opened |
| 2 | `no line, or a line without its line feed` | invalid | an empty file, or a last line cut off |
| 3 | `a line longer than the limit` | full | a line of more than 1 MB |
| 4 | `not one JSON value within the limits` | invalid (full past 65,536 tokens or 8 levels) | a line that is not JSON |
| 5 | `no header` | invalid | line 1 is not `{"elab_data": {...}}` |
| 6 | `not elaboration data` | invalid | the header's format is another |
| 7 | `another format version` | unsupported | `format_version` is none of the numbers 3 and 4 and the texts `"3.1"`, `"3.2"`, `"4.1"`, `"4.2"`, `"4.3"` and `"4.4"` (formats 1 and 2 among them, and `"4.5"`, `"4.10"` or `"5.1"`) |
| 8 | `another Lean version` | unsupported | written by another Lean version or revision |
| 9 | `elaboration data of another export` | invalid | `export_sha256` is not the library's |
| 10 | `malformed line` | invalid | a member missing, added or of the wrong type; a malformed name or key; discriminant names that are not one per discriminant; an inert node in a format-3 file, or whose `key` is no text |
| 11 | `unknown record kind` | invalid | a record of a kind this format does not have (a `binder_kinds` record in a format-3 or 3.1 file among them) |
| 12 | `unknown name` | invalid | no declaration of the library has the name |
| 13 | `a name several declarations have` | invalid | the library has more than one declaration of the name |
| 14 | `a declaration of the wrong kind` | invalid | a class that is no inductive type, an instance or eliminator that is one, and the other kinds above |
| 15 | `an instance named twice` | invalid | two instance records of one declaration |
| 16 | `a default instance of two classes` | invalid | two default-instance records of one declaration with two classes (of one class at two ranks they are read, as Lean keeps them; at one rank, error 33) |
| 17 | `a reducibility named twice` | invalid | two reducibility records of one declaration |
| 18 | `two eliminators for the same types` | invalid | two eliminators of one kind with the same target types |
| 19 | `a number beyond 2^32 - 1` | unsupported | a priority, rank, arity, position or other number that large |
| 20 | `records differ in number from the header` | invalid | records missing or added |
| 21 | `records differ from their SHA-256` | invalid | a record changed |
| 22 | `no room` | full | the heap has no room for the tables |
| 23 | `name lookup failed` | as the lookup's | the stage's name lookup failed |
| 24 | `the library's stage is sealed: its names cannot be looked up` | invalid | called with a sealed stage (a Forth caller's mistake) |
| 25 | `a read in progress` | invalid | called during a read (a Forth caller's mistake) |
| 26 | `the library's export could not be hashed` | as the hash's (full: no room for its buffer) | with `--no-manifest`, the library file could not be hashed again |
| 27 | `a class without its class record before it` | invalid | an instance's or default instance's class has no class record before it |
| 28 | `a class named twice` | invalid | two class records of one declaration |
| 29 | `a tag named twice` | invalid | one tag of one declaration given twice |
| 30 | `keys that are not one term` | invalid | a key list that is empty, ends before its term does or goes on after it |
| 31 | `two values of one root key with one rank` | invalid | two instances or left-out instances under one root key with the same rank |
| 32 | `ranks of a root key with a gap` | invalid | after the last line: a rank r > 0 under a root key with no rank r - 1 |
| 33 | `two default instances of one class with one rank` | invalid | two default instances of a class with the same rank |
| 34 | `a left-out instance the library has` | invalid | a `not_exported` left-out instance whose name is a declaration of the library |
| 35 | `a matcher named twice` | invalid | two matcher records of one declaration |
| 36 | `a projection named twice` | invalid | two projection records of one declaration |
| 37 | `numbers that do not fit the declaration's type` | invalid | a matcher's, projection's or class's numbers that its type, its constructor's or its universe parameters cannot have; a smart-unfolding body's constant with other than its declaration's number of universe arguments (a constant the library lacks: any number); binder kinds for none, or for other numbers of leading Pi binders than the export's type or a binder's domain has |
| 38 | `a record kind this reader does not read yet` | unsupported | not given since format 3, which reads every kind (format 2's readers gave it for a `sunfold` record) |
| 39 | `other records than the export's manifest names` | invalid | the library's manifest has `elab_records_sha256` (M6) and the header's `records_sha256` differs |
| 40 | `a default instance's rank beyond 65535` | invalid | a `default_instance` record's `rank` above 65,535 (`elab-default-rank-most`) |
| 41 | `a smart-unfolding body named twice` | invalid | two `sunfold` records of one definition |
| 42 | `an index to no earlier entry` | invalid | a level or node that names itself or a later entry of its table, a node's level beyond the table, or a root that is no node |
| 43 | `a loose bound variable` | invalid | the root of a smart-unfolding body has a loose bound variable |
| 44 | `universe parameters other than the definition's` | invalid | `level_params` that are not the definition's, in order, or a `param` level that is none of them |
| 45 | `an annotation this reader does not know` | unsupported | an `mdata` node other than one entry `sunfoldMatch`, `sunfoldMatchAlt` or `borrowed` with the value true (no other is in `Init`), or an inert node whose `key` is not `save_info`, `noImplicitLambda` or `congrHole` |
| 46 | `binder kinds named twice` | invalid | two `binder_kinds` records of one declaration (format 3.2) |
| 47 | `a congruence lemma named twice` | invalid | two `congr` records of one lemma (format 4; `src/front/simp-data.fs`) |
| 48 | `congruence lemmas out of their function's order` | invalid | a function's `congr` records not one run of lines ranked 0, 1, 2, ... in file order: a run that starts at a rank other than 0, skips a rank, or is split by another function's (format 4) |
| 49 | `a function's realized congruence theorem given twice` | invalid | two `realized` records of one function (format 4.1; `src/front/simp-data.fs`). A realized record named other than its function's `congr_simp` (a `@[congr]` lemma's name among them), or with fewer `arg_kinds` than the function's leading binders, is error 37 |
| 50 | `a simp lemma's rfl flag not its proof's defeq tag` | invalid | a `simp_lemma` whose `rfl` differs from its proof's `defeq` tag (format 4.1; `src/front/simp-set-data.fs`) |
| 51 | `a left-out simp lemma the library has` | invalid | a `simp_left_out` record whose `origin` and `proof` are both declarations of the library (format 4.1) |
| 52 | `a simp set other than the default one, or given twice` | invalid | a `simp_set` record other than `{"name":["simp"],"simprocs":["simprocAttr"]}`, a second one, or a lemma, left-out lemma or definition to unfold of another `set` (format 4.1) |
| 53 | `a declaration given twice in the equation data` | invalid | a second record of one kind (`recursive`, `eqns`, `eqns_left_out`, `match_eqns`, `ext`, `backward_defeq`) for one declaration (format 4.2; `src/front/eqn-data.fs`). An `eqns_left_out` beside an `eqns` or `match_eqns` of the same declaration is read; the declaration then answers unsupported |
| 54 | `a merged-binder list that does not fit the export` | invalid | `merged_binders` records that disagree on `exprs` or `complete`, a node not above the one before it or not below `exprs`, or, when the stage's map is used, one that is no lambda or Pi of the stage (format 4.3; `src/front/merged-binders.fs`) |
| 55 | `a theorem's binder names given twice` | invalid | a second `binder_names` record for one theorem (format 4.5; `src/front/name-data.fs`) |

Misuse is refused before anything runs:

- `--elab-data` without `--env` or `--snapshot`: "needs --env or
  --snapshot, the library it describes".
- with an export instead of a text: "goes only with a LeanForth text".
- with a layered snapshot (`--snapshot BASE --snapshot LAYER`): "does
  not go with a layered snapshot yet". The hash checked would be the base's
  export's, while the names would also be the layers', so a record naming a
  layer's declaration would pass as the base's.

## The Forth interface (`src/front/elab-data.fs`, `src/front/elab-keys.fs`)

Both files are untrusted and fail closed; their state is in the checker
context (ADR 0009). Declarations are the stage's declaration numbers
(`src/import/stage.fs`). Some words take a record number `i` (or `j`, `k`,
`m`, `p`, an alternative `a`, a key `k`) and do not check it: it must be
below `elab-count` of its kind. Only the `elab-*` words below are the
interface; each module's helpers and fields are named `ed-*` and `ek-*`.
Example, in three forms, of what the words give for the slice's data:

- mathematics: the class of additions on a type, and the instance for ℕ;
- Lean: `#synth Add Nat` gives `instAddNat`, and
  `DiscrTree` files it under `Add Nat`;
- LeanForth (Forth): `s" instAddNat" top elab-instance-of` gives `0 true`;
  `0 elab-instance-keys` gives the key list `k 2`; `k elab-key-tag` is
  `elab-key-const`; `k elab-key-decl` is `Add`'s declaration;
  `0 elab-instance-rank` is 17.

| Word | Stack effect | What it does |
| --- | --- | --- |
| `elab-read` | `( c-addr u stage sha -- outcome )` | read the file against a stage read and not sealed, and the export's 32-byte SHA-256 at `sha` |
| `elab-error`, `elab-error-line`, `elab-error-code`, `elab-error-why` | `( -- line c-addr u )` | where and why the last read failed: its line, its [code](#errors) and text |
| `elab-unhashed` | `( outcome -- outcome )` | for a caller that could not hash the export: refuse with error 26 at line 0, nothing loaded |
| `elab-loaded?` | `( -- flag )` | the last read was ok |
| `elab-reset` | `( -- )` | forget everything |
| `elab-count` | `( kind -- n )` | records of a kind: `elab-instance`, `elab-default`, `elab-reducibility`, `elab-eliminator`, `elab-left-out`, `elab-class`, `elab-tag`, `elab-matcher`, `elab-projection`, `elab-sunfold`, `elab-binders` (format 3.2) |
| `elab-instance@` | `( i -- d class priority )` | instance `i` |
| `elab-instance-order` | `( i -- addr n )` | its synthesis order, `n` cells |
| `elab-instance-keys` | `( i -- k n )` | its keys, `k` .. `k+n-1` |
| `elab-instance-rank` | `( i -- rank )` | its rank under its root key (its first key) |
| `elab-instance-of` | `( d -- i true \| false )` | the instance record of a declaration |
| `elab-left-out@` | `( j -- priority rank reason )` | left-out instance `j`; reason `elab-erased` or `elab-not-exported` |
| `elab-left-out-keys` | `( j -- k n )` | its keys |
| `elab-default@` | `( i -- class d priority )` | default instance `i` |
| `elab-default-rank` | `( i -- rank )` | its rank among its class's |
| `elab-class-of` | `( d -- k true \| false )` | the class record of a declaration |
| `elab-class@` | `( k -- d )` | class `k`'s declaration |
| `elab-class-out-params`, `elab-class-out-levels` | `( k -- addr n )` | its out-parameter and out-level positions, `n` cells |
| `elab-status` | `( d -- status )` | `elab-semireducible` (no record), `elab-reducible`, `elab-irreducible`, `elab-implicit-reducible`, `elab-instance-reducible` |
| `elab-tagged?` | `( d tag -- flag )` | whether `d` has the tag: `elab-tag-as-elim`, `elab-tag-no-expected`, `elab-tag-aux-recursor`, `elab-tag-no-confusion`, `elab-tag-cases-on`, `elab-tag-rec-on`, `elab-tag-brec-on`, `elab-tag-match-pattern` |
| `elab-eliminator@` | `( i -- kind d )` | eliminator `i`, kind `elab-induction` or `elab-cases` |
| `elab-eliminator-types` | `( i -- addr n )` | its target types, `n` cells |
| `elab-eliminator-for` | `( d kind -- i true \| false )` | the eliminator of a kind whose one target type is `d` |
| `elab-matcher-of` | `( d -- m true \| false )` | the matcher record of a declaration |
| `elab-matcher@` | `( m -- d params discrs )` | matcher `m` |
| `elab-matcher-elim` | `( m -- pos true \| false )` | its elimination universe's place; false: into `Prop` only |
| `elab-matcher-alts`, `elab-alt@` | `( m -- a n )`, `( a -- fields overlaps thunk? )` | its alternatives |
| `elab-projection-of` | `( d -- p true \| false )` | the projection record of a declaration |
| `elab-projection@`, `elab-projection-decl`, `elab-projection-class?` | `( p -- ctor params idx )`, `( p -- d )`, `( p -- flag )` | projection `p` |
| `elab-sunfold-of` | `( d -- s true \| false )` | the smart-unfolding body of a definition |
| `elab-sunfold-decl`, `elab-sunfold-value`, `elab-sunfold-rec-arg`, `elab-sunfold-foreign?` | `( s -- d )`, `( s -- n )`, `( s -- k true \| false )`, `( s -- flag )` | body `s`: its definition, its root node, the recursion argument (false: null), whether a node names a constant the library lacks |
| `elab-binder-kinds-of` | `( d -- b true \| false )` | the [binder-kinds record](#format-32-binder-kinds) of a declaration (format 3.2) |
| `elab-binder-kinds`, `elab-binder-domain`, `elab-binder-decl` | `( b -- addr n )`, `( b k -- addr n )`, `( b -- d )` | record `b`: its leading binders' kinds (0-3, Lean's `BinderInfo`), `n` cells; binder `k`'s domain's (none for `k` beyond them); its declaration |
| `elab-sunfold-inert?`, `elab-sunfold-usable?` | `( s -- flag )` | body `s` holds an [inert node](#format-31-inert-metadata) (format 3.1); it is neither foreign nor inert, the only bodies `lf-libdec-sunfold` decodes (any other answers *unsupported*) |
| `elab-node-kind`, `elab-node-a` .. `elab-node-d`, `elab-node-levels` | `( n -- kind )`, `( n -- x )`, `( n -- addr k )` | node `n` (numbered across bodies): `elab-node-bvar`, `-sort`, `-app`, `-lam`, `-forall`, `-let`, `-have`, `-lit`, `-str`, `-proj`, `-mdata`, `-const`, and its fields as `src/front/elab-data.fs` tabulates them (a binder's name, a literal's digits and a string's bytes are keys, read with `elab-key-text`; a constant's or structure's declaration is -1 when the library has none; an inert node is an `-mdata` whose annotation is `elab-inert`); a constant's levels, `k` cells |
| `elab-level-kind`, `elab-level-a`, `elab-level-b` | `( l -- kind )`, `( l -- x )` | level `l`: `elab-level-zero`, `-succ`, `-max`, `-imax` (earlier levels in `a`, `b`), `-param` (its place among the definition's universe parameters in `a`) |
| `elab-key-tag` | `( k -- tag )` | `elab-key-star`, `-other`, `-lit`, `-str`, `-const`, `-arrow`, `-proj`, `-foreign` |
| `elab-key-decl`, `elab-key-idx` | `( k -- d )`, `( k -- i )` | a constant's or projection's declaration; a projection's field |
| `elab-key-arity` | `( k -- n )` | Lean's `Key.arity` (the table above; for a foreign key, its own, as Lean's key had it) |
| `elab-key-text` | `( k -- c-addr u )` | a literal's digits, a string literal's bytes, a foreign key's text: a constant's name, each part as 32-bit fields (0, the length and the bytes of a string, or 1 and the number); a projection's field 2, its index, then its structure's name |
| `elab-key=`, `elab-key-hash` | `( k1 k2 -- flag )`, `( k -- h )` | Lean's equality of keys, texts compared byte for byte; a 32-bit hash equal for equal keys |
| `elab-one-term?` | `( k n -- flag )` | keys `k` .. `k+n-1` make one term in Lean's path order |
| `elab-keys#` | `( -- n )` | the keys kept |
| `elab-decl-of`, `elab-decl-name` | `( name -- d true \| false )`, `( d -- name )` | a name's declaration in the stage the data was read against, and back |
| `elab-bind!` | `( c-addr u -- )` | the records SHA-256 (64 hexadecimal digits) the next `elab-read` must find in the header, or `0 0`: the export manifest's `elab_records_sha256` (error 39) |

`elab-keys.fs` also has the words `elab-data.fs` builds keys with
(`elab-key-new`, `elab-key-ref!`, `elab-key-arity!`, `elab-key-idx!`,
`elab-key-text-start`, `elab-key-text-end`, `elab-text-room`,
`elab-keys-clear`), and those `front/discr-keys.fs` makes a query's keys
with (`elab-keys-mark`, `elab-keys-drop`, the tag `elab-key-fvar`, which
no data key has); its header documents them.

**Using the instance records (FE1e2, FE1e3; branch `s1-synth`, tested
alone).** `src/front/discr-keys.fs` recomputes Lean's keys (`lf-dt-path`,
mkPath; `lf-dt-key`, getUnifyKeyArgs) and `src/front/instances.fs`
rebuilds Lean's instance tree from the ranks and answers getInstances
(`lf-inst-candidates`) and getDefaultInstances (`lf-default-instances`),
its tree `src/front/discr-tree.fs`'s. Each record is checked when first
needed (plan slice MF2+DT; [MATHLIB_FRONT.md](../design/MATHLIB_FRONT.md)
§3): a root's first query checks each of its instances' class and root
key (the class's constant, with the type's number of arguments), then
their keys, before the root's tree is built; a class's default
instances are checked before `lf-default-instances` gives them. A
difference refuses the data (errors 112, 113, 115, 116) at that query
and every later one, whatever its root, until the data is read again
(`elab-generation` changes) or `lf-inst-reset`; `leanforth check` then
stops the text (exit 4) with the error and the refused record's name. A
record filed under a root no query asks is never checked and never
found; the star root's records are read, so checked, by every query, as
Lean's getStarResult reads them. A record whose star
covers a term the type gives, as a `no_index` annotation the export
drops leaves it (Lean's DiscrTree keys a `no_index` term as a star), is
wider than the keys recomputed from the export, not different: the
instance is verified and found under its recorded keys
(`elab-keys-compare` of `src/front/elab-keys.fs`, the same rule the simp
set's records follow, [SIMP_DATA.md](../design/SIMP_DATA.md) §4). Before simp
batch 2 such an instance was left unverified (error 114, no longer
given). `make
reference-synth` recomputes every Init instance and compares getInstances
with pinned Lean's `#synth` traces.

## Smart-unfolding bodies (format 3)

Meta's whnf needs one more fact (plan S2). When the option
`smartUnfolding` is on (the default) and `f._sunfold` exists,
`unfoldDefinition?` unfolds `f` by `f._sunfold`'s value and runs
`smartUnfoldingReduce?` (Meta/WHNF.lean:720, 853, 918). That value is `f`
written with direct recursion instead of `brecOn`. Annotations mark where a
match must reduce (`sunfoldMatch`) and where an alternative was reached
(`sunfoldMatchAlt`). lean4export writes neither `_sunfold` definitions
(an internal name) nor annotations (mdata). Measured with pinned Lean
(`scripts/export_elab.lean` on `Init`, 2026-11-13):

- `Init` has 389 `_sunfold` definitions, every one a definition with a
  structural recursion argument; 387 are of definitions the export has.
- In the node tables (shared subterms written once) the annotations are
  389 `sunfoldMatch`, 983 `sunfoldMatchAlt` and 7 `borrowed` (the
  compiler's borrow mark), each one entry with the value true.
- 25 of the 387 name a constant the export lacks, each a `f._proof_N`
  lemma: such a body is kept and *unsupported* where it is used.
- `Nat.add._sunfold` is
  `fun x y => [sunfoldMatch] Nat.add.match_1 (fun _ _ => Nat) x y (fun a => [sunfoldMatchAlt] a) (fun a b => [sunfoldMatchAlt] Nat.succ (Nat.add a b))`.

The same fact in three forms: in mathematics, `0 + (k + 1) = (0 + k) + 1`
by the second equation of `+`; in Lean, `Nat.add` has the smart-unfolding
body above, so `Nat.add 0 (k + 1)` unfolds to `Nat.succ (Nat.add 0 k)`;
in the data, one `sunfold` record:

```json
{"sunfold":{"level_params":[],"levels":["zero",{"succ":0}],"name":["Nat","add"],"nodes":[{"const":["Nat"],"levels":[]},...],"rec_arg":1,"value":23}}
```

- **Record:** `{"sunfold":{"name":F,"level_params":[NAME...],"levels":[LEVEL...],"nodes":[NODE...],"value":I,"rec_arg":K}}`.
  - `F` is the definition `f` of the library.
  - `level_params` are `f._sunfold`'s universe parameters, which are
    `f`'s, in order.
  - `levels` and `nodes` are tables of the value's levels and subterms,
    each entry naming only earlier ones by their place, so that shared
    parts are written once; `value` is the root's place among the nodes.
    Two subterms share a node only when they are equal with their binder
    names and binder information (`Expr.equal`, not Lean's `==`, which
    ignores both and gave 18 of Init's 389 bodies another binder's name).
  - `rec_arg` is `f`'s structural recursion argument (Lean checks that it
    reduces to a constructor before the smart path's answer stands,
    WHNF.lean:898-905), or `null`. It is a place among an application's
    arguments, which Lean compares with their number where it uses it:
    it may lie beyond the binders `f`'s type shows, as
    `Nat.decidableExistsLT`'s does (its type ends in `DecidablePred`, a
    definition of a Pi type), so the reader checks no bound.
- **Levels:** `"zero"`, `{"succ":L}`, `{"max":[L,L]}`,
  `{"imax":[L,L]}`, `{"param":NAME}`, each `L` an earlier level's place.
  A table rather than JSON trees, so that a record nests at most 8 deep,
  the reader's limit.
- **Nodes:**
  - `{"bvar":i}`, `{"sort":L}`, `{"const":NAME,"levels":[L...]}`
  - `{"app":[f,a]}`
  - `{"lam":{"name":NAME,"info":"default|implicit|strict|inst","type":i,"body":j}}`
    and `{"forall":...}` alike (a binder's name may be anonymous, `[]`)
  - `{"let":{"name":NAME,"type":i,"value":j,"body":k,"non_dep":bool}}`
  - `{"lit":"DIGITS"}`, `{"str":S}`
  - `{"proj":{"struct":NAME,"idx":i,"expr":j}}`
  - `{"mdata":{"entries":[[KEY,{"bool":true}]],"expr":i}}`, `KEY` one of
    `["sunfoldMatch"]`, `["sunfoldMatchAlt"]`, `["borrowed"]`
  - format 3.1 only: `{"inert":{"expr":i,"key":KEY}}`, `KEY` one of
    `"save_info"`, `"noImplicitLambda"`, `"congrHole"`
    ([below](#format-31-inert-metadata))
  - no free variables or metavariables (the exporter stops).
  - Binder names keep their macro scopes as name parts (hygienic names
    such as `x._@.Init.Prelude.2314059840._hygCtx._hyg.13`).
- **Checked when read:** the forms; `F` is a definition of the library
  with one record; the universe parameters are `F`'s and every `param`
  is among them; every entry names only earlier ones; no bound variable
  is loose at the root; every constant
  and projected structure is one declaration of the library (a
  structure an inductive type) or none, which makes the body foreign; an
  annotation is one of the three.
- **Not checked at first use.** The design of 2026-11-12 had the kernel
  type-check each body at its first use; it is withdrawn (S2 design
  review M4, 2026-11-13): it would need a new kernel entry point on a
  scratch term ([kernel], [bypass] gates), and the trust argument below
  makes it unnecessary.
- **Taken on trust ([import] gate, S2 merge A):** that it is Lean's
  `_sunfold` body. The bodies are untrusted data, bound to the export by
  the manifest's `elab_records_sha256` (M6). A wrong body can only change
  an elaborated term, which the kernel checks against the declarations it
  reads itself; Lean's whnf uses it only to decide how far to unfold, and
  the guard is the node-for-node comparisons of S2's elaborated terms
  with pinned Lean's.
- **Kept:** each record's universe parameters, levels and nodes in the
  reader's tables (`elab-sunfold-of`, `elab-node-kind`, ...); a node's
  literal, string and binder name as keys of `src/front/elab-keys.fs`.
  Merge B decodes a body into the term store at its first use and
  `lf-menv-smart?` already answers from the records (merge A).
- **Size:** 387 records, 31,829 nodes and 1,088 levels for `Init`'s
  export; the longest line is 11 KB, the largest table 355 nodes.

## Format 3.1: inert metadata

Lean leaves metadata (`mdata`) in a few smart-unfolding bodies that
LeanForth's front end does not carry. On Mathlib (pinned Mathlib
`56a0058`, `scripts/export_elab.lean`, 2026-11-17;
[MATHLIB_FRONT.md](../design/MATHLIB_FRONT.md) O1) format 3 could not say
11 of its 1,844 bodies:

| Kind | Lean | Bodies | Example |
| --- | --- | ---: | --- |
| `save_info` | `mkSaveInfoAnnotation` (Elab/Term/TermElabM.lean:1495): a postponed metavariable's mark, so that the editor keeps its information | 8 | `Lean.stateStackModify` |
| `noImplicitLambda` | `mkNoImplicitLambdaAnnotation` (TermElabM.lean:1735-1741): "add no `fun` here" | 1 | `Batteries.BinomialHeap.Imp.Heap.WF.findMin` |
| `congrHole` | Mathlib's `TermCongr` hole: two private keys, `congrHoleForLhsKey` (a boolean) and `congrHoleIndex` (a number) | 1 | `GradedMonoid.GMonoid.gnpowRec` |
| (an anonymous binder) | `Name.anonymous` as a binder's name: not metadata, and already format 3 (`[]`); only the exporter refused it | 1 | `Mathlib.Tactic.Ring.ExProd.evalIntCast` |

The exporter writes each of the three kinds, and only these, as an inert
node: the entries' keys and values give way to the kind's name, and the
header says `"3.1"`. Any other metadata (`noindex`, `inaccessible`,
`patternWithRef`, `let_fun`, ...) still stops it. For example the node
`{"mdata":{"entries":[[["save_info"],{"bool":true}]],"expr":47}}` of
`Mathlib.Tactic.GuessName.applyNameDict`'s RAW record is written
`{"inert":{"expr":47,"key":"save_info"}}`.

The reader keeps an inert node as an `mdata` node of `elab-inert` around
its term and marks its body inert (`elab-sunfold-inert?`). An inert body
is never decoded: `lf-libdec-sunfold` answers *unsupported*, so the smart
path of its definition answers unsupported, as for a foreign body. Lean
steps through such metadata in `whnfEasyCases` (Meta/WHNF.lean:396) but
keeps it in `isDefEqQuick` (ExprDefEq.lean:1993-2023), in smart
unfolding's `go` (WHNF.lean:729-733) and in type inference
(InferType.lean:248), so carrying it faithfully touches many walkers; it
waits for a theorem that needs one of these definitions (none is on the
path of the Mathlib front end's targets). A body holding one is unusable,
never wrong. (The design planned the node as an annotation that every
walker answers unsupported on; refusing the whole body when it is
decoded gives the same answers, at most sooner, and changes no walker.)

**On all of Mathlib** (2026-11-18, branch `mf1`, by the implementer; the
done checker has not run it), with no step-around (the design's
measurement runs had left the 11 bodies out and deleted the second
`instHSMul` default instance from a copy; a `text` block, since the tests have no Mathlib):

```text
$ LEAN_PATH=… scripts/export-elab.sh mathlib.elab.ndjson mathlib.ndjson Mathlib
mathlib.elab.ndjson: 2450 class, 43808 instance, 470 instance_left_out, 52 default_instance, 85147 reducibility, 152 eliminator, 44264 tag, 25047 matcher, 15463 projection, 1785 sunfold; left out (not declarations of the export): … 59 sunfold; 86 sunfold bodies naming what the export lacks; 12 inert markers (format 3.1)
$ bin/leanforth check --snapshot mathlib-d789e45f.lfsnap --elab-data mathlib.elab.ndjson tests/author/01-identity.lf
elaboration data: 43808 instances, 52 default instances, 85147 reducibility statuses, 152 eliminators, 470 instances left out, 2450 classes, 44264 tags, 25047 matchers, 15463 projections, 1785 smart-unfolding bodies
…
729264 declarations: 729264 accepted; 729263 from the snapshot, 1 checked in this run
```

The exporter took 144 s and 9.1 GB (pinned Lean's part most of it), exit
0; it bound the data in a copy of the export's manifest
(`elab_records_sha256` `a4892a53…b18c`). The check exited 0 in 254 s and
9.61 GB (`gforth-fast`; the measurement's run 3, with the step-arounds:
294 s, 9.61 GB). Seven bodies hold the 12 inert nodes
(`GradedMonoid.GMonoid.gnpowRec`, `Batteries.BinomialHeap.Imp.Heap.WF.findMin`,
`Lean.stateStackModify`, `Mathlib.Tactic.GuessName.applyNameDict` and three
private ones) and one, `Mathlib.Tactic.Ring.ExProd.evalIntCast`, the
anonymous binder; the other three of the 11 are bodies of definitions the
export lacks, left out as before. The data has both `instHSMul` default
instances of `HSMul`.

## Format 3.2: binder kinds

**The problem.** A binder's kind says how an argument is given: explicit
`(x : α)`, implicit `{x : α}`, strict implicit `⦃x : α⦄` or instance
`[x : α]`. lean4export 3.1.0 writes one node for expressions equal up to
binder kinds and names (Lean's `BEq Expr` is `Expr.eqv`, which ignores
both), so a declaration whose type equals another's in all but kinds reads
the other's kinds in the export. The kernel ignores kinds, so nothing
false is accepted; but the front end inserts implicit arguments by them,
and so read a text otherwise than Lean. Example, in three forms:

- mathematics: a natural number $n$ is below 1 exactly when $n = 0$;
- Lean: `theorem Nat.lt_one_iff {n : Nat} : n < 1 ↔ n = 0`, so
  `theorem bk_lt_one (n : Nat) : n < 1 ↔ n = 0 := by exact Nat.lt_one_iff`
  fills `n` in itself;
- LeanForth: `theorem bk_lt_one Nat explicit: n   n 1 LT.lt  n 0 =  Iff
  := by  Nat.lt_one_iff by-exact  end bk_lt_one`. The export of `Init`
  writes `Nat.lt_one_iff`'s type as a private lemma's, whose `n` is
  explicit, so without the record the word `Nat.lt_one_iff` takes a value
  from the stack and the proof stops (error 3); with the record
  `{"binder_kinds":{"kinds":["1"],"name":["Nat","lt_one_iff"]}}` the
  theorem is elaborated as Lean's, node for node
  (`tests/front/bk-init.lf`).

**The encoding, and why.** A record names a declaration and gives one
text per leading Pi binder of its type (Pi nodes written out, nothing
unfolded; through metadata, which lean4export drops): the binder's kind as
the digit of Lean's `BinderInfo` constructor (0 `default`, 1 `implicit`,
2 `strictImplicit`, 3 `instImplicit`), then the kinds of the leading Pi
binders of its domain. These are exactly the kinds the front end reads of
a constant: Lean's application elaborator, `getFunInfo` and `forallTelescope`
read a constant's kinds from its type's telescope as `instantiateTypeLevelParams`
gives it (`lf-menv-kinds`), and the `induction` tactic reads an
alternative's fields from the eliminator's minor premise, a binder's domain
(`lf-menv-kinds-in`). A kind deeper in a type, or in a value, is read from
a term node, where the front end answers *unsupported* (`fun-info.fs`, FE1c
review M1). The records are written only where Lean's kinds differ from the
export's (687 of the 55,659 `Init` declarations with a leading binder; all
the kinds of one, not a list of changes, so a record is checked whole
against its type), so data of an export with none is byte for byte format
3 or 3.1. Rejected: kinds of every declaration (a record for 55,659
`Init` and about 700,000 Mathlib declarations, nearly all repeating the
export); a list of (binder, kind) changes (no shorter for the 687, and a
partial record cannot be checked against the type's binder count); every
Pi of the type in tree order (a type can share subterms, so a tree walk can
be far larger than the type, and the front end reads no deeper kind).

**Making it.** `scripts/export_elab.lean` writes a `binder_kinds` record
for every constant with a leading binder; `scripts/export_elab.py` reads
the export's Pi nodes (5.4 million for Mathlib, kept in arrays) and each
declaration's type node, computes the export's texts the same way, keeps a
record only when they differ, and stops (exit 1) when their numbers
differ: the export and the modules do not belong together. For `Init`
(2026-11-18): 687 records kept, 54,972 left out as the export's, 5,566 of
declarations the export lacks; Lean's part 3 s, the finisher 7 s.

**Reading it.** The reader takes a record in a format-3.2 file only. It
checks the name (one declaration of the library, error 12 or 13), the
member shapes and that each text is one or more of the digits 0-3 (error
10), that the declaration has no other record (error 46), and that there
are as many texts as the export's type has leading Pi binders, at least
one, and each text's domain kinds as many as that binder's domain has
(error 37). Then, whenever data read against the library's stage is
loaded, a library declaration's kinds are the record's, the export's where
it has none, in the two places that read them: Meta's environment
(`src/front/meta-env.fs`: `lf-menv-kinds`, `lf-menv-kinds-in`, which the
application elaborator, `getFunInfo` and the `induction` tactic ask) and
the natural reader's count of a name's explicit arguments
(`src/cli/check-lf.fs`, `lfc-arity`: how many values the word takes).

**Tests.** `tests/front/elab-data.fs` (the format-3.2 fixture read back,
a domain beyond the binders none, a later format-3 read none);
`tests/front/test_elab_data.py` (the finisher: kinds as the export's left
out with the data byte for byte as before, others kept as 3.2, four
refusals; the schema; 18 damaged files: in a format-3 or 3.1 file, digits
beyond 3, letters, empty texts, numbers, other shapes, an unknown name,
fewer, more or no binders, a domain the type lacks or that lacks one, a
record twice, headers that count the kind wrongly; a 3.2 file holding format
3.1's inert nodes beside binder kinds, read); `tests/front/menv-run.fs`
(`BK.expl` of `tests/front/binder-merge.lean`, merged by the exporter
with `BK.impl`, explicit with its data, `tests/front/binder-merge.elab.ndjson`;
a domain's kinds; `lfc-arity` of `Nat.add` and of `Nat.rec`, kinds 1 0 0 0:
three values); `tests/front/meta-env.fs` (the fed mode over the whnf slice,
whose data is format 3.2 with seven records: `Nat.eq_or_lt_of_le`'s kinds
and a private matcher's motive's domain kinds are the records', the
export's after a refused read and for data read against another stage of
the same export); `tests/front/check_bk_init.py`, run by
`make reference-elab-data` on all of `Init`: `bk_mod`
(`Nat.mod_eq_sub_mul_div`), `bk_not_lt` (`Nat.not_lt_eq`) and `bk_lt_one`
(`Nat.lt_one_iff`) of `tests/front/bk-init.lf` elaborated node for node as
pinned Lean's (`tests/front/bk-init.golden`), each stopping without the
records (error 3 or 86: the word takes the wrong number of values), and
the wrong twin `bk-init-wrong.lf` refused with Lean's "Type mismatch"
(error 96). Planted faults `fe-bk-*` (`tests/mutants/faults.d/data-bk.toml`).

## Format 4: congruence lemmas and defeq tags (slice SD-a)

Plan FE9, slice SD-a of [TACTIC_SIMP.md](../design/TACTIC_SIMP.md) section 4, under the [import]/[format] gate
of [SIMP_DATA.md](../design/SIMP_DATA.md) (owner, 2026-11-18), which numbers the format; SD-a writes and reads
two of its additions, the rest come with SD-b. `ELAB_FORMAT=4 scripts/export-elab.sh OUTPUT EXPORT MODULE...`
runs `export_elab.lean --simp` and `export_elab.py --format 4`; without `ELAB_FORMAT` the output is format 3,
3.1 or 3.2, byte for byte as before. A format-4 file's header says `"format_version":4` (the number) and counts
every kind, `binder_kinds` and `congr` included; inert nodes and `binder_kinds` records are allowed as in 3.2.
A reader of format 3 refuses it as another format version (error 7); this reader still reads 3, 3.1 and 3.2.

| Record | Members | From |
| --- | --- | --- |
| `congr` | `name` (the lemma, a theorem), `fun` (the function), `hyps` (its hypotheses' places among the lemma's binders, increasing), `priority`, `rank` (its place in its function's list: highest priority first, the newest first among equal ones, the order simp tries them) | `congrExtension`, `Meta/Tactic/Simp/SimpCongrTheorems.lean:23-49` |
| `tag` | the tag `defeq` (format 4 alone): a theorem Lean holds to be proved by `rfl`, which simp's rfl flag and `dsimp` read | `defeqAttr`, `Lean/DefEqAttrib.lean:111` |

`{"congr":{"fun":["ite"],"hyps":[9,10,11],"name":["ite_congr"],"priority":1000,"rank":0}}` and
`{"tag":{"name":["Nat","add_zero"],"tag":"defeq"}}`. The finisher writes the `congr` records by function and
then rank, so each function's lemmas are a run of lines; it keeps a record when the export has the function and
the lemma, leaves it out when the export lacks the function, and refuses (exit status 1) an export that has
the function but not the lemma: simp would otherwise take another route than Lean's (TACTIC_SIMP.md section 4;
add the lemma to the slice's roots). `Init` holds 59 `congr` records and 1,691 `defeq` tags (SIMP_DATA.md's
counts, measured again on 2026-11-24); the test export `tests/front/simp-slice.ndjson` (roots
`tests/front/simp-slice.roots`) 7 and 33 (since simp slice SL1a-1 added the roots its tests need). `decide-slice` and `s2-slice` have functions without their lemmas
(`Array.foldlM`, `Exists`, `ite`, `dite`), so they stay at format 3.

**Read** by `src/front/elab-data.fs` (the version, the header, the defeq tag: a theorem, error 14; malformed
in an older format) and `src/front/simp-data.fs`, a kind added with `elab-add-kind`: members as for every
kind (errors 10-14, 19), the lemma named once (47), each function's records one run ranked 0, 1, 2, ... in
file order (48), the places increasing and below the number of the lemma's leading Pi binders (37).
`simp-congr-lemmas ( f -- c n outcome )` and `simp-defeq? ( d -- flag outcome )` answer unsupported, never
"none", for data of an older format. Tests: `tests/front/simp-data.fs` (unit, 24 fixtures of
`tests/front/simp-data/`, a heap sweep), `tests/front/test_simp_data.py` (the fixtures, the finisher, the
check); faults `tests/mutants/faults.d/simp-data.toml`. The check's "elaboration data:" line ends
with ", N congruence lemmas, M defeq tags" for format 4 (`cli-elab-format4`, `src/cli/leanforth-text.fs`).

## Format 4.1: realized congruence theorems (slice SD-b)

Plan FE9, slice SD-b of [TACTIC_SIMP.md](../design/TACTIC_SIMP.md) (the owner's question 3 of its section 0,
approved with the plan on 2026-11-24). `ELAB_FORMAT=4.1 scripts/export-elab.sh OUTPUT EXPORT MODULE...` writes
format 4 and, for every congruence theorem Lean realized in the library (Init has 256), a `realized` record. The
simp data's Lean part is `scripts/export_simp.lean` (plan task SD-b.6: moved out of `export_elab.lean`, whose
digest keys the Mathlib slice's cache): the defeq tag, the `congr` records and the `realized` records, joined by
`export-elab.sh` to `export_elab.lean`'s records under one header; formats 3 and 4 are written byte for byte as
before (Init's data of both compared with the earlier scripts, 2026-11-26). The header says
`"format_version":"4.1"` (a text, as 3.1 and 3.2) and counts `realized` too.

| Record | Members | From |
| --- | --- | --- |
| `realized` | `name` (a theorem `f.congr_simp`), `fun` (`f`), `kind` (`congr_simp`), `arg_kinds` (its argument kinds as `congrKindsExt` holds them: 0 fixed, 1 eq, 2 cast, 3 subsingletonInst) | `Meta/CongrTheorems.lean:405-446` (realizeConst), `congrKindsExt` |

`{"realized":{"arg_kinds":[1,3],"fun":["Decidable","decide"],"kind":"congr_simp","name":["Decidable","decide","congr_simp"]}}`.
The finisher keeps a record when the export has the theorem and its function, and leaves it out otherwise (Init's
export lacks 20 of the 256, of private functions); LeanForth then answers unsupported where simp would need that
theorem, as for a function the library has none for (Lean makes it in the user's file). The record has no
statement of its own: the theorem is the export's, checked by the kernel with the library.

**Read** by `src/front/simp-data.fs` as a kind added with `elab-add-kind-at` at level 1 (`src/front/elab-data.fs`): read in a
format-4.1 file alone (in format 4 an unknown kind, error 11, and not counted in its header); the theorem a
theorem of the library (errors 12, 14) and named once, one record a function (47); the theorem is the function's
`congr_simp` (37); `kind` the text `congr_simp` and the kinds numbers 0-3 (10). `simp-realized ( f -- r flag
outcome )` answers unsupported for older data. simp's `tryAutoCongrTheorem?` (`src/front/simp/congr.fs`) uses
the theorem when its kinds are the ones it computes (Lean's `mkCongrSimp?`, `Simp/Types.lean:793`). The check's
data line ends with ", N realized congruence theorems" (`cli-elab-format41`). Tests: `tests/front/simp-data.fs`,
`tests/front/elab-kinds.fs`, `tests/front/elab-kinds-sealed.fs` (the registry sealed by `context-new`), `tests/front/test_simp_data.py` (the finisher's 4.1, eight damaged 4.1 files);
faults in `tests/mutants/faults.d/simp-data.toml`. The test export `tests/front/simp-slice.ndjson` holds 5
realized theorems (`Decidable.decide.congr_simp` and `ite.congr_simp` among them) and, for plan task SD-b.8,
`ForM.forM` with its two congruence lemmas (Init has no second `@[congr]` lemma of `ite`). Not written yet (SD-b's
rest): the `simp` and `simp_left_out` records, `simp_set`, `simp_unfold`, simprocs, `backward_defeq`, the
`coe_decl` tag, the `refl` and `symm` sets, the `simp_helper` kind of `realized` (Init's `._simp_N` helpers, with
EX), the `reference-elab-data` comparisons of plan task SD-b.6 (b) and (c).

## Format 4.1: the default simp set (simp group 4)

Simp group 4 (plain `by-simp`; plan `.claude/work/briefs/simp-group-4-architect.md`) adds to format 4.1 the
default simp set and its simprocs, as `simp` (not `simp only`) reads them. `scripts/export_simp.lean` writes them
(nothing is added to `export_elab.lean`, whose digest keys the Mathlib slice's cache); `scripts/export_simp.py`
finishes formats 4 and 4.1 in place of `export_elab.py` (which it imports, unchanged: format 4 comes out byte for
byte as before) and `scripts/export-elab.sh` runs it for `ELAB_FORMAT=4` and `4.1`. A 4.1 file counts every kind
below in its header; one written before this (format 4.1 with `realized` alone) is refused as malformed (error 10).

| Record | Members | From |
| --- | --- | --- |
| `simp_set` | `name` `["simp"]`, `simprocs` `["simprocAttr"]` (the default sets only; error 52 otherwise or twice) | `simpExtension`, `simpAttrNameToSimprocAttrName` |
| `simp_lemma` | `set`, `origin` (a declaration), `inv`, `post`, `proof` (a theorem: the lemma or its `_simp_N` helper), `priority`, `perm`, `rfl` (its proof's `defeq` tag, error 50), `backward_rfl`, `keys`, `rank` | the default set's `pre` and `post` trees, `SimpTheorem` (SimpTheorems.lean:155) |
| `simp_left_out` | `set`, `post`, `keys` (foreign constants allowed), `rank`, `priority`, `origin`, `proof` (names, not both the library's: error 51), `reason` (`not_exported`) | a tree value whose origin or proof the export lacks |
| `simp_unfold` | `set`, `name` (a declaration) | `toUnfold` |
| `simproc` | `name` (a Lean function: a well-formed name, kept whatever the export holds, as dotted text less its macro scopes, `Name.eraseMacroScopes`: `UInt8.reduceEq._@.Lean…._hyg.N` is kept as `UInt8.reduceEq`; simp's simproc ports are found by it), `keys` (foreign constants allowed), `post`, `rank`, `dsimproc` | `simprocExtension`'s trees, `builtinSimprocDeclsRef` |

The lemma record is SIMP_DATA.md's `simp`, written `simp_lemma` so that no record kind is a folder name of the
checkout. The finisher keeps a lemma when the export has its origin and its proof (else `simp_left_out`, its rank
kept), a definition to unfold when the export has it, and drops a lemma or simproc with its whole root when its root
key names what the export lacks (no term of the export reaches it); it refuses a kept lemma whose proof is no theorem
and ranks under a root, per phase, that are not 0, 1, 2, .... `Init` (2026-11-26, 2 s of pinned Lean): 10,296
lemmas (1 pre: `binderNameHint.eq_1`), 1,917 of them through a `_simp_N` helper, 898 with `rfl` (each its proof's
`defeq` tag), 31 definitions to unfold, 341 simprocs (5 pre, 244 dsimprocs); 4.29 MB of raw records. The simp slice
(`tests/front/simp-slice`): 194 lemmas kept, 4,203 left out, 2 definitions to unfold, 207 simprocs; its data grew
from 0.43 to 2.18 MB.

**Read** by `src/front/simp-set-data.fs`, kinds added with `elab-add-kind-at` at level 1: members as for every kind (errors
10-14, 19, 22), keys one term (30), the checks of the table. Ranks are checked when a root is built
(`src/front/data-index.fs`), not when the file is read: two records of one root key with one rank, or a rank no
record of the root has (a gap), refuse the index, and `by-simp` stops with error 504 (exit 4: "elaboration data
refused"), whatever the walk had made of it (review of simp group 4, B2; `tests/front/test_simp_data.py` part 4).

What the data are trusted for (review of simp group 4, L3). The records' SHA-256 in the header and the export's
manifest bind the data to the export, so a changed record without a new digest is refused (error 21). Within data
whose digest is right, the checks above refuse malformed records, but several changes are read as Lean's own
choice and change which lemma `by-simp` uses, never what the kernel accepts: a lemma's priority (and_true at 1001
is tried before and_self), a lemma's post flag, its keys moved under another root key of the same shape, two ranks
of one root swapped, and a simproc's keys. The kernel checks every proof a lemma or simproc gives, so such data
can make `by-simp` prove a goal with another term than Lean's, or not prove it; it cannot make a false statement
accepted. The data are as trusted as the export that wrote them (`scripts/export-elab.sh`, pinned Lean).
`simp-default? ( -- flag )` is true only for 4.1 data holding the `simp_set` record; `by-simp` answers unsupported
without it. The check's data line ends with ", N default simp lemmas, N left out, N simprocs, N definitions to unfold" for such data (`cli-elab-simp-set`). Tests: `tests/front/simp-data.fs` (the slice's data, 21 fixtures of `tests/front/simp-data/`, a heap
sweep), `tests/front/test_simp_data.py` (the fixtures; `export_simp.py` kept, left-out and dropped records, format 4
byte for byte, three refusals); faults in `tests/mutants/faults.d/simp-group4.toml`.

## Format 4.2: the equation data

Simp family, data piece D (2026-12-03; brief `.claude/work/briefs/simp-data-piece-implementer.md`) adds what
`unfold`, `simp [f]` and, in the next batch, `ext` need. `ELAB_FORMAT=4.2 scripts/export-elab.sh OUTPUT EXPORT
MODULE...` writes it: `scripts/export_simp.lean --format=4.2` makes pinned Lean realize every equation theorem of
the modules' definitions under the main module `LeanForthEqns`, and `scripts/export_simp.py` finishes the records
against EXPORT. `"format_version":"4.2"` (a text); the header counts every kind of 4.1 and the six below. A 4.1
file is read as before and every question below answers unsupported for it; a 4.1 file holding one of these
kinds is refused (error 11), as is a malformed member (errors 10-14, 30, 37, 53).

| Record | Members | From (Lean 4.35.0) |
| --- | --- | --- |
| `recursive` | `name` (a definition) | `isRecursiveDefinition`, the `recExt` set (Elab/PreDefinition/RecExt.lean:32) |
| `eqns` | `name` (a definition), `eqns` (its theorems `name.eq_1` ... `name.eq_n` in order; none only with the moves below, for a `getEqnsFor?` of `some #[]`, as `PEmpty.elim`'s), `on_demand` (Init's environment lacks them: Lean realizes them in the user's file, `realizeConst`, which also moves the `_simp_N` helper counter), `unfold` (`name.eq_def` as `getUnfoldEqnFor?` with `nonRec` false gives it: the library's own, recursive or not, else a `recursive` definition's realized one; else null), `unfold_on_demand`; optional (2026-12-04, all four or none: see "The moves" below) `eqns_moves`, `eqns_brings`, `unfold_moves`, `unfold_brings` | `getEqnsFor?` (Meta/Eqns.lean:255), `getUnfoldEqnFor?` (:312-332: the environment's eq_def first, :316-318; a realized one only for recursive definitions unless `nonRec`), names by `mkEqLikeNameFor` (:79) |
| `eqns_left_out` | `name` (a definition or matcher whose theorems the export lacks, or whose realization threw in pinned Lean) | the finisher; the exporter |
| `match_eqns` | `matcher`, `eqns` (templates `_private.<module>.0.<matcher>.eq_k` in order), `splitter` (`<...>.splitter`), `module` (`["LeanForthEqns"]`) | `Match.getEquationsFor` (Meta/Match/MatchEqs.lean:143-151, `mkPrivateName`) |
| `ext` | `name` (a declaration: `propext` is one), `priority`, `keys` (one term), `rank` | `Ext.extExtension`'s tree (Elab/Tactic/Ext.lean), its ranked values; data only, for the next batch |
| `backward_defeq` | `name` (a theorem) | the `backward_defeq` tag |

The matcher templates are private to a module. LeanForth names a `.lf` file's module as `lean FILE` does
(`moduleNameOfFileName`, Shell.lean:542-551: `tests/x.lf` is `tests.x`, a file outside the current folder
`_stdin`); the Init harness (`tests/front/simp-init.lean`) uses the theorem's Init module. A user of a template
replaces `LeanForthEqns` with that module and checks the instance with the kernel. Simp's `toUnfold` set is format
4.1's `simp_unfold` (31 definitions in Init); 4.2 adds each one's equations through `eqns`.

**Read** by `src/front/eqn-data.fs` (kinds added with `elab-add-kind-at` at level 2): `lf-recursive? ( d -- flag outcome )`,
`lf-eqns-for ( d -- a n outcome )`, `lf-unfold-eqn-for ( d -- thm flag outcome )`, `lf-eqns-on-demand?`,
`lf-unfold-on-demand?`, `lf-match-eqns-for ( m -- r flag outcome )` with `lf-match-eqns@` and
`lf-match-splitter`, `lf-ext@`, `lf-ext-keys`, `lf-ext-rank`, `lf-backward-defeq?`, and (2026-12-04)
`lf-eqns-known? ( d -- flag )` with `lf-eqns-moves`, `lf-eqns-brings`, `lf-unfold-moves`, `lf-unfold-brings ( d --
a n )` (cells of declarations; none when not known). A declaration with no record
answers none (`0 0 outcome-ok`); older data, or a declaration left out, answers unsupported, never none. The
callers are `by-unfold` and `simp [f]` (simp family slice 2, `src/front/eqns.fs`).

**The moves** (review simp-family-2, re-check R1, 2026-12-04). A helper `_simp_N` takes its N from a counter
(`auxDeclNGen`, CoreM.lean:576-583) that `realizeConst` (Meta/Basic.lean:2728-2748) moves once for each constant
it realizes at the caller's level, unless the constant is on the caller's branch already; the realization runs in
a state of its own, so the constants it realizes in turn move nothing there but come onto the branch with it. What
`getEqnsFor?` realizes there is more than its `eq_N`: mkEqns' `eq_def` (Elab/PreDefinition/Eqns.lean:30-39), the
splitters of the matches it splits (:285-308, through `Match.getEquationsFor`, Match/MatchEqs.lean:143-151), a
well-founded definition's copied `eq_def` (WF/Eqns.lean:52-74). The exporter therefore runs each call in a fresh
environment (the one just after the import) and writes, in order, the constants of its `Meta.realizeConst` trace
nodes (`eqns_moves`, `unfold_moves`: as many as the counter moved, each one of the constants that came) and the
other constants that came (`eqns_brings`, `unfold_brings`). Every one is new by construction: the exporter stops
if a call realizes a constant Init holds. `eqns.fs` moves the counter (`lf-aux-realized`) for each move not on the
branch and puts the brings on it (`lf-aux-brought`). The four members are optional, so data written before them
is still format 4.2 and is read: without them a call whose result the library holds moves nothing and one realized
on demand leaves the counter not known (`lf-aux-unsure`: a helper after it is not supported yet, never misnamed).
Some of the four but not all is refused (error 10), a name not declared too (12). The exporter leaves the four
out when the trace and the counter disagree or a call throws (3 definitions of Init), the finisher when a move is
a constant the export lacks (28 more, as `congr_simp` theorems); a brought constant the export lacks is dropped
(every call that moves it is then not known). A record of no equations and no `eq_def` is read only with its
moves, so both write it without them as `eqns_left_out` (unsupported; none of Init's). A reader from before
these members (main up to `fba67b20`) refuses data holding them as malformed (error 10), failing closed; the
version stays 4.2 because no released reader reads format 4.2. Init's data of 2026-12-04: 10,456 `eqns` records, 10,425 with their
moves. `tests/front/check_eqn_moves.py DATA EXPORT` compares the rule with pinned Lean's counter
(`tests/front/eqn-moves.lean`, about 30 s) for every Init definition, each call alone and in turn, and for each pair
of calls on two definitions where one brings what the other moves; on 2026-12-04: 10,626 definitions (36 not in
the export, skipped), 53,022 sequences (72 across two definitions), 52,893 the same, 129 marked (125 not known, 4
unsupported), 0 unmarked differences; planted faults (brings dropped, brings counted as moves) give 72 and 2,169.
The commands: `ELAB_FORMAT=4.2 LEAN=... scripts/export-elab.sh DATA EXPORT Init` on the export
`scripts/export-eqns.sh` writes (with its manifest), then `LEAN=... python3 tests/front/check_eqn_moves.py DATA
EXPORT`; `make reference-eqn-moves LEAN=...` runs both (`tests/front/eqn-moves.sh`, with
`tests/front/init-data.sh`, which `make reference-simp-init` shares; `INIT_EXPORT=` an export of SHA-256
`cd2dc76a...` skips the export, about 4 minutes without), and `make daily` runs it every night (slice 3b).
`tests/front/test_eqn_data.py` ties the script's model to `src/front/eqns.fs` on the sequences the slice's
unit tests measure (`tests/front/tactics/simp-unfold/test.fs`): the same moves, the same not-known calls.

**The Init equation layer.** `scripts/export-eqns.sh OUTPUT [--layer-only] Init` writes Init's export byte for byte
(SHA-256 `c1b2071a...`) followed by the equation theorems, splitters, matcher templates, the 1,917 `_simp_N`
helpers of the default simp set and (since simp batch 8, 2026-12-12) the 47 instances of Init's instance table under
a private name (`_sizeOf_inst` excepted), which leanexport leaves out (internal names), with their dependencies, so
that instance search finds them as Lean's does; LeanForth's kernel checks it like any export (all 47 accepted; a
slice of two of them with one value replaced by another theorem's is rejected). Measured 2026-12-03 (Lean 4.35.0,
Gforth 1.0, 10 cores, `--jobs 6`; the export and whole check again 2026-12-12 with the instances, `--jobs 4`):

| What | Init | Init with equations |
| --- | --- | --- |
| Definitions with equations | | 10,491 (10,180 of their eq_N realized on demand) |
| eq_N / eq_def theorems | | 11,572 / 383 (162 on demand); 383 recursive definitions |
| Matchers: equations, splitters | | 2,625: 5,047 equations, 2,625 splitters (6 matchers fail in Lean) |
| Export (bytes, lines) | 345,690,182, 6,452,982 | 382,412,558 (+10.6%), 7,024,780; SHA-256 `cd2dc76a...` (the first 382,014,531 bytes the export of 2026-12-03, `46177ccb...`, without the instances) |
| Lean: realize, write | | 14.1 s, 91.9 s (108 s wall, 2.9 GB) |
| Kernel check, layer on Init's snapshot | | 136.7 s wall (240.9 s CPU), 19,514 checked, 822 MB (2026-12-03) |
| Kernel check, whole export | | 207.8 s wall (730.6 s CPU, gforth-fast, `--jobs 4`), 78,995 accepted (78,863 before the instances), 1.09 GB |
| Snapshot | 132,923,392 | 147,423,232 (+10.9%); layer alone 14,368,768 (2026-12-03) |

`leanforth check --snapshot INIT.lfsn --save-snapshot LAYER.lfsn OUTPUT` saves the layer; `--elab-data` does not
yet go with a layered snapshot, so the Init simp harness (`SIMP_INIT_EQNS=1 make reference-simp-init
INIT_SNAPSHOT=S`) takes the whole export's snapshot (`leanforth check --save-snapshot S OUTPUT`). Its counts on
2026-12-03, each theorem's helper theorems compared with pinned Lean's too (universe parameters, type, value): with
format 4.1 and Init alone, 186 of 640 equal to Lean's node for node, 80 helpers equal, 48 refused for a left-out
`_simp_N` helper; with format 4.2 and the equation layer, 217 equal, 110 helpers equal, no left-out helper; in both,
0 accepted with another term, statement or helper.

Tests: `tests/front/eqn-data.fs` (the equation slice `tests/front/eqns-slice.ndjson`, cut by
`scripts/export-slice.py` from the roots of `tests/front/eqns-slice.roots` in the export with equations and
re-exported by `scripts/ndjson-reexport.sh` (the slice of that export is not yet the re-exporter's fixed point:
its name indices start at 2; since 2026-12-04 with `List.merge`, well-founded, and `PEmpty.elim`, whose
`getEqnsFor?` gives no equations), and its 4.2 data; 34 fixtures of
`tests/front/eqn-data/` (four of them moves refused: some members, not a list, an unknown name, another member);
the moves of `Nat.add`, `Nat.pred` and `bne`; a heap sweep; a context freed), `tests/front/test_eqn_data.py` (the
fixtures, and four whole files: `no-sunfold-add.elab.ndjson`, the slice's data without `Nat.add`'s smart-unfolding
record, which `tests/front/tactics/simp-unfold/test.fs` reads for a recursive definition without smart unfolding;
`no-unfold-natabs.elab.ndjson`, the slice's data without `Int.natAbs`'s `eq_def` as the exporter wrote it before
2026-12-04, which `tests/front/tactics/unfold/test.fs` reads for a refusal; `no-moves.elab.ndjson`, the slice's
data without the moves (as written before 2026-12-04), and `held-def-add.elab.ndjson`, `Nat.add`'s `eq_def` held
by the library and its equations on demand, which `simp-unfold/test.fs` reads for the counter not known and for
each call's own flag; the finisher kept, left-out and dropped records and moves, pinned Lean's own left-out
records and its refusal); `tests/front/tactics/unfold/counter.lf`'s twins (`cnt4`, `brought`, `pred2`,
`pred_first`, each helper named as pinned Lean names it); the sweep above; faults in
`tests/mutants/faults.d/eqn-data.toml` and `simp-family-2.toml`.

## Format 4.3: the merged binders

lean4export numbers expressions with Lean's `BEq Expr` (`Expr.eqv`), which ignores binder names and kinds:
expressions that differ only in binder kinds share one node, written with the kind of the first one it meets
(`tests/front/binder-merge.lean`: `BK.impl`'s and `BK.expl`'s type are node 480, implicit). Since the review of
simp batch 7 (M1) every binder `src/front/lib-decode.fs` decodes is therefore marked as the export's and never
read as Lean's own. Format 4.3 (simp batch 8, task B2) is format 4.2 and one kind that lists, for one export,
the lambda and Pi nodes that stand for expressions of more than one binder kind. Every other lambda or Pi node
of that export stands for expressions of its written kind alone, which is then Lean's own.

| Member | Value |
| --- | --- |
| `exprs` | the export's expression count |
| `digest` | FNV-1a (64 bits) over its nodes' codes in order, a code the node's tag times 4 plus its binder kind (tags: `bvar` 0, `sort` 1, `const` 2, `app` 3, `lam` 4, `forallE` 5, `letE` 6, `natVal` 7, `strVal` 8, `proj` 9, `mdata` 10) |
| `complete` | whether every binder the generator walked had a node |
| `nodes` | the listed export expression indices, ascending across the records, at most 4096 a record |

`scripts/export_simp.lean --merged-binders [--layer] MODULE... [-- NAME...]` replays lean4export's
numbering (`LeanExport.dumpConstant` over the export's constants, its output discarded: the modules' own
constants, the names given to `scripts/export.sh` after `--`, or with `--layer` Init and its equation layer as
`scripts/export-eqns.sh` writes it), then walks every expression the export wrote (types, values, constructor
and recursor types, recursor rules' right-hand sides, each after lean4export's own normalization) and lists each
node at which it meets a lambda or Pi of another kind than the one written. `scripts/export-elab.sh` runs it
for `ELAB_FORMAT=4.3` (`MERGED_LAYER=1` for the equation layer's export) and `scripts/export_simp.py --format
4.3` refuses the file, writing nothing, for records that disagree on `exprs`, `digest` or `complete`, an
`exprs` or `digest` other than the export's own (the generator's numbering is not the file's), nodes not
ascending or not lambdas or Pis of the export, and a list that misses a node whose kind a `binder_kinds` record
gives otherwise.

The reader (`src/front/merged-binders.fs`, `lf-merged-own? ( e stage -- flag )`) checks, when it reads the
first record, that the stage's tier is the export's image one record a node (batch 10, 2026-12-12): one walk
of the tier's expression records in number order (a `letE` spans two numbers) counts them and folds their
codes into the same FNV-1a digest (`src/lib/hash32.fs`'s `fnv64-step`). When the count is `exprs` and the
digest the first record's, record `k` of the tier is export node `k`, on a run from the export and on a run
from a snapshot alike; each listed index is then translated by a cursor that steps the records in that order,
and a later record whose digest is another is error 54 (review of batch 10, L4). This rests on the tier being
filled in the export's order (the assumption `merged-binders.fs`'s header states).
`lib-decode.fs` gives a decoded binder its own kind when the data is of format 4.3, read against that stage,
every record complete, the list in force (count and digest; a 64-bit host; a stage that did not continue
another's tier), and the binder's tier expression is one of the records walked and is not listed. Otherwise
the binder stays the export's, as before: with data older than 4.3, a list not complete, a tier that held more
or other records when the list was read (one made before the read; an export that repeats an expression, which
hash-consing merges, beside another record), or for an expression the tier made later. Records that disagree
on `exprs` or `complete`, a node not above the one before it or not below `exprs`, and, when the list is in
force, a node that is no lambda or Pi are error 54. On Init's export (6,601,139 nodes, 12,545 `letE`, so
6,613,684 tier numbers) the list is in force from the export and from its snapshot; the walk takes 0.27 s on
gforth-fast.

| Export | Nodes | Listed | Generator |
| --- | --- | --- | --- |
| `tests/front/binder-merge.ndjson` | 506 | 3 (480, 484, 487) | under a second |
| Init with its equation layer (`scripts/export-eqns.sh`, SHA-256 `cd2dc76a...`) | 6,601,139 | 1,528 | 180 s wall, 3.6 GB (2026-12-12) |

On the fixture, `BK.solo`'s type node is no other expression's: `myid BK.solo Nat.zero` is accepted, as by
pinned Lean, where the export's mark refused it (136); `BK.zr`'s type, node 487, stays the export's
(`myid BK.zr Nat.zero`: 136, the cost of a merged node), and `myid BK.takesImpl BK.zr` reaches Lean's implicit
lambda (133, not supported yet), still refused, as by Lean. Tests: `tests/front/merged-binders.fs` (the
fixture's data and the fixtures of `tests/front/merged-binders/`, written by `tests/front/test_merged_binders.py`,
which also tests the finisher; a heap sweep; a context freed), `tests/front/menv-run.fs` (decoded binders),
`tests/front/front.fs` (t2, t3, t7); faults in `tests/mutants/faults.d/simp-b8-b.toml`. `make
reference-simp-init`'s `SIMP_INIT_EQNS=1` run reads format-4.3 data (`tests/front/init-data.sh 4.3`): with it
the wrong twins `w_lam_foldl` and `w_lam_head` stop as Lean does (500, 97; 133 without the list, as their
`\ Unmerged:` lines say), and `lam_foldl` and `lam_head` elaborate as Lean does on the export and, since batch
10, item 1, in the check from Init's snapshot too: accepted, their terms equal to pinned Lean's.

## Format 4.4: the refl lemmas and coe_decl

Format 4.4 (batch 12) is format 4.3 and two more pieces of Lean's environment that the elaborator reads:
the `@[refl]` lemmas, which `rfl` applies to a relation other than `Eq` (`Lean.MVarId.applyRfl`,
`Meta/Tactic/Rfl.lean:98-117`), and the `@[coe_decl]` tag, which marks the coercion functions `expandCoe`
unfolds (`Meta/Coe.lean:21-77`). Since batch 12 the format level is one number (`elab-add-kind-at ( form clear
c-addr u level -- kind )`, `elab-format-at? ( level -- flag )`): a kind of level N is read in a file of
version 4.N or later, and the reader knows the versions up to 4.5 (`ed-level-last`; before batch 1e of the
converter, up to 4.4, and "4.5" was error 7).

| Record | Members | From |
| --- | --- | --- |
| `refl` | `name` (a declaration), `keys` (one term: `DiscrTree.mkPath` of the relation, as the attribute computes it, `Rfl.lean:55`), `rank` (its place under its root key in the depth-first walk of `reflExt`'s tree) | `reflExt`, `Rfl.lean:26-30` |
| `tag` | the tag `coe_decl` (format 4.4 alone): a definition `expandCoe` unfolds | `coeDeclAttr`, `Meta/Coe.lean:21` |

Since batch 13 the elaborator reads the tag (`meta-env.fs`'s `lf-menv-coe-decl?`, Lean's `isCoeDecl`): a
coercion the CoeT search finds is expanded by `front/coerce.fs` as Lean's `expandCoe` does, the tagged heads
unfolded to Lean's term (`@Nat.cast Int instNatCastInt n`); with data older than 4.4 a coercion found stops
not supported yet (131), as before.

`{"refl":{"keys":[{"arity":0,"const":["Iff"]}],"name":["Iff","refl"],"rank":0}}` and
`{"tag":{"name":["CoeT","coe"],"tag":"coe_decl"}}`. `scripts/export_simp.lean` writes both (`reflRecords`,
`coeDeclRecords`) for every format from 4 on and `scripts/export_simp.py` keeps them only for `--format 4.4`,
so the files of formats 4 to 4.3 stay byte for byte as before (`export_elab.py` and its digest, the Mathlib
slice's cache key, are unchanged). The finisher leaves out a lemma whose root key names a constant the export
lacks (no goal of the export has its relation), refuses (nothing written) a kept lemma or key the export lacks
and ranks under a root that are not 0, 1, 2, ..., and writes a `coe_decl` tag for each tagged constant the
export has, sorted. Init holds 4 `refl` lemmas (`Iff.refl`, `List.Perm.refl`, `Array.Perm.refl`,
`Vector.Perm.refl`) and 14 `coe_decl` tags; `import Lean` has 24 lemmas.

**Read** by `src/front/elab-data.fs` (the tag: of a definition, error 14; malformed before 4.4, like an
unknown tag) and `src/front/refl-data.fs`, a kind added at level 4: members, names, keys and numbers as for
every kind (errors 10-14, 19, 22, 30); two lemmas of one root key with one rank, or a gap, refuse that root at
its first query (`src/front/data-index.fs`, invalid), never read as "no lemma". `lf-refl-match ( e -- a n
outcome )` is `reflExt`'s `getMatch` of a relation under `withReducible` (`getMatchCore`), the lemmas in Lean's
order, and answers unsupported for data older than 4.4. rfl (`src/front/meta-tactic/goal.fs`, `mrf-other`)
asks it once the sides of a relation other than `Eq` are defeq: no lemma is Lean's error 529, "Tactic `rfl`
failed: No `[refl]` lemma registered for relation", with its hint and the goal at type `rel lhs lhs`, an
ordinary failure that `try` undoes (rw's closing `try (with_reducible rfl)`); a lemma (applying it is not
ported) and data without the table stay 93, not supported yet. LeanForth prints the relation with its implicit
arguments (`@LT.lt Nat instLTNat`) where Lean prints `LT.lt`: the printer does not know a library constant's
parameters (a gap of every message, not of this one).

Regenerate Init's data with the equation layer (the export of `scripts/export-eqns.sh`, SHA-256
`cd2dc76a...`) with `INIT_EXPORT=EXPORT LEAN=... bash tests/front/init-data.sh 4.4 DIR` (4 minutes wall on
2026-12-13): `DIR/init.elab.ndjson`, whose 4.3 part is byte for byte the 4.3 file's, plus the 4 `refl` lines
and 14 tags. Tests: `tests/front/refl-data.fs` (the fixtures of `tests/front/refl-data/`, written by
`tests/front/test_refl_data.py`, which also tests the finisher and, with `--check`, rfl through `bin/leanforth
check`), the Init harness's fixed cases `not_lt_zero_rw` (accepted, its term pinned Lean's) and
`w_rfl_lt_self` (529), each `\ Needs: refl`; faults in `tests/mutants/faults.d/b12.toml`.

## Format 4.5: protected names, aliases and binder names

Format 4.5 (converter batch 1e) is format 4.4 and three pieces of Lean's environment that name resolution and
the converter read (`docs/user/CONVERT.md`): which constants are protected, which projections are a parent's
subobject field, the alias table `export` fills, and each theorem's own binder names where the export gives
others.

| Record | Members | From |
| --- | --- | --- |
| `tag` | the tag `protected` (format 4.5 alone): a protected constant, of any kind (an inductive type too) | `isProtected`, `Modifiers.lean:20` |
| `tag` | the tag `subobject` (format 4.5 alone): the projection function of a subobject field (a parent's `toB`), which Lean's `findField?` follows past the structure's own fields; no inductive type | `StructureFieldInfo.subobject?`, `Structure.lean:31-45`, `findField?` `:197-201` |
| `alias` | `name` (a name, which no declaration needs to have), `target` (a declaration) | `aliasExtension`, `ResolveName.lean:56-92` (`export A (x)` in namespace `B` makes `B.x` stand for `A.x`) |
| `binder_names` | `name` (a theorem, once), `names` (one name a leading Pi binder of its type, in order; `[]` is the anonymous name) | the theorem's type in Lean, where lean4export writes another theorem's names for a node it shares (its `Expr ==` ignores binder names) |

`{"tag":{"name":["Nat","min"],"tag":"protected"}}`, `{"alias":{"name":["min"],"target":["Min","min"]}}` and
`{"binder_names":{"name":["Array","all_eq_true_iff_forall_mem"],"names":[["α"],["p"],["xs"]]}}`.
`scripts/export_simp.lean` writes the protected, subobject and alias records for every format from 4 on
(`protectedRecords`, `subobjectRecords`, `aliasRecords`) and the binder names in its `--merged-binders` run (`binderNameRecords`:
the export made again, as for the merged binders, each theorem's leading binders compared with the names the
file writes for their nodes); `scripts/export_simp.py` keeps them only for `--format 4.5`, so the older files
stay byte for byte as before. The finisher writes a `protected` tag for each protected constant the export
has and a `subobject` tag for each subobject projection it has, each sorted; refuses (nothing written) an alias whose target the export lacks, since a resolver that missed
it would take another name; and keeps the binder names of each theorem the export has, refusing those of
another kind of declaration or of another count than the export's type's leading binders. Init holds 5,595
protected constants, 139 aliases and 1,633 theorems with other binder names (2026-12-16).

**Read** by `src/front/elab-data.fs` (the tags, `elab-tag-protected` and `elab-tag-subobject`; a subobject
tag of an inductive type is error 14; malformed before 4.5, like an unknown tag) and
`src/front/name-data.fs`, two kinds added at level 5: members, names and kinds as for every kind (errors
10-14, 22); a theorem's binder names given twice, error 55; another count, error 37. A name is kept as its
text, its parts joined by dots; one with a number part (a hygienic name) as the empty text. The interface:
`lf-names-data? ( -- flag )` (data of 4.5 or later), `lf-alias-each ( c-addr u xt -- )` (xt ( t-addr t-u d
-- ) on the target of each alias of the name, in file order), `lf-names-of ( d -- b true | false )` and
`lf-names-at ( b i -- c-addr u )`. Used by the converter (`src/cli/leanforth-convert.fs`): a constant's
protection and the aliases for Lean's `resolveGlobalName` (`src/core/resolve-name.fs`), so a short name
inside a namespace or an open resolves as Lean resolves it where older data stops ("a short name found
through a namespace (protection unknown)"); and `src/cli/convert-stored.fs`, a binder Lean added to a
theorem written with Lean's name. The authoring words (`check FILE.lf`, `src/author/namespaces.fs`) do not
read them yet: a short name reaching a library constant still stops there (error 55 of the author).

Regenerate Init's data with `INIT_EXPORT=EXPORT LEAN=... bash tests/front/init-data.sh 4.5 DIR` (the export
of `scripts/export-eqns.sh`, SHA-256 `cd2dc76a...`; 6 minutes wall on 2026-12-16): `DIR/init.elab.ndjson`,
whose 4.4 records are the 4.4 file's, plus the tags, aliases and binder names. Tests:
`tests/front/name-data.fs` (the fixtures of `tests/front/name-data/`, written by `tests/front/test_name_data.py`,
which also tests the finisher), `tests/core/resolve-name.fs` (the aliases), `tests/convert/library.fs` (the
converter's answers with and without the data), and `make reference-convert-hand` with the data
(`HAND_ELAB=DIR/init.elab.ndjson`).

## Unification hints: not in the data

Lean keeps every `unif_hint` in `unificationHintExtension`'s discrimination
tree (Meta/UnificationHint.lean:37), keyed by the hint's left-hand side, and
`isDefEqOnFailure` tries them when a unification would fail (:99). The data
does not carry them. Instead the front end's `isDefEq` answers *unsupported*,
never "not equal", for a failure whose side has a definition or a projection
node at its head (`src/front/defeq.fs`, `de-hint-key?`; with data of `Init`
alone, whose one hint is `Not p =?= p → False`, it asks whether the side is a
`Not`). That covers every hint of pinned Mathlib, as pinned Lean lists them
(`tests/front/unif-hints.lean`, run on 2026-11-18 with Mathlib's `.lake`
build: 6.9 s, 8.8 GB; its output is `tests/front/unif-hints-mathlib.golden`,
which `make test-elab-data-e2e` checks):

| Key (Lean's `DiscrTree.Key`) | Kind | Hints |
| --- | --- | ---: |
| `Not`, 1 argument | definition | 1 (`Init`'s) |
| `Shrink`, 2 arguments | definition | 1 (`CategoryTheory.FunctorToTypes`, in `ShrinkYoneda`) |
| projection 0 of `CategoryTheory.Functor`, 1 argument | projection | 16 (`yoneda_obj_obj_eq_hom` and its `'`, `ulift` and `coyoneda` forms, `forget_obj_eq_coe` of `RingCat`, `CommRingCat`, `SemiRingCat`, `CommSemiRingCat` and `AlgebraicGeometry.Scheme`, `Scheme.forgetToTop_obj_eq_coe`, two hints of `Sites.DenseSubsite` and `Limits.Indization`) |
| projection 0 of `Action` | projection | 4 (`Rep.barComplex`, `Rep.standardComplex`, `Representation.LinearizeMonoidal`) |
| projection 0 of `Rep` | projection | 1 (`Rep.barComplex`) |
| projection 0 of `SSet.S` | projection | 2 (`SSet.Subcomplex.N`) |
| projections 0 and 1 of `SSet.Subcomplex.Pairing` | projection | 2 |

So 27 hints of Mathlib's own (all in category theory, representation theory
and simplicial sets) and `Init`'s one: one keyed at a definition, 26 at a
projection. The design (MATHLIB_FRONT.md O7) had taken their keys for
definitions (`Prefunctor.obj`, `Quiver.Hom`); Lean keys a hint by its side
reduced at reducible transparency, where a projection function unfolds to a
projection node, so `de-hint-key?` also takes a projection node at the head
(slice MF1, branch `data-bk`). A table of hints in the data waits for a
theorem that needs one.

## Tests and evidence

- `make test-elab-data` (in `make test`):
  - `tests/front/elab-data.fs` tests the key store's words on keys made
    by hand: each form, equality and hash, one term, and full when the
    heap has no room. It tests the reader's words:
    - every kind read back: instances with keys and ranks, left-out
      instances with foreign keys and literals, classes, tags, matchers,
      projections;
    - eliminators found by kind and type;
    - a refused read keeps nothing, and a later read replaces an earlier
      one;
    - a missing file, a read during a read, a sealed stage and a name
      two declarations of the stage have (error 13) are refused;
    - each allocation of a read in a new context refused in turn: full,
      never another outcome, no block kept;
    - error codes and texts; BASE kept;
    - format 3.1 (`tests/front/format31.elab.ndjson`, which
      `test_elab_data.py` writes): an inert node of each kind read back,
      its body inert and not usable, a lambda with an anonymous binder, a
      default instance of one class at ranks 0 and 1, both kept; a
      format-3 read after it.
  - `tests/front/whnf.fs`: an inert body is neither decoded nor unfolded
    by (*unsupported*), and unfolds again once the mark is cleared; an
    inert node in a body not marked is refused by the decoder itself.
  - `tests/front/check_s2.py`: the S2 slice's data with an inert node in
    `Nat.add`'s body (format 3.1, `--no-manifest`): `02-add-zero-rfl.lf`
    and `s2w-add-zero-rfl.lf` exit 2 (unsupported), `09-zero-add-rfl.lf`
    exits 0.
  - `tests/front/elab-check-lf.fs` tests the check step: `--no-manifest`
    hashes the library again, and refusing the hash's buffer gives error
    26, full.
  - `tests/front/test_elab_data.py` tests:
    - the finisher: kept and left out, the tree kept whole, deterministic,
      format 3 when no body holds inert metadata, 35 refusals (a
      smart-unfolding body of a theorem, naming a later node or level,
      with an unknown annotation, Lean's `noindex`, `save_info` false, a
      `TermCongr` hole with its keys swapped, without its index or with an
      index or flag of the wrong form, a root beyond its nodes or an
      unknown binder info among them), a body naming what the export
      lacks kept and counted; a RAW body with the three kinds of inert
      metadata and an anonymous binder written as format 3.1, exactly the
      format-3.1 fixture's body, and read by `leanforth check`;
    - pinned Lean's list of Mathlib's unification hints
      (`tests/front/unif-hints-mathlib.golden`): 28, each keyed at a
      definition or a projection ([above](#unification-hints-not-in-the-data));
    - the schema: 302 good lines and 39 wrong ones;
    - the [error catalogue](#errors) against the reader's;
    - the command line: the good data with an export, a snapshot and
      `--no-manifest`, 16 eliminators (the table grows), 12 accepted
      variants (an erased left-out instance the library has, a
      discriminant's name, a matcher into `Prop` only, a projection key of
      the slice's structure and of one it lacks, a string literal key, a
      default rank at the limit, a body naming a constant the slice lacks,
      a body with a node of every form, a body with no recursion
      argument and one beyond its type's binders, a body of a
      universe-polymorphic definition), the format-3.1 fixture and a 3.1
      file without an inert node, the verdicts
      unchanged, and 4 misuses (a layered snapshot among them);
    - 198 damaged files, each refused with its line, code, text and exit
      status and never "accepted": format 1's checks, format 2's (codes
      27-37, the key forms, ranks, matchers, projections, every record
      kind with a member added), format 3's (codes 41-45, 12 and 14,
      malformed nodes, levels, references and annotations of a body,
      max and imax levels, and a polymorphic body with no or other
      universe parameters), format 3.1's (an inert node in a format-3
      file, of another key, with a key that is no text (a name, a number,
      null: malformed, review L3), malformed or naming itself, `save_info` as an
      annotation, a default instance of two classes or twice at one rank,
      and six other versions: 3.1 as a number, "3", "3.2", "3.10", "3.1 "
      and 31), and a format-1 and a format-2 file.
  - Never run by `make test` (9 blocks, listed with their reasons in
    `tests/ratchets/coverage-baseline.ratchet`):
    - a name lookup that fails in an open tier (error 23), also after a
      left-out instance's name had a valid form;
    - a tier name beyond the stage's name-to-declaration array;
    - no room while the eliminators' table grows;
    - no room for a foreign key, a texted key or its text (the
      allocation-refusal test refuses each allocation in turn, but none
      falls on these claims);
    - a let among a matcher's parameters (13 of `Init`'s matchers, read
      by `make reference-elab-data`; no slice has one);
    - a THROW inside a read.
- `make reference-mathlib-slice` (in `make check` and the front end's
  tier; `tests/front/check_mathlib_slice.py`, plan MF1): the Mathlib slice
  fixture ([MATHLIB_FRONT.md](../design/MATHLIB_FRONT.md#6-measuring-and-the-mathlib-slice-fixture)
  §6). `scripts/mathlib-slice.py` cuts the declarations of
  `tests/front/mathlib-slice.roots` and what they need (5,469 declarations: real
  numbers, `add_zero`, `add_comm`) from the machine's Mathlib export and
  writes their data from pinned Lean's records of all of Mathlib, cached
  in the main checkout's `.claude/work/mathlib-slice` (362 s and 9.2 GB
  the first time, on 2026-11-18; nothing after) and checked against
  `tests/front/mathlib-slice.sha256`. The test saves the slice's snapshot
  and checks four texts against it: `s1-rfl.lf` (`0 + 0 = 0`) and
  `03-zero-add-exact.lf` accepted with no axiom, `mf-real-rfl.lf` (`x + 0
  = x + 0` for a real `x`) accepted with `propext`, `Classical.choice`
  and `Quot.sound`, `s1-rfl-wrong.lf` refused (exit 4); about 100 s on
  Gforth 1.0. Never a run on all of Mathlib.
- `make reference-elab-data` (in `make check`, pinned Lean):
  `tests/front/elab-init.sh`, about 4 minutes on a busy machine (2026-11-12).
  - `scripts/export-elab.sh` reproduces
    `tests/front/init-slice.elab.ndjson` byte for byte.
  - For all of `Init` (its export checked by SHA-256), the data's
    `records_sha256` is the pinned one. The records written plus those
    left out equal pinned Lean's own counts, found through Lean's public
    queries one constant at a time
    (`tests/reference/elab-data-counts.lean`): `getInstancePriority?`,
    `getErasedInstances`, `getDefaultInstances`, `isClass`,
    `getReducibilityStatus`, `getCustomEliminator?`, the tag predicates,
    `getMatcherInfo?`, `getProjectionFnInfo?`.
  - LeanForth reads all of the records against the staged `Init` export
    and finds the same counts, statuses and samples as Lean (instances
    with their priorities and keys, among them a 2^64 literal, a string
    literal, a projection key and arrow keys; default instances; a
    class's out-parameters; tags; a matcher; a projection; Nat's
    eliminators).
  - For 19 instance problems, the data's ranks give Lean's own
    `DiscrTree.getUnify` order, and its priorities give `getInstances`'
    order (`tests/reference/elab-instance-order.lean`). Among them are
    `OfNat ?α 0`, `HAdd Nat Nat ?γ`, `Add ?α`, `DecidableEq Nat` and
    `HPow Nat Nat Nat`, where the priority sort, not the tree, puts
    `instHPow` before `Lean.Grind.Semiring.npow`.
  - Every line is valid under the schema.
- Planted faults (`tests/mutants/faults.toml`, `fe-elab-*`,
  `fe-priority-ignored` and, for format 2, `fe-ed2-*`), each caught:
  - format 1's checks: an unknown name, a wrong kind (of an instance, of
    a class), another export, a changed record count or SHA-256, an
    instance, default instance, reducibility or eliminator given twice, a
    refused read that keeps records, a priority kept as 0, names looked
    up part by part at the root, another Lean or format version, the
    32-bit bound, a sealed stage, the header's and a record's shape, the
    status mapping, the eliminator's kind ignored in a lookup,
    `--no-manifest` using the manifest's digest, and `--elab-data`
    ignored;
  - format 2's checks (25 faults): each of codes 27-38 skipped, a foreign
    constant allowed in an instance's keys, foreign constants refused in
    a left-out instance's keys, an arrow key's arity read as 0, equal
    texts compared by their offsets, a literal's digits not checked,
    ranks compared without their root keys, a class's out-levels stored
    as its out-parameters, the finisher's rank check skipped, and the
    review's: a matcher's arity checked as at most, the foreign mode left
    on after a left-out instance, a foreign projection without its mark,
    and a class's ranges unchecked.

## Limits and what is left

- No verdict uses the data yet: FE1e3 and later (instances, default
  instances), FE1g (eliminators) and S2 (matchers, projections,
  auxiliary recursors, smart unfolding) use it in the front end, which
  `leanforth check` does not run on the data yet (s1-elab).
- The class of each instance and default instance and each instance's
  keys are checked against their types at the first instance problem
  (FE1e3, not yet run by `leanforth check`, which uses no data yet); each
  class's out-parameters only by plan row FE1e3b; until then they rest
  on pinned Lean (above, "Trust").
- Smart-unfolding bodies are written and read (format 3); their decoding
  into terms, and the smart path that uses them, is S2's merge B.
- Only `--elab-data FILE`. The export's manifest names the data's records
  SHA-256 (M6) but not its file, so the data is not found from the
  manifest alone, and a snapshot does not keep the data or the binding;
  both are later steps.
- Simp lemmas, structure fields and parents, equations, `protected` and
  `export` aliases, `NoConfusionInfo` and the matchers' overlap maps come
  with later rows (design §4.9).
- Scoped entries (active only after `open`) are not exported.
- A name several declarations of the library have is refused; a single
  export has none.
- Not with a layered snapshot (refused): that needs data for each layer
  and a hash of each.
- The tables of keys, facts and records take about 40 bytes per
  declaration and 32 per key: a few MB for `Init`, tens of MB for Mathlib
  (not measured).
