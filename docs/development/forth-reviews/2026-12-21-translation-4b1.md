# Review of slice 4b-1: inductive types and structures from Lean's front end

Range: tr-6d-fix..83355a46 (reviewed 2026-12-21, scratch copy, no tracked file changed).
Findings: 0 critical, 2 high, 3 medium, 5 low.

**Verdict: do not merge yet.** No unsound constant was found and no recursor the kernel had not compared could be
inserted. But two ways were found in which LeanForth accepts what pinned Lean refuses. One is reachable from an
ordinary source text (H1). The other replaces a constant already in Lean's environment (H2).

## High

**H1. The kernel is asked about a block without its `mdata`, so blocks Lean refuses are accepted, one of them with a
stronger recursor than Lean's.** `src/bridge/export.fs:169` (`mdata#`) writes the expression under an mdata node. For
simple declarations that is harmless. inductive.cpp, however, reads constructor and header types syntactically
(`is_pi`, `get_app_args`, `std::find` over the result's arguments: 498-600, 1141-1149), and there an mdata node counts.
Lean's surface syntax `@&` puts one in a constructor type.

Reproduction, a whole file, through `bin/leanforth run ... frontend`:

    prelude
    inductive N : Type where
      | z : N
    inductive R : N → Prop where
      | mk (n : N) : R (@& n)
    noncomputable def toN (m : N) (h : R m) : N :=
      R.rec (motive := fun _ _ => N) (fun n => n) h
    #check @R.rec
    #check @toN

- Lean: `R.rec` has `motive : (a : N) → R a → Prop`; `toN` is an error.
- LeanForth: `R.rec : {motive : (a : N) → R a → Sort u_1} → ..`, `toN : (m : N) → R m → N`, "ok".

Not unsound as far as I can see (it is the recursor of the same type without the mark), but more than Lean accepts,
without a switch. Same cause, hand-built declarations:
| Case | Lean | LeanForth |
|---|---|---|
| constructor type `<(α : Type) → Y α>`, 1 parameter | refused, incorrect number of parameters | accepted |
| header `<Type → Type>`, 1 parameter, with or without a constructor | refused, the same | accepted |
| field `(<Y> α)` | refused, invalid occurrence | accepted |
| field `<Nat → V>` (also from the text `mk (f : @& (N → V))`) | accepted, isReflexive false | refused, "counts or flags differ" |
| fields `List W` and `List <W>` | accepted, 2 nested types | refused, diagnostic 74 |
| target `<W>`, `<Y α>`, `Y <α>` | refused, its own text | refused, but as a gap ("only after reducing a match or a projection"), which is untrue |

Fix: before the run, refuse with its own text (a listed gap) a block with an mdata node where inductive.cpp reads the
syntax: the parameter binders of a header or constructor, a constructor's Pi spine, its target's spine and arguments, a
field's head, an occurrence of the block or its arguments. Do not refuse every mdata node: `LawfulGetElem` and one Std
type have one, and Lean accepts them. Add the cases above to `KernelCalls.lean`, and the text above to `Frontend.lean`.

**H2. The names `T.rec_1`, `T.rec_2` .. of a nested block are never looked up in Lean's environment.**
`src/bridge/add-decl.fs:169` (`rec-taken`) audits `T.rec` only, and the kernel's run sees only constants the session
inserted. A `Rose.rec_1` already in the environment that LeanForth's kernel did not check is replaced in Lean's map.
Reproduction: List added, then `Rose.rec_1` inserted by `Kernel.Environment.add`, then
`inductive Rose | mk (kids : List Rose)`. Lean: `alreadyDeclared` (inductive.cpp, `new_env.check_name(new_rec_name)`).
LeanForth: accepted. Today this needs Lean code that inserts without a check; once files import modules, every imported
constant is of this kind. When the session did insert the name, the block is refused, but as `other "already declared in
declaration 'Tr'"` instead of "constant has already been declared 'Tr.rec_1'" (seen from a source text too).
Fix, in `built`, asked when the kernel's verdict is ok (before the insert) and when it says already declared, because
Lean looks these names up last:

    : recs-taken ( -- exc | 0 ) ib-recs [: ( val -- exc | 0 ) val-name taken ;] array-first ;

(`T.rec` itself is already audited, so only the new names can answer.) Tests: both cases, and a planted fault.

## Medium

**M1. An ill-typed field can exhaust memory before the kernel sees it.** `src/bridge/inductive.fs:55,154`: the limit
counts reductions, not the size of what they make, and `lx-keep` keeps every intermediate term. Field
`((fun z => z z z) (fun z => z z z)) W`: Lean answers `funExpected` at once; LeanForth passed 12 GB in about 4 minutes
and stopped with `INTERNAL PANIC: out of memory` at my 14 GB cap, ending the whole run. The elaborator would refuse
this text first; a metaprogram can send it. Fix: after a small number of reductions (say 1,000) run the kernel once on
types and constructors alone, and go on only if it accepts.

**M2. Gaps from Lean not listed.** `structure Y.{u} (α : Sort u) : Sort (imax u 1)` with a field of type `α`: Lean
accepts, LeanForth "gave no verdict" (diagnostic 36, the kernel's shared-level rule, not this branch's code). A field or
index with mdata (H1's table) is another. BRIDGE.md and `differences.txt` name neither. Add both, each with a case.

**M3. Three wrong builders or audits survive the tests `make test` runs** (my faults, below): no audit of `T.rec`, only
the named type of a mutual `J` added, `J`'s universe levels dropped. The kernel-calls cases should catch them (not
run), but that target is skipped without SEED. Add a unit case each to `tests/bridge/inductive.fs`: a nested occurrence
of one type of a mutual pair, a nested type with a universe parameter, `T.rec` taken.

## Low

- **L1.** A constructor type `<(x : N) → W>` without parameters is refused as "LeanForth's kernel refused it, diagnostic
  73": Lean says "invalid return type for 'W.mk'". The refusal rests on the field count alone. H1's fix covers it.
- **L2.** `add-decl.fs:384` (`gap-exc`) gives one reason for every stop: also for the step limit and for an occurrence
  the kernel (without mdata) accepts. Let the builder say which.
- **L3.** Cost grows with the square: 100, 200, 400 constructors took 0.9, 3.7, 16.2 s; a field with 1,000 and 3,000
  nested binders 1.1 and 7.3 s (unit test with the environment's double, busy machine). Lean's algorithm is quadratic too; put the numbers
  in BRIDGE.md "Costs". A field with 100,000 nested binders did not finish within the
  150 s limit of a run that did other cases too.
- **L4.** `inductive.fs:14-16` and BRIDGE.md say the kernel compares everything but binder names and kinds. It also
  does not see mdata. Correct both with H1.
- **L5.** `at`, `gap`, `cons`, `since` are very general names for words that read or write the `ib` record; `culprit!`
  for `at` would tell the reader what changes.

## Question 1, field by field

From `kernel/inductive-block.fs` (B0) and `kernel/check-block.fs` (B3, B4):
- Checked, a difference refuses: types' names, `all`, ctors list, numParams, universe parameters; constructors' name,
  induct, cidx, numParams, numFields, universe parameters; recursors' names, universe parameters, type, `all`, the four
  counts, rules (constructor, field count, right side), `k`.
- Only warned of by the kernel, turned into a refusal by `ks-warned?`: numIndices, isRec, isReflexive, numNested, a
  missing `T.rec`.
- Not compared: binder names and kinds, mdata. A missing `rec_1` is not reported either, but the builder makes the
  recursors and numNested from one count. isUnsafe is always written false and unsafe blocks are refused before.
  A wrong binder name or kind in Lean's own environment changes only how later text is elaborated, never what checks.
- Partly inserted block: not found. The insert starts only after an ok verdict on every slot, on a persistent map.
- A second block under way: none possible; one record a context, and nothing in the build elaborates.

Insert order: for a block that is not nested Lean's order is also types, constructors, recursors (`add_inductive_fn`
declares them so); only nested blocks go type by type. The map is a hash map, so I see no way for a user to notice.

## Question 2: comparisons with pinned Lean

74 hand-built cases of my own (names with macro scopes, anonymous binders, odd constructor names, universes `u`, `u_1`,
`u_3` taken, `Sort u`, `max`, `imax`, mutual with nested in both, nested under parameters with other binder kinds,
nested over a function, proposition with each elimination, headers by let and definition, 40 and 300 fields, 300 and
3,000 nested binders, index of depth 3,000, loose variables, wrong twins). Every ConstantInfo of an accepted block is
printed and compared. 52 are equal. The other 22 are H1 (14), H2 (2), M1, M2 (`imax`), L1 (2), a block using a
`List` the kernel never checked (the known visible-set rule), and `(<List> W)` (refused by both, H1's wrong text).
Four source texts through the front end: class and `extends` with a default agree; the other three are H1 (2) and H2.

## Question 3: ownership and depth

After refusals (not positive; refused in the asked run; gap; constructor twice; step limit) the count of live heap
blocks is unchanged on the second run: no leak. `catch` paths of `ib-build` and `block` drop the right items. A THROW
other than a stack overflow leaves `kd`'s arrays unreleased, as in slice 4a. Universe levels missing on the block's own
constant and loose variables give Lean's texts.

## Question 4: Forth, reuse, state

Metrics (9 changed files): 753 words, 74% of 1-2 lines, 25% of 3-5, none longer; none without a stack comment; no line
over 90 characters. `inductive.fs`: 120 words, 10 deep shuffles, 20 with locals. `ind-new` and `recv-new` take 8 items;
they are record makers with named locals, so I accept them.

Reuse, searched: `src/rt`, `src/lib`, `src/bridge` by name and by shape (list walks, first match, applications rebuilt,
name lists), `check-duplicates.py` (none new or grown), `check-lib-callers.py` (clean). `list-first`, `array-first`,
`list-each`, `held-*` replace the earlier hand-written loops of names.fs, module-export.fs and kexc.fs. No copy found.

State: the new globals are context records and slabs (`ib`, `bts`, `bcs`, `bfs`, `lx`: one each context), IMPORT:
bindings, and tables filled while loading (`block-rules`, `named-rules`). Nothing two contexts would share. The raised
baselines are justified. check-run.fs's module-level records remain, as documented.

## Question 5: my planted faults

Nine run against `tests/bridge/inductive.fs`, `lctx.fs` and `recursors-bulk.fs` (Init.Prelude); one changed nothing
and is not counted.
| Fault | Result |
|---|---|
| last recursor not inserted | caught |
| occurrence that is no type of the block taken as a plain field | caught |
| `optParam` marks kept | caught |
| constructor names not audited | caught |
| elimination answer always yes | caught |
| `T.rec` not audited | **not caught** |
| only the named type of a mutual `J` added | **not caught** |
| `J`'s universe levels dropped | **not caught** |

## Run and not run

Run: the above; `forth-metrics.py`; pinned Lean 4.35.0 for every expected line; Gforth 1.0.0.
Not run: the tier, recorded faults, cover-changed, all of Init, gforth-fast, the branch's own 204 kernel calls, my
faults against the kernel calls, two contexts at once.

## Fix round (the implementer's, same day; not re-reviewed)

- **H1:** the build stops at an mdata node in each place where `inductive.cpp` reads the block as written, with its own
  text; the kernel is unchanged. The table's cases and more are in `KernelCalls.lean` (23 `mdata-ind-*`), the source
  text in `Frontend.lean` (46). Plan 9.4.9n: the kernel reads mdata as Lean does.
- **H2:** `recs-taken`, asked after the kernel's run and before anything is inserted.
- **M1:** after 1,000 reductions the kernel checks the types and constructors, once a block. The difference from Lean's
  `funExpected` is listed.
- **M2:** both listed; plan 9.4.9n and 9.4.9o. **M3:** a unit case and a recorded fault each.
- **L1** with H1. **L2:** the builder gives the reason. **L3, L4:** BRIDGE.md and the header of `inductive.fs`.
  **L5:** `culprit!`, `stop`, `cons-kept`, `locals-since`.

## Re-check (2026-12-21): the fix round, 83355a46..7ba2c2b3, the branch's own commits

**Verdict: may merge.** H1, H2 and M1 to M3 are fixed. No case of mine is accepted that Lean refuses. New findings: 0
critical, 0 high, 0 medium, 4 low. Of L1 to L5: L1, L2, L4 and L5 are fixed, L3 is documented.

### The questions

1. **H1.** The text with `toN` is refused (front-end input 46), as are the hand-built cases. I ran 61 cases: my earlier
   mdata cases, the name cases, and 38 new ones. Among them line 1059: a mutual `V1`, `V2` whose second header is marked
   (Lean accepts that block), then `V1 W` or `V2 W` in a new type. Lean: "invalid nested inductive datatype,
   ill-formed declaration"; LeanForth refuses both. So the "(no case built)" row of BRIDGE.md can have its case.
   Refused though Lean accepts (closed, a listed kind of gap): 11 of the 61, all with mdata. Two of
   them the rule refuses without need, since both kernels read them alike: `<Vec W> n`, and a field that is an index twice, once
   marked (`R n <n>`).
   Is something common refused? No. In Mathlib and all it imports (7,095 inductive types visible to `import Mathlib`),
   3 constructors have any mdata node and none has one in a header, on the constructor's binders, in its target or in a
   field that mentions the block. This was a Lean scan, not a LeanForth run.
2. **H2.** Nothing can slip in: between the lookup (`recs-taken`) and the inserts no elaborator code runs. No partial
   insert: every recursor name is looked up before the first insert, types, constructors and `T.rec` in the audit.
   `rec_1` and, in a mutual block, `V1.rec_2`, checked or not by the session: `alreadyDeclared` as Lean. A block that is
   wrong and whose `rec_1` is taken gives Lean's first error, the positivity one.
3. **M1.** `(fun z => z z z) ..`: "function expected" after 0.6 s, peak 50 MB for the whole process. With 51 copies of
   `z`: 22 s, 0.8 GB (L6). A valid heavy block is not refused: the early question runs the same types and constructors
   that the final run checks, so it can only refuse what the final run would. Accepted and equal to Lean: 1,500
   reductions in one field, 60 fields of 30, 1,200 in a field of a proposition (where the answer is reused for the
   elimination), and a field whose type doubles 40 times. The cost is one more kernel run past 1,000 reductions.
4. **New code.** Live heap blocks unchanged after refusals (target, reflexive field, whole constructor type marked; the
   growing field). The new THROWs all pass `ib-build`'s catch, which frees the locals. Reuse: searched `src/rt`,
   `src/bridge`, `src/lib` for a word that strips or finds mdata (none), `check-duplicates.py` none new,
   `check-lib-callers.py` clean. Metrics: `inductive.fs` 145 words, none over five lines, deep shuffles 10 to 9, no new
   global; `ib` has three more fields.

### Findings (low)

- **L6.** `src/bridge/inductive.fs`, `ib-step-ask`: memory before the kernel is asked still grows with the width of the
  term (0.8 GB at 51 copies; 200 copies did not finish within my two-minute limit). Only a metaprogram can send this. Lowering
  the number to 100 would cost a second run only for blocks with more than 100 reductions.
- **L7.** `nested-type+` reads the header before `culprit!`, so the text names the constructor read before
  (`'V1.a' has metadata`, where it is `V2`'s header). Fix: `n culprit!` before `val-at`.
- **L8.** For a nested type the text can name a library constructor the user did not write (`'List.cons' has
  metadata`, for `List W` beside `List <W>`). Naming the user's constructor as well would help.
- **L9.** A nested type whose second header is a definition (`V2 : Fam`): refused by both, LeanForth as "diagnostic 99"
  instead of Lean's "ill-formed declaration". Add the sentence to `block-rules`.

### Run and not run

Run: 61 cases in pinned Lean 4.35.0 and in `bin/leanforth run` (Gforth 1.0.0): 30 equal, 31 differ, each refused by
LeanForth (20 refused by Lean too, with other words; 11 accepted by Lean); front-end input 46; unit probes for
memory, time and leaks; the Mathlib scan; metrics, duplicates, library callers. Scratch: mk3.py, out3.txt, M4.lean and
s/tests/bridge/probe3.fs in the folder named above.
Not run: the tier, recorded faults (I read their list only), cover-changed, Init's 605 blocks, the branch's own 232 kernel
calls, gforth-fast. The merge of main was not reviewed.

### Outcome (2026-12-21, branch int-small-fixes; the fix commits are not re-reviewed)

L7 and L9 fixed, each with a test in tests/bridge/inductive.fs and a fault (`tr4b1-nested-header-culprit`,
`tr4b1-ill-formed-number`); L6 and L8 are plan 9.4.9p.
