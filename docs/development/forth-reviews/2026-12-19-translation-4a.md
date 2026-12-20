# Forth and trust-boundary review of tr-4a (translation route slice 4a: declarations reach the kernel)

Range reviewed: `9fc0d7d5..254c5746` (tr-p3c..tr-4a, 6 commits 17bc7c03..254c5746).
Findings: 0 critical, 1 high, 4 medium, 6 low (11 in all). No wrong acceptance found in the code as written.
Verdict: **changes requested.** No soundness bug was found. The blocking items are the trust-boundary test gap (H1)
and the small reuse fixes (M1, M2). They are cheap. M3 needs a header fix and a plan row. M4 and the low items
are tests and polish.

## Wrong acceptances and differences from pinned Lean (first, as asked)

**No wrong acceptance.** 41 hand-built adversarial cases (below) were run through `Lean.Kernel.Environment.addDeclCore`
in pinned Lean (`lean --run`) and in `bin/leanforth run` on the three format-2 seeds. They cover big Nat
literals, string literals with `"`, `\n`, `\\`, NUL and non-ASCII text, names that collide when printed, universe
order, level metavariables, the visible-set rule on real Lean objects (forks, unchecked inserts, replaced names,
a checked object moved) and audit order. Every case Lean refuses, LeanForth refuses too. Every LeanForth
acceptance printed `accepted true`: the inserted ConstantInfo is of the declaration's kind, and its type, value,
levelParams and `all` are `==` to the declaration's.

Differences found (each one fails closed):
- `name-anonymous` (an axiom named `Name.anonymous`): Lean accepts it. LeanForth refuses it with `other: LeanForth:
  the kernel's run of '[anonymous]' ended without a verdict: invalid`. This is not in BRIDGE.md or
  differences.txt (L1).
- `unchecked-dep-of-visible`: a visible constant `bar` depends on `foo`, and Lean code then replaced `foo` with an
  unchecked object. Lean accepts `theorem q : A := bar`. LeanForth refuses it as it should, but the text says "the
  kernel's run of 'q' ended without a verdict: invalid", which is misleading (L2).
- Expected and already documented: the unchecked constant cases give `other "... not checked by LeanForth's
  kernel"`. The Q4 cases give `other` with a heading. `thm-notprop-mvar-value` gives declHasMVars where Lean gives
  thmTypeIsNotProp; BRIDGE.md's audit-order note covers this.

## Findings

### H1. Test gap: the object writer's literals and universe order (trust boundary)

Files: src/bridge/export.fs:132-136 (`lit-text`, `lit-line`), :116-119 (`const-line` `us`), :161-163 (`m-head`
levelParams).

I planted four faults in scratch copies. None is caught by `tests/bridge/add-decl.fs` (exit 0). By reading the
tests, none is caught by KernelCalls.lean either (it has no literals and no constant used at two distinct levels),
nor by Frontend.lean.
- F1: a big Nat literal is written as `"0"`. The probe then accepts the false theorems `nat-big-off1`,
  `nat-big-mod64` and `nat-2pow64-vs-0`: `theorem g : PN 0 := h` where `h : PN (2^70)`.
- F2: a constant's universe levels are written in reverse order. The probe then accepts `level-order-bad`
  (`def E : Sort 2 := D.{5,0}`) and refuses `level-order-ok`.
- F3: a string literal is cut at its first NUL. The probe then accepts `str-diff-last` and `str-nul-cut`.
- F4: a declaration's levelParams are written in reverse order. Only the unit test was run for F4. By the same
  reasoning as F2, `level-order-bad` would be accepted.

The brief asked for a planted fault, caught by a test, for every part of the object writer.

Fix:
1. Add the probe cases to tests/kernel-calls/KernelCalls.lean: `nat-*`, `str-*`, `level-order-*`, `name-*` and
   `level-mvar*`. Steps can run before the case, as in the reviewer's probe harness (a
   scratch copy of tests/kernel-calls/KernelCalls.lean, merged into it by the fix round).
2. Add record tests to tests/bridge/add-decl.fs:
   - a natVal of `"1180591620717411303424"`;
   - a strVal with `\n`, `\\`, `\u0000` and non-ASCII text;
   - `"us":[a,b]` with two distinct levels;
   - `"levelParams":[u,v]`.
3. Plant F1–F4 in tests/mutants/faults.d/tr-4a.toml.

### M1. Reuse: `ks-line` and `tier` are copies (reject 2 of the 20 small-copy allowances)

`session.fs:91` `ks-line` is `ck-stage stage-line`, which is check-lf.fs:234's `lfc-line`. `session.fs:103` `tier` is
`ck-stage stage-tier`, which is check-lf.fs:105's `lfc-tier`; check-run.fs:528 and :1259 use the same phrase.

The stated reason, "the bridge may not load check-lf.fs", does not hold: both files load check-run.fs.

Fix: in check-run.fs add
`: ck-stage-line ( c-addr u -- outcome ) ck-stage stage-line ;` and `: ck-tier ( -- tier ) ck-stage stage-tier ;`.
Use them in check-lf.fs, at check-run.fs:528 and :1259, and in session.fs. Remove both allowances.

I accept the other 18 allowances:
- the six `lrw-*` writer bindings and `lrw-ok?`: they moved out of author/export.fs, and the old copies are gone;
- the decl.fs field words: named fields of distinct Lean structures;
- `except-ok`/`except-error` and `kexc-unknown`/`kexc-declared`: distinct Lean constructors;
- `counted`: an inc of an @& argument, whose meaning differs from `sharecommon-quick`.

### M2. Reuse: List walks re-implemented

- add-decl.fs:101-102 `levels-exc` is rt/ctor.fs:99's `list-first`. Replace it with
  `: levels-exc ( list -- exc | 0 ) ['] level-exc list-first ;`.
- export.fs:81-82 `each ( list xt -- )` is a general List walk. It belongs in rt/ctor.fs beside `list-first`, as
  `list-each`. The other List walks in add-decl.fs (`member?`, `repeated`, `other-safety?`) should be built on
  `list-first` or `list-each` where they fit.
- session.fs:74 `some-of` is a borrowed variant of replace.fs:182's `option-val`. Put it beside `option-val`,
  named as that variant.

`check-duplicates.py` (no new groups) and `check-lib-callers.py` (all used) are clean.

### M3. Re-entrancy: the add path's run is module-level state, but the headers say it is per context

`session.fs`'s `ks-run` drives `ck-start`, `ck-produce`, `ck-check` and `ck-release`. These words write
check-run.fs:297-303's `create`d records (`ck-state`, `ck-stage`, `ck-feeding-record`, `ck-worker-feed`, `ck-snap`,
`ck-out`, `ck-import`, plus `ck-line` at :413) on every add.

The headers at session.fs:45-49 and add-decl.fs:47-49 say each context keeps its own session. The ks, kd, bx and
lrw records are per context, but the kernel run is not.

This is not new state, and with one thread and no nested add it is safe today: I traced that no Lean code that
could run a task is called while kd is in use. It is a new writer from a new path, though, and it blocks
parallel elaboration.

Fix:
- Name these records in both headers as the run's module-level state, written by every add.
- Add a plan row to move `ck-state` and its records into a context record before tasks or workers run adds.

The 5 globals the brief mentions are the 3 `import:` records in add-decl.fs and the 2 in session.fs. They are
written only by `bridge-bind` at load and sealed (`?unsealed` aborts), so they are acceptable.

### M4. Test gap: the visible-set rule and name collisions are pinned only on the double

On real Lean objects these all behave correctly today: `fork-replaced`, `fork-kept`, `unchecked-insert`,
`unchecked-replace`, `unchecked-replace-old-type`, `unchecked-dep-of-visible`, `checked-object-moved`,
`checked-object-moved-bad`, `name-dot-*` (`«a.b»` against `a.b`), `name-num-*` (`X.«1»` against `X.1`),
`name-quote-*` and `name-empty-part`.

Fix: pin them in KernelCalls.lean, with the expected differences listed in differences.txt. A private
`Kernel.Environment.add` can be reached from a test through an `elab` that returns `mkConst` of
`_private.Lean.Environment.0.Lean.Kernel.Environment.add`; it works in both pinned Lean and LeanForth.

### Low

- **L1:** the `[anonymous]` declaration difference (above). Document it, or fail with a clear "not supported" text.
- **L2:** add-decl.fs:201-203. When a non-own slot fails (`ks-own?` false, `ks-slot` known), name that visible
  constant in the text and say that its re-check failed.
- **L3:** add-decl.fs:182-183. `type-expected?` depends on the numeric order of core/diagnostics.fs codes (`within`).
  List the codes by name.
- **L4:** level kinds are raw numbers in add-decl.fs:93-95 and export.fs:100-103. Add
  `0 constant l-zero … 5 constant l-mvar` to expr.fs, beside `k-*`.
- **L5:** the Name part phrase is repeated in kexc.fs:65-66 `name-part+`, export.fs:85-87 `name-line` and
  session.fs:104-107 `part=`. Write it once as a shared word:
  `: name-str? ( n -- flag ) obj-tag 1 = ;` and `: name-part ( n -- x ) 1 ctor-get ;`.
- **L6:** each add re-checks every visible session declaration: about 70 ms with 1,000, and the total grows
  quadratically. Keep the gated incremental entry item before any source build of Init.

## Forth style

`python3 scripts/forth-metrics.py --words 10` on the 9 changed files gives:
- 723 words: 75% are 1–2 lines, 24% are 3–5, none is longer;
- 0 words without a stack comment;
- globals: 5 `IMPORT:` records (sealed) in the bridge, plus 20 pre-existing in check-run.fs;
- 7 context records, 21 locals (bridge only), 30 deep shuffles, 84 return-stack operations;
- 5 lines over 90 characters (all pre-existing, in check-run.fs).

The baseline gains two entries, add-decl.fs (globals 3, shuffles 6, rstack 2) and session.fs (globals 2, shuffles
1, rstack 2). Both are consistent with the code.

Style findings, each with its factoring:
1. Locals where factoring serves. This applies to export.fs:169-177 (`defn-line`, `thm-line`, `opaque-line`):
   `: thm-line ( val -- ) s" thm" lrw-decl-open dup kind-thm m-all dup m-head dup m-type kind-thm m-value lrw-decl-close ;`
   (and the same for defn and opaque).
   It also applies to add-decl.fs:221-227, where `checked` has a 4-item effect:
   `: decl-vk ( decl -- val kind ) dup decl-val swap decl-kind ;`
   `: checked ( decl fuel -- r flag ) over >r kd kd-visible @ -rot ks-run release dup ok? if drop kd kd-kenv @ r> decl-vk ks-insert true exit then r> decl-val swap outcome-exc kd kd-kenv @ dec false ;`
   With that, `simple` becomes `( decl fuel -- r flag ) over decl-vk audit ?dup if nip nip give-back false exit then checked ;`.
2. add-decl.fs:169-187: `rule-2`, `rule-3` and `rule-4` are one CASE split by `dup rule-N rot` defaults. Make it a
   load-time table of (code, counted text) pairs searched by code, `: rule-text ( code -- c-addr u | 0 0 )`. It
   is written only while loading, so it raises no re-entrancy issue.
3. add-decl.fs: `kd-name` and `kd-params` are context fields used as registers for deep words (`param-undeclared`,
   `named`). This is acceptable for the walk callback, but say why in the header, or carry the parameters in the
   walk record.
4. decl.fs:63-64 uses raw scalar offsets (`4 cells`, nobjs 1 and 3). Name them as constants, for example
   `defn-scalars`, beside the layout table.

## Reuse (what was searched)

- Read docs/development/FORTH_LIBRARY.md and the word index.
- grep across src/ for `dup inc` words, Option unwrap (`option-val`, `option-some`, `some`), List walks
  (`scalar? 0= while`, `list-first`, `list-length`), Name printing (`[anonymous]`, name-text), Except
  constructors, and `ck-stage stage-line` / `stage-tier`.
- Ran `python3 scripts/check-duplicates.py` (187 baseline groups, none new or grown) and
  `python3 scripts/check-lib-callers.py` (clean).

Findings: M1 and M2. The record layer split is good reuse: the authoring writer's copies are gone, and one layer
now serves both writers.

## Behaviour preservation (gated code)

- **src/import/lean-records.fs:** a writer, which the importer does not read.
- **author/export.fs:**
  - the `ie` placement by key order (`s" ie" compare 0<`) is the same set as the old tag set (app, bvar, const,
    forallE);
  - `lfx-app` now computes its references before the line opens, which gives the same outcome;
  - `tests/core/lean-records.fs` passes.
- **check-run.fs:**
  - `ck-phased` is the exact old phrase, so `leanforth check` is unchanged;
  - `ck-produce` is new and used only by the bridge;
  - `ck-any-version!` relaxes only the metadata check, as `--any-lean-version` does.
- Nothing in src/kernel, src/core or src/import changed what it accepts, rejects or reads.

## Trace notes

These paths were traced: the ownership of kenv, visible, decl and env on every exit; the THROW path (`guarded`
catch, `ks-run` release then rethrow, deep codes to deepRecursion, others passed on); the verdict reading
(`ck-outcome`, `ck-verdicts?`, `counted?`, every slot `lf-env-accepted` (slot outcome, ok only when accepted),
`own-name?`); and `ks-bad-*` being reset each run.

No path reads another declaration's verdict or a stale one as acceptance.

The insert uses the same Val and kind the writer wrote, and Lean's C++ reuses the Declaration object in the
same way (declaration.cpp:267). The audit order matches environment.cpp:143-221, except for the documented value
audit that comes before the type's kernel errors.

## What was run (Gforth 1.0.0, Lean 4.35.0 pinned binary)

- A scratch tree from `git archive tr-4a`. No make targets or suites were run, and nothing was run in the worktree.
- The probe harness (41 cases) with `scripts/kernel_calls.py --make` in pinned Lean. Pinned Lean panics on
  `.bvar (2^64)` ("too many bound variables"), so that case was removed.
- `bin/leanforth run` on the three seeds plus the probe seed, about 30 s per run, three runs: the clean tree,
  F1, and F2+F3.
- `gforth tests/bridge/add-decl.fs` on the clean tree and with F0 (a sanity check, caught), F1, F2, F3 and F4
  (none caught).
- `gforth tests/core/lean-records.fs` (passes).
- `forth-metrics`, `check-duplicates`, `check-lib-callers`.
- I planted 5 faults where the limit was 4: F0 was only a check that the harness reports failures.

Not run: the branch's KernelCalls (81 cases) and Frontend runs, the F4 seed run, gforth-fast, Gforth 0.7.3 and
`make cover-changed`.

An AI review does not replace the human review gate.

## Fix round (implementer, 2026-12-19; the fix commits read by the coordinator, not re-reviewed)

Commits `ee41c3a5` (source, unit tests, faults), `53dedf0a` (a test of L2's own-slot case) and
`616a6d7f` (KernelCalls, documentation, this record):
- H1: tests/bridge/add-decl.fs pins every field the object writer gives with a value a wrong field
  changes (a natVal of 1180591620717411303424; a strVal with `"`, `\n`, `\\`, `\u0000` and UTF-8
  text; `"levelParams":[2,3]`; `"us":[0,4]`; `"succ":1`; `"bvar":1`; `instImplicit`; a let with
  nondep true; a projection's index 1; `a.b` against `«a.b»` and `X.1` against `X.«1»`;
  `"isUnsafe":true`; a theorem's ConstantInfo). The writer wrote every let's `nondep` as false; it
  now writes Lean's flag. tr-4a.toml plants 30 more faults, F1-F4 among them
  (`tr4a-writer-nat-big-zero`, `tr4a-writer-levels-rotated`, `tr4a-writer-str-nul-cut`,
  `tr4a-writer-params-rotated`), one or more for each field-writing word of export.fs; all 63 of
  tr-4a.toml are caught. The probe's 41 cases are in KernelCalls.lean (cases2).
- M1: `ck-tier` and `ck-stage-line` in check-run.fs; check-lf.fs's `lfc-tier` and `lfc-line`,
  session.fs's `tier` and `ks-line` and check-run.fs's two phrases replaced; both allowances
  removed.
- M2: rt/ctor.fs's `list-each` (export.fs's `each` removed), rt/array.fs's `array-index`;
  `levels-exc` on `list-first`; replace.fs's `option-held` (session.fs's `some-of` removed).
  `member?`, `repeated` and `other-safety?` stay: each needs a second argument that
  `list-first`'s xt cannot reach.
- M3: session.fs's, add-decl.fs's and check-run.fs's headers name the module-level run records.
- M4: the visible-set and name cases run on Lean's own objects in KernelCalls.lean (the private
  `Kernel.Environment.add` through `kadd%`).
- L1: documented in BRIDGE.md and differences.txt (the importer, outside the slice, reads name 0
  as no name).
- L2: `other "LeanForth: the kernel's re-check of the visible constant 'bar' failed: invalid; 'q'
  is not added"`: the failed slot's constant, or, when the importer refuses the records before
  their slots, the first visible constant that names one out of view.
- L3: the rule headings in a table by code name (`rules`), read with diagnostics.fs's new
  `lf-diag-entry-in`, which `lf-diag-entry` now calls.
- L4: `l-zero` .. `l-mvar` in expr.fs, used in add-decl.fs and export.fs.
- L5: `name-str?`, `name-pre` and `name-last` in expr.fs, used in kexc.fs, export.fs and
  session.fs.
- L6: no change (the coordinator holds the gated incremental entry).
- Style 1: `thm-line`, `defn-line`, `opaque-line`, `checked` and `simple` without locals. Style 2:
  the table (L3). Style 3: the header says why kd holds the name and the parameters. Style 4: no
  change (naming the offsets does not shorten decl.fs).
