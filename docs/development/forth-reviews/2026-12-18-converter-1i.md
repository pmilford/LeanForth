# Forth review: converter batch 1i (2026-12-18)

`bin/leanforth convert` gains 17 tactic rows on words that existed (rcases as obtain, split,
ext, simpa, funext, rename_i, case, next, all_goals, try, infer_instance, exists, replace, let,
decide, show), 14 notation rows and three writers (tuple, Subtype, dite), a scope's local simp
lemmas as simp arguments, and shared converter words that replace copies. Its reviews found
texts pinned Lean 4.35.0 rejects and LeanForth accepted, most of them older than the batch
(main had them); the fix rounds made the converter's model of a file fail closed: names
resolved where Lean resolves them and written rooted where the reader would take another
constant; a theorem's own name in its proof stops; every command sorted into "declares a kept
name", "declares nothing" or "the file's names are lost" (the default for an unknown kind);
a variable's instance binder, the file's own instances and `#exit` stop what the text cannot
carry. Library words: `dotted-suffix-of?` and `counted-has?` (lib/bytes.fs),
`counted-slab+` (lib/slab.fs).

Range `1e3448eb..b57dfbdd` (branch fconv-1i). Four independent reviews by the Forth reviewer (Opus):
the batch, then each of the first three fix rounds; the fourth fix round (38 changed lines of
src) was read by the orchestrator, who ran the reviewer's six probes again with pinned Lean,
`convert` and `check`. An AI review does not replace the owner's human review.

## Outcome

- First review (62 probes): 51 accepted with type and value equal to pinned Lean's node for
  node; 2 findings where LeanForth accepted what Lean rejects (a scope's simp lemma resolved at
  the theorem, not at the attribute; a theorem naming itself in its proof, already on main), 4
  low. Fixed in round 1.
- Re-check 1 (11 and more probes): round 1 confirmed; a root name captured by a namespace the
  file declares (on main too); a copied suffix compare. Fixed in round 2.
- Re-check 2 (8 probes): names a declaration generates and `mutual` not kept; a regression (a
  reference to a stopped theorem refused the whole file); a general append not in a library; 3
  surviving faults. Fixed in round 3 with the three-way sorting of commands.
- Re-check 3 (20 probes): the names model fails closed, and one Init file converts byte for
  byte as before; a variable's instance binder dropped, the file's own instances ignored,
  `#exit` read past (all on main too); 2 surviving faults. Fixed in round 4: the six probes
  stop or agree with Lean (the orchestrator's run), three Init files convert byte for byte as
  before (the implementer's run).
- Every finding of the four reviews is fixed; 16 wrong texts (`tests/convert/wrong`) are run by
  `make reference-convert-hand`: Lean refuses each and LeanForth stops or refuses each.

## Open (plan 9.4.8z21)

- `cvs-const` (src/cli/convert-stored.fs) has no unit test of its rooting.
- A user's own file stops more often (after an instance, a `deriving`, a variable's instance
  binder): carrying a file's own instances and variables is a later batch.
- The helper theorem of an Iff simp lemma of a scope has another name than Lean's.
- `private` theorems and `open X in` are not converted yet.

## The first review, as reported

Forth review of fconv-1i, 1e3448eb..6acbb380. Findings: 1 High, 1 Medium, 4 Low.

**Verdict: may merge after fixes.** H1 must be fixed before the merge. M1 needs a fix or a plan row.

## Where LeanForth differs from pinned Lean
I found three Lean texts that Lean rejects and that `convert` turns into text `check` accepts. Two come from H1, one from M1.

**H1 (High, blocking). Scope-local simp names are resolved at the theorem, not at the attribute.** The code is forms.fs:246-250 (cv-scope-simp, cv-scope-simps) and module.fs:379 (md-simp+ keeps only the text). Lean fixes the constant when the attribute command runs. The converter resolves the name again at each simp step, with the theorem's namespace (its declaration prefix included), its opens and its locals.
- Reproduction (a):
  ```
  section
  attribute [local simp] and_left_comm
  namespace Bool
  theorem pr_scope_ns (x y z : Bool) : (x && (y && z)) = (y && (x && z)) := by simp
  end Bool
  end
  ```
  Lean says "`simp` made no progress". `convert` writes `by-simp[ ' Bool.and_left_comm ]` and `check` accepts it. A root-level `theorem Bool.pr_pref` after the same attribute converts the same way (no `namespace` needed).
- Reproduction (b): after the same attribute, `theorem pr_shadow (x : Nat) (and_left_comm : x = 1) : x = 1 := by simp`. Lean rejects it. `convert` writes `by-simp[ ' and_left_comm ]`, the reader takes the hypothesis, and `check` accepts.
- Fix: keep the namespace and the opens count at the attribute with each name, and resolve the name there. Otherwise stop when the theorem's namespace (prefix included) or opens differ, or when a local of that name is bound.
- Two texts state the wrong rule and should change with the fix: the test comment "resolved where the theorem is" (tests/convert/convert.fs, about line 506) and CONVERT.md:265.

**M1 (Medium). The theorem's own name in its proof.** The code is convert.fs:209-213 (cv-kind-before). In the proof, Lean binds the theorem as a local of its short name (MutualDef.lean:366, `withAuxDecl shortDeclName`). Lean/ResolveName.lean:497-530 (matchAuxRecDecl?, relaxed mode) then matches that name and every suffix of the full name, so the name is a recursive call.
- Reproduction: `namespace Foo theorem trivial : True := by exact trivial end Foo`. Lean says "fail to show termination". `convert` writes `' trivial by-exact`, and `check` accepts Foo.trivial with the value `trivial`.
- In the statement the new rule is right.
- Fix: in the proof, stop on such a name ("the theorem itself"), as dot.fs:91 already does for dot notation. Correct the claim at convert.fs:209 and CONVERT.md:130.

## Low
- **L1.** forms.fs:275, cv-split-at: `over 1 stx-get cv-absent? 0= -` is dead code. Lean 4.35's locationHyp is `(term:max <|> locationType)+` (Init/Tactics.lean:530), with no child 1. Remove it. My fault F20 there survives only because it is equivalent.
- **L2 (test gap).** My fault F24 survives tests/convert/convert.fs: `writer: tactics` without `cv-scoped`. Add a test that a name bound inside `·` or `have := by` is not a local after the block, plus a matching fault.
- **L3 (style).** forms.fs:234-255 decodes the table index by arithmetic (`3 mod 2 <`, `3 mod 0= -`), and decides on brackets from the word's spelling (`s" [" text-ends?`). Name the encoding instead:
  ```
  : cv-form ( k -- n ) 3 mod ;   \ 0 bare, 1 arguments, 2 only
  : cv-only? ( k -- flag ) cv-form 2 = ;
  : cv-bare? ( k -- flag ) cv-form 0= ;
  : cv-set-read? ( k -- flag ) cv-only? 0= cv cv-set-why @ 0<> and ;
  : cv-with-args ( k -- k' ) dup cv-bare? - ;
  ```
  Then test `cv-bare? 0=` in place of cv-bracket?.
- **L4 (style).** module.fs:499: the erase flag is stored as an inverted length. Use a three-cell entry so the flag is explicit.
- **Note.** Names bound inside `try`, `all_goals` or `( )` go out of scope after the block, but Lean keeps them. This is usually a safe stop. My probe `try intro trivial; exact trivial` gave a term equal to Lean's.

## Probes
- 62 theorems over Init converted. I checked 60 with tests/front/elab-dump.fs and compared each with pinned Lean's sx-print dump.
- **51 accepted, with type and value equal node for node.** They cover rcases (nested, `-`, rfl), split, ext and funext with `_`, five of simpa's six words (all but `simpa only`), rename_i, next, case (in either order), all_goals, try, infer_instance, exists, replace (the value uses the old h), let, decide and show. They also cover tuples of 2-4 elements and a trailing comma, dite, 13 of the 14 notations, and the scope simp in simp and simpa.
- **5 unsupported by check:** split at, Subtype, two dite, `!=`.
- **1 rejected by both:** a local simp lemma erased again.
- **3 accepted by LeanForth but rejected by Lean:** the H1 and M1 cases above.
- **5 stopped by the converter:** typed rcases, a local leaking out of `try`, match, plus two cases that are only side effects of the probes.

## Faults
- I planted 17 faults. 14 are caught.
- F24 survives (L2). F20 is equivalent to the original (dead code, L1). F21 was a mutant that changed nothing.
- The branch's own 22 were not rerun.
- Wrong twins (Lean rejects) are missing for rcases, simpa, case/next, replace/let, exists and the scope simp. pr_scope_ns and pr_shadow can serve for the scope simp.

## Forth style
`forth-metrics.py --words 10` on the 5 changed files: 488 words; 70% are 1-2 lines and 29% are 3-5; none longer than 5 lines; no missing stack comments; 8 globals (load-time tables); 24 deep shuffles; 68 return-stack operations; no lines over 90.

## Reuse
- I searched src/lib by name and by shape: `text-ends?` and `pairs-each` are reused; there are no `compare 0=` wrappers; `stx-args# 0=` is copied only by md-empty?.
- `check-duplicates.py`: no group new or grown. `check-lib-callers.py`: ok.
- The shared words replace their copies: cv-conses, the cv-close loop, cv-alt-lhs and cv-have-say are gone.
- Writers versus rows: the writers that remain carry scoping or logic.

## Re-entrancy
- No new module-level mutable state.
- md-simp-texts and md-simp-marks are context slabs; cv-simpas is set while the file loads.
- The scopes reset at md-scopes-reset, and my fault F7 confirms it.

## What I ran and did not run
- **Ran:** a git archive at 6acbb380 in the scratchpad, at most 2 processes at a time:
  - `gforth tests/convert/convert.fs` (passes, 1.3 s) and 17 mutants of it, in a separate copy;
  - `bin/leanforth convert` on 5 probe files;
  - check runs with gforth-fast and elab-dump;
  - pinned Lean on the probe files;
  - forth-metrics, check-duplicates, check-lib-callers.
- **Not run:** make test, the tier, cover-changed, mutants.py, reference-convert-init and reference-convert-hand, test-syntax, tests/convert/library.fs.

This AI review does not replace the required human review. The probe files and harness scripts are in `the scratch folder probes` and `the scratch folder scripts`.

## Re-check 1, as reported

Re-check of fconv-1i, fix round 6acbb380..1df17171. Findings: 1 High (older than this batch; main has it too), 1 Medium, 2 Low, 2 notes.

**Verdict: fixes needed, both small.** M1 is the only finding blocking the merge. H1 needs a fix or a plan row.

## Differences from pinned Lean
**H1 (High; main has it too). LeanForth accepts a text Lean rejects: a root name is captured by a namespace the same file declares.**
```
theorem P4.trivial : 1 = 1 := by rfl
namespace P4
theorem p4a : 1 = 1 := by exact _root_.trivial
end P4
```
- Lean gives "Type mismatch". `convert` writes `' trivial by-exact` inside `namespace P4`, and `check` accepts it, reading P4.trivial. Main 1e3448eb writes identical text, and the reader did not change in this round.
- Cause: the converter's resolver only knows the library's constants. It writes globals unrooted (convert.fs:247, `cv-kept`), so the reader re-resolves them in the namespace around (author/namespaces.fs, `lfa-resolve`).
- Fix: the converter knows the file's earlier declarations, and writes `_root_.F` wherever F would not resolve back to F in the namespace around.

**Note (term differs, both accept).** A scope lemma that is an Iff becomes the proof's own `T._simp_1_1` (here `h1b._simp_1_1`), where Lean has `and_left_comm._simp_1`. Types are equal. This was already true before the round, and it would count as D in the yardstick.

## The five points
1. **H1, scope simp names: Lean's rule now.** I ran 11 texts of my own through Lean, `convert` and `check`:
   - nested namespaces, a hypothesis of the lemma's name, a section variable of that name, and `attribute [local simp] _root_.X` in Bool: the same as Lean except the note above;
   - erase then add: equal node for node;
   - simpa: same as Lean except the note above;
   - a scope that ended, and `open Bool in` (ambiguous in Lean): rejected by both;
   - a theorem declared later: stops.
   - simp_all converts, but `check` reports that case unsupported (99), so it is not verified. I did not probe a namespace alias.
2. **M1, the theorem's own name: right.** `@name`, `simp [..]`, `rw [..]`, a have's value, the full name and `Iff.refl` inside M1i all stop. `x.mp` stops as unknown. `_root_.and_comm` and `Or.comm` in like-named theorems give the same terms as Lean. `dotted-suffix-of?` matches matchAuxRecDecl? (ResolveName.lean:519-550): every name that rule finds is a whole-part suffix. It has good boundary tests.
3. **Block scopes.** `( )`, all_goals, `·`, case, next, alternatives and have's `by` gave terms equal to Lean's; `try` stops. b9, a `( )` that closes its goal followed by a global of the same name, gets `check` error 76. That fails closed, comes from the reader, and gives the same text on main (note).
4. **Root names: confirmed.** See H1.
5. **Wrong twins: the step fails when a twin is accepted.** I planted a fault in a copy (no names-xt, so names stay as written). shadow.lean was converted and accepted, and the step reported `LeanForth error exit 0 ... expected error 500` and exited 1. The clean copy passes. tests/convert/convert.fs catches the same fault.

## Other findings
- **M1 (Medium, reuse, blocking).** bytes.fs:177 `dotted-suffix-of?` copies the suffix compare in `text-ends?`'s body (text-run.fs:160, `2 pick - chars + over compare 0=`). Fix: move `text-ends?` into bytes.fs, which text-run.fs already requires, and build on it with the same two shuffles. This also answers the 15-to-17 baseline question:
  ```
  : dotted-ends? ( addr u s-addr s-u -- flag )
    2over 2over text-ends? 0= if 2drop 2drop false exit then nip - dotted-cut? ;
  ```
- **L1 (style).** module.fs:85/399/402: `md-erasing` is a register. Restore the two keepers: `: md-added+ false md-simp+ ;` and `: md-erased+ true md-simp+ ;`, with `md-simp+ ( ident erased? -- )`.
- **L2 (doc).** bytes.fs:175 says "as Lean's Name.isSuffixOf", but Lean's anonymous name is a suffix of every name, while here the empty text is a suffix only of itself. Say so.

## Forth style, reuse, re-entrancy
- **Metrics** (`forth-metrics.py --words 10`, 5 files): 555 words; 71% are 1-2 lines and 28% are 3-5; none longer than 5 lines; 37 deep shuffles; 92 return-stack operations; 1 long line, which was there before.
- **Reuse:** `check-duplicates.py` shows none new; `check-lib-callers.py` is ok. A search for suffix words found only `text-ends?` (M1).
- **Re-entrancy:** no new globals. `md-names-xt` and `md-erasing` live in the md context record, and `cv-l-maybe` in a context slab.

## What I ran
All in a git archive at 1df17171, plus copies of it:
- pinned Lean, `convert` and `check` on 6 probe files;
- tests/convert/convert.fs (passes) and tests/lib/bytes.fs (0 failed);
- the wrong-text step on one twin, faulted and clean;
- main's converter on the H1 probe;
- metrics, duplicates and lib callers.

I did not run the suites, the tier, cover-changed, mutants.py or the reference runs.

This AI review does not replace the required human review.

Files were kept in the reviewer's scratch folder:
- probes: recheck/ (H1's is recheck/p4.lean)
- faulted copy: fault-copy/
- scripts: scripts/runcheck2.py and scripts/one_twin.py

## Re-check 2, as reported

**Re-check 2 of fconv-1i, range 1df17171..9959c75c.** Findings: 1 High, 2 Medium, 2 Low.

**Verdict: fixes needed (H1, M1). M2 needs a fix or a plan row.**

**Differences from pinned Lean**
- **H1 (High): LeanForth accepts proofs Lean rejects, because names a declaration generates and names declared in `mutual` blocks are not kept.** Three probes:
  - g1: `inductive P5 | trivial`, then `exact trivial` inside `namespace P5`.
  - g2: a structure field `rfl : Nat`, then `exact rfl` inside its namespace.
  - g5: `mutual theorem P5m.trivial … end`.
  - Lean gives "Type mismatch" on all three. `check` accepts all three (exit 0), reading the root constant.
  - Cause: `cv-filed-name` (src/convert/command.fs:139) keeps only a declaration's own name, and `cv-command` (:144) skips every command that is not a declaration, `mutual` included.
  - Fix, fail closed: mark the name D of an inductive, structure or class so that `cv-filed?` matches every D.x; a `mutual` block calls `cv-filed-lose`.

**Findings**
- **M1 (Medium, regression): one stopped theorem now costs the whole file.** In g8 a theorem names an earlier one the converter stopped (here a private one). Lean accepts the file. The reference now converts, and `check` refuses the whole file: error 1, unknown name, so P8.ok goes unchecked too. Before this round only the referencing theorem stopped.
  - Fix: keep converted names apart from stopped ones (a second slab or a mark byte). `cv-read-kind` (convert.fs:292) reads only the converted ones, and `cv-as-read` (:303) stops when the reader would not hold the target.
- **M2 (Medium, reuse, blocking unless a plan row):** `cv-filed-claim`, `-put`, `-ended` and `-keep` (convert.fs:225-233) add a counted text to a slab table that `counted-index` reads. That is general, and no library has it. Move it to slab.fs or bytes.fs as `counted-slab+ ( c-addr u slab -- outcome )`. No existing table fits: name-table and texts are built at load time and are read-only, and htab needs hooks.
- **L1 (tests):** three of my four planted faults survive:
  - the 255-byte limit changed to 256 (there is no test of a 255- or 256-byte name);
  - no end marker written (no test converts a second, shorter file in the same context);
  - `cv-as-read` removed from `cv-explicit-call`.
  - Also untested: rooting in `cv-short` and in `cvs-const` (convert-stored.fs:108).
- **L2 (style):** give `md-simp+` (module.fs:397) a fixed stack effect: `: md-simp+ ( ident erased? -- ) swap md-simp-kept if rot md-simp-entry else drop parse-simp-why md-scope-stop then ;`

**The brief's questions**
- **Exactness:** nested namespaces, a declaration prefix, sections and `theorem _root_.X` (probes g6, g7) all gave the same result as Lean. The converted text never contains an `open`, so the reader applies none.
- **The dual stop only over-stops.** In g6d a protected B.trivial stops, though `cv-mods` knows the protection and could keep it. On Init it should cost no theorems, by my reading: the snapshot holds every public Init name, so only private declarations get kept.
- **Fixed notation names:** I searched everything under `import Lean`. The only constant ending in `.Prod.mk`, `.List.cons`, `.List.nil`, `.List.toArray` or `.dite` is `Lean.Elab.Tactic.Do.SplitInfo.dite`, a one-part `dite` the reader stops on. So the gap needs a file that declares such a name. With a file-declared N.Prod.mk (g4) `check` fails closed (unsupported, error 73). Cheap fix anyway: `cv-as-read` at forms.fs:76/79/81/85/105.
- `dotted-suffix-of?` and `bytes-mix` are correct.
- **No new module-level state:** `cv-filed` is a context slab, `cv-filed-lost` is a field, and `md-erasing` is gone.

**Style and reuse**
- **Metrics** (5 files): 512 words; 69% are 1-2 lines and none is longer than 5; 37 deep shuffles; 1 long line.
- `check-duplicates.py`: none new. `check-lib-callers.py`: ok.

**What I ran:** 8 probes (p4 first, then g1, g2, g4, g5, g6, g7, g8) through pinned Lean, `convert` and `check`. p4 now agrees with Lean. I planted 4 faults; only `tests/convert/convert.fs` was run, and it caught the one in `cv-reads-back?`. I did not run the suites, the tier or mutants.py.

Probe files are in the scratch folder r2. This AI review does not replace the required human review.

## Re-check 3, as reported

**Re-check 3 of fconv-1i, range 9959c75c..cf597492.** Findings: 2 High, 2 Medium, 1 Low.

**Verdict: fixes needed.** H1 and H2 block. Both are on main (1e3448eb) and the parent too, but the project rule blocks every difference from Lean, and each fix is about two lines. M1 and M2 should be fixed here; L1 can be a plan row.

**Differences from Lean** (`check` exits 0 where Lean rejects)
- **H1:** a named instance variable is dropped. Probe q1: `variable [trivial : Inhabited Nat]`, then `exact trivial` proving `True`. Lean includes the variable, so `trivial : Inhabited Nat` is a mismatch. LeanForth reads the root `trivial`. Probe q10: an anonymous `variable [Inhabited Nat]` makes `default = 0 := by rfl` fail in Lean but pass in LeanForth.
  - Cause: `md-var-binders` (src/syntax/module.fs:327-333) leaves out `Lean.Parser.Term.instBinder`.
  - Fix: an instBinder in `variable` calls `md-scope-stop`.
- **H2:** the file's own instances are ignored. Probe q11: `instance Q11.five : Inhabited Nat := ⟨5⟩`, then `default = 0 := by rfl`. Probe q12: the same through `attribute [instance]`.
  - Fix: remove `Lean.Parser.Attr.instance` and `default_instance` from `cv-quiet-attrs` (src/convert/command.fs:170-171), and call `cv-filed-lose` for every instance, named ones included (`cv-ident-filed`, :204).
- **M1:** `#exit` is in `cv-nameless` (:167). In q14 a theorem after `#exit` is converted and checked, but Lean never elaborates it.
  - Fix: take it out of the table, or end the conversion there.

**Findings**
- **M2, tests:** two of my three planted faults survive `tests/convert/convert.fs`.
  - F1: `cv-quiet-simple?` always true (command.fs:184).
  - F2: `cv-spanned?` checks only the parent (convert.fs:185). With F2, q15 passes `check` though Lean rejects it: `structure Foo.Prod where mk :: a : Nat`, then inside `namespace Foo` an `exact Prod.mk.injEq 1 2 1 2`.
  - F3 (the deriving table swapped) is caught.
  - Fix: add q15 and a non-quiet simple attribute as wrong texts, and add both faults.
- **L1, reuse:** `counted-index dup if nip then` appears twice (convert.fs:228, command.fs:185). Name it in bytes.fs as `counted-has? ( c-addr u table -- flag )`.
  - The four tables read by `cv-in?` are acceptable; one table with a kind byte would need a new reader.
  - `counted-slab+` is documented with its profile and tested at 255 and 256 bytes, after a cut, at every short room, and on a slab not live. Its test's `8`/`9` limits assume 8-byte cells.

**The brief's questions**
- **Fail closed:** "lost" is the default for every kind the tables don't name. Lean's constant listing (probes names.lean and names2.lean) shows:
  - every kept kind makes only D.x names, or `_private.M.0.D.x`;
  - the quiet attributes make no constants;
  - an anonymous instance makes `N.instInhabitedI` and is lost.
- **Agreement with Lean:** g1, g2, g5, q2, q3, q6, q7, q8 and q15 stop; p4 and q9 are rejected by both; q4 and q5 are accepted by both.
- **M1 of re-check 2 is fixed:** g8 checks P8.ok and stops only P8.g8.
- **Init:** I converted Init/Data/Option/Basic.lean (`deriving instance` at line 52, instances at lines 18-45) on both commits. The output is byte-identical: the same 4 theorems and the same stop reasons.
- **Metrics** (5 files): 618 words; 72% are 1-2 lines and none is longer than 5; 27 deep shuffles; 0 long lines.
- **No new module-level state:** the new state is context slabs, and the tables are load-time constants.

**What I ran:** 20 probes through pinned Lean, `convert` and `check`, plus two Lean-only name listings and the Init diff. I planted 3 faults; 1 was caught. I did not run the suites, the tier, mutants.py or check-duplicates.py.

Probe files are in the scratch folder fconv-1i-recheck3/p. This AI review does not replace the required human review.
