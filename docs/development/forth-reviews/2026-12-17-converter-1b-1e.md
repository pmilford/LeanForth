# Forth review: converter slices 1b to 1e, `bin/leanforth convert` (2026-12-16 and 2026-12-17)

`bin/leanforth convert FILE.lean -o FILE.lf`: a Lean-to-LeanForth converter in Forth on the
parser of slice 1a (src/convert/convert.fs, forms.fs with one table of form rows, implicit.fs,
dot.fs; src/cli/leanforth-convert.fs, convert-stored.fs), one name resolver shared with the
authoring words (src/core/resolve-name.fs), format 4.5 elaboration data (protected marks, export
aliases, binder names, the subobject tag; src/front/name-data.fs), `check --simp-hide`
(src/front/simp/hidden.fs), and library words (`dotted-parent`, `dotted-last`, `dotted-first`,
`dotted-rest`, `pairs-each`, `memo-once`).

Range `25bff395..f242f202` (branch fconv-1b, rebased on main before the merge). Two independent
reviews by the Forth reviewer (Opus), each followed by a fix round:

1. Review of slices 1b and 1c (below, second): may merge after fixes; 3 high (a protected name
   resolved through `open`, instance binders of `variable` dropped, the resolver written twice).
   Batch 1d fixed them.
2. Re-check review of batches 1d and 1e (below, first): may merge after fixes; 1 high (`open X
   hiding a` read as a plain open: two texts accepted where pinned Lean refuses), 4 medium, 3 low.
   The fix round answered all but one: the opens are resolved by Lean's rule (hidden names
   skipped, explicit and renaming opens recorded, an open naming no constant stops), the resolver's
   answer is bounded, dot notation stops at an implicit or possibly unfolding binder, the dotted-name
   words are in lib/bytes.fs and replace seven copies, and each test gap has a test and a planted
   fault. The orchestrator reproduced the two wrong acceptances and the dot-notation case on the
   fixed head, and one text of its own: all four now stop at `convert` with a named reason.

Checks on the fixed head, the fix implementer's runs: `make tier` exit 0 with 128 planted faults
caught; `make reference-parse-init` 9,089 of 9,089 equal; `make reference-convert-init N=1000`
exit 0 with 104 accepted with pinned Lean's term, 0 different, 0 rejected where Lean accepts,
0 errors; 750 of Init's 9,089 theorems convert.

The fix round raised the style baseline's globals of `convert.fs` (3 to 6) and `grammar.fs`
(43 to 45) for the name-tables of node kinds the re-check asked for (load-time tables, never
written afterwards): accepted with this record.

Open, as plan tasks (plan 9.4.8z21): the stored-type printer as a mode of present/print-forth.fs
(the first review's M4); an open's namespace resolved against the namespaces around it (about 96
Init theorems stop); dot notation unfolding a reducible binder type to its head (about 150 stop);
rows for `cases`, `generalize .. at *`, `induction .. generalizing`; named arguments, `private`,
`open .. in`; `check FILE.lean` directly; the author path reading the 4.5 data.

## The re-check review (batches 1d and 1e), as written

Independent Forth reviewer (Opus), read-only. Verdict: MAY MERGE AFTER FIXES (H1 and M1-M4 first).
Findings: 1 high, 4 medium, 3 low, 2 style.

### Differs from pinned Lean
- H1. `open X hiding a` is read as a plain `open X`. src/syntax/module.fs:145 md-open-hiding goes to
  md-open-ns, which records X in parse-opens; the hidden names are dropped and rn-open never skips
  them. Lean's resolveOpenDecls does (`exs.contains id`). Probe p29: `open Nat hiding succ_le_succ`
  then `succ_le_succ h`; p37: `open Nat hiding succ` then `succ a`. Both convert and check ACCEPTS
  both; pinned Lean REFUSES both. Related: `open X (a)` and `renaming` are not recorded at all
  (p06, p30, p36 stop, which is safe, but a root name Lean would see as ambiguous with X.a resolves
  to the root one). Fix: keep the hidden names and skip them in rn-open, or stop at hiding,
  explicit and renaming opens.

### Medium
- M1. Out-of-bounds write: src/core/resolve-name.fs:94-96 rn-candidate copies an alias target into
  the 256-byte rn-answer with no length check; aliases come from the --elab-data file; a
  600-character target crashes Gforth (probe rn-long.fs). Fix:
  `dup rn-capacity > if 2drop rn-long rn-stop exit then`.
- M2. Dot notation guesses instead of stopping: src/cli/leanforth-convert.fs:50-53 cvl-place looks
  only at explicit binders. Lean's addLValArg takes the first binder of ANY kind whose type matches
  C, passes it as a named argument when implicit, and unfolds reducible types
  (typeMatchesBaseName). Probe p13: `n.lt_add_right k h` (Lean accepts) converts to
  `n k Nat.lt_add_right h $` (c := n); check refuses with 222. Fix: find the first matching binder
  of any kind, and stop when it is not explicit.
- M3. Reuse (blocking): dot.fs:57 cv-last is author/namespaces.fs:41 lfa-last-part; "first part
  and rest" of a dotted name is written three times (convert.fs:273 cv-split, simp/hidden.fs:44
  sh-split, nat-offset.fs:90); rn-parent is only an alias of dotted-parent. Fix: `dotted-last`
  ( addr u -- addr' u' ) and `dotted-first` in lib/bytes.fs, replace every copy.
- M4. The first review's M4 (stored-type printer as a mode of present/print-forth.fs) has no plan
  row; S2, S4 and the rest of S1 may be plan tasks but each needs a row.

### Low
- L1. pairs-each (lib/bounds.fs:106) has no library test (fault F3 missed by tests/lib/lib.fs).
  Add rows like the cells-each ones (0 pairs, negative n, values passed through below).
- L2. The hide-set clear in lfc-hide-step (cli/check-lf.fs) has no test (fault F4 not caught at
  all). Pin: a run with --simp-hide, then one without, then lf-simp-hidden# must be 0.
- L3. hidden.fs sh-name accepts `Nat.` as `Nat`; the header says a malformed line refuses the
  file. Refuse an empty part.

### Style
- S1. Two IF chains on the node kind should be a name-table of kinds: dot.fs:122-129
  (ident/app/proj/paren/ascription) and convert.fs:320-324 (cv-app-head).
- S2. cvl-place still uses `3 pick`; keep n on the return stack.
- No new module-level state; metrics: 1,048 words in 12 changed files, none over 5 lines.

### First review, one line each
H1, H2, H3, M1, M2, M3, M5, L1-L4, S3: fixed. M4: open (plan row). S2, S4, rest of S1: plan tasks.

### Probes: 40 (convert then check on Init 4.5 data, against pinned Lean's dump)
Equal to Lean 21; Lean refuses and LeanForth stops 3; named stop where Lean accepts 13; converted
then refused by check 1 (p13); ACCEPTED WHERE LEAN REFUSES 2 (p29, p37).
Faults: 6 planted; 4 caught, F3 caught only by convert.fs, F4 not caught.
Uncertain: a strict-implicit trailing binder (consumeImplicits) in cv-result; reserved names such
as `foo.eq_1` not probed.

## The first review (slices 1b and 1c), as written

Findings: 3 high (blocking), 5 medium, 4 low, plus 5 style. Verdict: MAY MERGE AFTER FIXES (H1-H3 fixed, or each given a plan row with a stop in code; M1-M3 fixed).

### Differences from pinned Lean (first)
- H1 `open Nat` / `namespace Nat` + `min`: convert writes `Nat.min`, Lean elaborates `Min.min`; check ACCEPTS with another statement (probes p01, p02: "other statement"). Lean: ResolveName.lean:134-143 (resolveQualifiedName skips a protected constant for a one-part id), :211 (aliases from `export`). convert.fs:185-208 takes the one candidate it can see. This also causes the yardstick's R Int.min_eq_right and Int.max_eq_left. Fix: carry protected marks and Init's aliases in the elab data and apply Lean's rule; until then stop as author/namespaces.fs:178-183 (lfa-library-short?) does, and report what that costs.
- H2 Variable instance binders dropped: implicit.fs:85-87 cv-first-here? matches the text's anonymous `[C α]` to the FIRST stored instance binder. Example: `variable [BEq α]` + `theorem List.erase_cons_head [LawfulBEq α] ...` (b1) and List.filter_eq (b2) convert with exit 0 and leave `[BEq α]` and `[LawfulBEq α]` out; check said unsupported (117) there, so no wrong acceptance has been seen yet. The no-binder path (:97, the name must be empty) drops a named `[inst : C α]` variable. Fix: match the text's whole header binder list (kind, plus the name where the text gives one) against the stored binders, and stop unless exactly one offset fits.
- M1 Universe order: `universe v u` + `{α : Sort u} {β : Sort v}` gives `.{u,v}`, Lean gives `.{v,u}`; check accepts (p26, "other statement"). Lean: DeclUtil.lean:79-88 sortDeclLevelParams (declared order, then the rest by Name.lt). forms.fs:66-71 and 89-91 write the order of occurrence. Fix: parse-each keeps the `universe` names (as parse-opens keeps opens) and they are written in Lean's order.
- M2 Guess, not a stop: `fun ⟨⟩ => (1 : Nat)` converts (exit 0) to `<< >> 1 Nat :` with no `fun` (p24); check refuses with error 18. forms.fs:40-44 cv-binder-item writes any node that is not a hole as a term. Fix: allow only identifiers, typeAscription and the binder kinds that have rows; else `c" a fun binder that is a pattern" cv-stop`.
Probes (26, over Init, convert -> check -> pinned Lean node for node): equal 16 (p04 protected in a namespace, p06 two unnamed instances + ite, p09 namespace + open, p10 && || ! by_cases <;>, p11 &&& <<<, p12 xs[i]!, p14 -x, p15 rwa at, p16 ite, p17 _root_, p19 ∈ :: ++, p20 Nat+Int coercion, p21 ¬ ≠ ∧ ∨ rw ←, p22 h.symm, p23 ∀ x ∈, p25 short name in a namespace); stop with a named reason 5 (p03 @[simp] on a new theorem, p05 private, p07 auto-bound, p08 variable, p18 open..in); DIFFERS 6 (p01, p02, p26 accepted with another statement; p24 refused; b1, b2 wrong binders). Attributes: dropped only on library theorems, which is safe (none changes the theorem's own term). Auto-bound binders: taken from Lean's stored type, so they are Lean's apart from the prefix rule in H2.

### The D cases (item 2)
I read 4 sources (Nat.zero_xor, Nat.or_self, Nat.xor_self: `apply Nat.eq_of_testBit_eq; simp`; Array.mem_push: `simp only [mem_def]; simp`) and checked 2. The renamed copies of Nat.zero_xor and Nat.or_self are ACCEPTED, and their proof terms use the library's Nat.zero_xor and Nat.or_self: check's simp set contains the theorem itself. So these are check's simp scope, not the converter. The copy under its own name is refused (error 28, already declared), so no circular proof is ever accepted under the library's name.
- M3: give the front end a plan row to limit simp to the declarations before the theorem and never the theorem itself (the implementer's question 1). Until then the D results are not a fair measure of the converter.

### Reuse (searched: FORTH_LIBRARY.md word index, grep of src/ by name and shape, check-duplicates.py: "185 groups, none new or grown", check-lib-callers.py: clean)
- H3 (blocking) Name resolution is written twice. convert.fs:174-208 (cv-join, cv-offer, cv-candidate, cv-same, cv-namespaces, cv-opens, cv-outer, cv-rooted?, cv-unrooted, cv-search, cv-resolve, cv-answer; about 30 lines) re-implements author/namespaces.fs:102-197 (lfa-joined, lfa-unrooted, lfa-const-around, lfa-const-open, lfa-agree, lfa-resolve). The author copy has the protected-safe rule whose absence causes H1. Fix: one resolver, for example `( t-addr t-u ns-addr ns-u opens n xt -- c-addr u true | false )`, used by both.
- M4 (needs a plan row) convert-stored.fs:54-110 (cvs-term, cvs-level, cvs-succs, cvs-base, cvs-two, cvs-type, cvs-sort, cvs-app, cvs-const, cvs-arrow, cvs-args; about 45 lines) is a general "kernel term as natural LeanForth" printer inside a CLI file. present/print-forth.fs:273-341 already prints the same sorts and levels in kernel form, on frames instead of host recursion. Make it a natural mode of print-forth.fs.
- L1 cvs-pi (convert-stored.fs:23-25) is core/compact-exprs.fs:151 expr-pi-after: `: cvs-pi ( e i -- e' flag ) lfc-tier swap expr-pi-after 2dup expr-pi? nip ;`. cv-name-why's `s" «" search nip nip` (convert.fs:139) is module.fs:118 md-quoted?. cv-node? (convert.fs:103) is `dup if stx-node? then` (stx.fs:54).
- L2 cv-listed? (convert.fs:150-152) and cv-kept? (implicit.fs:53-55) are one linear text search over a slab: one word with an xt for the element's text.
forms.fs is one table in practice: 69 `form:` rows and 9 `head:` rows, and the writers (about 25) are only for forms that need logic. elab-data.fs: the ed-rows: tables reuse data-file.fs's dfile-fields (net -13 lines). Good.

### Tests and faults
I planted 5 faults in a scratch copy and ran tests/convert/convert.fs and library.fs: F1 `∉` drops its `¬` (forms.fs:210): CAUGHT. F2 ite branches swapped (:225): CAUGHT. F3 cv-first-here? ignores the text's binder name (implicit.fs:87): NOT caught. F4 cv-plain? without forall (convert.fs:158): NOT caught. F5 cv-plain? without depArrow (:159): NOT caught. (A sixth try was a malformed fault and is not counted.)
- M5 Add tests: a variable explicit binder before the text's own explicit one; a local typed `∀`, and one typed with a dependent arrow, passed as an argument; regression pins for H1, H2, M1, M2.
- L3 An `-o` that cannot be written goes to outcome-full, exit 3 ("memory ran out", leanforth-convert.fs:81); library.fs:85-86 pins only "not 0". Fix: exit 4 or document it, and pin the code.
Coverage: the two "unreachable:" entries (convert-stored.fs:87, leanforth-convert.fs:98) are plausible from the code; I did not probe them.

### Re-entrancy
New globals, all written at load: cv-forms, cv-actions, cv-heads (name tables), the texts tables cv-simps, cv-simp-alls, cv-group-kinds, cv-kind-words, the deferred words (set by `is` in the CLI and the tests), and elab-data's 8 ed-rows: tables (globals 71 to 79). Run state is in context records and slabs (cv, cvi, cvs, md, cv-out, cv-locals, cv-argv, cv-univs, cv-autos).
- L4 form:, writer:, head: and cv-action: (convert.fs:367-381) do not abort once context-sealed? is true. Add the elab-data.fs:387 guard: `context-sealed? abort" convert: a row added after context-new"`.

### Forth style
forth-metrics, 6 converter files: 340 words, none over 5 lines (the longest is 5), 0 without a stack comment, 21 deep shuffles, 91 return-stack operations (convert.fs 43), 3 globals (the name tables), no locals. All 8 files: 900 words, 75% of 1-2 lines. Baselines: new forth-quality entries (convert.fs rstack 43 is the outlier); elab-data words 511 to 490; duplicates: cv-local-call and cv-whole joined existing groups, and one new false positive (cv-search / mcd-run), all plausible.
- S1 PICK: convert.fs:95 cv-pair `2 pick` -> `2over nip over + 1+ lf-pf-gap`; forms.fs:17 `3 pick count` -> `2over drop count`; leanforth-convert.fs:42 cvl-place `3 pick`: keep n on the return stack, or compare with `: cvl-heads? ( n e -- n e flag ) 2dup cvl-domain = ;`.
- S2 IF chain on a marker character, cv-marked-op (convert.fs:337-340): register `@ * {` in a prefix name table, as the suffixes already are in cv-actions.
- S3 Repeated phrase `dup s" KIND" cv-kind? c" why" cv-must` (forms.fs:77, 80, 140, 152): `: cv-must-be ( stx c-addr u why -- stx ) >r 2>r dup 2r> cv-kind? r> cv-must ;`.
- S4 The binder writers (forms.fs:22-38) each repeat `c" W" swap dup A stx-get swap B stx-get cv-binder-names`: name a word that takes the word and the two paths.
- S5 cv-each (convert.fs:118-121) keeps the xt as an outer loop index (`dup 1+ swap ?do .. j`). It is lib/outcome.fs's ok-each idiom, but it needs the one-line comment it has, or a named helper.

### What I ran
On an archive of c835868b in scratch (`git archive`), with no worktree and no .tools link: forth-metrics; check-duplicates.py; check-lib-callers.py; bin/leanforth convert and check on 26 probes plus 2 Init --decl conversions (Gforth 1.0.0, Init snapshot of .claude/work/simp-e); pinned Lean `--run` of tests/front/hand-terms.lean (LEANFORTH_TEST_JOBS=2, LEAN given as an absolute path for that one process only); 5 planted faults on the two converter test files. I did not run the tier, the yardsticks or Lean's build. Uncertain: `open X` is offered as written, while Lean resolves X relative to the namespace, and `open X (a)`/`hiding` forms were not probed. Tokens: about 150k.
