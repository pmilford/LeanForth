# Review of the last commits before the push of ecb05050

Commits, read one by one (not a contiguous range): `25739635`, `0b7587e8` (Forth source); `ef87423a`, `4be44c8f`, `3278b334` (tests only).
AI review by the Forth reviewer that raised L1 and L2; it does not replace the owner's approval.

**Findings: 0 critical, 0 high, 0 medium, 1 low.** Nothing here holds up the push.

- **N1 (low, comment).** src/lib/task.fs:98-99: "Requires portability.fs, blocks.fs, context.fs and module.fs" leaves out bytes.fs, required
  since cebfa344 for `minus?`, and bounds.fs. The same omission that 0b7587e8 corrects in bigint.fs. Add both names.

## 25739635: L1 and L2

- **L1 closed.** `name-child ( name s -- name' )` counts the prefix and hands both to `name-mk-str`, which takes both: the name stays
  the caller's, the String is consumed. `name-dot` makes the String (`mk-string`; `msg-new`, used before, is that word) and does the same.
  Ownership at each caller is as before:
  - `cases-name`, `rec-name`: the result goes to `lx-keep`;
  - `rec-taken`: borrowed by `taken`, then given back by `dec`;
  - `rec+`, `nested-recs+`: consumed by `list-cons`.
- **No copy left.** Every `name-mk-str` in src was looked at. `part+` (closure.fs:115) takes its prefix owned; `name1` (inductive.fs:134)
  has no prefix; `suffixed` (inductive.fs:135) lengthens the last part instead of adding one; interp.fs:178-179 builds one constant name
  from owned parts. `name+` (interp.fs:109) appends a name to a text, so the sketch's name was rightly not taken.
- **L2 closed.** The test marks the type unsafe by hand, checks that `ind-unsafe?` sees it, and asks for safety 0; the safe type gives 1.
  The planted fault `ie-cases-always-safe` changes just that branch.
- The second new line for `name-child` (`-> 0` against N.y) would pass for almost any wrong result. The line before it covers the word,
  as `name-dot` calls it, so this is a remark, not a finding.

## 0b7587e8

Header comment and test list only, no code. The list in tests/lib/bigint_differential.py is now exactly what bigint.fs loads, followed
through every `require`: 12 files, bytes.fs bringing store.fs and blocks.fs.

## The tests

- **ef87423a** pins what it says. The binder counts are right by hand (R, Ma, Mb: motive, major premise, one minor premise). R.mk's minor
  premise has 1 binder and would have 2 with the hypothesis left in; Mb.b keeps 2. Mb is the second type, so a wrong `place` gives it Ma's
  motive. The processor counts are right (6+1+2 = 9, 1, 4, 0). ir-refused-throw gives 5 and prints nothing, as src/il/run.fs:354 says.
- **4be44c8f** pins what it says. Two declarations in an import step give invalid, none gives invalid, one gives ok. In `again-reason` both
  refusals have code 1 and one name, so only the text tells them apart.
- **3278b334** is right: src/bridge/module-export.fs:143 has a private `file+`, which hid the test's; no `one-more` exists in src/bridge,
  src/cli or src/lib. That `mx-each-file` does count files is tested in tests/bridge/module-export.fs:392 (3).

## Reuse and style

Searched: `name-mk-str`, `name-mk-num`, `name-dot`, `name-child`, `name+`, `suffixed` in all of src. Both new words are one line with a stack
comment; no new state.

## Run and not run

Two runs, Gforth 1.0.0 (gforth-fast), in a `git archive` copy of ecb05050, each with one planted fault:
1. tests/bridge/add-decl.fs without the count of lines in `one-line`: fails at the new S1/S2 line, as it should.
2. tests/bridge/cases-on.fs with `name-child` not counting the prefix: stops with status 1, so the reference count is guarded.
Neither test was run unchanged here. Not run: the other changed tests, the listed planted faults, any suite, Gforth 0.7.3.
