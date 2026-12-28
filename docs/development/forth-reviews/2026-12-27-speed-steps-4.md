# Forth review of branch tr-speed-4 (two speed steps of `elab`)

Range: `2ea395ba9..5ea235216` (`0b212fbbe` step (a), `ff47f8d08` step (b), `5ea235216` texts). Reviewer: independent agent, Opus 5.6,
effort high, 2026-12-27. Read-only on the branch; probes in a private clone below `.claude/work/speed/review-4/`, deleted afterwards.

**Verdict: GO WITH CHANGES.** 0 high, 2 medium, 5 low, 1 note. No wrong hit, no stale key and no word that differs in place was found.
Both medium findings are about what guards the change, not about its answers. An AI review does not replace the owner's yes where
AGENTS.md asks for one.

## Findings

**M1 (test gap). The keys that decide right from wrong in three tables are tested by nothing.**
`src/bridge/eq.fs:137-138` (`met?`), `src/bridge/mvars.fs:201-204` (`lift-remember`, `lift-cache`), `src/bridge/mvars.fs:327-331` (`hit2`).
Five planted faults that give wrong answers pass inner, mvars, maps, terms, mdata, deep, closure and ask.fs, and all 9,413 lines of `run-bridge.py`:

| fault | consequence |
|---|---|
| `a b eq eq-met duo-met?` -> `a a eq eq-met duo-met?` | a node met once counts as equal to any other of its hash: `expr-equal` true for two terms that differ in a binder's kind |
| the same with `0 b` | the same |
| a lift put, or looked for, under its amount without its cutoff (two faults) | a value lifted below a binder is used beside it |
| `hit2` looks at depth 0 | a result of one depth is given at another |

The code at the head is right in all of them. The gap is older than the branch (the memos' keys had no such test either), but the branch
rewrote or re-based these words, and its fault list has none for them. `expr-eqv` also decides whether two modules hold one theorem.
*Repair:* add the tests below to `tests/bridge/inner.fs` and the five faults to `tr-speed-4.toml`. Run: the tests pass on gforth, gforth-fast and
0.7.3 at the head, and each of the five faults fails them. (`missing-tests.fs` and `review-faults.toml` lie beside this review.)

```forth
: fun ( info -- e ) >r s" x" nm c-A c-B r> expr-mk-lambda ;
: held-twice ( e -- e ) dup inc ;
\ (F a a) and (F c b): a = b; a and c differ in the binder's kind alone, so in no hash.
: pair-second ( -- flag )
  0 fun held-twice 0 fun held-twice 1 fun held-twice {: a b c :}
  c-A a app a app  c-A c app b app  expr-equal 0<> ;
: pair-first ( -- flag )   \ the same, its sides turned
  0 fun held-twice 0 fun held-twice 1 fun held-twice {: a b c :}
  c-A c app b app  c-A a app a app  expr-equal 0<> ;
T{ pair-second pair-first -> false false }T
\ One shared node below a binder and beside it, in both orders.
: two-cutoffs ( -- e ) new-m {: m :} 0 bv 1 bv app dup inc {: s :}
  c-A s lam s app {: e :}  e 2 m lifted ;
T{ two-cutoffs  c-A 0 bv 3 bv app lam  2 bv 3 bv app app ex= -> true }T
: cutoffs-turned ( -- e ) new-m {: m :} 0 bv 1 bv app dup inc {: s :}
  s  c-A s lam app {: e :}  e 2 m lifted ;
T{ cutoffs-turned  2 bv 3 bv app  c-A 0 bv 3 bv app lam app ex= -> true }T
\ A result kept at one depth is not found at another.
: at-two-depths ( -- flag flag ) new-m {: m :} c-A {: e :}  e m c-B put2 drop
  e m hit2 dup if nip then  m 1 deeper  e m hit2 dup if nip then ;
T{ at-two-depths -> true false }T
```

**M2 (style gate). `scripts/forth-metrics.py` does not see the definition that follows a `macro:` one, and the branch's longest new word hid there.**
`analyse` sets `named` for `macro:` (it is a word that reads a name) and does not clear it at the definition's end, so the next token, a `:` or
`macro:`, is passed over. In the 61 files the branch changes, 108 definitions were unseen at the base; with 289 more `macro:` it is 298 of 4,800 (duo.fs
included). The style ratchet does not count them. With the script repaired in my clone the ratchet reports one count more: `src/lib/duo.fs: long words 1 > 0`.
That is `duo-seek` (`src/lib/duo.fs:75-80`), 6 lines without a reason. The fault is from `9155639d3` (tr-fast); its unit test runs without the
tree's list of naming words, so it does not show it.
*Repair:* (1) in `analyse`, `k = end + 1` -> `k, named = end + 1, False`, with a test that gives `macro:` as a naming word; (2) `duo-seek` in five lines
(run: `tests/lib/duo.fs` passes; its cost could not be told from the noise, so count instructions), or a comment that says why it is six:

```forth
macro: duo-keyed? ( entry k1 k2 -- entry flag ) 2 pick cell+ @ = swap 2 pick @ = and ;macro
: duo-seek ( k1 k2 duo -- a-addr true | slot false )
  {: k1 k2 duo :}  k1 k2 duo duo-home  duo duo-places {: index mask base :}
  begin dup cells index + @ ?dup while   \ i, the slot's offset + 1
    base + k1 k2 duo-keyed? if nip duo-value true exit then  drop 1+ mask and
  repeat cells index + false ;
```

**L1 (reuse). One table of the same kind stays a memo, and BRIDGE.md says there is none.** `src/bridge/staged.fs:58,77,159-160` (`sd-pairs`, "the pairs of
expressions found equal but for binders") is `2 0 memo-init`, no hooks: exactly `duo-met?`'s use and `eq-met`'s twin. `docs/development/BRIDGE.md`
says "Pointer-keyed caches live on `lib/duo.fs`, one table in each call's own record"; but `ks-set`, `ks-steps-of` (session.fs), `cl-marks`
(closure.fs), `rv-homes` (recheck.fs), `el-met` (elab.fs) and `prog-codes` (il/program.fs) are memos with an address as key, and `alike`, `rb` and `mp`
are context records. *Repair:* `sd-pairs` on duo, or a plan row; the sentence narrowed to the walks, and the longer-lived ones named with what holds their keys.

**L2 (test). The floor of `tests/core/words-in-place.fs:45` is one too low.** The run finds 853 words, the test asks for 852. Run: `lf-lsubst-stamp` made a plain
`:` again, and the test passes ("852 ... all tests passed"). *Repair:* 853 in lines 43 and 45.

**L3 (test). Two leaks are seen by no test:** `mp-outers cache-free` left out of `mp-free` (`src/bridge/module-parts.fs:143`), and the second `read-free`
of `read-with` (`src/bridge/read-back.fs:112`). Neither can give a stale answer: the record is erased, or emptied before the next use. *Repair:* one `leaked-by` line each.

**L4 (texts). The rule for a later author is there, but in two versions.** Section 14 of KERNEL_SPEED.md says at least 0.015 % of the calls of one run and at most
25 words; section 13 says "about 0.13 %", and FORTH_STYLE.md points to section 13 alone. In `words.txt` the last word of "though longer or rarer" (`held`,
rt/closure.fs) has no figures, and the README names only the two longer ones. *Repair:* the style guide names section 14; `held` gets its line.

**L5 (evidence). The line "Verdict version kept" is true, but its evidence is only of files that are accepted.** I ran the refused ones (below): equal, steps too.
*Repair:* name that comparison in the review's row or the next commit's message.

**Note.** `duo-claim` and `duo-met?` ask for room before they look, so a key that is there already can double a full table, and is refused as full when
memory is out. Harmless (the callers throw either way); one clause in the header would say so.

## The questions asked

1. **Can a table answer for a key that is no longer valid?** None found; read caller by caller.
   - *Same address, other depth:* both cells are compared as whole cells; the depth, the cutoff with the amount, and the kind of store are the second cell.
   - *Freed and used again:* replace, for each and equality have only nodes below terms that the caller holds. `mvars.fs`: a lifted node goes into `mv-saved`
     before it is a key; an assignment written over is saved by `written`; an origin's key is a counted value of the lift table, always put there first;
     pass 1's result is let go only after pass 2. `alike`: emptied after each answer. `read-back`: numbers, emptied before and after. `mp-outers`: `mp-free`
     empties it before the regions go. These lifetimes are the base's; only the table changed.
   - *THROW, abort, stack overflow:* `finally` or `catch` around every use, the context records again at teardown. A new entry's value is 0 before its slot is
     written; `cache-put` counts after the claim, so a refused claim no longer leaves a count behind (the old one did).
   - *Two tasks or contexts:* records of their own, or context records. **New globals: none.**
   - *In the kernel:* no kernel table was changed; `duo.fs` is not loaded by the checker.
   - *Hashing:* 60,000 to 100,000 keys of eleven shapes (steps of 16 to 1M, both addresses rising, one rising and one falling, a grid of pairs, one address
     with 100,000 cutoffs): at most 8 slots past the home. *Growth and full memory:* read, and 7 faults of mine in duo.fs caught. Tables over 100,000 entries not run by me.
2. **Is a word in place different from its call?** No. Compared by script, the 54 files are token for token the same but for `macro:` and `;macro` (289 pairs) and five
   `require ./macro.fs`. `macro.fs` refuses EXIT, RECURSE, the return stack, locals and loop indexes when a word is defined. None of the 289 is a DEFER, postponed, or the
   target of IS or `replace-word`; ticked ones give the ordinary word. The code test finds 853 words equal to their own code. On 0.7.3 all are calls. The mechanism is one word, `macro:`.
3. **Memory.** Dictionary +0.24 MB (main.fs), +0.27 MB (elab.fs). Peak of whole runs: 2,090 to 2,093, 2,102 to 2,105 and 3,088 to 3,092 MB: +3 MB each. Not measured on a file that needs many GB.
4. **Reuse:** below. 5. **Tests:** M1, L2, L3.

## Reuse

Searched: LIBRARY_WORDS.md and FORTH_LIBRARY.md; `grep` over src/ for `/memo`, `memo-init`, `memo-once`, `memo-claim`, `memo@`, for `mask`-and-probe loops and `htab-`;
`check-duplicates.py` ("none new or grown") and `check-lib-callers.py` (clean). `memo.fs` can carry two-cell keys and did; duo.fs is a second, smaller table for the same
keys. I accept it: the header says when to take which, FORTH_LIBRARY.md gives both costs, and seven files of the bridge use it. `htab.fs`, `cons.fs`, `prefix-table.fs` and `name-table.fs` do not
fit (hooks, records of other shapes, text). No copy of it exists elsewhere. Other two-cell memos without hooks: `sd-pairs` (L1); `ac-lt.fs`'s `al-masks`,
`offset-walk.fs`'s `ow-memo` and `mdata.fs`'s notes are uses of the library outside the walks of this step; no finding.

## Forth style

`forth-metrics.py`, repaired as in M2, on the 62 files: 4,800 words, 75 % of 1-2 lines, 23 % of 3-5, 30 of 6-10, 1 longer; as shipped it says 4,502. Globals 174 and context members 65,
as before. duo.fs: short words, named fields, one outcome vocabulary, helpers private; `duo-seek` see M2. The two other growths that the ratchet reports
(`src/bridge/units.fs`, `src/cli/final-run.fs`) are in files that this branch does not touch.

## What was run

Gforth 1.0.0 (`gforth`, `gforth-fast`) and 0.7.3, nice 10, on a machine with load 7 to 14.

- `tests/lib/duo.fs`, `tests/bridge/{inner,mvars,mdata}.fs`: pass on all three; `tests/bridge/maps.fs`, `tests/rt/region.fs` on the two 1.0 engines; `words-in-place.fs` on gforth; `run-bridge.py`: 9,413 of 9,413.
- 30 faults of my own: 19 caught by the unit files, 2 more by `run-bridge.py`. Of the 9 left, 5 give wrong answers (M1), 2 leak (L3), 2 only change the cost.
  The first two of these runs used `mutants.py`'s default of 4 jobs, for about 8 minutes, against the rule of one process; the later ones `--jobs 1`.
- `elab --all --compare-all --jobs 1`, base against head, reports equal but for times and memory, every file status 0:

| list | base | head | |
|---|---:|---:|---:|
| `Logic/Relator` | 117.5 G | 97.8 G | -16.8 % |
| `Logic/OpClass`, `Logic/Function/Conjugate` | 127.7 G | 107.9 G | -15.5 % |
| `CategoryTheory/Core` | 268.6 G | 231.4 G | -13.8 % |

- A file with wrong, unfinished and right theorems over Init: the same text and status 1 from both.
- `check --no-manifest --json` on 125 exports (check-declaration-cases, relaxed, relaxed-bad, every fifth of check-block-cases): 1,106 declarations, 841 accepted, 200 rejected,
  58 relaxed, 5 unknown, 1 invalid, 1 skipped: verdicts, reasons and steps equal.
- `check-verdict-version.py --base 2ea395ba9`: passes. `check-forth-quality.py --strict` with LOG-row.md: none of the branch's commits is left over (nine older ones of tr-batch are).

**Not run:** the author's recorded suites, his 24 faults and the re-targeted ones; the full tier; `make cover-changed`; a comparison with pinned Lean beyond the module files and
`bridge.expected`; two contexts in parallel; tables of millions of entries; Physlib; the module files that `-o` writes; seconds.

## The answers (2026-12-27, the author, `1af5228f4`)

Written by the author of the branch. The commit changes `src/lib/duo.fs` and `src/bridge/staged.fs`, and no reviewer has read it yet.

- **M1, repaired.** The reviewer's tests are in `tests/bridge/inner.fs` and his five faults in `tr-speed-4.toml`; each is caught.
- **M2, repaired.** `analyse` clears `named` at a definition's end, with a test that gives `macro:` as a naming word. `duo-seek` is the reviewer's form, five lines:
  71.36 G for `Core.lean` after the import where the older form took 71.33 G, 203.04 for 203.02 G for the small theorem. With all definitions counted the ratchet
  holds, and no count of the baseline was raised for it.
- **L1, repaired.** `sd-pairs` lies on `duo.fs`, with a test that an emptied stage knows no pair, and a fault. BRIDGE.md speaks of the walks only, and names `ks-set`,
  `ks-steps-of`, `cl-marks`, `rv-homes`, `el-met` and `prog-codes` with what holds each key. These stay memos.
- **L2, repaired.** The test asks for all 854 (`duo-keyed?` is new).
- **L3, repaired.** The leak of `mp-outers` is counted in `tests/bridge/compare.fs`. That of the read-back frees itself at the next read, so a count of blocks cannot see it:
  `tests/bridge/ask.fs` asks that the table is empty after a read, also after a refused one. A fault for each.
- **L4, repaired.** FORTH_STYLE.md names section 14, section 13 says that its rule is the first round's, and `held` has its figures.
- **L5.** The evidence for refused declarations is this review's: 1,106 declarations of 125 exports, 200 of them rejected and 5 unknown, with verdicts, reasons and
  steps equal, and a file with wrong and unfinished theorems with the same text and status 1.
- **The note** is a clause in the header of `duo.fs`.
