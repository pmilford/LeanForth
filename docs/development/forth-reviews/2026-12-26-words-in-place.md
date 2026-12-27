# Forth review of branch tr-fast (words of the checker compiled in place)

Range: `b4dffc342..33a10c0d4`. Reviewer: independent agent, Opus 5.6, effort high, 2026-12-26. Read-only on the branch; probes in private clones below
`.claude/work/speed/review-fast/` (`base`, `new`, `probe`).

Findings: 0 critical, 0 high, 2 medium, 5 low. Verdict: **GO WITH CHANGES** (M1 and M2 before the merge; each low one fixed or made a plan row).

No behaviour change was found: no wrong verdict, message, step count or name binding.

## Findings

### M1 (medium, trust guard). `tests/core/check_log_isolation.py:253, 270-280, 370`: `macro:` and `;macro` are let through in forms the rule means to forbid
Planted in `src/kernel/mixed-head.fs` of a private copy. Caught: EVALUATE, FIND-NAME or MACRO-OPTIMIZER in a kernel file (also in a `macro:` body); `macro:` or `MACRO:` inside `:` or
`:noname`. **Not caught:**
- (a) `;macro` closing a colon definition. The word reads one way and is compiled another way in every user:
      :noname drop postpone true ; : zz ( -- f ) false ;macro   : u zz ;   zz . u .   \ prints 0 -1
  `definitions()` lets either ender close either opener. This is new with the branch. The host's own `opt:` does the same (`0 -1` too); it was already unguarded.
- (b) `macro:` reached under another name, which the "top level only" rule exists to stop: `' macro: alias m`, `' macro: constant m`, `synonym m macro:`, `defer m ' macro: is m`, then `m` inside a definition.
- (c) `macro-read` inside a definition, and a name added to the reader's list: `get-current macro-words set-current : x .. ; set-current`.
None is in the branch, and none lets input text run (see "Trust boundary"). It is a hole in a guard, not a fault in the checker.
Repair: in `definitions()` pair each opener with its own ender (`{":": ";", ":noname": ";", "macro:": ";macro"}`) and report a `;macro` that closes anything else; report a `macro:`
that does not open a definition (the token before it is `'`, `[']`, `postpone`, or it is an operand of `synonym`); add `macro-read`, `macro-words`, `set-optimizer` and `opt:`
to NAME_LOOKUP, with macro.fs excepted. One test each in `test_check_log_isolation.py`.

### M2 (medium, fails open). `src/lib/macro.fs:93-98`: the refusal of unsafe bodies is a list of names, and it is incomplete
The header (lines 16-19) and FORTH_LIBRARY.md say that a body using what belongs to the word around it, or reading the source, is refused. Accepted today on Gforth 1.0:
- `macro: b ( -- ) ;s ;macro   : v 1 b 2 ;` leaves `v` early (prints 1). `;s` is EXIT under another name.
- `macro: a ( -- ) [defined] dup [if] 1 [then] ;macro   : u a zork ;` compiles without an error: each use swallows the next word of its user's source.
- `does>`, `[: ;]`, `assert(`, `,"`, and any immediate word of the project's own (one that parses reads its user's source). `action-of` and `+to` are defined and fail only at the first use.
None of the 110 bodies, nor the runtime's, does this: the only immediate control words in them are IF, ELSE, THEN.
Repair, fail closed: refuse every immediate word but a short list, and name `;s` and `,"`. Tried in a private copy: macro.fs (1.0 and 0.7.3), rt/inline, forms, checking, lib.fs and
environment.fs pass, `src/main.fs` and `src/load/run.fs` load, and the cases above are refused but `,"`, which is not immediate and needs its name in the list.
    wordlist constant flow-words
    : flow: ( "name1 .. namen" -- )
      begin parse-name dup while flow-words ['] create named-in repeat 2drop ;
    s" flow: if else then begin while repeat until again ahead case of endof endcase do ?do loop +loop chars" evaluate
    : immediate-name? ( addr u -- flag ) dup pad c! pad 1+ swap move pad find nip 1 = ;
    : flow-word? ( addr u -- flag ) flow-words search-wordlist dup if nip then 0<> ;
    : laid ( addr u -- true )
      2dup immediate-name? if 2dup flow-word? 0= if body-refused then then word, true ;
`body-word?` then ends in `else laid then`. (`chars` is immediate on Gforth 1.0. A name over 255 characters needs a guard before PAD. The isolation guard must allow `find` in macro.fs.)
Tests: `;s`, `[defined]`, `does>` and an immediate word of the test's own in `bodies-of`; one planted fault.

### L1 (low, name binding). `src/rt/words.fs:146`: two public words named `macro:`
Which one a file gets depends on the search order. Case: `require src/rt/words.fs  lf-rt order+  require src/lib/hash32.fs` puts `u32s lb-mid lb-half hash-fmix hash-step` into the
runtime's table. No source file does it today: every `require` in `src/` stands before `rt-open` or `bridge-open`, and after loading `src/load/run.fs` the table's 384 entries
are all the runtime's.
Is the second word needed? The table is (forms, `?ck`, in-place code on 0.7.3); its name is not. Repair: call it `rt-macro:`, or a plan row and a rule in `check-layers.py`.

### L2 (low). `src/lib/macro.fs:121-127`: `macro-optimizer` and `in-place` are public with no caller outside the file
`src/rt/words.fs` uses only `macro-read`, `macro-define`, `macro-source`, `macro-body`, `macro-name`, `in-place?` and `macro-words`. Make the two private; `in-place` is also
a very general name (`tests/cli/elab.fs` has its own).

### L3 (low). `src/lib/macro.fs:71` and the header: "on Gforth 1.0" is not true of the engine `gforth-itc`
There a use stays a call while `in-place?` is true, so `tests/lib/macro.fs` fails (`around -> in-place?`). Results stay right, and the project does not support that engine; `gforth`, `gforth-fast` and
`gforth-ditc` pass. Repair: say so in the header, or find `in-place?` by a trial definition.

### L4 (low, test gap). Nothing in the suite compares a converted word's code in place with its own code
Coverage runs and 0.7.3 compile calls, so a fault only in the in-place form is seen only by the unit tests on `gforth` and `gforth-fast` (`make test-hosts`). My probe
compares, for each word, the cells of `:noname NAME ;` with NAME's own (`--no-dynamic`): a dozen lines, worth keeping as `tests/core/words-in-place.fs`.

### L5 (low, documents)
- `docs/development/FORTH_LIBRARY.md:28`: the bounds.fs row still lists `bytes,`, now in texts.fs.
- `docs/design/TRANSLATION_ROUTE.md:193` still gives `src/rt/words.fs` alone as the place of the mechanism.
- `docs/development/FORTH_STYLE.md` does not say when `macro:` may be used; it is now an everyday defining word (one line, pointing to the header).
- `tests/core/check_log_isolation.py:16`: a 125-character line in a wrapped docstring.

## The six questions

1. **Trust boundary: sound, with M1.** `evaluate` in macro.fs runs only from `macro:`, `macro-read`'s helpers and `macro-define`, on text of the file being loaded. Nothing in kernel, core or import calls them
   while running. An authored `.lf` file runs with three word lists of its own: `macro:`, `in-place` and `lf-lib` in one each gave "unknown name", and the unchanged file was accepted. I read, but did not
   attack, the path of Lean files and seeds: `src/il` looks names up in its own lists only.
2. **The 110 bodies: same meaning.** Apart from `macro:`/`;macro`, the moved `bytes,` and the `require` lines, the changed files of lib, core and kernel are token for token those of the base. A body's names are bound when the word is
   defined, in the same order and BASE as the word's own code. On `gforth` and `gforth-fast` (`--no-dynamic`) a use compiles exactly the word's own cells: 110 the same, 0 different, 1,194 cells. With literals
   before the use, 30 of the pure words over 20 edge values (min-n, max-n, 2^32 ..): 11,620 comparisons on each engine, 0 different. No body uses the return stack, a loop index, locals or a source-reading word.
   Among the tests, only `rt/io.fs` (`between?`) and `front/synth.fs` (`sort-key`) define one of the names again, for their own use.
3. **Hosts.** See L3 and L4. `tests/lib/macro.fs` passes on gforth, gforth-fast, gforth-ditc and 0.7.3 and under the coverage prelude.
4. **-4104** is used by nothing else. No file expects -4309 or `rt-macro-unsafe`. RUNTIME.md and FORTH_LIBRARY.md are right; no user document or language reference names either code.
5. **Planted faults reach the callers.** 36 of my own in converted words, 0 survived (168 short unit files of lib, core and import on `gforth`); most were caught in files that only use the word. 3 more in the
   mechanism (late binding, a call in place of the body, no optimizer) are caught by `tests/lib/macro.fs`. All 7,127 listed faults with a file in `src/` still find their text. 49 of the 110 words have no listed
   fault; most are one-fetch readers. Worth adding, as each decides something: `store-at?` (`u<` for `u> 0=`), `store-check` (limit left out), `lf-env-limit` (one more: a declaration sees itself),
   `lf-input-fingerprint` (0), `memo-probe?` (3 key cells). Each of these was caught when I planted it.
6. **Style** below.

Also run: `check --no-manifest --json` of both trees on 22 small exports, each at the default fuel, at fuel 300, and at fuel 5,000 with 1 MB a check (66 pairs; accepted, rejected, exhausted, unknown,
unsupported): exit codes and standard error equal; in the reports only times and resident memory differ.

## Reuse
Searched: LIBRARY_WORDS.md, FORTH_LIBRARY.md, `set-optimizer`, `opt:`, `]]`, `macro` over `src/`. `check-duplicates.py`: 184 baseline groups, none new or grown. `check-lib-callers.py`: clean. The move removes the runtime's own
reader (`comment-word`, `stack-counts`, `body,`, `unsafe:`). `src/rt/heap.fs:114` has another `opt:`, for field addresses: a different operation, no copy. `bytes,` moved, not copied. Nothing blocking; L1 is the one
double name.

## Forth style
`forth-metrics.py --words 10` over the 32 changed files: 2,108 words, 1-2 lines 73 %, 3-5 25 %, 6-10 19 words, over 10 none; none without a stack comment; the longest (`lf-mls-first`, 10 lines) is not of this branch.
`check-forth-quality.py`: ratchet holds. New state: the word list `macro-words`, filled while loading; no new VARIABLE or VALUE. macro.fs is small words with clear names; `macro:` keeps
the optimizer on the return stack over RESTORE-INPUT, which is right. Nothing to refactor beyond M2 and L2.

## Not run
`make tier`, any large export, the pinned Lean (no rule of the kernel changed), the Python end-to-end tests, my own timing or instruction counts. The author's figures (28 % fewer instructions, equal verdicts on Init and Mathlib parts) are
taken from the notes. `make tier` has not been run by the author either and is due on the final head. The Verdict-version lines are present and the script accepts them; what I ran agrees with their reason.

**GO WITH CHANGES**

## Answers (2026-12-26, the author, on this branch)

- **M1 done.** The guard now pairs each opener with its own ender (`;macro` closing `:` or `:noname`, `;` closing `macro:`, one never closed, one that closes nothing), and refuses `macro:` and `;macro` after
  `'`, `[']`, `POSTPONE`, `SYNONYM` and the like, so an alias, a constant, a synonym or a deferred word of it. `macro-read`, `macro-words`, `macro-define`, `macro-optimizer`, `set-optimizer` and `opt:` are
  refused in every layer but those that run text. Found while repairing it: Gforth 1.0 also runs `` `evaluate `` and `Forth:evaluate`, which the guard passed for every lookup word before this branch too;
  both spellings are now recognised. Each evasion has a test in `tests/core/test_check_log_isolation.py`; faults `mac-guard-any-ender`, `mac-guard-other-name`, `mac-guard-parts`.
- **M2 done** as proposed: every immediate word is refused but the control flow and `CHARS`; `;s`, `,"` and `]` are refused by name, and so is a name longer than 255 characters. The immediate check runs where the host can
  compile in place (Gforth 1.0): on 0.7.3 every use is a call, and `FIND` there calls the words of a structure's fields immediate, so the runtime would not load. An alias of `>R` or `EXIT` that is not immediate is still
  not seen; the header says so. Tests: 56 words, `;s`, `[defined]`, `does>`, `[:` and an immediate word of the test's own among them; faults `mac-source-word-taken` (re-pointed: no immediate word refused) and
  `mac-exit-by-another-name`.
- **L1 done.** The runtime's word is `rt-macro:`; the library's `macro:` is the only one of its name. The checking tools read both.
- **L2 done.** `macro-optimizer` and `in-place` are private.
- **L3 done.** `in-place?` is found by a trial definition while loading, so it is false on `gforth-itc`. Run there and passed: `tests/lib/{macro,lib}.fs`, `tests/rt/{inline,forms,checking}.fs`, `tests/core/environment.fs`.
- **L4 done.** `tests/core/words-in-place.fs` (`make test-environment`, with `--no-dynamic`) compares the cells of a definition that holds each word alone with the word's own code, for every such word `src/main.fs`
  loads: 110, and the library's trial, which must differ. Fault `mac-other-code-in-place`: a use that holds more than the body, with the same results.
- **L5 done**: FORTH_LIBRARY.md, TRANSLATION_ROUTE.md, FORTH_STYLE.md (section 5) and the guard's docstring.
- **The five faults** of question 5 are listed: `ip-store-at-count`, `ip-store-check-no-limit`, `ip-env-limit-self`, `ip-input-fingerprint-none`, `ip-memo-probe-three-keys`; all caught.
