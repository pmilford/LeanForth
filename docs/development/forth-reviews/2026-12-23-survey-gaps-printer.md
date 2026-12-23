# Forth review: the printer behind Expr.dbgToString (tr-survey-gaps)

Range: `d679e059..a91a7ddb` (c4e8f7cd, 142f02a8, bb179115, a91a7ddb). Findings: **1 blocking (reuse), 0 high, 2 medium, 5 low**.

No text was found that differs from pinned Lean's. Nothing in the range decides a verdict; the kernel's rules are not touched.

Probes: `/tmp/claude-1000/s/685752176226/scratchpad/` : `review-gaps` = a91a7ddb, `m` = a copy for planted faults, `probe/` = the
Lean files and their outputs (`a`, `b1`, `c6`), `mut.py` = my faults, `m/tests/bridge/zz-leak.fs` = the count of leaked objects.

## Blocking

### B1. `name-root` is a second `first-part`
`src/bridge/print.fs:34`, `src/bridge/recheck.fs:117`.

Both give the name of a name's first part, and `anonymous` for `anonymous`, by the same loop over `name-pre`:

    : name-root ( n -- n' )  begin dup scalar? if exit then dup name-pre object? while name-pre repeat ;       \ print.fs
    : first-part ( name -- name' )
      begin dup scalar? if exit then dup name-pre dup scalar? 0= while nip repeat drop ;                        \ recheck.fs

`check-duplicates.py` does not see it, as the two bodies differ in tokens. Fix: one public word beside `name-pre` in `expr.fs` (Lean's
own name for it is `getRoot`), the shorter body, and both copies gone:

    \ The name of n's first part, borrowed; anonymous has none (Lean's Name.getRoot).
    : name-root ( n -- n' ) begin dup scalar? if exit then dup name-pre object? while name-pre repeat ;
    : private? ( name -- flag ) name-root s" _private" last-part? ;      \ recheck.fs

## Medium

### M1. A leak: the third argument of `Name.replacePrefix` is borrowed too
`src/bridge/print.fs:116` (`fixed-name`), and the comment in `src/bridge/expr.fs:70`.

The import's comment says only `old` is borrowed. The seed's own signature marks both `old` and `new` as borrowed
(`F Lean.Name.replacePrefix tobj 3 1 0 tobj 2 1 tobj 3 1 tobj`, `bridge.seed:3127`), and a run shows it: counts 2 2 2 before the call,
1 2 3 after it, the result holding one of the three. So each metavariable whose name begins with a number leaves the name `M` and
its string behind: 72 bytes for each `?M.b` printed. (Lean's usual `_uniq.12` does not begin with a number, so this is rare.)
`inductive.fs:440` is right as it is: it gives `0 box`.

    \ (old and new are borrowed.)                                                                              \ expr.fs
      dup counted swap name-root 0 box s" M" name-dot dup >r name-replace r> dec ;                             \ fixed-name

With it my count is 0 for every kind of expression, and `print.fs` and `report.fs` exit 0.

### M2. The leak tests do not count objects, so they pass with leaks
`tests/bridge/print.fs:47-60`; `tests/mutants/faults.d/tr-survey-gaps.toml`, `print-body-leaked`.

`blocks-of` compares `live-blocks`, the number of ALLOCATEd blocks. Objects up to 4,096 bytes are slots of 4 MiB chunks
(`src/rt/object.fs`), so a lost one does not change it. The file's first lines say "every block given back", and M1's own case (`7 nm#`)
stands there with `-> 0`. Eight leaks that I planted, one at a time, pass both `print.fs` and `report.fs`: the lowered body of an
arrow, the name and the body of a `let`, a projection's number, the free variable put into a body, the name `shown-name` gives, the
number-rooted binder's `x`, a clashing name tried before. `print-body-leaked` is noticed, but by the count `3 0` of the
allocation sweep on another line, not by the test that is there for it.

What does see them (it finds M1, and four of the eight planted together; 0 for all kinds with M1 fixed):

    lf-rt-private order+
    : bumps ( -- n ) 0 #classes 0 do i class-at class-bump @ + loop ;
    \ Slots never used before that a second and a third print take: 0 when the first gave all back.
    : leaked ( e -- n )
      dup expr-dbg-to-string dec bumps swap  2 0 do dup expr-dbg-to-string dec loop drop  bumps swap - ;

It belongs in `tests/bridge/support.fs` or `tests/support/`: `terms.fs:160`, `mvars.fs:66` and `maps.fs:37` have the same `blocks-after` and,
by reading, the same blind spot for small objects (not tried; a plan row is enough for those). Then: `leaked` on one expression of each
kind, a big projection index and a clash among them; faults for the arrow, the `let` and `fixed-name`.

## Low

- **L1. `quoted+` recurses once for each quote; the C++ loops** (`print.fs:88`). With Gforth's default stacks a literal with 1,000 quotes
  prints and one with 5,000 is THROW -2058. With the command's stacks `elab` prints 100,000 and
  ends at 6,000,000 with `error: internal fault; nothing of the file is reported`, status 5, where Lean prints (`c6.lean`). A loop is as short
  (tried: both test files pass, 20,000 quotes print with the default stacks, `c6.lean` gives Lean's 12000002, status 0):

      \ The part of a text before its first c added; the text itself stays.
      : piece+ ( s c-addr u c -- s' c-addr u ) {: a u c :} a u c before-char msg+ a u ;
      : quoted+ ( s c-addr u -- s' )
        begin [char] " piece+ 2dup [char] " byte-scan nip while
          [char] " after-char 2>r s\" \\\"" msg+ 2r> repeat 2drop ;

  Add a literal with 20,000 quotes to `tests/bridge/print.fs`.
- **L2. A module's path now has «» too** (`src/bridge/module-export.fs:104`, through `msg-parts+`). The folder path of a module whose name has an
  empty part was as Lean's `modToFilePath` makes it (the part as it is, `Lean/Util/Path.lean:45`); now it is `out/A/«»` (run). It is a file that is
  not found, never a wrong answer. Let the caller's part word decide, or say in `kexc.fs` that `msg-parts+` is for texts to read only.
- **L3. Old text in `docs/development/BRIDGE.md:188`**: "Names are printed without Lean's `«»` escaping" needs "but an empty part is `«»`, as
  the C++ writes it".
- **L4. `nat>decimal msg+` three times** (`kexc.fs` `msg-u+` and `name-part+`, `print.fs` `nat+`). Put `msg-nat+ ( s nat -- s' )` in `kexc.fs`, with
  `: msg-u+ ( s u -- s' ) box msg-nat+ ;`, and drop `nat+`.
- **L5. What `state-sharecommon`'s comment leaves out** (`src/rt/externs.fs:29-32`): time. Lean's callers share a term so that later walks, which
  remember nodes by address, are short; without sharing such a walk can take longer. Nothing calls it today except `bv_decide`,
  which stops earlier here (it starts a process). Add "and the time of later walks" there and in RUNTIME.md.

## The questions

1. *Texts.* Compared with `library/print.cpp`, `kernel/level.cpp` 344-384, `util/name.cpp` 58-100 and `util/escaped.cpp` line by line, then by
   running 50 terms of my own (`a.lean`) on `elab` and on pinned Lean: every line equal. Among them: names with macro scopes as binder and as free
   variable, empty, anonymous and number-rooted names, a NUL, a quote, a line break and β in a name, literals with NUL first,
   non-ASCII and a 4-byte character, `Syntax` and `Int` in mdata, projections of projections with an index above 2^64, bound
   variables up to 1048574, `max 0 0`, nested `imax`, `have`, implicit arrows, lets whose value uses the name.
2. *Depth and size.* The C++ recurses over the expression without a stack check, and so does this. `App` nested in its argument:
   1,000 deep prints with Gforth's default stacks, 5,000 is THROW -5; 5,000 prints with the command's stacks. A shared term is written out in
   full by both, so 2^n text for n levels is Lean's behaviour too. The search for a binder's name remembers shared nodes, as the C++ does.
   `b1.lean` on `elab` and pinned Lean, equal lengths and hashes: 5,000 nested arguments, 5,000 arguments of one function, 300 `fun`s, 1,000
   arrows, 14 levels of a shared term with and without a binder (49,149 characters, 6 ms; Lean 1 ms), 200 taken names in turn
   (32 ms; Lean 1 ms).
3. *`state-sharecommon`.* The answer is Lean's own definition, `(a, s)`; `tc` is borrowed, `s` and `a` are consumed, as the C++ signature says. The state
   stays empty, so nothing is remembered from one call to the next; only addresses, memory and time can show it.
4. *Kernel messages.* `operator<<` on a name writes `«»` for an empty part also without escaping (`name.cpp`, `must_escape || sz == 0`). Right for all
   users of `msg-name+`; L2 is the one user that is no message.
5. *Counts on early exits.* No word leaves early with a counted object in hand. A THROW inside (memory, stack) leaves the text so far and
   the bodies behind, which BRIDGE.md accepts since the run ends; the walk records are freed (`finally`).

## Forth style

`forth-metrics.py --words 10`: `print.fs` 51 words, 62% of 1-2 lines, 37% of 3-5, none longer, no word without a stack comment, no line over 90; the
five files 362 words, none over 5 lines. Dispatch by tables, small named words, good comments. No new module-level state: the
four "globals" of `print.fs` are three `xt-table:`s written while loading and one import; `openings` and `closings` are fixed texts.
Remarks, not findings: `opened+` takes five items `( s e k n b )`, needed since the body it frees is the next `e`; `(binders+)` recurses where the
C++ loops, which costs nothing real, as each binder copies its body anyway.

## Reuse

Searched: `LIBRARY_WORDS.md` for quote, escape, text and name words; `src/` for `name-pre`, `root`, `first-part`, `nat>decimal msg+`, parenthesis helpers,
`msg-parts+`, `before-char`, `list-each`; `check-duplicates.py` (184 baseline groups, none new or grown) and `check-lib-callers.py` (all used).
Found: B1 and L4. `jw-escaped` is JSON's escaping, another rule. The printers of `src/present` and `src/front` write kernel terms of the stores to an
output, not Lean objects to a Lean String: nothing there to share. `name-replace` moved to `expr.fs` instead of a second import: good.

## Tests and planted faults

The writer's 13 faults run by me on a91a7ddb: all noticed, 12 for the reason given, `print-body-leaked` for another (M2). Of my 20, 10
noticed; 8 of the others are M2's leaks; the last two change only speed (the search without its memory or
its early end) and need no test. Missing: M1 and M2's cases, L1's long literal.

## Run and not run

Run: `tests/bridge/print.fs`, `report.fs`, `tests/rt/externs.fs` (exit 0; the three `INTERNAL PANIC: out of memory` lines of `print.fs` are its
sweep's); the 13 and my 20 faults; pinned Lean on each Lean file; `elab` on each (seeds of
`seed-format2`, gforth-fast): `a.lean`, `b1.lean` equal to Lean, status 0; `c6.lean` as in L1. With M1's and L1's fixes together `print.fs` and
`report.fs` exit 0; no tier was run on them.
Not run: the corpora, `make` targets, Gforth 0.7.3, `run-bridge.py`, `Stieltjes.lean`, `bv_decide`. Not looked at: the plan rows' claims on
`Kernel.check` and `Kernel.whnf`, and the regenerated `bridge.seed` and `bridge.expected` beyond running them.

## Answers (the writer, 2026-12-23, branch tr-survey-gaps)

- **B1** fixed: `name-root` beside `name-pre` in `expr.fs`; `first-part` is gone.
- **M1** fixed as proposed.
- **M2** fixed: `leaked-by` (`tests/bridge/leaks.fs`) counts blocks and object slots, free lists included: a slot taken from a free list
  and lost does not move the bump pointer, which the counter above reads. `print.fs` asks it of each kind of expression; `terms.fs`,
  `mvars.fs` and `maps.fs` use it too, so no plan row; no leak was found there. Eight leaks are planted, all caught.
- **L1** fixed as proposed, with a literal of 20,000 quotes. **L2** fixed: `msg-parts+` leaves an empty part as it is and `msg-name+`
  alone writes `«»`, with a test and a planted fault. **L3**, **L4** (`msg-nat+`) and **L5** fixed as proposed.
