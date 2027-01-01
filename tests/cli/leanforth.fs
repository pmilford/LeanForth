\ The command line's Forth side (src/cli/leanforth.fs, plan tasks
\ 3.4.1-3.4.3; src/cli/tally.fs, check-run.fs): the exit code of every
\ outcome and their order of severity, and NOT PROVED; every code reached
\ through the Forth interface on the pinned fixtures and the changed
\ copies of composition: 0 accepted (also an inductive type, a larger
\ theorem and 30 declarations of an export with every record kind, all
\ through the importer stage and the feed), 1 rejected, 2 unsupported (a
\ declaration; with --record a record refused while reading), 3 out of
\ fuel or room (an allocation refused while feeding, and inside a check),
\ 4 malformed (a declaration, a missing manifest, a file that is not an
\ export or does not open, a copy over its export, --json with --record),
\ 5 an internal fault (a THROW while staging, and one inside a check,
\ each injected at an allocation with tests/support/alloc-fail.fs; the
\ publisher made to throw mid-run), NOT PROVED (an axiom planted in an
\ accepted slot: Lean's 0 by default, 6 under --strict-axioms); the
\ declarations counted by verdict; the fuel each
\ check used (a budget of exactly that much accepts, one less is
\ exhausted); a second run the same as the first; the stage freed, the
\ names detached and every store's capacity given back after every check;
\ the run record (--record: its text holds the verdicts, a record that
\ cannot be saved is invalid, one that names its export is refused); the
\ reading of fuel amounts, at most 2^53 - 1; names shown as Lean shows
\ them, escaped, of any depth. tests/cli/test_leanforth.py runs the same
\ through bin/leanforth, with the text and JSON printed, and replays
\ records. print's codes, and a THROW at each of its store allocations.
\ Test-only; nothing here accepts a theorem outside the code under test.
include ../support/tester.fs
include ../support/checks.fs
include ../support/scratch.fs
include ../support/heap-watch.fs   \ a worker frees nothing it borrowed (lent-freed)
require ../support/alloc-fail.fs
\ The publisher's test-only fault hook, lf-env-before-final, to stop a run.
: lf-env-fault-hooks ( -- ) ;
\ The parallel scheduler's planted faults (kernel/env-schedule.fs).
: lf-sched-fault-hooks ( -- ) ;
require ../../src/load/cli.fs   \ the command line, LeanForth text included
require ../support/store-faults.fs
decimal

: composition ( -- c-addr u ) s" tests/reference/composition.ndjson" ;
: fixture ( -- c-addr u ) s" tests/reference/constant-fixture.ndjson" ;
: wrong ( -- c-addr u )
  s" tests/core/check-declaration-cases/composition-wrong-argument.ndjson" ;
: postulate ( -- c-addr u )
  s" tests/core/check-declaration-cases/composition-postulate.ndjson" ;
: with-literal ( -- c-addr u )
  s" tests/core/check-declaration-cases/composition-literal.ndjson" ;
: loose ( -- c-addr u ) s" tests/core/check-declaration-cases/composition-loose.ndjson" ;
\ A block whose check needs a recursor reduction not ported yet: unknown.
: undecided ( -- c-addr u )
  s" tests/core/check-block-cases/after.list-left-out-then-lookup-during-param-block.ndjson" ;
: kinds ( -- c-addr u ) s" tests/core/reexport/kinds.ndjson" ;
: inductive ( -- c-addr u ) s" tests/cli/inductive.ndjson" ;
: chain ( -- c-addr u ) s" tests/cli/chain.ndjson" ;
: tally ( k -- n ) cli-count-of @ ;

\ The outputs refused below for naming the export (RECORD, COPY) name a copy
\ of composition and its manifest in the scratch folder, never the fixture:
\ a planted fault that drops the refusal (cli-check-direct-unguarded) then
\ writes over that copy only, not over tests/reference/composition.ndjson,
\ which every later test reads (2026-11-20, a run of scripts/mutants.py).
s" leanforth-cli-victim.ndjson" scratch-file 2constant victim
s" leanforth-cli-victim.ndjson.manifest.json" scratch-file 2constant victim-manifest
s" leanforth-cli-no-such-copy.ndjson" scratch-file 2constant no-such-copy
: freed ( c-addr u -- ) drop free throw ;
\ The file named from-addr from-u copied to the one named to-addr to-u.
: copy-into ( from-addr from-u to-addr to-u -- )
  w/o create-file throw >r slurp-file 2dup r@ write-file throw freed r> close-file throw ;
composition victim copy-into
s" tests/reference/composition.ndjson.manifest.json" victim-manifest copy-into
\ Whether the copy still holds composition's bytes.
: victim-intact? ( -- flag )
  victim slurp-file composition slurp-file 2over 2over compare >r freed freed r> 0= ;

\ Before any input is fed: no declaration has a name (print's pr-newest),
\ and the step log finds no declaration to log (S2's coverage debt).
T{ lf-input-count s" Nat" pr-newest s" Nat" cli-step-find -> 0 false false }T
\ Each outcome's code; a value outside the vocabulary is a fault.
T{ outcome-ok outcome>code outcome-rejected outcome>code -> 0 1 }T
T{ outcome-unknown outcome>code outcome-unsupported outcome>code -> 2 2 }T
T{ outcome-exhausted outcome>code outcome-full outcome>code -> 3 3 }T
T{ outcome-invalid outcome>code 7 outcome>code -1 outcome>code -> 4 5 5 }T
\ A skipped declaration (plan task 5.2.7) keeps Lean's code 0, is counted
\ as skipped and named so; every outcome keeps its code.
T{ skipped verdict>code outcome-rejected verdict>code not-checked verdict>code -> 0 1 5 }T
cli-start
T{ skipped cli-tally outcome-rejected cli-tally skipped tally outcome-rejected tally -> 1 1 }T
T{ cli-worst @ skipped verdict-name s" skipped" compare -> 1 0 }T

\ Severity, as the documentation states it: 0 < 6 < 2 < 3 < 1 < 4 < 5. The
\ more severe of two codes is the same both ways round and is the later
\ of the two in that order.
create stated  0 , 6 , 2 , 3 , 1 , 4 , 5 ,
: stated-rank ( code -- n )
  7 0 do dup i cells stated + @ = if drop i unloop exit then loop drop 99 ;
\ (What is no code has no place in the table.)
T{ 0 exit-code? 7 exit-code? 8 exit-code? -1 exit-code? -> true true false false }T
: later? ( a b w -- flag ) stated-rank >r stated-rank swap stated-rank max r> = ;
: pair-ok? ( a b -- flag )
  2dup 2dup worse-code >r swap worse-code r@ = -rot r> later? and ;
: all-pairs? ( -- flag ) true 7 0 do 7 0 do i j pair-ok? and loop loop ;
T{ all-pairs? -> true }T

\ NOT PROVED: an accepted declaration with an axiom outside the allowlist
\ (bit 8; 7 holds the three listed ones), and only that; it is
\ counted apart and keeps Lean's code (0) by default; under
\ --strict-axioms it has code 6, which every other failure outranks.
T{ outcome-ok 0 not-proved? outcome-ok 8 not-proved? outcome-ok 7 not-proved? -> false true false }T
T{ outcome-rejected 8 not-proved? outcome-unknown 0 not-proved? -> false false }T
cli-start
T{ outcome-ok 8 cli-tally-proved outcome-ok 0 cli-tally-proved cli-not-proved @ cli-worst @
  -> 1 0 }T
T{ outcome-rejected 1 cli-tally-proved cli-not-proved @ cli-worst @ -> 1 0 }T
cli-start true cli-strict-axioms!
T{ outcome-ok 9 cli-tally-proved cli-not-proved @ cli-worst @ -> 1 6 }T
T{ outcome-unknown cli-tally cli-worst @ -> 2 }T
cli-start
T{ cli-strict-axioms? -> false }T
\ The summary's line of the accepted, from planted counts and axioms used
\ (review rvAX L4: the allowlisted ones named, then the NOT PROVED count);
\ where the host can capture output (Gforth 1.0).
[defined] >string-execute [if]
: accepted-line ( accepted not-proved bits -- c-addr u )
  cli-start cli-axioms-used ! cli-not-proved ! outcome-ok cli-count-of !
  ['] cli-accepted. >string-execute ;
: count-text ( -- c-addr u ) s" accepted: 3; axioms: " ;
: after-count ( c-addr u -- c-addr' u' ) count-text search drop count-text nip /string ;
: not-proved-text ( -- c-addr u ) s\" 2 NOT PROVED (they depend on an axiom)\n" ;
: listed-text ( -- c-addr u )
  s\" propext, Quot.sound (allowlisted); 2 NOT PROVED (they depend on an axiom)\n" ;
: choice-text ( -- c-addr u ) s\" Classical.choice (allowlisted); none NOT PROVED\n" ;
T{ 3 0 0 accepted-line drop count-text tuck compare -> 0 }T
T{ 3 0 0 accepted-line after-count s\" none\n" compare -> 0 }T
T{ 3 2 8 accepted-line after-count not-proved-text compare -> 0 }T
T{ 3 2 13 accepted-line after-count listed-text compare -> 0 }T
T{ 3 0 2 accepted-line after-count choice-text compare -> 0 }T
T{ 0 0 0 accepted-line nip -> 0 }T
[then]

\ Fuel amounts: decimal digits only, at most max-n.
T{ s" 0" cli-decimal s" 100000" cli-decimal -> 0 true 100000 true }T
T{ s" " cli-decimal s" -1" cli-decimal s" +1" cli-decimal s" 1x" cli-decimal
  -> false false false false }T
: max-text ( -- c-addr u ) max-n 0 <# #s #> ;
T{ max-text cli-decimal -> max-n true }T
T{ s" 99999999999999999999999999999999999999999" cli-decimal -> false }T
\ --fuel takes at most 2^53 - 1 (on a 64-bit host): exact in JSON.
: bits64? ( -- flag ) max-n 53 rshift 0<> ;
bits64? [if]
T{ cli-fuel-most 1+ 1 53 lshift = -> true }T
[then]

\ Names as present/name-text.fs shows them: Lean's Name.toString, with « »
\ always around a component that is not an identifier and escapes for
\ what the text rule bans, for » and for a backslash; names of any depth.
: shows ( c-addr u -- c-addr' u' ) 0 -rot lf-name-str drop nt-name drop ;
: num-shows ( n -- c-addr u ) 0 swap lf-name-num drop nt-name drop ;
T{ s" fixtureUse" shows s" fixtureUse" compare -> 0 }T
T{ s" with space" shows s" «with space»" compare -> 0 }T
T{ s" " shows s" «»" compare -> 0 }T
T{ s\" a\nb" shows s" «a\u{A}b»" compare -> 0 }T
T{ s\" a\rb\x1b[2K" shows s" «a\u{D}b\u{1B}[2K»" compare -> 0 }T
T{ s\" a\xe2\x80\xaeb" shows s" «a\u{202E}b»" compare -> 0 }T
T{ s\" a\\b" shows s" «a\\b»" compare -> 0 }T
\ A component holding »: between « and », the » escaped (Lean shows it
\ bare, so its spaces and colons would pass through).
T{ s\" fake: accepted\xc2\xbb" shows s" «fake: accepted\u{BB}»" compare -> 0 }T
T{ s\" \xce\xb1\xce\xb2\xce\xb3" shows s\" \xce\xb1\xce\xb2\xce\xb3" compare -> 0 }T
T{ s" x'" shows s" x'" compare s" 1x" shows s" «1x»" compare -> 0 0 }T
\ Not valid UTF-8, first or later: no identifier.
T{ s\" \xff" nt-ident? s\" a\xff" nt-ident? -> false false }T
\ Subscripts as Lean's isSubScriptAlnum: digits and letters, not signs.
T{ s\" x\xe2\x82\x81" shows s\" x\xe2\x82\x81" compare -> 0 }T      \ x₁
T{ s\" x\xe2\x82\x90" shows s\" x\xe2\x82\x90" compare -> 0 }T      \ xₐ
T{ s\" x\xe2\x82\x8a" shows s\" \xc2\xabx\xe2\x82\x8a\xc2\xbb" compare -> 0 }T  \ «x₊»
T{ 7 num-shows s" 7" compare 0 nt-name drop s" [anonymous]" compare -> 0 0 }T
\ Deeper than the term printer's 64 components: every component shown
\ (the name store made larger for it, then given back its default).
: deep ( n -- id ) 0 swap 0 ?do s" a" lf-name-str drop loop ;
: dots ( n -- u ) 2* 1- ;
lf-name-reset 200 lf-name-capacity! drop
T{ 100 deep nt-name -rot nip 100 dots = -> true true }T
lf-name-reset lf-name-default lf-name-capacity! drop
\ Names Lean shows without « » (macro scopes, an inaccessible name,
\ pseudo-syntax): each component that is not an identifier between « ».
: hygienic ( -- id ) 0 s" x" lf-name-str drop s" _@" lf-name-str drop s" _hyg" lf-name-str drop ;
T{ hygienic nt-name drop s" x.«_@»._hyg" compare -> 0 }T
T{ s\" fake: accepted\xe2\x9c\x9d" shows s\" \xc2\xabfake: accepted\xe2\x9c\x9d\xc2\xbb" compare
  -> 0 }T
T{ s" _" shows s" _" compare s" #x y" shows s" «#x y»" compare -> 0 0 }T
\ A report's name is Lean's Name.toString (review F3): a root component
\ that is a token of Init's syntax is bare (fun, Type), as Lean writes it;
\ only the term printer's nt-part puts it between « » (below). A
\ component holding a dot is between « ».
: foo-shows ( c-addr u -- c-addr' u' ) 0 s" Foo" lf-name-str drop -rot lf-name-str drop
  nt-name drop ;
T{ s" fun" shows s" fun" compare s" fun" foo-shows s" Foo.fun" compare -> 0 0 }T
T{ s" Type" shows s" Type" compare s" funny" shows s" funny" compare -> 0 0 }T
T{ s" a.b" foo-shows s" Foo.«a.b»" compare -> 0 }T
\ A step log whose writing failed ends at its last whole line (review
\ N14): nothing after the failure is written, and the file is cut back.
s" leanforth-cli-steps-cut.tmp" scratch-file 2constant steps-file
: steps-text ( -- c-addr u )
  steps-file r/o open-file throw >r pad 64 r@ read-file throw pad swap r> close-file throw ;
: steps-try ( outcome -- c-addr u )
  steps-file w/o create-file throw cli-state run-steps-fid ! 0 0 cli-state run-steps-whole 2!
  false cli-state run-steps-bad ! s" {a}" cli-steps-put s\" \n" cli-steps-put s" {b" cli-steps-put
  cli-steps-fail s\" }\n" cli-steps-put cli-steps-cut drop cli-steps-fid close-file throw
  steps-text steps-file delete-file throw ;
T{ outcome-full steps-try s\" {a}\n" compare cli-state run-steps-uncut @ -> 0 false }T
T{ outcome-ok steps-try s\" {a}\n{b" compare -> 0 }T
\ A line end at the end of a longer write marks it too, one inside it not
\ (review N3: the sink need not write the line feed alone).
T{ s\" {a}\n" cli-line-end? s\" {a}\n{b" cli-line-end? 0 0 cli-line-end? -> true false false }T
\ When the cut itself fails (/dev/full: the flush finds no room, the
\ resize is refused), that is recorded, and the error says the file may
\ end inside a line.
: full-cut ( -- uncut? )
  false cli-state run-steps-uncut ! s" /dev/full" w/o open-file throw cli-state run-steps-fid !
  false cli-state run-steps-bad ! s\" {a}\n{b" cli-steps-put cli-steps-fail
  outcome-full cli-steps-cut drop cli-steps-fid close-file drop cli-state run-steps-uncut @ ;
T{ full-cut -> true }T
false cli-state run-steps-bad !  false cli-state run-steps-uncut !
\ A log the writer or the file refused is full whatever the writer said
\ (S2's coverage debt); a write the file refuses (one opened for reading)
\ fails the log, and nothing more is written; a file whose position
\ cannot be read (a pipe) leaves the cut unplaced: uncut.
T{ true cli-state run-steps-bad ! outcome-ok cli-steps-bad false cli-state run-steps-bad !
   -> outcome-full }T
: ro-put ( -- bad? )
  steps-file w/o create-file throw close-file throw steps-file r/o open-file throw
  cli-state run-steps-fid ! false cli-state run-steps-bad ! s\" {a}\n" cli-steps-put
  cli-steps-fid close-file drop steps-file delete-file throw cli-state run-steps-bad @ ;
T{ ro-put -> true }T
false cli-state run-steps-bad !
[defined] open-pipe [if]
: pipe-put ( -- uncut? )
  false cli-state run-steps-uncut ! s" cat > /dev/null" w/o open-pipe throw
  cli-state run-steps-fid ! false cli-state run-steps-bad ! s\" {a}\n" cli-steps-put
  cli-steps-fid close-pipe 2drop cli-state run-steps-uncut @ ;
T{ pipe-put -> true }T
[then]
false cli-state run-steps-bad !  false cli-state run-steps-uncut !
\ A name's last component as the printer asks for it (nt-part), as Lean's
\ formatter writes it (review PB1): «fun» as the root, but Foo.fun.
: root ( c-addr u -- id ) 0 -rot lf-name-str drop ;
: under-foo ( c-addr u -- id ) s" Foo" root -rot lf-name-str drop ;
T{ s" fun" under-foo nt-part drop s" fun" compare s" fun" root nt-part drop s" «fun»" compare
  -> 0 0 }T
T{ s" Type" root nt-part drop s" «Type»" compare s" funny" root nt-part drop s" funny" compare
  -> 0 0 }T
T{ s" x" root nt-part -rot s" x" compare s" a.b" under-foo nt-part drop s" «a.b»" compare
  -> true 0 0 }T
\ An export's file name: the same escapes, no « ».
T{ s\" a b\x01\xff" nt-text drop s" a b\u{1}\x{FF}" compare -> 0 }T
\ nt-text writes a block of its own (review F1): a name's text given to it
\ is read, not rewritten while read, and stays as it was; its own result
\ given back to it is refused, never read while it is rewritten.
: part-then-text ( -- c-addr u ) s" a.b" under-foo nt-part drop 2dup nt-text drop 2drop ;
T{ part-then-text s" «a.b»" compare -> 0 }T
T{ s" a.b" under-foo nt-part drop nt-text drop s" «a.b\u{BB}" compare -> 0 }T
T{ s" x\y" nt-text drop nt-text nip nip -> false }T
T{ s" x\y" nt-text drop 2drop s" x\y" nt-text -rot s" x\\y" compare -> true 0 }T

\ The codes of the check, with the declarations counted by verdict.
cli-options
T{ composition cli-check outcome-ok tally -> 0 1 }T
T{ fixture cli-check outcome-ok tally -> 0 3 }T
\ An inductive type (a block of 4), a theorem and a definition by its
\ recursor: Lean's verdicts, all accepted, none unsupported.
T{ inductive cli-check outcome-ok tally outcome-unsupported tally -> 0 6 0 }T
T{ chain cli-check outcome-ok tally -> 0 1 }T      \ larger than --record holds
T{ wrong cli-check -> 4 }T                          \ no manifest beside it
T{ s" tests/cli/no-such.ndjson" cli-check -> 4 }T
T{ s" tests/cli/leanforth.fs" cli-check -> 4 }T
cli-no-manifest
T{ wrong cli-check outcome-rejected tally outcome-ok tally -> 1 1 0 }T
\ An axiom (plan task 5.3.1): accepted as Lean accepts it, NOT PROVED.
T{ postulate cli-check outcome-ok tally cli-not-proved @ -> 0 1 1 }T
\ A proof that is a string literal, typed String, which the file does not
\ declare: rejected, as pinned Lean's kernel rejects it (plan task 5.2.3).
T{ with-literal cli-check outcome-rejected tally -> 1 1 }T
\ Every record kind (tests/core/reexport/kinds.lean): 94 accepted, among
\ them inductive blocks, Nat and List (plan task 5.2.1b), projections
\ (plan task 5.2.2), literals (plan task 5.2.3), axioms, opaque
\ declarations and quotients (plan tasks 5.3.1, 4.2.6, 5.2.4), the nested
\ Tree with Tree.rec_1 (plan task 5.2.5b) and what uses them, with Lean's
\ lazy delta reduction (plan task 4.2.2d); the unsafe definition risky
\ skipped (plan task 5.2.7); the rest unsupported (plan phases 4, 5).
T{ kinds cli-check outcome-ok tally skipped tally outcome-unknown tally
  outcome-unsupported tally -> 2 94 1 0 11 }T
T{ loose cli-check outcome-invalid tally -> 4 1 }T
T{ s" tests/cli/leanforth.fs" cli-check -> 4 }T
0 cli-fuel!
T{ fixture cli-check outcome-exhausted tally -> 3 3 }T
cli-options

\ Fuel used: composition's one check used u; with a budget of exactly u
\ it is accepted, with u - 1 it runs out.
composition cli-check drop ck-fuel-total drop constant used#
T{ used# 0> used# cli-default-fuel < -> true true }T
used# cli-fuel!
T{ composition cli-check ck-fuel-total -> 0 used# 0 }T
used# 1- cli-fuel!
T{ composition cli-check -> 3 }T
cli-options

\ After every check: no stage, the names detached, every capacity back.
: capacities? ( -- flag )
  lf-term-capacity lf-term-default = lf-input-capacity lf-input-default = and
  lf-level-capacity lf-level-default = and lf-cref-capacity lf-cref-default = and
  lf-name-capacity lf-name-default = and ;
: released? ( -- flag )
  ck-stage stage-state @ 0= lf-name-viewed? 0= and capacities? and ck-restored ok? and ;
T{ chain cli-check released? -> 0 true }T
T{ kinds cli-check released? -> 4 true }T            \ no manifest beside it
T{ s" tests/cli/no-such.ndjson" cli-check released? -> 4 true }T
cli-no-manifest
T{ s" README.md" cli-check released? kinds cli-check released? -> 4 true 2 true }T
cli-options

\ A second run in the same process gives the same verdicts and fuel.
: run-facts ( c-addr u -- code ok# fuel )
  cli-check outcome-ok tally ck-fuel-total drop ;
\ (415 since an inductive block's walks meet each shared node once and
\ B3 compares by Lean's ==, agent NS; 514 since a check is given only the earlier nodes and levels it has
\ reached, ADR 0014 Amendment 7; 508 since an argument put into a Pi
\ body without loose bound variables
\ is not closed first, agent PF; 518 since universe substitution skips
\ terms without a universe parameter, 546 since == is Lean's at every pair, plan step S4; 581 since levels
\ and references are hash-consed and equal constants and Sorts are one
\ node, plan step S4, so the audits and == meet fewer distinct nodes; 607
\ since the audits check each node once per check and read V1
\ and U2 from data words, plan step S6 (c) (590 without step S6's other
\ parts); 996 since inference keys a type by the term closed with its
\ scope, as Lean keys it by the opened term, and the substitutions are
\ Lean's replace, plan task 6.5.5; 979 since the audits check each shared
\ node once and a constant without
\ universe arguments has its stored type, agent EX; 1039 with Lean's
\ caches and cached node data, plan task 4.2.7; 1184
\ since the block check uses Lean's whnf, plan task 5.2.1b; 1187 since
\ conversion is Lean's is_def_eq, plan task 4.2.2b; 1520 before; 412 until
\ universe levels are put into a term in one walk, ADR 0033 A.)
T{ inductive run-facts inductive run-facts -> 0 6 395 0 6 395 }T
cli-no-manifest
kinds run-facts constant kinds-fuel drop drop
T{ kinds run-facts -> 2 94 kinds-fuel }T
cli-options

\ --record keeps the small path: an inductive type is refused while
\ reading; --json and --resources do not go with it.
s" /dev/null" cli-record!
T{ inductive cli-check chain cli-check -> 2 3 }T
cli-json
T{ composition cli-check -> 4 }T
cli-options s" /dev/null" cli-record! cli-resources
T{ composition cli-check -> 4 }T
cli-options

\ The counter and the re-exporter: their codes, without writing a file.
T{ composition cli-count kinds cli-count -> 0 4 }T
T{ cli-no-manifest kinds cli-count cli-options -> 0 }T
T{ victim victim cli-reexport victim-intact? -> 4 true }T
T{ s" tests/cli/no-such.ndjson" no-such-copy cli-reexport -> 4 }T
T{ composition s" tests/cli/no-such-folder/copy.ndjson" cli-reexport -> 4 }T
T{ cli-version cli-capabilities cli-help -> 0 0 0 }T
\ check --olean runs only in bin/leanforth's entry for it (src/load/olean.fs).
T{ cli-olean-run -> 4 }T

\ A LeanForth text with --jobs N (plan 8.2.1c's notes): the note that it is
\ checked one declaration at a time for N above 1, none for 0 (no --jobs)
\ or 1; capabilities names the text; the stack unchanged (Gforth 1.0,
\ which captures output).
[defined] >string-execute [if]
: jobs-note ( n -- c-addr u ) cli-jobs! ['] cli-text-jobs-note >string-execute ;
: note-text ( -- c-addr u )
  s\" note: --jobs does not apply to LeanForth text yet; checking one declaration at a time\n" ;
: names? ( c-addr u -- flag )   \ capabilities does
  2>r ['] capabilities-command >string-execute rot drop 2r> search nip nip ;
T{ 0 jobs-note nip 1 jobs-note nip -> 0 0 }T
T{ 2 jobs-note note-text compare 64 jobs-note note-text compare -> 0 0 }T
T{ s" FILE.lf: a LeanForth text" names? s" check --old-text FILE.lf" names? -> true true }T

\ How the checker ran (code-mode.fs): check's note when an entry that makes machine code
\ ran, or --machine-code asked for it; a line of the resources, a member of the JSON.
: printed-as ( mode xt -- c-addr u )   \ what xt prints in a process of that mode
  code-mode @ {: xt before :}  code-mode !  xt >string-execute  before code-mode ! ;
: says? ( c-addr1 u1 c-addr2 u2 -- flag ) search nip nip ;
: way-json ( -- ) ['] type cj-writer jw-start cj-object cj-way cj-end-object cj-writer jw-end drop ;
cli-options
T{ threaded-code ' cli-way-note printed-as nip -> 0 }T
T{ machine-code ' cli-way-note printed-as s" note: the checker ran as " says? -> true }T
T{ other-gforth ' cli-way-note printed-as s" note: machine code not used: this Gforth" says? -> true }T
\ check --olean says it too, before its run (here the one that names the entry for it).
: olean-asked ( -- )
  cli-options s" Init" cli-state opt-olean 2!  s" d" cli-state opt-lean-path 2!
  check-command drop ;
T{ machine-code ' olean-asked printed-as s" note: the checker ran as " says? -> true }T
cli-options
T{ threaded-code ' cli-coded. printed-as nip  threaded-code ' way-json printed-as s" {}" compare -> 0 0 }T
T{ machine-code ' cli-coded. printed-as s\"   checker: machine code\n" compare
   machine-code ' way-json printed-as s\" {\"machineCode\":true,\"machineCodeWords\":0,\"machineCodeWordsNoRoom\":0}" compare -> 0 0 }T
0 0 cli-machine-option
T{ threaded-code ' cli-way-note printed-as s" note: machine code not used: " says? -> true }T
T{ true why-forth s" machine code not used: it is for an export, on gforth-fast and x86-64" compare
   false why-forth s" machine code not used: the checker runs as Forth" compare -> 0 0 }T
\ The mistakes: with --save-snapshot, with --record, and both switches.
: snapped ( -- c-addr u ) s" out" cli-save!  [: cli-snap-misuse drop ;] >string-execute ;
T{ snapped s" --save-snapshot runs without machine code" says? -> true }T
0 0 cli-save!
: recorded ( -- c-addr u ) s" out" cli-record!  [: cli-snap-misuse drop ;] >string-execute ;
T{ recorded s" --record runs without machine code" says? -> true }T
0 0 cli-record!
: mistake? ( c-addr u -- flag )   \ found by cli-engines, and forgotten again
  0 cli-state arg-mistake !  cli-engines  cli-state arg-mistake @ count compare 0=
  0 cli-state arg-mistake ! ;
T{ cli-engines cli-mistake? -> false }T
0 0 cli-no-machine-option
T{ s" --machine-code and --no-machine-code together" mistake? -> true }T
cli-options  0 0 cli-fast-option  0 0 cli-checked-option
T{ s" --fast and --checked together" mistake? -> true }T
[then]
cli-options
\ The workers a run has (owner, 2026-11-23): --jobs N as given, else for
\ check (a command that takes --jobs) 4 for an export or a snapshot
\ (ck-jobs! cuts it to the cores) and one for a LeanForth text, whose
\ input no worker can share; one for any other command (print). The
\ in-process cli-check runs below set no options, so they run serial.
: workers-for ( jobs c-addr u set -- n )
  cli-state arg-set ! 0 cli-file! cli-jobs! cli-workers cli-options ;
: checks ( jobs c-addr u -- n ) check-set workers-for ;
T{ 0 s" a.ndjson" checks 0 s" a.lf" checks 0 s" lf" checks -> 4 1 4 }T
T{ 2 s" a.lf" checks 1 s" a.ndjson" checks 7 s" x" checks -> 2 1 7 }T
T{ 0 s" a.ndjson" print-set workers-for 0 s" a.ndjson" 0 workers-for -> 1 1 }T
T{ 3 s" a.ndjson" 0 workers-for cli-jobs-default -> 3 4 }T

\ The run record (--record): written after the run (here to /dev/null; the
\ text stays in rr-text), with every declaration's verdict, the read and
\ the run, and the code unchanged; one that cannot be saved is reported
\ and the code is invalid's; one that names the export is refused before
\ anything is read or written.
: holds? ( c-addr u -- flag ) rr-text 2swap search nip nip ;
cli-options s" /dev/null" cli-record!
T{ fixture cli-check -> 0 }T
T{ s\" {\"index\":2,\"name\":\"fixtureUse\",\"verdict\":\"accepted\"" holds? -> true }T
T{ s\" \"check\":{\"read\":\"ok\",\"run\":\"ok\"" holds? -> true }T
cli-no-manifest
T{ wrong cli-check -> 1 }T
T{ s\" \"name\":\"composition\",\"verdict\":\"rejected\"" holds? -> true }T
cli-options s" tests/cli/no-such-folder/run.json" cli-record!
T{ composition cli-check outcome-ok tally -> 4 1 }T
cli-options victim cli-record!
T{ victim cli-check outcome-ok tally victim-intact? -> 4 0 true }T
cli-options

\ Only a check with --record reads the export for the record (rr-start: its
\ digest, metadata and manifest). Without it the export is read once, by
\ the importer stage: the record's facts stay as cleared, and no file is
\ kept, so no record can be written from that run.
: hashed-bytes ( -- ud ) run-record rr-before facts-bytes 2@ ;
: unhashed ( -- ) run-record rr-before /rr-facts erase ;
unhashed
T{ fixture cli-check -> 0 }T
T{ hashed-bytes rr-started? run-record rr-exporter rr-note? -> 0 0 false false }T
T{ rr-write -> outcome-invalid }T
unhashed s" /dev/null" cli-record!
T{ fixture cli-check hashed-bytes d0= rr-started? -> 0 false true }T
cli-options

\ print: the code of each kind of declaration printed (0 an outline; a
\ declaration not accepted its outcome's code; a name no declaration has
\ 4), one declaration by name, every step, and the log options left off.
cli-options
T{ composition cli-print fixture cli-print -> 0 0 }T
T{ s" fixtureUse" cli-name! fixture cli-print -> 0 }T
T{ s" noSuch" cli-name! fixture cli-print -> 4 }T
cli-options cli-detail
T{ composition cli-print -> 0 }T
\ --lf with an option that shapes outlines (--detail) is a mistake: 4.
true cli-state opt-lf !
T{ composition cli-print -> 4 }T
cli-options
\ wrong has no manifest beside it; irrelevance's theorem is accepted
\ (proof irrelevance, plan task 4.2.5).
T{ wrong cli-print s" tests/cli/irrelevance.ndjson" cli-print -> 4 0 }T
cli-no-manifest
T{ wrong cli-print postulate cli-print loose cli-print -> 1 0 4 }T
T{ undecided cli-print -> 2 }T
cli-options 0 cli-fuel!
T{ fixture cli-print -> 3 }T
cli-options
T{ s" tests/cli/no-such.ndjson" cli-print -> 4 }T
T{ lf-log-options lf-logopt-level @ -> 0 }T

\ A declaration's name as text, and finding it.
T{ fixture true rr-read-once s" fixturePoly" pr-find -> outcome-ok 1 true }T
T{ s" fixture" pr-find s" fixtureUse" pr-find -> false 2 true }T
\ pr-newest seeks from the last (the step log's finder): the same answers.
T{ s" fixturePoly" pr-newest s" fixture" pr-newest s" fixtureUse" pr-newest
   -> 1 true false 2 true }T

\ Internal faults, each in a context of its own (a THROW in a check
\ spends its context for good). Staging and feeding composition in a new
\ context and making the run's environment make n allocations of the
\ stores (the stage's own blocks are not counted): a THROW at the first is
\ one while feeding; at n + 1, one in the check. Either way the stage is
\ freed and the names detached.
: fed-env ( -- env ) cli-default-fuel lf-check-budget lf-env-pool-start lf-env-new drop ;
: fed-allocations ( -- n )
  context-new throw dup >r context-use cli-default-fuel ck-start 0 af-arm
  composition true ck-load drop fed-env af-seen@ af-off swap lf-env-free drop ck-release
  context-main context-use r> context-free throw ;
fed-allocations constant fed#
: in-context ( k -- code spent? released? )
  context-new throw dup >r context-use af-arm-throw composition cli-check af-off
  lf-env-spent? ck-stage stage-state @ 0= lf-name-viewed? 0= and
  context-main context-use r> context-free throw ;
T{ fed# 0> -> true }T
T{ 1 in-context -> 5 false true }T
T{ fed# 1+ in-context -> 5 true true }T

\ Allocations refused (full) rather than thrown: at the first, the feed
\ fails, full, before any fact or environment is made; at n + 1, the
\ check has no room: its declaration ends full, a resource limit (3),
\ and the run is whole. Either way everything is given back.
: refused ( k -- code phase made? facts? full# released? )
  context-new throw dup >r context-use af-arm composition cli-check af-off
  ck-phase-failed ck-made? ck-facts-made? outcome-full tally released?
  context-main context-use r> context-free throw ;
T{ 1 refused -> 3 ck-feeding false false 0 true }T
T{ fed# 1+ refused -> 3 -1 true true 1 true }T

\ A LeanForth text whose records do not reach the stage (review L4): with
\ the export writer's line limit lowered, the text runs but the writer
\ refuses its records (full): the text is not checked, the code is 3, said
\ of the text (cli-records-error), and everything is given back.
: identity-text ( -- c-addr u ) s" tests/author/01-identity.lf" ;
: refused-text ( -- code refused? failed? phase released? )
  20 lrw-w jw-limit ! identity-text cli-check max-n lrw-w jw-limit !
  lfc-refused? lfc-failed? ck-phase-failed released? ;
T{ refused-text -> 3 true false ck-staging true }T
T{ identity-text cli-check lfc-refused? released? -> 0 false true }T
\ A text that stopped leaves no flag for the next run of the session
\ (review N3): a snapshot that does not open is said as such (4), not as
\ the earlier text's error (3, a line too long).
: after-stopped ( -- code code' failed? )
  cli-options s" tests/author/17-long-line.lf" cli-check s" tests/cli/no-such.lfsnap"
  cli-snapshot! identity-text cli-check cli-options lfc-failed? ;
T{ after-stopped -> 3 4 false }T
\ A THROW while a text's records are made (review N5): the stores are
\ emptied and given back their room and term sharing, then it passes on.
: throws ( c-addr u -- outcome ) 2drop lf-term-sharing? 0= lf-term-sharing! 77 throw ;
: thrown-text ( -- code room? sharing? )
  lf-term-sharing? identity-text ['] throws ['] lfc-making catch >r 2drop drop r>
  capacities? rot lf-term-sharing? = ;
T{ thrown-text -> 77 true true }T
[defined] >string-execute [if]
: refused-message ( -- code flag )
  20 lrw-w jw-limit ! identity-text ['] cli-check >string-execute
  max-n lrw-w jw-limit !
  s" error: full: the records written for the LeanForth text were refused" search nip nip ;
T{ refused-message -> 3 true }T
[then]
\ A Forth fault inside a text's run is LeanForth's (review F5 of
\ 2026-11-18): any THROW but a resource one is error 41, an internal
\ fault, exit 5 (cli-author-outcome. names it, outcome>code maps it); a
\ heap refusal (-59) is error 300, full, exit 3. The two words exist only
\ here, among the LeanForth words the texts tests/cli/forth-*.lf call.
get-current lf-words set-current
: forth-fault ( -- ) -21 throw ;
: forth-room ( -- ) -59 throw ;
set-current
: fault-text ( -- c-addr u ) s" tests/cli/forth-fault.lf" ;
: room-text ( -- c-addr u ) s" tests/cli/forth-room.lf" ;
T{ fault-text cli-check lf-author-code room-text cli-check lf-author-code -> 5 41 3 300 }T
[defined] >string-execute [if]
: said ( c-addr u xt -- code flag )
  >r ['] cli-check >string-execute r> execute search nip nip ;
: fault-said ( -- c-addr u )
  s" error: internal fault: the LeanForth text was not checked: error 41 at line:col 5:1" ;
: room-said ( -- c-addr u ) s" error: full: the LeanForth text was not checked: error 300" ;
T{ fault-text ' fault-said said room-text ' room-said said -> 5 true 3 true }T
[then]
cli-options

\ What only a LeanForth text takes, beside an export: a misuse (4), and the message names
\ the option that was given, the first of them where there are two. Alone it reads the text.
: old-asked ( -- ) cli-options 0 0 cli-old-text-option ;
: fuel-asked ( -- ) cli-options true cli-state opt-elab-fuel-given ! ;
T{ old-asked composition cli-check  fuel-asked composition cli-check  old-asked identity-text cli-check
   cli-options composition cli-check -> 4 4 0 0 }T
[defined] >string-execute [if]
: old-said ( -- c-addr u ) s" --old-text goes only with a LeanForth text (FILE.lf)" ;
: fuel-said ( -- c-addr u ) s" --elab-fuel goes only with a LeanForth text (FILE.lf)" ;
T{ old-asked composition ' old-said said  fuel-asked composition ' fuel-said said
   fuel-asked 0 0 cli-old-text-option composition ' old-said said -> 4 true 4 true 4 true }T
[then]
cli-options

\ A text's report and run (cli/leanforth-text.fs): elaboration data that
\ is refused (exit 4; the text not checked), a text of only #check lines
\ (nothing for the kernel, exit 0), --elab-fuel given, a step log that
\ cannot be written (exit 3, the verdicts printed first), and a text
\ checked against a snapshot (its declarations taken from it).
: s1-library ( -- ) s" tests/front/s1-slice.ndjson" cli-state opt-env 2! ;
: elab-refused ( -- code failed? )
  cli-options s1-library s" tests/reference/composition.ndjson" cli-state opt-elab 2!
  identity-text cli-check lfc-elab-failed? ;
: checks-only ( -- code )
  cli-options s1-library s" tests/front/s1-slice.elab.ndjson" cli-state opt-elab 2!
  s" tests/front/s1-check.lf" cli-check ;
: elab-fuel-given ( -- code fuel )
  cli-options 5000 cli-state opt-elab-fuel ! true cli-state opt-elab-fuel-given !
  identity-text cli-check lf-elab-fuel ;
: steps-unwritable ( -- code )
  cli-options s" /nonexistent-leanforth-folder/x.steps" cli-state opt-steps 2!
  identity-text cli-check ;
s" leanforth-cli-text-test.lfsnap" scratch-file 2constant text-snap
: snapshot-text ( -- code code' )
  cli-options text-snap cli-save! composition cli-check
  cli-options text-snap cli-snapshot! identity-text cli-check ;
T{ elab-refused -> 4 true }T
\ --simp-hide: a file naming a declaration the data lacks stops the run
\ (exit 4, the text not checked); without --elab-data it is a misuse,
\ and with no value it sets nothing (both at the end, after parse-quiet).
: hide-refused ( -- code failed? )
  cli-options s1-library s" tests/front/s1-slice.elab.ndjson" cli-state opt-elab 2!
  s" tests/front/tactics/simp-5/hide-unknown.txt" cli-state opt-simp-hide 2!
  identity-text cli-check lfc-hide-failed? ;
T{ hide-refused -> 4 true }T
\ The set a run read (And.left, before the name it lacks) is emptied by
\ the next run without --simp-hide (review of batches 1d-1e, L2).
: hide-then-none ( -- code n code' n' )
  cli-options s1-library s" tests/front/s1-slice.elab.ndjson" cli-state opt-elab 2!
  s" tests/cli/hide-s1.txt" cli-state opt-simp-hide 2! identity-text cli-check
  lf-simp-hidden# checks-only lf-simp-hidden# ;
T{ hide-then-none -> 4 1 0 0 }T
T{ checks-only elab-fuel-given steps-unwritable -> 0 0 5000 3 }T
T{ snapshot-text -> 0 0 }T
\ An export over that snapshot, and one that is not there.
: over-snapshot ( c-addr u -- code )
  cli-options text-snap cli-snapshot!  1 cli-files !  cli-check ;
T{ s" tests/reference/inductive/axioms.ndjson" over-snapshot  s" no-such.ndjson" over-snapshot -> 0 4 }T
[defined] >string-execute [if]
: refused-said ( -- c-addr u ) s" the elaboration data was refused at line 1 (error 5)" ;
T{ ' elab-refused >string-execute refused-said search nip nip -> 4 true true }T
T{ ' checks-only >string-execute s" nothing checked by the kernel" search nip nip -> 0 true }T
T{ ' steps-unwritable >string-execute s" step log could not be written" search nip nip -> 3 true }T
[then]
cli-options

\ A run that stops in the publisher: a THROW before declaration 1's slot
\ is final. The run is invalid (that slot is open), the code a fault's;
\ declaration 0 stays accepted, 1 is invalid and 2 was never checked.
: throw-at-1 ( -- ) lf-env-limit 1 = if 4242 throw then ;
: run-tallies ( -- code run ok# invalid# unchecked# )
  fixture cli-check ck-outcome outcome-ok tally outcome-invalid tally not-checked tally ;
: stopped ( -- code run ok# invalid# unchecked# )
  context-new throw >r r@ context-use cli-options run-tallies
  context-main context-use r> context-free throw ;
' throw-at-1 is lf-env-before-final
T{ stopped -> 5 outcome-invalid 1 1 1 }T
\ A text with an axiom of its own, which alone gives 6, keeps that fault's 5.
s" leanforth-cli-own-axiom.lf" scratch-file 2constant own-axiom
:noname ( -- ) own-axiom w/o create-file throw >r
  s\" kernel-form\naxiom cheat\n  Prop\nend cheat\ndef d\n  Prop\n:=\n  cheat\nend d\n"
  r@ write-file throw r> close-file throw ; execute
: text-code ( -- code not-proved# )
  context-new throw >r r@ context-use cli-options own-axiom cli-check cli-not-proved @
  context-main context-use r> context-free throw ;
T{ text-code -> 5 1 }T
' lf-env-no-fault is lf-env-before-final
T{ text-code -> 6 2 }T
\ A run that loses its environment after the first check judges nothing and tells nothing of
\ a library.
: lost-id ( -- ) lf-env-limit 1 = if 0 ck-state ck-env-id ! then ;
' lost-id is lf-env-before-final
[defined] >string-execute [if]
T{ ' text-code >string-execute s" in the library" search nip nip -> 5 0 false }T
[then]
' lf-env-no-fault is lf-env-before-final
\ Every more severe code of a text stays when the text's own axioms are counted.
: outranked? ( -- flag ) true 6 1 do i exit-not-proved worse-code i = and loop ;
T{ outranked? -> true }T

\ NOT PROVED from a slot: composition checked as check --record checks
\ it, then its accepted slot given the unlisted axiom bit before the
\ verdicts are read (no axiom slot names it): counted, and said in its
\ line and the summary, and an internal fault (5), since the names are not
\ those of the bits. (Lean's 0 with a note, and 6: the axiom checks below.)
: planted-run ( strict? -- )
  cli-options composition 0 cli-file! cli-start cli-strict-axioms!
  cli-recorded-ops cli-state run-ops ! cli-settings cli-record-start drop cli-import drop
  rr-check 8 0 lf-env lf-env-slot lf-slot-axioms ! ;
: planted ( strict? -- code not-proved# )
  planted-run cli-results rr-release cli-worst @ cli-not-proved @ ;
T{ false planted true planted -> 5 1 5 1 }T
[defined] >string-execute [if]
: planted-text ( strict? -- c-addr u )
  planted-run ['] cli-results >string-execute rr-release ;
: says? ( c-addr u c-addr2 u2 -- c-addr u flag ) 2over 2swap search nip nip ;
: planted-line ( -- c-addr u )
  s" NOT PROVED: depends on an axiom (internal fault: the names are not what its check" ;
: noted? ( c-addr u -- c-addr u flag )
  s" note: NOT PROVED declarations keep Lean's exit status; --strict-axioms" says? ;
: planted-says ( strict? -- line? summary? note? )
  planted-text planted-line says? >r s" axioms: 1 NOT PROVED" says? >r noted? nip nip
  r> r> swap rot ;
T{ false planted-says true planted-says -> true true true true true false }T
\ The declaration's axioms in the JSON report: no name, and the exit status the fault's.
: planted-json ( -- c-addr u )
  false planted-run  ['] type cj-writer jw-start
  [: cj-object 0 cj-axioms cj-status cj-end-object ;] >string-execute rr-release ;
T{ planted-json s\" {\"axiomBits\":8,\"notProved\":true,\"notProvedBy\":[],\"exitStatus\":5}" compare
   -> 0 }T
\ With no room for the list of names (review of 2026-12-22, L2) the line says so and the
\ status is 3, never 0 with an axiom unnamed: a check of an axiom, as text and as JSON,
\ with each allocation of the whole run refused in turn. named counts the reports that name
\ it, unnamed those that say it is not, wrong those of status 0 without the name.
variable named   variable unnamed   variable wrong#
: axiom-check ( json? -- code ) cli-options cli-no-manifest if cli-json then postulate cli-check ;
: refused-check ( json? k -- code c-addr u more? )   \ more?: the refusal was reached
  context-new throw dup >r context-use  heap-refusals ! ['] axiom-check >string-execute
  heap-refusals @ 0= 0 heap-refusals !  context-main context-use r> context-free throw ;
: name-text ( json? -- c-addr u )
  if s\" \"notProvedBy\":[\"composition\"]" else s" NOT PROVED: depends on composition" then ;
: unnamed-text ( json? -- c-addr u ) if s\" \"notProvedBy\":[]" else
  s" NOT PROVED: depends on an axiom (there was no room to list the names)" then ;
: report-seen ( json? code c-addr u -- ) {: json? code a u :}
  a u json? name-text says? nip nip {: name? :}  name? if 1 named +! then
  code 0= name? 0= and if 1 wrong# +! then
  a u json? unnamed-text says? nip nip if 1 unnamed +!  code exit-limit <> if 1 wrong# +! then then ;
: refusals-seen ( json? -- named? unnamed? wrong )
  {: json? :}  0 named ! 0 unnamed ! 0 wrong# !
  0 begin 1+ dup >r json? r> refused-check {: more? :} json? -rot 2>r swap 2r> report-seen
  more? 0= until drop  named @ 0> unnamed @ 0> wrong# @ ;
T{ false refusals-seen true refusals-seen -> true true 0 true true 0 }T
[then]
cli-options
\ Of the outcomes of asking for the axioms only a full store is a resource limit; axioms that
\ are not those of the bits (planted-run's, whose slot names none) are not given at all.
T{ outcome-full full-or-fault outcome-invalid full-or-fault -> exit-limit exit-fault }T
: unlike ( -- outcome code )   \ (an axiom given would leave its number here)
  false planted-run 0 ['] noop cli-each-axiom cli-worst @ rr-release ;
T{ unlike -> outcome-invalid exit-fault }T

\ "Accepted" is the kernel's test for every report (tally.fs
\ decl-accepted?; reviews N1, PB2): an ok outcome on a slot that is not
\ final is not accepted, reads invalid, and has no axioms (0).
: unfinal-run ( -- ) false planted-run 0 lf-env lf-env-slot lf-slot-state 0 swap ! ;
: unfinal ( -- raw-ok? accepted? outcome bits )
  unfinal-run 0 lf-env lf-env-slot lf-slot-outcome@ ok? 0 decl-accepted? 0 decl-outcome
  0 decl-axioms rr-release ;
T{ unfinal -> true false outcome-invalid 0 }T
T{ false planted-run 0 decl-accepted? 0 decl-outcome 0 decl-axioms rr-release
  -> true outcome-ok 8 }T
\ An accepted declaration whose axioms cannot be read is an internal fault,
\ never a report with axioms unknown (review F2). decl-axioms reads them
\ under decl-accepted?'s own test, so no run reaches that; its refusal,
\ decl-unread, is run here for an accepted declaration and for one not
\ accepted (0, no axioms), and the command line's THROW handler turns the
\ fault into code 5.
: unread-caught ( -- ior ) false planted-run 0 ['] decl-unread catch nip rr-release ;
T{ unread-caught -> axioms-unread }T
T{ unfinal-run 0 decl-unread rr-release -> 0 }T
[defined] >string-execute [if]
\ So with check --json, when a declaration cannot be read any more after its verdict (the
\ input, the environment's pool or its serial broken): it is no "invalid" one without a
\ diagnostic, and the run does not end with status 0.
: pool-flip ( -- ) lf-env lf-env-pool seal-flip ;
: serial-flip ( -- ) lf-env-serial dup @ invert swap ! ;
: detail-json ( -- ) ['] type cj-writer jw-start cj-object 0 cj-detail ;
: detail-broken ( xt -- code )   \ xt breaks, and mends when run again
  >r false planted-run  r@ execute
  [: ['] detail-json catch throw ;] ['] >string-execute catch ?dup if nip else 2drop 0 then
  r> execute rr-release ;
T{ ' term-seal-flip detail-broken  ' pool-flip detail-broken  ' serial-flip detail-broken  ' noop detail-broken
   -> axioms-unread axioms-unread axioms-unread 0 }T
T{ axioms-unread ' cli-thrown >string-execute
  s\" internal fault: a Forth exception (THROW -4135)\n" compare -> 5 0 }T
[then]
cli-start

\ print reads with the checker's input: n allocations stage composition
\ there, fewer than print makes in all.
: staging-allocations ( -- n )
  context-new throw dup >r context-use 0 af-arm composition cin-read drop af-seen@ af-off
  context-main context-use r> context-free throw ;
staging-allocations constant staged#

\ print with a THROW at each of its store allocations in turn (staging,
\ the names' read, a check, the printer's scratch), each in a context of
\ its own: always the code 5, the log switched off again, and no checked
\ environment left current (C2 of the review of 2026-11-03).
: fresh ( -- context ) context-new throw dup context-use cli-options ;
: back ( context -- ) context-main context-use context-free throw ;
: print-allocations ( -- n )
  fresh 0 af-arm composition cli-print drop af-seen@ af-off swap back ;
print-allocations constant printed#
: print-fault ( k -- code level env )
  fresh >r af-arm-throw composition cli-print af-off lf-log-options lf-logopt-level @
  lf-env r> back ;
: print-bad? ( k -- flag ) print-fault 0<> swap 0<> or swap 5 <> or ;
: print-faults ( -- n ) 0 printed# 1+ 1 ?do i print-bad? if 1+ then loop ;
T{ printed# staged# > print-faults -> true 0 }T

\ Parallel checking (check --jobs; kernel/env-schedule.fs, plan task
\ 7.3.1): with 3 workers every fact of the run is the serial run's --
\ each declaration's published outcome and kept step (outcome, diagnostic,
\ step, fuel) up to where the run stopped, the steps begun, the run's
\ outcome and whether it stopped -- on composition, the kinds export and
\ nested blocks (107 declarations); also when a check throws (the run
\ stops at that declaration, as the serial run does, and the worker is
\ replaced). Planted faults are caught: with every declaration ready at
\ once, the readiness test refuses those whose slots are not final
\ (G-P5); with that test skipped too, the checks that began too early
\ find a slot not final and are run again; handed over anyway, the facts
\ differ from the serial run's, and so do they when a check's facts are
\ kept in the order checks ended instead of file order.
variable facts
: mix ( x -- ) facts @ swap fnv-step facts ! ;
: fact-step ( d -- )
  dup lf-env-outcome mix ck-kept dup kept-outcome @ mix dup kept-code @ mix
  dup kept-first @ mix dup kept-second @ mix dup kept-site @ mix dup kept-step @ mix
  cks-fuel @ mix ;
: sched-facts ( -- h )
  2166136261 facts ! ck-verdicts? if ck-steps-begun 0 ?do i fact-step loop then
  ck-steps-begun mix ck-outcome mix ck-faulted? mix lf-input-count mix
  ck-fuel-total mix mix ck-fuel-unknowns mix facts @ ;
variable throw-at  -1 throw-at !
: throwing-check ( -- ) lf-env-limit throw-at @ = if -77 throw then lf-check-declaration ;
\ The wall clock's source for run-by's runs, or 0: the host's.
variable run-clock  0 run-clock !
: clock-set ( -- ) run-clock @ ?dup if ck-clock-word! ck-clock-start then ;
: run-by ( c-addr u jobs xt -- )
  >r >r 20000000 ck-start clock-set r> ck-jobs! r> ck-check-word!
  false ck-load ok? if ck-check then ;
: run-with ( c-addr u jobs -- ) ['] throwing-check run-by ;
: sched-counts ( -- unready reruns renewed ) lf-sched-unready lf-sched-reruns lf-sched-renewed ;
: facts-of ( c-addr u jobs -- h unready reruns renewed )
  fresh >r run-with sched-facts sched-counts ck-release r> back ;
: same? ( c-addr u -- flag )
  2dup 1 facts-of 2drop drop >r 3 facts-of 2drop drop r> = ;
: nested ( -- c-addr u ) s" tests/cli/nested.ndjson" ;
\ The parts of the driving context's input a worker reads in place
\ (check-run.fs's ck-parts): the view's node array (two blocks), field and
\ binder tables and leaves, the declarations, their name index and
\ inductive data, the references, their level pairs and their table; per part its header
\ cells, the block's and the count's.
lf-lib-private order+
: htab-cells ( htab -- a c ) dup htab-block swap htab-entries ;
: slab-cells ( slab -- a c ) dup slab-block swap slab-used ;
: store-cells ( store -- a c ) dup store-block swap store-count ;
: nodes-cells ( -- a c ) lf-term-view lf-tview-nodes sparse-index slab-cells ;
: pages-cells ( -- a c ) lf-term-view lf-tview-nodes sparse-pages slab-cells ;
order-
: fields-cells ( -- a c ) lf-term-view lf-tview-fields htab-cells ;
: binders-cells ( -- a c ) lf-term-view lf-tview-binders htab-cells ;
: leaves-cells ( -- a c ) lf-term-view lf-tview-leaves slab-cells ;
: decls-cells ( -- a c ) lf-inputs store-cells ;
: names-cells ( -- a c ) lf-input-names slab-cells ;
: more-cells ( -- a c ) lf-input-more slab-cells ;
: refs-cells ( -- a c ) lf-crefs store-cells ;
: pairs-cells ( -- a c ) lf-cref-pool slab-cells ;
: table-cells ( -- a c ) lf-cref-table htab-cells ;
create part-cells ' nodes-cells , ' pages-cells , ' fields-cells , ' binders-cells ,
  ' leaves-cells , ' decls-cells , ' names-cells , ' more-cells , ' refs-cells ,
  ' pairs-cells , ' table-cells ,
\ Freeing a worker frees none of those blocks (shared input, ADR 0016
\ S8): while a worker is made and freed no FREE meets one of them
\ (tests/support/heap-watch.fs). This runs before any run with workers,
\ so that a worker's teardown that frees what it borrowed (planted faults
\ sh-input-teardown-frees, sh-view-teardown-frees) fails here, by this
\ assertion: in a parallel run the second FREE of such a block is glibc's
\ double-free abort inside a worker task, after which the process only
\ waits, with no CPU used, until the fault runner's 120 s timeout.
: part-block ( k -- addr ) cells part-cells + @ execute drop @ ;
: lent-watched ( -- ) heap-unwatch 11 0 do i part-block heap-watch-block loop ;
variable lent-home
: lent-freed ( -- n )
  fresh lent-home ! 20000000 ck-start nested false ck-load drop lent-watched
  ck-worker-new throw context-free throw heap-watched-frees @ heap-unwatch ;
T{ lent-freed -> 0 }T
ck-release lent-home @ back
T{ composition same? kinds same? nested same? -> true true true }T
\ Nothing refused by readiness, nothing run again: the readiness sets hold.
T{ nested 3 facts-of drop rot drop -> 0 0 }T
\ The plan's readiness edges, a count for reports (lf-sched-edges): the
\ nested export's later declarations wait on earlier ones (COV2).
: edges-of ( c-addr u jobs -- n ) fresh >r run-with lf-sched-edges ck-release r> back ;
T{ nested 3 edges-of 0> -> true }T
\ The names a declaration's inductive data gives the plan (lf-sch-data;
\ review reuse-out M2): a type's all list and constructors, a recursor's
\ all list and each rule's constructor, the last of each included. In a
\ block these are the block's own members, whose own names the plan takes
\ as well and whose slots no readiness set holds (none lies below the
\ block), so the data's names are read alone: a fresh stamp, the names
\ and the walk's stack emptied. RvNest.A and RvNest.B are mutual; A's
\ constructors a0 a1, A.rec's rules a0 a1; B.rec's one rule b0, whose
\ constructor no other part of B.rec's data names (A.rec's later rules'
\ right-hand sides, lambdas over the minor premises' types, name every
\ constructor, so only a recursor of one rule shows a rule left out).
: sch-name ( c-addr u -- name ) lf-stmt-intern 0= throw ;
: sch-names ( -- addr n ) 0 lf-sched lf-sch-names slab-at lf-sched lf-sch-names slab-count ;
: data-names ( c-addr u -- outcome )
  sch-name lf-input-newest lf-input-decl lf-sched lf-sch-stamp lf-sch-count+
  lf-sched lf-sch-names lf-sch-empty lf-sched lf-sch-stack lf-sch-empty lf-sch-data ;
: named? ( c-addr u -- flag ) sch-name sch-names cells-has? ;
: type-names ( -- outcome a1? b? ) s" RvNest.A" data-names s" RvNest.A.a1" named? s" RvNest.B" named? ;
: rec-names ( -- outcome b0? b? ) s" RvNest.B.rec" data-names s" RvNest.B.b0" named? s" RvNest.B" named? ;
: last-names ( -- outcome a1? b? outcome b0? b? )
  fresh >r nested 3 run-with type-names rec-names ck-release r> back ;
T{ last-names -> outcome-ok true true outcome-ok true true }T
nested 1 facts-of 2drop drop constant serial-nested
40 throw-at !
nested 1 facts-of 2drop drop constant serial-thrown
T{ nested 3 facts-of nip nip swap serial-thrown = -> 1 true }T
T{ serial-thrown serial-nested <> -> true }T
-1 throw-at !
\ A THROW in the last declaration's check (review finding 6): wide60's
\ declarations are checked one by one, so its last check is its last
\ declaration's, at the highest lf-env-limit a serial run meets. With
\ workers the run stops there as the serial run does (ck-faulted?, by
\ check-run.fs's ck-jobs-stopped?: the scheduler's stop below the input's
\ count, though every declaration was stepped), with the serial run's facts.
: wide60 ( -- c-addr u ) s" tests/cli/jobs/wide60.ndjson" ;
variable last-limit  0 last-limit !
: limit-seeing ( -- ) lf-env-limit last-limit @ max last-limit ! lf-check-declaration ;
: last-check ( -- n ) fresh >r wide60 1 ['] limit-seeing run-by ck-release r> back last-limit @ ;
: thrown-last ( jobs -- stopped? h ) fresh >r wide60 rot run-with ck-faulted? sched-facts
  ck-release r> back ;
last-check throw-at !
1 thrown-last nip constant serial-last
T{ 1 thrown-last -> true serial-last }T
T{ 3 thrown-last -> true serial-last }T
-1 throw-at !
lf-fault-hasty lf-sched-faults !
T{ nested 3 facts-of 2drop 0> swap serial-nested = -> true true }T
\ Those the readiness test refused wait on the later heap until the
\ frontier passes them, and none is forced out (review reuse-out-2 rc3 M1:
\ one put on the ready heap instead is dropped there as no longer queued,
\ and only the stuck frontier hands it out, counted as forced).
: forced-of ( c-addr u jobs -- n ) fresh >r run-with lf-sched-forced ck-release r> back ;
T{ nested 3 forced-of -> 0 }T
lf-fault-hasty lf-fault-trusting or lf-sched-faults !
T{ nested 3 facts-of drop nip 0> swap serial-nested = -> true true }T
lf-fault-hasty lf-fault-trusting or lf-fault-careless or lf-sched-faults !
T{ nested 3 facts-of drop 2drop serial-nested = -> false }T
lf-fault-unordered lf-sched-faults !
T{ nested 3 facts-of drop 2drop serial-nested = -> false }T
0 lf-sched-faults !
T{ depth lf-context @ context-main = -> 0 true }T

\ A check's fuel does not depend on the checks its context ran before
\ (each starts with empty caches and memos; the level scope memo lasts
\ one check, kernel/level-compare.fs): in the serial run of the nested
\ export, each declaration it checks is first checked twice more in a
\ fresh worker, unpublished, and the three use the same fuel.
variable fuel-misses
: worker-fuel ( d -- n )
  dup lf-env-begin drop lf-check-declaration lf-env-cand lf-cand-outcome @ swap ck-used
  lf-input-rollback drop ;
: twice-fuel ( d w -- n1 n2 ) context-use dup worker-fuel swap worker-fuel ;
variable fuel-home
: fuel-back ( -- ) fuel-home @ context-use ;
: fuel-step ( d w -- )
  over lf-env-published? if drop ck-next drop exit then
  over swap twice-fuel fuel-back rot dup ck-next drop ck-fuel-of
  tuck <> -rot <> or if 1 fuel-misses +! then ;
: fuel-checks ( -- )
  20000000 ck-start nested false ck-load drop ck-facts drop ck-env drop
  ck-worker-new throw lf-input-count 0 ?do i over fuel-step loop
  fuel-back context-free drop ck-release ;
: fuel-run ( -- ) 0 fuel-misses ! fresh dup fuel-home ! fuel-checks back ;
T{ fuel-run fuel-misses @ -> 0 }T
\ The main context here has run checks before, so its stores' identities
\ and generations moved on and a new worker's input has another
\ fingerprint: --jobs 3 then makes no worker and checks one declaration
\ at a time, with the facts of a serial run in the same context.
: stale-facts ( jobs -- h ) nested rot run-with sched-facts ck-release ;
: stale-jobs ( -- h1 h3 workers )
  1 stale-facts nested 3 run-with sched-facts ck-jobs-run? lf-sched-workers or ck-release ;
T{ stale-jobs -rot = swap -> true 0 }T

\ Shared input (ADR 0016 S8; import/feed.fs's lf-feed-shared): every
\ worker reads the driving context's input in place, its fingerprint
\ equal to it (else no worker is made), and a parallel run leaves that
\ input as loading left it: a digest of the fingerprint's parts but the
\ names (the driving context may intern a name the checker looks up, in
\ a scratch tier of its own that no worker reads) and of the blocks the
\ workers read (the view's leaf and binder tables, the declarations'
\ name index and inductive data, the references' table) is the same
\ after the run as before it. horizon.ndjson copies a
\ projection over an mdata expression before the first input projection
\ of its structure and field: a worker remakes it as the feed made it,
\ over a leaf of its own, not that later input leaf (core/terms.fs's
\ lf-term-horizon!), or its fingerprint differs; kinds has an mdata too.
get-order lf-lib-private swap 1+ set-order
: htab-mix ( h htab -- h' ) dup htab-block @ swap htab-slots u32s bytes-mix ;
previous
: slab-mix ( h slab -- h' ) 0 over slab-at swap slab-bytes bytes-mix ;
: units-mix ( h addr n -- h' ) 4 * bytes-mix ;
: view-mix ( h -- h' )
  lf-term-view >r r@ lf-tview-nodes sparse-index-part units-mix
  r@ lf-tview-nodes sparse-pages-part units-mix r@ lf-tview-fields htab-mix
  r@ lf-tview-binders htab-mix r> lf-tview-leaves slab-mix ;
: stores-mix ( h -- h' )
  lf-input-stores# 0 ?do i lf-input-marked lf-fp-store loop lf-fp-pool lf-fp-more ;
: input-digest ( -- h )
  2166136261 stores-mix view-mix lf-input-names slab-mix lf-input-more slab-mix
  lf-cref-table htab-mix ;
: shared-run ( c-addr u -- same? workers )
  fresh >r 20000000 ck-start 3 ck-jobs! ['] throwing-check ck-check-word!
  false ck-load drop input-digest >r ck-check input-digest r> =
  lf-sched-workers ck-release r> back ;
: horizon ( -- c-addr u ) s" tests/cli/jobs/horizon.ndjson" ;
T{ nested shared-run -> true 3 }T
T{ kinds shared-run -> true 3 }T
T{ horizon shared-run -> true 3 }T
\ A worker finds an input reference in the source's table
\ (constant-references.fs's lf-cref-under-find), as the driving context
\ finds it in its own: made again from its fields in a worker, each of
\ nested's input references gives its own number and identity back, and
\ the worker's own store gains no record. Outside a check every reference
\ counts as reached; the shadow path's ungated find would give the same
\ number and identity, but only after making a shadow record, so the
\ store's count is what shows a find that skipped the source's table.
create ref-pairs 64 cells allot
: ref-copy ( addr count -- addr' count )
  dup 32 > abort" ref-copy: too many levels" tuck ref-pairs swap 2* cells move
  ref-pairs swap ;
: ref-fields ( n -- name generation addr count )
  dup lf-cref-current 2dup lf-cref-levels 0= throw ref-copy 2swap lf-cref-read 0= throw
  drop 2swap ;
: refound? ( n -- flag ) dup ref-fields lf-cref-new 0= throw rot dup lf-cref-current d= ;
: refound-misses ( -- n ) 0 lf-cref-base 0 ?do i refound? 0= - loop ;
: refound-all ( -- read? misses grown )
  lf-cref-base 0> lf-cref-count @ >r refound-misses lf-cref-count @ r> - ;
: refound-in ( w -- read? misses grown w ) dup context-use >r refound-all fuel-back r> ;
: worker-refound ( -- read? misses grown )
  fresh dup fuel-home ! >r 20000000 ck-start nested false ck-load drop
  ck-worker-new throw refound-in context-free throw ck-release r> back ;
T{ worker-refound -> true 0 0 }T
\ A pass that makes references in the driving context after the workers
\ began to read them (as the import pass of a run against a snapshot may)
\ can move their blocks: a reference of every name, given back, grows the
\ table. The workers are then made again before the run
\ (cli/check-run.fs's ck-relent), whose facts are the serial run's.
create moved-mark /store-mark allot
: name-refs ( -- )
  lf-name-numbers 1 ?do i lf-name-generation @ 0 0 lf-cref-new if 2drop then loop ;
: moved-refs ( -- )
  moved-mark lf-crefs store-mark drop name-refs moved-mark lf-cref-rollback drop ;
: moved-run ( -- h workers remade )
  fresh >r 20000000 ck-start 3 ck-jobs! ['] throwing-check ck-check-word!
  nested false ck-load drop moved-refs ck-check sched-facts lf-sched-workers ck-remades
  ck-release r> back ;
T{ moved-run -> serial-nested 3 1 }T
\ A stress run: the nested export, many small interleaved checks, at 8
\ workers five times, each time the serial run's facts, and the driving
\ context's borrowed input (input-digest above) the same after the run as
\ before it (M2 of the re-entrancy audit of 2026-11-18).
: stress-one ( -- same? )
  fresh >r 20000000 ck-start 8 ck-jobs! ['] throwing-check ck-check-word!
  nested false ck-load drop input-digest >r ck-check
  sched-facts serial-nested = input-digest r> = and ck-release r> back ;
: stress ( -- n ) 0 5 0 ?do stress-one - loop ;
T{ stress -> 5 }T
\ A move during the run (M1 of the audit): the driving context's input
\ changed while workers read it, planted from the line word, which the
\ driving task runs at a tick -- the references' count raised by one, as
\ a reference made there would (the workers read copies of the store's
\ header, so the planted change reaches none of them). The parallel run
\ is stopped as a fault at the next hand-out or tick (check-run.fs's
\ ck-shift?): no line written beyond the slots final then, its verdicts
\ read only below them, every later fact unkept, the run not ok, and the
\ report names the cause. A serial run, with no worker, checks nothing of
\ the kind. The count is put back after the run (moved-back), so that the
\ facts are read from the input as it was fed (a count raised also makes
\ the environment no longer the input's: no verdict could be read).
variable move-at  10 move-at !
variable moves  0 moves !
: move-here? ( d -- flag ) move-at @ dup 0< if drop lf-input-count 1- then = ;
: moving-line ( d -- flag ) move-here? if 1 lf-cref-count +! 1 moves +! then true ;
: moved-back ( -- ) moves @ negate lf-cref-count +! 0 moves ! ;
: shifted-at ( -- n ) ck-state ck-shifted-at @ ;
: unkept? ( -- flag )
  true lf-input-count ck-steps-begun ?do i ck-kept kept-outcome @ outcome-invalid = and loop ;
: capped? ( -- flag )
  ck-steps-begun shifted-at = ck-done shifted-at > 0= and move-at @ shifted-at < and ;
: moved-facts ( -- shifted? faulted? capped? unkept? stopped? ok? )
  ck-shifted? ck-faulted? capped? unkept? lf-sched-stop lf-input-count < ck-outcome ok? ;
: moving-run ( jobs -- context )
  fresh >r 20000000 ck-start ck-jobs! ['] throwing-check ck-check-word!
  ['] moving-line ck-lines! nested false ck-load drop ck-check moved-back r> ;
: moved-during ( jobs -- shifted? faulted? capped? unkept? stopped? ok? reason? )
  moving-run >r moved-facts cli-reason cli-moved-reason compare 0= ck-release r> back ;
T{ 3 moved-during -> true true true true true false true }T
T{ 8 moved-during -> true true true true true false true }T
\ Once it moved, any answer of the decision on readiness (made in the
\ driving task, which a carry run's taking could move) is a stop.
: guarded-after ( -- n n' ) 3 moving-run >r 0 ck-guarded 1 ck-guarded ck-release r> back ;
T{ guarded-after -> 3 3 }T
\ Moved at the last line (move-at -1), given at the last tick: no
\ declaration is handed out after it, and the tick's own check finds it.
: last-moved ( -- shifted? faulted? stopped? ok? )
  -1 move-at ! 3 moving-run >r ck-shifted? ck-faulted? ck-stopped? ck-outcome ok?
  ck-release r> back 10 move-at ! ;
T{ last-moved -> true true true false }T
\ After a move: the report says the run stopped (ck-stopped?, which the
\ text and the JSON report's "stopped" read) and no snapshot is written.
: never-file ( -- c-addr u ) s" tests/cli/moved-never.lfsn" ;
: absent? ( c-addr u -- flag ) r/o open-file if drop true else close-file drop false then ;
: stop-json ( -- ) ['] type cj-writer jw-start cj-object cj-stopped cj-end-object
  cj-writer jw-end drop ;
[defined] >string-execute [if]
: stop-said? ( -- flag ) ['] stop-json >string-execute s" true" search nip nip ;
[else]
: stop-said? ( -- flag ) true ;
[then]
: moved-reports ( -- stopped? json? saved never? )
  3 moving-run >r ck-stopped? stop-said? never-file s" {}" ck-snapshot-save
  never-file absent? ck-release r> back ;
T{ moved-reports -> true true outcome-invalid true }T
\ Every part the workers read is watched, both its block and its count
\ (check-run.fs's ck-parts): each of the driving context's header cells
\ (part-cells, above), moved by one cell and back, is found moved, then
\ not (no worker reads the driving context's headers: they hold copies).
: bumped? ( addr -- seen? ) 1 cells over +! ck-moved? swap -1 cells swap +! ck-moved? 0= and ;
: part-seen? ( k -- flag ) cells part-cells + @ execute bumped? swap bumped? and ;
: parts-seen ( -- n ) 0 11 0 do i part-seen? - loop ;
: watched ( -- parts unmoved? seen )
  fresh >r 20000000 ck-start 3 ck-jobs! nested false ck-load drop
  ck-parts# ck-moved? 0= parts-seen ck-release r> back ;
T{ watched -> 11 true 11 }T
\ ck-final: n unless the input moved, then at most the slots final at the
\ last comparison that found no change.
: final-unit ( -- n1 n2 n3 )
  20000000 ck-start 9 ck-final true ck-state ck-shifted ! 5 ck-state ck-shifted-at !
  9 ck-final 3 ck-final ck-release ;
T{ final-unit -> 9 5 3 }T
\ A tick after the move gives out lines only below the cut (ck-final), not
\ up to the slots final now: here the cut lowered to 2 and the lines given
\ out taken back to none.
: tick-cut ( -- n )
  3 moving-run >r 1000 move-at ! 0 ck-state ck-cursor ! 2 ck-state ck-shifted-at !
  ck-tick ck-done ck-release r> back 10 move-at ! ;
T{ tick-cut -> 2 }T
\ The decision on readiness (ck-pre-word!, here a word that moves the
\ input as a carry run's taking could): its answer becomes a stop, the run
\ faulted, cut at the slots final at the last clean comparison; one that
\ moves nothing keeps its answer and records the slots final then.
: still-pre ( d -- n ) drop 2 ;
: moving-pre ( d -- n ) drop 1 lf-cref-count +! 0 ;
: pre-facts ( -- n clean? n' shifted? faulted? at )
  ['] still-pre ck-pre-word! 5 ck-pre-guarded ck-state ck-clean-at @ lf-sched-final =
  ['] moving-pre ck-pre-word! 5 ck-pre-guarded ck-shifted? ck-faulted?
  shifted-at ck-state ck-clean-at @ = -1 lf-cref-count +! ;
\ ck-shifted! cuts at the last clean comparison's slots, not at those
\ final when the change was found.
: cut-at ( -- n ) 3 ck-state ck-clean-at ! ck-shifted! shifted-at ;
: pre-guarded ( -- n clean? n' shifted? faulted? at cut )
  fresh >r 20000000 ck-start 3 ck-jobs! nested false ck-load drop pre-facts cut-at
  ck-release r> back ;
T{ pre-guarded -> 2 true 3 true true true 3 }T
\ A clean comparison keeps lf-sched-final, which a stop lowers below the
\ frontier (a check that threw at declaration 40).
: clean-after-throw ( -- below? clean? )
  40 throw-at ! fresh >r nested 3 run-with lf-sched-final lf-sched-reached <
  ck-lent! ck-shift? 0= ck-state ck-clean-at @ lf-sched-final = and
  ck-release r> back -1 throw-at ! ;
T{ clean-after-throw -> true true }T
: serial-moved ( -- shifted? )
  fresh >r 20000000 ck-start ['] moving-line ck-lines! nested false ck-load drop
  ck-check moved-back ck-shifted? ck-release r> back ;
T{ serial-moved -> false }T

\ FX10 (review rvS7): the worker count is cut to the cores and the pool's
\ queue (a count above 1024 refused the first job and left "not checked"
\ declarations; a huge one copied the input per worker); a pool that
\ cannot start leaves the whole run to the serial one, naming the cause;
\ a run whose workers are all lost ends, broken, as the serial run stops;
\ a duplicate met by unfolding is checked at the declaration's own slot.
: wide ( -- c-addr u ) s" tests/cli/jobs/wide60.ndjson" ;
: dupl ( -- c-addr u ) s" tests/cli/jobs/dupl80.ndjson" ;
: clamped ( n -- n' ) 20000000 ck-start ck-jobs! ck-jobs ck-release ;
T{ 3 clamped -> 3 }T
T{ 1100 clamped ck-jobs-most = -> true }T
T{ 1100 clamped 1025 < -> true }T
T{ 9223372036854775807 clamped ck-jobs-most = -> true }T
T{ ck-jobs-most task-cores <= -> true }T
\ The serial run's facts, at a count above the queue, and a huge one.
wide 1 facts-of 2drop drop constant serial-wide
dupl 1 facts-of 2drop drop constant serial-dupl
T{ wide 1100 facts-of 2drop drop serial-wide = -> true }T
T{ wide 9223372036854775807 facts-of 2drop drop serial-wide = -> true }T
\ A duplicate met by unfolding (def D twice; the theorems mention only C),
\ at several worker counts, three times each.
: dupl-same ( jobs -- flag ) dupl rot facts-of 2drop drop serial-dupl = ;
T{ 2 dupl-same 4 dupl-same and 7 dupl-same and -> true }T
T{ 2 dupl-same 4 dupl-same and 7 dupl-same and -> true }T
T{ 3 dupl-same 10 dupl-same and -> true }T
\ A pool that cannot start (worker stacks below the contexts' need): the
\ serial run's facts, no workers in the report, the pool's refusal named.
lf-lib-private order+   \ the layout record is private to lib/context.fs
: need-cell ( -- addr ) context-layout layout-data-need ;
order-
: refused-run ( jobs -- h why run? )
  fresh >r need-cell @ >r 1000000000 need-cell !
  wide rot run-with sched-facts ck-why ck-jobs-run? ck-release
  r> need-cell ! r> back ;
T{ 3 refused-run -> serial-wide task-stacks-small false }T
T{ 10 refused-run -> serial-wide task-stacks-small false }T
\ A system that refuses worker threads, as near its process limit
\ (lib/task.fs's spawn-limit!): refusing all, the pool's refusal named and
\ the run serial; refusing some, the run on the workers made, the number
\ made and refused kept for the report; the serial run's facts each time.
: limited-run ( jobs limit -- h why run? made lacked )
  spawn-limit! fresh >r wide rot run-with sched-facts ck-why ck-jobs-run? ck-made
  ck-lacked ck-release -1 spawn-limit! r> back ;
: asked ( jobs -- n ) task-cores min ;
T{ 3 0 limited-run -> serial-wide task-no-worker false 0 0 }T
T{ 3 1 limited-run -> serial-wide 0 true 1 3 asked 1- }T
T{ 10 2 limited-run -> serial-wide 0 true 2 10 asked 2 - }T
T{ 3 -1 limited-run -> serial-wide 0 true 3 asked 0 }T
\ The report's workers line, and the line of the tasks the system refused
\ (Gforth 1.0, which captures output).
[defined] >string-execute [if]
\ With --jobs 2 the line says so; with no --jobs, the default.
: jobs-report ( limit jobs -- c-addr u )
  swap spawn-limit! fresh >r cli-jobs! wide 2 run-with ['] cli-jobs. >string-execute
  ck-release -1 spawn-limit! r> back ;
: limited-report ( limit -- c-addr u ) 2 jobs-report ;
: workers-line ( -- c-addr u ) s"   workers: 2 (--jobs), on " ;
: default-line ( -- c-addr u ) s"   workers: 2 (the default), on " ;
: lacked-line ( -- c-addr u )
  s\" cores\n    worker tasks started: 1 (the system refused 1 more)\n    checks handed out" ;
: holds? ( c-addr u c-addr' u' -- flag ) search nip nip ;
T{ 1 limited-report 2dup workers-line holds? -rot lacked-line holds? -> true true }T
T{ -1 limited-report 2dup workers-line holds? -rot s" worker tasks" holds? -> true false }T
T{ -1 0 jobs-report 2dup default-line holds? -rot workers-line holds? -> true false }T
\ With fewer cores than asked (review finding 12): --jobs 1100 is cut to the
\ cores, and the line says what was asked; a run cut to one worker (here
\ ck-jobs! 1 after the run, as on a host of one core) says so too, where
\ it once printed nothing; a serial run asked for one says nothing; a pool
\ that cannot start says so; one core and more said in the line's words.
: cut-report ( after -- c-addr u )
  fresh >r 1100 cli-jobs! wide 1100 run-with ?dup if ck-jobs! then ['] cli-jobs.
  >string-execute ck-release r> back ;
: serial-report ( -- c-addr u )
  fresh >r 1 cli-jobs! wide 1 run-with ['] cli-jobs. >string-execute ck-release r> back ;
T{ 0 cut-report s"  (--jobs 1100, " holds? -> true }T
T{ 1 cut-report s\"   workers: 1 (--jobs 1100, " holds? -> true }T
T{ serial-report nip -> 0 }T
T{ 0 2 jobs-report s" workers: not used: the thread pool could not start" holds? -> true }T
T{ 1 ' cli-cores-said. >string-execute s" 1 core" compare -> 0 }T
T{ 2 ' cli-cores-said. >string-execute s" 2 cores" compare -> 0 }T
[then]
\ A run with workers, timed (--resources; the JSON report's measured
\ "workers"): each worker's busy and waiting time together are the jobs'
\ run's, and so are the driving task's; the total is the workers' sum; the
\ checks, the plan and the driving task's waits took some time; the plan
\ and the run lie within the check phase.
\ A run one at a time times no jobs' run and reports none.
: spent-ok? ( k -- flag ) dup ck-waiting rot lf-sched-busy d+ ck-run-wall d= ;
: all-spent-ok? ( -- flag ) true lf-sched-workers 0 ?do i spent-ok? and loop ;
: busy-summed? ( -- flag ) 0 0 lf-sched-workers 0 ?do i lf-sched-busy d+ loop ck-busy-all d= ;
: driver-ok? ( -- flag ) ck-driver-busy ck-driver-waiting d+ ck-run-wall d= ;
: within-check? ( -- flag )
  ck-checking ck-phase-wall ck-plan-clock clock-wall 2@ ck-run-wall d+ d< 0= ;
: waits-sum? ( -- flag )
  ck-waiting-all ck-busy-all d+ ck-run-wall lf-sched-workers 1 m*/ d= ;
: some? ( d -- flag ) d0= 0= ;
: spent-facts ( -- workers busy? each? summed? driver? within? waits? timed? )
  lf-sched-workers ck-busy-all some? all-spent-ok? busy-summed? driver-ok? within-check?
  waits-sum? ck-plan-clock clock-wall 2@ some? ck-driver-waiting some? and ;
: timed-run ( jobs -- workers busy? each? summed? driver? within? waits? timed? )
  fresh >r nested rot run-with spent-facts ck-release r> back ;
T{ 3 timed-run -> 3 asked true true true true true true true }T
T{ 1 timed-run 2drop 2drop 2drop nip -> 0 }T
\ Busy and waiting measured, not only added up (review finding 4): each
\ check of the fixture's sleeps 20 ms first, counted per worker (slept-by,
\ a cell each, found by its context; 7 for none). With 2 workers the
\ workers were busy at least 20 ms for each check in all, each worker at
\ least 20 ms for each of its own (half of it, with the checks' own time
\ far below 20 ms, is not), and the driving task waited.
create slept-by 8 cells allot  slept-by 8 cells erase
: worker-here ( -- k )
  lf-sched-workers 0 ?do i lf-sch-ctx @ lf-context @ = if i unloop exit then loop 7 ;
: slept+ ( -- ) 1 worker-here cells slept-by + +! ;
: sleeping-check ( -- ) 20 ms slept+ lf-check-declaration ;
: slept-of ( k -- n ) cells slept-by + @ ;
: slept-all ( -- n ) 0 lf-sched-workers 0 ?do i slept-of + loop ;
: busy-enough? ( k -- flag ) dup lf-sched-busy rot slept-of 20000 m* d< 0= ;
: all-busy-enough? ( -- flag ) true lf-sched-workers 0 ?do i busy-enough? and loop ;
: sleep-facts ( -- slept? busy? each? waited? )
  fresh >r slept-by 8 cells erase fixture 2 ['] sleeping-check run-by slept-all dup 0>
  swap 20000 m* ck-busy-all 2swap d< 0= all-busy-enough? ck-driver-waiting d0= 0=
  ck-release r> back ;
T{ sleep-facts -> true true true true }T
\ Each declaration's own time (ck-us-of; the JSON report's measured
\ declarationMicroseconds): with the sleeping check, as many declarations
\ took at least 20 ms as checks slept (slot 7: one at a time), and they
\ add up to no more than the workers' busy time, or one at a time the
\ check phase's. A block's members after its first have no fuel and no
\ time of their own (nested: the declarations of no fuel).
: slow? ( d -- flag ) ck-us-of 20000 0 d< 0= ;
: slow# ( -- n ) 0 lf-input-count 0 ?do i slow? if 1+ then loop ;
: took-all ( -- d ) 0 0 lf-input-count 0 ?do i ck-us-of d+ loop ;
: slept-every ( -- n ) slept-all 7 slept-of + ;
: took-bound ( -- d ) ck-jobs-run? if ck-busy-all else ck-checking ck-phase-wall then ;
: took-facts ( jobs -- slow? within? )
  fresh >r slept-by 8 cells erase fixture rot ['] sleeping-check run-by
  slow# dup slept-every = swap 0> and took-bound took-all d< 0= ck-release r> back ;
T{ 2 took-facts -> true true }T
T{ 1 took-facts -> true true }T
: fuelless? ( d -- flag ) ck-fuel-of 0= ;
: later-timed? ( d -- flag ) dup fuelless? if ck-us-of d0= 0= else drop false then ;
: later# ( -- n ) 0 lf-input-count 0 ?do i fuelless? if 1+ then loop ;
: later-timed# ( -- n ) 0 lf-input-count 0 ?do i later-timed? if 1+ then loop ;
: trail-facts ( jobs -- later? untimed? )
  fresh >r nested rot run-with later# 0> later-timed# 0= ck-release r> back ;
T{ 1 trail-facts -> true true }T
T{ 3 trail-facts -> true true }T
\ A check that throws (at declaration 40) keeps no time, never the time
\ of the check before it in the same context; with workers its worker is
\ replaced and nothing is kept for it.
: thrown-took ( jobs -- zero? )
  40 throw-at ! fresh >r nested rot run-with 40 ck-us-of d0= ck-release r> back -1 throw-at ! ;
T{ 1 thrown-took -> true }T
T{ 3 thrown-took -> true }T
: serial-untimed ( -- zero? jobs? )
  fresh >r nested 1 run-with ck-run-wall d0= ck-jobs-run? ck-release r> back ;
T{ serial-untimed -> true false }T
\ A wall clock set back (clock-twins; check-run.fs "Clocks"): its source
\ replaced after ck-start (ck-clock-word!) by one the test moves. A lap
\ with no step back is the time read; a step back in a phase, with the
\ clock read before and after it (here by the progress line's elapsed
\ seconds), counts the time on both sides, never the step; with no
\ reading in the phase it counts 0, never
\ less; a step back between phases loses neither, and the total
\ holds them (gettimeofday once made it 0).
variable fake-us
: fake ( -- d ) fake-us @ s>d ;
: fake+ ( n -- ) fake-us +! ;
: faked ( -- ) 20000000 ck-start 1000000 fake-us ! ['] fake ck-clock-word! ck-clock-start ;
: lapped ( xt -- d ) fresh >r faked ck-phase-begin execute ck-checking ck-phase-end
  ck-checking ck-phase-wall ck-release r> back ;
: read-run ( -- ) ck-elapsed-s drop ;
: step-in ( -- ) 100 fake+ read-run -5000 fake+ read-run 40 fake+ ;
: step-unread ( -- ) 100 fake+ -5000 fake+ 40 fake+ ;
T{ :noname 250 fake+ ; lapped -> 250 0 }T
T{ ' step-in lapped ' step-unread lapped -> 140 0 0 0 }T
: phase-of ( n k -- ) ck-phase-begin swap fake+ ck-phase-end ;
: between ( -- staged fed total )
  fresh >r faked 100 ck-staging phase-of -100000 fake+ 30 ck-feeding phase-of ck-finish
  ck-staging ck-phase-wall ck-feeding ck-phase-wall ck-total ck-phase-wall ck-release r> back ;
T{ between -> 100 0 30 0 130 0 }T
\ A context's own clock (ck-wall-now: its checks and waits) never goes
\ back either, in a new context from the first reading on; and the next
\ run (ck-start) reads the host's clock again, not the test's.
: own+ ( n -- d ) fake+ ck-wall-now ;
: own-reads ( -- d1 d2 d3 d4 )
  fresh >r faked ck-wall-now 500 own+ -800 own+ 10 own+ ck-release r> back ;
T{ own-reads -> 1000000 0 1000500 0 1000500 0 1000510 0 }T
: next-clock ( -- xt ) fresh >r faked 20000000 ck-start ck-clock-word ck-release r> back ;
T{ next-clock ' wall-clock = -> true }T
\ The flush and progress marks are on the run's clock: a step back after
\ them leaves the next mark where the clock stood, never behind it.
: since-start ( addr -- d ) 2@ ck-state ck-run-mark clock-wall 2@ d- ;
: marks ( -- flush prog )
  fresh >r faked 500 fake+ ck-flush -2000 fake+ ck-report ck-state ck-flush-mark since-start
  ck-state ck-prog-mark since-start ck-release r> back ;
T{ marks -> 500 0 500 0 }T
\ With workers, each task's clock its own (a cell of skews per worker,
\ slot 7 the driving task's, added to utime): every check a worker runs
\ sets its clock 1 s ahead, so it is busy longer than the driving task
\ saw the run; or sets it 1000 s back, so it is busy 0, and at
\ declaration 30 the driving task's clock is set back too, losing the
\ jobs' run on the run's clock but not its waits. Either way each task's
\ busy and waiting times add up to the jobs' run, the plan and the run
\ lie within the check phase, the total holds the phases, the run took
\ some time and the declarations' own times are within the busy time.
create skews 8 cells allot  skews 8 cells erase
: skew ( -- addr ) worker-here cells skews + ;
: skewed ( -- d ) utime skew @ s>d d+ ;
: ahead-check ( -- ) worker-here 7 < if 1000000 skew +! then lf-check-declaration ;
: driver-back ( -- ) lf-env-limit 30 = if -1000000000 7 cells skews + +! then ;
: behind-check ( -- ) -1000000000 skew +! driver-back 1 ms lf-check-declaration ;
: holds-phases? ( -- flag )
  ck-finish ck-total ck-phase-wall ck-staging ck-phase-wall ck-feeding ck-phase-wall d+
  ck-checking ck-phase-wall d+ d< 0= ;
: skew-facts ( -- each? driver? within? total? some? took? )
  all-spent-ok? driver-ok? within-check? holds-phases? ck-run-wall some?
  ck-busy-all took-all d< 0= ;
: skewed-run ( xt -- each? driver? within? total? some? took? )
  skews 8 cells erase ['] skewed run-clock ! fresh >r >r nested 3 r> run-by skew-facts
  ck-release r> back 0 run-clock ! skews 8 cells erase ;
T{ ' ahead-check skewed-run -> true true true true true true }T
T{ ' behind-check skewed-run -> true true true true true true }T
\ A check that consumes and replaces the cell below it (core/environment.fs's
\ overwriting), at fixturePoly (declaration 1): in a worker the job's
\ sentinel lies directly below the check (lf-sch-timed-check keeps its start
\ time on the return stack), so the guard catches it as the serial run's
\ does: the declaration invalid, the run stopped, the serial run's facts.
: overwriting-check ( -- ) lf-env-limit 1 = if 1+ then lf-check-declaration ;
: overwrite-facts ( jobs -- outcome stopped? h )
  fresh >r fixture rot ['] overwriting-check run-by 1 ck-kept kept-outcome @ ck-stopped?
  sched-facts ck-release r> back ;
1 overwrite-facts nip nip constant serial-overwritten
T{ 1 overwrite-facts -> outcome-invalid true serial-overwritten }T
T{ 3 overwrite-facts -> outcome-invalid true serial-overwritten }T
[defined] >string-execute [if]
: workers-json ( -- )
  ['] type cj-writer jw-start cj-object cj-workers cj-end-object cj-writer jw-end drop ;
: plan-json ( -- c-addr u ) s\" {\"workers\":{\"plan\":{\"wall\":" ;
: spent-text ( jobs -- c-addr u c-addr' u' )
  fresh >r nested rot run-with true ck-resources! ['] cli-spent. >string-execute
  ['] workers-json >string-execute ck-release r> back ;
: tasks-line ( -- c-addr u ) s\" \n    time (s)      busy  waiting\n    driving  " ;
T{ 3 spent-text plan-json holds? -rot 2dup s" jobs' run" holds? -rot tasks-line holds?
   -> true true true }T
T{ 3 spent-text 2drop s"     worker  3 " holds? -> true }T
T{ 1 spent-text nip rot drop -> 0 2 }T
\ The whole resource report and the JSON report's measured member of a run
\ with workers: every phase but the save, then the workers' time.
: measured-json ( -- )
  ['] type cj-writer jw-start cj-object cj-measured cj-end-object cj-writer jw-end drop ;
: report-texts ( -- c-addr u c-addr' u' )
  fresh >r nested 3 run-with true ck-resources! ['] cli-resources. >string-execute
  ['] measured-json >string-execute ck-release r> back ;
T{ report-texts 2dup s\" \"total\":{\"wall\":" holds? -rot s\" \"workers\":{\"plan\":" holds?
   2swap 2dup s\" \n  check  " holds? -rot s" jobs' run" holds? -> true true true true }T
T{ report-texts 2swap s" save" holds? -rot s" save" holds? -> false false }T
\ Without --resources (ck-resources!, false after ck-start) neither report
\ gives the workers' times: check --json's measured member is as before.
: unasked-texts ( -- c-addr u c-addr' u' )
  fresh >r nested 3 run-with ['] cli-spent. >string-execute ['] measured-json
  >string-execute ck-release r> back ;
T{ unasked-texts s" workers" holds? -rot nip -> false 0 }T
\ Each declaration's time (declarationMicroseconds) only with --resources.
T{ report-texts 2swap 2drop s\" \"declarationMicroseconds\":[" holds? -> true }T
T{ unasked-texts 2swap 2drop s" declarationMicroseconds" holds? -> false }T
\ A host that does not say what memory a process holds: null, a sentence, a question mark.
: size-json ( u true | false -- )
  >r ['] type cj-writer jw-start r> cj-n? cj-writer jw-end drop ;
T{ false ' size-json >string-execute s" null" compare -> 0 }T
T{ false ' cli-size?. >string-execute s" not measured on this host" compare -> 0 }T
T{ 2000 true ' cli-size?. >string-execute s" 2 kB" compare -> 0 }T
: size-line ( u true | false -- c-addr u )
  ck-state ck-pline# @ >r ck-mb+ ck-state ck-pline r@ + ck-state ck-pline# @ r@ -
  r> ck-state ck-pline# ! ;
T{ false size-line s" ? MB" compare 3000000 true size-line s" 3 MB" compare -> 0 0 }T
[then]
\ The save is a phase of the report only when a snapshot was to be
\ written (here none is: the run did not check), in text and JSON, and
\ the resources were asked for (ck-resources!; JSON without them as before).
: save-file ( -- c-addr u ) s" tests/cli/never-saved.lfsn" ;
: save-shown ( asked? -- before after absent? )
  fresh >r 20000000 ck-start ck-resources! ck-saving ck-phase-shown?
  save-file s" {}" ck-snapshot-save drop ck-saving ck-phase-shown? save-file absent?
  ck-release r> back ;
T{ true save-shown -> false true true }T
T{ false save-shown -> false false true }T
T{ ck-staging ck-phase-shown? ck-total ck-phase-shown? ck-saving ck-phase-name s" save" compare
   -> true true 0 }T
\ Every worker lost: each check of the two first declarations throws and
\ no replacement can be made. The run ends (it spun forever with entries
\ past the stop left in the ready heap), stopped at the second declaration
\ as the serial run, with its cause said.
: two-throwing ( -- ) lf-env-limit 2 < if -77 throw then lf-check-declaration ;
: no-maker ( -- context ior ) 0 -1 ;
\ Run without a clock (lf-sched-clock!), the scheduler times nothing: no
\ wait, no worker busy, and a lost worker (no context) none either.
: untimed? ( -- flag ) lf-sched-waited d0= 0 lf-sched-busy d0= and 1 lf-sched-busy d0= and ;
: lost-run ( maker-xt -- stop broken? cause stepped untimed? )
  fresh >r 20000000 ck-start 2 ck-jobs! ['] two-throwing ck-check-word!
  wide false ck-load drop ck-facts drop ck-env drop lf-sched-plan drop
  ck-check-word ['] ck-keep rot ['] lf-sched-run context-catch throw ck-jobs-facts
  lf-sched-stop lf-sched-broken? lf-sched-cause ck-steps-begun untimed? ck-release r> back ;
T{ ' no-maker lost-run -> 0 false 0 1 true }T
T{ ' ck-worker-new lost-run -> 0 false 0 1 true }T
T{ depth lf-context @ context-main = -> 0 true }T

\ A worker is added whole or not at all (review FRK F1): with the jobs
\ list limited to one entry, a second lf-sched-add is full and leaves one
\ context, one job and one declaration entry (it once kept the context and
\ its entry, which the caller then freed); a list that is not live is
\ invalid, never full (F6). The contexts here are stand-ins, cleared
\ before lf-sched-free so that none is freed.
: sched-lists ( -- contexts jobs ats )
  lf-sched lf-sch-ctxs slab-count lf-sched lf-sch-jobs slab-count
  lf-sched lf-sch-ats slab-count ;
: sched-unlent ( -- ) lf-sched-workers 0 ?do 0 i lf-sch-ctx ! loop lf-sched-free ;
: jobs-limit ( n -- )
  lf-sched lf-sch-jobs dup slab-free 1 cells rot rot slab-init drop ;
T{ lf-sched-init 1 jobs-limit -> outcome-ok }T
T{ 1 lf-sched-add 2 lf-sched-add sched-lists -> outcome-ok outcome-full 1 1 1 }T
T{ 0 lf-sch-ctx @ 0 lf-sch-job @ 0 lf-sch-at @ -> 1 0 -1 }T
sched-unlent
T{ lf-sched-init lf-sched lf-sch-ats /slab erase 1 lf-sched-add sched-lists
   -> outcome-ok outcome-invalid 0 0 0 }T
sched-unlent
T{ lf-sched-init 1 ' lf-sched-add rs-checked sched-lists -> outcome-ok outcome-ok 1 1 1 }T
sched-unlent
\ The plan's arrays: a list that is not live is invalid, never full.
T{ lf-sched-init lf-sched lf-sch-states /slab erase lf-sched-plan
   -> outcome-ok outcome-invalid }T
sched-unlent
T{ depth -> 0 }T

\ print's text words (cli/print.fs; FRP review C3, C4). pr-ends? ( c u pa
\ pu -- c u' flag ): the text without the part, true; or false (u' then
\ unspecified). The part longer than the text, empty, or all of it.
: abc ( -- c-addr u ) s" abc" ;
\ The text abc ends with c-addr u: u' and the flag, and whether c-addr
\ stayed abc's.
: ends ( c-addr u -- u' flag same? ) abc 2swap pr-ends? rot abc drop = ;
T{ s" bc" ends -> 1 true true }T
T{ s" abc" ends -> 0 true true }T
T{ s" " ends -> 3 true true }T
T{ s" xc" ends rot drop -> false true }T
T{ s" ab" ends rot drop -> false true }T
T{ s" zabc" ends rot drop -> false true }T
T{ abc drop 0 s" " pr-ends? rot drop -> 0 true }T
T{ abc drop 0 s" a" pr-ends? rot drop -> 0 false }T
\ A part longer than the text is refused before any byte is read, even
\ when the bytes before the text would match it.
: zabc ( -- c-addr u ) s" zabc" ;
T{ zabc 1 /string zabc pr-ends? nip nip -> false }T
\ pr-item ( c u -- rest-addr rest-u item-addr item-u ): the first name of
\ a comma-separated list and the rest after its comma, else the end.
: item ( c-addr u -- rest-u item-addr item-u ) pr-item 2swap nip -rot ;
: lean ( -- c-addr u ) s" lean" ;
T{ s" lean,text" item s" lean" compare -> 4 0 }T
T{ s" lean,text" pr-item 2drop s" text" compare -> 0 }T
T{ lean pr-item lean d= -rot lean + 0 d= -> true true }T
T{ s" ,x" item nip -> 1 0 }T
T{ s" a," item s" a" compare -> 0 0 }T
T{ s" " item nip -> 0 0 }T
\ pr-form-bit and pr-forms (--statement): each name's bit, all of them,
\ any other text 0; a list joined by commas, refused when empty, with an
\ empty or unknown name, or ending with a comma.
T{ s" lean" pr-form-bit s" text" pr-form-bit -> lf-form-lean lf-form-text }T
T{ s" mathematics" pr-form-bit s" leanforth" pr-form-bit
   -> lf-form-mathematics lf-form-leanforth }T
T{ s" all" pr-form-bit s" " pr-form-bit s" al" pr-form-bit s" alll" pr-form-bit
   -> lf-forms-all 0 0 0 }T
T{ s" Lean" pr-form-bit s" lean " pr-form-bit s" leanforth," pr-form-bit -> 0 0 0 }T
T{ s" lean" pr-forms s" lean,text,leanforth" pr-forms -> lf-form-lean true 13 true }T
T{ s" all" pr-forms s" lean,lean" pr-forms -> lf-forms-all true lf-form-lean true }T
T{ s" " pr-forms s" lean," pr-forms s" ,lean" pr-forms -> false false false }T
T{ s" lean,,text" pr-forms s" lean,bogus" pr-forms s" ," pr-forms -> false false false }T
\ pr-named? ( c-addr u id -- flag ): the text spells the name: components
\ joined by dots, numbers in decimal; a name longer than the text, a text
\ longer than the name, an empty component.
: nm ( prefix c-addr u -- id ) lf-name-str 0= abort" nm: no name" ;
: nm# ( prefix n -- id ) lf-name-num 0= abort" nm#: no name" ;
fresh constant names-context
0 s" Nat" nm constant n-nat
n-nat s" add_zero" nm constant n-add-zero
n-nat 12 nm# constant n-nat-12
0 s" " nm constant n-empty
0 s" a" nm s" " nm constant n-a-empty
T{ s" Nat.add_zero" n-add-zero pr-named? s" Nat" n-nat pr-named? -> true true }T
T{ s" Nat.12" n-nat-12 pr-named? s" Nat.1" n-nat-12 pr-named? -> true false }T
T{ s" add_zero" n-add-zero pr-named? s" Nat.add_zer" n-add-zero pr-named? -> false false }T
T{ s" XNat.add_zero" n-add-zero pr-named? s" .Nat.add_zero" n-add-zero pr-named?
   -> false false }T
T{ s" Nat_add_zero" n-add-zero pr-named? s" zero" n-add-zero pr-named? -> false false }T
T{ s" " n-empty pr-named? s" x" n-empty pr-named? s" " n-nat pr-named? -> true false false }T
T{ s" a." n-a-empty pr-named? s" a" n-a-empty pr-named? -> true false }T
names-context back

\ print --lf's reasons (cli/print-lf.fs; FRP review C5): each one's text,
\ and "?" for any other code.
: reason ( reason c-addr u -- flag ) rot fl-reason-text compare 0= ;
T{ fl-inductive s" an inductive type" reason
   fl-constructor s" an inductive type's constructor" reason -> true true }T
T{ fl-recursor s" a recursor" reason fl-quotient s" a quotient constant" reason
   -> true true }T
T{ fl-block s" an inductive block's header" reason fl-opaque s" an opaque constant" reason
   -> true true }T
T{ fl-unsafe s" an unsafe or partial declaration" reason
   fl-arity s" more than 8 universe parameters" reason -> true true }T
T{ fl-unsupported s" a name, literal or term form the words cannot write" reason
   -> true }T
T{ fl-invalid s" a term the input does not hold (let, metadata) or malformed" reason
   -> true }T
T{ fl-fuel s" the printer ran out of fuel or room" reason -> true }T
T{ fl-none s" ?" reason -1 s" ?" reason fl-reasons 1+ s" ?" reason -> true true true }T

\ The progress interval never wraps (FRP review D4): its seconds become
\ microseconds as a double, so max-n seconds after a mark have not
\ passed, and 0 seconds have.
ck-marks!
T{ max-n ck-state ck-prog-mark ck-after? 0 ck-state ck-prog-mark ck-after? -> false true }T
T{ depth -> 0 }T

\ The scheduler's two queues hand out the lowest declaration first (review
\ reuse-k1 M4): lf-sch-queues-init gives them lib/sort.fs's signed order,
\ as the binary heap it replaced compared them.
: queue-out ( queue -- d1 d2 d3 ) dup pq-pop over pq-pop rot pq-pop ;
: queue-in ( queue -- ) >r 9 r@ pq-push drop 2 r@ pq-push drop 5 r> pq-push drop ;
T{ lf-sch-queues-init -> outcome-ok }T
lf-sched lf-sch-ready queue-in  lf-sched lf-sch-laters queue-in
T{ lf-sched lf-sch-ready queue-out lf-sched lf-sch-laters queue-out -> 2 5 9 2 5 9 }T
lf-sched lf-sch-ready pq-free  lf-sched lf-sch-laters pq-free

\ No file written is one read or written by another argument (review B1,
\ B2 of 2026-11-18): the same text, or a pair of argument indices that
\ bin/leanforth found one file (tests/cli/test_leanforth.py's Overwrites
\ runs those); files only read may repeat.
: t-ex ( -- c-addr u ) s" ex.ndjson" ;
: t-dot-ex ( -- c-addr u ) s" ./ex.ndjson" ;
: t-new ( -- c-addr u ) s" new.json" ;
: t-export ( -- c-addr ) c" EXPORT" ;  : t-record ( -- c-addr ) c" RECORD" ;
: t-file ( -- c-addr ) c" FILE" ;  : t-steps ( -- c-addr ) c" STEPS" ;
T{ 3 12 cli-pair s"  3:12 " compare -> 0 }T
cli-options
T{ t-ex t-export cli-in+ t-ex t-record cli-out+ t-dot-ex t-file cli-out+ -> }T
T{ 0 cli-path 1 cli-path cli-same-file? 0 cli-path 2 cli-path cli-same-file? -> true false }T
T{ 0 cli-path 1 cli-path cli-written? 0 cli-path 0 cli-path cli-written? -> true false }T
T{ 2 cli-path cli-path-addr 0 cli-path cli-path-addr -> t-dot-ex drop t-ex drop }T
T{ 12 3 cli-same-pair? -> false }T
cli-options
T{ t-ex t-export cli-in+ t-ex t-record cli-out+ cli-clash -> 0 1 true }T
T{ cli-state arg-paths# @ 1 cli-path path-out? @ 0 cli-path path-out? @ -> 2 true false }T
cli-options
T{ t-ex t-export cli-in+ t-ex t-record cli-in+ t-dot-ex t-file cli-out+ cli-clash -> false }T
T{ 0 0 t-steps cli-out+ cli-state arg-paths# @ -> 3 }T
T{ t-new t-record cli-out+ t-new t-steps cli-out+ cli-clash -> 3 4 true }T
cli-options
T{ t-ex cli-seen+ 2drop t-new cli-seen+ 2drop cli-seen nip -> 2 }T
T{ t-new drop cli-arg-index t-ex drop cli-arg-index t-dot-ex drop cli-arg-index -> 1 true 0 true false }T
cli-options
\ An export's manifest is read with it (review F1 of 2026-11-18): its path
\ is the export's name, flagged, and a written name equal to the export's
\ plus .manifest.json clashes with it; " Im:J " names argument I's
\ manifest one file with argument J.
: t-exm ( -- c-addr u ) s" ex.ndjson.manifest.json" ;
: t-manifest ( -- c-addr ) c" M" ;
T{ 3 char m 12 cli-dpair s"  3m:12 " compare -> 0 }T
: t-export-in ( c-addr u -- ) 2dup t-export cli-in+ t-manifest cli-manifest-in ;
T{ t-ex t-export-in t-exm t-record cli-out+ cli-state arg-paths# @ -> 3 }T
T{ 0 cli-path cli-derived? 1 cli-path cli-derived? 2 cli-path cli-derived? -> false true false }T
T{ 1 cli-path cli-mark 1 cli-path cli-suffix s" .manifest.json" compare -> char m 0 }T
T{ 1 cli-path 2 cli-path cli-same-text? 2 cli-path 1 cli-path cli-same-text? -> true true }T
T{ 0 cli-path 2 cli-path cli-same-text? 0 cli-path 1 cli-path cli-same-text? -> false false }T
T{ cli-clash -> 1 2 true }T
cli-options
T{ t-new t-export-in t-dot-ex t-record cli-out+ cli-clash -> false }T
\ Derived path c-addr1 u1 (a manifest) against written text c-addr2 u2:
\ one name only when as long, the stem first and the suffix last.
: t-pair ( c-addr1 u1 c-addr2 u2 -- flag )
  cli-options 2swap t-manifest cli-manifest-in t-record cli-out+
  0 cli-path 1 cli-path cli-same-text? ;
T{ t-ex s" .manifest.json" t-pair t-ex s" json" t-pair s" ex" s" x" t-pair -> false false false }T
T{ t-ex t-exm t-pair s" ex.ndjso" t-exm t-pair s" fx.ndjson" t-exm t-pair -> true false false }T
T{ t-ex s" ex.ndjson.manifest.jsox" t-pair -> false }T
\ A shorter text is never read past its end: "ex" in memory that goes on
\ as the manifest's name.
T{ t-ex t-exm drop 2 t-pair -> false }T
cli-options
T{ t-ex t-export-in 0 0 t-manifest cli-manifest-in cli-state arg-paths# @ 1 cli-path cli-derived?
   -> 2 true }T
cli-options
\ --save-snapshot FILE writes FILE.partial first (lib/sections.fs; review
\ R2 of 2026-11-18): a derived output, " Ip:J " in the pairs, that no
\ input may be, by text or by place; two derived files of one stem with
\ different suffixes are two names.
: t-y ( -- c-addr u ) s" y" ;  : t-yp ( -- c-addr u ) s" y.partial" ;
T{ 1 char p 2 cli-dpair s"  1p:2 " compare -> 0 }T
T{ cli-partial-out cli-state arg-paths# @ -> 0 }T
T{ t-y cli-save! cli-partial-out cli-state arg-paths# @ 0 cli-path path-out? @ -> 1 true }T
T{ 0 cli-path cli-mark 0 cli-path cli-suffix s" .partial" compare -> char p 0 }T
T{ t-yp t-export cli-in+ cli-clash -> 0 1 true }T
cli-options  0 0 cli-save!
T{ t-y cli-save! cli-partial-out t-y t-export-in cli-clash -> false }T
T{ 0 cli-path 2 cli-path cli-same-text? 0 cli-path 2 cli-path cli-both-text? -> false false }T
cli-options  0 0 cli-save!
\ Two manifests: one name when their exports' names are one text.
T{ t-ex t-export-in t-ex t-export-in t-new t-export-in -> }T
T{ 1 cli-path 3 cli-path cli-same-text? 1 cli-path 5 cli-path cli-same-text? -> true false }T
cli-options

\ reuse-b: the snapshot's information, written by lib/json-write.fs: a plain
\ text of 1 to 128 bytes kept, a longer, empty or odd one null (review R2);
\ the option and command tables on lib/name-table.fs (review R1).
create t-long 129 allot  t-long 129 char a fill
T{ t-long 128 cli-info-plain? t-long 129 cli-info-plain? s" " cli-info-plain? -> true false false }T
T{ s" a b" cli-info-plain? s\" a\"b" cli-info-plain? -> true false }T
T{ cli-info-build drop 13 s\" {\"leanforth\":" compare -> 0 }T
T{ cli-info-build + 1- c@ cli-info-build s" cellBits" search nip nip -> char } true }T
T{ s" --fuel" cli-option-table cli-entry-find cli-entry-first @ -> takes-fuel }T
T{ s" --fue" cli-option-table cli-entry-find s" checks" cli-commands cli-entry-find -> 0 0 }T
T{ s" print" cli-commands cli-entry-find dup cli-entry-second @ swap cli-entry-first @ -> print-set 1 }T
\ The commit read from a snapshot's information ends at its closing quote
\ (lib/bytes.fs's byte-index; review of simp group 4, B4); no quote, all.
T{ s\" abc\",\"x" cli-quote-at s" abc" cli-quote-at -> 3 3 }T

\ parse (cli/leanforth-parse.fs, docs/user/PARSE.md): each exit code, on the
\ parser's small grammar (tests/syntax/mini.syntax.ndjson), and its options.
s" parse-a.lean" scratch-file 2constant parse-file
[defined] >string-execute [if]
: parse-quiet ( i*x xt -- j*x ) >string-execute 2drop ;
[else]
: parse-quiet ( i*x xt -- j*x ) execute ;
[then]
: parse-put ( c-addr u -- )
  parse-file w/o create-file throw >r r@ write-file throw r> close-file throw ;
: parse-with ( c-addr u syntax-addr syntax-u -- code )
  cli-options cli-state opt-syntax 2! true cli-state opt-all ! parse-put
  parse-file 0 cli-file! ['] cli-parse-run parse-quiet ;
: mini-syntax ( -- c-addr u ) s" tests/syntax/mini.syntax.ndjson" ;
T{ s" #eval a + b" mini-syntax parse-with s" #eval (" mini-syntax parse-with -> 0 4 }T
T{ s" #eval $x" mini-syntax parse-with s\" #eval \xff" mini-syntax parse-with -> 2 4 }T
T{ s" #eval a" s" tests/cli/leanforth.fs" parse-with s" #eval a" 0 0 parse-with -> 4 4 }T
T{ cli-options mini-syntax cli-state opt-syntax 2! s" tests/cli/no-such.lean" 0 cli-file!
   ' cli-parse-run parse-quiet -> 4 }T
create deep-text 512 chars allot
: parse-deep ( n -- c-addr u )
  s" #eval " deep-text swap move dup 0 ?do [char] ( deep-text 6 + i + c! loop
  [char] a over deep-text 6 + + c! dup 0 ?do [char] ) over deep-text 7 + + i + c! loop
  deep-text swap 2* 7 + ;
parse-depth-most 200 < [if]
T{ parse-depth-most 2 + parse-deep mini-syntax parse-with -> 3 }T
[then]
T{ cli-options s" --all" cli-all-option cli-all? -> true }T
T{ cli-options s" --syntax" ' cli-syntax-option parse-quiet cli-syntax-file nip -> 0 }T
T{ cli-options s" --simp-hide" ' cli-simp-hide-option parse-quiet cli-simp-hide-file nip -> 0 }T
: hide-alone ( -- code ) cli-options s" x.txt" cli-state opt-simp-hide 2! cli-elab-misuse ;
T{ ' hide-alone parse-quiet -> 4 }T

cases-done
bye
