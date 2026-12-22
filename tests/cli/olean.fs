\ Unit tests of check --olean's words (src/cli/olean.fs; docs/user/COMMAND_LINE.md, "Lean's
\ module files") and of its options and misuse in src/cli/leanforth.fs, run in this process on
\ the command line `check ...` each test gives (tests/support/args.fs): a plain module file of
\ one definition (tests/bridge/fixtures/PlainModule.olean) checked, its report's own lines
\ first and last, with --json its report alone on standard output; the snapshot saved and read
\ back, only with --any-lean-version; the store identity pinned, a module whose file is gone
\ named unread; a missing module refused (4) with the reason, and a report under --json; every misuse of --olean and --lean-path (4).
\ tests/cli/test_olean.py runs the same through bin/leanforth on Init.Prelude. Run through
\ scripts/with-scratch.sh. Gforth 1.0 (>string-execute).
include ../support/tester.fs
include ../support/checks.fs
include ../support/scratch.fs
require ../../src/load/olean.fs
include ../support/args.fs
decimal

: fixtures ( -- c-addr u ) s" tests/bridge/fixtures" ;
: plain+ ( -- ) line{ s" check --jobs 1 --olean PlainModule --lean-path" words+ fixtures arg+ ;
\ The line run: its exit code, its standard output kept.
2variable printed
: ran ( -- code ) args! ['] cli-line >string-execute printed 2! ;
: run$ ( c-addr u -- code ) line{ words+ ran ;
: out? ( c-addr u -- flag ) printed 2@ 2swap search nip nip ;
: out-starts? ( c-addr u -- flag ) printed 2@ 2 pick min compare 0= ;
: out-ends? ( c-addr u -- flag ) printed 2@ dup 3 pick - 0 max /string compare 0= ;
: put-file ( c-addr u name u' -- )
  w/o create-file throw >r r@ write-file throw r> close-file throw ;
: snap ( -- c-addr u ) s" plain.lfsn" scratch-file ;

: first-line ( -- c-addr u )
  s\" module files: 1 modules from tests/bridge/fixtures: 1 constants, 1 written for the kernel, 0 theorems in two modules (the later kept, as Lean's import)\n" ;
: left-line ( -- c-addr u )
  s\" left out: 0 unsafe or partial constants, not checked: 0 partial definitions, 0 unsafe definitions, 0 unsafe opaque constants, 0 unsafe axioms, 0 unsafe of the other kinds\n" ;
T{ plain+ s" --save-snapshot" arg+ snap arg+ ran -> 0 }T
T{ first-line out-starts? left-line out-ends? s" 1 declaration: 1 accepted" out?
   -> true true true }T
\ Read back only as another Lean's records (its githash is "none").
T{ line{ s" check --any-lean-version --snapshot" words+ snap arg+ ran
   s" 1 results taken from it" out? -> 0 true }T
T{ line{ s" check --snapshot" words+ snap arg+ ran 0= -> false }T
\ --json: the report alone on standard output, the two lines on standard error.
T{ plain+ s" --json" arg+ ran s" {" out-starts? s" left out" out? s\" \"accepted\":1" out?
   -> 0 true false true }T
\ The store identity: the module's size and SHA-256.
: identity-text ( -- c-addr u )
  s\" leanforth module files 1\ngithash eb6cafb7290e8bd5f2937522d8d804f58f02bafc\nmodule PlainModule 2704 e8007163c6845f4291e04d923cb9e59b99657a79d8b5e04bc5f442eba938b089\n" ;
bridge-open forth-wordlist set-current
: identity-is? ( -- flag )
  s" PlainModule" fixtures [: 2drop outcome-ok ;] mx-run drop
  olean-identity dup string-text identity-text compare 0= swap dec ;
: unread-is? ( -- flag )
  s" " msg-new 0 box s" No" mk-string name-mk-str olean-module
  dup string-text s\" module No unread\n" compare 0= swap dec ;
bridge-close
T{ identity-is? unread-is? -> true true }T
\ Refused: a missing module; the same with --json, whose report says it was not read.
T{ s" check --olean No.Such --lean-path tests/bridge/fixtures" run$
   s\" error: module files: object file 'tests/bridge/fixtures/No/Such.olean' of module No.Such does not exist\n"
   out-starts? -> 4 true }T
T{ s" check --json --olean No.Such --lean-path tests/bridge/fixtures" run$
   s" {" out-starts? s" module files" out? -> 4 true false }T
\ A file that is no module file: the region reader's own reason given on.
s" not a module file" s" Bad.olean" scratch-file put-file
T{ line{ s" check --olean Bad --lean-path" words+ scratch-folder arg+ ran
   s" error: module files: " out-starts? printed 2@ nip 30 > -> 4 true true }T
\ Misuse, before anything is read.
T{ s" check --lean-path x" run$ s" error: --lean-path goes with --olean" out-starts?
   -> 4 true }T
T{ s" check --olean A" run$ s" error: --olean needs --lean-path DIR" out-starts? -> 4 true }T
: not-with ( -- c-addr u ) s" error: --olean reads module files: no EXPORT, --snapshot or --record" ;
T{ s" check --olean A --lean-path x tests/cli/chain.ndjson" run$ not-with out-starts?
   -> 4 true }T
T{ s" check --olean A --lean-path x --snapshot y" run$ not-with out-starts? -> 4 true }T
T{ s" check --olean A --lean-path x --record y" run$ not-with out-starts? -> 4 true }T
T{ s" check --olean A --lean-path x --save-snapshot z --record y" run$
   s" error: --snapshot and --save-snapshot do not go with --record" out-starts? -> 4 true }T
T{ s" print --olean A tests/cli/chain.ndjson" run$
   s" error: an option this command does not take: --olean" out-starts? -> 4 true }T
T{ s" check --olean" run$ -> 4 }T
bye
