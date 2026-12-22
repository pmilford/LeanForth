\ Unit tests of check --olean's words (src/cli/olean.fs; docs/user/COMMAND_LINE.md, "Lean's
\ module files") and of its options and misuse in src/cli/leanforth.fs, run in this process on
\ the command line `check ...` each test gives (tests/support/args.fs): a plain module file of
\ one definition (tests/bridge/fixtures/PlainModule.olean) checked, its report's own lines
\ first and last, with --json its report alone on standard output; the snapshot saved and read
\ back, only with --any-lean-version; the store identity pinned, a line for every file read,
\ another for a changed private part, and the run refused when a file cannot be hashed; a
\ missing module refused (4) with the reason, and a report under --json; a refusal by the
\ writer and one by the reader of records, of each outcome, never silent; every misuse of
\ --olean and --lean-path (4).
\ tests/cli/test_olean.py runs the same through bin/leanforth on Init.Prelude. Run through
\ scripts/with-scratch.sh. Gforth 1.0 (>string-execute).
include ../support/tester.fs
include ../support/checks.fs
require ../support/capture.fs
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
  s\" module files: 1 modules from tests/bridge/fixtures: 1 constants, 1 written for the kernel, 0 theorems in two modules (the later checked, the earlier's proof not)\n" ;
: left-line ( -- c-addr u )
  s\" left out: 0 unsafe or partial constants, not checked: 0 partial definitions, 0 unsafe definitions, 0 unsafe opaque constants, 0 unsafe axioms, 0 unsafe of the other kinds\n" ;
T{ plain+ s" --save-snapshot" arg+ snap arg+ ran -> 0 }T
T{ first-line out-starts? left-line out-ends? s" 1 declaration: 1 accepted" out?
   -> true true true }T
\ --lean-path with several folders, as LEAN_PATH: the first that has the file, its path in the
\ snapshot's identity without the folder; in none, the first one's name in the refusal.
: in-path ( c-addr u -- code ) line{ s" check --jobs 1 --olean PlainModule --lean-path" words+ arg+ ran ;
T{ s" tests/no-such:tests/bridge/fixtures" in-path s" 1 declaration: 1 accepted" out? -> 0 true }T
T{ s" tests/bridge/fixtures:tests/no-such" in-path -> 0 }T
T{ s" tests/no-such:tests/cli" in-path
   s\" error: module files: object file 'tests/no-such/PlainModule.olean' of module" out? -> 4 true }T
: under ( path-addr path-u file-addr file-u -- c-addr u )
  2swap cli-state opt-lean-path 2! olean-in-folder ;
T{ s" a:a/b:c" s" c/X/Y.olean" under s" X/Y.olean" compare -> 0 }T
T{ s" ab:a" s" a/X.olean" under s" X.olean" compare -> 0 }T
T{ s" a" s" ab/X.olean" under s" ab/X.olean" compare -> 0 }T
\ Read back only as another Lean's records (its githash is "none").
T{ line{ s" check --any-lean-version --snapshot" words+ snap arg+ ran
   s" 1 results taken from it" out? -> 0 true }T
T{ line{ s" check --snapshot" words+ snap arg+ ran 0= -> false }T
\ --json: the report alone on standard output, the two lines on standard error.
T{ plain+ s" --json" arg+ ran s" {" out-starts? s" left out" out? s\" \"accepted\":1" out?
   -> 0 true false true }T
\ The store identity: each file read, its size and SHA-256.
: identity-text ( -- c-addr u )
  s\" leanforth module files 2\ngithash eb6cafb7290e8bd5f2937522d8d804f58f02bafc\nfile PlainModule.olean 2704 e8007163c6845f4291e04d923cb9e59b99657a79d8b5e04bc5f442eba938b089\n" ;
\ Of the module c-addr u in the folder dir as the run leaves it, whatever its outcome.
bridge-open forth-wordlist set-current
: dropped-ok ( x1 x2 -- outcome-ok ) 2drop outcome-ok ;
: identity ( c-addr u dir-addr dir-u -- s | 0 )
  2dup cli-state opt-lean-path 2! ['] dropped-ok mx-run drop olean-identity ;
: identity-is? ( -- flag )
  s" PlainModule" fixtures identity dup string-text identity-text compare 0= swap dec ;
\ RegionFixture's three parts copied, its imports missing: a line each.
: copy-part ( ext-addr ext-u -- )
  2>r s" tests/rt/fixtures/RegionFixture.olean" 2r@ s+ slurp-file
  s" RegionFixture.olean" 2r> s+ scratch-file put-file ;
: parts-identity ( -- s | 0 ) s" RegionFixture" scratch-folder identity ;
: in-text? ( s c-addr u -- flag ) rot string-text 2swap search nip nip ;
: three-lines? ( s -- flag ) {: s :}
  s s\" \nfile RegionFixture.olean " in-text? s s\" \nfile RegionFixture.olean.server " in-text? and
  s s\" \nfile RegionFixture.olean.private " in-text? and ;
\ The hash of a file that is gone: 0, and said.
: gone ( -- s | 0 ) s" x" msg-new s" tests/no-such-file" mk-string olean-file ;
: after-gone ( -- s | 0 ) 0 s" tests/bridge/support.fs" mk-string olean-file ;
bridge-close
T{ identity-is? -> true }T
s" " copy-part s" .server" copy-part s" .private" copy-part
T{ parts-identity three-lines? -> true }T
T{ cli-options ' gone >string-execute s\" error: module files: tests/no-such-file could not be read again for its SHA-256\n"
   compare -> 0 0 }T
T{ after-gone -> 0 }T
\ ---- No refusal is silent. The run on a producer that stands for the writer, its output
\ kept: a line the reader refuses, a constant found unknown when the records are sealed, an
\ outcome with no reason of anyone's.
bridge-open forth-wordlist set-current
defer producer ( -- outcome )
: produced ( -- ) ['] producer olean-run-on ;
: (producer-run) ( -- code )
  mx-free 0 cli-worst ! cli-no-manifest ['] produced cli-fed-run ;
bridge-close
variable json?
: refused-run ( xt -- code ) is producer cli-options json? @ if cli-json then
  ['] (producer-run) >string-execute printed 2! ;
: not-json ( -- outcome ) s" {nope" ck-stage-line ;
: other-format ( -- outcome )
  s\" {\"meta\":{\"exporter\":{\"name\":\"x\",\"version\":\"9\"},\"format\":{\"version\":\"9.9.9\"},\"lean\":{\"githash\":\"none\",\"version\":\"4.35.0\"}}}"
  ck-stage-line ;
: unknown-b ( -- outcome )
  ['] ck-stage-line lrw-start lrw-meta 1 0 s" a" lrw-name-str 2 0 s" b" lrw-name-str
  0 s" const" lrw-expr-open 2 s" name" lrw-member s" us" lrw-list lrw-list-end lrw-expr-close
  s" axiom" lrw-decl-open false lrw-unsafe s" levelParams" lrw-list lrw-list-end
  1 s" name" lrw-member 0 s" type" lrw-member lrw-decl-close lrw-outcome ;
: no-room ( -- outcome ) outcome-full ;
false json? !
T{ ' not-json refused-run s" error: invalid: " out-starts? -> 4 true }T
T{ ' other-format refused-run s" error: unsupported: " out-starts? -> 2 true }T
T{ ' unknown-b refused-run s" error: invalid: unknown constant" out-starts? -> 4 true }T
T{ ' no-room refused-run s\" error: module files: the records could not be made: full\n" out-starts? -> 3 true }T
\ The reader's refusal of a run that staged every record and stopped at the feed, against the
\ writer's.
T{ line{ args! ck-feeding ck-state ck-failed ! olean-reader-error?
   ck-staging ck-state ck-failed ! olean-reader-error? -1 ck-state ck-failed ! -> true false }T
true json? !
T{ ' unknown-b refused-run s" {" out-starts? s\" \"reason\":\"unknown constant\"" out?
   -> 4 true true }T
false json? !
\ The writer's own run whose sink gives the reader a bad line at the constant: the
\ constant named, then the reader's error.
variable lines-left
bridge-open forth-wordlist set-current
: spoiling ( c-addr u -- outcome )
  -1 lines-left +! lines-left @ 0< if 2drop s" {nope" then ck-stage-line ;
: spoilt ( -- outcome ) 1 lines-left ! s" PlainModule" fixtures ['] spoiling mx-run ;
T{ ' spoilt refused-run s" error: module files: the constant '" out-starts?
   s\" ' could not be written: invalid\nerror: invalid: " out? -> 4 true true }T
\ After a refusal nothing of the files read stays. (Not file+: the writer has a private one.)
: one-more ( n file -- n' ) drop 1+ ;
T{ 0 ' one-more mx-each-file -> 0 }T
\ A file that cannot be hashed: the run refused, nothing checked, no snapshot; the reason
\ printed, with --json the report not-run.
: unhashed ( -- outcome )
  s" PlainModule.olean" scratch-file s" tests/bridge/fixtures/PlainModule.olean" slurp-file
  2swap put-file
  s" PlainModule" scratch-folder ['] ck-stage-line mx-run
  s" PlainModule.olean" scratch-file delete-file throw ;
bridge-close
: unhashed-run ( -- code )
  cli-options json? @ if cli-json then scratch-folder cli-state opt-lean-path 2!
  snap 2dup delete-file drop cli-state opt-save 2!
  ['] unhashed is producer ['] (producer-run) >string-execute printed 2! ;
: no-snapshot? ( -- flag ) snap file-status nip 0<> ;
T{ unhashed-run s" PlainModule.olean could not be read again for its SHA-256" out?
   s" accepted" out? no-snapshot? -> 4 true false true }T
T{ s" error: the snapshot was not written: " out? -> true }T
true json? !
T{ unhashed-run s" {" out-starts? s\" \"run\":\"not-run\"" out? no-snapshot? -> 4 true true true }T
false json? !
\ Refused: a missing module; the same with --json, whose report says it was not read.
T{ s" check --olean No.Such --lean-path tests/bridge/fixtures" run$
   s\" error: module files: object file 'tests/bridge/fixtures/No/Such.olean' of module No.Such does not exist\n"
   out-starts? -> 4 true }T
T{ s" check --json --olean No.Such --lean-path tests/bridge/fixtures" run$
   s" {" out-starts? s" module files" out? -> 4 true false }T
\ A folder of the path that is longer than the file's own path is not the file's.
T{ s" check --olean PlainModule --lean-path tests/bridge/fixtures/no/folder/of/this/name:tests/bridge/fixtures"
   run$ s" 1 accepted" out? -> 0 true }T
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
