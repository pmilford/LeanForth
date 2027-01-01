\ Unit tests of bin/leanforth build (src/cli/build.fs) with everything of it but Lean: the
\ command line, the new folder, what a file's code is told of it, the message of the process
\ that reads the headers and that of each file's own, the order, the judge and the files
\ written, the report. Doubles stand for the elaborator: a source's first line is `m` or `-`
\ (with a `module` header or without) and its imports; its second is Forth that the file's
\ own process runs in place of elaborating, and which sends what the test wants, true or not:
\ mostly tests/bridge/built-modules.lean's modules. Lean's own sources, really elaborated,
\ are tests/elab/elab_build.py's. Gforth 1.0 (>string-execute, replace-word).
include ../support/scratch.fs
include ../support/tester.fs
[undefined] setenv [if] require unix/libc.fs [then]
require ../../src/load/elab.fs
include ../support/copy-coverage.fs
decimal
lf-rt order+ lf-lib order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
include ../support/args.fs   \ (session.fs has another args!)
: holds ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;

\ ---- The doubles.
: first-line ( s -- c-addr u ) string-text 10 before-char ;
: second-line ( s -- c-addr u ) string-text 10 after-char ;
\ (A first line `!` ends the process that reads the headers.)
:noname ( s -- stx ) dup first-line s" !" compare 0= if 9 (bye) then ; ' header-syntax replace-word
: first-module? ( s -- flag ) first-line s" m" string-prefix? ;
: import-plain ( name -- import ) 0 1 3 alloc-ctor 0 field! dup cell 1+ 1 ctor-set-uint8 ;
: import-word ( c-addr u -- import )   \ (the word ? is an import without a name)
  2dup s" ?" compare 0= if 2drop 7 box else dotted then import-plain ;
: first-imports ( s -- imports )
  mk-empty-array swap first-line field-next 2drop begin dup while
    field-next 2>r rot 2r> import-word array-push -rot repeat 2drop ;
: bytes-of ( c-addr u -- ba )
  {: a u :}  1 u u alloc-sarray dup sarray-cptr a swap u move ;
get-current lean-code set-current
: Lean.Elab.HeaderSyntax.isModule ( stx -- u8 ) dup first-module? 1 and swap dec ;
: Lean.Elab.HeaderSyntax.imports ( stx flag -- imports ) drop dup first-imports swap dec ;
: IO.Error.toString ( e -- s ) 0 ctor-get dup inc ;
: IO.FS.readBinFile ( name w -- r )
  drop string-text ['] slurp-file catch if
    2drop s" no such file" mk-string 18 ctor-1 1 ctor-1 else bytes-of 0 ctor-1 then ;
set-current
bridge-bind
lf-rt-hooks >order  :noname ( s -- e ) 18 ctor-1 ; is mk-io-user-error  previous   \ (as the seeds set it)
variable seeds-kind   seeds-known seeds-kind !   \ what the comparison of the seeds says
variable stage0-then   \ what Lean's code would have been told as the seeds were loaded
\ (It tells their bytes too, which are others when the seeds are: also those of two sets of own ones.)
2variable own-bytes   s" own" own-bytes 2!
:noname ( -- ) runtime-stage0? stage0-then !  seeds-kind @ seeds-noted
  s" init.seed" seeds-kind @ seeds-own = if own-bytes 2@ else s" known" then bytes-used ;
' seeds-loaded replace-word
:noname ( list -- ) dec ; ' search-path! replace-word
:noname ; ' ?bodies-made replace-word

\ A message as a file's process makes it, and wrong ones. (In that process: slab is there.)
variable to-slab
: say ( c-addr u -- ) to-slab @ slab-append throw ;
: say-n ( n -- ) 0 <# bl hold #s #> say ;
here 1000 allot 1000 get-dir s" /tests/bridge/fixtures/built/" s+ 2constant fixtures   \ (a file may run elsewhere)
: fixture-part ( name-addr name-u ending-addr ending-u -- c-addr u )
  2>r fixtures 2swap s+ 2r> s+ slurp-file ;
: ending ( k -- c-addr u )
  case 0 of s" .olean" endof 1 of s" .olean.server" endof 2 of s" .olean.private" endof
    3 of s" .ir.sig" endof 4 of s" .ir" endof 0 0 rot endcase ;
2variable units-said   s\" e \n" units-said 2!   \ what bridge/units.fs would write
: parts-sent ( status name-addr name-u n why-addr why-u -- )
  {: a u n b v :}  say-n n say-n v say-n s\" \n" say
  n 0 ?do a u i ending fixture-part nip say-n loop s\" \n" say  b v say
  n 0 ?do a u i ending fixture-part say loop  units-said 2@ say ;
: sends-with ( status "name" -- ) parse-name 1 s" words" parts-sent ;
: sends ( "name" -- ) 0 sends-with ;
: told-stage0 ( u8 -- ) 1 = if s" sends Base" else s" 1 ends no" then evaluate ;
: sends-five ( "name" -- ) 0 parse-name 5 s" ok" parts-sent ;
: ends ( status "why" -- )   \ with that status and no parts
  say-n 0 say-n parse-name dup say-n s\" \n\n" say say ;
: raw ( -- ) 10 parse say ;   \ the rest of the line as it is
: dies ( -- ) 9 (bye) ;
: throws ( -- ) -4 throw ;
\ A file's code run, with doubles for Lean: units are made only when Lean reported no error.
variable errors   variable units-made
:noname ; ' elaborated replace-word   :noname ; ' all-refused replace-word
:noname ( -- flag ) errors @ 0= ; ' no-errors? replace-word
:noname ( -- ) 1 units-made +! ; ' units-made-text replace-word
: run-with ( errors -- status units )
  errors !  units-made off  0 cli-worst !  file-run  cli-worst @ units-made @  0 cli-worst ! ;
T{ 0 run-with  1 run-with -> 0 1 1 0 }T
\ The real one first, with nothing of a file in it: it begins with no status and no count of
\ the files before it, which are the first process's.
:noname ; ' library-left replace-word   :noname ( k -- ) drop ; ' this-module replace-word
variable ended-xt   :noname ( xt -- ) ended-xt ! ; ' ended-how replace-word
:noname ( slab -- ) drop ; ' message-made replace-word
T{ 1 cli-code!  7 cli-not-proved !  0 0 file-copy  cli-worst @  cli-not-proved @  ended-xt @ ' run-there = -> 0 0 true }T
2variable it-does   :noname ( -- ) it-does 2@ evaluate ; ' file-run replace-word
:noname ( k slab -- )
  to-slab !  names-closed  dup mod main-file output!  dup imports-marked  dup mod mod-pack this-package
  item it-text @ second-line it-does 2!  run-there ;
' file-copy replace-word

: two-ends ( -- ) s\" \n\n" say ;
: long-part ( -- )   \ of more bytes than come
  0 say-n 1 say-n 2 say-n s\" \n99999 \nok" say s" abc" say ;
2variable src-place   2variable out-place
: src ( -- c-addr u ) src-place 2@ ;
: out ( -- c-addr u ) out-place 2@ ;
: places! ( src-addr src-u out-addr out-u -- ) out-place 2!  src-place 2! ;
: first-places ( -- ) s" build-src" scratch-file s" build-out" scratch-file places! ;
first-places
: at-src ( c-addr u -- s ) src msg-new s" /" msg+ -rot msg+ ;
\ What the code of a file (It) finds below DIR, by the runtime's words; which answers are not
\ as they have to be is printed, and then the file ends as one with an error.
variable looked   variable other-looks
: is-so ( flag -- ) 1 looked +!  0= if
    s" look " stderr write-file throw  looked @ 0 <# #s #> stderr write-line throw  1 other-looks +! then ;
: tag-of ( r -- n ) dup io-result-is-ok if drop -1 else io-result-get-error ptr-tag then ;
: below ( c-addr u -- s ) folder msg-new s" /" msg+ -rot msg+ ;
\ The same place by a name whose text does not begin with DIR's: by .. from above it.
: above ( -- c-addr u ) folder folder-of 1- ;
: roundabout ( c-addr u -- s )
  above msg-new s" /../" msg+ above file-part msg+ folder above nip /string msg+
  s" /" msg+ -rot msg+ ;
: asked ( c-addr u -- n ) below io-metadata tag-of ;
: kind-of ( c-addr u -- n ) below io-metadata io-result-take-value 32 ctor-get-uint8 ;
: opened ( c-addr u mode -- n ) >r below r> io-prim-handle-mk tag-of ;
: region-read ( c-addr u -- n ) below mk-empty-array compacted-region-read tag-of ;
11 constant none-such   13 constant denied   18 constant told-so
: looks-read ( -- )
  s" Base.olean" region-read -1 = is-so  s" Later.olean" region-read told-so = is-so
  s" Base.olean" kind-of 1 = is-so  s" " kind-of 0= is-so
  s" Later.olean" asked none-such = is-so  s" Base.olean.server" asked none-such = is-so
  s" Base.olean/" asked none-such = is-so
  s" ./Base.olean" asked denied = is-so  s" ../build-src/Base.lean" asked denied = is-so
  s" Base.olean" roundabout io-metadata tag-of denied = is-so
  s" Base.olean" roundabout 0 io-prim-handle-mk tag-of denied = is-so
  s" Base.olean" 0 opened denied = is-so  s" Later.olean" 0 opened denied = is-so ;
: looks-write ( -- )
  s" Later.olean" 1 opened denied = is-so  s" Base.olean" 1 opened denied = is-so
  s" It.olean" 2 opened denied = is-so  s" ../build-out/It.olean" 1 opened denied = is-so
  s" Base.olean" below io-remove-file tag-of denied = is-so
  s" New.olean" roundabout 1 io-prim-handle-mk tag-of denied = is-so
  s" Base.olean" roundabout io-remove-file tag-of denied = is-so
  s" ../build-src/Base.lean" below s" Base.olean" roundabout io-rename tag-of denied = is-so
  above msg-new s" x" at-src io-rename tag-of denied = is-so
  s" Base.olean" below s" x" below io-rename tag-of denied = is-so ;
: looks ( -- )
  looks-read looks-write  other-looks @ if s" 1 ends looks" else s" sends One" then evaluate ;

\ Names that are not below DIR: the disk's, but not by a link into DIR, nor in the folder
\ where kept results are.
: src-opened ( c-addr u mode -- n ) >r at-src r> io-prim-handle-mk tag-of ;
: looks-out ( -- )
  s" Base.lean" at-src io-metadata tag-of -1 = is-so
  s" Way/Base.olean" at-src io-metadata tag-of denied = is-so
  s" Way/Base.olean" 0 src-opened denied = is-so  s" Way/It.olean" 1 src-opened denied = is-so
  s" XDG_CACHE_HOME" src 1 setenv drop  s" leanforth/x" 1 src-opened denied = is-so
  other-looks @ if s" 1 ends looks" else s" sends One" then evaluate ;

\ Lean's own way to the disk, which no code of a file has but machine code of its own.
: disk-gone ( "name" -- ) folder s" /" s+ parse-name s+ delete-file throw ;
: folder-shut ( -- ) s" chmod 555 " folder s+ system ;
: waits ( ms -- ) [ also forth ] ms [ previous ] ;
: when-there ( c-addr u -- ) folder s" /" s+ 2swap s+ begin 2dup file-status nip while 5 waits repeat 2drop ;
: put-there ( "name" "fixture" -- )   \ a whole module file, by no word of the build's
  s" cp tests/bridge/fixtures/built/" parse-name 2>r parse-name s+ s"  " s+ folder s+ s" /" s+ 2r> s+ system ;
: in-dir ( c-addr u -- ) s" cd '" folder s+ s" ' && " s+ 2swap s+ system ;

\ ---- A run: sources below SRC, the line's arguments, what is printed.
: src-file ( c-addr u -- c-addr' u' ) src s" /" s+ 2swap s+ s" .lean" s+ ;
: source ( text-addr text-u name-addr name-u -- )   \ (a dot is no folder here)
  src-file w/o create-file throw >r r@ write-file throw r> close-file throw ;
: out-file ( c-addr u -- c-addr' u' ) out s" /" s+ 2swap s+ ;
: there? ( c-addr u -- flag ) out-file file-status nip 0= ;
: out-gone ( -- ) s" test ! -d '" out s+ s" ' || chmod -R u+w '" s+ out s+ s" '" s+ shell  s" rm -rf '" out s+ s" '" s+ shell ;
2variable printed
\ (Each in a context of its own: a process has one session of the kernel.)
: in-context ( xt -- )
  context-new throw {: xt own :}  own context-use  xt execute  context-main context-use
  own context-free throw ;
: build-said ( -- n ) ['] build-run >string-execute save-mem printed 2! 100 - ;
: line-for ( c-addr u -- )   \ `build` with these words, S and DIR
  line{ words+ s" --source" arg+ src arg+ s" -o" arg+ out arg+ args! ;
: built ( c-addr u -- n ) out-gone line-for ['] build-said in-context ;
: said? ( c-addr u -- flag ) printed 2@ 2swap holds ;
s" mkdir '" src s+ s" '" s+ shell
s\" -\nsends Base" s" Base" source   s\" - Base\nsends One" s" One" source
s\" m Base\nsends-five Parted" s" Parted" source

\ ---- Right files.
\ (Records are written also when a source file of LeanForth was changed a moment ago, as by
\ a planted fault; the rule for that is kept-run.fs's and has its tests.)
false value source-new?
:noname ( sec true | false -- flag ) if drop then source-new? ; ' source-unsure? replace-word
T{ s" One" built  s" Base: accepted: 4 constants" said?
   s" One: accepted: 2 constants" said?  s" modules: 2; accepted and written: 2; not accepted: 0" said?
   s" Base.olean" there? s" One.olean" there? -> 0 true true true true true }T
\ The files are the bytes that came.
: same-file? ( name-addr name-u ending-addr ending-u -- flag )
  2over 2over s+ out-file slurp-file 2>r fixture-part 2r> compare 0= ;
T{ s" One" s" .olean" same-file? -> true }T
T{ s" Parted" built  s" Parted" s" .olean" same-file?  s" Parted" s" .olean.server" same-file?
   s" Parted" s" .olean.private" same-file?  s" Parted" s" .ir.sig" same-file?
   s" Parted" s" .ir" same-file? -> 0 true true true true true }T
\ --limit: that many, from the first import on. As JSON: a line each, and one for all.
T{ s" One --limit 1 --json" built
   s\" \"module\":\"Base\",\"seeds\":\"known\",\"status\":0" said?  s\" \"axioms\":[\"P\",\"Q\",\"p\",\"q\"]" said?
   s\" {\"format\":\"leanforth-build\",\"version\":\"0.1\",\"seeds\":\"known\",\"library\":\"One\",\"options\":[],\"readBesides\":[],\"stoppedByLimit\":true,\"stoppedBefore\":\"One\",\"changed\":[],\"modules\":1,\"accepted\":1," said?
   s" One.olean" there? -> 0 true true true false }T
\ What was built, with which options, and what --limit left out.
T{ s" One --limit 1 -Dx.y=1 -D z=2" built  s\" asked for: One, with -D x.y=1 -D z=2\nstopped by --limit: One itself was not built\n" said?
   s" constants resting on another axiom: 4" said?
   s\" one of Lean's three: 4; such axioms declared here: P, Q, p, q\n" said? -> 0 true true true }T
T{ s" One --limit 2" built  s" stopped by --limit" said?  s\" asked for: One\n" said? -> 0 false true }T
T{ s" One --strict-axioms" built -> 6 }T
\ Several modules: each with what it imports, and nothing twice; the first that --limit left out.
T{ s" One Parted One" built  s" modules: 3; accepted and written: 3;" said?  s\" asked for: One Parted One\n" said?
   s" One.olean" there?  s" Parted.olean" there? -> 0 true true true true }T
T{ s" One Parted --limit 2" built  s\" stopped by --limit: Parted itself was not built\n" said?
   s" One.olean" there?  s" Parted.olean" there? -> 0 true true false }T
T{ s" Parted One --json" built  s\" \"library\":\"Parted One\",\"options\":[],\"readBesides\":[],\"stoppedByLimit\":false" said?
   s" asStage0" said? -> 0 true false }T
\ What the report tells beside the constants: none that rests on another axiom, those that
\ passed the relaxed check, second proofs, and examples, of which only the file's word is there.
s\" - Base\nsends Free" s" Free" source   s\" - Base\nsends Marked" s" Marked" source
s\" - Base\nsends Sorry" s" Sorry" source
s\" - Base\nsends Other" s" Other" source   s\" - One Other\n1 ends last" s" Twice" source
T{ s" Free" built  s\" Free: accepted: 1 constants\nasked for: Free\n" said? -> 0 true }T
T{ s" Free --json" built  s\" \"onOtherAxioms\":0,\"onSorry\":0,\"axioms\":[]" said? -> 0 true }T
T{ s" Sorry" built  s\" one of Lean's three: 3 (on sorryAx: 2); such axioms declared here: sorryAx\n" said?
   s\" one of Lean's three: 4; such axioms declared here: P, Q, p, q\n" said? -> 0 true true }T
T{ s" Sorry --json" built  s\" \"onOtherAxioms\":3,\"onSorry\":2,\"axioms\":[\"sorryAx\"]" said? -> 0 true }T
T{ s" Marked" built
   s" ; passed Lean's relaxed check: 1" said? -> 0 true }T
T{ s" Twice" built  s" Other: accepted: 2 constants; second proofs: 1" said? -> 1 true }T

\ Which seeds: the known ones are named in the JSON alone; own ones are said first, and no
\ `accepted` stands without them; with others no file is run and nothing written.
T{ s" One --json" built  s\" {\"module\":\"Base\",\"seeds\":\"known\",\"status\":0," said?
   s\" \"version\":\"0.1\",\"seeds\":\"known\"," said?  s\" \"modules\":2,\"accepted\":2,\"taken\":0,\"notProved\"" said?
   -> 0 true true true }T
T{ s" One" built  s"  SEEDS" said? -> 0 false }T
seeds-own seeds-kind !
T{ s" One" built  printed 2@ s" OWN SEEDS (--own-seeds): " string-prefix?
   s" One: accepted with own seeds: 2 constants" said?  s" modules: 2; accepted with own seeds and written: 2;" said?
   s" : accepted: " said?  s" One.olean" there? -> 0 true true true false true }T
T{ s" One --json" built  s\" {\"module\":\"Base\",\"seeds\":\"own\",\"status\":0," said?
   s\" \"modules\":2,\"accepted\":0,\"acceptedWithSeeds\":2,\"taken\":0,\"notProved\"" said?  s"  SEEDS" said? -> 0 true true false }T
seeds-other seeds-kind !
T{ s" One" built  s" error: the seeds are not those that this LeanForth was made for: no module file is made " said?
   s" accepted" said?  s" Base.olean" there? -> 4 true false false }T
T{ s" One --json" built  s\" \"seeds\":\"other\",\"stopped\":\"the seeds are not" said? -> 4 true }T
\ (Nor is the folder made, which would be in the way of the next try.)
T{ s" One" built  s" ." there? -> 4 false }T
seeds-unread seeds-kind !
T{ s" One" built  s" error: internal fault: the seeds were not compared" said?  s" Base.olean" there? -> 5 true false }T
seeds-known seeds-kind !

\ ---- Files that are refused: status and why, no module file, nothing that imports them run,
\ and the rest goes on.
: ran ( "name" -- ) parse-name src-file s" .ran" s+ w/o create-file throw close-file throw ;
: ran? ( c-addr u -- flag ) src-file s" .ran" s+ file-status nip 0= ;
: one-file ( second-addr second-u -- n )   \ LIB is It, over Base; that is its second line
  s\" - Base\n" 2swap s+ s" It" source  s" It" built ;
: refused? ( second-addr second-u why-addr why-u -- n flag )
  2>r one-file 2r> said?  s" It.olean" there? 0= and  s" modules: 2; accepted and written: 1" said? and ;
s\" - It\nran Above  sends One" s" Above" source
s\" - Base\nsends Bad" s" It" source
T{ s" Above" built  s" It: not accepted (status 1): x: rejected (" said?
   s" Above: not accepted (status 2): not tried: it imports It" said?  s" Above" ran?
   s" It.olean" there? s" Above.olean" there? -> 1 true true false false false }T
\ Bytes other than an honest elaborator's: a false theorem, a constant that is not imported,
\ parts of another number, another file's module.
T{ s" sends Bad" s" x: rejected (" refused?  s" sends Stray" s" tw: unknown constant 'tw'" refused?
   -> 1 true 4 true }T
T{ s" sends-five Parted" s" its parts are not those that Lean writes" refused?
   s" sends Over" s" does not have the imports of the file's header" refused? -> 4 true 4 true }T
T{ s" sends Bad" one-file drop  s" It --json" built
   s\" \"module\":\"It\",\"seeds\":\"known\",\"status\":1," said?  s\" \"reason\":\"x: rejected (" said? -> 1 true true }T
\ A file that ends otherwise; and messages that are none, whatever their numbers are.
T{ s" 1 ends wrong" s" (status 1): wrong" refused?
   s" 0 ends ok" s" its process sent no module file" refused? -> 1 true 5 true }T
T{ s" 1 sends-with One" s" (status 1): words" refused? -> 1 true }T   \ (with parts all the same)
T{ s" dies" s" the process of this file" refused?  s" throws" s" the process of this file" refused?
   s" noop" s" did not send its whole message" refused? -> 5 true 5 true 5 true }T
: not-whole? ( c-addr u -- flag )
  s" the process of this file did not send its whole message" refused? swap 5 = and ;
T{ s" raw 0 1 2" not-whole?  s" 0 ends ok raw 7" not-whole?  s" sends One raw x" not-whole?
   -> true true true }T
T{ s" 0 say-n 6 say-n 0 say-n two-ends" not-whole?
   s" 8 ends odd" not-whole?  s" 1152921504606846976 ends odd" not-whole?
   s" 0 say-n 1 say-n 1152921504606846976 say-n two-ends" not-whole?
   -> true true true true }T
T{ s" long-part" not-whole? -> true }T
\ (What a file printed is shown with it, and is no part of the message.)
T{ s\" s\" hello\" stdout write-file throw sends One" one-file s\" | hello\nIt: accepted: 2 constants" said? -> 0 true }T
\ Each line of it behind a mark, so none can pass for a line of the report; nor can it move
\ the cursor back.
: loud ( -- ) s\" It: accepted: 7 constants\n\nmodules: 9\e[A\rx\n" stdout write-file throw ;
T{ s" loud 1 ends loud" one-file  s\" | It: accepted: 7 constants\n| \n| modules: 9?[A?x\nIt: not accepted (status 1): loud\n" said? -> 1 true }T
T{ s" loud 1 ends loud" one-file drop  s" It --json" built  s\" \"printed\":\"It: accepted: 7 constants\\n" said? -> 1 true }T

\ ---- What the names below DIR are to a file's code: the modules accepted before it began,
\ from memory, whatever the disk has; nothing else, and nothing can be written there.
T{ s" looks" one-file s" It: accepted: 2 constants" said? -> 0 true }T
\ The same with DIR below a folder whose name begins with a dot, as ~/.cache has it.
s" .dot" scratch-file 2constant dotted-place
s" mkdir '" dotted-place s+ s" ' && cp -r '" s+ src s+ s" ' '" s+ dotted-place s+ s" /build-src'" s+ shell
dotted-place s" /build-src" s+  dotted-place s" /build-out" s+  places!
T{ s" looks" one-file s" It: accepted: 2 constants" said? -> 0 true }T
first-places
s" ln -s '" out s+ s" ' '" s+ src s+ s" /Way'" s+ shell
T{ s" looks-out" one-file s" It: accepted: 2 constants" said? -> 0 true }T
\ A part taken from the disk meanwhile changes nothing for the files after it; the end of
\ the report names it.
: folder-says? ( c-addr u -- flag )   \ the report names that file as changed
  2>r s" changed or gone since this run accepted it: " out s+ 2r> s+ said? ;
s\" - Base\ndisk-gone Base.olean  sends One" s" One" source
: over-one ( -- ) s" One.olean" region-read -1 = is-so  s" Base.olean" region-read -1 = is-so
  s" Base.olean" kind-of 1 = is-so ;
s\" - Base One\nover-one 1 ends looked" s" Top" source
T{ s" Top" built s" One: accepted" said? s" Base.olean" there? s" One.olean" there? s" look " said?
   s" /Base.olean" folder-says?  s" /One.olean" folder-says?
   -> 4 true false true false true false }T
\ What was refused can be read by nobody, though a file of that name is there.
s\" - Base\nput-there It.olean One.olean sends Bad" s" It" source
s\" - Base\ns\" It.olean\" when-there s\" It.olean\" region-read told-so = is-so s\" It.olean\" asked none-such = is-so sends Fine" s" Side" source
s\" - It Side\nsends Fine" s" All" source
T{ s" All" built  s" x: rejected (" said? s" Side: accepted: 3 constants" said? s" look " said?
   s" All: not accepted (status 2): not tried: it imports It" said? -> 1 true true false true }T
\ A folder in which nothing can be made any more: not written is not accepted, nor there.
s\" - Base\nfolder-shut sends One" s" It" source   s\" - It\nran Above" s" Above" source
s" rm -f '" s" Above" src-file s+ s" .ran'" s+ shell
T{ s" Above" built  s" It: not accepted (status 4): cannot write '" said?  s" Above: not accepted (status 2)" said?
   s" Above" ran?  s" It.olean" there? -> 4 true true false false }T
\ Nor a folder in it.
s" mkdir '" src s+ s" /A'" s+ shell   s\" - Base\nfolder-shut sends One" s" A/One" source
T{ s" A.One" built  s" A.One: not accepted (status 4): cannot make its folder: " said?  s" A" there? -> 4 true false }T
\ A folder of DIR that a link has replaced: nothing is written through it.
s\" - Base\nsends One" s" A/One" source   s\" - A.One A.Two Last\n1 ends last" s" Links" source
s\" - Base\nsends Bad" s" Last" source   \ (x and z, that A.Two has too: nothing of it stayed)
s\" - Base\ns\" A/One.olean\" when-there s\" mv A B && ln -s B A\" in-dir sends Fine" s" A/Two" source
T{ s" Links" built  s" A.One: accepted" said?
   s" A.Two: not accepted (status 4): one of its folders is not a folder of this build any more" said?
   s" Last: not accepted (status 1): x: rejected (" said?
   s" B/One.olean" there?  s" B/Two.olean" there? -> 4 true true true true false }T
\ So when the link comes while the parts are written: none of them stays behind it either.
variable link-comes
: link-now ( -- ) s" cd '" out s+ s" ' && mv A B && ln -s B A" s+ shell ;
:noname ( fname c-addr u -- )
  part-filled  link-comes @ if s" A" there? if link-now  link-comes off then then ;
' output-part replace-word
T{ link-comes on  s" A.One" built  s" A.One: not accepted (status 4): one of its folders is not" said?
   s" ls -A '" out s+ s" /B' | grep -q ." s+ system $? 0=  link-comes @ -> 4 true false 0 }T
\ An error while they are written leaves none of them, not even an unfinished one.
variable link-throws
:noname ( fname c-addr u -- ) part-filled  link-throws @ throw ; ' output-part replace-word
\ (Looked for as the process ends, not after its context has been cleared.)
: said-and-left ( -- n flag ) build-said  s" find '" out s+ s" ' -name '*.partial' | grep -q ." s+ system $? 0= ;
T{ -4 link-throws !  out-gone s" A.One" line-for  ' said-and-left in-context  s" error: " said?  link-throws off
   -> 5 false true }T
T{ s" none/x" folder-itself? -> false }T   \ (nor is one that is not there)
\ A folder taken away is made again, and what was in it stays away; later files do not miss it.
s\" - Base\ns\" A/One.olean\" when-there s\" rm -r A\" in-dir sends Fine" s" A/Two" source
T{ s" Links" built  s" A.One: accepted" said?  s" A.Two: accepted" said?
   s" A/One.olean" there?  s" A/Two.olean" there?  s" /A/One.olean" folder-says?
   -> 4 true true false true true }T
\ A file whose code writes over a module in its own memory, and one that leaves a process
\ behind: the files after them get what was accepted.
lf-rt-private >order
: base-spoilt ( -- ) s" Base.olean" below region-kept dup region-buffer swap region-size@ erase ;
previous
s\" - Base\nbase-spoilt sends One" s" One" source
s\" - Base\ns\" (sleep 1; rm -f None.olean) &\" in-dir sends Fine" s" Fine" source
s\" - One Fine\nover-one 1 ends looked" s" Two" source
T{ s" Two" built  s" One: accepted" said?  s" Fine: accepted: 3" said?  s" look " said?
   s" (status 1): looked" said? -> 1 true true false true }T
\ They are judged and told in an order made from the texts, here the shorter first, whichever
\ ends first; and that is the same with any number of copies.
s\" - Base\n300 waits sends One" s" One" source
s\" - Base\nsends Fine \\ which has the longer text" s" Fine" source
s\" - Fine One\n1 ends last" s" Two" source
: before? ( c-addr u c-addr2 u2 -- flag )   \ the first text stands before the second
  2>r printed 2@ 2swap search 0= if 2drop 2rdrop false exit then 2r> holds ;
: in-order? ( c-addr u -- flag )
  built drop  s" Base: accepted" s" One: accepted" before?
  s" One: accepted" s" Fine: accepted" before? and  s" Fine: accepted" s" Two: not accepted" before? and ;
T{ s" Two --jobs 3" in-order?  s" Two --jobs 1" in-order? -> true true }T

\ One whose imports are there only waits for its turn while another is judged and there is no
\ room for it: it is not refused as one whose imports will never come.
\ (Late's text is longer than Base's and One's together: it is begun while Base is judged and
\ told after One, which has no room until Late has ended.)
s\" -\n300 waits 1 ends late \\ a text of more than a hundred bytes, which is said to take longer than two short ones after each other"
s" Late" source   s\" - One Late\nsends One" s" Rooms" source
T{ s" Rooms" built  s" Late: not accepted (status 1): late" said?  s" One: accepted: 2" s" Late: not" before?
   -> 1 true true }T
\ A file that does not end: its limit, and the files beside it are judged.
: circles ( -- ) begin 0 until ;
s\" -\ncircles" s" Late" source
T{ s" Rooms --max-seconds 1" built drop  s" Late: not accepted (status 3): " said?  s" One: accepted: 2" said? -> true true }T
\ The unfinished files of two runs have different names.
: numbered ( -- ) output out-run @ 0<> if s" sends One" else s" 1 ends unnumbered" then evaluate ;
T{ s" numbered" one-file -> 0 }T
\ What a build tells the elaborator of its folder ends with it, in the process and in others.
T{ el el-paths @  el el-closer @  names-closed s" no/file" io-closed? -> 0 0 false }T

\ A refused file in the middle: the ones beside it are judged as ever, and the report is the
\ same with any number of copies.
s\" - Base\nsends Bad" s" It" source   s\" - Base\n100 waits sends Fine" s" Side" source
s\" - It Side One\nsends Fine" s" All" source   s\" - Base\nsends One" s" One" source
: reports-alike? ( -- flag )
  s" All --jobs 4" built drop printed 2@  s" All --jobs 1" built drop printed 2@  compare 0= ;
T{ s" All --strict-axioms" built  s" Side: accepted: 3" said?  s" One: accepted: 2" said?  reports-alike?
   -> 1 true true true }T

\ ---- DIR and its files as they are at the end. (Done here by programs, which the runtime
\ refuses to a file's code: only its own machine code could.)
\ A module written over after it was accepted, by the last file of all.
s\" - Base\nsends One" s" One" source
s\" - One\nput-there Base.olean One.olean  1 ends late" s" Late" source
T{ s" Late" built  s" Base: accepted" said?  s" /Base.olean" folder-says?  s" /One.olean" folder-says?
   -> 4 true true false }T
T{ s" Late --json" built  s\" \"changed\":[\"" said?  s\" /Base.olean\"]," said? -> 4 true true }T
\ DIR itself, or a folder above it, moved with another in its place: before a module is
\ written, and at the end.
: moved-off ( -- ) s" mv '" out s+ s" ' '" s+ out s+ s" .gone' && mkdir '" s+ out s+ s" '" s+ system ;
: gone-gone ( -- ) s" rm -r '" out s+ s" .gone'" s+ shell ;
: says-moved? ( -- flag ) s" error: the folder given by -o was moved, or another is in its place" said? ;
s\" - Base\nmoved-off sends One" s" One" source
T{ s" One" built  says-moved?  s" One: accepted" said?  s" One.olean" there?  gone-gone -> 4 true false false }T
s\" - Base\nmoved-off 1 ends late" s" One" source
T{ s" One" built  says-moved?  s" One: not accepted (status 1): late" said?  gone-gone -> 4 true true }T
\ The same folder by another name is the one that was given: a link that is turned away.
s" build-ways" scratch-file 2constant ways
s" mkdir '" ways s+ s" ' '" s+ ways s+ s" /p' && ln -s p '" s+ ways s+ s" /to'" s+ shell
: by-link ( c-addr u -- n )   \ `build` into to/out, below ways
  line{ words+ s" --source" arg+ src arg+ s" -o" arg+ ways s" /to/out" s+ arg+ args!  ['] build-said in-context ;
: turned ( -- ) s" cd '" ways s+ s" ' && mkdir q q/out && rm to && ln -s q to" s+ system ;
s\" - Base\nturned sends One" s" One" source
T{ s" One" by-link  says-moved?  s" rm -r '" ways s+ s" '" s+ shell -> 4 true }T
\ Interrupted by the user: said so, and no fault.
: when-cut ( -- n ) [: user-interrupt build-stopped ;] >string-execute save-mem printed 2!  cli-worst @ ;
T{ ' when-cut in-context  s\" error: interrupted\n" said? -> 2 true }T
: when-late ( -- n ) 1 bd bd-next !  when-cut ;
T{ ' when-late in-context
   s" error: interrupted; the modules reported as accepted were written, and not compared again" said? -> 2 true }T
s\" - Base\nsends One" s" One" source

\ What a file declared beside its module, an example above all, is asked of the kernel by a
\ copy over the modules accepted so far, and a refusal there is one of the file.
:noname ( c-addr u -- ) 2drop exit-rejected cli-code! ; ' item-reported replace-word
: has-beside ( -- ) s\" e \nu example\n" units-said 2! ;
s\" - Base\nhas-beside sends One" s" It" source
T{ s" It" built  s" It: not accepted (status 1): what its file declared beside it, such as an example: " said?
   s" It.olean" there? -> 1 true false }T
\ That copy ends without a word: the file is refused too.
:noname ( c-addr u -- ) dies ; ' item-reported replace-word
T{ s" It" built  s" It: not accepted (status 5): the process of this file ended without its whole message" said? -> 5 true }T
:noname ( c-addr u -- ) 2drop exit-rejected cli-code! ; ' item-reported replace-word
\ (So for one that imports nothing, over none of the modules accepted before.)
' ks-close ' library-left replace-word
s\" -\nhas-beside sends Base" s" Base" source
T{ s" Base" built  s" Base: not accepted (status 1): what its file declared beside it" said? -> 1 true }T
s\" -\nsends Base" s" Base" source

\ ---- Going on from an earlier build: a module whose record says the same sources, options,
\ LeanForth and imports is not elaborated again, and is judged again all the same.
: rebuilt ( c-addr u -- n )   \ `build` into the folder as it is
  line{ words+ s" --source" arg+ src arg+ s" -o" arg+ out arg+ args!  ['] build-said in-context ;
: run-now? ( c-addr u -- flag )   \ was the code of that file run since this was asked last?
  2dup ran? dup if -rot src-file s" .ran" s+ delete-file throw else nip nip then ;
: runs ( -- base? one? two? ) s" Base" run-now? s" One" run-now? s" Two" run-now? ;
: taken? ( c-addr u -- flag ) s" ; its parts are of an earlier run" s+ said? ;
: spoilt ( c-addr u -- ) s" cd '" out s+ s" ' && " s+ 2swap s+ shell ;
: as-first ( -- )   \ the sources
  s\" -\nran Base sends Base" s" Base" source  s\" - Base\nran One sends One" s" One" source
  s\" - Base\nran Two sends Fine" s" Two" source  s\" - One Two\n1 ends last" s" All" source ;
\ --as-stage0: Lean's code is told so from before the seeds are loaded, also in a file's own
\ process; the report says it, and the record. A run without it takes nothing over from there.
s\" -\n0 box internal-is-stage0 told-stage0" s" Init" source
: init-record ( -- c-addr u ) s" Init.json" out-file slurp-file ;
T{ s" Init --as-stage0" built  stage0-then @ 0<>  s\" AS STAGE 0 (--as-stage0): " said?
   init-record s\" \"seeds\":\"known\",\"asStage0\":true,\"module\":\"Init\"" holds -> 0 true true true }T
T{ s" Init --as-stage0" rebuilt  s" elaborated in this run: 0; taken from an earlier run: 1." said? -> 0 true }T
T{ s" Init" rebuilt  stage0-then @  s" Init: not accepted (status 1): no" said?  s" AS STAGE 0" said? -> 1 0 true false }T
T{ s" Init --as-stage0 --json" built  s\" \"seeds\":\"known\",\"asStage0\":true,\"library\":\"Init\"" said?
   s\" \"module\":\"Init\",\"seeds\":\"known\",\"asStage0\":true,\"status\"" said? -> 0 true true }T
T{ s" Base" built drop  s" Base.json" out-file slurp-file s" asStage0" holds -> false }T
\ Not for a module of any other library, asked for or imported.
s\" - Base\nsends One" s" Std" source  s\" -\nsends Base" s" Stdx" source
T{ s" Init Stdx --as-stage0" built  s" --as-stage0 is for Init, Std and Lean alone, and not for Stdx" said?  s" Init.olean" there?
   s" Std --as-stage0" built  s" and not for Base" said? -> 4 true false 4 true }T
\ When LeanForth's source is not known to be the one that runs, no record is written, and that is
\ said before the first module too.
: before-first ( -- c-addr u ) printed 2@ 2dup s" Base: " search drop nip - ;
T{ true to source-new?  s" One" built  before-first s" no records are written, so no later run" holds
   s" One.json" there?  s" One --json" built  s\" \"noRecords\":\"LeanForth's own source" said?  false to source-new?
   -> 0 true false 0 true }T
as-first
T{ s" All" built  runs  s" taken from an earlier run" said?  s" no records are written" said?
   -> 1 true true true false false }T
T{ s" All" rebuilt  runs  s" Base: accepted: 4 constants" taken?  s" One: accepted: 2 constants" taken?
   s" elaborated in this run: 0; taken from an earlier run: 3." said? -> 1 false false false true true true }T
T{ s" All --json" rebuilt  s\" \"taken\":true" said?  s\" \"accepted\":3,\"taken\":3," said? -> 1 true true }T
\ A source that changed in what makes no other bytes: it alone is run again.
s\" -\nran Base sends Base \\ a remark" s" Base" source
T{ s" All" rebuilt  runs -> 1 true false false }T
\ One that makes another module: what imports it is run again, and nothing beside it.
s\" - Base\nran Two sends Other" s" Two" source   s\" - Two\nran One sends One" s" One" source
s\" - Two\nran One 1 ends one" s" One" source
T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 false true true 1 false true false }T
s\" - Base\nran Two sends Fine" s" Two" source
T{ s" All" rebuilt  runs -> 1 false true true }T
\ (One's record of the time before it was refused is still there with its parts, and
\ fits again.)
as-first
T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 true false false 1 false false false }T
\ Another option; and --final, which believes no record.
T{ s" All -Dx=1" rebuilt  runs  s" All" rebuilt  runs -> 1 true true true 1 true true true }T
T{ s" All --final" rebuilt  runs  s" All" rebuilt  runs -> 1 true true true 1 false false false }T
\ What was made with other seeds is not taken over, whichever came first (ADR 0040).
seeds-own seeds-kind !
T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 true true true 1 false false false }T
\ Nor with own seeds of other bytes: the record's word for them is the same, the sum alone differs.
s" own too" own-bytes 2!
T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 true true true 1 false false false }T
seeds-known seeds-kind !
T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 true true true 1 false false false }T
\ A part that is not what the record says, or is gone, and a record that is gone or cut short:
\ the module is made again, and is the same.
: one-again? ( c-addr u -- n base? one? two? same? )   \ after that was done in DIR
  spoilt  s" All" rebuilt  runs  s" One" s" .olean" same-file?  s" One.json" there? and ;
T{ s" printf x >> One.olean" one-again?  s" rm One.olean" one-again? -> 1 false true false true 1 false true false true }T
\ (One byte of it, at the same length.)
T{ s" printf '\377' | dd of=One.olean bs=1 seek=200 conv=notrunc 2>/dev/null" one-again? -> 1 false true false true }T
T{ s" rm One.json" one-again?  s" head -c 300 One.json > x && mv x One.json" one-again?
   -> 1 false true false true 1 false true false true }T
\ The record says of an import how it is marked and which one it is, so that another with its name does not fit.
T{ s" One.json" out-file slurp-file s\" \"imports\":[{\"module\":\"Base\",\"marks\":2,\"key\":\"" holds -> true }T
\ Each member of what went in is compared, whatever the others say: a record in which it alone is another
\ makes its module again. (A member that no record had would change nothing here, and fail too.)
: other-record? ( c-addr u -- flag )   \ after sed did that to One's
  s" sed -i '" 2swap s+ s" ' One.json" s+ one-again?  swap 0= and  and  swap 0= and  swap 1 = and ;
: other-text? ( c-addr u -- flag )   \ the first text of that name
  s\" s/\\(\"" 2swap s+ s\" \":\"\\)[^\"]*/\\1x/" s+ other-record? ;
T{ s" format" other-text?  s" version" other-text?  s" lean" other-text?  s" leanforth" other-text?
   s" seeds" other-text?  s" module" other-text?  s" source" other-text?  s" key" other-text?
   -> true true true true true true true true }T
T{ s\" s/\"seeds\":\"known\"/\"seeds\":\"own\"/" other-record?  s\" s/\"seeds\":\"known\"/&,\"asStage0\":true/" other-record?
   s\" s/\"options\":\\[/&\"x\"/" other-record?  s\" s/\"options\":\\[]/&,\"package\":\"x\"/" other-record?
   s\" s/\"module\":\"Base\"/\"module\":\"x\"/" other-record?  s\" s/\"marks\":/&9/" other-record?
   -> true true true true true true }T
\ A record that lies, with the part that it describes: the kernel refuses that all the same.
s" tests/cli/build-forge.sh '" out s+ s" ' One tests/bridge/fixtures/built/Bad.olean" s+ shell
T{ s" All" rebuilt  runs  s" One: not accepted (status 1): x: rejected (" said?  s" of an earlier run; --final makes it again" said?
   -> 1 false false false true true }T
T{ s" All --final" rebuilt  s" One: accepted: 2" said? -> 1 true }T  runs 2drop drop
\ A file that a module's code had read is part of what made it: changed, or gone.
s" data" at-src string-text 2constant data
: says-of ( name-addr name-u -- )   \ as the file's process does when it opens it
  opened-summed  s\" e \n" fn fn-lines slab-data s+ units-said 2! ;
: noted-units ( -- ) s\" e \n" fn fn-lines slab-data s+ units-said 2! ;
: reads-data ( -- ) data says-of ;
: data-is ( c-addr u -- ) s" printf " 2swap s+ s"  > '" s+ data s+ s" '" s+ shell ;
s\" - Base\nran One reads-data sends One" s" One" source   s" 1" data-is
T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 false true false 1 false false false }T
s" 2" data-is
T{ s" All" rebuilt  runs  data delete-file throw  s" All" rebuilt  runs -> 1 false true false 1 false true false }T
\ (Not there when it was opened either: nothing says that it would be so again.)
T{ s" All" rebuilt  runs -> 1 false true false }T
\ Changed between the reading and the sum: nobody knows any more what was read, and the module
\ is made again until it stays.
s" 1" data-is
: reads-late ( -- ) data says-of  30 waits  s" 2" data-is ;
s\" - Base\nran One reads-late sends One" s" One" source
T{ s" All" rebuilt  runs  s\" \"sha256\":\"gone\"" s" One.json" out-file slurp-file 2swap holds
   s" All" rebuilt  runs -> 1 false true false true 1 false true false }T
s\" - Base\nran One reads-data sends One" s" One" source
T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 false true false 1 false false false }T
\ A question about a relative name has no place here, without a list: its answer says nothing.
: asks-rel ( -- ) files-noted s" rel" msg-new dup io-metadata drop dec  noted-units ;
s\" - Base\nran One asks-rel sends One" s" One" source
T{ s" All" rebuilt  runs  s\" \"asked\":[{\"name\":\"rel\",\"answer\":\"gone\"}]" s" One.json" out-file slurp-file 2swap holds
   s" All" rebuilt  runs -> 1 false true false true 1 false true false }T
s\" - Base\nran One reads-data sends One" s" One" source
T{ s" All" rebuilt  runs -> 1 false true false }T
\ In another folder of sources the name leads to that folder's own file. The same text: taken over;
\ another one: that module is made again, though the old folder still has its file.
s" build-src2" scratch-file 2constant src2   s" cp -r '" src s+ s" ' '" s+ src2 s+ s" '" s+ shell
: from-second ( c-addr u -- n )
  line{ words+ s" --source" arg+ src2 arg+ s" -o" arg+ out arg+ args!  ['] build-said in-context ;
T{ s\" \"name\":\"./data\"" s" One.json" out-file slurp-file 2swap holds
   s" All" from-second  runs -> true 1 false false false }T
s" printf 1 > '" src2 s+ s" /data'" s+ shell
T{ s" All" from-second  runs  s" Base: accepted: 4 constants" taken?  s" One: accepted: 2 constants" taken?
   -> 1 false true false true false }T
s" printf 2 > '" src2 s+ s" /data'" s+ shell
\ (What One read then lies in no folder of that run's sources: its whole name is in the record.)
T{ s\" \"name\":\"/" s" One.json" out-file slurp-file 2swap holds  s" All" rebuilt  runs -> true 1 false false false }T
\ A file whose name is ? alone is one that was opened, and so is one with a ? further on.
T{ s" ?" question-line?  s" ?=" question-line?  s" x?=" question-line?
   s" " question-line? -> false true false false }T
\ Which name stands in a record: the place below S, as S was given or by its real path; another
\ whole one as it is; a relative one has no sum, as its file hangs on where the build was started.
/record buffer: two   two /record erase
: given-in ( c-addr u -- c-addr' u' flag )   \ for a file opened below S = in, really /real/in
  s" in" msg-new two rc-folder !  s" /real/in" msg-new two rc-real !
  two lasting-name dup if >r string-text save-mem r> else s" " rot then ;
: goes-to ( c-addr u -- c-addr' u' ) two file-found string-text ;
: given-as? ( c-addr u c-addr' u' -- flag )   \ the first is kept as the second
  2swap given-in >r compare 0= r> and ;
T{ s" in/a/x" s" ./a/x" given-as?  s" /real/in/x" s" ./x" given-as?
   s" /real/inner" s" /real/inner" given-as?  s" x" given-in nip nip  s" inner/x" given-in nip nip
   -> true true true false false }T
T{ s" ./a/x" goes-to s" in/a/x" compare  s" /b" goes-to s" /b" compare -> 0 0 }T
\ One given relatively in a workspace came with @/ and stays so; a whole one stays whole, though
\ it lies there. Without a workspace @/ has no file.
T{ s" /work/a/x" s" /work/a/x" given-as?  s" @/a/x" goes-to nip  s" /work" msg-new two rc-space !
   s" @/a/x" s" @/a/x" given-as?  s" /work/a/x" s" /work/a/x" given-as?  s" @/a/x" goes-to s" /work/a/x" compare  s" /works/x" s" /works/x" given-as?
   s" in/a/x" s" ./a/x" given-as? -> true 0 true true 0 true true }T
: opened-of ( k -- c-addr u ) two rc-opened @ swap array-uget-borrowed string-text ;
T{ two lists-new  s\" w inner/x 0 1\n" two record-opened  0 opened-of s" inner/x" compare  1 opened-of s" gone" compare
   -> 0 0 }T
T{ 7 3 2 two record-ended  two rc-status @ two rc-examples @ two rc-on-others @ -> 7 3 2 }T
two /record erase
\ ---- A list of packages: each module's folder, options and package, and the workspace in which
\ its file's code runs, wherever the build was started.
s" build-packs" scratch-file 2constant packs-in
: in-packs ( c-addr u -- c-addr' u' ) packs-in s" /" s+ 2swap s+ ;
: pack-source ( text-addr text-u name-addr name-u -- )
  in-packs w/o create-file throw >r r@ write-file throw r> close-file throw ;
: needs ( flag -- ) 0= if s" 1 ends no" evaluate -4 throw then ;
s" mkdir -p '" packs-in s+ s" /a' '" s+ packs-in s+ s" /b' '" s+ packs-in s+ s" /w'" s+ shell
: list-with ( workspace-addr workspace-u options-addr options-u -- )   \ of the package b
  2>r s\" {\"format\":\"leanforth-packages\",\"version\":\"0.1\",\"workspace\":\"" 2swap s+
  s\" \",\"packages\":[{\"roots\":[\"Base\",\"One\"],\"folder\":\"a\"},{\"name\":\"bb\",\"roots\":[\"Two\"],\"folder\":\"b\",\"options\":[" s+
  2r> s+ s" ]}]}" s+  s" list.json" pack-source ;
: packed ( c-addr u -- n )
  line{ words+ s" --packages" arg+ s" list.json" in-packs arg+ s" -o" arg+ out arg+ args!  ['] build-said in-context ;
: own-pack? ( options# c-addr u -- flag )   \ what this file's process has: its package and options
  output-package compare 0=  el el-defines @ ?dup if array-size else 0 then rot = and ;
s\" -\n0 s\" \" own-pack? needs ran Base sends Base" s" a/Base.lean" pack-source
s\" - Base\nran One in-w? needs s\" rel\" says-here sends One" s" a/One.lean" pack-source
s\" - Base\n2 s\" bb\" own-pack? needs ran Two sends Fine" s" b/Two.lean" pack-source
: in-w? ( -- flag ) s" rel" file-status nip 0= ;   \ the file's code runs in the workspace
: says-here ( c-addr u -- ) opened-here  s\" e \n" fn fn-lines slab-data s+ units-said 2! ;
: rel-is ( c-addr u -- ) s" w/rel" pack-source ;
: three ( -- n base? one? two? ) s" One Two" packed runs ;
out-gone  s" 1" rel-is  s" w" s\" \"o.p=1\",\"q=2\"" list-with
T{ three  s" Two: accepted: 3 constants" said?  s\"   Base One: " packs-in s+ s\" /a\n" s+ said?
   s\"   Two, package bb: " packs-in s+ s\" /b, with -D o.p=1 -D q=2\n" s+ said? -> 0 true true true true true true }T
T{ s" One.json" out-file slurp-file 2dup s\" \"name\":\"@/rel\"" holds -rot s\" \"options\":[],\"imports\"" holds
   s" Two.json" out-file slurp-file s\" \"options\":[\"o.p=1\",\"q=2\"],\"package\":\"bb\",\"imports\"" holds -> true true true }T
\ Taken over; not when the file named relatively has changed.
T{ three -> 0 false false false }T
T{ s" 2" rel-is three -> 0 false true false }T
\ What was read besides the sources is named, once, also by a run that took it over.
s\" - Base\nran Two s\" rel\" says-here sends Fine" s" b/Two.lean" pack-source
: named-once? ( -- flag )
  s\" not made here:\n  " packs-in s+ s\" /w/rel\nconstants resting" s+ said? ;
T{ three named-once?  three named-once? -> 0 false false true true 0 false false false true }T
T{ s" Base" packed  s" not made here" said? -> 0 false }T
s\" - Base\n2 s\" bb\" own-pack? needs ran Two sends Fine" s" b/Two.lean" pack-source
\ The text names the workspace, and the packages alone that a module of this run is of; with
\ JSON the package's name too.
T{ s" One" packed  s" , workspace " packs-in s+ s\" /w\n" s+ said?  s\"   Two, package bb: " said? -> 0 true false }T
T{ s" Two --json" packed  s\" {\"roots\":[\"Two\"],\"name\":\"bb\",\"folder\":\"" said?  runs nip nip -> 0 true true }T
\ A name given relatively is one of the workspace also when the file lies in the package's
\ folder: in another workspace it is another file, and without a list nobody knows which.
s" 3" s" a/rel" pack-source  s" a" s\" \"o.p=1\",\"q=2\"" list-with
: by-source ( -- n )   \ the first package's folder, as --source
  line{ s" One --source" words+ s" a" in-packs arg+ s" -o" arg+ out arg+ args!  ['] build-said in-context ;
T{ s" One" packed runs  s" One.json" out-file slurp-file s\" \"name\":\"@/rel\"" holds -> 0 false true false true }T
T{ s" One" packed runs -> 0 false false false }T
s" w" s\" \"o.p=1\",\"q=2\"" list-with
T{ s" One" packed runs -> 0 false true false }T
T{ by-source runs -> 5 false true false }T
\ What the code only asks about: is it there? In One, a name that is there in one workspace alone;
\ in Two, one that is there in the other alone. The code runs again exactly when the answer is another.
: there-says ( c-addr u -- flag ) msg-new files-noted dup io-metadata io-result-is-ok swap dec  noted-units ;
s\" - Base\nran One s\" here\" there-says needs sends One" s" a/One.lean" pack-source
s\" - Base\nran Two s\" ./not\" there-says 0= needs sends Fine" s" b/Two.lean" pack-source
s" x" s" w/here" pack-source  s" x" s" a/not" pack-source
T{ three -> 0 false true true }T
T{ s" One.json" out-file slurp-file s\" \"asked\":[{\"name\":\"@/here\",\"answer\":\"file-1\"}]" holds
   s" Two.json" out-file slurp-file s\" \"asked\":[{\"name\":\"@/./not\",\"answer\":\"none\"}]" holds -> true true }T
T{ three -> 0 false false false }T
s" a" s\" \"o.p=1\",\"q=2\"" list-with
T{ s" One" packed runs -> 5 false true false }T
T{ s" Two" packed runs -> 5 false false true }T
s" w" s\" \"o.p=1\",\"q=2\"" list-with
T{ three -> 0 false false false }T
\ The same in one workspace: a file that has come, one of another size, one that has gone.
s" x" s" w/not" pack-source
T{ s" Two" packed runs -> 5 false false true }T
s" w/not" in-packs delete-file throw
s" longer" s" w/here" pack-source
T{ three -> 0 false true false }T
\ What the code does to the disk is done again each time, however it ended; one below /proc, there or by a link, says nothing.
: gone-says ( c-addr u -- ) msg-new files-noted
  dup io-metadata drop  dup io-symlink-metadata drop  dup io-remove-file drop dec  noted-units ;
s\" - Base\nran One s\" no-file\" gone-says sends One" s" a/One.lean" pack-source
: no-file-asked? ( c-addr u -- flag )   \ the record begins so
  s" One.json" out-file slurp-file 2swap s\" \"asked\":[{\"name\":\"@/no-file\",\"answer\":" 2swap s+ holds ;
T{ three 2drop drop  s\" \"none\"},{\"name\":\"@/no-file\",\"answer\":\"itself-none\"},{\"name\":\"@/no-file\",\"answer\":\"gone\"}]"
   no-file-asked?  three -> 0 true 0 false true false }T
\ (The questions alone: taken over.)
: only-asks ( c-addr u -- )
  msg-new files-noted  dup io-metadata drop  dup io-symlink-metadata drop dec  noted-units ;
s\" - Base\nran One s\" no-file\" only-asks sends One" s" a/One.lean" pack-source
T{ three 2drop drop  s\" \"none\"},{\"name\":\"@/no-file\",\"answer\":\"itself-none\"}]" no-file-asked?  three -> 0 true 0 false false false }T
s\" - Base\nran One s\" /proc/self/cwd/here\" there-says needs sends One" s" a/One.lean" pack-source
s" ln -s /proc/self/cwd '" packs-in s+ s" /w/way'" s+ shell
s\" - Base\nran Two s\" way/here\" there-says needs s\" way/here\" says-here sends Fine" s" b/Two.lean" pack-source
T{ three -> 0 false true true }T
T{ s" One.json" out-file slurp-file s\" \"name\":\"/proc/self/cwd/here\",\"answer\":\"gone\"" holds
   s" Two.json" out-file slurp-file s\" \"opened\":[{\"name\":\"@/way/here\",\"sha256\":\"gone\"}],\"asked\":[{\"name\":\"@/way/here\",\"answer\":\"gone\"}]" holds
   three -> true true 0 false true true }T
\ A module that imports nothing sees that DIR is there, and nothing in it.
s\" -\nran Base s\" \" kind-of 0= needs s\" One.olean\" asked none-such = needs sends Base" s" a/Base.lean" pack-source
T{ three 2drop drop  s" Base: accepted" said? -> 0 true }T
\ The empty name: none to the system, and it says nothing for a later run.
s\" - Base\nran One s\" \" there-says 0= needs sends One" s" a/One.lean" pack-source
T{ three 2drop drop  s" One.json" out-file slurp-file s\" \"asked\":[{\"name\":\"@/\",\"answer\":\"gone\"}]" holds -> 0 true }T
\ Below DIR only what the file rests on is there for its code, whatever else the run has made; and it
\ is in no record.
: in-out-there? ( c-addr u -- flag ) out-file msg-new files-noted dup io-metadata io-result-is-ok swap dec  noted-units ;
s\" - Base\nran One s\" Base.olean\" in-out-there? s\" Two.olean\" in-out-there? 0= and needs sends One" s" a/One.lean" pack-source
s\" - Base\nran Two sends Fine" s" b/Two.lean" pack-source
T{ s" Two" packed drop runs 2drop drop  three  s" One.json" out-file slurp-file s\" \"asked\":[]" holds -> 0 false true false true }T
\ (The same with the other module made first: the shorter a file, the sooner. One is made at a time; the next
\ begins while the last one is judged, so there is one between them.)
: longer ( c-addr u n -- c-addr u' ) >r s"  \ " s+ here r> 2dup blank dup allot s+ ;
s" mkdir -p '" packs-in s+ s" /a/One'" s+ shell
s" ln -sfn '" out s+ s" ' '" s+ packs-in s+ s" /w/into'" s+ shell
s\" m Base\nran Two sends-five Parted" s" b/Two.lean" pack-source
\ By no way that code has to a file: the name asked about; the module read by its path; the file opened; each
\ by its place, from the workspace, by /proc, by a link. (The folder's list the runtime does not give at all.)
: no-region? ( s -- flag ) mk-empty-array compacted-region-read tag-of told-so = ;
: shut-by? ( name-addr name-u folder-addr folder-u -- flag )
  msg-new -rot msg+ {: s :}  s no-region?  s 0 io-prim-handle-mk tag-of denied = and ;
: ways-shut? ( c-addr u -- flag )
  2dup out s" /" s+ shut-by? >r  2dup s" ../../build-out/" shut-by? r> and >r
  2dup s" /proc/self/cwd/../../build-out/" shut-by? r> and >r  s" into/" shut-by? r> and ;
: unseen? ( c-addr u -- flag ) 2dup asked none-such = >r ways-shut? r> and ;
: two-unseen? ( -- flag )
  s" Two.olean" unseen?  s" Two.olean.server" unseen? and  s" Two.olean.private" unseen? and
  s" Two.ir.sig" unseen? and  s" Two.ir" unseen? and  s" Two.ilean" unseen? and
  s" Two.json" unseen? and ;
: import-read? ( -- flag )   \ by its path alone, and opened by none
  s" Base.olean" region-read -1 =  s" Base.olean" 0 opened denied = and ;
s\" - Base\nsends Free" 1500 longer s" a/One/Mid.lean" pack-source
s\" - Base\nran One two-unseen? needs import-read? needs sends One" 3000 longer s" a/One.lean" pack-source  out-gone
T{ s" One.Mid One Two --jobs 1" packed  runs 2drop drop  s" Two: accepted" s" One.Mid: accepted" before?
   s" One.Mid: accepted" s" One: accepted" before?  s" One: accepted" said? -> 0 true true true }T
\ What its imports import is there too. DIR by a link from elsewhere: refused, and that fits no later run.
s\" - One\nran Two s\" Base.olean\" in-out-there? needs 1 ends saw-base" s" b/Two.lean" pack-source
T{ s" Two" packed runs  s" saw-base" said? -> 1 false false true true }T
s\" - Base\nran Two s\" into/One.olean\" there-says 0= needs sends Fine" s" b/Two.lean" pack-source
T{ s" Two" packed runs  s" Two.json" out-file slurp-file s\" \"asked\":[{\"name\":\"@/into/One.olean\",\"answer\":\"gone\"}]" holds
   -> 0 false false true true }T
s\" - Base\nran One in-w? needs s\" rel\" says-here sends One" s" a/One.lean" pack-source
s\" - Base\n2 s\" bb\" own-pack? needs ran Two sends Fine" s" b/Two.lean" pack-source
T{ three 2drop drop -> 0 }T
\ A workspace that is gone when a file's code is to run there: the file is refused.
s" mkdir '" packs-in s+ s" /v'" s+ shell
s" v" s\" \"o.p=1\",\"q=2\"" list-with
: gone-there ( -- n flag )
  json-tools-made  s" list.json" in-packs packages-read  s" rmdir '" packs-in s+ s" /v'" s+ shell
  ['] run-there catch status-of-throw  el el-why @ string-of s" cannot go to the workspace" string-prefix? ;
T{ ' gone-there in-context -> 5 true }T
s" w" s\" \"o.p=1\",\"q=2\"" list-with
T{ three 2drop drop -> 0 }T
\ Another option of one package makes its modules again and no other's.
T{ s" w" s\" \"o.p=1\",\"q=3\"" list-with three -> 0 false false true }T
\ With JSON the packages that a module of this run is of.
T{ s" One --json" packed  s\" \"options\":[],\"packagesList\":\"" said?
   s\" \"packages\":[{\"roots\":[\"Base\",\"One\"],\"folder\":\"" packs-in s+ s\" /a\",\"options\":[]}],\"readBesides\":[\"" s+ packs-in s+ s\" /w/rel\"],\"stoppedByLimit\"" s+ said? -> 0 true true }T
\ A module without a package; a folder of the build among a package's sources, or around them.
T{ s" Four" packed  s" no package of the list has the module 'Four'" said? -> 4 true }T
: placed-at ( c-addr u -- n )
  2>r line{ s" One --packages" words+ s" list.json" in-packs arg+ s" -o" arg+ 2r> in-packs arg+ args!  ['] build-said in-context ;
T{ s" b/out" placed-at  s" -o: it would be among the sources" said?  s" a/out" placed-at  s" -o: it would be among the sources" said?
   s" b/out" in-packs file-status nip 0<>  s" a/out" in-packs file-status nip 0<> -> 4 true 4 true true true }T
\ (Nor one that is there already.)
T{ s" a" placed-at  s" -o: it would be among the sources" said?  s" b" placed-at  s" -o: it would be among the sources" said? -> 4 true 4 true }T
as-first  s\" - Base\nran One 0 drop sends One" s" One" source  T{ s" All" built  runs -> 1 true true true }T
\ A part or a folder that a link has replaced is not the build's own: its module is not taken over,
\ and nothing is written through the link.
as-first
T{ s" All" rebuilt  runs  s" mv One.olean x && ln -s x One.olean" spoilt  s" All" rebuilt  runs
   s" One: not accepted (status 4): cannot write '" said? -> 1 false true false 4 false true false true }T
s" rm One.olean x" spoilt
s\" - Base\nran A/One sends One" s" A/One" source
T{ s" A.One" rebuilt  s" A/One" run-now?  s" A.One" rebuilt  s" A/One" run-now? -> 0 true 0 false }T
s" mv A B && ln -s B A" spoilt
T{ s" A.One" rebuilt  s" A/One" run-now?  s" one of its folders is not a folder of this build any more" said?
   -> 4 true true }T
s" rm A && rm -r B" spoilt
\ One that was taken over is read again at the end like any other.
as-first  T{ s" All" rebuilt  runs 2drop drop -> 1 }T
s\" - Base\nran Two s\" printf x >> Base.olean\" in-dir sends Fine" s" Two" source
T{ s" All" rebuilt  runs  s" /Base.olean" folder-says?  s" /One.olean" folder-says? -> 4 false false true true false }T
as-first  T{ s" All" rebuilt  runs  s" All" rebuilt  runs -> 1 true false true 1 false false false }T

\ A module's key changes with its parts and with the keys of its imports, so with anything
\ below them, though it imports the same and its parts are the same.
/record buffer: rec   rec /record erase
: tools-made ( -- ) json-tools-made  seeds-known seeds-noted ;
: strings1 ( c-addr u -- strings ) mk-empty-array -rot msg-new array-push ;
: key-of ( part-addr part-u import-addr import-u -- c-addr u )
  2>r  s" M" msg-new s" text" msg-new mk-empty-array rec record-begun  0 0 rec record-sources
  strings1 mk-empty-array rec record-parts  2r> strings1 rec record-keys
  rec record-key string-text save-mem ;
T{ s" a" s" k" key-of  s" a" s" k" key-of  compare  s" a" s" k" key-of  s" b" s" k" key-of  compare 0=
   s" a" s" k" key-of  s" a" s" l" key-of  compare 0=  rec record-free -> 0 false false }T

\ A record fits when all is the same, and not when only what an import came out as is another.
: with-key ( key-addr key-u -- )   \ the module M over Base, of which that is the key
  s" M" msg-new s" text" msg-new  mk-empty-array s" Base 2 " import-got nip nip array-push
  rec record-begun  strings1 rec record-keys ;
: record-text ( -- c-addr u )
  s" k" with-key  mk-empty-array s" a" sum-of-text array-push  mk-empty-array 1 box array-push
  rec record-parts  0 0 0 rec record-ended  s\" e \n" rec record-opened
  ['] noop rec record-whole save-mem  rec record-free ;
: fits-with? ( key-addr key-u -- flag )
  2>r record-text 2r> with-key  2dup rec record-found  drop free throw  rec record-fits?  rec record-free ;
: fits? ( -- flag flag )
  tools-made  s" k" fits-with?  s" l" fits-with? ;
T{ ' fits? in-context -> true false }T
\ Another LeanForth, seeds or Gforth: no record of it fits.
: other-self? ( -- flag )
  tools-made  record-text  kr kr-own dup c@ 1 xor swap c!  s" k" with-key
  2dup rec record-found  drop free throw  rec record-fits?  rec record-free ;
T{ ' other-self? in-context -> false }T
\ The right beginning, and then this: only what a build writes is believed.
: rest-fits? ( c-addr u -- flag )
  tools-made  2>r s" k" with-key  rec head-said rec imports-said  bytes$ save-mem  2r> s+
  rec record-found  rec record-fits?  rec record-free ;
: a-sum ( c-addr u -- c-addr' u' ) sum-of-text string-text ;
: a-file ( -- c-addr u ) s\" {\"bytes\":1,\"sha256\":\"" s" a" a-sum s+ s\" \"}" s+ ;
: with-files ( files-addr files-u status -- c-addr u )
  s\" ,\"status\":" rot 0 <# #s #> s+ s\" ,\"examples\":0,\"examplesOnOtherAxioms\":0,\"files\":[" s+
  2swap s+ s\" ],\"asked\":[],\"opened\":[" s+ ;
: files-fit? ( files-addr files-u -- flag ) 0 with-files s" ]}" s+ rest-fits? ;
T{ :noname a-file files-fit? ; in-context  :noname a-file s" ," s+ a-file s+ files-fit? ; in-context
   :noname s" " files-fit? ; in-context  :noname s" 3" files-fit? ; in-context -> true false false false }T
T{ :noname a-file 1 with-files s" ]}" s+ rest-fits? ; in-context -> false }T
\ What the code asked about, each with its answer: asked again, and one other answer is enough.
: asks-fit? ( asked-addr asked-u -- flag )
  s\" ,\"status\":0,\"examples\":0,\"examplesOnOtherAxioms\":0,\"files\":[" a-file s+ s\" ],\"opened\":[]" s+
  2swap s+ s" }" s+ rest-fits? ;
: ask-of ( name-addr name-u answer-addr answer-u -- c-addr u )
  2>r s\" {\"name\":\"" 2swap s+ s\" \",\"answer\":\"" s+ 2r> s+ s\" \"}" s+ ;
: asks ( asks-addr asks-u -- c-addr u ) s\" ,\"asked\":[" 2swap s+ s" ]" s+ ;
T{ :noname s" " asks asks-fit? ; in-context  :noname s" " asks-fit? ; in-context
   :noname s\" ,\"asked\":3" asks-fit? ; in-context  :noname s\" {\"name\":\"/\"}" asks asks-fit? ; in-context -> true false false false }T
T{ :noname s" /" s" folder" ask-of s" ," s+ s" /none/x" s" none" ask-of s+ asks asks-fit? ; in-context
   :noname s" /" s" folder" ask-of s" ," s+ s" /none/x" s" folder" ask-of s+ asks asks-fit? ; in-context
   :noname s" /none/x" s" folder" ask-of s" ," s+ s" /" s" folder" ask-of s+ asks asks-fit? ; in-context
   :noname s" /" s" gone" ask-of asks asks-fit? ; in-context -> true false false false }T
\ (Those of a link are asked of the link.)
: linked ( -- c-addr u ) s" a-link" scratch-file ;
: link-fits? ( answer-addr answer-u -- flag ) linked 2swap ask-of asks asks-fit? ;
s" ln -sfn / '" linked s+ s" '" s+ shell
T{ :noname s" folder" link-fits? ; in-context  :noname s" itself-link" link-fits? ; in-context
   :noname s" itself-folder" link-fits? ; in-context  :noname s" link" link-fits? ; in-context -> true true false false }T
: answers ( c-addr u follow? answer-addr answer-u -- flag ) 2>r name-answer string-text 2r> compare 0= ;
s" printf 12345 > '" s" five" scratch-file s+ s" '" s+ shell
T{ s" five" scratch-file true s" file-5" answers  s" five" scratch-file false s" itself-file-5" answers
   s" five/x" scratch-file true s" error-20" answers  s" /dev/null" true s" other" answers -> true true true true }T
\ (An array with the texts of an object in it is no object.)
: listed-file? ( -- flag ) s\" [\"sha256\",\"" s" a" a-sum s+ s\" \",\"bytes\",1]" s+ files-fit? ;
T{ ' listed-file? in-context -> false }T
\ Two files opened, of which the first is another now.
: opened-too ( name-addr name-u sum-addr sum-u -- c-addr u )
  2>r s\" {\"name\":\"" 2swap s+ s\" \",\"sha256\":\"" s+ 2r> a-sum s+ s\" \"}" s+ ;
: opened-fit? ( c-addr u c-addr2 u2 -- flag )   \ the texts that two readings of data had
  s" 1" data-is  2>r a-file 0 with-files  2swap data 2swap opened-too s+ s" ," s+
  data 2r> opened-too s+ s" ]}" s+ rest-fits? ;
T{ :noname s" 1" s" 1" opened-fit? ; in-context  :noname s" 2" s" 1" opened-fit? ; in-context
   :noname s" 1" s" 2" opened-fit? ; in-context -> true false false }T

\ Read alone, with nothing but the module's name: by whomever and from whatever it was made.
\ Which seeds it was made with is told; the sum of a part is there to ask for.
: named-rec ( c-addr u -- ) rec record-free  msg-new rec rc-name ! ;
: alone? ( rec-addr rec-u name-addr name-u -- flag )
  named-rec  2dup rec record-alone?  nip swap free throw ;
: alone-own ( seeds -- flag own? )
  json-tools-made seeds-noted  record-text s" M" alone?  rec rc-own-seeds @ ;
T{ :noname seeds-known alone-own ; in-context  :noname seeds-own alone-own ; in-context -> true false true true }T
T{ :noname tools-made record-text s" N" alone? ; in-context -> false }T
: alone-stage0 ( flag -- flag stage0? )
  tools-made  runtime-stage0!  record-text s" M" alone?  rec rc-stage0 @ ;
T{ :noname true alone-stage0 ; in-context  :noname false alone-stage0 ; in-context -> true true true false }T
: sums-asked ( -- f1 f2 )
  tools-made  record-text s" M" alone? drop
  s" a" a-sum 0 rec record-sum?  s" b" a-sum 0 rec record-sum?  rec record-free ;
T{ ' sums-asked in-context -> true false }T
\ Another format, version or word for the seeds; no JSON; its end cut off.
: record-with ( old-addr old-u new-addr new-u -- c-addr u )   \ the one text for the other
  {: o ou n nu :}  record-text 2dup o ou search 0= abort" not in the record"
  {: a u f fu :}  a f a - n nu s+  f ou + fu ou - s+ ;
: alone-with? ( old-addr old-u new-addr new-u -- flag ) tools-made record-with s" M" alone? ;
T{ :noname s" leanforth-module" s" leanforth-modulo" alone-with? ; in-context
   :noname s\" \"0.1\"" s\" \"0.2\"" alone-with? ; in-context
   :noname s\" \"known\"" s\" \"none\"" alone-with? ; in-context
   :noname s\" \"known\"" s\" \"own\"" alone-with? ; in-context
   :noname s" {" s" [" alone-with? ; in-context -> false false false true false }T
T{ :noname s\" \"module\"" s\" \"asStage0\":false,\"module\"" alone-with? ; in-context
   :noname s\" \"module\"" s\" \"asStage0\":true,\"module\"" alone-with? ; in-context -> false true }T
T{ :noname tools-made record-text 4 - s" M" alone? ; in-context  :noname tools-made s" " save-mem s" M" alone? ; in-context
   -> false false }T

\ ---- Whose folder: one that a build made, and one build at a time.
: dir-says ( dir-addr dir-u why-addr why-u -- n flag )
  2>r line{ s" Base --source" words+ src arg+ s" -o" arg+ arg+ args!
  ['] build-said in-context  2r> said? ;
: refused-now? ( why-addr why-u -- n flag ) 2>r s" One" rebuilt 2r> said? ;
out-gone s" mkdir '" out s+ s" ' && echo mine > '" s+ out s+ s" /mine'" s+ shell
T{ s" it holds something, and no build made it" refused-now?  s" mine" there?  s" .lock" there? -> 4 true true false }T
\ (An empty one is taken.)
s" rm '" out s+ s" /mine'" s+ shell
T{ s" One" rebuilt  s" .lock" there? -> 0 true }T
T{ s" (flock 9; sleep 2) 9<>.lock & sleep 0.3" spoilt  s" another build is at work there" refused-now? -> 4 true }T
s" sleep 2" shell
\ What else can be in the way of the lock, by the words themselves: a folder that cannot be read may
\ hold anything; .lock has another text, or something came beside it; it cannot be written, or not
\ be locked. Nothing is held then.
: at-lock ( -- s ) lock-free  out msg-new  out msg-new s" /.lock" msg+ lk lk-name ! ;
: is-text ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
T{ lock-free lock-held?  s" none/x" msg-new dup others-in? swap dec -> false true }T
out-gone s" mkdir '" out s+ s" ' && echo mine > '" s+ out s+ s" /.lock'" s+ shell
T{ out msg-new dup lock-taken foreign is-text  swap dec  lock-held? -> true false }T
s" touch '" out s+ s" /mine'" s+ shell
T{ at-lock dup ?ours foreign is-text  swap dec -> true }T
out-gone s" mkdir '" out s+ s" ' && touch '" s+ out s+ s" /.lock'" s+ shell
T{ at-lock  1000 lk lk-fd !  dup ?ours s" its file .lock cannot be written" is-text  swap dec  0 lk lk-fd ! -> true }T
T{ 13 unlocked-why s" its file .lock cannot be locked" is-text -> true }T
\ No copy has the lock, so it ends with the build, whoever lives on.
: lockless ( -- ) lk lk-fd @ if s" 1 ends locked" else s" sends One" then evaluate ;
T{ s" lockless" one-file -> 0 }T
s\" - Base\ns\" sleep 3 &\" in-dir sends One" s" One" source
T{ s" One" rebuilt  s" One" rebuilt -> 0 0 }T
\ The lock taken away under it, by a program: nothing more is written.
s\" - Base\ns\" rm .lock && touch .lock\" in-dir sends One" s" One" source
T{ s" One" rebuilt  s" the file .lock of its folder was replaced" said?  s" One: accepted" said? -> 4 true false }T
\ So after the last module, whose file is refused: nothing was to be written for it any more.
s\" - Base One\ns\" rm .lock && touch .lock\" in-dir 1 ends last" s" All" source  s\" - Base\nsends One" s" One" source
T{ s" All" built  s" One: accepted" said?  s" All: not accepted (status 1): last" said?
   s" the file .lock of its folder was replaced" said? -> 4 true true true }T
\ The record cannot be written: the module's parts go too.
s\" - Base\ns\" mkdir One.json\" in-dir sends One" s" One" source
T{ s" One" built  s" One: not accepted (status 4): cannot delete the record of an earlier run: " said?
   s" One.olean" there? -> 4 true false }T
\ (Every name that the unfinished record could have is taken.)
: partials-taken ( -- ) s" for i in '' $(seq -f .%g 99); do : > One.json$i.partial; done" in-dir ;
s\" - Base\npartials-taken sends One" s" One" source
T{ s" One" built  s" One: not accepted (status 4): cannot write its record: File exists" said?
   s" One.olean" there?  s" One.json" there? -> 4 true false false }T
\ Its parts cannot be written: it has no record either, and nothing of it stays in the
\ session, so that another module may have a constant of the same name.
s\" - Base\ns\" mkdir One.olean\" in-dir sends One" s" One" source
T{ s" One" built  s" One: not accepted (status 4): cannot write '" said?  s" One.json" there? -> 4 true false }T
s\" - Base\nsends Clash \\ a text that is longer than that of One, so that it comes after it" s" Clash" source
s\" - One Clash\n1 ends last" s" Both" source
T{ s" Both" built  s" One: not accepted" s" Clash: accepted: " before? -> 4 true }T
\ DIR does not hold the sources, LeanForth or its seeds.
T{ src s" /.." s+ s" it would be among the sources, or hold them" dir-says -> 4 true }T
s\" - Base\nsends One" s" One" source   s\" -\nsends Base" s" Base" source

\ (A seeds' folder that is not there is in no other.)
T{ s" /" msg-new dup s" /none/x" holds-folder? nip swap dec -> false }T
: holds-us ( -- ) s" x" bd bd-dir 2!  s" tests" el el-seeds 2!  s" ." real-folder drop ?no-toolchain ;
T{ ' holds-us catch status-of-throw -> 4 }T
T{ s" " slash-ended? -> false }T

\ ---- The headers: a circle, a source that is not there, a name that is no file's. Then no
\ file's code is run and nothing is judged.
: stops? ( c-addr u why-addr why-u -- n flag ) 2>r built 2r> said?  s" accepted" said? 0= and ;
s\" - Round\nran Ring" s" Ring" source   s\" - Ring\nran Round" s" Round" source
T{ s" Ring" s" these imports go in a circle, by Ring" stops?  s" Ring" ran? -> 1 true false }T
s\" - Base Gone\nran Lost" s" Lost" source
T{ s" Lost" s" error: no such file" stops?  s" Lost" ran? -> 4 true false }T
s\" - Base ..Base\n" s" Dots" source   s\" - Base A/B\n" s" Slash" source
T{ s" Dots" s" a module with such a name cannot be built: «».«».Base" stops? -> 2 true }T
T{ s" Slash" s" a module with such a name cannot be built: A/B" stops? -> 2 true }T
\ A name of no part, or with a number, is no file's. An import has a name.
T{ 0 box plain-module?  s" A" dotted 1 box name-mk-num dup plain-module? swap dec -> false false }T
s\" - Base ?\n" s" Nameless" source   s" !" s" Dead" source
T{ s" Nameless" s" a header has an import without a name" stops? -> 5 true }T
\ The process that reads them ends without a word.
T{ s" Dead" s" error: " stops? -> 5 true }T
\ What that process sends is read as strictly: every count, length and end.
: headers-say ( c-addr u -- n flag )   \ the status, and that something was said
  2>r context-new throw {: own :} own context-use  line{ s" X --source . -o x" words+ args!
  cli-start build-line sources-known  0 0 msg-new bd bd-folder held!  2r> ['] list-got catch
  dup if nip nip status-of-throw then  el el-why @ 0<>  context-main context-use own context-free throw ;
T{ s\" ok 1\nBase 0 3 0 \nabc" headers-say -> 0 false }T
T{ s\" ok 2\nBase 0 3 0 \nabc" headers-say  s\" ok 1\nBase 0 4 0 \nabc" headers-say -> 5 true 5 true }T
T{ s\" ok 1\nBase 0 2 0 \nabc" headers-say  s\" ok 0\n" headers-say  s" ok" headers-say -> 5 true 5 true 5 true }T
T{ s\" ok 1\nBase 0 3 1 \nabc" headers-say  s\" ok 1\nBase x 3 0 \nabc" headers-say
   s\" ok 1\nBase 0 1152921504606846976 0 \nabc" headers-say -> 5 true 5 true 5 true }T
T{ s\" no\n" headers-say  s\" ok x\n" headers-say -> 5 true 5 true }T
\ (`import all` has the mark 4, `public import` 2, `meta import` 1.)
: marks-got ( c-addr u -- n flag )   \ and whether what follows the import is left
  import-got dup import-marks swap dec  -rot s" rest" compare 0= ;
T{ s" A 4 rest" marks-got  s" A.B 2 rest" marks-got  s" A 1 rest" marks-got -> 4 true 2 true 1 true }T
\ An import that is not in the list is never there: its file is not begun.
: begun? ( c-addr u -- flag )
  line{ s" X --source . -o x" words+ args!  cli-start build-line sources-known
  0 0 msg-new bd bd-folder held!  list-got  0 all-there? ;
T{ s\" ok 1\nBase 0 3 1 Gone 0 \nabc" ' begun? in-context  s\" ok 1\nBase 0 3 0 \nabc" ' begun? in-context
   -> false true }T
\ To a file's code it is no module of this build; the folder DIR is there.
: marked-of ( c-addr u -- mine? answer )
  begun? drop  0 imports-marked  0 mod mod-mine @  folder imports-answer ;
T{ s\" ok 1\nBase 0 3 1 Gone 0 \nabc" ' marked-of in-context -> 0 answer-folder }T
\ The folders from DIR to a file are there, and no other.
: near-to ( -- b a dir beside )
  s" /o" msg-new bd bd-folder held!  s" /o/A/B/C.olean" folders-near
  s" /o/A/D.olean" folders-near
  s" /o/A/B" imports-answer  s" /o/A" imports-answer  s" /o" imports-answer
  s" /o/B" imports-answer ;
T{ ' near-to in-context -> answer-folder answer-folder answer-folder 0 }T
\ A file that code opens twice is summed once.
variable summed   : sum-said ( name-addr name-u -- c-addr u ) 2drop 1 summed +!  s" abc" ;
: noted-twice ( -- n )
  0 summed !  2 0 do src ['] sum-said s" " noted-here loop  summed @ ;
T{ ' noted-twice in-context -> 1 }T
\ Nor has it a part in the order.
: first-turn ( c-addr u -- k ) begun? drop  order-made 0 turn ;
T{ s\" ok 1\nBase 0 3 1 Gone 0 \nabc" ' first-turn in-context -> 0 }T
T{ s\" no 4\nwhy" headers-say  s" " headers-say -> 4 true 5 true }T

\ ---- The command line, and DIR: a new folder, in one that is there, not among the sources.
: line-says ( args-addr args-u why-addr why-u -- n flag )
  2>r out-gone line{ words+ args!  ['] build-said in-context  2r> said? ;
T{ s" Base" s" usage: build " line-says  s" Base --source x" s" usage: build " line-says
   s" --source x -o y" s" usage: build " line-says -> 4 true 4 true 4 true }T
T{ s" Base --source x --packages z -o y" s" usage: build " line-says  s" Base --packages z -o y -D a=b" s" usage: build " line-says
   s" Base --packages none -o y" s" --packages: cannot read 'none'" line-says -> 4 true 4 true 4 true }T
T{ s" Base. --source x -o y" s" usage: build " line-says  s" Base A..B --source x -o y" s" usage: build " line-says
   -> 4 true 4 true }T
T{ s" Base --source x -o y --limit 0" s" usage: build " line-says
   s" Base --source x -o y --kept z" s" usage: build " line-says -> 4 true 4 true }T
\ (It reads no module file that it did not make, so nothing ahead.)
T{ s" Base --source x -o y --loaders 2" s" usage: build " line-says  build-usage string-text s" --loaders" holds
   -> 4 true false }T
T{ s" Base --source /none/such -o y" s" --source: there is no folder '/none/such'" line-says -> 4 true }T
T{ src s" -o: it would be among the sources" dir-says  src s" /in" s+ s" -o: it would be among the sources" dir-says
   src s" /in" s+ file-status nip 0<> -> 4 true 4 true true }T
s" build-shut" scratch-file 2constant shut   s" mkdir -m 555 '" shut s+ s" '" s+ shell
T{ shut s" /x" s+ s" -o: cannot make the folder '" dir-says  s" rmdir '" shut s+ s" '" s+ shell -> 4 true }T
\ Options that `elab` has too.
: line-kept ( -- seeds? machine? )
  line{ s" Base --seeds a --no-machine-code -Dx=1 --source x -o y" words+ args!  cli-start build-line
  el el-seeds 2@ s" a" compare 0=  el el-threaded @ 0<> ;
T{ ' line-kept in-context -> true true }T
: line-own ( -- folder? own? )
  line{ s" Base --own-seeds a --source x -o y" words+ args!  cli-start build-line
  el el-seeds 2@ s" a" compare 0=  el el-own-seeds @ 0<> ;
T{ ' line-own in-context -> true true }T
T{ out s" /a/b" s+ s" -o: its folder does not exist" dir-says  out file-status nip 0<> -> 4 true true }T
T{ s" Base --json --kept" s\" {\"format\":\"leanforth-build\",\"version\":\"0.1\",\"seeds\":\"not read\",\"stopped\":\"usage: build " line-says
   s\" \"status\":4}\n" said? -> 4 true true }T

\ ---- A copy reads a module's bytes first. When that ends it, only this module is lost, and
\ the process that judges never looks at them.
s\" - Base\nsends One" s" It" source   s\" - Base\nsends Fine" s" Side" source   s\" - It Side\n" s" All" source
variable look-dies   look-dies on
:noname ( made -- )
  dup made-name @ s" It" name-is? look-dies @ and if 9 (bye) then  judge-begun read-in ; ' built-looked replace-word
T{ s" All" built
   s" It: not accepted (status 5): in a first reading of its module file: the process of this file ended" said?
   s" Side: accepted: 3 constants" said?  s" All: not accepted (status 2)" said?  s" It.olean" there?
   -> 5 true true true false }T
look-dies off

\ ---- The examples among a file's declarations are counted: if there is one, all are sent.
: named ( c-addr u -- cinfo )   \ of a constant the name alone: in its fields, in its value's, in it
  dotted 3 0 do 0 1 0 alloc-ctor 0 field! loop ;
:noname ( i*x xt -- j*x )   \ two declarations
  {: xt :}  0 s" a._example" named xt execute  1 s" a.example" named xt execute ;
' ks-each replace-word
\ Of these the ones on another axiom: not one that only the relaxed check took, and none of the
\ file's other declarations, whatever they rest on.
variable class-now   class-now off
:noname ( d -- class ) drop class-now @ ; ' lf-env-relaxed replace-word
variable proved-one   1 proved-one !
:noname ( d -- flag ) proved-one @ = ; ' proved? replace-word
T{ examples# on-others#  1 class-now ! on-others#  class-now off  0 proved-one ! on-others# -> 1 1 0 0 }T
\ One that the kernel took is told with its module.
:noname ( c-addr u -- ) 2drop ; ' item-reported replace-word
s\" - Base\nhas-beside sends One" s" It" source
T{ s" It" built  s\" It: accepted: 2 constants; examples: 1\n" said? -> 0 true }T
\ And one that rests on another axiom, now and when a later run takes the module over.
1 proved-one !
: on-another? ( -- flag )
  s" ; examples: 1 (on an axiom that is not one of Lean's three: 1)" said? ;
T{ s" It" built on-another?  s" It" rebuilt on-another?  s" It: accepted: 2 constants" said?
   s" It --json" rebuilt  s\" \"examples\":1,\"examplesOnOtherAxioms\":1," said?
   -> 0 true 0 true true 0 true }T
\ That is no reason to refuse the module. With --strict-axioms the build's status tells it, of a
\ new module (whose copy finds what the option would have as a status) as of one taken over.
:noname ( c-addr u -- ) 2drop cli-not-proved-code ; ' item-reported replace-word
T{ s" It --strict-axioms" built on-another?  s" It --strict-axioms" rebuilt on-another?
   s" It --strict-axioms --json" rebuilt  -> 6 true 6 true 6 }T

\ ---- What ends the whole build: nothing more is judged, and nothing more is said accepted.
: code-of ( xt -- n ) catch status-of-throw ;
\ (An order that the plan and the table of modules do not agree on: the plan itself refuses a circle.)
T{ :noname outcome-invalid ?ordered ; code-of -> 5 }T
: not-opened ( -- n ) [: outcome-invalid ?opened ;] code-of ;
: not-counted ( -- code ) ['] constants-counted catch ;
T{ ' not-opened in-context  ' not-counted in-context -> 5 axioms-unread }T
\ (No constant on another axiom from here on.) An example on one is enough for --strict-axioms.
:noname ( -- ) 0 bd bd-unlisted !  0 bd bd-on-sorry !  mk-empty-array bd bd-axioms held! ;
' constants-counted replace-word
T{ s" It --strict-axioms" built  s" It" built  0 proved-one !  s" It --strict-axioms" built -> 6 0 0 }T
s\" - Base\nsends Bad" s" It" source   s\" - It Base\nran Above" s" Above" source
:noname ( -- flag ) mod# 0> ; ' built-broken? replace-word   \ (from the second module on)
T{ s" Above" built  s" error: the kernel's session stopped: no module can be judged any more; it was judging It" said?
   s" Above.olean" there? -> 5 true false }T
\ A record whose end is cut off fits nothing. (Its beginning is right.)
: cut-fits? ( -- flag )
  tools-made  record-text  s" k" with-key  2dup 4 - rec record-found  drop free throw
  rec record-fits?  rec record-free ;
T{ ' cut-fits? in-context -> false }T
\ .lock replaced while a module's parts are put: it gets no record and is not told as accepted.
variable lock-goes
:noname ( fname c-addr u -- ) part-filled
  lock-goes @ if s" cd '" out s+ s" ' && rm .lock && touch .lock" s+ shell  lock-goes off then ;
' output-part replace-word
T{ lock-goes on  s" One" built  s" the file .lock of its folder was replaced" said?  s" Base: accepted" said?
   s" Base.json" there? -> 4 true false false }T
\ The user's interrupt while a record is read ends the build.
as-first
T{ s" One" built -> 0 }T
:noname ( r -- ) user-interrupt throw ; ' record-read replace-word
T{ s" One" rebuilt  s" error: interrupted" said?  s" One: accepted" said? -> 2 true false }T
:noname ( -- flag ) false ; ' built-given replace-word
T{ s" One" built  s" error: a module file was read before it was accepted" said?  s" accepted: " said?
   -> 5 true false }T
\ An interrupt while a file's message is read is the user's: no word against that file.
:noname ( c-addr u mod -- ) user-interrupt throw ; ' file-got replace-word
T{ s" One" built  s" error: interrupted" said?  s" its whole message" said? -> 2 true false }T
:noname ( c-addr u -- flag ) 2drop false ; ' folder-held replace-word
T{ s" One" built  s" error: -o: cannot use the folder '" said? -> 4 true }T
:noname ( -- flag ) false ; ' copies? replace-word
T{ s" One" built  s" this system makes no copies of a process" said?  out file-status nip 0<> -> 2 true true }T
\ .lock is another file as soon as it is locked: the folder is not taken.
:noname ( -- flag ) false ; ' lock-held? replace-word
out-gone s" mkdir '" out s+ s" '" s+ shell
T{ out msg-new dup lock-taken s" its file .lock was replaced" is-text  swap dec  lk lk-fd @ -> true 0 }T
\ The user's interrupt while DIR is listed goes on too.
out-gone s" mkdir '" out s+ s" ' && touch '" s+ out s+ s" /mine'" s+ shell
:noname ( xt c-addr u -- flag ) user-interrupt throw ; ' folder-any? replace-word
T{ out msg-new dup ' others-in? catch nip swap dec -> user-interrupt }T
out-gone
cr .( src/cli/build.fs: all tests passed) cr
bye
