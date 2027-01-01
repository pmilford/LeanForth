\ Unit tests of bin/leanforth seeds (src/cli/seeds.fs) with everything of it but Lean: the
\ command line, the folders, the text that is run, the message of the process that runs it,
\ which module files count as built here, the seeds compared, the index, the report, and
\ that a run that stops leaves nothing. A double stands for the elaborator: in the copy it
\ runs a word of this test, which writes what the test wants. The real run, over Lean's
\ 2,374 modules, is tests/elab/elab_make_seeds.py's. Gforth 1.0 (>string-execute, replace-word).
include ../support/scratch.fs
include ../support/tester.fs
[undefined] setenv [if] require unix/libc.fs [then]
require ../../src/load/elab.fs
require ../support/pin-seeds.fs
include ../support/copy-coverage.fs
decimal
lf-rt order+ lf-lib order+ lf-il order+ lf-il-private order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
include ../support/args.fs
: holds ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;

\ ---- The doubles.
get-current lean-code set-current
: IO.Error.toString ( e -- s ) 0 ctor-get dup inc ;
set-current
bridge-bind
lf-rt-hooks >order  :noname ( s -- e ) 18 ctor-1 ; is mk-io-user-error  previous
variable seeds-kind   seeds-known seeds-kind !   \ what the comparison of the seeds says
:noname seeds-kind @ seeds-noted ; ' seeds-loaded replace-word
:noname ( list -- ) dec ; ' search-path! replace-word
defer dumps ( -- flag )   \ what the copy does in place of elaborating the text
:noname dumps ; ' file-ended replace-word

\ ---- The folders: DIR with the files of two modules, and OUT.
s" seeds-lib" scratch-file 2constant lib   s" seeds out" scratch-file 2constant out
: in-lib ( c-addr u -- c-addr' u' ) lib s" /" s+ 2swap s+ ;
: in-new ( c-addr u -- c-addr' u' ) out s" .new/" s+ 2swap s+ ;
: in-out ( c-addr u -- c-addr' u' ) out s" /" s+ 2swap s+ ;
: spit ( addr n c-addr u -- ) w/o bin create-file throw >r r@ write-file throw r> close-file throw ;
: there? ( c-addr u -- flag ) file-status nip 0= ;
: quoted ( c-addr u -- c-addr' u' ) s" '" 2swap s+ s" '" s+ ;
: both-gone ( -- )
  s" chmod -R u+w " out quoted s+ s"  " s+ out s" .new" s+ quoted s+ s"  2>/dev/null; rm -rf " s+
  out quoted s+ s"  " s+ out s" .new" s+ quoted s+ shell ;
s" mkdir " lib quoted s+ s"  " s+ s" A" in-lib quoted s+ shell
s" the first part" s" Base.olean" in-lib spit   s" its second" s" Base.olean.server" in-lib spit
s" the third" s" Base.olean.private" in-lib spit   s" another" s" A/One.olean" in-lib spit

\ A record as `build` writes it, of a module with these texts as its parts.
/record buffer: rec   rec /record erase
: sums-of ( a1 u1 .. an un n -- strings )   \ (the last text first)
  mk-empty-array swap 0 ?do -rot sum-of-text array-push loop ;
: record-of ( sums name-addr name-u -- c-addr u )
  msg-new s" text" msg-new mk-empty-array rec record-begun
  mk-empty-array rec record-keys
  mk-empty-array over array-size 0 ?do 1 box array-push loop rec record-parts
  0 0 0 rec record-ended  s\" e \n" rec record-opened
  ['] noop rec record-whole save-mem  rec record-free ;
: in-context ( xt -- )
  context-new throw {: xt own :}  own context-use  xt execute  context-main context-use
  own context-free throw ;
variable made-with   seeds-known made-with !
: records-begun ( -- ) json-tools-made made-with @ seeds-noted ;
: base-record ( -- c-addr u )
  records-begun  s" the third" s" its second" s" the first part" 3 sums-of s" Base" record-of ;
: one-record ( -- c-addr u ) records-begun  s" another" 1 sums-of s" A.One" record-of ;
: records-put ( -- )
  [: base-record s" Base.json" in-lib spit ;] in-context
  [: one-record s" A/One.json" in-lib spit ;] in-context ;
records-put

\ ---- What the copy does. Three seeds that the maker of the index takes.
: seed$ ( k -- c-addr u )
  s\" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc unit\nM Sd." rot
  [char] A + pad c! pad 1 s+ s\"  0\nF Sd." s+ pad 1 s+
  s\" .k tobj 0\nV 1 tobj num 7\nR 1\nend 1 1 0\n" s+ ;
: seed-put ( k -- ) dup seed$ rot seed-texts texts-at 1 /string in-new spit ;
\ A name noted with what xt says of it.
: file-noted-as ( xt name-addr name-u as-addr as-u -- )
  file-noted? if rot execute noted-ended else drop then ;
: file-noted ( name-addr name-u xt -- ) -rot 2dup file-noted-as ;
: opens ( c-addr u -- ) in-lib [: sum-of-file string-text ;] file-noted ;
: opens-all ( -- )
  s" Base.olean" opens  s" Base.olean.server" opens  s" Base.olean.private" opens
  s" A/One.olean" opens ;
: right ( -- flag ) opens-all  3 0 do i seed-put loop  true ;
' right is dumps
: pinned-name ( k -- c-addr u ) seed-texts texts-at 1 /string s" pin-" 2swap s+ scratch-file ;
: pins-put ( -- ) 3 0 do i seed$ i pinned-name spit loop ;
pins-put  ' pinned-name pin-seeds
: index-pin ( -- )   \ the index of these three is the known one
  s" pin-seeds.index" scratch-file {: a u :}
  ['] pinned-name a u index-make throw  a u slurp-file drop 4096 index-pinned span-sha256 ;
index-pin

\ ---- A run.
2variable printed
: seeds-said ( -- n ) ['] seeds-run >string-execute save-mem printed 2! 100 - ;
: said? ( c-addr u -- flag ) printed 2@ 2swap holds ;
: with ( c-addr u -- ) line{ words+ ;
: ran ( -- n ) args! ['] seeds-said in-context ;
: usual ( -- ) s" --from" arg+ lib arg+ s" --out" arg+ out arg+ ;
: made ( c-addr u -- n ) both-gone with usual ran ;
: left? ( -- out? new? ) out there?  out s" .new" s+ there? ;

\ ---- Right.
T{ s" " made  left? -> 0 true false }T
T{ s" module files read: of 2 modules; built here, as their records say: 2" said?
   s" not built here" said?  s" --own-seeds" said? -> true false false }T
T{ s" init.seed: known, SHA-256 " said?  s" lean.seed: known, SHA-256 " said?
   s" seeds.index: known, SHA-256 of its header " said?  s" written: " said? -> true true true true }T
T{ 0 seed$ s" init.seed" in-out slurp-file compare  2 seed$ s" lean.seed" in-out slurp-file compare
   s" seeds.index" in-out there? -> 0 0 true }T
: closed? ( c-addr u -- flag )
  in-out quoted s\" test \"$(stat -c %a " 2swap s+ s\" )\" = 444" s+ system $? 0= ;
T{ s" init.seed" closed?  s" std.seed" closed?  s" lean.seed" closed? -> true true true }T
\ The same as data.
T{ s" --json" made -> 0 }T
T{ s\" {\"format\":\"leanforth-seeds\",\"version\":\"0.1\",\"seeds\":\"known\",\"dumper\":\"" said?
   s\" \"modules\":2,\"builtHere\":2,\"withOwnSeeds\":0,\"asStage0\":0," said?  s" firstNotBuiltHere" said?
   s\" {\"name\":\"init.seed\",\"sha256\":\"" said?  s\" \"known\":true},{\"name\":\"seeds.index\"" said?
   -> true true false true true }T

\ ---- Which modules were built here.
: told ( c-addr u -- flag ) s" " made drop said? ;
s" Base.json" in-lib slurp-file 2constant base-json
: base-is ( c-addr u -- ) s" Base.json" in-lib spit ;
s" rm " s" A/One.json" in-lib quoted s+ shell
T{ s" of 2 modules; built here, as their records say: 1; not built here, the first: A.One" told -> true }T
s" rm " s" Base.json" in-lib quoted s+ shell
T{ s" records say: 0; not built here, the first: Base" told -> true }T   \ (the first alone)
T{ s" --json" made  s\" \"builtHere\":0,\"withOwnSeeds\":0,\"asStage0\":0,\"firstNotBuiltHere\":\"Base\"" said? -> 0 true }T
records-put
\ A file whose name is an ending alone counts too, and no record can be of it.
s" nameless" s" .olean" in-lib spit
:noname ( -- flag ) s" .olean" opens right ; is dumps
T{ s" of 3 modules; built here, as their records say: 2; not built here, the first: " told -> true }T
' right is dumps  s" .olean" in-lib delete-file throw
\ So does a path that is no module's, with an empty part: it has no name, and is not built here.
:noname ( -- flag ) s" A//One.olean" opens right ; is dumps
T{ s" of 3 modules; built here, as their records say: 2; not built here, the first: " told -> true }T
' right is dumps
\ A part with a byte changed; the record as it was. It is told, and the seeds are made.
s" its Second" s" Base.olean.server" in-lib spit
T{ s" records say: 1; not built here, the first: Base" told  left? -> true true false }T
s" its second" s" Base.olean.server" in-lib spit
\ The record of another module; one that is no record; one of fewer parts than were read.
s" A/One.json" in-lib slurp-file base-is
T{ s" records say: 1; not built here, the first: Base" told -> true }T
s" {}" base-is  T{ s" not built here, the first: Base" told -> true }T
:noname records-begun s" the first part" 1 sums-of s" Base" record-of base-is ; in-context
T{ s" not built here, the first: Base" told -> true }T
\ Made with own seeds: said.
seeds-own made-with !  :noname base-record base-is ; in-context  seeds-known made-with !
T{ s" records say: 2 (with own seeds: 1)" told -> true }T
\ Made as by a stage 0: said.
:noname true runtime-stage0! base-record base-is ; in-context
T{ s" records say: 2 (as by a stage 0 of Lean: 1)" told  s" --json" made  s\" \"asStage0\":1," said? -> true 0 true }T
base-json base-is
\ A file that is not below DIR, or is no first part, is no module of it.
:noname ( -- flag ) right  s" pin-init.seed" scratch-file [: 2drop s" -" ;] file-noted
  s" elsewhere.olean" scratch-file [: 2drop s" -" ;] file-noted ; is dumps
T{ s" of 2 modules; built here, as their records say: 2" told -> true }T
' right is dumps

\ ---- Other seeds than the known: told, no index, and still written.
: std-other ( -- n ) s" " made ;
T{ 1 ' std-other strangely  left?  s" std.seed: other, SHA-256 " said?  s" init.seed: known" said?
   s" seeds.index" in-out there?  s" a run takes these seeds only by --own-seeds" said?
   -> 0 true false true true false true }T
\ An index that is another than the known one is a fault of the maker: `other`, told.
T{ 3 ' std-other strangely  s" seeds.index: other, SHA-256 of its header " said? -> 0 true }T

\ ---- What it runs on.
seeds-other seeds-kind !
T{ s" " made  left?  s" no seeds are made with them" said? -> 4 false false true }T
seeds-own seeds-kind !
T{ s" " made  s" --own-seeds" said? -> 0 true }T
T{ s" --json" made  s\" \"seeds\":\"own\"" said?  s" OWN SEEDS" said? -> 0 true false }T
seeds-known seeds-kind !

\ ---- The command line and the folders.
: line-says ( why-addr why-u -- n flag ) 2>r ran 2r> said? ;
T{ both-gone s" " with s" usage: seeds " line-says -> 4 true }T
T{ s" --from /" with s" usage: seeds " line-says -> 4 true }T
T{ s" --out x" with s" usage: seeds " line-says -> 4 true }T
T{ s" --jobs 2" with usual s" usage: seeds " line-says -> 4 true }T
T{ s" x" with usual s" usage: seeds " line-says -> 4 true }T
T{ s" --from none/x --out x" with s" --from: there is no folder 'none/x'" line-says -> 4 true }T
T{ s" --out none/x --from" with lib arg+ s" --out: its folder does not exist, of 'none/x'" line-says -> 4 true }T
T{ s" " made drop  s" " with usual s" --out: something has that name already" line-says -> 4 true }T
both-gone  s" mkdir " out s" .new" s+ quoted s+ s"  && echo mine > " s+ s" mine" in-new quoted s+ shell
T{ s" " with usual s" can be deleted" line-says  s" mine" in-new there? -> 4 true true }T
\ The seeds that another run is making in SEEDS.new are its own.
s" theirs" s" init.seed" in-new spit
T{ s" " with usual s" can be deleted" line-says  s" init.seed" in-new there? -> 4 true true }T
\ A link that leads nowhere has the name too: said at once, not when the seeds are made.
both-gone  s" ln -s nowhere " out quoted s+ shell
T{ s" " with usual s" --out: something has that name already" line-says -> 4 true }T
both-gone
\ Where SEEDS.new cannot be made for another reason, no word of one that is left.
: too-long ( -- c-addr u ) pad 253 [char] x fill  s" " scratch-file pad 253 s+ ;
T{ s" --from" with lib arg+ s" --out" arg+ too-long arg+ s" cannot make the folder '" line-says
   s" can be deleted" said? -> 4 true false }T
\ A slash at the end of SEEDS is no part of its name.
T{ both-gone s" --from" with lib arg+ s" --out" arg+ out s" /" s+ arg+ ran  left? -> 0 true false }T
: cut-is? ( c-addr u c-addr2 u2 -- flag ) 2>r no-last-slash 2r> compare 0= ;
T{ s" ///" s" /" cut-is?  s" a/" s" a" cut-is?  s" a/b" s" a/b" cut-is?  s" " s" " cut-is? -> true true true true }T

\ ---- What stops it leaves nothing.
: stops ( xt why-addr why-u -- n flag out? new? )
  2>r is dumps  s" " made  2r> said?  left?  ['] right is dumps ;
: errors ( -- flag ) s" Lean reported errors" msg-new why! exit-rejected cli-code! false ;
:noname ( -- flag ) right drop errors ; constant with-error
T{ with-error s" Lean reported errors" stops -> 1 true false false }T
:noname ( -- flag ) right drop -4 throw ; constant throwing
T{ throwing s" internal fault" stops -> 5 true false false }T
:noname ( -- flag ) right drop 9 (bye) ; constant dying
T{ dying s" error: " stops -> 5 true false false }T
\ (A seed that is not there, though Lean said nothing; one half written, with its .new.)
:noname ( -- flag ) 0 seed-put 1 seed-put  s" x" s" lean.seed.new" in-new spit true ; constant two-only
T{ two-only s" the dump did not write '" s" lean.seed" in-new s+ s" '" s+ stops -> 5 true false false }T
\ (The known seeds, by their hashes, of which the maker of the index refuses one.)
:noname ( -- flag ) right  s" no seed" s" init.seed" in-new spit ; constant no-seed
create right-pin sha-digest-bytes allot   0 seed-pin right-pin sha-digest-bytes move
s" no seed" 0 seed-pin span-sha256
T{ no-seed s" the index was not made: " stops -> outcome-invalid outcome>code true false false }T
right-pin 0 seed-pin sha-digest-bytes move
\ Something else that lies in SEEDS.new stays, and so does the folder.
:noname ( -- flag ) s" x" s" theirs" in-new spit errors ; constant with-theirs
T{ with-theirs s" Lean reported errors" stops  s" theirs" in-new there?  s" init.seed" in-new there?
   -> 1 true false true true false }T
both-gone
\ SEEDS made by somebody else meanwhile is not written over, and is not deleted.
:noname ( -- flag ) right drop  s" mkdir " out quoted s+ shell  true ; constant with-out
T{ with-out s" cannot give the new folder its name: " stops  s" init.seed" in-out there?
   -> 4 true true false false }T
\ Ctrl-C while the copy is at work: the copy is ended before the folder goes.
: parent-cut ( -- flag )   \ the copy sends the signal to its parent, and would go on
  0 seed-put  s" kill -INT $(sed -n 's/^PPid:[^0-9]*//p' /proc/$PPID/status)" shell  20000 ms  true ;
: ran-and-left ( -- n copies ) args! [: seeds-said al al-copies copies-running ;] in-context ;
' parent-cut is dumps
T{ both-gone s" " with usual ran-and-left  left?  s" interrupted" said?
   -> exit-undecided 0 false false true }T
' right is dumps
\ What it printed is told, line by line.
: prints ( -- ) s" from Lean" stdout write-line throw ;
:noname ( -- flag ) prints right ; is dumps
T{ s" " made  s" | from Lean" said? -> 0 true }T
T{ s" --json" made  s\" \"printed\":\"from Lean\\n\"" said? -> 0 true }T
:noname ( -- flag ) prints errors ; is dumps
T{ s" --json" made  s\" \"printed\":\"from Lean\\n\",\"stopped\":\"stopped: Lean reported errors" said?
   s\" \"status\":1}" said? -> 1 true true }T
' right is dumps

\ No code of the running seeds stands for a module's of the same name.
: natively? ( -- flag )   \ whether the option that forbids it is missing
  s" --from / --out /x" with args!  seeds-line
  el el-defines @ 0 array-uget-borrowed string-text s" interpreter.prefer_native=false" compare 0<> ;
T{ ' natively? in-context -> false }T

\ ---- The text that is run: the dumper's, then a command for each seed; the path as a
\ literal of Lean's, whatever is in it.
: literal ( c-addr u -- c-addr' u' ) json-tools-made bytes-new lean-quoted bytes$ save-mem ;
T{ :noname s" a b" literal s\" \"a b\"" compare ; in-context -> 0 }T
T{ :noname s\" q\"b\\n\n\t\x7F\u00e9" literal s\" \"q\\\"b\\\\n\\n\\u0009\x7F\u00e9\"" compare ; in-context -> 0 }T
\ A name that is no UTF-8 cannot be written there: said at once.
T{ both-gone s" --from" with lib arg+ s" --out" arg+ out s\" \xff" s+ arg+ s" has to be UTF-8" line-says  left? -> 4 true false false }T
T{ s\" --from x\xff --out x" with s" has to be UTF-8" line-says -> 4 true }T
2variable text-run
: text-kept ( -- )
  s" /x/y.new" msg-new ss ss-new held!  json-tools-made dump-text string-text save-mem text-run 2! ;
' text-kept in-context
: text? ( c-addr u -- flag ) text-run 2@ 2swap holds ;
: dumper$ ( -- c-addr u ) s" scripts/dump_ir.lean" slurp-file ;
T{ text-run 2@ dumper$ string-prefix? -> true }T
T{ s\" dumpRoots \"/x/y.new/init.seed\" [\"Init\"]" text?  s\" dumpRoots \"/x/y.new/std.seed\" [\"Std\"]" text?
   s\" dumpRoots \"/x/y.new/lean.seed\" [\"Lean\"]" text?  s" seeds.index" text? -> true true true false }T
T{ s\" unless r == 0 do throw (IO.userError " text? -> true }T
\ The dumper is run as LeanForth's own: its hash is told.
T{ s" " made drop  dumper$ digest$ s" scripts/dump_ir.lean, SHA-256 " 2swap s+ said? -> true }T
both-gone
\ What the system refuses, by doubles that stay: a seed's rights; the dumper's own text.
:noname ( c-addr u mode -- errno ) drop 2drop 1 ; ' name-mode! replace-word
T{ s" " made  left?  s" cannot make a seed read-only: " said? -> 4 false false true }T
:noname ( c-addr u mode -- 0 ) drop 2drop 0 ; ' name-mode! replace-word
:noname ( -- s ) s" none/dump_ir.lean" msg-new ; ' dumper-name replace-word
T{ s" " made  left?  s" cannot read LeanForth's own file 'none/dump_ir.lean'" said? -> 4 false false true }T
:noname ( -- s ) s" scripts/dump_ir.lean" msg-new ; ' dumper-name replace-word
\ Ctrl-C while the parent works: nothing is left either. (The last test: the double stays.)
variable cuts
:noname ( -- flag ) cuts on user-interrupt throw ; ' all-known? replace-word
T{ s" " made  left?  cuts @ -> exit-undecided false false true }T
both-gone

cr .( src/cli/seeds.fs: all tests passed) cr
bye
