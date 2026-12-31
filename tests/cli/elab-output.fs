\ elab -o (src/cli/elab-output.fs and its words in elab.fs) over the double of Lean's front
\ end: when the module file is written and when not, its parts' names and places, every step
\ of the disk refused, the report as text and as JSON, the command line. The bytes are
\ tests/rt/region-write.fs's and, against pinned Lean's, tests/elab/elab_output.py's.
\ Included in elab.fs.
get-current get-order  lf-rt-private order+ lf-rt order+ lf-bridge-private order+ get-current order+
s" lf-elab-out" scratch-file 2constant stem
create named 300 allot
\ The scratch file of an ending.
: out+ ( c-addr u -- c-addr' u' )
  {: a u :} stem named swap move  a named stem nip + u move  named stem nip u + ;
: out ( -- c-addr u ) s" .olean" out+ ;
: there? ( c-addr u -- flag ) out+ file-status nip 0= ;
: size-of ( c-addr u -- n ) out+ slurp-file nip ;
: remove ( c-addr u -- ) out+ delete-file drop ;
: endings-each ( xt -- )   \ of the five parts
  {: xt :} s" .olean" xt execute s" .olean.server" xt execute s" .olean.private" xt execute
  s" .ir.sig" xt execute s" .ir" xt execute ;
: all-gone ( -- ) ['] remove endings-each ;
: there# ( -- n ) 0 [: there? if 1+ then ;] endings-each ;
\ The partials of run 0: their number is how many parts there were.
: of-set ( c-addr u n -- c-addr' u' ) 0 <# [char] . hold #s [char] . hold #> s+ s" partial" s+ ;
: partial? ( c-addr u -- n )
  {: a u :}  0 6 1 do a u i of-set there? if 1+ then loop ;
: partials# ( -- n ) 0 [: partial? + ;] endings-each ;

\ ---- What Lean's writer does: a part of a module file, a text.
: part-saved ( opt c-addr u fname -- opt' )
  {: prev a u fname :}
  a u mk-string mk-empty-array {: x none :}
  fname 0 box x none prev 0 compacted-region-save
  dup io-result-is-ok 0= abort" part not saved"
  io-result-take-value option-some  x dec none dec fname dec ;
: olean-name ( -- s ) olean @ 0 ctor-get dup inc ;
: added ( c-addr u -- s )   \ after the name and a point
  olean-name {: a u s :}  s string-text s" ." s+ a u s+ mk-string  s dec ;
: ending ( c-addr u -- s )   \ for olean
  olean-name {: a u s :}  s string-text dotted-parent s" ." s+ a u s+ mk-string  s dec ;
: one-part ( -- ) olean @ scalar? ?exit  0 box s" constants" olean-name part-saved dec ;
\ (The double's files have no header. These are as of one that has.)
: headed ( -- ) true output out-several ! ;
: five-saved ( -- )
  olean @ scalar? ?exit
  0 box s" constants" olean-name part-saved  s" for servers" s" server" added part-saved
  s" private ones" s" private" added part-saved dec
  0 box s" signatures" s" ir.sig" ending part-saved s" code" s" ir" ending part-saved dec ;
: five-parts ( -- ) headed five-saved ;
: with-o ( -- ) output /output erase  out output! ;
: runs-with ( xt -- n c-addr u ) fresh with-o ['] ran >string-execute ;
: said ( xt c-addr u -- n flag ) 2>r runs-with 2r> holds ;
' one-part is writes

\ ---- The parts' names are those of Lean's addExtension and withExtension (asked of pinned
\ Lean, 2026-12-27).
: k-name ( k -- c-addr u ) output out-names @ swap array-get-core string-text ;
: names? ( file server ir -- flag )
  {: f fu s su i iu :}  f fu output! part-names  0 k-name f fu compare  1 k-name s su compare or
  4 k-name i iu compare or 0= ;
T{ s" a/b.olean" s" a/b.olean.server" s" a/b.ir" names?  s" /x.olean" s" //x.olean.server" s" //x.ir" names?
   s" //x.olean" s" //x.olean.server" s" //x.ir" names?  s" a.d/b" s" a.d/b.server" s" a.d/b.ir" names?
   s" a.d/.olean" s" a.d/.olean.server" s" a.d/.olean.ir" names?
   s" /.olean" s" //.olean.server" s" //.olean.ir" names?
   s" a..olean" s" a..olean.server" s" a..ir" names? -> true true true true true true true }T
T{ s" a//b.c.olean" s" a//b.c.olean.server" s" a//b.c.ir" names?  2 k-name s" a//b.c.olean.private" compare
   3 k-name s" a//b.c.ir.sig" compare  output out-names @ array-size -> true 0 0 5 }T

\ ---- Written: status 0, one part.
all-gone  strict? off
T{ ' good s" module file written: " said there# partials# -> 0 true 1 0 }T
T{ ' good runs-with s" .olean: 144 bytes" holds nip s" .olean" size-of -> true 144 }T
\ Without -o runFrontend gets no name, and nothing is said or written.
all-gone
T{ ' good fresh output /output erase ' ran >string-execute s" module file" holds olean @ there#
   -> 0 false 0 box 0 }T
\ Before the summary, so that a failure has its status there.
T{ ' good runs-with s" module file written" search drop s" accepted: 3" holds -> 0 true }T

\ ---- Not written: an error of Lean's; a refusal; what is not proved with --strict-axioms;
\ a file that ends itself, a THROW. An older file stays, and is said to.
all-gone
T{ ' errors-only s" module file not written: " said there# -> 1 true 0 }T
T{ ' errors-only s" an older one is still there" said -> 1 false }T
T{ ' good runs-with 2drop s" .olean" size-of -> 0 144 }T
T{ ' errors-only s" : Lean reported errors (an older one is still there)" said there# -> 1 true 1 }T
all-gone
T{ ' ends-itself s" : the run stopped early" said there# -> 2 true 0 }T
: throws ( -- ) good -4321 throw ;
T{ ' throws s" : the run stopped early" said there# -> 5 true 0 }T
: rests-on-A ( -- ) ax-A add s" t" A s" A" cst thm add 0 ends ;
T{ strict? on ' rests-on-A s" : not everything was accepted" said there# -> 6 true 0 }T
T{ strict? off ' rests-on-A s" module file written: " said there# -> 0 true 1 }T
all-gone

\ ---- Five parts, all in place; nothing beside them.
' five-parts is writes
T{ ' good s" .ir.sig: " said there# partials# -> 0 true 5 0 }T
T{ s" .olean.private" size-of s" .ir" size-of > -> true }T
\ What the parts hold is what each was saved with: the second points past the first.
: base-of-file ( c-addr u -- base ) out+ slurp-file drop hdr-base @ ;
T{ s" .olean.server" base-of-file s" .olean" base-of-file - region-align
   s" .ir.sig" base-of-file s" .olean" base-of-file = -> region-align dup true }T

\ A module file changed while the parts were written, which came from its pages perhaps (ADR
\ 0038): none is placed. (Asked before the report and by the writer.)
variable asked-same
: same-once ( -- flag ) 1 asked-same +!  asked-same @ 1 = ;
: same-again ( -- flag ) true ;
lf-rt order+ lf-lib order+
: files-move ( -- ) 0 asked-same !  ['] same-once ['] regions-same? replace-word ;
: files-stay ( -- ) ['] same-again ['] regions-same? replace-word ;
previous previous
all-gone
T{ files-move ' good s" a module file changed while it was in use" said there# partials# files-stay
   -> 2 true 0 0 }T

\ Three, as with compiler.postponeCompile; a set that Lean never writes is no module file.
: three-parts ( -- )
  olean @ scalar? ?exit  headed
  0 box s" constants" olean-name part-saved  s" for servers" s" server" added part-saved
  s" private ones" s" private" added part-saved dec ;
: two-parts ( -- )
  olean @ scalar? ?exit  headed
  0 box s" constants" olean-name part-saved  s" for servers" s" server" added part-saved dec ;
: no-first ( -- )
  olean @ scalar? ?exit  0 box s" for servers" s" server" added part-saved dec ;
all-gone  ' three-parts is writes
T{ ' good s" .olean.private: " said there# partials# -> 0 true 3 0 }T
all-gone  ' two-parts is writes
T{ ' good s" : its parts are not those that Lean writes" said there# partials# -> 5 true 0 0 }T
' no-first is writes
T{ ' good s" : its parts are not those that Lean writes" said there# partials# -> 5 true 0 0 }T
' noop is writes
T{ ' good s" : its parts are not those that Lean writes" said there# -> 5 true 0 }T

\ Old parts that the new file has none of (its `module` header went): put aside under a new
\ name, which is told, so that no import finds them beside it.
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;
: olds ( -- n )   \ how many were put aside; they are deleted
  s" ls " stem s+ s" .*.old 2>/dev/null | wc -l" s+ r/o open-pipe throw
  dup slurp-fid rot close-pipe 2drop  1- field-number 0= if -1 then
  s" rm -f " stem s+ s" .*.old" s+ shell ;
' five-parts is writes
T{ ' good runs-with 2drop  there# olds -> 0 5 0 }T
' one-part is writes
T{ ' good s" an old part was put aside as " said there# olds partials# -> 0 true 1 4 0 }T
T{ ' good s" put aside" said there# olds -> 0 false 1 0 }T
\ Three parts over five: the two of the code's; one over three.
' five-parts is writes   T{ ' good runs-with 2drop -> 0 }T
' three-parts is writes  T{ ' good s" .ir." said there# olds -> 0 true 3 2 }T
' one-part is writes     T{ ' good s" .olean.server." said there# olds -> 0 true 1 2 }T
\ One that cannot be renamed: nothing of the run is there, and what was put aside is told.
' five-parts is writes   T{ ' good runs-with 2drop -> 0 }T
' one-part is writes
T{ 3 stuck-at !  ' good s" cannot write '" said  s" .olean" there? s" .ir.sig" there? s" .ir" there?
   olds partials# -> 4 true false true true 2 0 }T
\ With more parts than one: the old ones that were not replaced yet stay too, and nothing of
\ this run's does.
all-gone  ' five-parts is writes  T{ ' good runs-with 2drop -> 0 }T
' three-parts is writes
T{ 2 stuck-at !  ' good s" cannot write '" said  s" .olean" there? s" .olean.server" there?
   s" .olean.private" there? s" .ir" there?  olds partials# -> 4 true false true true true 1 0 }T
all-gone  ' five-parts is writes  T{ ' good runs-with 2drop -> 0 }T
T{ 2 stuck-at !  ' good s" cannot write '" said  s" .olean.server" there? s" .olean.private" there? s" .ir" there?
   -> 4 true false true true }T
all-gone  ' five-parts is writes
T{ ' good runs-with 2drop there# -> 0 5 }T

\ ---- The disk refuses: nothing of the run is left, the old files stay or are gone as said.
\ A full disk at the last part: the old five stay, whole.
T{ 5 full-at !  ' good s" No space left on device" said there# partials# -> 3 true 5 0 }T
all-gone
T{ 1 full-at !  ' good s" module file not written: " said there# partials# -> 3 true 0 0 }T
\ A part cannot be put into place (a folder has its name): nothing of the run is left.
: folder-at ( c-addr u -- ) out+ s" mkdir " 2swap s+ shell ;
: no-folder ( c-addr u -- ) out+ s" rmdir " 2swap s+ shell ;
T{ s" .ir.sig" folder-at ' good s" cannot write '" said partials# s" .ir.sig" no-folder there#
   -> 4 true 0 0 }T
\ (With an old module file there: that stays whole, but for the part that the folder took.)
T{ ' good runs-with 2drop s" .ir" remove s" .ir" folder-at
   ' good s" cannot write '" said partials# s" .ir" no-folder there# -> 0 4 true 0 4 }T
all-gone

\ A text that comes under a part's name while the file runs stays, and nothing is written.
: text-at ( c-addr u -- ) out+ w/o create-file throw >r s" my notes" r@ write-file throw r> close-file throw ;
: five-and-text ( -- ) five-parts s" .olean.server" text-at ;
' five-and-text is writes
T{ ' good s" cannot write '" said partials# there#  s" .olean.server" out+ slurp-file s" my notes" compare
   -> 4 true 0 1 0 }T
\ A link too, where a module file would go; and one at the name of a part not yet whole.
: link-at ( c-addr u -- ) out+ s" ln -s none " 2swap s+ shell ;
: five-and-link ( -- ) five-parts s" .ir" link-at ;
' five-and-link is writes  all-gone
T{ ' good s" cannot write '" said partials# there# s" .ir" remove -> 4 true 0 0 }T
' five-parts is writes
\ The old FILE.olean cannot be taken away (a folder has come under its name meanwhile).
: five-and-folder ( -- ) five-parts s" .olean" folder-at ;
' five-and-folder is writes   all-gone
T{ ' good s" cannot write '" said partials# s" .olean" no-folder there# -> 4 true 0 0 }T
' five-parts is writes
\ What cannot be read is no module file: a file closed to us, a folder.
: closed ( -- ) s" .olean" out+ w/o create-file throw close-file throw
  s" chmod 000 " s" .olean" out+ s+ shell ;
T{ closed out module-file?  s" src" module-file?  s" .olean" remove -> false false }T

\ Interrupted (a THROW) while the third part is written, or the second put into place.
all-gone
T{ 3 broken-at !  ' good runs-with 2drop 0<> there# partials# -> true 0 0 }T
T{ 2 cut-at !  ' good runs-with 2drop 0<> s" .olean" there? partials# -> true false 0 }T
all-gone

\ ---- The file's own code saves under the module file's name too: Lean's writer saves each
\ name once, so which bytes are Lean's is not known, and none is written.
: saved-again ( -- ) five-parts  0 box s" forged" s" private" added part-saved dec ;
' saved-again is writes
: twice$ ( -- c-addr u ) s" the file's own code saved a module file of this name" ;
T{ ' good twice$ said there# partials# -> 2 true 0 0 }T
T{ ' errors-only s" Lean reported errors" said there# -> 1 true 0 }T
' five-parts is writes
T{ ' good twice$ said there# -> 0 false 5 }T
all-gone
\ A file without a `module` header has one part: more are of its code, each name once or not.
' five-saved is writes
T{ ' good twice$ said there# partials# -> 2 true 0 0 }T
\ With the header they are Lean's.
T{ 1 header !  ' good-module s" module file written: " said there# partials#  0 header ! -> 0 true 5 0 }T
all-gone  ' five-parts is writes

\ ---- Another process gives the verdict (--packed): the parts are left as partials,
\ whatever this one thinks of the file, and nothing is said of them.
: packed-with ( xt c-addr u -- n flag )
  2>r fresh with-o s" MARK" el el-mark 2! ['] ran >string-execute 2r> holds ;
T{ ' good s" moduleFile" packed-with there# partials# -> 0 false 0 5 }T
T{ ' rests-on-A s" moduleFile" packed-with there# partials# -> 0 false 0 5 }T
\ Nothing is saved (Lean, after an error): what an earlier try left there is gone.
' noop is writes
T{ ' errors-only s" moduleFile" packed-with there# partials# -> 1 false 0 0 }T
' five-parts is writes
\ That process takes them over: all in place, or none kept.
: adopted ( -- n ) out output! output-adopt output-parts# ;
T{ ' good s" x" packed-with 2drop  output /output erase  adopted output-place there# partials# -> 5 0 5 0 }T
all-gone
T{ ' good s" x" packed-with 2drop  adopted output-drop there# partials#  adopted -> 5 0 0 0 }T
\ One that cannot be written: none is left, and why is printed.
T{ files-move 1 asked-same !  ' good s" a module file changed while it was in use" packed-with there# partials#
   files-stay -> 2 true 0 0 }T
T{ 5 full-at !  ' good s" cannot write '" packed-with there# partials# -> 0 true 0 0 }T
T{ 2 broken-at !  ' good s" x" packed-with drop 0<> there# partials# -> true 0 0 }T
' saved-again is writes
T{ ' good twice$ packed-with there# partials# -> 0 true 0 0 }T
' five-saved is writes
T{ ' good twice$ packed-with there# partials# -> 0 true 0 0 }T
' five-parts is writes
\ The folder lets nothing go (closed meanwhile): the old file stays, and nothing is placed.
s" lf-elab-shut" scratch-file 2constant shut-dir
: in-shut ( -- c-addr u ) shut-dir s" /x.olean" s+ ;
: shut-with ( c-addr u -- ) s" chmod " 2swap s+ s"  " s+ shut-dir s+ shell ;
: left-in-shut ( -- )   \ five partials there, taken over
  ['] good fresh  output /output erase  in-shut output!  s" MARK" el el-mark 2!
  ['] ran >string-execute 2drop drop
  output /output erase  in-shut output!  output-adopt ;
s" mkdir " shut-dir s+ shell   in-shut w/o create-file throw close-file throw
T{ left-in-shut output-parts#  s" 555" shut-with  output-place  s" 755" shut-with
   swap string-text s" cannot write '" holds  in-shut slurp-file nip
   in-shut s" .server" s+ file-status nip 0= -> 5 4 true 0 false }T
\ With the folder open again they go into place.
T{ left-in-shut output-place  in-shut slurp-file nip 0<>
   in-shut s" .server" s+ file-status nip 0= -> 0 true true }T
\ One of the five that cannot be read there: no smaller module file is made of the others.
: closed-part ( c-addr u -- ) 5 of-set out+ s" chmod 000 " 2swap s+ shell ;
: unread ( c-addr u -- n there# partials# )
  ['] good s" x" packed-with 2drop  closed-part
  adopted drop output-place dup if nip then there# partials# ;
T{ s" .olean.private" unread  s" .olean" unread  s" .ir" unread -> 4 0 0 4 0 0 4 0 0 }T
\ One that is lost; one that is empty; the first; a folder.
: lost-part ( c-addr u -- ) 5 of-set remove ;
: without ( c-addr u -- n there# partials# )
  ['] good s" x" packed-with 2drop  lost-part
  adopted drop output-place dup if nip then there# partials# ;
T{ s" .olean.server" without  s" .olean" without  s" .ir" without -> 5 0 0 5 0 0 5 0 0 }T
T{ ' good s" x" packed-with 2drop  s" .ir" 5 of-set out+ w/o create-file throw close-file throw
   adopted output-place nip there# partials# -> 5 5 0 0 }T
\ Both of the last two lost: the other three are no set of three. (Their numbers say five.)
: both-lost ( -- n there# partials# )
  ['] good s" x" packed-with 2drop  s" .ir.sig" lost-part  s" .ir" lost-part
  adopted drop output-place nip there# partials# ;
T{ both-lost -> 5 0 0 }T
' three-parts is writes  T{ ' good s" x" packed-with 2drop  adopted output-place there# -> 3 0 3 }T  all-gone
' one-part is writes     T{ ' good s" x" packed-with 2drop  adopted output-place there# -> 1 0 1 }T  all-gone
' five-parts is writes
\ A pipe is no part, and is not opened: that would wait for ever.
: piped ( c-addr u -- )
  2dup lost-part 5 of-set out+ s" mkfifo " 2swap s+ shell ;
T{ ' good s" x" packed-with 2drop  s" .olean.server" piped  adopted drop
   output-place swap string-text s" Invalid argument" holds  there# partials# -> 4 true 0 0 }T
\ Two runs that write one file: each has its own partials, and none takes the other's.
: run-left ( n -- )
  ['] good fresh with-o output-run!  s" MARK" el el-mark 2!  ['] ran >string-execute 2drop drop ;
: run-adopted ( n -- parts )  output /output erase output-run! adopted ;
: numbered ( c-addr u -- c-addr' u' ) 4711 8 * 5 + of-set ;
T{ 4711 run-left  s" .olean" numbered there?  s" .ir" numbered there?  partials#  -> true true 0 }T
T{ 4712 run-left  4711 run-adopted output-place  s" .olean" numbered there?  there# -> 5 0 false 5 }T
T{ 4712 run-adopted output-drop  4711 run-adopted  there# -> 5 0 5 }T
all-gone

\ ---- Parts that another process sends (bin/leanforth build): their names, how many will
\ come, then the bytes of each; into place only when all did.
\ (out's text is in the buffer that out+ writes: a copy of it is the file.)
out save-mem 2constant sent-file
: name-of ( k -- c-addr u ) output-names swap array-uget-borrowed string-text ;
: names-right? ( -- flag )
  0 name-of s" .olean" out+ compare  1 name-of s" .olean.server" out+ compare or
  2 name-of s" .olean.private" out+ compare or  3 name-of s" .ir.sig" out+ compare or
  4 name-of s" .ir" out+ compare or  output-names array-size 5 <> or 0= ;
: part-sent ( k -- ) output-names over array-uget-borrowed swap s" bytes " 2>r drop 2r> output-part ;
: sent ( of n -- s code | 0 )   \ n parts come where so many were to be
  output /output erase  sent-file output!  swap output-expect  0 ?do i part-sent loop  output-place ;
T{ sent-file output! names-right? -> true }T
T{ 5 5 sent there# partials#  s" .olean" size-of  s" .ir" size-of -> 0 5 0 6 6 }T  all-gone
T{ 1 1 sent there# -> 0 1 }T  all-gone
T{ 5 4 sent nip there# partials# -> 5 0 0 }T
T{ 5 3 sent nip there# partials# -> 5 0 0 }T
\ (One whose partial has no room: none is placed, and why is said.)
T{ 2 full-at !  5 5 sent 0<> swap string-text s" cannot write '" holds  there# partials#
   -> true true 0 0 }T
all-gone

\ ---- A function in an extension's state: Lean's error, status 1 as `lean` ends.
: function-saved ( -- )
  olean-name 0 box ['] noop 1 0 alloc-closure mk-empty-array 0 box 0 compacted-region-save
  io-result-is-ok abort" saved" ;
' function-saved is writes
T{ ' good fresh with-o ' ran >string-execute 2drop drop front-end-code -> 1 }T
T{ 0 saves-held! front-end-code -> 5 }T

\ ---- JSON
' five-parts is writes
: json-with ( xt c-addr u -- n flag )
  2>r fresh with-o true el el-json ! ['] ran >string-execute 2r> holds ;
T{ ' good s\" \"written\":true,\"parts\":[{\"file\":" json-with -> 0 true }T
T{ ' good s\" .ir\",\"bytes\":136}]}" json-with -> 0 true }T
T{ ' errors-only s\" \"written\":false,\"reason\":\"Lean reported errors\",\"olderThere\":true}" json-with -> 1 true }T
all-gone
T{ ' errors-only s\" \"olderThere\":false}" json-with -> 1 true }T
T{ ' good s" putAside" json-with -> 0 false }T
' one-part is writes
T{ ' good s\" \"bytes\":144}],\"putAside\":[\"" json-with olds -> 0 true 4 }T
all-gone  ' five-parts is writes

\ ---- --package: a ModuleSetup with the main module's name and the package.
: a-setup ( -- x )   \ (Lean's default: seven fields and a Bool)
  0 7 1 alloc-ctor 7 0 do dup i i 100 + box ctor-set loop dup 56 1 ctor-set-uint8 ;
a-setup s" Lean.instInhabitedModuleSetup.default" constant!
: packaged ( -- x ) setup-given @ 0 ctor-get ;
T{ ' good fresh with-o ' ran >string-execute 2drop setup-given @ -> 0 0 box }T
T{ ' good fresh with-o s" mathlib" package! ' ran >string-execute 2drop
   packaged 1 ctor-get 0 ctor-get string-text s" mathlib" compare
   packaged 0 ctor-get main @ name-eq 0<>  packaged 6 ctor-get  packaged 56 ctor-get-uint8 -> 0 0 true 106 box 0 }T

\ ---- The command line, before the seeds are loaded.
: parsed ( -- n ) output /output erase parsed-code ;
T{ arguments{ s" -o" arg+ s" M.olean" arg+ s" a.lean" arg+ parsed output-file s" M.olean" compare package? -> 0 0 false }T
T{ arguments{ s" --package" arg+ s" std" arg+ s" a.lean" arg+ parsed output? package? -> 0 false true }T
T{ arguments{ s" a.lean" arg+ s" -o" arg+ parsed -> 4 }T
T{ arguments{ s" a.lean" arg+ s" --package" arg+ parsed -> 4 }T
: refused-run ( c-addr u -- n flag )
  2>r output /output erase ['] elab-run >string-execute 2r> holds swap 100 - swap ;
T{ arguments{ s" -o" arg+ s" M.olean" arg+ s" --trust-imports" arg+ s" a.lean" arg+
   s" -o is not given with --trust-imports" refused-run -> 4 true }T
T{ arguments{ s" -o" arg+ s" M.olean" arg+ s" --packed" arg+ s" MARK" arg+ s" a.lean" arg+
   s" stopped" refused-run -> 4 true }T
T{ arguments{ s" -o" arg+ plain-olean arg+ s" --compare" arg+ plain-olean arg+ s" a.lean" arg+
   s" --compare reads this file" refused-run -> 4 true }T
\ The same file by another path; the parts beside FILE.olean; the Lean file itself.
T{ arguments{ s" -o" arg+ plain-olean arg+ s" --compare" arg+ s" ./" plain-olean s+ arg+ s" a.lean" arg+
   s" --compare reads this file" refused-run
   arguments{ s" -o" arg+ s" src/../a.olean" arg+ s" --compare" arg+ s" src/../a.olean.private" arg+ s" a.lean" arg+
   s" --compare reads this file" refused-run -> 4 true 4 true }T
T{ arguments{ s" -o" arg+ s" ./Makefile" arg+ s" Makefile" arg+ s" -o: this is the Lean file itself" refused-run
   -> 4 true }T
\ A file of a list is not asked here: its place there is taken by renaming.
T{ arguments{ s" -o" arg+ plain-olean arg+ s" --compare" arg+ plain-olean arg+ s" --packed" arg+ s" M" arg+ s" a.lean" arg+
   parsed -> 0 }T
T{ output /output erase s" Makefile" over-part  s" ./Makefile" output!  s" Makefile" over-part string-text s" ./Makefile" compare
   s" src" over-part -> 0 0 0 }T
T{ arguments{ s" -o" arg+ s" tests/cli" arg+ s" a.lean" arg+ s" it is a folder" refused-run -> 4 true }T
T{ arguments{ s" -o" arg+ s" none/x.olean" arg+ s" a.lean" arg+ s" its folder does not exist" refused-run -> 4 true }T
T{ all-gone s" .ir" link-at  arguments{ s" -o" arg+ out arg+ s" a.lean" arg+
   s" there is another file, no module file" refused-run  s" .ir" remove -> 4 true }T
T{ arguments{ s" -o" arg+ s" Makefile" arg+ s" a.lean" arg+ s" there is another file, no module file" refused-run -> 4 true }T
\ Another file under the name of one of its parts: that is named.
T{ s" .ir" out+ w/o create-file throw close-file throw  out output! output-refused nip
   s" echo a text > " s" .ir" out+ s+ shell  output-refused  s" no module file: " search nip nip
   output-refused s" .ir" out+ holds  s" .ir" remove -> 0 true true }T
\ This run's number: that of the process, or of the one that started it.
: numbered-as ( c-addr u -- n ) el el-mark 2! output-numbered output out-run @ ;
T{ 0 0 numbered-as io-process-get-pid =  s" leanforth-report 1766 3 " numbered-as  s" MARK" numbered-as
   s" leanforth-report x 3 " numbered-as -> true 1766 0 0 }T
0 0 el el-mark 2!
\ Over an empty file, a module file, and in this folder: nothing against it.
: against ( c-addr u -- u ) output /output erase output! output-refused nip ;
: empty-file ( -- ) out w/o create-file throw close-file throw ;
T{ empty-file out against plain-olean against s" new.olean" against s" /" against 0> -> 0 0 0 true }T
\ ---- The process of a file of `build` (cli/build.fs): how it ended, how many parts, whether
\ what it declared is there too (it has an example), and the parts, in one message, which build.fs's own words read again.
' five-parts is writes
all-gone
variable to-slab
: one-listed ( -- )   \ the module x, whose file is beside the scratch files
  scratch-folder msg-new bd bd-folder held!  s" src" bd bd-source 2!
  s\" ok 1\nlf-elab-out 1 0 0 \n" list-got ;
: copy-says ( xt -- mod )   \ xt declares what the file has
  fresh  bd-free al-free  one-listed  /slab allocate throw dup /slab erase to-slab !
  1 to-slab @ slab-open throw  0 to-slab @ ['] file-copy >string-execute 2drop
  to-slab @ slab-data 0 mod dup >r file-got r> ;
: told-part ( k mod -- c-addr u ) made-bytes swap 2* cells + 2@ ;
: mod-says ( mod -- status parts sent? why? )
  {: m :}  m mod-status @ m made-parts @ m any-units? m mod-why @ string-text nip 0<> ;
T{ ' good copy-says mod-says -> 0 5 true true }T
: no-example ( -- ) truth add 0 ends ;
T{ ' no-example copy-says mod-says -> 0 5 false true }T
T{ ' good copy-says 4 over told-part nip 0<> swap 0 swap told-part nip 0<> there# -> true true 0 }T
\ With an error nothing is sent but that and why; so with a module file of the file's own.
T{ ' errors-only copy-says mod-says -> 1 0 false true }T
\ One that stops says with what status, and why.
: runs-out ( -- ) s" the time was up" exit-undecided fail ;
T{ ' runs-out copy-says dup mod-says  s" the time was up" 6 roll mod-why @ string-text 2swap holds -> 2 0 false true true }T
' saved-again is writes
T{ ' good copy-says mod-says drop 2drop 0<> -> true }T
' five-parts is writes
bd-free al-free
lf-rt-private >order  false kept kept-only !  previous   \ (that process reads no other file)
all-gone  output /output erase  ' noop is writes  strict? on
set-order set-current
