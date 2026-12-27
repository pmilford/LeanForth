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
: partial? ( c-addr u -- flag ) s" .partial" s+ there? ;
: partials# ( -- n ) 0 [: partial? if 1+ then ;] endings-each ;

\ ---- What Lean's writer does: a part of a module file, a text.
: part-saved ( opt c-addr u fname -- opt' )
  {: prev a u fname :}
  a u mk-string mk-empty-array {: x none :}
  fname 0 box x none prev 0 compacted-region-save
  dup io-result-is-ok 0= abort" part not saved"
  io-result-take-value option-some  x dec none dec fname dec ;
: olean-name ( -- s ) olean @ 0 ctor-get dup inc ;
: ended-name ( c-addr u xt -- s ) {: xt :} mk-string olean-name swap xt execute ;
: added ( c-addr u -- s ) ['] add-extension ended-name ;
: ending ( c-addr u -- s ) ['] with-extension ended-name ;
: one-part ( -- ) olean @ scalar? ?exit  0 box s" constants" olean-name part-saved dec ;
: five-parts ( -- )
  olean @ scalar? ?exit
  0 box s" constants" olean-name part-saved  s" for servers" s" server" added part-saved
  s" private ones" s" private" added part-saved dec
  0 box s" signatures" s" ir.sig" ending part-saved s" code" s" ir" ending part-saved dec ;
: with-o ( -- ) output /output erase  out output! ;
: runs-with ( xt -- n c-addr u ) fresh with-o ['] ran >string-execute ;
: said ( xt c-addr u -- n flag ) 2>r runs-with 2r> holds ;
' one-part is writes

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

\ ---- The disk refuses: nothing of the run is left, the old files stay or are gone as said.
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;
: linked ( c-addr u -- )   \ the partial of an ending is /dev/full
  s" .partial" s+ out+ s" ln -s /dev/full " 2swap s+ shell ;
\ A full disk at the last part: the old five stay, whole.
T{ s" .ir" linked ' good s" No space left on device" said there# partials# -> 3 true 5 0 }T
all-gone
T{ s" .olean" linked ' good s" module file not written: " said there# partials# -> 3 true 0 0 }T
\ A part cannot be put into place (a folder has its name): nothing of the run is left.
: folder-at ( c-addr u -- ) out+ s" mkdir " 2swap s+ shell ;
: no-folder ( c-addr u -- ) out+ s" rmdir " 2swap s+ shell ;
T{ s" .ir.sig" folder-at ' good s" cannot write '" said partials# s" .ir.sig" no-folder there#
   -> 4 true 0 0 }T
T{ ' good runs-with 2drop s" .ir" remove s" .ir" folder-at
   ' good s" cannot write '" said partials# s" .ir" no-folder there# -> 0 4 true 0 0 }T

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
   s" this is the file that --compare reads" refused-run -> 4 true }T
T{ arguments{ s" -o" arg+ s" tests/cli" arg+ s" a.lean" arg+ s" it is a folder" refused-run -> 4 true }T
T{ arguments{ s" -o" arg+ s" none/x.olean" arg+ s" a.lean" arg+ s" its folder does not exist" refused-run -> 4 true }T
T{ arguments{ s" -o" arg+ s" Makefile" arg+ s" a.lean" arg+ s" there is another file, no module file" refused-run -> 4 true }T
\ Over an empty file, a module file, and in this folder: nothing against it.
: against ( c-addr u -- u ) output /output erase output! output-refused nip ;
: empty-file ( -- ) out w/o create-file throw close-file throw ;
T{ empty-file out against plain-olean against s" new.olean" against s" /" against 0> -> 0 0 0 true }T
all-gone  output /output erase  ' noop is writes  strict? on
set-order set-current
