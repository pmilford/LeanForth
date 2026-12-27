\ elab's module file: `elab FILE.lean -o FILE.olean [--package NAME]` (docs/user/ELAB.md,
\ "Writing the module file"; docs/design/OWN_BUILD.md, slice 1). Lean's own writeModule
\ makes the parts, inside runFrontend and so before the kernel's last word on the file.
\ So nothing goes to the disk then: the runtime's writer holds back what is saved under
\ one of the file's names (rt/region-write.fs, saves-held!), and output-placed writes it
\ once the run has ended with a status that allows it. Untrusted: a written file is data.
\
\ Interface:
\   output! ( c-addr u -- )   package! ( c-addr u -- )   the command line's -o and --package
\   output? ( -- flag )   output-file ( -- c-addr u )    whether -o was given, and its name
\   output-refused ( -- c-addr u )  why nothing can be written there, asked before the run;
\       "" when nothing is known against it. A file that is there must be a module file (or
\       empty): `-o` with the name of a source by mistake destroys nothing
\   output-there? ( -- flag )  whether a file of that name is there now
\   output-begin ( -- )  from now on what Lean saves under the output's names is held back
\   output-option ( -- opt )  runFrontend's oleanFileName?
\   package? ( -- flag )   whether --package was given
\   setup-option ( name default -- opt )  its setup? then: default (a ModuleSetup, borrowed)
\       with that main module (consumed) and the package
\   output-parts# ( -- n )   how many parts are held back
\   output-placed ( -- 0 | s code )  all written and in place; or why not, a String, and the
\       status to end with: then no file of this run is there
\   output-each ( i*x xt -- j*x )  xt ( i*x c-addr u n -- j*x ) on each part's name and size
\
\ The parts of a file with a `module` header belong together (a later one points into an
\ earlier one). All are written as NAME.partial and closed first, so that a full disk
\ shows before any is in place. Then the old FILE.olean goes, the other parts are renamed
\ into place, and FILE.olean last: at every moment a FILE.olean that is there has its own
\ parts beside it, also when the machine stops between two renames.
\
\ State: one context record, output. Requires slab.fs, partial.fs, bytes.fs, exit-code.fs,
\ array.fs, io.fs, region-write.fs and kexc.fs.

base @ decimal
require ../lib/slab.fs
require ../lib/partial.fs
require ../lib/bytes.fs
require ../lib/exit-code.fs
require ../rt/array.fs
require ../rt/io.fs
require ../rt/region-write.fs
require ../bridge/kexc.fs

bridge-open
import: with-extension System.FilePath.withExtension
import: add-extension System.FilePath.addExtension
lf-bridge-private set-current
begin-structure /output
  2 cells +field out-file      \ -o
  2 cells +field out-package   \ --package
  field: out-names             \ the names of all parts, an Array of Strings
  /slab +field out-partials    \ of /partial, one a part
  field: out-ior               \ the first failure, or 0
  field: out-failed            \ the name that it is of, a String (borrowed)
end-structure
/output context-record: output
lf-bridge set-current
: output! ( c-addr u -- ) output out-file 2! ;
: package! ( c-addr u -- ) output out-package 2! ;
: output-file ( -- c-addr u ) output out-file 2@ ;
: output? ( -- flag ) output-file nip 0<> ;
: package? ( -- flag ) output out-package 2@ nip 0<> ;
: output-there? ( -- flag ) output-file file-status nip 0= ;
lf-bridge-private set-current

\ ---- The names, as Lean makes them (OLeanLevel.adjustFileName and writeModule).
: file-string ( -- s ) output-file mk-string ;
: beside+ ( c-addr u xt -- )   \ xt with-extension or add-extension, of the text
  {: xt :}  mk-string {: ext :}
  file-string ext xt execute output out-names held+  ext dec ;
: part-names ( -- )
  mk-empty-array output out-names !  file-string output out-names held+
  s" server" ['] add-extension beside+  s" private" ['] add-extension beside+
  s" ir.sig" ['] with-extension beside+  s" ir" ['] with-extension beside+ ;
: output-name? ( c-addr u -- flag )
  output out-names @ [: ( c-addr u s -- c-addr u flag )
    string-text 2over compare 0= ;] array-first  nip nip 0<> ;

\ ---- Asked before the run: said now, not minutes after.
: folder-of ( c-addr u -- c-addr' u' )
  2dup [char] / byte-index over = if 2drop s" ." else [char] / before-last 1+ then ;
: folder? ( c-addr u -- flag ) open-dir if drop false else close-dir drop true then ;
: marker? ( c-addr u -- flag ) dup 0= if nip 0= else s" olean" compare 0= then ;
: module-file? ( c-addr u -- flag )
  r/o bin open-file if drop false exit then {: | fid head[ 8 ] :} to fid
  head[ 5 fid read-file if drop 1 then  fid close-file drop  head[ swap marker? ;
: other-file? ( c-addr u -- flag )
  2dup file-status nip if 2drop false else module-file? 0= then ;
lf-bridge set-current
: output-refused ( -- c-addr u )
  output-file folder? if s" it is a folder" exit then
  output-file folder-of folder? 0= if s" its folder does not exist" exit then
  output-file other-file? if s" there is another file, no module file" else 0 0 then ;
: output-begin ( -- ) part-names  ['] output-name? saves-held! ;
: output-option ( -- opt ) output? if file-string option-some else 0 box then ;
lf-bridge-private set-current
\ A ModuleSetup (Lean/Setup.lean): seven fields, name and package? first, and isModule.
7 constant #setup-fields
: setup-of ( name package? default -- setup )
  {: default :}  0 #setup-fields 1 alloc-ctor 1 field! 0 field!
  #setup-fields 2 do default i ctor-get dup inc swap i field! loop
  dup #setup-fields cells 0 ctor-set-uint8 ;
lf-bridge set-current
: setup-option ( name default -- opt )
  >r output out-package 2@ mk-string option-some r> setup-of option-some ;
lf-bridge-private set-current

\ ---- Every part filled, or none.
: part-failed ( fname ior -- ) output out-ior !  output out-failed ! ;
: next-partial ( -- pt ) output out-partials slab-claim-one ?room ;
: part-filled ( fname c-addr u -- )
  output out-ior @ if 2drop drop exit then
  {: fname a u :}
  a u fname string-text next-partial partial-filled ?dup if fname swap part-failed then ;
: partials-dropped ( -- ) ['] partial-drop output out-partials slab-each ;
: parts-filled ( -- )
  /partial dup slab-limit-max output out-partials slab-init ?room
  0 output out-ior !  ['] part-filled saves-held-each ;

\ ---- Into place: FILE.olean away first and there last, when it is not alone.
: final-string ( pt -- s ) partial-final mk-string ;
: placed-or-told ( pt -- )
  output out-ior @ if drop exit then
  dup final-string swap partial-place ?dup if part-failed else dec then ;
: file-itself? ( pt -- flag ) partial-final output-file compare 0= ;
: beside-placed ( pt -- ) dup file-itself? if drop else placed-or-told then ;
: itself-placed ( pt -- )
  dup partial-final nip 0= if drop exit then   \ (placed already: an empty record)
  placed-or-told ;
: ?old-gone ( -- )
  saves-held# 1 > output-there? and 0= if exit then
  output-file delete-file ?dup if file-string swap part-failed then ;
: parts-placed ( -- )
  ?old-gone  output out-ior @ if exit then
  ['] beside-placed output out-partials slab-each
  ['] itself-placed output out-partials slab-each ;
\ (After FILE.olean went: what this run had placed is of no use alone.)
: part-gone ( fname c-addr u -- ) 2drop string-text delete-file drop ;
: ?placed-gone ( -- ) output-there? 0= if ['] part-gone saves-held-each then ;
28 constant errno-no-space  27 constant errno-too-large  122 constant errno-quota
: failure-code ( errno -- code )
  dup errno-no-space =  over errno-too-large = or  swap errno-quota = or
  if exit-limit else exit-malformed then ;
: failure ( -- s code )
  s" cannot write '" msg-new output out-failed @ string-text msg+ s" ': " msg+
  output out-ior @ ior-errno dup >r strerror msg+  r> failure-code ;
lf-bridge set-current
: output-parts# ( -- n ) saves-held# ;
: output-placed ( -- 0 | s code )
  parts-filled  output out-ior @ 0= if parts-placed output out-ior @ if ?placed-gone then then
  output out-ior @ if partials-dropped failure else 0 then ;
lf-bridge-private set-current
: part-given ( i*x xt fname c-addr u -- j*x xt )
  nip {: xt fname u :}  fname string-text u xt execute  xt ;
lf-bridge set-current
: output-each ( i*x xt -- j*x ) ['] part-given saves-held-each drop ;
bridge-close
base !
