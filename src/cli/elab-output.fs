\ elab's module file: `elab FILE.lean -o FILE.olean [--package NAME]` (docs/user/ELAB.md,
\ "Writing the module file"; docs/design/OWN_BUILD.md, slice 1). Lean's own writeModule
\ makes the parts, inside runFrontend and so before the kernel's last word on the file.
\ So nothing goes to the disk then: the runtime's writer holds back what is saved under
\ one of the file's names (rt/region-write.fs, saves-held!), and output-placed writes it
\ once the run has ended with a status that allows it. Untrusted: a written file is data.
\
\ Interface:
\   output! ( c-addr u -- )   package! ( c-addr u -- )   -o and --package
\   output? ( -- flag )   output-file ( -- c-addr u )   -o given or not; its name
\   output-refused ( -- c-addr u )  why nothing can be written there, asked before the
\       run; "" when nothing is known against it. A file that is there must be a module
\       file (or empty): `-o` with the name of a source by mistake destroys nothing
\   output-there? ( -- flag )  whether a file of that name is there now
\   output-begin ( -- )  from now on what Lean saves under the output's names is held back
\   output-option ( -- opt )  runFrontend's oleanFileName?
\   package? ( -- flag )   output-package ( -- c-addr u )   --package given or not; NAME
\   setup-option ( name default -- opt )  its setup? then: default (a ModuleSetup,
\       borrowed) with that main module (consumed) and the package
\   output-placed ( -- 0 | s code )  all written and in place; or why not, a String, and
\       the status to end with: then no file of this run is there
\   output-parts# ( -- n )   how many parts were written, or adopted
\   output-each ( i*x xt -- j*x )  xt ( i*x n c-addr u -- j*x ) on each part's
\       size and name
\ For a file whose verdict another process gives (elab --all):
\   output-left ( -- )   all written as NAME.partial and left there; when that fails none
\       is, and why is printed
\   output-adopt ( -- )  in the other process: the partials that are there are its own
\   output-place ( -- 0 | s code )  as output-placed, of them;  output-drop ( -- )  or
\       none is kept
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
lf-bridge-private set-current
begin-structure /part
  /partial +field part-partial
  field: part-fname            \ its name, a String; in place it is the file's
  field: part-bytes
end-structure
begin-structure /output
  2 cells +field out-file      \ -o
  2 cells +field out-package   \ --package
  field: out-names             \ the names of all parts, an Array of Strings
  /slab +field out-parts       \ of /part
  2 cells +field out-failure   \ the first: its ior or 0, and its name, a String
end-structure
/output context-record: output
lf-bridge set-current
: output! ( c-addr u -- ) output out-file 2! ;
: package! ( c-addr u -- ) output out-package 2! ;
: output-file ( -- c-addr u ) output out-file 2@ ;
: output? ( -- flag ) output-file nip 0<> ;
: output-package ( -- c-addr u ) output out-package 2@ ;
: package? ( -- flag ) output-package nip 0<> ;
: output-there? ( -- flag ) output-file file-status nip 0= ;
lf-bridge-private set-current

\ ---- The names, as Lean makes them (OLeanLevel.adjustFileName and writeModule): by
\ System.FilePath's addExtension and withExtension, here in Forth, for a process that has
\ no Lean code loaded. (Of a child of the root, /x, they make a name that begins with //.)
: file-string ( -- s ) output-file mk-string ;
: file-start ( c-addr u -- n ) [char] / before-last-char nip dup if 1+ then ;
: ending-cut ( c-addr u -- c-addr u' )   \ (.x and x have none)
  {: a u :}  a u file-start {: n :}
  a  a u n /string dotted-parent nip ?dup if n + else u then ;
: root-child? ( c-addr u -- flag )
  2dup s" /" string-prefix? -rot file-start 0= and ;
: rooted ( c-addr u -- c-addr' u' )
  2dup root-child? if s" /" msg-new -rot msg+ string-text then ;
: name-kept ( c-addr u c-addr2 u2 -- )   \ the one with the other after it
  2>r msg-new 2r> msg+ output out-names held+ ;
: beside-file ( c-addr u -- )   \ its other parts' names
  2dup s" .server" name-kept  2dup s" .private" name-kept  ending-cut
  2dup s" .ir.sig" name-kept  s" .ir" name-kept ;
: part-names ( -- )
  output out-names dup held-go mk-empty-array swap !  file-string output out-names held+
  output-file rooted beside-file ;
: output-name? ( c-addr u -- flag )
  output out-names @ [: ( c-addr u s -- c-addr u flag )
    string-text 2over compare 0= ;] array-first  nip nip 0<> ;

\ ---- Asked before the run: said now, not minutes after.
: folder-of ( c-addr u -- c-addr' u' )
  2dup [char] / byte-index over = if 2drop s" ." else [char] / before-last-char 1+ then ;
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
  >r output-package mk-string option-some r> setup-of option-some ;
lf-bridge-private set-current

\ ---- Every part filled, or none.
: failed? ( -- flag ) output out-failure @ 0<> ;
: part-failed ( fname ior -- ) output out-failure 2! ;
: part-go ( part -- ) dup part-partial partial-drop  part-fname held-go ;
: parts-go ( -- ) ['] part-go output out-parts slab-free-each ;
: parts-new ( -- )
  parts-go  /part dup slab-limit-max output out-parts slab-init ?room  0 0 part-failed ;
: part-new ( fname -- part )
  output out-parts slab-claim-one ?room  dup /part erase  tuck part-fname held! ;
: part-filled ( fname c-addr u -- )
  failed? if 2drop drop exit then
  {: fname a u :}  fname counted part-new {: part :}  u part part-bytes !
  a u fname string-text part part-partial partial-filled
  ?dup if fname swap part-failed then ;
: partials-dropped ( -- )
  [: part-partial partial-drop ;] output out-parts slab-each ;

: parts-filled ( -- ) parts-new  ['] part-filled saves-held-each ;

\ ---- Into place: FILE.olean away first and there last, when it is not alone.
: place-or-tell ( part -- )
  failed? if drop exit then
  dup part-partial partial-place ?dup 0= if drop exit then
  swap part-fname @ swap part-failed ;
: file-itself? ( part -- flag ) part-fname @ string-text output-file compare 0= ;
: placed-when ( part flag -- ) if place-or-tell else drop then ;
: beside-placed ( part -- ) dup file-itself? 0= placed-when ;
: itself-placed ( part -- ) dup file-itself? placed-when ;
: parts# ( -- n ) output out-parts slab-count ;
: ?old-gone ( -- )
  parts# 1 > output-there? and 0= if exit then
  output-file delete-file ?dup if file-string swap part-failed then ;
: parts-placed ( -- )
  ?old-gone  failed? if exit then
  ['] beside-placed output out-parts slab-each
  ['] itself-placed output out-parts slab-each ;
\ (After FILE.olean went: what this run had placed is of no use alone.)
: part-gone ( part -- ) part-fname @ string-text delete-file drop ;
: ?placed-gone ( -- )
  output-there? 0= if ['] part-gone output out-parts slab-each then ;
28 constant errno-no-space  27 constant errno-too-large  122 constant errno-quota
: failure-code ( errno -- code )
  dup errno-no-space =  over errno-too-large = or  swap errno-quota = or
  if exit-limit else exit-malformed then ;
: failure ( -- s code )
  output out-failure 2@ {: fname ior :}
  s" cannot write '" msg-new fname string-text msg+ s" ': " msg+
  ior ior-errno strerror msg+  ior ior-errno failure-code ;
: ?failure ( -- 0 | s code ) failed? if partials-dropped failure else 0 then ;
\ A partial that another process left is a part of this output. (One of no bytes is none.)
: part-adopted ( fname -- )
  dup counted part-new {: part :}
  string-text part part-partial partial-adopt drop dup part part-bytes !
  0= if part part-go  output out-parts slab-drop then ;
lf-bridge set-current
: output-parts# ( -- n ) parts# ;
: output-adopt ( -- )
  part-names  parts-new  output out-names @ ['] part-adopted array-each ;
: output-place ( -- 0 | s code )
  failed? 0= if parts-placed failed? if ?placed-gone then then  ?failure ;
: output-drop ( -- ) partials-dropped ;
: output-placed ( -- 0 | s code ) parts-filled output-place ;
\ (What this prints is all that the process that adopts the parts can tell of it.)
: output-left ( -- )
  output-adopt output-drop  parts-filled
  ?failure if dup string-text type cr dec then
  [: part-partial partial-leave ;] output out-parts slab-each ;
lf-bridge-private set-current
: part-given ( i*x xt part -- j*x xt )
  {: xt part :}  part part-bytes @ part part-fname @ string-text xt execute  xt ;
lf-bridge set-current
: output-each ( i*x xt -- j*x ) ['] part-given output out-parts slab-each drop ;
bridge-close
base !
