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
\   output-run! ( n -- )  this run's number, in the names of its partials: two runs that
\       write one file do not mix their bytes
\   output-refused ( -- c-addr u )  why nothing can be written there, asked before the
\       run; "" when nothing is known against it. A file that is there under one of the
\       five names must be a module file's (or empty): no other file is written over
\   over-part ( c-addr u -- s | 0 )  the part, by its name, that is the same place as this
\       one, which the run reads or writes besides
\   output-there? ( -- flag )  whether a file of that name is there now
\   output-begin ( module? -- )  from now on what Lean saves under the output's names is
\       held back; module?: the file has a `module` header, without which Lean saves one
\   output-option ( -- opt )  runFrontend's oleanFileName?
\   package? ( -- flag )   output-package ( -- c-addr u )   --package given or not; NAME
\   setup-option ( name default -- opt )  its setup? then: default (a ModuleSetup,
\       borrowed) with that main module (consumed) and the package
\   output-placed ( -- 0 | s code )  all written and in place; or why not, a String, and
\       the status to end with: then no file of this run is there
\   output-none? ( -- flag )  no part was saved, or left there to adopt
\   output-parts# ( -- n )   how many parts were written, or adopted
\   output-olds ( -- a-addr )  the new names of old parts put aside, an Array or 0
\   output-each ( i*x xt -- j*x )  xt ( i*x n c-addr u -- j*x ) on each part's
\       size and name
\ For a file whose verdict another process gives (elab --all):
\   output-left ( -- )   all written as NAME.N.partial and left there, N the run's number
\       and how many parts there are (run * 8 + parts); when that fails none is, and why
\       is printed
\   output-adopt ( -- )  in the other process: the partials that are there are its own
\   output-place ( -- 0 | s code )  as output-placed, of them;  output-drop ( -- )  or
\       none is kept
\
\ For a module whose bytes this process has (bridge/built.fs):
\   output-names ( -- names )  the parts' names for -o's file, an Array (borrowed), in the
\       order in which Lean writes them
\   output-expect ( n -- )  n parts will come;  output-part ( fname c-addr u -- )  one of
\       them, written as a partial;  then output-place
\
\ The parts of a file with a `module` header belong together (a later one points into an
\ earlier one). All are written as partials and closed first, so that a full disk shows
\ before any is in place, and nothing is placed unless they are a set that Lean writes, as
\ many as the partials' numbers say: a part that is lost on the way is no smaller module
\ file. Then the old FILE.olean goes, the other parts are renamed into place, and
\ FILE.olean last. An old part that the new set does not have (the `module` header was
\ taken out) is put aside as NAME.T.old, T the time: Lean leaves it, and its import reads
\ an old .ir with the new FILE.olean. So a FILE.olean that is there has its own parts
\ beside it and no others, also when the machine stops between two renames.
\
\ State: one context record, output. Requires slab.fs, partial.fs, folders.fs, bytes.fs,
\ exit-code.fs, find.fs, process.fs, array.fs, io.fs, region.fs, region-write.fs, kexc.fs.

base @ decimal
require ../lib/slab.fs
require ../lib/partial.fs
require ../lib/folders.fs
require ../lib/bytes.fs
require ../lib/exit-code.fs
require ../lib/find.fs
require ../lib/process.fs
require ../rt/array.fs
require ../rt/region-map.fs
require ../rt/io.fs
require ../rt/region.fs
require ../rt/region-write.fs
require ../bridge/kexc.fs

bridge-open
lf-bridge-private set-current
begin-structure /part
  /partial +field part-partial
  field: part-fname            \ its name, a String; in place it is the file's
  field: part-bytes
  field: part-placed           \ true: it is where it belongs
end-structure
begin-structure /output
  2 cells +field out-file      \ -o
  2 cells +field out-package   \ --package
  field: out-run               \ this run's number, or 0
  field: out-several           \ true: the file has a `module` header
  field: out-count             \ how many parts the file's process made
  field: out-names             \ the names of all parts, an Array of Strings
  /slab +field out-parts       \ of /part
  field: out-olds              \ the new names of old parts put aside, an Array, or 0
  2 cells +field out-failure   \ the first: its ior or 0, and its name, a String
end-structure
/output context-record: output
lf-bridge set-current
: output! ( c-addr u -- ) output out-file 2! ;
: package! ( c-addr u -- ) output out-package 2! ;
: output-run! ( n -- ) output out-run ! ;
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
: marker? ( c-addr u -- flag ) dup 0= if nip 0= else olean-marker compare 0= then ;
: module-file? ( c-addr u -- flag )
  r/o bin open-file if drop false exit then {: | fid head[ 8 ] :} to fid
  head[ 5 fid read-file if drop 1 then  fid close-file drop  head[ swap marker? ;
: other-file? ( c-addr u -- flag ) ['] module-file? -rot may-place? 0= ;
: another-file ( -- s | 0 )   \ one that has the name of a part
  output out-names @ [: dup string-text other-file? if else drop 0 then ;] array-first ;
lf-bridge set-current
: over-part ( c-addr u -- s | 0 )
  output? 0= if 2drop 0 exit then  part-names  output out-names @
  [: >r 2dup r@ string-text same-place? r> and ;] array-first  nip nip ;
: output-refused ( -- c-addr u )
  output-file folder? if s" it is a folder" exit then
  output-file folder-of folder? 0= if s" its folder does not exist" exit then
  part-names  another-file ?dup 0= if 0 0 exit then
  s" there is another file, no module file: " msg-new swap string-text msg+ string-text ;
: output-begin ( module? -- )
  output out-several !  part-names  ['] output-name? saves-held! ;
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
  parts-go  /part output out-parts slab-open ?room  0 0 part-failed
  output out-olds held-go ;
\ How many parts were made stands in the partials' names: a lost one is then missed.
: partials-run ( -- n ) output out-run @ 8 * output out-count @ + ;
: part-new ( fname -- part )
  output out-parts slab-claim-one ?room {: part :}  part /part erase
  partials-run part part-partial partial-run!  part part-fname held!  part ;
: part-filled ( fname c-addr u -- )
  failed? if 2drop drop exit then
  {: fname a u :}  fname counted part-new {: part :}  u part part-bytes !
  a u fname string-text part part-partial partial-filled
  ?dup if fname swap part-failed then ;
: partials-dropped ( -- )
  [: part-partial partial-drop ;] output out-parts slab-each ;
: or-dropped ( xt -- )   \ run; a THROW leaves no partial there
  catch ?dup if partials-dropped throw then ;
: parts-filled ( -- )
  parts-new  saves-held# output out-count !  ['] part-filled saves-held-each ;

: parts# ( -- n ) output out-parts slab-count ;
\ Lean writes FILE.olean alone, the first three (compiler.postponeCompile) or all five.
: whole-number? ( n -- flag ) dup 1 = over 3 = or swap 5 = or ;
: part-named? ( k -- flag )   \ part k has bytes and the k-th name
  dup output out-parts slab-at {: k part :}  part part-bytes @ 0<>
  part part-fname @ output out-names @ k array-get-core string-eq and ;
: whole-set? ( -- flag )
  parts# whole-number?  parts# output out-count @ = and 0= if false exit then
  parts# 0 ?do i part-named? 0= if false unloop exit then loop true ;

\ ---- Into place: FILE.olean away first and there last, when it is not alone. (The run
\ took its time: what has the names now is asked for again, all before the first step and
\ each directly before its own.)
: place-or-tell ( part -- )
  failed? if drop exit then
  ['] module-file? over part-partial partial-place-if
  ?dup 0= if true swap part-placed ! exit then
  swap part-fname @ swap part-failed ;
: file-itself? ( part -- flag ) part-fname @ string-text output-file compare 0= ;
: placed-when ( part flag -- ) if place-or-tell else drop then ;
: beside-placed ( part -- ) dup file-itself? 0= placed-when ;
: itself-placed ( part -- ) dup file-itself? placed-when ;
\ An old part that this output has none of: those of the new set are its first names.
: old-part? ( k -- flag )
  dup parts# < if drop false exit then
  output out-names @ swap array-get-core string-text file-status nip 0= ;
: old-parts? ( -- flag )
  0 output out-names @ array-size ['] old-part? find-index dup if nip then ;
: old-name ( fname -- s )
  string-text msg-new s" ." msg+ utime 1000 um/mod nip msg-u+ s" .old" msg+ ;
: old-noted ( s -- )
  output out-olds {: a :}  a @ 0= if mk-empty-array a ! then  a held+ ;
: aside ( k -- )
  output out-names @ swap array-get-core dup old-name {: fname old :}
  fname string-text old string-text rename-new ?dup if
    fname swap part-failed  old dec exit then
  old old-noted ;
: ?old-gone ( -- )
  parts# 1 > old-parts? or output-there? and 0= if exit then
  output-file delete-file ?dup if file-string swap part-failed then ;
: ?olds-aside ( -- )
  output out-names @ array-size 0 ?do
    failed? 0= if i old-part? if i aside then then loop ;
: ?still-ours ( -- )   \ (17: a file of that name exists)
  another-file ?dup if errno-there errno>ior part-failed then ;
: parts-placed ( -- )
  ?still-ours  failed? if exit then  ?old-gone  failed? if exit then
  ?olds-aside  failed? if exit then
  ['] beside-placed output out-parts slab-each
  ['] itself-placed output out-parts slab-each ;
\ (After FILE.olean went: what this run had placed is of no use alone. An old part that
\ was not replaced yet stays.)
: part-gone ( part -- )
  dup part-placed @ if part-fname @ string-text delete-file then  drop ;
: ?placed-gone ( -- )
  output-there? 0= if ['] part-gone output out-parts slab-each then ;
28 constant errno-no-space  27 constant errno-too-large  122 constant errno-quota
: errno+ ( s ior -- s' ) ior-errno strerror msg+ ;   \ what the system says of it
: failure-code ( errno -- code )
  dup errno-no-space =  over errno-too-large = or  swap errno-quota = or
  if exit-limit else exit-malformed then ;
: failure ( -- s code )
  output out-failure 2@ {: fname ior :}
  s" cannot write '" msg-new fname string-text msg+ s" ': " msg+
  ior errno+  ior ior-errno failure-code ;
: ?failure ( -- 0 | s code ) failed? if partials-dropped failure else 0 then ;
\ A partial that another process left is a part of this output. Only one that is not there
\ is none: any other that cannot be read spoils the set.
errno-invalid errno>ior constant ior-invalid   \ "Invalid argument"
: not-adopted ( ior part -- )
  {: ior part :}
  ior ior-errno errno-none = if part part-go  output out-parts slab-drop exit then
  part part-fname @ ior part-failed
  part part-fname @ string-text part part-partial partial-named drop ;
: odd-file? ( s -- flag )   \ neither a file nor a folder, which can be opened
  string-text true name-mode dup if dup stat-plain? swap stat-folder? or 0= then ;
\ (A pipe is never opened: that would wait for its other end. When the name has no room
\ it is empty, which names no file; partial-adopt then says so.)
: odd-partial? ( fname part -- flag )
  part-partial {: pt :}  string-text pt partial-named drop
  pt partial-name mk-string  pt partial-leave  dup odd-file? swap dec ;
: part-taken ( fname part -- n ior )
  2dup odd-partial? if 2drop 0 ior-invalid exit then
  part-partial swap string-text rot partial-adopt ;
: part-adopted ( fname -- )
  dup counted part-new {: part :}
  part part-taken swap part part-bytes !  ?dup if part not-adopted then ;
: not-whole ( -- s code )
  partials-dropped s" its parts are not those that Lean writes" msg-new exit-fault ;
\ Lean's writer saves each part once; a second save is of the file's own code.
: own-saves? ( -- flag )   \ (a file without a `module` header has one part)
  saves-held-twice?  saves-held# 1 > output out-several @ 0= and  or ;
: own-saves-told ( -- s code )
  s" the file's own code saved a module file of this name" msg-new exit-undecided ;
: any-adopted? ( n -- flag )   \ those of a set of n parts
  output out-count !  parts-new  output out-names @ ['] part-adopted array-each
  parts# 0<> failed? or ;
lf-bridge set-current
: output-names ( -- names ) part-names output out-names @ ;
: output-expect ( n -- ) part-names  output out-count ! parts-new ;
: output-part ( fname c-addr u -- ) part-filled ;
: output-parts# ( -- n ) parts# ;
: output-none? ( -- flag ) parts# 0= failed? 0= and ;
: output-olds ( -- a-addr ) output out-olds ;
: output-adopt ( -- )
  part-names  5 any-adopted? ?exit  3 any-adopted? ?exit  1 any-adopted? drop ;
: output-place ( -- 0 | s code )
  failed? if ?failure exit then  whole-set? 0= if not-whole exit then
  ['] parts-placed or-dropped  failed? if ?placed-gone then  ?failure ;
: output-drop ( -- ) partials-dropped ;
\ (What was written may come from pages of a module file that changed: ADR 0038.)
: files-moved ( -- s code )
  partials-dropped s" a module file changed while it was in use" msg-new exit-undecided ;
: parts-right? ( -- flag ) ['] parts-filled or-dropped  regions-same? ;
: output-placed ( -- 0 | s code )
  own-saves? if own-saves-told exit then
  parts-right? if output-place else files-moved then ;
\ (What this prints is all that the process that adopts the parts can tell of it.)
: output-left ( -- )
  output-adopt output-drop  parts-new
  own-saves? if own-saves-told else parts-right? if ?failure else files-moved then then
  if dup string-text type cr dec then
  [: part-partial partial-leave ;] output out-parts slab-each ;
lf-bridge-private set-current
: part-given ( i*x xt part -- j*x xt )
  {: xt part :}  part part-bytes @ part part-fname @ string-text xt execute  xt ;
lf-bridge set-current
: output-each ( i*x xt -- j*x ) ['] part-given output out-parts slab-each drop ;
bridge-close
base !
