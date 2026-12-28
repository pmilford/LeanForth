\ Unit tests of src/lib/partial.fs: a file written whole or not at all. Each step refused in
\ turn (open, write, flush, close, rename, memory), the old file read again after each, and
\ no NAME.partial left. Scratch files: tests/support/scratch.fs.
include ../support/tester.fs
include ../support/scratch.fs
\ The File words, each refused with 77 when its flag is set.
variable no-write  variable no-flush  variable no-close  variable no-rename  variable no-room
: write-file ( c-addr u fid -- ior ) no-write @ if 2drop drop 77 else write-file then ;
: flush-file ( fid -- ior ) flush-file no-flush @ if drop 77 then ;
: close-file ( fid -- ior ) close-file no-close @ if drop 77 then ;
: rename-file ( c-addr u c-addr2 u2 -- ior )
  no-rename @ if 2drop 2drop 77 else rename-file then ;
: allocate ( u -- addr ior ) no-room @ if drop 0 77 else allocate then ;
require ../../src/lib/partial.fs
lf-lib order+

s" lf-partial-unit" scratch-file 2constant path
s" lf-partial-unit.partial" scratch-file 2constant path-partial
s" lf-partial-none/x" scratch-file 2constant path-none
: gone? ( c-addr u -- flag ) r/o open-file if drop true else close-file drop false then ;
create got 64 allot
: text ( -- c-addr u )
  path r/o open-file throw >r got 64 r@ read-file throw got swap r> close-file throw ;
: text? ( c-addr u -- flag ) text compare 0= ;
create pt /partial allot  pt partial-init
create pt2 /partial allot  pt2 partial-init
: empty? ( -- flag ) true /partial 0 ?do pt i + c@ 0= and loop ;
: clean? ( -- flag ) empty? path-partial gone? and ;
: all-on ( -- ) no-write off no-flush off no-close off no-rename off no-room off ;
all-on

\ ---- Whole: nothing under the name before it is placed.
path delete-file drop
T{ s" one" path pt partial-filled -> 0 }T
T{ path gone? path-partial gone? -> true false }T
T{ pt partial-name path-partial compare pt partial-final path compare -> 0 0 }T
T{ pt partial-place s" one" text? clean? -> 0 true true }T
\ In pieces, a longer partial of an earlier run emptied, the old file replaced.
: leftover ( -- )
  path-partial w/o create-file throw >r s" a longer text" r@ write-file throw r> close-file throw ;
T{ leftover path pt partial-open -> 0 }T
T{ s" tw" pt partial-write s" o" pt partial-write s" " pt partial-write -> 0 0 0 }T
T{ s" one" text? pt partial-close pt partial-place -> true 0 0 }T
T{ s" two" text? clean? -> true true }T
\ Empty, and bytes that are no text.
T{ s" " path pt partial-filled pt partial-place text nip -> 0 0 0 }T
create raw 0 c, 10 c, 13 c, 255 c,
T{ raw 4 path pt partial-filled pt partial-place raw 4 text? -> 0 0 true }T
T{ s" two" path pt partial-filled pt partial-place -> 0 0 }T

\ ---- Dropped: closed or still open; an empty record; twice.
T{ s" new" path pt partial-filled pt partial-drop s" two" text? clean? -> 0 true true }T
T{ path pt partial-open pt partial-drop pt partial-drop clean? -> 0 true }T

\ ---- Each step refused: the old file as it was, nothing left.
: refused ( flag-addr -- ior ior' )   \ of filling, of placing (0 when not reached)
  on  s" new" path pt partial-filled dup if 0 else pt partial-place then  all-on ;
T{ no-write refused s" two" text? clean? -> 77 0 true true }T
T{ no-flush refused s" two" text? clean? -> 77 0 true true }T
T{ no-close refused s" two" text? clean? -> 77 0 true true }T
T{ no-room refused s" two" text? clean? -> 77 0 true true }T
T{ no-rename refused s" two" text? clean? -> 0 77 true true }T
T{ s" x" path-none pt partial-filled 0<> clean? -> true true }T

\ ---- Taken over from another process, which closed it: placed, or dropped; none there.
T{ s" adopted" path pt partial-filled  pt partial-leave  pt partial-drop  path pt partial-adopt -> 0 7 0 }T
T{ pt partial-name path-partial compare  s" two" text?  pt partial-place  s" adopted" text? clean? -> 0 true 0 true true }T
T{ s" x" path pt partial-filled  path pt partial-adopt  pt partial-drop  s" adopted" text? clean? -> 0 1 0 true true }T
T{ path pt partial-adopt 0<>  pt partial-drop  s" adopted" text? -> 0 true true }T
T{ no-room on  path pt partial-adopt  all-on  clean? -> 0 77 true }T
\ None there: the record is empty, so a partial that comes later is not dropped with it.
T{ path pt partial-adopt nip 0<>  empty?  leftover  pt partial-drop  path-partial gone?
   path-partial delete-file -> true true false 0 }T

\ One that is there and cannot be read (a folder) is told from none.
s" lf-partial-folder" scratch-file 2constant path-folder
: with-folder ( c-addr u -- )   \ mkdir or rmdir of its partial
  path-folder s+ s" .partial" s+ system ;
: none? ( ior -- flag ) path-none r/o open-file nip = ;
T{ s" mkdir " with-folder  path-folder pt partial-adopt nip dup 0<> swap none?  empty?
   s" rmdir " with-folder -> true false true }T

\ ---- A run's number in the partial's name: two runs that write one file.
T{ 77 pt partial-run!  s" one" path pt partial-filled  pt partial-name path s" .77.partial" s+ compare
   path-partial gone? -> 0 0 true }T
T{ 78 pt2 partial-run!  s" the other" path pt2 partial-filled  pt partial-place  s" one" text?
   pt2 partial-place  s" the other" text? -> 0 0 true 0 true }T
\ The number stays for the next name, until it is taken away; another process adopts by it.
T{ s" left" path pt partial-filled  pt partial-leave  path pt2 partial-adopt nip 0<>
   path pt partial-adopt  pt partial-place  s" left" text? -> 0 true 4 0 0 true }T
T{ -1 1 rshift pt partial-run!  s" big" path pt partial-filled  pt partial-place  s" big" text? -> 0 0 true }T
0 pt partial-run!  0 pt2 partial-run!
T{ clean? -> true }T

\ ---- A link at the partial's place is not written through: its file stays as it was.
s" lf-partial-victim" scratch-file 2constant victim
: victim? ( c-addr u -- flag )
  victim r/o open-file throw >r got 64 r@ read-file throw got swap r> close-file throw compare 0= ;
T{ s" mine" victim pt partial-filled  pt partial-place
   s" ln -s '" victim s+ s" ' '" s+ path-partial s+ s" '" s+ system
   s" new" path pt partial-filled  pt partial-place  s" new" text?  s" mine" victim?
   victim delete-file -> 0 0 0 0 true true 0 }T

\ ---- Two records at once, for two names.
s" lf-partial-unit2" scratch-file 2constant path2
T{ s" a" path pt partial-filled s" b" path2 pt2 partial-filled -> 0 0 }T
T{ pt2 partial-place pt partial-place s" a" text? -> 0 0 true }T
T{ path2 gone? path2 delete-file path delete-file -> false 0 0 }T
depth [if] .( partial.fs: the stack is not empty) cr 1 (bye) [then]
bye
