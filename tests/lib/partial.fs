\ Unit tests of src/lib/partial.fs: a file written whole or not at all. Each step refused in
\ turn (open, write, flush, close, rename, memory), the old file read again after each, and
\ no NAME.partial left. Scratch files: tests/support/scratch.fs.
include ../support/tester.fs
include ../support/scratch.fs
\ The File words, each refused with 77 when its flag is set.
variable no-write  variable no-flush  variable no-close  variable no-rename  variable no-room
variable no-create
: create-file ( c-addr u fam -- fid ior )
  no-create @ if drop 2drop 0 77 else create-file then ;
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
: all-on ( -- ) no-write off no-flush off no-close off no-rename off no-room off
  no-create off ;
all-on

\ ---- Whole: nothing under the name before it is placed.
path delete-file drop
T{ s" one" path pt partial-filled -> 0 }T
T{ path gone? path-partial gone? -> true false }T
T{ pt partial-name path-partial compare pt partial-final path compare -> 0 0 }T
T{ pt partial-place s" one" text? clean? -> 0 true true }T
\ In pieces, the old file replaced. A partial that is there, of an earlier run or
\ anybody's, stays: another name is taken.
: leftover ( -- )
  path-partial w/o create-file throw >r s" a longer text" r@ write-file throw r> close-file throw ;
T{ leftover path pt partial-open -> 0 }T
T{ s" tw" pt partial-write s" o" pt partial-write s" " pt partial-write -> 0 0 0 }T
T{ s" one" text? pt partial-close pt partial-place -> true 0 0 }T
: exists-ior ( -- ior ) -512 17 - ;
: at ( c-addr u -- c-addr' u' ) path 2swap s+ ;   \ a name that begins with the path
: gone-at? ( c-addr u -- flag ) at gone? ;
T{ s" two" text? empty?  path-partial slurp-file s" a longer text" compare  s" .1.partial" gone-at?
   -> true true 0 true }T
\ With a run's number only that name will do: another process looks for it.
: taken ( c-addr u -- ) at w/o create-file throw close-file throw ;
T{ s" .7.partial" taken  7 pt partial-run!  s" x" path pt partial-filled  s" .7.partial" at delete-file
   s" two" text?  0 pt partial-run!  empty? -> exists-ior 0 true true }T
\ All hundred names taken: none is written over.
: numbered ( n -- c-addr u ) s" ." rot n>decimal s+ s" .partial" s+ ;
: hundred ( xt -- ) {: xt :} 100 1 do i numbered xt execute loop ;
T{ ' taken hundred  path pt partial-open  empty?  s" .100.partial" gone-at? -> exists-ior true true }T
T{ s" .99.partial" at delete-file  s" last" path pt partial-filled
   pt partial-name s" .99.partial" at compare  pt partial-drop  s" .99.partial" gone-at? -> 0 0 0 true }T
: not-there ( c-addr u -- ) at delete-file drop ;
T{ ' not-there hundred  path-partial delete-file  clean? -> 0 true }T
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

\ ---- A link at the partial's place is not written through: its file stays as it was, and
\ so does the link, also one that leads nowhere (where the system can be asked).
s" lf-partial-victim" scratch-file 2constant victim
: victim? ( c-addr u -- flag )
  victim r/o open-file throw >r got 64 r@ read-file throw got swap r> close-file throw compare 0= ;
: link-to-victim ( c-addr u -- )   \ the link's name
  s" ln -s '" victim s+ s" ' '" s+ 2swap s+ s" '" s+ system $? throw ;
: link-there? ( c-addr u -- flag ) s" test -L '" 2swap s+ s" '" s+ system $? 0= ;
T{ s" mine" victim pt partial-filled  pt partial-place  path-partial link-to-victim
   s" new" path pt partial-filled  pt partial-place  s" new" text?  s" mine" victim?
   path-partial link-there? -> 0 0 0 0 true true true }T
process-copies? [if]
T{ victim delete-file  s" newer" path pt partial-filled  victim gone?  pt partial-place
   path-partial link-there?  path-partial delete-file -> 0 0 true 0 true 0 }T
[else]  victim delete-file throw  path-partial delete-file throw  [then]

\ ---- Placed only over what the caller lets go.
s" yes" 2constant ours   variable asked#
: ours? ( c-addr u -- flag ) 1 asked# +!  slurp-file ours compare 0= ;
: put ( c-addr u -- ) path pt partial-filled throw  pt partial-place throw ;
: over? ( c-addr u -- ior ) path pt partial-filled throw  ['] ours? pt partial-place-if ;
: may? ( -- flag ) ['] ours? path may-place? ;
T{ path delete-file  asked# off  may?  ours over?  ours text? clean? asked# @ -> 0 true 0 true true 0 }T
T{ may?  s" yes!" over?  s" yes!" text? clean? asked# @ -> true 0 true true 2 }T
T{ may?  s" no" over?  s" yes!" text? clean? -> false exists-ior true true }T
process-copies? [if]
\ A link, a folder and a pipe are never replaced, nor even asked for.
: stays? ( -- ior flag ) asked# off  may? throw  s" no" over?  asked# @ 0= clean? and ;
T{ path delete-file  ours victim pt partial-filled  pt partial-place  path link-to-victim
   stays?  path link-there?  ours victim?  victim delete-file -> 0 0 0 exists-ior true true true 0 }T
T{ stays?  path link-there?  victim gone?  path delete-file -> exists-ior true true true 0 }T
: with-path ( c-addr u -- ) s"  '" s+ path s+ s" '" s+ system $? throw ;
T{ s" mkdir" with-path stays? s" rmdir" with-path  s" mkfifo" with-path stays? path delete-file
   -> exists-ior true exists-ior true 0 }T
[then]
\ What comes under the name after the caller asked stays: it is asked for again.
T{ path delete-file drop  may?  s" new" path pt partial-filled  s" a text" path pt2 partial-filled
   pt2 partial-place  ' ours? pt partial-place-if  s" a text" text?  clean?
   -> true 0 0 0 exists-ior true true }T
\ A name that nothing can have, and one of which nothing is known.
s" lf-partial-unit/x" scratch-file 2constant path-under   \ below a file
path delete-file drop  s" a text" put
T{ ' ours? path-under may-place?  ' ours? path-none may-place? -> true true }T
create long 5000 allot  long 5000 char a fill
T{ s" x" long 5000 pt partial-filled 0<>  empty? -> true true }T
process-copies? [if]
T{ ' ours? long 5000 may-place?  no-room on  may?  all-on -> false false }T
[then]
process-copies? [if]
\ The rename refused for another reason: the ior is the system's, nothing is left.
T{ s" x" path pt partial-filled  path-partial delete-file  ' ours? pt partial-place-if
   s" a text" text? clean? -> 0 0 -512 2 - true true }T
[then]


\ ---- A text of a caller's, over nothing but what xt lets go; a stream is written to as it is.
[defined] epiper [if]
: sh ( c-addr u -- ) system $? abort" sh" ;
: sh-path ( c-addr u -- ) s"  '" s+ path s+ s" '" s+ sh ;   \ a command about the path
: put-text ( c-addr u -- ior ) ['] ours? path text-written ;
T{ path delete-file drop  ours put-text ours text?  s" new" put-text s" new" text?
   clean? -> 0 true 0 true true }T
T{ s" a text" put  s" ours 3" put-text  s" a text" text? clean? -> exists-ior true true }T
T{ ' ours? s" /dev/null" may-write?  ' ours? s" /dev/null" may-place?  s" x" ' ours? s" /dev/null" text-written
   s" /dev/null" stream?  path stream?  path-none stream?  s" /dev" stream? -> true false 0 true false false false }T
\ Through a link to it, which stays; not through one to a file or to nothing.
: linked ( c-addr u -- ) path delete-file drop  s" ln -s " 2swap s+ sh-path ;
: link? ( -- ) s" test -L" sh-path ;
T{ s" /dev/null" linked  s" ours" put-text link? path stream? -> 0 true }T
T{ s" /dev/full" linked  s" ours" put-text 0<> link? -> true }T
\ (A long text fails while it is written, a short one when the file is closed.)
300000 allocate throw constant long-text   long-text 300000 bl fill
T{ long-text 300000 put-text 0<> link? -> true }T   long-text free throw
\ A plain file that took the stream's name after it was asked: refused, its bytes kept.
lf-lib-private order+ ' stream-written previous constant into-stream
: stream-written ( c-addr u name-addr name-u -- ior ) into-stream execute ;
T{ path delete-file drop  s" somebody wrote this" put  s" NEW" path stream-written  s" somebody wrote this" text?
   s" NEW" s" /dev/null" stream-written  s" NEW" path-none stream-written 0= -> exists-ior true 0 false }T
T{ s" lf-no-such-target" linked  s" ours" put-text link?  ' ours? path may-write? -> exists-ior false }T
\ A pipe with a name: somebody reads it, and the pipe is there afterwards.
: got$ ( -- c-addr u ) path s" .got" s+ ;
: read-by-other ( -- ) s" cat '" path s+ s" ' > '" s+ got$ s+ s" ' &" s+ sh ;
: come? ( u -- flag )   \ until u bytes came, at most 30 s
  300 0 do got$ slurp-file nip over = if drop true unloop exit then 100 ms loop drop false ;
T{ path delete-file drop  s" mkfifo" sh-path  read-by-other  ' ours? path may-write?  s" through" put-text
   7 come?  got$ slurp-file s" through" compare  s" test -p" sh-path -> true 0 true 0 }T
\ One that may not be opened: said so, and it stays.
T{ s" chmod 0" sh-path  s" shut" put-text 0<>  s" test -p" sh-path -> true }T
got$ delete-file path delete-file or throw
[then]

\ ---- A host that makes no system call, or a disk without such a rename: the same rules,
\ asked with the File words.
[defined] replace-word [if]
\ The new name is ours and yet not opened: it goes again. No memory for a name: said so.
T{ no-create on  path pt partial-open  no-create off  path-partial gone?  empty? -> 77 true true }T
T{ ours put  no-room on  path victim rename-new  no-room off  ours text?  victim gone?
   -> -512 12 - true true }T
variable the-errno
: no-claim ( c-addr u -- errno ) 2drop errno-no-call ;
: no-stat ( c-addr u a-addr follow? -- errno ) 2drop 2drop errno-no-call ;
: no-placing ( c-addr u c-addr2 u2 -- errno ) 2drop 2drop the-errno @ ;
: without-calls ( -- )
  ['] no-claim ['] name-claimed replace-word  ['] no-placing ['] name-placed replace-word ;
: rules? ( -- flag )   \ nothing there; ours; a text; the partial's name taken
  path delete-file drop  ours over? 0=  ours over? 0= and  ours put  s" no!" over? 0= and
  s" no" over? exists-ior = and  leftover s" yes" over? exists-ior = and
  s" no!" text? and  path-partial delete-file 0= and  clean? and ;
without-calls
T{ 22 the-errno !  rules?  5 the-errno !  s" x" over?  clean? -> true -512 5 - true }T
\ (An open file that cannot be asked is no stream, whatever the record has.)
: no-fid-stat ( fid a-addr -- errno ) nip >r s" /dev/null" r> true name-stat drop errno-no-call ;
' no-fid-stat ' fid-stat replace-word
T{ s" x" s" /dev/null" stream-written -> exists-ior }T
' no-stat ' name-stat replace-word
T{ errno-no-call the-errno !  rules? -> true }T
[then]

\ ---- A file renamed, but over nothing.
T{ ours put  path victim rename-new  path gone?  victim path rename-new  s" no" victim pt partial-filled
   pt partial-place  victim path rename-new  ours text?  victim delete-file
   -> 0 true 0 0 0 exists-ior true 0 }T

\ ---- Two records at once, for two names.
s" lf-partial-unit2" scratch-file 2constant path2
T{ s" a" path pt partial-filled s" b" path2 pt2 partial-filled -> 0 0 }T
T{ pt2 partial-place pt partial-place s" a" text? -> 0 0 true }T
T{ path2 gone? path2 delete-file path delete-file -> false 0 0 }T
depth [if] .( partial.fs: the stack is not empty) cr 1 (bye) [then]
bye
