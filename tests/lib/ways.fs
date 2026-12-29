\ Unit tests of src/lib/ways.fs (and process.fs's link-text): the names on the way to a file,
\ through folders, links of every kind, .. and /proc; a chain of links without an end; no
\ memory. Scratch folder: tests/support/scratch.fs.
include ../support/tester.fs
include ../support/scratch.fs
\ A test ALLOCATE: it refuses the no-room-th request from now on (0: none).
variable no-room   variable blocks   blocks off   \ and how many are not given back
: allocate ( u -- addr ior )
  no-room @ if -1 no-room +!  no-room @ 0= if drop 0 77 exit then then
  allocate dup 0= negate blocks +! ;
: free ( addr -- ior ) -1 blocks +! free ;
require ../../src/lib/ways.fs
lf-lib order+ lf-lib-private order+

s" lf-ways" scratch-file 2constant top
: in-top ( c-addr u -- c-addr' u' ) top 2swap s+ ;
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;
: in-shell ( c-addr u -- ) s" cd '" top s+ s" ' && " s+ 2swap s+ shell ;
: made ( c-addr u -- ) s" mkdir '" 2swap s+ s" '" s+ shell ;
top made

T{ s" a/b//" plain-name nip  s" /" plain-name nip  s" ///" plain-name nip  s\" a\zb/" plain-name nip
   s" " plain-name nip -> 3 1 1 1 0 }T

\ The names, one after another with a blank between.
create seen 20000 allot  variable seen#
: seen+ ( c-addr u -- ) seen seen# @ + swap dup seen# +! move ;
: noted ( c-addr u -- false ) seen+ s"  " seen+ false ;
: way ( c-addr u -- flag ) 0 seen# ! ['] noted way-any? ;
: way= ( c-addr u c-addr2 u2 -- flag ) 2swap way if 2drop false else seen seen# @ compare 0= then ;
: passes? ( c-addr u -- flag ) seen seen# @ 2swap search nip nip ;   \ a name with its blanks
T{ s" /none/x" s" /none /none/x " way=  s" /none//./x/" s" /none /none/x " way=
   s" /none/../y" s" /none /none/../y " way=  s" /" s" " way= -> true true true true }T
\ An empty name is that of the working folder, and nothing more.
create here-seen 20000 allot  variable here-seen#
: here-way ( -- flag ) s" ." way  seen here-seen seen# @ move  seen# @ here-seen# ! ;
T{ here-way  s" " here-seen here-seen# @ way=  here-seen# @ 0> -> false true true }T
\ It ends where xt says so, over what lies below on the stack.
variable asked#
: third? ( n c-addr u -- n flag ) 2drop 1 asked# +! dup asked# @ = ;
T{ 0 asked# ! 3 s" /a/b/c/d" ' third? way-any?  asked# @ -> 3 true 3 }T
\ A THROW goes through, and the name is let go.
: throws ( c-addr u -- ) 2drop -77 throw ;
: caught ( -- code ) [: s" /a" ['] throws way-any? drop ;] catch ;
T{ caught -> -77 }T

process-copies? [if]
create text 100 allot
: text-of ( c-addr u -- c-addr' n ) text 100 link-text text swap ;
s" mkdir -p a/b real/in && ln -s real to-real && ln -s ../real/in a/up && ln -s to-real twice && ln -s nowhere/x gone && ln -s round1 round2 && ln -s round2 round1 && echo x > real/in/f" in-shell
s" ln -s '" top s+ s" /real' whole" s+ in-shell
T{ s" /to-real" in-top text-of s" real" compare  s" /real" in-top text-of nip 0<  s" /none" in-top text-of nip 0<
   s" /to-real" in-top text 2 link-text -> 0 true true 2 }T
: goes ( c-addr u -- ) in-top way abort" stopped" ;
: by? ( c-addr u -- flag ) s"  " top s+ 2swap s+ s"  " s+ passes? ;
T{ s" /to-real/in/f" goes  s" /to-real" by?  s" /real" by?  s" /real/in/f" by?  s" /to-real/in" by? -> true true true false }T
T{ s" /a/up/f" goes  s" /a/up" by?  s" /a/../real/in/f" by? -> true true }T
T{ s" /twice/in/f" goes  s" /twice" by?  s" /to-real" by?  s" /real/in/f" by? -> true true true }T
T{ s" /whole/in/f" goes  s" /whole" by?  s" /real/in/f" by? -> true true }T
\ A link to what is not there: the name that a file made through it would get.
T{ s" /gone" goes  s" /gone" by?  s" /nowhere/x" by? -> true true }T
\ Two links that lead to each other: 40 times, then the end.
T{ s" /round1" goes  s" /round2" by? -> true }T
\ Forty links one after another, as many as the system goes by, lead to the file.
s" echo x > end; ln -s end n1; for i in $(seq 2 40); do ln -s n$((i-1)) n$i; done" in-shell
T{ s" /n40" in-top file-opens?  s" /n40" goes  s" /end" by? -> true true }T
\ A name from the working folder; the file behind an open one's number.
: now-in ( -- c-addr u ) pad 1000 get-dir ;
T{ s" tests/lib/ways.fs" way  s"  " now-in s+ s" /tests/lib/ways.fs " s+ passes? -> false true }T
: by-number ( -- flag )
  s" /real/in/f" in-top r/o open-file throw {: fid :}
  s" /proc/self/fd/" fid fileno 0 <# #s #> s+ way abort" stopped"  s" /real/in/f" by?  fid close-file throw ;
T{ by-number -> true }T
[then]

\ Every block is given back.
T{ blocks @  s" src/lib" way  blocks @ rot - -> false 0 }T
\ A working folder that the system cannot name (removed meanwhile): true.
create here-was 4096 allot   variable here-was#
: from-nowhere ( c-addr u -- flag )
  here-was 4096 get-dir nip here-was# !
  s" mkdir gone-soon" in-shell  s" /gone-soon" in-top set-dir throw
  s" rmdir '" top s+ s" /gone-soon'" s+ shell  way
  here-was here-was# @ set-dir throw ;
T{ s" x" from-nowhere  s" /none" way -> true false }T

\ No memory: true, for a name and for the first one.
: refused-at ( n c-addr u -- flag ) rot no-room ! ['] noted way-any?  no-room off ;
T{ 1 s" /none" refused-at  2 s" /none" refused-at  3 s" /none" refused-at  1 s" none" refused-at
   3 s" none" refused-at -> true true true true true }T
T{ 0 s" /none" refused-at -> false }T
s" rm -r '" top s+ s" '" s+ shell
bye
