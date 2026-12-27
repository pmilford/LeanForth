\ Unit tests of src/lib/file-sums.fs: each of the three ways by name gives the same sums, in
\ order, over real files; a file changed between the reading and the end has no sum by the
\ second way, and one changed just before goes the third.
include ../support/tester.fs
hex require ../../src/lib/file-sums.fs base @ decimal constant base-after-load
lf-lib-private order+ lf-lib order+
decimal
T{ base-after-load -> 16 }T
create fs /sums allot  fs /sums erase
create text 64 allot
: file$ ( k -- c-addr u )
  case 0 of s" one.txt" endof 1 of s" it's two.txt" endof 2 of s" empty.txt" endof
    drop s" back\slash.txt" 0 endcase ;
: content$ ( k -- c-addr u )
  case 0 of s" abc" endof 1 of s" second file" endof 2 of s" " endof
    drop s" odd" 0 endcase ;
: written ( c-addr u name-addr name-u -- )
  w/o create-file throw {: f :} f write-file throw f close-file throw ;
: made ( n -- ) 0 ?do i content$ i file$ written loop ;
\ A program that reads file k: it is told of before, and its bytes are changed after.
create bytes 32 allot
: reads ( k -- )
  dup file$ fs sums-about  dup file$ slurp-file {: k a u :}
  k file$ a u fs sums+  a u erase  a free throw ;
: all-read ( n -- ) 0 ?do i reads loop ;
: sum$ ( k -- c-addr u ) fs sum@ text sha256-hex text 64 ;
: right? ( k -- flag )
  dup content$ bytes forth-sha256  fs sum@ 32 bytes 32 compare 0= ;
: all-right? ( n -- flag ) true swap 0 ?do i right? and loop ;
: states ( -- n ) 0 fs sums# 0 ?do 10 * i fs sums-files slab-at sum-state @ + loop ;

s" LF_TEST_SCRATCH" getenv dup 0= [if] .( run it by scripts/with-scratch.sh) cr abort [then]
set-dir throw
4 made
T{ fs sums-begin -> 0 }T
T{ 4 all-read  fs sums-end  4 all-right?  fs sums# -> true true 4 }T
T{ 0 sum$ s" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" compare -> 0 }T
T{ fs sums-begin fs sums-end fs sums# -> 0 true 0 }T
T{ s" 0aFf" drop bytes 2 hex>bytes bytes c@ bytes 1+ c@  s" 0azz" drop bytes 2 hex>bytes
   -> true 10 255 false }T

[defined] replace-word sum-program nip 0<> and process-copies? and [if]
: none ( sums -- false ) drop false ;
' none ' system-sums? replace-word
\ The second way. (The files are some seconds old for it: the clock's doubt is taken off.)
: later ( -- ) clock-doubt 1+ 1000 * sleep-ms ;
later
T{ fs sums-begin 3 all-read states -> 0 222 }T
T{ fs sums-end 3 all-right? states -> true true 111 }T
\ (A name that the program writes otherwise has no line, so no sum, and the others have.)
T{ fs sums-begin 4 all-read fs sums-end states -> 0 false 1110 }T
\ Many commands: more names than one takes.
: many-read ( n -- ) 0 ?do 1 reads loop ;
T{ fs sums-begin 9000 many-read fs sums-end 8999 fs sum@ 32 1 content$ bytes forth-sha256
   bytes 32 compare -> 0 true 0 }T
\ Written again between the reading and the end: the same bytes even, but not the same file.
: rewritten ( k -- ) dup content$ rot file$ written ;
T{ fs sums-begin 3 all-read 1 rewritten fs sums-end states -> 0 false 101 }T
\ Another file put in its place, older than the run.
s" other" s" aside.txt" written  later
: replaced ( -- ) s" aside.txt" s" one.txt" rename-file throw ;
T{ fs sums-begin 3 all-read replaced fs sums-end states -> 0 false 11 }T
\ Changed just before it is read: by the third way, at once.
T{ 0 rewritten fs sums-begin 3 all-read states fs sums-end 3 all-right? -> 0 122 true true }T
\ Gone before the end.
T{ later fs sums-begin 3 all-read s" empty.txt" delete-file throw fs sums-end states
   -> 0 false 110 }T
2 content$ 2 file$ written
\ The third way for all.
: no-program ( -- c-addr 0 ) s" " ;
' no-program ' sum-program replace-word
T{ later fs sums-begin 4 all-read states fs sums-end 4 all-right? -> 0 1111 true true }T
\ No room for a file: told at the end, and nothing is thrown.
: room-taken ( -- ) fs sums-files slab-free  /sum 2 fs sums-files slab-init throw ;
T{ fs sums-begin room-taken 3 all-read fs sums-end fs sums# -> 0 false 2 }T
[then]
: all-zero? ( -- flag ) 0 fs /sums bounds ?do i c@ or loop 0= ;
T{ fs sums-free all-zero? -> true }T
cr .( tests/lib/file-sums.fs: all tests passed) cr bye
