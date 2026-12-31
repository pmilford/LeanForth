\ Unit tests of src/lib/file-sums.fs: each of the three ways by name gives the same sums, in
\ order, over real files; a file changed between the reading and the end has no sum by the
\ second way, and one changed just before goes the third.
include ../support/tester.fs
include ../support/open-files.fs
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
\ What the system does not say of a file: a name too long, one that is not there. (By the
\ second way such a file is hashed as it is read, by the third.)
create long 5000 allot  long 5000 char a fill
T{ long 5000 fs stat-asked?  s" gone.txt" fs stat-asked?  s" gone.txt" file-opens? -> false false false }T
T{ 2 made fs sums-begin 2 all-read  0 fs sum-file s" one.txt" compare  1 fs sum-file nip -> 0 0 12 }T
\ No room for a name: told at the end; the first of two reasons is the one kept.
: names-taken ( -- ) fs sums-names slab-free  1 8 fs sums-names slab-init throw ;
T{ fs sums-begin names-taken 3 all-read fs sums-end  outcome-invalid fs sum-fault
   fs sums-fault @ outcome-full = -> 0 false true }T

\ A line of the program is the sum of the file it names and of no other.
: line-of ( k -- c-addr u )   \ 64 digits, two blanks and the name of file k
  s" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  " rot file$ s+ ;
: line-for? ( k -- flag ) line-of 0 fs sums-files slab-at fs sum-line? ;
T{ fs sums-begin 1 all-read  0 line-for? 1 line-for? -> 0 true false }T

\ A sum at once, where this host makes it so; the files from one on taken back and read again.
: now-sum? ( k -- flag )   \ the last file's sum, there by now, is file k's
  content$ bytes forth-sha256  fs sum-now dup if 32 bytes 32 compare 0= then ;
T{ fs sums-begin throw fs sum-now  fs sums# fs sums-cut  fs sums# -> 0 0 }T
: cut-again ( -- n )   \ files 0, 1, 2; then 2 again in the place of 1
  fs sums-begin throw 3 all-read  1 fs sums-cut fs sums#  2 reads ;
T{ cut-again  fs sums-end  fs sums#  0 right?  1 fs sum-file s" empty.txt" compare
   1 sum$ s" e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" compare
   -> 1 true 2 true 0 0 }T
T{ fs sums-begin throw 1 reads fs sums-end drop 1 now-sum? 0 now-sum? -> true false }T

[defined] replace-word sum-program nip 0<> and process-copies? and [if]
: none ( sums -- false ) drop false ;
' none ' system-sums? replace-word
\ The second way. (The files are some seconds old for it: the clock's doubt is taken off.)
: later ( -- ) clock-doubt 1+ 1000 * sleep-ms ;
later
T{ fs sums-begin 3 all-read states -> 0 222 }T
T{ fs sums-end 3 all-right? states -> true true 111 }T
T{ fs sums-begin 1 all-read fs sum-now fs sums-end 0 now-sum? -> 0 0 true true }T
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
\ A file that the system did not know when it was opened is hashed at once.
T{ fs sums-begin s" gone.txt" fs sums-about s" gone.txt" s" abc" fs sums+  states -> 0 1 }T
\ Gone after it was read, though the program had an answer for it.
T{ later fs sums-begin 0 reads  s" one.txt" delete-file throw
   0 fs sums-files slab-at fs still-same? -> 0 false }T
0 content$ 0 file$ written
\ A command without room: for the program's name, for a file's.
: command-taken ( n -- ) fs sums-command slab-free  1 swap fs sums-command slab-init throw ;
: too-small? ( n -- flag )
  later  fs sums-begin throw  command-taken  1 reads  fs sums-end 0=  fs sums-fault @ outcome-full = and ;
T{ 8 too-small?  30 too-small? -> true true }T
\ No pipe stays open after its answer.
T{ later open#  fs sums-begin throw 3 all-read fs sums-end drop  open# = -> true }T
\ A program that cannot be started answers nothing; one that is not there is not taken.
: no-pipe ( c-addr u -- 0 ior ) 2drop 0 -1 ;
' no-pipe ' pipe-from replace-word
T{ later fs sums-begin 1 reads fs sums-end states -> 0 false 0 }T
: nowhere ( c-addr u -- false ) 2drop false ;
' nowhere ' file-opens? replace-word
T{ sum-program nip -> 0 }T
\ The third way for all.
: no-program ( -- c-addr 0 ) s" " ;
' no-program ' sum-program replace-word
T{ later fs sums-begin 4 all-read states fs sums-end 4 all-right? -> 0 1111 true true }T
\ No room for a file: told at the end, and nothing is thrown.
: room-taken ( -- ) fs sums-files slab-free  /sum 2 fs sums-files slab-init throw ;
T{ fs sums-begin room-taken 4 all-read fs sums-end fs sums# -> 0 false 2 }T
\ No memory for any of the three stores.
variable stores-left
: scarce ( unit slab -- outcome )
  stores-left @ 0= if 2drop outcome-exhausted exit then  -1 stores-left +!
  over slab-limit-max swap slab-init ;
' scarce ' slab-open replace-word
: begun-with ( n -- outcome ) stores-left !  fs sums-begin ;
T{ 0 begun-with 1 begun-with 2 begun-with 3 begun-with
   -> outcome-exhausted outcome-exhausted outcome-exhausted 0 }T
[then]
: all-zero? ( -- flag ) 0 fs /sums bounds ?do i c@ or loop 0= ;
T{ fs sums-free all-zero? -> true }T
cr .( tests/lib/file-sums.fs: all tests passed) cr bye
