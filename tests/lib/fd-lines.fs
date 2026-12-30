\ Unit tests of src/lib/fd-lines.fs: lines through a pipe: whole, in pieces, empty, without
\ a last line feed, too long, longer than what is read at once.
include ../support/tester.fs
require ../../src/lib/fd-lines.fs
lf-lib order+ lf-lib-private order+
decimal
create ls /fd-lines allot  ls /fd-lines erase
process-copies? [if]
variable to-it   variable from-it
: opened ( n -- ) pipe-open 0= throw to-it ! dup from-it ! swap ls fd-lines-begin ;
: says ( c-addr u -- ) to-it @ fd-write-all 0= throw ;
: all-said ( -- ) to-it @ fd-close ;
: closed ( -- ) ls fd-lines-end from-it @ fd-close ;
: is? ( c-addr u -- flag ) ls fd-line if 2swap compare 0= else 2drop false then ;
100 opened
T{ s\" one\n\nthree\nfo" says  s" one" is? s" " is? s" three" is? -> true true true }T
T{ s\" ur\nlast" says all-said  s" four" is? ls fd-line-cut? s" last" is? ls fd-line ls fd-line
   -> true false true false false }T
closed
\ At the limit, one over it, far over it; the line after one that was cut is whole.
4 opened
T{ s\" four\nfiver\nx\nmuch longer\n\ny\n" says  s" four" is? ls fd-line-cut?  s" five" is? ls fd-line-cut?
   s" x" is? ls fd-line-cut?  s" much" is? s" " is? s" y" is?
   -> true false true true true false true true true }T
T{ s" cut at its end" says all-said  s" cut " is? ls fd-line-cut? ls fd-line -> true true false }T
closed
\ Longer than a piece and than what a pipe holds: a copy writes it.
create big 200000 allot  big 200000 char b fill
: writes ( -- ) big 200000 says s\" \nafter\n" says 0 process-end ;
: from-copy ( -- ) process-fork dup 0= if writes then drop all-said ;
1000000 opened from-copy
T{ big 200000 is? ls fd-line-cut? s" after" is? ls fd-line -> true false true false }T
closed
100 opened from-copy
T{ big 100 is? ls fd-line-cut? s" after" is? ls fd-line -> true true true false }T
closed
[then]
cr .( src/lib/fd-lines.fs: all tests passed) cr bye
