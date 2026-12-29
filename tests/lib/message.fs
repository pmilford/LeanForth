\ Unit tests of src/lib/message.fs: a text in its frame and out of it; the frame cut at each
\ byte, each byte changed, bytes before and after, two messages, other numbers; no room.
include ../support/tester.fs
require ../../src/lib/message.fs
lf-lib order+ lf-lib-private order+
decimal
create wire /slab allot   1 chars 100000 wire slab-init drop
: framed ( c-addr u -- ) wire slab-clear 9 3 1 wire message-into ok? 0= abort" no room" ;
: read-back ( -- c-addr u true | false ) wire slab-data 9 3 1 message-from ;
: same-back? ( c-addr u -- flag )
  2dup framed read-back 0= if 2drop false exit then compare 0= ;

\ The frame itself, and what comes out of it.
s\" a\nbc" framed
T{ wire slab-data s\" message 1 9 3 1 4\na\nbcend 9 3 1 1\n" compare -> 0 }T
T{ s\" a\nbc" same-back? s" " same-back? s\" \n" same-back? -> true true true }T
\ A text that holds a frame of its own is a text.
T{ s\" message 1 9 3 1 0\nend 9 3 1 0\n" same-back? -> true }T
create every 256 allot  : fill-every ( -- ) 256 0 do i every i + c! loop ; fill-every
T{ every 256 same-back? -> true }T

\ Cut at each byte, from either side; each byte changed; a byte more.
s\" one\ntwo\n" framed
: cut-refused? ( -- flag )
  true wire slab-data nip 0 do wire slab-base i 9 3 1 message-from if 2drop drop false then loop ;
: start-refused? ( -- flag )
  true wire slab-data nip 1+ 1 do
    wire slab-data i /string 9 3 1 message-from if 2drop drop false then loop ;
: change ( i -- ) wire slab-base + dup c@ 1 xor swap c! ;
: change-refused? ( -- flag )
  true wire slab-data nip 0 do
    i change read-back if 2drop i 18 26 within and then i change loop ;
T{ cut-refused? start-refused? -> true true }T
\ (A letter of the text itself changed is another text; a line feed is counted.)
T{ change-refused? -> true }T
T{ read-back rot drop -> 8 true }T
T{ s" x" wire slab-append read-back -> outcome-ok false }T
s" one" framed  T{ s" two" 9 3 1 wire message-into read-back -> outcome-ok false }T
\ Another run's, item's or copy's; a length that is no number or too large.
s" one" framed
T{ wire slab-data 8 3 1 message-from wire slab-data 9 4 1 message-from
   wire slab-data 9 3 2 message-from -> false false false }T
T{ s\" message 1 9 3 1 x\noneend 9 3 1 0\n" 9 3 1 message-from -> false }T
T{ s\" message 1 9 3 1 03\noneend 9 3 1 0\n" 9 3 1 message-from -> false }T
T{ s\" message 1 9 3 1 99999999999999999999\none" 9 3 1 message-from -> false }T
\ Lengths that are negative numbers in a cell: the reader does not go out of the text.
T{ s\" message 1 9 3 1 9223372036854775808\noneend 9 3 1 0\n" 9 3 1 message-from -> false }T
T{ s\" message 1 9 3 1 18446744073709551615\noneend 9 3 1 0\n" 9 3 1 message-from -> false }T
T{ s\" message 2 9 3 1 3\noneend 9 3 1 0\n" 9 3 1 message-from -> false }T
T{ s" " 9 3 1 message-from s\" \n\n" 9 3 1 message-from -> false false }T
\ How many bytes a message has, told when all are there: not of any beginning of it, and the
\ same with more behind it. A line that begins no message is one by itself.
s\" one\ntwo" framed   wire slab-count constant whole#
: beginnings ( -- n ) 0 whole# 0 do wire slab-data drop i message-size if drop 1+ then loop ;
T{ beginnings  wire slab-data message-size drop whole# = -> 0 true }T
s\" more\n" wire slab-append throw
T{ wire slab-data message-size drop whole# = -> true }T
T{ s\" accepted\nand more" message-size  s" accepted" message-size -> 9 true false }T
\ No room: slab.fs's outcome, and nothing that could be read; the caller's stack.
create small /slab allot   1 chars 30 small slab-init drop
T{ 5 s" a text longer than the room" 9 3 1 small message-into small slab-data 9 3 1 message-from
   -> 5 outcome-full false }T
T{ s" 0123456789" 9 3 1 small dup slab-clear message-into small slab-data 9 3 1 message-from
   -> outcome-full false }T
T{ s" x" small dup slab-free 9 3 1 3 roll message-into ok? -> false }T
wire slab-free
cr .( src/lib/message.fs: all tests passed) cr bye
