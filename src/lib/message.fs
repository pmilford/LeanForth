\ One text sent through a pipe by a process that may die half way: a frame that a reader
\ can tell to be whole, the right one and the only one. A general tool with no Lean
\ knowledge. On the trust boundary of a caller that believes the process: a text without
\ its whole frame is never given out.
\
\ The frame. A line of ASCII before the text, "message 1 RUN ITEM COPY LENGTH", with the
\ numbers that sender and reader agree on and the text's length in bytes; the text; and a
\ line after it, "end RUN ITEM COPY LINES", with the line feeds counted in the text. The
\ reader is given all that came until the end of the pipe. It writes the two lines itself
\ from the numbers it expects and the text it finds, and compares: any byte missing,
\ changed or added, a second message, or another run's, item's or copy's is no message.
\ This finds what a dying or mistaken sender leaves; it is no signature: whoever can write
\ into the pipe and knows the numbers can write a message.
\
\ Interface: message-into message-from message-size. Requires portability.fs, bytes.fs,
\ decimal.fs, slab.fs, macro.fs, texts.fs and module.fs.
\   message-into ( c-addr u run item copy slab -- outcome )  the text in its frame, at the
\       end of a slab of bytes (slab.fs's outcomes). (The text may not be one that
\       u>decimal has just made: the frame's numbers are written in the same place)
\   message-from ( c-addr u run item copy -- c-addr' u' true | false )  the text (it lies
\       in the bytes given), or false when they are not exactly that one message
\   message-size ( c-addr u -- n true | false )  how many of the bytes that came so far
\       the message has with which they begin, once all of them are there: for a way that
\       stays open after it. (By its first line's word alone: message-from says what it
\       is)
\
\ Example (a text kept in a slab, then found in it, and not with its last byte missing):
\   create wire /slab allot   1 chars 1000 wire slab-init drop
\   s" 2 lines" 9 3 1 wire message-into .
\   wire slab-data 9 3 1 message-from .  type  wire slab-data 1- 9 3 1 message-from .
\   \ prints: 0 -1 2 lines0
\
\ State: none. Helpers are private in lf-lib-private. Cost: one pass over the text.

base @ decimal
require ./outcome.fs
require ./portability.fs
require ./bytes.fs
require ./decimal.fs
require ./slab.fs
require ./module.fs

lf-lib-private module-open
\ A line goes part by part to a word xt ( i*x c-addr u -- j*x ), which writes the parts or
\ finds them: so no line needs a place of its own.
: ml-number ( i*x n xt -- j*x ) {: n xt :} s"  " xt execute  n u>decimal xt execute ;
: ml-line ( i*x c-addr u run item copy n xt -- j*x )
  {: run item copy n xt :}  xt execute
  run xt ml-number  item xt ml-number  copy xt ml-number  n xt ml-number
  s\" \n" xt execute ;
\ The line before a text of length bytes, and the one after a text of some lines.
: ml-head ( i*x run item copy length xt -- j*x )
  {: run item copy length xt :}  s" message 1" run item copy length xt ml-line ;
: ml-tail ( i*x run item copy lines xt -- j*x )
  {: run item copy lines xt :}  s" end" run item copy lines xt ml-line ;
: ml-written ( slab outcome c-addr u -- slab outcome' )
  {: slab done a u :}  slab  done ok? if a u slab slab-append else done then ;
\ The rest of a text after a part that it begins with; then false for all that follow.
: ml-found ( c-addr u flag c-addr2 u2 -- c-addr' u' flag' )
  {: a u found b v :}
  found u v < 0= and if a v b v compare 0= else false then
  if a u v /string true else a u false then ;
: feeds ( c-addr u -- n ) 0 -rot bounds ?do i c@ 10 = - loop ;
\ The length that the first line names, its fifth number.
: ml-length ( c-addr u -- n true | false )
  10 before-char 5 0 do bl after-char loop
  2dup decimal-digits? if digits>u else 2drop false then ;
\ Whether, of what follows the first line, the text's n bytes and then its last line are
\ all. (n is the sender's word, but never negative: digits>u gives no such number.)
: ml-ended? ( c-addr u n run item copy -- flag )
  {: a u n run item copy :}  u n < if false exit then
  a u n /string true  run item copy a n feeds ['] ml-found ml-tail  swap 0= and nip ;
\ Where the line that begins at c-addr ends, if it does.
: line-size ( c-addr u -- n true | false )
  {: a u :}  a u 10 before-char nip dup u < if 1+ true else drop false then ;
lf-lib set-current
: message-into ( c-addr u run item copy slab -- outcome )
  {: a u run item copy slab :}
  slab outcome-ok  run item copy u ['] ml-written ml-head  a u ml-written
  run item copy a u feeds ['] ml-written ml-tail  nip ;
: message-from ( c-addr u run item copy -- c-addr' u' true | false )
  {: run item copy :}  2dup ml-length 0= if 2drop false exit then {: n :}
  true run item copy n ['] ml-found ml-head 0= if 2drop false exit then
  2dup n run item copy ml-ended? if drop n true else 2drop false then ;
: message-size ( c-addr u -- n true | false )
  {: a u :}  a u line-size 0= if false exit then {: head :}
  a u ml-length 0= if head true exit then
  dup u head - < 0= if drop false exit then  head + {: text :}
  a u text /string line-size if text + true else false then ;
module-close
base !
