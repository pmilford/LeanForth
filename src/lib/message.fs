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
\ Interface: message-into message-from. Requires portability.fs, bounds.fs, bytes.fs,
\ decimal.fs, outcome.fs, slab.fs and module.fs.
\   message-into ( c-addr u run item copy slab -- outcome )  the text in its frame, at the
\       end of a slab of bytes (slab.fs's outcomes)
\   message-from ( c-addr u run item copy -- c-addr' u' true | false )  the text (it lies
\       in the bytes given), or false when they are not exactly that one message
\
\ Example (a text kept in a slab, then found in it, and not with its last byte missing):
\   create wire /slab allot   1 chars 1000 wire slab-init drop
\   s" 2 lines" 9 3 1 wire message-into .
\   wire slab-data 9 3 1 message-from .  type  wire slab-data 1- 9 3 1 message-from .
\   \ prints: 0 -1 2 lines0
\
\ State: one buffer for a line being written; one thread uses these words. Helpers are
\ private in lf-lib-private. Cost: one pass over the text.

base @ decimal
require ./portability.fs
require ./bounds.fs
require ./bytes.fs
require ./decimal.fs
require ./outcome.fs
require ./slab.fs
require ./module.fs

lf-lib-private module-open
\ A word and at most five numbers of 21 characters at most (a space, 20 digits).
128 constant ml-room
create ml-line ml-room allot
: ml+ ( c-addr u c-addr2 u2 -- c-addr u' ) bytes-append ;
: ml-number+ ( c-addr u n -- c-addr u' ) >r s"  " ml+ r> u>decimal ml+ ;
: ml-numbers+ ( c-addr u run item copy -- c-addr u' )
  {: run item copy :} run ml-number+ item ml-number+ copy ml-number+ ;
: ml-feed+ ( c-addr u -- c-addr u' ) s\" \n" ml+ ;
: ml-new ( -- c-addr 0 ) ml-line 0 ;
\ The line before a text of length bytes, and the one after a text of some lines.
: ml-head ( length run item copy -- c-addr u )
  {: length run item copy :}  ml-new s" message 1" ml+
  run item copy ml-numbers+  length ml-number+ ml-feed+ ;
: ml-tail ( lines run item copy -- c-addr u )
  {: lines run item copy :}  ml-new s" end" ml+
  run item copy ml-numbers+  lines ml-number+ ml-feed+ ;
: feeds ( c-addr u -- n ) 0 -rot bounds ?do i c@ 10 = - loop ;
\ Whether a text begins with another: then the rest of it.
: ml-after ( c-addr u c-addr2 u2 -- c-addr' u' true | false )
  {: a2 u2 :} dup u2 < if 2drop false exit then
  over u2 a2 u2 compare if 2drop false exit then u2 /string true ;
\ The length that the first line names, its fifth number.
: ml-length ( c-addr u -- n true | false )
  10 before-char 5 0 do bl after-char loop
  2dup decimal-digits? if digits>u else 2drop false then ;
\ Whether, of what follows the first line, the text's n bytes and then its last line are
\ all. (n is the sender's word, but never negative: digits>u gives no such number.)
: ml-ended? ( c-addr u n run item copy -- flag )
  {: a u n run item copy :}  u n < if false exit then
  a n feeds run item copy ml-tail  a u n /string compare 0= ;
lf-lib set-current
: message-into ( c-addr u run item copy slab -- outcome )
  {: a u run item copy slab :}
  u run item copy ml-head slab slab-append ?dup if exit then
  a u slab slab-append ?dup if exit then
  a u feeds run item copy ml-tail slab slab-append ;
: message-from ( c-addr u run item copy -- c-addr' u' true | false )
  {: run item copy :}  2dup ml-length 0= if 2drop false exit then {: n :}
  n run item copy ml-head ml-after 0= if false exit then
  2dup n run item copy ml-ended? if drop n true else 2drop false then ;
module-close
base !
