\ Tables of short texts laid down in the dictionary, and a search of one by
\ a caller's test (review F10 of 2026-11-18, s2-finish L1: the OR chains
\ of name comparisons in the front end). A general tool with no Lean
\ knowledge; untrusted.
\
\ A table is a run of counted texts (a count byte of 1 .. 255, then the
\ characters) ended by a zero count. texts-begin ( -- table ) starts one
\ at the aligned dictionary pointer; texts+ ( "text ..." -- ) lays down
\ every blank-separated text on the rest of the input line, up to a \
\ comment (a text that is \ alone ends the line's texts); text,
\ ( c-addr u -- ) lays down one (a length outside 1 .. 255 aborts, before
\ anything is laid down); texts-end ( -- ) ends the table and aligns.
\ Keep the table's address as a constant; a table is read-only once made,
\ so tasks may search one at once.
\
\ texts-find ( x xt table -- entry | 0 ) runs xt ( x c-addr u -- flag ) on
\ x and each text in order and gives the first entry (its counted text)
\ for which it answers true, else 0. texts-index ( x xt table -- i | -1 )
\ is the same search giving that entry's index (0 for the first), else -1
\ (review s3a-decide B4: a table of names standing for numbers). text-next
\ ( entry -- entry' ) steps to the next entry (a zero count: the end).
\ text-at= ( a-addr c-addr u -- flag ) is an xt for both: x is the address of a text's
\ address and length (as 2@ reads them), true for the same text.
\ text-entry ( c-addr u table -- entry | 0 ) and text-index ( c-addr u table -- i | -1 )
\ are the two searches for that very text.
\ texts-at ( k table -- c-addr u ) is the text at index k (0 for the
\ first), the empty text (u = 0) for a k at or past the end (statement
\ review R2, 2026-12-02: a table of names read by number).
\ parse-name-across ( "name" -- c-addr u ) is the next blank-separated
\ name of the input, refilling it as lines end (a table, a row or a
\ statement laid over several lines); the empty text (u = 0) at the end
\ of the input (an EVALUATEd string's end too: REFILL fails there).
\ bytes, ( c-addr u -- ) compiles a text's bytes alone, unaligned (a text
\ laid in parts, as a name joined while loading:
\ simp/simprocs/fixed.fs's sf-dotted,).
\ Cost: one call of xt per text up to the first hit, a linear search meant
\ for tables of tens of texts; no memory beyond the table's bytes (one per
\ text and per character, one for the end, then alignment).
\
\ Example: which of three words starts with a given character, and at
\ which index?
\   texts-begin texts+ dup drop swap
\   texts-end constant stack-words
\   : starts? ( char c-addr u -- flag ) drop c@ = ;
\   char s ' starts? stack-words texts-find count type space
\   char s ' starts? stack-words texts-index .
\   char r ' starts? stack-words texts-find .   \ prints: swap 2 0
\
\ Interface: texts-begin texts+ text, texts-end text-next texts-find
\ texts-index text-at= text-entry text-index texts-at bytes,
\ parse-name-across.
\ State: none of its own; a table is dictionary space laid down while
\ loading. Requires portability.fs and module.fs;
\ helpers are private in lf-lib-private (ADR 0010). Loads in decimal
\ whatever BASE is.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./module.fs

lf-lib-private module-open

: text-room ( u -- u ) dup 1 256 within 0= abort" text,: a text of 1 .. 255 characters" ;
: texts-hit? ( x xt entry -- x xt entry flag ) >r 2dup r@ count rot execute r> swap ;
: entry-is? ( c-addr u entry -- c-addr u entry flag ) 3dup count compare 0= ;
\ The next text of the line; none (0 0) at its end or at a \ comment,
\ whose rest of the line is skipped.
: texts-comment? ( c-addr u -- flag ) s" \" compare 0= ;
: texts-word ( "text" -- c-addr u )
  parse-name 2dup texts-comment? if 2drop source nip >in ! 0 0 then ;

lf-lib set-current
: bytes, ( c-addr u -- ) here swap dup allot move ;
: texts-begin ( -- table ) align here ;
: text, ( c-addr u -- ) text-room dup c, bytes, ;
\ Lay down every text on the rest of the line, up to a \ comment.
: texts+ ( "text ..." -- ) begin texts-word dup while text, repeat 2drop ;
: texts-end ( -- ) 0 c, align ;
: text-next ( entry -- entry' ) count chars + ;
: texts-find ( x xt table -- entry | 0 )
  begin dup c@ while texts-hit? if nip nip exit then text-next repeat
  2drop drop 0 ;
\ The index of the first text xt accepts, or -1 (counted on top of x xt
\ entry as the entries go by).
: texts-index ( x xt table -- i | -1 )
  0 begin over c@ while >r texts-hit? r> swap if nip nip nip exit then
    1+ swap text-next swap repeat 2drop 2drop -1 ;
: text-at= ( a-addr c-addr u -- flag ) rot 2@ compare 0= ;
\ The entry whose text is this one, 0 when the table has none such.
: text-entry ( c-addr u table -- entry | 0 )
  begin dup c@ while entry-is? if nip nip exit then text-next repeat 3drop 0 ;
\ Its index, 0 for the first, or -1.
: text-index ( c-addr u table -- i | -1 )
  0 >r begin dup c@ while entry-is? if 3drop r> exit then
    text-next r> 1+ >r repeat 3drop rdrop -1 ;
\ The text at index k; the end's empty text when the table is shorter.
: texts-at ( k table -- c-addr u )
  swap 0 ?do dup c@ 0= if leave then text-next loop count ;
\ The next name of the input, refilled as lines end; 0 0 at its end.
: parse-name-across ( "name" -- c-addr u )
  begin parse-name dup 0= while 2drop refill 0= if 0 0 exit then repeat ;

module-close
base !   \ the BASE this file was loaded with
