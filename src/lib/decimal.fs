\ Decimal numbers as text, and decimal text as numbers, whatever BASE is.
\ A general tool with no Lean knowledge; untrusted. Written for the dozen
\ modules that each saved BASE, switched to decimal, formatted or read a
\ number and restored BASE by hand, most of them losing BASE when a THROW
\ came out in between (library audit 2026-11-13, action 7; plan 9.4.8d),
\ and for json.fs's digit reader, moved here.
\
\ The method. in-base runs a word with BASE set under CATCH and restores
\ BASE on both paths, passing a THROW on (bounds.fs's cell-with, the same
\ for any cell); in-decimal is in-base with ten.
\ The text words build pictured numeric output (<# #s #>) inside in-base,
\ so their text is the host's transient pictured-output buffer: valid
\ until the next pictured output (another number formatted, by these
\ words or by . or .r); copy it to keep it. u>hex writes hexadecimal
\ digits as the host's # does (upper case on Gforth). Reading is by hand,
\ digit by digit, never by >NUMBER, so BASE does not matter to it:
\ digits>u gives the value of a run of decimal digits when it fits in a
\ nonnegative cell, leading zeros skipped, decimal>u the value modulo the
\ cell size (unchecked: digits only); skip-zeros drops leading zeros.
\ decimal-digit? tests one character; hex-byte! writes the two
\ lower-case hexadecimal digits of a byte, for
\ fixed-width hexadecimal (JSON escapes, digests), with no pictured output.
\ us>seconds gives a time in microseconds as seconds.
\ type-right and type-left pad text to a column's width, for tables; .tenths prints a
\ count of tenths so, with its point.
\
\ Genericity. Any cell or double cell, signed or unsigned; any word under
\ in-decimal.
\ Cost: linear in the digits; nothing allocated; no state.
\
\ Example:
\   hex ff u>decimal type  -10 n>decimal type  decimal   \ 255-16
\   255 u>hex type  s" 007" skip-zeros type space         \ FF7
\   s" 00000000000000000000042" digits>u . .            \ -1 42
\   s" 1234" digits>u . .                              \ -1 1234
\   s" 99999999999999999999999" digits>u .             \ 0: too large
\   : dot ( n -- ) 0 .r ;   hex 100 ' dot in-decimal   \ 256, BASE still hex
\   decimal s" 42x" decimal>number type d.  s" 042" decimal-digits? .  \ x42 -1
\   \ prints: 255-16FF7 -1 42 -1 1234 0 256x42 -1
\
\ Interface: in-base in-decimal u>decimal n>decimal ud>decimal d>decimal
\ .decimal us>seconds type-right type-left .tenths u>hex decimal>number decimal-digits?
\ decimal-digit? hex-byte! skip-zeros digits>u decimal>u
\ cell-digits. State:
\ none. Requires portability.fs, bounds.fs (cell-with), macro.fs, texts.fs and
\ module.fs;
\ helpers private in lf-lib-private (ADR 0010). Loads in decimal whatever
\ BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./bounds.fs
require ./module.fs

lf-lib-private module-open

lf-lib set-current
\ Run xt with BASE base, or decimal, then give BASE back as it was, also
\ when xt throws (the THROW is then passed on). Precondition: base is 2 to
\ 36, as BASE must be for the standard's number conversion (with base 1
\ #s never ends; base 0 divides by zero).
: in-base ( i*x xt base -- j*x ) base cell-with ;
: in-decimal ( i*x xt -- j*x ) 10 in-base ;
lf-lib-private set-current
: ud>text ( ud -- c-addr u ) <# #s #> ;
: d>text ( d -- c-addr u ) dup >r dabs <# #s r> sign #> ;

lf-lib set-current
\ Decimal digits, with a leading minus sign for a negative signed number,
\ in the pictured-output buffer (see the header).
: ud>decimal ( ud -- c-addr u ) ['] ud>text in-decimal ;
: u>decimal ( u -- c-addr u ) 0 ud>decimal ;
: d>decimal ( d -- c-addr u ) ['] d>text in-decimal ;
: n>decimal ( n -- c-addr u ) s>d d>decimal ;
\ Print n in decimal, with no space after it.
: .decimal ( n -- ) n>decimal type ;
\ Microseconds as seconds with three decimals, cut off, not rounded: 1949999 is
\ 1.949.
lf-lib-private set-current
: thousandths>text ( ud -- c-addr u ) <# # # # [char] . hold #s #> ;
lf-lib set-current
: us>seconds ( ud -- c-addr u ) 1000 um/mod nip 0 ['] thousandths>text in-decimal ;
\ Columns: text right-aligned, or left-aligned, in width characters
\ (text longer than width is printed whole), for tables.
: type-right ( c-addr u width -- ) over - 0 max spaces type ;
: type-left ( c-addr u width -- ) over - 0 max >r type r> spaces ;
lf-lib-private set-current
: tenths>text ( u -- c-addr u' ) 0 <# # [char] . hold #s #> ;
lf-lib set-current
\ The number of u tenths with one decimal, right-aligned in width characters: 123 is 12.3.
: .tenths ( u width -- ) {: width :} ['] tenths>text in-decimal width type-right ;
\ Hexadecimal digits of an unsigned cell, in the pictured-output buffer.
: u>hex ( u -- c-addr u ) 0 ['] ud>text 16 in-base ;
\ >NUMBER from zero in decimal: the digits' value (modulo a double cell)
\ and the text after them.
: decimal>number ( c-addr u -- ud c-addr' u' ) 0 0 2swap ['] >number in-decimal ;
\ Whether the character c is a decimal digit, 0 to 9.
: decimal-digit? ( c -- flag ) [char] 0 - 10 u< ;
\ Whether c-addr u is one or more decimal digits and nothing else.
: decimal-digits? ( c-addr u -- flag )
  dup 0> 0= if 2drop false exit then
  bounds ?do i c@ decimal-digit? 0= if unloop false exit then loop true ;
\ The lower-case hexadecimal digit of n, 0 to 15 (unchecked: other n give
\ other characters); hex-byte!'s helper, private.
lf-lib-private set-current
: hex-char ( n -- c ) dup 10 < if [char] 0 else [char] a 10 - then + ;
lf-lib set-current
\ The two lower-case hexadecimal digits of a byte (0 to 255), high first,
\ stored at c-addr and c-addr+1.
: hex-byte! ( byte c-addr -- )
  over 4 rshift hex-char over c! swap 15 and hex-char swap char+ c! ;
lf-lib-private set-current

\ Decimal digits of a nonnegative number.
: decimal-width ( u -- n ) 0 swap begin swap 1+ swap 10 / dup 0= until drop ;
lf-lib set-current
\ Decimal digits of the largest cell, computed once.
max-n decimal-width constant cell-digits
\ The text after its leading zeros: empty for zeros only.
: skip-zeros ( addr u -- addr' u' )
  begin dup if over c@ [char] 0 = else false then while 1 /string repeat ;
\ The value of decimal digits modulo the cell size: exact whenever it fits
\ in an unsigned cell, which is always so for fewer digits than max-n has.
\ Unchecked: addr u holds only decimal digits.
: decimal>u ( addr u -- u ) 0 swap 0 ?do 10 * over i + c@ [char] 0 - + loop nip ;
lf-lib-private set-current
\ Ten times u plus the digit c, when that fits in a nonnegative cell.
: digit+ ( u c -- u' true | false )
  [char] 0 - 2dup max-n swap - 10 / > if 2drop false exit then swap 10 * + true ;
\ The value of digits without leading zeros, when it fits.
: unpadded>u ( addr u -- u true | false )
  dup cell-digits < if decimal>u true exit then dup cell-digits > if 2drop false exit then
  1- 2dup decimal>u -rot + c@ digit+ ;
lf-lib set-current
\ The value of decimal digits that fit in a nonnegative cell, however
\ many leading zeros come first; false when larger. Fewer digits than
\ cell-digits are read at once. Unchecked: addr u holds only decimal
\ digits (none reads as 0).
: digits>u ( addr u -- u true | false )
  dup cell-digits < if decimal>u true exit then skip-zeros unpadded>u ;

module-close
base !   \ the BASE this file was loaded with
