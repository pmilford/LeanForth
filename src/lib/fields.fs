\ Lines of space-separated fields with %XX escapes: the record format of
\ LeanForth's seed files (docs/development/SEED.md) and of any line format
\ whose fields may hold arbitrary bytes. A general text tool with no Lean
\ knowledge; untrusted.
\
\ A line is fields separated by one space each. A field's bytes are its
\ text, except that %XX (two hex digits, either case) stands for the byte
\ XX, and a field that is % alone is the empty text. A writer escapes every
\ byte at or below a space, DEL and % itself, so a field never holds a
\ space and every text, the empty one included, has exactly one form.
\
\ field-next ( c-addr u -- c-addr' u' f-addr f-u ) splits the next field
\ off a line: the field's bytes as they stand (escapes not undone) and the
\ rest of the line after its one separating space; at the end of the line
\ the field is empty (f-u 0) and the rest stays empty. Two spaces in a row
\ give an empty field between them, which every reader refuses.
\ field-decode ( f-addr f-u -- f-addr f-u' outcome ) undoes the escapes in
\ place (a field never grows when decoded): ok, or invalid for a % not
\ followed by two hex digits, a field that is empty, or a % alone that is
\ not the whole field. field-number ( f-addr f-u -- u true | false ) reads
\ a field of decimal digits of a value up to max-n, 2^63-1 on a 64-bit
\ cell (digits>u of decimal.fs); false for an empty field, another byte or
\ a larger value.
\ hex>bytes ( c-addr addr n -- flag ) reads n bytes written as 2n hex digits.
\ Cost: one pass over the field's bytes; no memory.
\
\ Example: two fields, the second an escaped text with a space in it.
\   : show ( c-addr u -- ) field-next type ."  / " field-next field-decode
\     drop type ."  / " nip . ;
\   s" ab c%20d%25" show   \ prints: ab / c d% / 0
\
\ field-append ( c-addr u slab -- outcome ) writes a text as a field, escaped, at the end
\ of a slab of bytes, without the space or line feed after it (slab.fs's outcomes).
\
\ Interface: field-next field-last field-decode field-number field-append
\ hex>bytes.
\ State: none, but for the 3 bytes of an escape being written. Requires
\ macro.fs, texts.fs and module.fs,
\ outcome.fs, bytes.fs, slab.fs and decimal.fs.
\ Loads in decimal whatever BASE is.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs   \ the locals notation, on Gforth 0.7.3
require ./module.fs
require ./outcome.fs
require ./bytes.fs
require ./decimal.fs
require ./slab.fs

lf-lib-private module-open
\ The value of a hex digit, or -1.
: hex-value ( c -- n )
  dup [char] 0 - 10 u< if [char] 0 - exit then
  32 or dup [char] a - 6 u< if [char] a - 10 + exit then drop -1 ;
\ The byte of the two hex digits at addr, or -1.
: hex-pair ( addr -- n )
  dup c@ hex-value swap char+ c@ hex-value 2dup or 0< if 2drop -1 else swap 16 * + then ;
\ The byte at src, and the bytes it takes: 1, or 3 for an escape; 0 0 for
\ a % without two hex digits before end.
: byte-at ( src end -- c n )
  over c@ [char] % <> if drop c@ 1 exit then
  over - 3 < if drop 0 0 exit then char+ hex-pair dup 0< if drop 0 0 else 3 then ;
\ The field decoded in place, its new length; false at a bad escape.
\ Locals: the read and the write position move at different speeds.
: decode-all ( c-addr u -- u' flag ) {: start u | src dst :}
  start dup to src to dst
  begin src start u + u< while src start u + byte-at dup 0= if 2drop 0 false exit then
    src + to src  dst c!  dst char+ to dst repeat dst start - true ;
lf-lib set-current
\ The n bytes that 2n hex digits at c-addr stand for, put at addr; false: one is no digit,
\ and what is at addr means nothing.
: hex>bytes ( c-addr addr n -- flag )
  {: a out n :}  n 0 ?do
    a i 2* + hex-pair dup 0< if drop false unloop exit then  out i + c! loop  true ;
\ The next field of a line and the rest of the line after its space.
: field-next ( c-addr u -- c-addr' u' f-addr f-u )
  2dup 2dup bl byte-scan nip - 2>r r@ /string dup if 1 /string then 2r> ;
\ The last field of a line (all of a line without a space).
: field-last ( c-addr u -- f-addr f-u ) bl after-last-char ;
\ Undo the field's %XX escapes in place; % alone is the empty text.
: field-decode ( f-addr f-u -- f-addr f-u' outcome )
  dup 0= if outcome-invalid exit then
  2dup s" %" compare 0= if drop 0 outcome-ok exit then
  2dup [char] % byte-scan nip 0= if outcome-ok exit then
  over swap decode-all flag>outcome ;
\ A field of decimal digits as a number, if it fits in a cell.
: field-number ( f-addr f-u -- u true | false )
  2dup decimal-digits? if digits>u exit then 2drop false ;
lf-lib-private set-current
: plain-byte? ( c -- flag ) dup bl > swap dup 127 <> swap [char] % <> and and ;
: escaped-byte ( c -- c-addr u )   \ in the transient PAD
  [char] % pad c!  pad char+ hex-byte!  pad 3 ;
\ The first byte as it stands (borrowed) or as its escape.
: byte-field ( c-addr -- c-addr' u )
  dup c@ dup plain-byte? if drop 1 else nip escaped-byte then ;
lf-lib set-current
: field-append ( c-addr u slab -- outcome )
  {: slab :} dup 0= if 2drop s" %" slab slab-append exit then
  bounds ?do i byte-field slab slab-append ?dup if unloop exit then loop outcome-ok ;
module-close
base !   \ the BASE this file was loaded with
