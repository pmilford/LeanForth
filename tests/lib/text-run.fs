\ Tests of src/lib/text-run.fs, outside the checker: the interpreter's
\ settings saved and restored (and refused for a search order too deep),
\ a whole file read (and refused when it fills the buffer), lines split,
\ the plain-text rule, and the example of the file's header. Run from the
\ repository root.
include ../support/tester.fs
\ A READ-FILE that throws once asked to, as Ctrl-C would, and a counted
\ CLOSE-FILE: the library, compiled after them, calls them.
variable interrupt-read
variable closed
[defined] warnings [if] warnings @ false warnings ! [then]
: read-file ( c-addr u fileid -- u2 ior )
  interrupt-read @ if false interrupt-read ! -28 throw then read-file ;
: close-file ( fileid -- ior ) 1 closed +! close-file ;
[defined] warnings [if] warnings ! [then]
require ../../src/lib/text-run.fs
lf-lib-private order+   \ the record's fields, for inspection

\ Settings: a search order of three, another compilation word list and
\ BASE sixteen come back exactly, whatever was set in between.
wordlist constant w1
wordlist constant w2
create kept /run-settings allot
create before /run-settings allot
: odd ( -- ) forth-wordlist w1 w2 3 set-order w2 set-current hex ;
: other ( -- ) w1 1 set-order forth-wordlist set-current decimal ;
: order= ( -- flag )
  get-order 3 = >r w2 = r> and >r w1 = r> and >r forth-wordlist = r> and ;
: round-trip ( -- saved? saved? order? current? base? )
  before run-settings-save odd kept run-settings-save other kept run-settings-restore
  order= get-current w2 = base @ 16 = before run-settings-restore ;
T{ round-trip -> true true true true true }T
T{ kept run-settings-order# @ 0 kept run-settings-wid @ -> 3 w2 }T
T{ base @ get-current forth-wordlist = -> 10 true }T
\ A search order deeper than the record holds is refused, and nothing in
\ the record changes.
: deep ( n -- ) >r get-order r> 0 ?do forth-wordlist swap 1+ loop set-order ;
: too-deep ( -- flag order# )
  before run-settings-save drop run-settings-order-max deep kept run-settings-save
  before run-settings-restore kept run-settings-order# @ ;
T{ too-deep -> false 3 }T
: order# ( -- n ) get-order dup >r 0 ?do drop loop r> ;
: just-deep ( -- flag order# )
  before run-settings-save drop run-settings-order-max order# - deep
  kept run-settings-save before run-settings-restore kept run-settings-order# @ ;
T{ just-deep -> true run-settings-order-max }T

\ Files: a missing file and a directory are invalid; a file in a buffer
\ larger than it is read whole; one that fills its buffer is full.
create file-buffer 4096 chars allot
T{ s" tests/lib/no-such-file" file-buffer 4096 text-file-slurp -> 0 outcome-invalid }T
T{ s" src" file-buffer 4096 text-file-slurp -> 0 outcome-invalid }T
T{ s" tests/program/ir/clamp.ir" file-buffer 4096 text-file-slurp -> 296 outcome-ok }T
T{ file-buffer 9 s" lf-ir 0.1" compare -> 0 }T
T{ s" tests/program/ir/clamp.ir" file-buffer 297 text-file-slurp -> 296 outcome-ok }T
T{ s" tests/program/ir/clamp.ir" file-buffer 296 text-file-slurp -> 296 outcome-full }T
T{ s" tests/program/ir/clamp.ir" file-buffer 10 text-file-slurp -> 10 outcome-full }T
\ The file is closed even when the read throws, and the exception passes
\ on: here a read cut short as Ctrl-C would cut it.
: slurp-interrupted ( -- code closed )
  0 closed ! true interrupt-read ! s" tests/program/ir/clamp.ir" file-buffer 4096
  ['] text-file-slurp catch dup if >r 2drop 2drop r> then closed @ ;
T{ slurp-interrupted -> -28 1 }T
T{ s" tests/program/ir/clamp.ir" file-buffer 4096 text-file-slurp closed @
   -> 296 outcome-ok 2 }T

\ Lines: the first line's length and whether an LF ends it; one CR
\ before it dropped.
T{ s\" ab\ncd" text-line-end -> 2 true }T
T{ s" abcd" text-line-end -> 4 false }T
T{ s\" \n" text-line-end -> 0 true }T
T{ s" " text-line-end -> 0 false }T
T{ s\" ab\r" text-cr-drop nip -> 2 }T
T{ s\" ab\r\r" text-cr-drop nip -> 3 }T
T{ s" " text-cr-drop nip -> 0 }T
\ crlf>lf: each CR LF becomes LF in place, a lone CR stays (Lean's crlfToLf).
\ text-ends?: a suffix, the whole text, the empty one; a longer or a different one not.
T{ s" A.Foo" s" Foo" text-ends? s" Foo" s" Foo" text-ends? s" Foo" 0 0 text-ends? -> true true true }T
T{ s" oo" s" Foo" text-ends? s" A.Foo" s" Fo" text-ends? -> false false }T
create crlf-buf 16 allot
: crlf-of ( c-addr u -- c-addr' u' ) tuck crlf-buf swap move crlf-buf swap crlf>lf ;
T{ s\" a\r\nb\r\n" crlf-of s\" a\nb\n" compare -> 0 }T
T{ s\" a\rb\r\r\n" crlf-of s\" a\rb\r\n" compare -> 0 }T
T{ s\" \r" crlf-of s\" \r" compare -> 0 }T
T{ s\" \n\r" crlf-of s\" \n\r" compare -> 0 }T
T{ s" " crlf-of nip -> 0 }T
\ A CR at the end, an LF just past it: kept, the LF never read (Lean's
\ crlfToLf reads the text alone).
T{ s\" \r\n" drop 1 crlf>lf s\" \r" compare -> 0 }T

\ text-any? (review reuse-out-2 rc3 B2): whether any character passes the
\ test, in the first place, the last or none; false for an empty text; it
\ stops at the first that passes; items below its inputs stay.
variable tests-run
: numeral? ( char -- flag ) 1 tests-run +! [char] 0 [char] 9 1+ within ;
T{ s" ab3" ' numeral? text-any? -> true }T
T{ s" 3ab" ' numeral? text-any? -> true }T
T{ s" abc" ' numeral? text-any? -> false }T
\ text-given?: any character at all, a blank too; an empty text, whatever its address.
T{ s" ab" text-given? s"  " text-given? s" " text-given? 0 0 text-given? pad 0 text-given?
   -> true true false false false }T
T{ s" " ' numeral? text-any? -> false }T
T{ 0 tests-run ! s" a1b2" ' numeral? text-any? tests-run @ -> true 2 }T
T{ 7 s" 1" ' numeral? text-any? -> 7 true }T

\ text-trim (slice S3a-ops, the reader's notation check): the spaces at
\ either end go, inner ones and other characters stay; an empty text and
\ one of spaces only give an empty text; items below its inputs stay.
: trimmed ( c-addr u -- c-addr' u' ) text-trim ;
T{ s"  <= " trimmed s" <=" compare -> 0 }T
T{ s" ¬" trimmed s" ¬" compare -> 0 }T
T{ s" a b  " trimmed s" a b" compare -> 0 }T
T{ s"   a b" trimmed s" a b" compare -> 0 }T
T{ s"    " trimmed nip -> 0 }T
T{ s" " trimmed nip -> 0 }T
T{ s\" \tx\t" trimmed nip -> 3 }T
T{ s"  x" drop dup 2 text-trim drop swap - -> 1 }T
T{ 7 s" x " text-trim nip -> 7 1 }T

\ Plain text: printable ASCII, spaces and tabs only.
T{ s\" a b\tc~" text-plain-at -> 6 }T
T{ s\" ab\x7f" text-plain-at -> 2 }T
T{ s\" a\rb" text-plain-at -> 1 }T
T{ s\" \x00" text-plain-at -> 0 }T
T{ s\" ab\xe9" text-plain-at -> 2 }T
T{ s\" \x0c" text-plain-at -> 0 }T

\ The header's example: one line of plain text with only my-words visible
\ and BASE ten; the caller's settings come back however the line ends.
create saved /run-settings allot
wordlist constant my-words
get-current my-words set-current
: seven ( -- n ) 7 ;
set-current
: run-line ( c-addr u -- code )
  2dup text-plain-at over <> if 2drop -1 exit then
  saved run-settings-save 0= if 2drop -2 exit then
  my-words 1 set-order decimal
  ['] evaluate catch dup if nip nip then saved run-settings-restore ;
hex
T{ s" seven 10" run-line -> 7 #10 0 }T
T{ s" seven dup" run-line base @ -> #-13 #16 }T
T{ s\" seven\x00" run-line -> -1 }T
decimal
\ floats-depth and floats-drop-to (reuse-out-2): numbers a run left above
\ its depth dropped, those below kept; nothing on a host without floats.
[defined] fdepth [if]
T{ floats-depth fdepth = -> true }T
T{ 1e floats-depth 2e 3e floats-drop-to fdepth floats-depth = fdrop -> true }T
[else]
T{ floats-depth 0 floats-drop-to -> 0 }T
[then]
\ Line starts and positions: the offset of each line's first byte, and an
\ offset's line (from 1) and column (in characters, from 0), as Lean's
\ FileMap gives them; the slab refused when full.
create lines-slab /slab allot  1 cells 16 lines-slab slab-init drop
: lines ( -- c-addr u ) s\" ab\n\xce\xb1x\n\nz" ;
T{ lines lines-slab line-starts lines-slab slab-count -> outcome-ok 4 }T
T{ 0 lines drop lines-slab line-col 1 lines drop lines-slab line-col -> 1 0 1 1 }T
T{ 5 lines drop lines-slab line-col 7 lines drop lines-slab line-col 8 lines drop lines-slab line-col -> 2 1 3 0 4 0 }T
T{ 3 lines drop lines-slab line-col 2 lines drop lines-slab line-col -> 2 0 1 2 }T
create small-slab /slab allot  1 cells 2 small-slab slab-init drop
T{ lines small-slab line-starts -> outcome-full }T
T{ s" " lines-slab line-starts lines-slab slab-count -> outcome-ok 1 }T
\ A whole file: its bytes in a new heap block; a missing file invalid.
T{ s" tests/program/ir/clamp.ir" text-file-whole rot free drop -> 296 outcome-ok }T
T{ s" tests/lib/no-such-file" text-file-whole -> 0 0 outcome-invalid }T
T{ s" src" text-file-whole -> 0 0 outcome-invalid }T

T{ depth -> 0 }T
bye
