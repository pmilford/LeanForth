\ Unit tests of src/lib/bytes.fs: UTF-8 checks and encoding against an
\ independent model, byte scanning, strict framing, counted strings, and
\ the line reader on repository fixtures (growth, limits, positions, end).
\ File-level framing failures (no final line feed, carriage returns) are
\ tested on temporary files by tests/core/test_ndjson_reader.py.
\ The module is loaded under HEX (and the heap watched): its numbers must
\ not depend on BASE, and it must leave BASE as it found it.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
hex require ../../src/lib/bytes.fs base @ decimal constant base-after-load
lf-lib-private order+   \ the tests reach helpers (ADR 0010)

T{ base-after-load lf-byte cr-byte -> 16 10 13 }T

\ A scratch buffer for byte sequences.
create bytes 64 allot
: b! ( c i -- ) bytes + c! ;
: bytes4 ( b0 b1 b2 b3 -- addr ) 3 b! 2 b! 1 b! 0 b! bytes ;

\ utf8-length on single cases: each sequence length and its boundaries.
T{ s\" a" utf8-length -> 1 }T
T{ s\" \x7f" utf8-length -> 1 }T
T{ s\" \xc2\x80" utf8-length -> 2 }T
T{ s\" \xdf\xbf" utf8-length -> 2 }T
T{ s\" \xe0\xa0\x80" utf8-length -> 3 }T
T{ s\" \xed\x9f\xbf" utf8-length -> 3 }T
T{ s\" \xee\x80\x80" utf8-length -> 3 }T
T{ s\" \xef\xbf\xbf" utf8-length -> 3 }T
T{ s\" \xf0\x90\x80\x80" utf8-length -> 4 }T
T{ s\" \xf4\x8f\xbf\xbf" utf8-length -> 4 }T
\ Not a sequence: continuation bytes, overlong forms, surrogates, beyond
\ U+10FFFF, bytes that never occur, truncation and bad continuations.
T{ s\" \x80" utf8-length -> 0 }T
T{ s\" \xbf" utf8-length -> 0 }T
T{ s\" \xc0\xaf" utf8-length -> 0 }T
T{ s\" \xc1\xbf" utf8-length -> 0 }T
T{ s\" \xe0\x9f\xbf" utf8-length -> 0 }T
T{ s\" \xed\xa0\x80" utf8-length -> 0 }T
T{ s\" \xed\xbf\xbf" utf8-length -> 0 }T
T{ s\" \xf0\x8f\xbf\xbf" utf8-length -> 0 }T
T{ s\" \xf4\x90\x80\x80" utf8-length -> 0 }T
T{ s\" \xf5\x80\x80\x80" utf8-length -> 0 }T
T{ s\" \xfe" utf8-length -> 0 }T
T{ s\" \xff" utf8-length -> 0 }T
T{ s\" \xc2" utf8-length -> 0 }T
T{ s\" \xe2\x82" utf8-length -> 0 }T
T{ s\" \xf0\x9f\x98" utf8-length -> 0 }T
T{ s\" \xc2\x41" utf8-length -> 0 }T
T{ s\" \xe2\x82\x41" utf8-length -> 0 }T
T{ s\" \xf0\x9f\x98\x41" utf8-length -> 0 }T
T{ s" " utf8-length -> 0 }T
T{ s\" \xc2\x80" drop 1 utf8-length -> 0 }T
T{ s\" \xc2\x80" ' utf8-length rs-checked -> 2 }T

\ An independent model: decode the code point and check it is in range
\ and not encodable in fewer bytes.
: model-size ( b0 -- n )
  dup $80 < if drop 1 exit then dup $c0 $df between? if drop 2 exit then
  dup $e0 $ef between? if drop 3 exit then $f0 $f7 between? if 4 else 0 then ;
: model-lead-bits ( b0 n -- bits )
  case 1 of endof 2 of $1f and endof 3 of $0f and endof swap $07 and swap endcase ;
: model-cont? ( addr n -- flag ) true swap 1 ?do over i + c@ $c0 and $80 = and loop nip ;
: model-code ( addr n -- code )
  over c@ over model-lead-bits swap 1 ?do 6 lshift over i + c@ $3f and or loop nip ;
: model-least ( n -- code ) case 1 of 0 endof 2 of $80 endof 3 of $800 endof $10000 swap endcase ;
: model-ok? ( code n -- flag )
  model-least over <= over $10ffff <= and swap $d800 $dfff between? 0= and ;
: model-length ( addr u -- n )
  dup 0= if nip exit then over c@ model-size dup 0= if nip nip exit then tuck < if 2drop 0 exit then
  2dup model-cont? 0= if 2drop 0 exit then tuck model-code over model-ok? and ;

\ Every first and second byte, with representative third and fourth bytes
\ and every length u from 1 to 4, against the model.
variable mismatches
create thirds $80 c, $bf c, $7f c, $c0 c,
create fourths $80 c, $bf c, $41 c,
: compare-u ( addr -- ) 5 1 do dup i utf8-length over i model-length <> if 1 mismatches +! then loop drop ;
: sweep-tail ( b0 b1 -- )
  4 0 do 3 0 do 2dup thirds j + c@ fourths i + c@ bytes4 compare-u loop loop 2drop ;
: sweep ( -- ) 0 mismatches ! 256 0 do 256 0 do j i sweep-tail loop loop ;
T{ sweep mismatches @ -> 0 }T

\ utf8-valid? over whole strings.
T{ s\" plain ascii" utf8-valid? -> true }T
T{ s\" caf\xc3\xa9 \xe2\x82\xac \xf0\x9f\x98\x80" utf8-valid? -> true }T
T{ s" " utf8-valid? -> true }T
T{ s\" ok\x80" utf8-valid? -> false }T
T{ s\" \xe2\x82" utf8-valid? -> false }T
T{ s\" a\xed\xa0\x80b" utf8-valid? -> false }T

\ utf8-size, utf8-put: sizes at the boundaries, and every encoding round
\ trips through utf8-length and the model's decoder.
T{ 0 utf8-size $7f utf8-size $80 utf8-size $7ff utf8-size -> 1 1 2 2 }T
T{ $800 utf8-size $ffff utf8-size $10000 utf8-size $10ffff utf8-size -> 3 3 4 4 }T
: round-trip? ( code -- flag )
  dup bytes utf8-put dup >r over utf8-size = bytes r@ utf8-length r@ = and
  bytes r> model-code rot = and ;
create codes 0 , $41 , $7f , $80 , $e9 , $7ff , $800 , $d7ff , $e000 , $fffd , $ffff ,
  $10000 , $1f600 , $10ffff ,
: all-round-trip? ( -- flag ) true 14 0 do codes i cells + @ round-trip? and loop ;
T{ all-round-trip? -> true }T
T{ $e9 bytes utf8-put bytes c@ bytes 1+ c@ -> 2 $c3 $a9 }T
T{ $1f600 bytes utf8-put bytes 3 + c@ -> 4 $80 }T
\ utf8-decode gives back every code point encoded, as the model does.
: decodes? ( code -- flag ) dup bytes utf8-put bytes swap utf8-decode = ;
: all-decode? ( -- flag ) true 14 0 do codes i cells + @ decodes? and loop ;
T{ all-decode? s\" \xe2\x80\xae" drop 3 utf8-decode -> true $202e }T

\ byte-scan agrees with the portable loop; lf-index finds the first line feed.
T{ s" abcabc" char c byte-scan nip -> 4 }T
T{ s" abcabc" char z byte-scan nip -> 0 }T
\ byte-index: the bytes before the first char, all of them without one,
\ none when the text starts with it or is empty.
T{ s" Nat.reduceAdd" char . byte-index s" Nat" char . byte-index -> 3 3 }T
T{ s" .x" char . byte-index s" " char . byte-index -> 0 0 }T
\ minus?: a leading minus sign, none in an empty text.
T{ s" -5" minus? s" --json" minus? s" 5-" minus? s" " minus? -> true true false false }T
\ before-char: up to the first char (all without one); after-char: after it.
T{ s" a/b/c" char / before-char s" a" compare s" a/b/c" char / after-char s" b/c" compare -> 0 0 }T
T{ s" ab" char / before-char s" ab" compare s" ab" char / after-char nip -> 0 0 }T
T{ s" /x" char / before-char nip s" x/" char / after-char nip s" " char / before-char nip
   s" " char / after-char nip -> 0 0 0 0 }T
\ before-last-char: up to the last byte given, none without one or at the start.
T{ s" a b c" bl before-last-char s" a b" compare -> 0 }T
T{ s" abc" bl before-last-char nip s"  x" bl before-last-char nip s" " bl before-last-char nip -> 0 0 0 }T
T{ s" a " bl before-last-char nip s" x.y" bl before-last-char nip -> 1 0 }T
\ dotted?: a dot first, last, in the middle, alone; none; the empty text.
T{ s" .b" dotted? s" a." dotted? s" a.b" dotted? s" ." dotted? -> true true true true }T
T{ s" ab" dotted? s" " dotted? -> false false }T
\ dotted-parent: up to the last dot, none without one or at the start.
T{ s" A.B.c" dotted-parent s" A.B" compare -> 0 }T
T{ s" Nat" dotted-parent nip s" .x" dotted-parent nip -> 0 0 }T
\ before-last-char: the same for any byte; a path without its last part.
T{ s" a/b.c/d" char / before-last-char s" a/b.c" compare -> 0 }T
T{ s" none" char / before-last-char nip s" /x" char / before-last-char nip s" " char / before-last-char nip -> 0 0 0 }T
T{ s" " dotted-parent nip s" ab." dotted-parent nip -> 0 2 }T
\ behind: what follows a prefix; all of it is a prefix too, a longer text is none.
T{ s" abc" s" ab" behind -rot s" c" compare  s" ab" s" ab" behind rot drop
   s" ab" s" abc" behind  s" xb" s" a" behind  s" ab" s" " behind nip nip -> true 0 0 true false false true }T
\ after-last-char: the same with any byte.
T{ s" a b c" bl after-last-char s" c" compare s" ab" bl after-last-char s" ab" compare -> 0 0 }T
T{ s"  x" bl after-last-char s" x" compare s" a " bl after-last-char nip s" " bl after-last-char nip -> 0 0 0 }T
\ dotted-last: after the last dot, all without one; at the text's place.
T{ s" A.B.c" dotted-last s" c" compare s" Nat" dotted-last s" Nat" compare -> 0 0 }T
T{ s" ab." dotted-last nip s" " dotted-last nip s" .x" dotted-last s" x" compare -> 0 0 0 }T
T{ s" A.B.c" drop dup 5 dotted-last drop swap - -> 4 }T
\ dotted-first: before the first dot (all without one); dotted-rest: after
\ it (the empty text at the end without one); a dot first or last: an
\ empty part.
T{ s" A.B.c" dotted-first s" A" compare s" A.B.c" dotted-rest s" B.c" compare -> 0 0 }T
T{ s" Nat" dotted-first s" Nat" compare s" Nat" dotted-rest nip -> 0 0 }T
T{ s" Nat" drop dup 3 dotted-rest drop swap - s" Nat" drop dup 3 dotted-first drop - -> 3 0 }T
T{ s" .x" dotted-first nip s" .x" dotted-rest s" x" compare -> 0 0 }T
T{ s" A." dotted-first nip s" A." dotted-rest nip s" " dotted-first nip s" " dotted-rest nip -> 1 0 0 0 }T
T{ 7 s" A.B" dotted-first 2drop s" A.B" dotted-rest 2drop -> 7 }T
\ dotted-suffix-of?: the last whole parts (the whole text too); not a part's
\ tail, a text with the dot, a longer one or a middle; the empty text of
\ every text (Lean's anonymous name); the inputs are left as they were.
T{ s" c" s" A.B.c" dotted-suffix-of? s" B.c" s" A.B.c" dotted-suffix-of? -> true true }T
T{ s" A.B.c" s" A.B.c" dotted-suffix-of? s" " s" " dotted-suffix-of? -> true true }T
T{ s" b.c" s" A.xb.c" dotted-suffix-of? s" .c" s" A.c" dotted-suffix-of? -> false false }T
T{ s" X.A.c" s" A.c" dotted-suffix-of? s" B" s" A.B.c" dotted-suffix-of? -> false false }T
T{ s" " s" A.c" dotted-suffix-of? s" c" s" " dotted-suffix-of? s" c" s" d" dotted-suffix-of? -> true false false }T
T{ s" A.B" s" A.B.c" dotted-suffix-of? s" c" s" A..c" dotted-suffix-of? -> false true }T
T{ 7 s" c" s" A.c" dotted-suffix-of? drop -> 7 }T
\ dotted-gap?: an empty part (no text, a dot first, last or twice), else none.
T{ s" " dotted-gap? s" ." dotted-gap? s" .A" dotted-gap? s" A." dotted-gap? -> true true true true }T
T{ s" A..b" dotted-gap? s" A.b" dotted-gap? s" Nat" dotted-gap? s" a" dotted-gap? -> true false false false }T
\ text-among?: whether n texts (address, length each) hold the text; none
\ for n 0 or less; a prefix or a longer text is not it.
create among 6 cells allot   s" bar" among 2!  s" qux" among 2 cells + 2!  s" b" among 4 cells + 2!
T{ s" qux" among 3 text-among? s" bar" among 1 text-among? s" b" among 3 text-among? -> true true true }T
T{ s" ba" among 3 text-among? s" barr" among 3 text-among? s" qux" among 1 text-among? -> false false false }T
T{ s" bar" among 0 text-among? s" bar" among -1 text-among? s" " among 3 text-among? -> false false false }T
T{ 7 s" b" among 3 text-among? drop -> 7 }T
T{ s" " char a byte-scan nip -> 0 }T
T{ s" abcabc" char c byte-scan-portable nip s" abcabc" char c byte-scan nip -> 4 4 }T
: scans-agree? ( addr u -- flag )
  true -rot 256 0 do 2dup i byte-scan 2over i byte-scan-portable d= >r rot r> and -rot loop 2drop ;
T{ s\" a\nb\x00\xff\r\tz" scans-agree? -> true }T
T{ s\" one\ntwo\n" lf-index -> 3 true }T
T{ s\" \nx" lf-index -> 0 true }T
T{ s" no line feed" lf-index -> false }T
T{ s" " lf-index -> false }T

\ Strict framing: no carriage return, no byte-order mark at the start.
T{ s" {}" text-framed -> outcome-ok }T
T{ s" " text-framed -> outcome-ok }T
T{ s\" {}\r" text-framed -> outcome-invalid }T
T{ s\" a\rb" text-framed -> outcome-invalid }T
T{ s\" \xef\xbb\xbf{}" text-framed -> outcome-invalid }T
T{ s\" \xef\xbb" text-framed -> outcome-ok }T
T{ s\" x\xef\xbb\xbf" text-framed -> outcome-ok }T
T{ s\" \xef\xbb\xbf" bom? s\" \xef\xbb\xbe" bom? -> true false }T

\ counted, compiles a counted string and aligns; 255 bytes at most.
create greeting s" hello" counted,
T{ greeting count s" hello" compare -> 0 }T
T{ here aligned here = -> true }T
create long-name 256 allot
T{ long-name 255 counted, here aligned here = -> true }T
T{ long-name 256 ' counted, catch nip nip -> -2 }T
\ bytes-put puts the bytes at addr and gives the address after them;
\ none leaves addr; overlap moves as MOVE does.
create joined 16 allot
T{ s" ab" joined bytes-put s" .c" rot bytes-put joined - joined 4 s" ab.c" compare -> 4 0 }T
T{ s" xyz" drop 0 joined bytes-put joined = -> true }T
T{ joined 3 joined 1+ bytes-put joined 4 + = joined 4 s" aab." compare -> true 0 }T
\ bytes-append puts a text after the first u1 bytes of a buffer; none leaves it.
T{ joined 0 s" apply-" bytes-append s" 16" bytes-append s" apply-16" compare -> 0 }T
T{ joined 2 s" " bytes-append swap joined = -> 2 true }T
\ counted-next steps from one counted string of a table to the next.
create two-names s" ab" counted, s" " counted, s" xyz" counted,  here constant names-end
T{ two-names counted-next count s" " compare -> 0 }T
T{ two-names counted-next counted-next count s" xyz" compare -> 0 }T
T{ two-names counted-next counted-next counted-next names-end = -> true }T
\ counted-nth (reuse-d): the n-th of the table, from 0; 0 is the first.
T{ two-names 0 counted-nth two-names = two-names 1 counted-nth count nip -> true 0 }T
T{ two-names 2 counted-nth count s" xyz" compare two-names 3 counted-nth names-end = -> 0 true }T
\ counted-or-empty (reuse-out-2): a counted string's text, empty for 0.
T{ greeting counted-or-empty s" hello" compare 0 counted-or-empty nip -> 0 0 }T
T{ 0 ' counted-or-empty rs-checked nip -> 0 }T
\ bytes, (texts.fs): the bytes alone at here, unaligned; none lays none.
create laid s" ab" bytes, s" c" bytes,  here constant laid-end  align
T{ laid 3 s" abc" compare laid-end laid - -> 0 3 }T
T{ here s" xyz" drop 0 bytes, here = -> true }T
\ cell-counted, (reuse-out-2): the length in a cell, any length, aligned;
\ bounds.fs's cell-count reads it back.
create cell-texts s" ab" cell-counted, s" " cell-counted, long-name 256 cell-counted,
T{ cell-texts cell-count s" ab" compare here aligned here = -> 0 true }T
T{ cell-texts cell-count + aligned cell-count nip -> 0 }T
T{ cell-texts cell-count + aligned cell-count + aligned cell-count nip -> 256 }T

\ The line reader on fixtures. composition.ndjson: 35 lines, 1,787 bytes,
\ the longest (the metadata, line 1) 172 bytes.
reader: rd
: fixture ( -- c-addr u ) s" tests/reference/composition.ndjson" ;
variable lines-read  variable bytes-read  variable offsets-ok
: line-seen ( u -- ) 1+ bytes-read +! 1 lines-read +! ;
\ Offsets: each line starts where the bytes before it end.
: offset-check ( -- ) rd reader-position drop bytes-read @ 0 d= offsets-ok @ and offsets-ok ! ;
: read-all ( -- outcome )
  0 lines-read ! 0 bytes-read ! true offsets-ok !
  begin rd reader-more? while
    rd reader-line ok-then? 0= if nip exit then offset-check nip line-seen
  repeat outcome-ok ;
: open-with ( size limit -- outcome ) rd reader-init drop fixture rd reader-open ;
: finish ( -- ) rd reader-close drop rd reader-free ;
\ A buffer far smaller than a line grows; every line and byte is read.
T{ 8 4096 open-with -> outcome-ok }T
T{ read-all lines-read @ bytes-read @ offsets-ok @ -> outcome-ok 35 1787 true }T
T{ rd reader-position nip nip rd reader-line# -> 35 35 }T
T{ rd reader-more? -> false }T
T{ rd reader-line -> 0 0 outcome-invalid }T
T{ finish -> }T
\ A buffer larger than the file.
T{ 65536 4096 open-with read-all lines-read @ -> outcome-ok outcome-ok 35 }T
T{ finish -> }T
\ The limit is inclusive: 172 bytes pass, 171 bytes are full at line 1.
T{ 16 172 open-with read-all lines-read @ -> outcome-ok outcome-ok 35 }T
T{ finish -> }T
T{ 16 171 open-with read-all lines-read @ -> outcome-ok outcome-full 0 }T
T{ finish -> }T
T{ 4096 171 open-with read-all lines-read @ -> outcome-ok outcome-full 0 }T
T{ finish -> }T
\ A missing file is invalid; closing a closed reader is harmless.
T{ 16 16 rd reader-init s" tests/reference/no-such-file.ndjson" rd reader-open -> outcome-ok outcome-invalid }T
T{ rd reader-close rd reader-close -> outcome-ok outcome-ok }T
T{ rd reader-free rd reader-buffer @ -> 0 }T
\ The first line, read through a two-byte buffer.
T{ 2 4096 open-with -> outcome-ok }T
T{ rd reader-line rot drop -> 172 outcome-ok }T
T{ rd reader-line drop 9 min s\" {\"in\":1,\"" compare -> 0 }T
T{ rd reader-position rd reader-line# -> 173 0 2 2 }T
T{ finish -> }T
T{ 8 64 rd ' reader-init rs-checked -> outcome-ok }T
T{ finish -> }T
\ reader-seek: back to a line read before (its offset kept), whether the buffer still holds
\ it or the file is read again; the lines count from there, a file at its end is read on.
2variable line-20
: to-line ( n -- ) 0 ?do rd reader-line 2drop drop loop ;
: marked ( -- ) 20 to-line rd reader-position drop line-20 2! ;
: line-head ( -- c-addr u ) rd reader-line drop 20 min ;
: again? ( -- flag ) line-20 2@ rd reader-seek line-head pad swap 2dup 2>r move
  line-20 2@ rd reader-seek line-head 2r> compare or or 0= ;
T{ 65536 4096 open-with marked 15 to-line again? rd reader-position
   -> outcome-ok true line-20 2@ 1 }T
T{ line-20 2@ rd reader-near? 0 0 rd reader-near? 5000 0 rd reader-near? 0 1 rd reader-near?
   -> true true false false }T
T{ line-20 2@ rd ' reader-seek rs-checked -> outcome-ok }T
T{ finish 8 4096 open-with marked 15 to-line line-20 2@ rd reader-near? again?
   -> outcome-ok false true }T
T{ 15 to-line rd reader-more? line-20 2@ rd reader-seek rd reader-more? rd reader-line#
   -> false outcome-ok true 0 }T
T{ finish -> }T
\ A file that cannot be positioned (closed): invalid.
T{ 16 16 rd reader-init 5 0 rd reader-seek -> outcome-ok outcome-invalid }T
T{ finish -> }T
\ reader-whole: a text in memory and no file, the caller's block given back by reader-free;
\ each line, the end, back to a line before; an offset outside; a last line with no line feed.
variable whole-blocks
: whole ( c-addr u -- ) reader-strict rd reader-rules!
  dup allocate throw swap 2dup 2>r move 2r> rd reader-whole ;
T{ live-blocks @ whole-blocks !  16 16 rd reader-init  s\" one\ntwo\nthree" whole
   live-blocks @ whole-blocks @ - rd reader-fid @ -> outcome-ok 1 0 }T
T{ rd reader-line -rot s" one" compare  rd reader-line -rot s" two" compare
   rd reader-more? rd reader-line nip nip -> outcome-ok 0 outcome-ok 0 true outcome-invalid }T
T{ 4 0 rd reader-seek rd reader-line -rot s" two" compare  rd reader-position
   -> outcome-ok outcome-ok 0 4 0 1 }T
T{ 14 0 rd reader-seek  0 1 rd reader-seek -> outcome-invalid outcome-invalid }T
T{ s" " whole rd reader-more? rd reader-line nip nip -> false outcome-invalid }T
\ reader-held: the next line where it lies, not taken; none without its line feed, over the
\ limit or under rules that change a line; reader-pass takes it and counts it.
T{ s\" one\ntwo\nthree" whole rd reader-held -rot s" one" compare rd reader-line# -> true 0 0 }T
T{ 3 rd reader-pass rd reader-line# rd reader-line -rot s" two" compare rd reader-line#
   -> 1 outcome-ok 0 2 }T
T{ rd reader-held rot drop -> 0 false }T
T{ s\" 1234567890123456\n12345678901234567\n" whole rd reader-held nip nip 16 rd reader-pass
   rd reader-held nip nip rd reader-line nip nip -> true false outcome-full }T
T{ s\" ab\r\n" whole rd reader-held nip nip reader-text rd reader-rules! rd reader-held nip nip
   -> true false }T
T{ rd reader-free live-blocks @ whole-blocks @ - -> 0 }T
\ lines-each: the lines of a text in memory, an empty one, a last one without a line feed;
\ one that its word changes, and what the word keeps under it.
create lines-put 40 allot
: line-put ( n addr u c-addr u' -- n' addr u'' )
  2>r rot 1+ -rot 2r> bytes-append s" |" bytes-append ;
: lines$ ( c-addr u -- n c-addr u ) 2>r 0 lines-put 0 2r> ['] line-put lines-each ;
T{ s\" a\n\nbc" lines$ s" a||bc|" compare  s\" a\n" lines$ s" a|" compare  s" " lines$ nip -> 3 0 1 0 0 0 }T
create own-text char a c, lf-byte c, char b c,
: emptied ( c-addr u -- ) lf-byte fill ;
T{ own-text 3 ' emptied lines-each  own-text c@ own-text 2 + c@ -> lf-byte lf-byte }T
\ reader-init again frees the earlier buffer first, and reader-free the
\ last: the heap holds exactly as many blocks as before.
variable blocks-before  variable first-buffer
T{ live-blocks @ blocks-before ! 16 16 rd reader-init rd reader-buffer @ first-buffer !
   live-blocks @ blocks-before @ - -> outcome-ok 1 }T
T{ 32 16 rd reader-init rd reader-size @ last-freed @ first-buffer @ =
   live-blocks @ blocks-before @ - -> outcome-ok 32 true 1 }T
T{ rd reader-buffer @ finish rd reader-size @ swap last-freed @ =
   live-blocks @ blocks-before @ - -> 0 true 0 }T
\ heap-claim and heap-release: freeing an empty cell is harmless.
variable claimed
T{ 16 heap-claim swap claimed ! -> true }T
T{ claimed heap-release claimed @ claimed heap-release claimed @ -> 0 0 }T

\ Rules. reader-rules.txt is a byte-order mark, "ab" CR LF, CR LF, a mark and "c" LF
\ and "d" CR without a line feed (16 bytes); reader-noeol.txt is "abcd".
\ The composition fixture reads the same under every rule (above: rules
\ 0 of a zeroed reader).
: rules-file ( -- c-addr u ) s" tests/lib/reader-rules.txt" ;
: open-rules ( rules size limit -- outcome )
  rd reader-init drop rd reader-rules! rules-file rd reader-open ;
: next= ( c-addr u -- flag ) rd reader-line ok? >r compare 0= r> and ;
T{ rd reader-free rd reader-rules @ -> 0 }T
T{ reader-text reader-strict reader-final-lf reader-keep-cr or reader-keep-bom or = -> 0 true }T
\ Ordinary text: the mark, each carriage return before a line feed and
\ the one ending the last line are dropped; the last line is a line.
T{ reader-text 4 64 open-rules -> outcome-ok }T
T{ s" ab" next= s" " next= s\" \xef\xbb\xbfc" next= rd reader-more? s" d" next= -> true true true true true }T
T{ rd reader-position -> 14 0 4 }T
T{ rd reader-more? rd reader-line -> false 0 0 outcome-invalid }T
T{ finish -> }T
\ Strict (Lean's exports): everything stays, and the last line is invalid.
T{ reader-strict 4 64 open-rules -> outcome-ok }T
T{ s\" \xef\xbb\xbfab\r" next= s\" \r" next= s\" \xef\xbb\xbfc" next= rd reader-more? -> true true true true }T
T{ rd reader-line -> 0 0 outcome-invalid }T
T{ finish -> }T
\ One bit at a time.
T{ reader-final-lf 4 64 open-rules -> outcome-ok }T
T{ s" ab" next= s" " next= s\" \xef\xbb\xbfc" next= rd reader-line -> true true true 0 0 outcome-invalid }T
T{ finish -> }T
T{ reader-keep-cr 4 64 open-rules -> outcome-ok }T
T{ s\" ab\r" next= s\" \r" next= s\" \xef\xbb\xbfc" next= s\" d\r" next= -> true true true true }T
T{ finish -> }T
T{ reader-keep-bom 4 64 open-rules -> outcome-ok }T
T{ s\" \xef\xbb\xbfab" next= s" " next= -> true true }T
T{ finish -> }T
\ A dropped byte counts in the limit: the first line is 6 bytes.
T{ reader-text 4 6 open-rules -> outcome-ok }T
T{ s" ab" next= -> true }T
T{ finish -> }T
T{ reader-text 4 5 open-rules -> outcome-ok }T
T{ rd reader-line -> 0 0 outcome-full }T
T{ finish -> }T
\ The rules survive reader-init and reader-open; reader-free clears them.
T{ reader-strict 4 64 open-rules finish -> outcome-ok }T
T{ 4 64 rd reader-init rules-file rd reader-open rd reader-rules @ -> outcome-ok outcome-ok 0 }T
T{ finish reader-keep-cr rd reader-rules! 4 64 rd reader-init rd reader-rules @ -> outcome-ok reader-keep-cr }T
T{ finish -> }T
\ A last line that fills the buffer: the line feed it is given grows it
\ (a buffer of 4 for "abcd", limit 4), or is full at the limit's end.
: open-noeol ( size limit -- outcome )
  rd reader-init drop s" tests/lib/reader-noeol.txt" rd reader-open ;
T{ 4 4 open-noeol s" abcd" next= rd reader-more? -> outcome-ok true false }T
T{ finish -> }T
T{ 1 4 open-noeol s" abcd" next= -> outcome-ok true }T
T{ finish -> }T
T{ 4 3 open-noeol rd reader-line -> outcome-ok 0 0 outcome-full }T
T{ finish -> }T
T{ reader-strict rd reader-rules! 4 4 open-noeol rd reader-line -> outcome-ok 0 0 outcome-invalid }T
T{ finish -> }T
\ Before the first line the line number is 0.
T{ 4 4 open-noeol rd reader-line# -> outcome-ok 0 }T
T{ finish -> }T

\ A file ending in a line feed and a lone carriage return ("a" LF CR):
\ only a line feed ends a line, so ordinary text has a second, empty line
\ (its carriage return dropped, as at the end of any last line); strict
\ framing refuses the last line, and reader-keep-cr alone keeps the CR.
: open-lone-cr ( rules -- outcome )
  rd reader-rules! 4 64 rd reader-init drop s" tests/lib/reader-lone-cr.txt" rd reader-open ;
T{ reader-text open-lone-cr s" a" next= s" " next= rd reader-line# rd reader-more? -> outcome-ok true true 2 false }T
T{ finish -> }T
T{ reader-strict open-lone-cr s" a" next= rd reader-line -> outcome-ok true 0 0 outcome-invalid }T
T{ finish -> }T
T{ reader-keep-cr open-lone-cr s" a" next= s\" \r" next= -> outcome-ok true true }T
T{ finish -> }T

\ reader-close-line on a full buffer at the end of the file: the buffer
\ grows by the line feed, or, when RESIZE is refused, full with nothing
\ changed. (Reading never gets here full: the read that finds the end has
\ room; the reader is set up full by hand.)
: full-at-end ( -- ) 4 64 rd reader-init drop  0 rd reader-start !  4 rd reader-end !
  true rd reader-eof !  s" abcd" rd reader-buffer @ swap move ;
T{ full-at-end 1 heap-refusals ! rd reader-close-line rd reader-size @ rd reader-end @ -> outcome-full 4 4 }T
T{ heap-refusals @ rd reader-close-line rd reader-size @ rd reader-end @ -> 0 outcome-ok 8 5 }T
T{ rd reader-buffer @ 5 s\" abcd\n" compare -> 0 }T
T{ rd reader-free -> }T

\ FNV-style mixing: one step is h xor x, times 16777619, modulo the cell;
\ bytes-mix takes the bytes one at a time, in order, with that step.
T{ 0 0 fnv-step 1 0 fnv-step 0 1 fnv-step 3 3 fnv-step -> 0 16777619 16777619 0 }T
T{ 2 1 fnv-step 3 16777619 * = -> true }T
T{ 5 s" ab" bytes-mix 5 char a fnv-step char b fnv-step = -> true }T
T{ 5 s" ab" bytes-mix 5 s" ba" bytes-mix = 7 pad 0 bytes-mix -> false 7 }T

\ utf8-cut: at most so many bytes, and only whole characters.
T{ s" abc" 2 utf8-cut nip s" abc" 3 utf8-cut nip s" abc" 9 utf8-cut nip s" abc" 0 utf8-cut nip -> 2 3 3 0 }T
T{ s\" a\xe2\x86\x92b" 3 utf8-cut nip s\" a\xe2\x86\x92b" 4 utf8-cut nip s\" \xe2\x86\x92" 2 utf8-cut nip -> 1 4 0 }T
\ utf8-count: the characters of a valid UTF-8 text (its non-continuation
\ bytes), as Lean counts columns.
T{ s" " utf8-count s" abc" utf8-count s\" a\xce\xb1\xe2\x86\x92\xf0\x9d\x94\xb8" utf8-count -> 0 3 4 }T
\ counted-index: the position of a text in a table of counted strings
\ that ends with an empty one.
create kinds-table s" alpha" counted, s" beta" counted, 0 0 counted,
T{ s" beta" kinds-table counted-index s" alpha" kinds-table counted-index -> 1 true 0 true }T
T{ s" gamma" kinds-table counted-index s" " kinds-table counted-index -> false false }T
\ counted-has?: whether the table holds a text.
T{ s" beta" kinds-table counted-has? s" alpha" kinds-table counted-has? -> true true }T
\ plain-byte: control bytes but the tab become ?, all else stays.
T{ 27 plain-byte 13 plain-byte 0 plain-byte 127 plain-byte -> char ? dup dup dup }T
\ U+0080 to U+009F are control characters of two bytes; the letters beside them stay.
T{ s\" \xC2\x9B" c1-control?  s\" \xC2\x80x" c1-control?  s\" \xC2\xA0" c1-control?  s\" \xC3\x9B" c1-control?
   s\" \xC2" c1-control?  s" " c1-control? -> true true false false false false }T
[defined] >string-execute [if]
T{ s\" a\xC2\x9B2J\xC3\x9B\e\xC2" ' type-plain >string-execute s\" a?2J\xC3\x9B?\xC2" compare -> 0 }T
[then]
T{ 9 plain-byte bl plain-byte char ~ plain-byte 195 plain-byte -> 9 bl char ~ 195 }T
T{ s" gamma" kinds-table counted-has? s" " kinds-table counted-has? s" bet" kinds-table counted-has?
   -> false false false }T

cases-done
bye
