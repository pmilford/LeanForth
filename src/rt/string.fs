\ Lean's String (lean.h of Lean 4.35.0, lines 1398-1510; src/runtime/object.cpp 2031-2598)
\ and Name's hash and equality (lean.h 3238-3252, object.cpp 2820-2853, Init/Prelude.lean
\ Name.hash): group 7 of the runtime (docs/development/RUNTIME.md). Untrusted.
\
\ A string object (tag 249) is its header, m_size (its bytes and the terminating 0),
\ m_capacity (the bytes it has room for), m_length (its code points), then its UTF-8
\ bytes and a 0; made by alloc-object, no heartbeat, as lean_alloc_string. A String.Pos
\ is a byte offset, a Nat. A String is valid UTF-8: mk-string (lean_mk_string_from_bytes)
\ puts U+FFFD for each invalid sequence, as Lean does. The in-place rule as for arrays:
\ push, append and set change an exclusive string in place, a full one grown to capacity
\ + size + extra (string_ensure_capacity); a shared one is copied to twice its new size
\ (mk_capacity) and counted down. Positions follow object.cpp outside the text or
\ inside a character: utf8-get gives 'A' (65), next adds one, prev steps back to a first
\ byte, extract gives "" or runs to the end, set leaves the string unchanged; an mpz
\ position is past every string. Order is byte-wise (memcmp); string-compare gives
\ Ordering's constructor index (lt 0, eq 1, gt 2). String.hash and Substring's
\ (slice-hash) are MurmurHash64A of the bytes with seed 11 (lib/hash64.fs). A string
\ literal is a persistent object in the dictionary (persistent-string).
\
\ Names (Lean's Name: anonymous box 0; str tag 1 and num tag 2, two fields, then the
\ hash as a 64-bit scalar): name-hash reads it (1723 for anonymous), name-mk-str and
\ name-mk-num build a name with the hash of Prelude's Name.hash (mixHash of the prefix's
\ hash and the string's hash, or the number below 2^64, else 17), name-eq is
\ lean_name_eq. Not here: Lean's linear marks (String.markLinear).
\
\ State: none. Requires object.fs, ctor.fs, nat.fs, array.fs (panic-text, byte arrays),
\ bytes.fs (UTF-8), decimal.fs and hash64.fs. Example: "αβ" with 'γ' pushed, its length
\ and the byte position after α.
\   s" αβ" mk-string $3b3 string-push dup string-length unbox .
\   0 box string-utf8-next unbox .   \ prints: 3 2

base @ decimal
require ./object.fs
require ./ctor.fs
require ./nat.fs
require ./array.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ../lib/hash64.fs

rt-open
lf-rt set-current
\ ---- The object (lean.h 1398-1440): lean_alloc_string, count 1, no heartbeat.
: alloc-string ( size capacity len -- s )
  over /string-object + tag-string 0 rot alloc-object
  tuck string-m-length ! tuck string-m-capacity ! tuck string-m-size ! ;
: string-cstr ( s -- addr ) string-cptr ;
\ lean_string_size counts the terminating 0; string-len is m_length.
: string-size ( s -- n ) string-m-size @ ;
: string-len ( s -- n ) string-m-length @ ;
: string-capacity ( s -- n ) string-m-capacity @ ;
\ The UTF-8 bytes of s, without the terminating 0.
: string-text ( s -- addr u ) dup string-cptr swap string-size 1- ;
: string-length ( s -- x ) string-len box ;
: string-utf8-byte-size ( s -- x ) string-size 1- box ;
lf-rt-private set-current
: text-size ( s -- n ) string-size 1- ;
: string-end ( s -- addr ) string-text + ;
: terminate ( s -- s ) 0 over string-end c! ;
: byte-at ( s n -- c ) swap string-cptr + c@ ;
: text-from ( s n -- addr u ) swap string-text rot /string ;
\ The bytes addr u into the new string s, then its 0.
: fill-string ( addr u s -- s ) dup >r string-cptr 2dup + 0 swap c! swap move r> ;

lf-rt set-current
\ lean_mk_string_unchecked: the valid UTF-8 addr u of len code points.
: mk-string-unchecked ( addr u len -- s ) over 1+ dup rot alloc-string fill-string ;
: mk-string-from-bytes-unchecked ( addr u -- s ) 2dup utf8-count mk-string-unchecked ;
: mk-ascii-string-unchecked ( addr u -- s ) dup mk-string-unchecked ;
lf-rt-private set-current
: empty-string ( -- s ) 0 0 0 mk-string-unchecked ;
$fffd constant replacement   \ U+FFFD, for an invalid sequence
\ Past an invalid byte and the continuation bytes after it (lean_mk_string_lossy_recover).
: skip-invalid ( addr u -- addr' u' )
  1 /string begin dup while over c@ $c0 and $80 = while 1 /string repeat then ;
\ The first character of addr u and the rest; U+FFFD for an invalid sequence.
: next-char ( addr u -- addr' u' c )
  2dup utf8-length ?dup if >r over r@ utf8-decode -rot r> /string rot exit then
  skip-invalid replacement ;

\ ---- Growing (object.cpp 2036-2050, 2133-2172)
lf-rt set-current
\ lean_copy_string (consumes s): its bytes in a new string of capacity cap.
: copy-string ( s cap -- r )
  over string-size swap 2 pick string-len alloc-string
  over string-cptr over string-cptr 3 pick string-size move swap dec ;
lf-rt-private set-current
: copy-same-string ( s -- r ) dup string-capacity copy-string ;
lf-rt set-current
: string-ensure-exclusive ( s -- r ) ['] copy-same-string ensure-exclusive ;
lf-rt-private set-current
\ Room for extra more bytes: an exclusive s grown to capacity + size + extra when full
\ (string_ensure_capacity), a shared one copied to twice size + extra (mk_capacity).
: string-room ( s extra -- r )
  over string-size + over string-capacity 2dup u> if + copy-string else 2drop then ;
: ensure-room ( s extra -- r )
  over is-exclusive if string-room exit then over string-size + 2* copy-string ;
\ Bytes after s's, then its 0; m_length is the caller's (+length). The room is there:
\ the checking variant checks it (rt-no-room).
: text-room? ( u s -- flag ) tuck string-size + swap string-capacity u> 0= ;
: ck-text ( addr u s -- addr u s ) 2dup text-room? 0= rt-no-room and throw ;
: ck-char ( c s -- c s ) over utf8-size over text-room? 0= rt-no-room and throw ;
: grow-size ( s u -- s ) over string-m-size +! terminate ;
\ The u bytes at addr; the character c's bytes; n more code points.
: put-bytes ( addr u s -- s )
  ?ck ck-text 2dup 2>r string-end swap move 2r> swap grow-size ;
: put-char ( c s -- s ) ?ck ck-char tuck string-end utf8-put grow-size ;
: +length ( s n -- s ) over string-m-length +! ;

lf-rt set-current
\ lean_string_push (consumes s).
: string-push ( s c -- r ) swap 5 ensure-room put-char 1 +length ;
lf-rt-private set-current
\ The characters of addr u, each pushed onto s (lean_mk_string_lossy_recover).
: push-chars ( s addr u -- s' )
  begin dup while next-char >r rot r> string-push -rot repeat 2drop ;
lf-rt set-current
\ lean_mk_string_from_bytes, also lean_mk_string: each invalid sequence becomes U+FFFD.
: mk-string-from-bytes ( addr u -- s )
  2dup utf8-valid? if mk-string-from-bytes-unchecked exit then
  empty-string -rot push-chars ;
: mk-string ( addr u -- s ) mk-string-from-bytes ;
\ lean_string_append (consumes s1, borrows s2).
: string-append ( s1 s2 -- r )
  dup >r text-size ensure-room r@ string-text rot put-bytes r> string-len +length ;

\ ---- Comparisons and hashes (object.cpp 2195-2227, 2550-2597)
lf-rt-private set-current
: two-texts ( s1 s2 -- a1 u1 a2 u2 ) >r string-text r> string-text ;
lf-rt set-current
: string-eq ( s1 s2 -- flag ) 2dup = if 2drop true exit then two-texts compare 0= ;
: string-ne ( s1 s2 -- flag ) string-eq 0= ;
: string-lt ( s1 s2 -- flag ) two-texts compare 0< ;
: string-dec-eq ( s1 s2 -- u8 ) string-eq 1 and ;
: string-dec-lt ( s1 s2 -- u8 ) string-lt 1 and ;
: string-compare ( s1 s2 -- u8 ) two-texts compare 1+ ;
: string-hash ( s -- u ) string-text 11 murmur64a ;
\ lean_string_memcmp: len bytes of s1 from lstart and of s2 from rstart equal (Nats).
: string-memcmp ( s1 s2 lstart rstart len -- u8 )
  unbox >r unbox rot string-cptr + -rot unbox swap string-cptr +
  r@ rot r> compare 0= 1 and ;
\ A String.Slice (its string, start and stop positions): its bytes, hash and order.
: slice-text ( sl -- addr u )
  dup 0 ctor-get string-cptr over 1 ctor-get unbox + swap
  dup 2 ctor-get unbox swap 1 ctor-get unbox - ;
: slice-hash ( sl -- u ) slice-text 11 murmur64a ;
: slice-dec-lt ( sl1 sl2 -- u8 ) >r slice-text r> slice-text compare 0< 1 and ;

\ ---- Positions (object.cpp 2265-2548)
lf-rt-private set-current
\ The first byte of a character, and a character's length from it (1 when none).
: first-byte? ( c -- flag ) dup $c0 and $80 <> swap $f8 u< and ;
create lead-sizes   \ by the byte's top five bits
  1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c,
  1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 1 c, 2 c, 2 c, 2 c, 2 c, 3 c, 3 c, 4 c, 1 c,
: lead-size ( c -- n ) 3 rshift lead-sizes + c@ ;
\ A position as an index: an mpz one is past every string (SIZE_MAX in object.cpp).
: pos-cell ( x -- u ) dup scalar? if unbox else drop -1 then ;
: in-text? ( s u -- flag ) swap text-size u< ;
\ The character at byte u of s, when u is in the text and starts one.
: char? ( s u -- c true | false )
  2dup in-text? 0= if 2drop false exit then text-from 2dup utf8-length ?dup
  if nip utf8-decode true else 2drop false then ;
: prev-first ( s n -- s n' ) 1- begin 2dup byte-at first-byte? 0= while 1- repeat ;
: char-at ( s n -- c ) char? 0= if 65 then ;
\ get!'s result: the character, or 'A' after Lean's panic message.
: char-or-panic ( c true | false -- c )
  if exit then 65 s" Error: invalid `String.Pos` at `String.get!`" panic-text ;
lf-rt set-current
\ lean_string_utf8_get, _get_fast, _get_opt (Option Char) and _get_bang (panics).
: string-utf8-get ( s i -- c ) pos-cell char-at ;
: string-utf8-get-fast ( s i -- c ) unbox char-at ;
: string-utf8-get-opt ( s i -- o ) pos-cell char? if box option-some else 0 box then ;
: string-utf8-get-bang ( s i -- c ) pos-cell char? char-or-panic ;
: string-get-byte-fast ( s i -- u8 ) unbox byte-at ;
: string-uget-byte-fast ( s n -- u8 ) byte-at ;
\ lean_string_utf8_next and _next_fast: the position after the character at i.
: string-utf8-next ( s i -- i' )
  dup scalar? 0= if nip 1 box nat-add exit then unbox
  2dup in-text? if tuck byte-at lead-size + box else nip 1+ cell-to-nat then ;
: string-utf8-next-fast ( s i -- i' ) unbox tuck byte-at lead-size + box ;
\ lean_string_utf8_prev: the start of the character before i.
: string-utf8-prev ( s i -- i' )
  dup scalar? 0= if nip 1 box nat-sub exit then unbox dup 0= if nip box exit then
  2dup swap text-size u> if nip 1- box exit then prev-first nip box ;
: string-utf8-at-end ( s i -- u8 ) pos-cell in-text? 0= 1 and ;
lf-rt-private set-current
: valid-pos? ( s u -- flag )
  over text-size 2dup u> if 2drop drop false exit then
  over = if 2drop true exit then byte-at first-byte? ;
lf-rt set-current
: string-is-valid-pos ( s i -- u8 )
  dup scalar? if unbox valid-pos? else 2drop false then 1 and ;

\ ---- Extract and set
lf-rt-private set-current
\ extract's start: below e and the text's end, at a character's first byte.
: extract-start? ( s b e -- flag )
  over u> 0= if 2drop false exit then
  over text-size over u> if byte-at first-byte? else 2drop false then ;
\ extract's end: at most the text's end; inside a character, the text's end.
: inside-char? ( s u -- flag )
  2dup in-text? if byte-at first-byte? 0= else 2drop false then ;
: extract-end ( s e -- e' )
  over text-size umin 2dup inside-char? if drop text-size exit then nip ;
: extract-bytes ( s b e -- addr u )
  >r over r> extract-end over - >r swap string-cptr + r> ;
\ The characters of s from byte b up to e (cells), or "".
: extract-range ( s b e -- r )
  >r 2dup r@ extract-start? if r> extract-bytes mk-string-from-bytes-unchecked exit then
  r> drop 2drop empty-string ;
lf-rt set-current
\ lean_string_utf8_extract: the characters from b up to e; lean_string_utf8_extract_fast.
: string-utf8-extract ( s b e -- r ) pos-cell >r pos-cell r> extract-range ;
: string-utf8-extract-fast ( s b e -- r )
  unbox swap unbox swap 2dup u< 0= if 2drop drop empty-string exit then
  over - >r swap string-cptr + r> mk-string-from-bytes-unchecked ;
lf-rt-private set-current
\ An ASCII byte replaced by an ASCII c, in place when exclusive.
: set-ascii ( c s n -- r ) swap string-ensure-exclusive tuck string-cptr + rot swap c! ;
\ A character replaced in a new string r: room for s's bytes and one character more, the
\ bytes of s before n, c, the bytes after the character at n, s's length.
: room-for ( s -- r ) text-size 5 + 1 swap 0 alloc-string terminate ;
: prefix ( s n r -- s n r ) >r 2dup swap string-cptr swap r> put-bytes ;
: suffix ( s n r -- s r ) >r over swap 2dup byte-at lead-size + text-from r> put-bytes ;
: same-length ( s r -- s r ) over string-len over string-m-length ! ;
: set-char ( c s n -- r )
  rot >r over room-for prefix r> swap put-char suffix same-length swap dec ;
\ At a character's first byte: in place when it and c are ASCII, else a new string.
: set-at ( c s n -- r )
  2dup byte-at dup first-byte? 0= if 2drop nip exit then
  3 pick or 128 u< if set-ascii exit then set-char ;
lf-rt set-current
\ lean_string_utf8_set (consumes s): the character at i replaced by c.
: string-utf8-set ( s i c -- r )
  -rot pos-cell 2dup in-text? if set-at exit then drop nip ;

\ ---- Lists, byte arrays, numbers, literals
lf-rt-private set-current
: list-push ( s cs -- s' )
  begin dup scalar? 0= while
  tuck 0 ctor-get unbox string-push swap 1 ctor-get repeat drop ;
lf-rt set-current
\ lean_string_mk (consumes the List Char cs) and lean_string_data (consumes s).
: string-mk ( cs -- s ) empty-string over list-push swap dec ;
: string-data ( s -- cs )
  dup text-size 0 box swap begin ?dup while
  >r over r> prev-first tuck char-at box rot list-cons swap repeat swap dec ;
\ lean_string_to_utf8 (borrows s), lean_string_from_utf8_unchecked (consumes a),
\ lean_string_validate_utf8 and lean_decode_lossy_utf8 (borrow a).
: string-to-utf8 ( s -- a )
  string-text 1 over dup alloc-sarray dup >r sarray-cptr swap move r> ;
lf-rt-private set-current
: sarray-text ( a -- addr u ) dup sarray-cptr swap sarray-size ;
lf-rt set-current
: string-from-utf8-unchecked ( a -- s )
  dup sarray-text mk-string-from-bytes-unchecked swap dec ;
: string-validate-utf8 ( a -- u8 ) sarray-text utf8-valid? 1 and ;
: decode-lossy-utf8 ( a -- s ) sarray-text mk-string-from-bytes ;
\ lean_string_of_usize, Nat.repr's text and a decimal String's Nat (digits only).
: string-of-usize ( u -- s ) u>decimal mk-ascii-string-unchecked ;
: nat-repr ( x -- s ) nat>decimal mk-ascii-string-unchecked ;
: string-to-nat ( s -- x ) string-text cstr-to-nat ;
\ A string literal: the valid UTF-8 addr u as a persistent string (count 0) laid down in
\ the dictionary, never counted or freed.
: persistent-string ( addr u -- s )
  align here >r tag-string 0 0 object-header rc-mask invert and , dup 1+ dup , ,
  2dup utf8-count , here swap dup allot move 0 c, align r> ;

\ ---- Names (lean.h 3238-3252, object.cpp 2820-2853, Init/Prelude.lean Name.hash)
\ lean_name_hash_ptr (a str or num name) and lean_name_hash (1723 for anonymous).
: name-hash-ptr ( n -- u ) 16 ctor-get-uint64 ;
: name-hash ( n -- u ) dup scalar? if drop 1723 else name-hash-ptr then ;
lf-rt-private set-current
\ Name.num's number as Name.hash mixes it: below 2^64 itself, else 17.
: num-part ( v -- u )
  dup scalar? if unbox exit then dup mpz-count @ 1 = if nat-low-bits else drop 17 then ;
\ A Name.str or Name.num (tag) of p and x; then its hash, of p's and x's part u.
: name-ctor ( p x tag -- n ) 2 8 alloc-ctor 1 field! 0 field! ;
: hash-name ( n u -- n ) over 0 ctor-get name-hash swap mix-hash swap 16 u64-field! ;
\ One step of lean_name_eq's walk of two names of equal hash: 1 equal, 0 not, -1 go on.
: part-eq? ( n1 n2 -- flag )
  over ptr-tag >r 1 ctor-get swap 1 ctor-get r> 1 = if string-eq else nat-eq then ;
: name-part ( n1 n2 -- n1' n2' r )
  over ptr-tag over ptr-tag <> if 0 exit then 2dup part-eq? 0= if 0 exit then
  0 ctor-get swap 0 ctor-get swap 2dup = if 1 exit then
  over scalar? over scalar? or if 0 exit then -1 ;
lf-rt set-current
\ Name.str p s and Name.num p v (consume p and s or v), hashed as Name.hash.
: name-mk-str ( p s -- n ) dup string-hash >r 1 name-ctor r> hash-name ;
: name-mk-num ( p v -- n ) dup num-part >r 2 name-ctor r> hash-name ;
\ lean_name_eq (borrows both).
: name-eq ( n1 n2 -- u8 )
  2dup = if 2drop 1 exit then over scalar? over scalar? or if 2drop 0 exit then
  2dup name-hash-ptr swap name-hash-ptr <> if 2drop 0 exit then
  begin name-part dup 0< while drop repeat nip nip ;

rt-close
base !
