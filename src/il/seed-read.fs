\ The seed reader: LeanForth's seed file (pinned Lean's IR, written once by
\ scripts/dump_ir.lean; docs/development/SEED.md, "The seed file") read
\ record by record into IL records (il.fs). Untrusted, development input:
\ a fault here makes compiled code wrong, never a proof accepted.
\
\ A seed is lines of fields (lib/fields.fs). The first is `lfseed 2 VERSION
\ GITHASH WHAT`, of pinned Lean's version and githash only; the last `end
\ MODULES FDECLS EXTERNS`; between them each
\ module's records: M (the module and its imports), I (the C symbol of one of
\ its initialisers), L (a closed term, read on first use; format 2), Q (a declaration used
\ before it is defined), F and E (a declaration), X (export name), Y (a
\ signature for run), N (an init fact), B (implemented_by). F is followed
\ by its body, one statement a line in preorder (V J S T U W I D X C A O R
\ G Z, Basic.lean's forms by SEED.md's letters).
\
\ seed-open ( c-addr u arena seed -- outcome ) opens the file c-addr u and
\ reads its first line; seed-close ( seed -- ). seed-record ( seed -- tag
\ outcome ) reads the next top-level record: its letter (a character, M I L
\ Q F E X Y N B), or 0 for the end line. For F and E the declaration is
\ read, body and all, into the arena (emptied first) and seed-decl ( seed
\ -- decl ) gives it; for the others seed-rest ( seed -- c-addr u ) gives
\ the record's fields after the letter, valid until the next seed-record,
\ once their shape is checked (SEED.md's table: M's count of imports, one
\ name for I and L, two for X and B, Q's name and number, N's kind and two names, a Y's
\ signature; any other letter is malformed). The loader checks the names.
\ seed-open-whole ( c-addr u arena seed -- outcome ) reads the whole file into memory
\ instead (told to bytes-used.fs) and closes it, for seed-seek ( ud seed -- outcome ) to
\ any record's offset (seed-offset); full when it cannot be read or has no room.
\ seed-skim! ( flag seed -- ), true: from now on an F record's body is passed over, its
\ lines counted and hashed but not read (decl-body is then 0). A body whose lines do not
\ make up one is still refused at its line; what is wrong inside a line, or nested too
\ deep, only a reading without it finds.
\ seed-open-text ( a-addr u arena seed -- outcome ) reads a seed of u bytes from memory:
\ the caller's ALLOCATEd block, which is the seed's from now on, also when it is refused.
\ seed-open-copy ( c-addr u arena seed -- outcome ) the same from a copy of these bytes,
\ which stay the caller's: reading a record undoes the escapes of its fields in place.
\ seed-head ( ud arena seed -- decl true | outcome false ) the F record at offset ud, its
\ first line alone, into another arena, emptied: what the seed's own arena holds stays;
\ only a seed-seek says where the next seed-record reads. (Not of a record that
\ seed-record has read: a field's escapes are undone where they lie.)
\ Outcomes: ok; invalid for a malformed record (seed-line# ( seed -- n ),
\ the lines read, gives its line, also after seed-close), an index or count
\ of 2^24 or more, an unknown format version, another Lean version or
\ githash, a file that ends without its end line; full for a line longer
\ than 16 MiB, a declaration larger than the arena or nested deeper than 256
\ (bodies and struct or union types alike); the file's own read errors as
\ bytes.fs gives them.
\ seed-totals ( seed -- modules fdecls externs ) the end line's counts.
\
\ Example (tests/il/il.fs runs it on the fixture): count the F records.
\   create sr /seed allot  1000000 il-arena-new drop constant ar
\   s" tests/il/fixtures/run.seed" ar sr seed-open drop
\   0 begin sr seed-record drop ?dup while [char] F = - repeat . sr seed-close
\
\ State: none of its own; a /seed record per reader, one task at a time.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/outcome.fs
require ../lib/bytes.fs
require ../lib/bytes-used.fs
require ../lib/fields.fs
require ../lib/decimal.fs
require ../lib/bounds.fs
require ../lib/xt-table.fs
require ../lib/hash64.fs
require ./il.fs

lf-il-private module-open
lf-il set-current
begin-structure /seed
  /reader +field seed-reader
  2 cells +field seed-line    \ the unread fields of the current line
  2 cells +field seed-fields  \ a record's fields after its letter (seed-rest)
  field: seed-arena
  field: seed-decl
  field: seed-depth           \ nesting of the body being read
  field: seed-lines           \ the lines read, kept after the file is closed
  2 cells +field seed-at      \ the file offset of the current record, a double
  field: seed-hash            \ of the current record's lines, as the file has them
  field: seed-modules  field: seed-fdecls  field: seed-externs
  2 cells +field seed-whole   \ all its bytes, when they are in memory (seed-text@)
  field: seed-skims           \ true: F's bodies are passed over (seed-skim!)
end-structure
lf-il-private set-current
16777216 constant seed-line-limit
256 constant seed-depth-limit   \ the deepest of 4.35.0's seeds is 100
il-count-limit constant seed-count-limit
: bad ( -- ) outcome-invalid seed-fail ;
\ The current line's unread fields made c-addr u; its next field; one that must be there.
: line! ( sr c-addr u -- sr ) 2 pick seed-line 2! ;
: next-field ( sr -- sr c-addr u ) dup seed-line 2@ field-next 2>r line! 2r> ;
: need ( sr -- sr c-addr u ) next-field dup 0= ?bad ;
: line-done ( sr -- sr ) next-field nip ?bad ;
: num ( sr -- sr n ) need field-number 0= ?bad ;
: amount ( sr -- sr n ) num dup seed-count-limit u< 0= ?bad ;
: flag ( sr -- sr f ) num dup 2 u< 0= ?bad 0<> ;
\ A variable's or join point's index: below the count limit.
: index ( sr -- sr n ) amount ;
: arena ( sr n -- sr addr ) over seed-arena @ il-allot ;
\ A field decoded into a text record in the arena.
: decoded ( c-addr u -- c-addr u' ) field-decode ok? 0= ?bad ;
: >text ( sr c-addr u -- sr text ) decoded 2 pick seed-arena @ il-text ;
: text ( sr -- sr text ) need >text ;

create type-names
s" float" counted, s" u8" counted, s" u16" counted, s" u32" counted, s" u64" counted,
s" usize" counted, s" erased" counted, s" obj" counted, s" tobj" counted,
s" float32" counted, s" struct" counted, s" union" counted, s" tagged" counted,
s" void" counted, 0 c, align
create expr-names
s" ctor" counted, s" reset" counted, s" reuse" counted, s" proj" counted,
s" uproj" counted, s" sproj" counted, s" fap" counted, s" pap" counted, s" ap" counted,
s" box" counted, s" unbox" counted, s" num" counted, s" str" counted,
s" isShared" counted, 0 c, align
: named ( sr table -- sr k ) >r need r> counted-index 0= ?bad ;

\ ---- the type names of a Y record's signature (SEED.md; run.fs reads them)
create lean-types s" Nat" counted, s" Int" counted, s" Bool" counted,
  s" String" counted, s" Char" counted, s" UInt8" counted, s" UInt16" counted,
  s" UInt32" counted, s" UInt64" counted, s" USize" counted, s" Float" counted,
  s" Unit" counted, s" List" counted, s" Array" counted, s" Option" counted,
  s" IO" counted, s" Prod" counted, s" type" counted, 0 c, align
0 constant t-nat  1 constant t-int  2 constant t-bool  3 constant t-string
4 constant t-char  5 constant t-u8  6 constant t-u16  7 constant t-u32  8 constant t-u64
9 constant t-usize  10 constant t-float  11 constant t-unit  12 constant t-list
13 constant t-array
14 constant t-option  15 constant t-io  16 constant t-prod  17 constant t-type
18 constant /types
: ty-arity ( k -- n ) dup t-prod = if drop 2 exit then t-list t-io 1+ within 1 and ;

\ A type; a struct's or union's name and members are read and dropped.
defer deeper ( sr -- sr )
: shallower ( sr -- sr ) -1 over seed-depth +! ;
: ty ( sr -- sr code ) type-names named dup struct-type? if
  >r next-field 2drop deeper amount 0 ?do recurse drop loop shallower r> then ;
: arg ( sr -- sr a )
  need 2dup s" _" compare 0= if 2drop -1 else field-number 0= ?bad
  dup seed-count-limit u< 0= ?bad then ;
\ Arrays: a count, then each item (a cell, or a triple).
: counted-array ( sr n size -- sr array ) over >r * cell+ arena r> over ! ;
: cells-array ( sr n -- sr array ) cell counted-array ;
: triples ( sr n -- sr array ) /il-triple counted-array ;
: args ( sr -- sr array )
  amount cells-array dup items 0 ?do over arg nip over i item ! loop ;
\ Read a field with reader ( sr -- sr x ) into the record's field.
: read-into ( sr rec field-xt reader-xt -- sr rec )
  2>r swap r> execute rot tuck r> execute ! ;
: n! ( sr rec field-xt -- sr rec ) ['] num read-into ;
: f! ( sr rec field-xt -- sr rec ) ['] flag read-into ;
: t! ( sr rec field-xt -- sr rec ) ['] ty read-into ;
: a! ( sr rec field-xt -- sr rec ) ['] arg read-into ;
: ys! ( sr rec field-xt -- sr rec ) ['] args read-into ;
: text! ( sr rec field-xt -- sr rec ) ['] text read-into ;
: x! ( sr rec field-xt -- sr rec ) ['] index read-into ;
: param ( sr p -- sr ) ['] param-x x! ['] param-borrow f! ['] param-ty t! drop ;
: params ( sr -- sr array ) amount triples dup items 0 ?do 2dup i triple param drop loop ;
: info ( sr -- sr info )
  /ctor-info arena ['] ci-name text! ['] ci-cidx n! ['] ci-size n! ['] ci-usize n!
  ['] ci-ssize n! ;
: info! ( sr rec field-xt -- sr rec ) ['] info read-into ;

\ ---- expressions: one reader per kind, ( sr e -- sr e )
: xv! ( sr e -- sr e ) ['] expr-x x! ;
: e-ctor ( sr e -- sr e ) ['] expr-info info! ['] expr-ys ys! ;
: e-reset ( sr e -- sr e ) ['] expr-i x! xv! ;
: e-reuse ( sr e -- sr e ) xv! ['] expr-info info! ['] expr-updt f! ['] expr-ys ys! ;
: e-sproj ( sr e -- sr e ) ['] expr-i n! ['] expr-offset n! xv! ;
: e-call ( sr e -- sr e ) ['] expr-name text! ['] expr-ys ys! ;
: e-ap ( sr e -- sr e ) xv! ['] expr-ys ys! ;
: e-box ( sr e -- sr e ) ['] expr-ty t! xv! ;
\ A Nat literal: its value when it fits in a cell, else its digits (a text).
: lit ( sr -- sr x big? ) need 2dup field-number if nip nip false exit then
  2dup decimal-digits? 0= ?bad >text true ;
: e-num ( sr e -- sr e ) >r lit r@ expr-big ! r@ expr-lit ! r> ;
: e-str ( sr e -- sr e ) ['] expr-lit text! ;
14 ' bad xt-table: expr-readers
' e-ctor il-ctor expr-readers xt-table!    ' e-reset il-reset expr-readers xt-table!
' e-reuse il-reuse expr-readers xt-table!  ' e-reset il-proj expr-readers xt-table!
' e-reset il-uproj expr-readers xt-table!  ' e-sproj il-sproj expr-readers xt-table!
' e-call il-fap expr-readers xt-table!     ' e-call il-pap expr-readers xt-table!
' e-ap il-ap expr-readers xt-table!        ' e-box il-box expr-readers xt-table!
' xv! il-unbox expr-readers xt-table!       ' e-num il-num expr-readers xt-table!
' e-str il-str expr-readers xt-table!      ' xv! il-isshared expr-readers xt-table!
: kind! ( rec k -- rec ) over ! ;
: expr ( sr -- sr e ) expr-names named >r /il-expr arena r> kind!
  dup expr-kind @ expr-readers xt-table@ execute ;

\ ---- statements: one reader per letter, ( sr node -- sr node )
\ The line just read mixed into the record's hash, before its fields are decoded in
\ place (murmur64a mixes its length too).
: line-mix ( sr -- sr )
  dup seed-hash {: h :} dup seed-line 2@ h @ murmur64a h ! ;
\ The line just read hashed and counted.
: line-told ( sr -- sr ) line-mix 1 over seed-lines +! ;
\ Whether a line ends in a space, which only an empty last field could need (SEED.md: % is
\ the empty text): refused, whether the line's fields are read or passed over.
: ends-in-space? ( c-addr u -- flag ) dup if 1- + c@ bl = else nip then ;
: read-line ( sr -- sr ) dup seed-reader reader-line dup ok? 0= if seed-fail then drop
  line! line-told  dup seed-line 2@ ends-in-space? ?bad ;
defer body ( sr -- sr node )
:noname ( sr -- sr )
  1 over seed-depth +! dup seed-depth @ seed-depth-limit >
  if outcome-full seed-fail then ; is deeper
\ A body that starts on the next line, after the end of this one; one nested.
: line-body ( sr -- sr node ) line-done body ;
: nested ( sr -- sr node ) line-done deeper body swap shallower swap ;
: s-vdecl ( sr node -- sr node )
  il-vdecl kind! ['] node-x x! ['] node-ty t! ['] node-e ['] expr read-into ;
: s-jdecl ( sr node -- sr node )
  il-jdecl kind! ['] node-j x! ['] node-xs ['] params read-into
  ['] node-v ['] nested read-into ;
: s-set ( sr node -- sr node ) il-set kind! ['] node-x x! ['] node-i n! ['] node-y a! ;
: s-settag ( sr node -- sr node ) il-settag kind! ['] node-x x! ['] node-i n! ;
: s-uset ( sr node -- sr node ) il-uset kind! ['] node-x x! ['] node-i n! ['] node-y x! ;
: s-sset ( sr node -- sr node ) il-sset kind! ['] node-x x! ['] node-i n!
  ['] node-offset n! ['] node-y x! ['] node-ty t! ;
: s-count ( sr node -- sr node )
  il-inc kind! ['] node-x x! ['] node-i n! ['] node-c f! ['] node-persistent f! ;
: s-dec ( sr node -- sr node ) s-count il-dec kind! ;
: s-del ( sr node -- sr node ) il-del kind! ['] node-x x! ;
\ An alternative: its line (A with a ctor info, or O) and its body.
: a-letter ( sr -- sr flag )
  need 2dup s" A" compare 0= if 2drop true exit then s" O" compare ?bad false ;
: alt-a ( sr a -- sr a ) ['] alt-info info! dup alt-info @ ci-cidx @ over alt-cidx ! ;
: alt-o ( sr a -- sr a ) -1 over alt-cidx ! ;
: alt ( sr a -- sr ) swap read-line a-letter >r swap r> if alt-a else alt-o then
  ['] alt-body ['] line-body read-into drop ;
: alts ( sr -- sr array )
  amount triples swap line-done deeper swap
  dup items 0 ?do 2dup i triple alt drop loop swap shallower swap ;
: s-case ( sr node -- sr node )
  il-case kind! ['] node-tid text! ['] node-x x! ['] node-ty t!
  ['] node-cs ['] alts read-into ;
: s-ret ( sr node -- sr node ) il-ret kind! ['] node-y a! ;
: s-jmp ( sr node -- sr node ) il-jmp kind! ['] node-j x! ['] node-ys ys! ;
: s-unreachable ( sr node -- sr node ) il-unreachable kind! ;
128 ' bad xt-table: stmt-readers
' s-vdecl char V stmt-readers xt-table!   ' s-jdecl char J stmt-readers xt-table!
' s-set char S stmt-readers xt-table!     ' s-settag char T stmt-readers xt-table!
' s-uset char U stmt-readers xt-table!    ' s-sset char W stmt-readers xt-table!
' s-count char I stmt-readers xt-table!   ' s-dec char D stmt-readers xt-table!
' s-del char X stmt-readers xt-table!     ' s-case char C stmt-readers xt-table!
' s-ret char R stmt-readers xt-table!     ' s-jmp char G stmt-readers xt-table!
' s-unreachable char Z stmt-readers xt-table!
\ One statement's line, read into a new node (case: with its alternatives).
: letter ( c-addr u -- c ) 1 <> ?bad c@ ;
: stmt ( sr -- sr node ) read-line need letter stmt-readers xt-table@ swap /il-node arena
  rot execute swap line-done swap ;
: terminal? ( node -- flag ) node-kind @ il-case il-unreachable 1+ within ;
\ A body: statements chained by node-next until a terminal one.
: chain ( sr node -- sr )
  begin dup terminal? 0= while >r stmt dup r> node-next ! repeat drop ;
:noname ( sr -- sr node ) stmt dup >r chain r> ; is body

\ ---- declarations
: d-head ( sr decl -- sr decl )
  ['] decl-name text! ['] decl-ty t! ['] decl-xs ['] params read-into ;
\ A new declaration record of a kind, its head read; kept as the seed's current one.
: decl ( sr kind -- sr decl ) >r /il-decl arena r> kind! d-head 2dup swap seed-decl ! ;
\ A body passed over by its shape: how many bodies each line opens, less the one it ends.
\ A line of no statement or alternative is refused here; its fields are not looked at.
\ By a line's letter that number and 1; not-plain for no letter of a body, and for a C,
\ whose number is its count of alternatives less 1.
3 constant not-plain
create skim-steps 256 allot  skim-steps 256 not-plain fill
: skim-step! ( k c -- ) skim-steps + c! ;
: skim-steps! ( k c-addr u -- ) bounds ?do dup i c@ skim-step! loop drop ;
: statement? ( c -- flag ) stmt-readers xt-table@ ['] bad <> ;
: statement-steps ( -- ) 128 0 do i statement? if 1 i skim-step! then loop ;
statement-steps  1 s" AO" skim-steps!  2 s" J" skim-steps!  0 s" RGZ" skim-steps!
not-plain s" C" skim-steps!
: skims-c ( sr -- sr n ) dup seed-line 2@ field-last line! amount 1- ;
: skimmed ( sr c -- sr n )
  dup [char] C = if drop skims-c exit then  skim-steps + c@ dup not-plain = ?bad 1- ;
: skim-line ( sr -- sr n ) read-line need letter skimmed ;
\ Nearly every line is plain: held by the reader, its letter alone in front and not
\ not-plain, no space at the end. Such a line is passed over where it lies, mixed into the
\ hash and counted as read-line does; skim-line takes the others, and alone refuses.
macro: letter-alone? ( c-addr u -- flag ) 1 = swap 1+ c@ bl = or ;macro
macro: space-at-end? ( c-addr u -- flag ) + 1- c@ bl = ;macro
macro: skim-step@ ( c-addr -- k ) c@ skim-steps + c@ ;macro
macro: plain-line? ( c-addr u -- flag )
  over skim-step@ not-plain <> if 2dup letter-alone? if space-at-end? 0=
  else 2drop false then else 2drop false then ;macro
: plain-passed ( sr c-addr u -- sr n )
  line! line-told  dup seed-line 2@ nip over seed-reader reader-pass
  dup seed-line 2@ drop skim-step@ 1- ;
: skim-next ( sr -- sr n )
  dup seed-reader reader-held if 2dup plain-line? if plain-passed exit then then
  2drop skim-line ;
: body-skim ( sr -- sr ) line-done 1 begin >r skim-next r> + ?dup 0= until ;
: f-body ( sr decl -- sr ) over seed-skims @ if drop body-skim exit then
  ['] decl-body ['] line-body read-into drop ;
: f-decl ( sr -- sr ) il-fdecl decl f-body 1 over seed-fdecls +! ;
\ An extern entry (adhoc B, inline B PATTERN, standard B FN, opaque): the
\ C name is FN of the first standard entry whose backend B is all or c.
create entry-names
s" adhoc" counted, s" inline" counted, s" standard" counted, s" opaque" counted,
0 c, align
create entry-fields 1 , 2 , 2 , 0 ,
: skip ( sr n -- sr ) 0 ?do need 2drop loop ;
: c-backend? ( c-addr u -- flag ) 2dup s" all" compare 0= >r s" c" compare 0= r> or ;
: backend? ( sr decl -- sr decl flag )
  >r need decoded c-backend? r> swap over decl-cname @ 0= and ;
: c-name ( sr decl -- sr decl )
  backend? if ['] decl-cname text! else swap 1 skip swap then ;
: entry ( sr decl -- sr decl )
  swap entry-names named dup 2 = if drop swap c-name exit then
  cells entry-fields + @ skip swap ;
: e-decl ( sr -- sr )
  il-extern decl swap amount rot swap 0 ?do entry loop drop line-done
  1 over seed-externs +! ;
\ The Lean a seed must come from: pinned Lean 4.35.0 and its `lean --githash`,
\ which emit.fs and src/rt follow (docs/development/SEED.md, a new version).
: pinned-version ( -- c-addr u ) s" 4.35.0" ;
: pinned-githash ( -- c-addr u ) s" eb6cafb7290e8bd5f2937522d8d804f58f02bafc" ;
: header ( sr -- outcome )
  read-line need s" lfseed" compare ?bad need s" 2" compare ?bad
  need pinned-version compare ?bad need pinned-githash compare ?bad need 2drop line-done
  drop outcome-ok ;
: end-line ( sr -- )
  amount over seed-modules ! amount over seed-fdecls @ <> ?bad
  amount over seed-externs @ <> ?bad line-done drop ;
\ ---- the records the loader reads (M I L Q X Y N B): their fields checked, left unread
create init-kinds s" init" counted, s" builtin" counted, 0 c, align
\ Each a record's fields after its letter, names read by skip (the loader checks them).
: m-shape ( sr -- sr ) 1 skip amount skip ;
: q-shape ( sr -- sr ) 1 skip num drop ;
: one-name ( sr -- sr ) 1 skip ;
: two-names ( sr -- sr ) 2 skip ;
: n-shape ( sr -- sr ) init-kinds named drop 2 skip ;
\ A Y record's signature: a count n, then n argument types and the result in prefix
\ form, each a type name followed by its arguments; need counts the types still to read.
: ty-step ( need sr -- need' sr )
  need lean-types counted-index 0= ?bad ty-arity rot + 1- swap ;
: y-shape ( sr -- sr ) 1 skip amount 1+ swap begin over while ty-step repeat nip ;
128 ' bad xt-table: shapes
' m-shape char M shapes xt-table!     ' q-shape char Q shapes xt-table!
' two-names char X shapes xt-table!   ' two-names char B shapes xt-table!
' y-shape char Y shapes xt-table!     ' n-shape char N shapes xt-table!
' one-name char L shapes xt-table!     ' one-name char I shapes xt-table!
' one-name char P shapes xt-table!
\ A record of letter c checked (any other letter refused), its fields kept for seed-rest.
: keep-fields ( sr -- sr ) dup seed-line over seed-fields 2 cells move ;
: check-shape ( sr c -- sr ) shapes xt-table@ swap keep-fields swap execute line-done ;
: end? ( c-addr u -- flag ) s" end" compare 0= ;
: at! ( sr -- sr ) dup seed-reader reader-position drop 2 pick seed-at 2! ;
: record ( sr -- tag )
  dup seed-reader reader-more? 0= ?bad 0 over seed-hash ! read-line at! need
  2dup end? if 2drop end-line 0 exit then letter
  dup [char] F = if drop f-decl drop [char] F exit then
  dup [char] E = if drop e-decl drop [char] E exit then tuck check-shape drop ;

lf-il set-current
: seed-close ( seed -- ) seed-reader dup reader-close drop reader-free ;
\ Open a seed file, read with arena.
: seed-init ( arena seed -- outcome )
  dup /seed erase tuck seed-arena ! 65536 seed-line-limit rot seed-reader reader-init ;
\ The first line read; the file closed again when it is not a seed's.
: header-read ( seed -- outcome )
  dup ['] header catch dup if nip seed-caught swap seed-close exit then drop nip ;
: seed-start ( c-addr u seed -- outcome )
  reader-strict over seed-reader reader-rules! dup >r seed-reader reader-open
  dup ok? 0= if r> seed-reader reader-free exit then drop r> header-read ;
: seed-open ( c-addr u arena seed -- outcome )
  tuck seed-init dup ok? 0= if nip nip nip exit then drop seed-start ;
: text-read ( a-addr u seed -- )
  {: a u seed :}  a u seed seed-whole 2!  reader-strict seed seed-reader reader-rules!
  a u seed seed-reader reader-whole ;
: seed-open-whole ( c-addr u arena seed -- outcome )
  {: a u arena seed :}  arena seed seed-init dup ok? 0= if exit then drop
  a u ['] slurp-file catch if 2drop seed seed-close outcome-full exit then
  {: b n :}  a u b n bytes-used  b n seed text-read outcome-ok ;
\ The bytes of a seed read whole; as the file has them until a record of it is read.
: seed-text@ ( seed -- c-addr u ) seed-whole 2@ ;
: seed-open-text ( a-addr u arena seed -- outcome )
  {: b n arena seed :}  arena seed seed-init dup ok? 0= if b free throw exit then drop
  b n seed text-read  seed header-read ;
: seed-open-copy ( c-addr u arena seed -- outcome )
  {: a u arena seed :}  u 1 max heap-claim 0= if outcome-full exit then {: b :}
  a b u move  b u arena seed seed-open-text ;
\ Whether seed-record passes over the bodies of F records (see the header).
: seed-skim! ( flag seed -- ) seed-skims ! ;
\ The next record's letter, 0 at the end line.
: seed-record ( seed -- tag outcome )
  dup seed-arena @ il-empty 0 over seed-depth ! ['] record catch
  ?dup if seed-caught nip 0 swap else outcome-ok then ;
\ The hash of the lines of the record read last: the same for the same text.
: seed-hash@ ( seed -- h ) seed-hash @ ;
\ The file offset of the record read last, and the next one read from such an offset.
: seed-offset ( seed -- ud ) seed-at 2@ ;
: seed-seek ( ud seed -- outcome ) seed-reader reader-seek ;
lf-il-private set-current
\ (From a copy of the line: a field is decoded where it stands, and the whole record is
\ read from this place later.)
: line-copied ( sr -- sr )
  dup seed-line 2@ {: sr a u :}  sr a u sr seed-arena @ il-text cell-count line! ;
: head-read ( sr -- decl )
  read-line line-copied  need letter [char] F <> ?bad
  il-fdecl decl swap line-done drop ;
: head-caught ( seed -- decl true | outcome false )
  ['] head-read catch dup if nip seed-caught false else drop true then ;
lf-il set-current
: seed-head ( ud arena seed -- decl true | outcome false )
  {: arena seed :}  seed seed-seek dup ok? 0= if false exit then drop
  arena il-empty  seed seed-arena @ {: own :}  arena seed seed-arena !
  seed head-caught  own seed seed-arena ! ;
: seed-rest ( seed -- c-addr u ) seed-fields 2@ ;
: seed-line# ( seed -- n ) seed-lines @ ;
: seed-totals ( seed -- modules fdecls externs )
  dup seed-modules @ over seed-fdecls @ rot seed-externs @ ;
module-close
base !   \ the BASE this file was loaded with
