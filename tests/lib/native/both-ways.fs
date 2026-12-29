\ Runs the random words that test_native.py writes, as Forth and as machine code, and
\ compares: the items left, a buffer that they write, the THROW code, on eight inputs each.
\ The script includes this file, then a file of words that end with random-word, then calls
\ both-ways. Not a test by itself.
require ../../../src/lib/native/noted.fs
native-host? 0= [if] .( no assembler on this Gforth) cr bye [then]
require ../../../src/lib/portability.fs
\ (No counters of make coverage in the words that are translated.)
[defined] coverage? [if] coverage? false to coverage? [else] false [then] constant counted?

create buf 4096 allot
: mbuf ( n -- a-addr ) 2047 and buf + ;
create name-kept ," mixed Case"
defer indirect   ' negate is indirect
create token ' invert ,
: 0..63 ( n -- n' ) 63 and ;
: divisor ( n -- n' ) 1000 and 1+ ;
: byte ( n -- n' ) 255 and ;
: small-item ( n -- n' ) 1 and ;
max-n invert constant min-n

create all-words 4000 cells allot   variable all-words#
: nth-place ( i -- a-addr ) 2* cells all-words + ;
: nth-word ( i -- xt ) nth-place @ ;
: random-word ( n -- )   \ the newest; n: by how much it changes the depth
  latestxt all-words# @ nth-place 2!  1 all-words# +! ;

create values 0 , 1 , -1 , 7 , 8 , 255 , 100 , min-n , max-n , 2147483648 , -5 , 3 , 4096 ,
  -2147483648 , 77 , 65535 ,
8 constant inputs#   variable sum   variable thrown
: mixed ( n -- ) sum @ 1000003 * xor sum ! ;
: filled ( k -- ) buf 2304 bounds do dup i buf - 31 * + i c! loop drop ;
: given ( k -- x1 .. x9 ) 9 0 do dup i 5 * + 15 and cells values + @ swap loop drop ;
: gathered ( x1 .. xn n -- ) 0 max 0 ?do mixed loop ;
: buffer-mixed ( -- ) buf 2304 bounds do i @ mixed cell +loop ;
: left-behind ( .. d -- ) depth 1- swap - 0 max 0 ?do drop loop ;
: ?balanced ( n i -- n )   \ else the script has counted wrong, and nothing compares
  over 9 - swap nth-place cell+ @ <> abort" a random word is not balanced" ;
: result ( i k -- n )
  dup filled  depth 2 - {: i k d :}  0 sum !
  k given i nth-word catch ?dup if mixed 1 thrown +! d left-behind else
    depth d - i ?balanced gathered then
  buffer-mixed sum @ ;
create before 2000 inputs# * cells allot   create after 2000 inputs# * cells allot
: run-all ( a-addr -- )
  all-words# @ 0 ?do inputs# 0 do
    j i result over j inputs# * i + cells + ! loop loop drop ;

\ ---- Which primitives the words have, by their notes.
variable words-from
create seen 500 cells allot   variable seen#
: seen? ( prim -- flag )
  seen# @ 0 ?do dup i cells seen + @ = if drop true unloop exit then loop drop false ;
: see-one ( prim addr -- )
  words-from @ u< if drop exit then
  dup seen? if drop exit then  seen seen# @ cells + !  1 seen# +! ;
: seen-named ( -- )
  ." reached"  seen# @ 0 ?do space i cells seen + @ >name name>string type loop cr ;

counted? [if] true to coverage? [then]
require ../../../src/lib/native/translate.fs
include ./unused.fs
counted? [if] false to coverage? [then]
[defined] lf-native [if] lf-native order+ [then]   \ (taken off again below)
: always ( addr -- class ) drop translated-word ;
: differ? ( i -- flag )
  inputs# * cells dup before + swap after + inputs# cells tuck compare 0<> ;
: compared ( -- n )
  0 all-words# @ 0 ?do i differ? if
    1+ dup 6 < if ." differs word-" i . cr then then loop ;
: left-threaded ( -- )
  all-words# @ 0 ?do i nth-word why-threaded ?dup if
    ." threaded " . ." word-" i . cr then loop ;
: table-named ( -- )
  ." table"  [: ( a-addr -- )
    @ dup op-run @ dup ['] refuse = swap ['] refuse1 = or if drop exit then
    op-prim @ ?dup if space >name name>string type then ;] ops memo-each cr ;
: coded# ( -- n ) 0 all-words# @ 0 ?do i nth-word why-threaded 0= if 1+ then loop ;
: leading# ( -- n ) 0 all-words# @ 0 ?do i nth-word leads-to-code? - loop ;
: ?ways ( n -- )   \ else the two runs would not be of the two ways
  leading# <> abort" both-ways.fs: the words are not what this run compares" ;
: both-ways ( -- )
  table-named  ['] see-one noted-each seen-named  0 ?ways  before run-all
  ['] always translated-or-tried dup ." translated " . cr
  0> if coded# else 0 then ?ways  after run-all  left-threaded  compared ." words " all-words# @ . ." coded " coded# . ." thrown " thrown @ .
  ." different " . cr ;
[defined] lf-native [if] previous [then]

\ What follows counts as reached: the words that the script writes, and this one.
here words-from !
: chosen ( n -- n' ) dup small-item if ['] 1- else ['] negate then execute ;
