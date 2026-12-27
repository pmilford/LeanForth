\ Unit tests of src/lib/name-table.fs, tables of names, on their own (no
\ checker loaded): the header's example; the first and the last entry,
\ a name absent, a prefix and an extension of a name, the empty name, a
\ name of 255 bytes, the first of two equal names; entries with no data
\ and with three cells, and entries laid apart; each entry visited once,
\ in order, with the stack below kept; a name over 255 bytes refused; the
\ stack depth after every word. make test-lib also loads the file alone
\ from outside the checkout, in hexadecimal, and checks that BASE returns.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/name-table.fs

\ The header's example.
name-table: colours
s" red" colours name-entry 1 ,
s" green" colours name-entry 2 ,
T{ s" green" colours name-table-find name-entry-data @ -> 2 }T
T{ s" red" colours name-table-find name-entry-data @ -> 1 }T
T{ s" blue" colours name-table-find -> 0 }T
T{ s" gree" colours name-table-find s" greens" colours name-table-find -> 0 0 }T
T{ s" " colours name-table-find -> 0 }T
T{ s" red" colours name-table-find name-entry-name s" red" compare -> 0 }T

\ Names alone, with no data.
name-table: keywords
s" alpha" keywords name-entry  s" beta" keywords name-entry  s" gamma" keywords name-entry
T{ s" gamma" keywords name-table-find name-entry-name s" gamma" compare -> 0 }T
T{ s" alpha" keywords name-table-find 0<> s" alphas" keywords name-table-find -> true 0 }T
T{ s" " keywords name-table-find s" keywords" keywords name-table-find -> 0 0 }T
\ An empty table; the empty name as an entry's name.
name-table: none
T{ s" alpha" none name-table-find -> 0 }T
s" " none name-entry 7 ,
T{ s" " none name-table-find name-entry-data @ s" x" none name-table-find -> 7 0 }T
\ A table laid by name-table, and kept as a constant: aligned, empty,
\ then found in like any other (review omega-1 M2).
1 c, name-table, constant laid
T{ laid aligned laid = laid @ laid cell+ @ s" x" laid name-table-find -> true 0 0 0 }T
s" x" laid name-entry 9 ,
T{ s" x" laid name-table-find name-entry-data @ -> 9 }T

\ Three data cells, a name of 255 bytes, two equal names (the first
\ found), and an entry laid after other definitions.
name-table: nothing-in
create long 255 allot  long 255 char z fill
name-table: wide
s" a" wide name-entry 10 , 11 , 12 ,
long 255 wide name-entry 20 , 21 , 22 ,
s" a" wide name-entry 30 , 31 , 32 ,
: between ( -- ) ;
s" b" wide name-entry 40 , 41 , 42 ,
T{ long 255 wide name-table-find name-entry-data dup @ swap cell+ 2@ -> 20 22 21 }T
T{ s" a" wide name-table-find name-entry-data @ s" b" wide name-table-find name-entry-data @
  -> 10 40 }T
\ name-table-value: the first cell of an entry's data; 0 for no entry, whatever came before.
T{ s" a" wide name-table-value s" b" wide name-table-value long 255 wide name-table-value -> 10 40 20 }T
T{ 5 s" c" wide name-table-value  s" x" nothing-in name-table-value -> 5 0 0 }T
T{ long 254 wide name-table-find -> 0 }T

\ name-table-seek: the first entry a test accepts, x kept; 0 for none.
: len? ( n entry -- n flag ) name-entry-name nip over = ;
T{ 255 wide ' len? name-table-seek name-entry-data @ -> 255 20 }T
T{ 1 wide ' len? name-table-seek name-entry-data @ -> 1 10 }T
: b? ( x entry -- x flag ) name-entry-name s" b" compare 0= ;
T{ 7 wide ' b? name-table-seek name-entry-data @ -> 7 40 }T
: none? ( x entry -- x flag ) drop false ;
T{ 7 wide ' none? name-table-seek -> 7 0 }T
T{ 7 keywords ' b? name-table-seek nip  name-table: nothing  7 nothing ' b? name-table-seek -> 0 7 0 }T

\ Every entry once, in order, the stack below kept.
variable seen  0 seen !
: visit ( x entry -- x ) name-entry-data @ seen @ 100 * + seen ! ;
T{ 99 wide ' visit name-table-each -> 99 }T
T{ seen @ -> 10203040 }T
0 seen !
: count-names ( entry -- ) drop 1 seen +! ;
T{ keywords ' count-names name-table-each seen @ -> 3 }T
T{ name-table: empty  empty ' count-names name-table-each seen @ -> 3 }T

\ A name over 255 bytes is refused (ABORT", -2) before it is linked: the
\ table keeps its four entries, the last still found (review N7).
create longer 256 allot  longer 256 char y fill
: too-long ( -- ior ) longer 256 wide ['] name-entry catch >r 2drop drop r> ;
T{ too-long -> -2 }T
T{ 0 seen ! wide ' count-names name-table-each seen @ -> 4 }T
T{ s" b" wide name-table-find name-entry-data @ longer 255 wide name-table-find -> 40 0 }T

T{ depth -> 0 }T
cases-done
bye
