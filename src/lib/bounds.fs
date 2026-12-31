\ Range and memory predicates used to validate input before forming
\ addresses: index and range tests compare signed, so no bound wraps
\ around; and cell-counted records, laid down and read back, whose
\ bounded writers compare a length unsigned, so a length with the top bit
\ set (a negative u) never fits. No state.
\ Interface: cell-pair@ cell-pair! cell-triple@ cell-triple! cell-exchange cell-take
\ cells-exchanged
\ max! min! between? upto?
\ range-at in-ranges? cells-zero? cells= index? cells-index cells-has?
\ cells-each pairs-each cell-at@ pair-at record-at first-nonzero ascii-upper?
\ first-or-second one-of2? one-of3? cell-tally cell-first! cell-spend? epoch+ d+! d-floor
\ timed host-clocks? wall-clock cpu-clock /steady steady steady-raise cell-with finally
\ cell-counted, cell-count
\ counted{ counted+ }counted err-labelled cell-counted= cell-counted! cell-counted+!
\ cell-counted-left cell-counted+?. Requires portability.fs, outcome.fs
\ (any?, 2dup-under), texts.fs (bytes,), macro.fs and module.fs; helpers are private
\ in lf-lib-private (ADR 0010).
\ Example:
\   create primes 2 , 3 , 5 , 7 ,   create odds 3 , 5 , 7 ,
\   3 4 index? .  4 4 index? .  5 primes 4 cells-index . .
\   primes cell+ odds 3 cells= .
\   create buf 0 , 8 allot            \ a buffer of 8 bytes after its count
\   s" abc" buf 8 cell-counted+? .  buf 8 cell-counted-left .
\   s" defghi" buf 8 cell-counted+? .  buf cell-count type
\   \ prints: -1 0 -1 2 -1 -1 5 0 abc
\ More cases, with their results:
\   create primes 2 , 3 , 5 , 7 ,   create odds 3 , 5 , 7 ,
\   3 4 index?  4 4 index?  0 -1 index?    \ true false false
\   5 primes 4 cells-index                 \ 2 true
\   4 primes 4 cells-index  7 primes 4 cells-has?    \ false true
\   0 primes 4 ' + cells-each              \ 17: a sum folded through them
\   primes cell+ odds 3 cells=  primes odds 3 cells=   \ true false
\   create digits 48 , 57 ,  65 , 70 ,       \ 0-9 and A-F
\   char 7 digits 2 in-ranges?  char G digits 2 in-ranges?   \ true false
\   create two 0 , 0 ,   1 2 two cell-pair!  two @  two cell-pair@   \ 1 1 2
\   create three 0 , 0 , 0 ,   4 5 6 three cell-triple!  three cell-triple@
\                                                       \ 4 5 6
\   7 5 7 one-of2?  6 5 7 one-of2?  3 1 2 3 one-of3?    \ true false true
\   2variable spent  0 0 spent 2!  5 0 spent d+!  -1 0 spent d+!  spent 2@
\                                     \ 4 1: added across the low cell
\   variable most  3 most !  7 most max!  5 most max!  most @  4 most min!  most @   \ 7 4
\   7 0 3 0 d-floor  3 0 7 0 d-floor  \ 4 0  0 0: a difference, never below 0
\   ' noop ' utime timed               \ ud: the microseconds noop took
\   create clock /steady allot  clock /steady erase
\   10 0 clock steady  4 0 clock steady  6 0 clock steady  \ 10 0 10 0 12 0
\   20 0 clock steady-raise  9 0 clock steady  \ 23 0: set back 6, raised 8
\   variable depth  1 depth !  : seen ( -- n ) depth @ ;
\   ' seen 2 depth cell-with  depth @   \ 2 1: set for seen, then given back

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./macro.fs
require ./outcome.fs
require ./texts.fs
require ./module.fs

lf-lib-private module-open

lf-lib set-current
\ True when lo <= n <= hi; false whenever hi < lo.
macro: between? ( n lo hi -- flag ) rot tuck < 0= -rot swap < 0= and ;macro
\ True when 0 <= n <= limit; false for any negative limit.
macro: upto? ( n limit -- flag ) 0 swap between? ;macro
\ Two adjacent cells in the order they lie in memory, x1 at addr and x2 in
\ the next cell (2@ and 2! keep the top of the stack at addr instead): two
\ neighbouring fields of a record read or written together where each is
\ also used alone, or whose layout is fixed. Unchecked, as @ and !.
macro: cell-pair@ ( addr -- x1 x2 ) 2@ swap ;macro
macro: cell-pair! ( x1 x2 addr -- ) tuck cell+ ! ! ;macro
\ The same for three adjacent cells, x1 at addr: a record's three
\ neighbouring fields.
macro: cell-triple@ ( addr -- x1 x2 x3 ) dup @ swap cell+ cell-pair@ ;macro
macro: cell-triple! ( x1 x2 x3 addr -- ) tuck 2 cells + ! cell-pair! ;macro
\ The cells at addr1 and addr2 exchanged (the same address leaves it as it was).
macro: cell-exchange ( addr1 addr2 -- ) 2dup @ swap @ rot ! swap ! ;macro
: cells-exchanged ( a-addr1 a-addr2 u -- )   \ two records of u bytes, whole cells
  1 cells / 0 ?do 2dup cell-exchange  cell+ swap cell+ swap loop 2drop ;
\ The cell at addr, 0 left in its place (a closure taken from its record to be run once).
: cell-take ( addr -- x ) dup @ swap 0 swap ! ;
\ The cell at addr raised to n when it is below n, or lowered to n when it is above it.
: max! ( n addr -- ) tuck @ max swap ! ;
: min! ( n addr -- ) tuck @ min swap ! ;
\ Whether lo <= x <= hi for one of the n pairs (lo, hi) of cells from
\ a-addr (a table of ranges, such as a character class); n <= 0 holds
\ none. range-at gives pair k; in-range-at? is in-ranges?'s test of it.
: range-at ( a-addr k -- lo hi ) 2* cells + cell-pair@ ;
lf-lib-private set-current
: in-range-at? ( x a-addr k -- x a-addr flag ) 2dup-under range-at between? ;
lf-lib set-current
: in-ranges? ( x a-addr n -- flag ) ['] in-range-at? any? nip nip ;

\ True when the n cells starting at addr are all zero; n <= 0 reads nothing
\ and is true.
: cells-zero? ( addr n -- flag )
  0 max 0 ?do dup @ if drop false unloop exit then cell+ loop drop true ;
\ True when the n cells from a-addr1 equal the n cells from a-addr2, cell
\ by cell (never as bytes, so padding and host byte order do not matter);
\ n <= 0 reads nothing and is true.
: cells= ( a-addr1 a-addr2 n -- flag )
  0 max cells 0 ?do over i + @ over i + @ <> if 2drop false unloop exit then cell +loop
  2drop true ;
\ True when 0 <= i < n, i an index into n items; false whenever n <= 0
\ (`0 n within` would take every i >= 0 for a negative n).
macro: index? ( i n -- flag ) over 0< if 2drop false else < then ;macro
\ The first index i < n whose cell, in the n cells from addr, holds x,
\ and true; or false. n <= 0 reads nothing.
: cells-index ( x addr n -- i true | false )
  0 max 0 ?do 2dup i cells + @ = if 2drop i true unloop exit then loop 2drop false ;
\ Whether one of the n cells from addr holds x.
macro: cells-has? ( x addr n -- flag ) cells-index dup if nip then ;macro
\ Run xt ( i*x x -- i*x ) on each of the n cells from a-addr in order,
\ the first first; n <= 0 runs none. The values below a-addr are the
\ steps' to read and replace, keeping their number (a step that changes
\ them makes a fold). xt is the index of an outer loop run once, read
\ with J (as outcome.fs's ok-each keeps its step), so each step finds
\ i*x and its cell's value alone. A step must not change the n cells.
: cells-each ( i*x a-addr n xt -- i*x )
  dup 1+ swap ?do 0 max cells bounds ?do i @ j execute cell +loop loop ;
\ The same over an array of n cell pairs, each read with 2@ (texts,
\ address and length: the converter's universe names, the resolver's
\ hidden names; converter batch 1d).
: pairs-each ( i*x a-addr n xt -- i*x )
  dup 1+ swap ?do 0 max 2* cells bounds ?do i 2@ j execute 2 cells +loop loop ;
\ Element i of an array of cells at a-addr; the address of pair i of an
\ array of cell pairs (2@ and 2! read and write it); the address of
\ record i, of size bytes each, from a-addr. Unchecked: the caller keeps
\ i within the array (index? first).
: cell-at@ ( i a-addr -- x ) swap cells + @ ;
: pair-at ( i a-addr -- addr ) swap 2* cells + ;
: record-at ( i size a-addr -- addr ) >r * r> + ;
\ The first of two values that is not zero, else zero: the first failure
\ of two steps that give 0 for success (an ior, an image). The same code
\ as outcome.fs's outcome-and, whose ok is 0; that one names outcomes.
: first-nonzero ( x1 x2 -- x ) over if drop else nip then ;
\ An ASCII capital letter (A to Z; a byte of a UTF-8 sequence never is one).
: ascii-upper? ( char -- flag ) [char] A [char] Z 1+ within ;
\ x1 when n is 1, else x2: one of two values by its place from 1.
: first-or-second ( x1 x2 n -- x ) 1 = if drop else nip then ;
\ Whether x equals a or b (one-of2?), or one of a, b and c (one-of3?):
\ a kind, tag, mode or character tested against two or three values.
: one-of2? ( x a b -- flag ) >r over = swap r> = or ;
: one-of3? ( x a b c -- flag ) 2>r over = swap 2r> one-of2? or ;
\ One more in cell i of an array of counts at a-addr (unchecked, as
\ cell-at@).
: cell-tally ( i a-addr -- ) swap cells + 1 swap +! ;
\ x stored when the cell holds 0: the first of several stays.
: cell-first! ( x a-addr -- ) dup @ if 2drop else ! then ;
\ One unit spent from the count at a-addr when it is above zero: true;
\ else false and the count unchanged (a fuel or work budget).
: cell-spend? ( a-addr -- flag )
  dup @ 0> if -1 swap +! true else drop false then ;
\ A generation counter one step on: 1+, saturating to -1 (poisoned)
\ instead of wrapping at max-n, and once negative it stays.
: epoch+ ( generation -- generation' )
  dup 0< if exit then dup max-n = if drop -1 else 1+ then ;
\ Doubles: d+! adds d to the double at addr (kept as 2! and 2@ keep it: a
\ byte, line or microsecond count past 2^32 on 32-bit cells); d-floor is
\ d1 - d2, or 0 when d2 is the larger (the time since a start, never
\ negative when a wall clock was set back). Constant time.
: d+! ( d addr -- ) dup >r 2@ d+ r> 2! ;
: d-floor ( d1 d2 -- d ) d- 0 0 dmax ;
\ timed runs xt and gives the time it took by clock ( -- d ), a double
\ such as UTIME's microseconds: the end's reading less the start's, by
\ d-floor. The start and clock wait on the return stack, so xt finds the
\ stack as timed's caller left it below xt (lib/task.fs job-call: a job's
\ sentinel directly below the check); a THROW in xt or clock passes
\ through, with no time.
: timed ( i*x xt clock -- j*x d )
  tuck execute 2>r swap >r execute r> execute 2r> d-floor ;
\ The host's clocks, microseconds as doubles: wall-clock since 1970, cpu-clock this
\ process's processor time, the system's for it included. A host without Gforth's
\ utime and cputime (0.7.3 has both) reads 0 always: host-clocks? is false.
[defined] utime [defined] cputime and [if]
true constant host-clocks?
: wall-clock ( -- d ) utime ;
: cpu-clock ( -- d ) cputime d+ ;
[else]
false constant host-clocks?
: wall-clock ( -- d ) 0 0 ;
: cpu-clock ( -- d ) 0 0 ;
[then]
\ A steady clock: the readings of a clock that may be set back (UTIME is
\ gettimeofday, which a clock sync steps back), made never to go back. Its
\ record, /steady bytes zeroed to start, holds two doubles: the reading
\ given last and the reading taken last. steady adds to the reading given
\ the time from the reading taken to d, none when d is below it (a step
\ back), keeps d as the reading taken and gives the sum: a step back
\ costs at most the time between the two readings around it and every
\ other interval counts in full, so a lap of one record is never
\ negative and never shorter than the laps it holds.
\ steady-raise makes the reading given at least d, never less. A clock
\ set forward is not seen. One task reads a record at a time. Constant
\ time.
begin-structure /steady
lf-lib-private set-current
  2 cells +field steady-given  \ the reading given last
  2 cells +field steady-taken  \ the reading taken last
end-structure
\ d less the double at addr, never below 0; d kept there.
: steady-step ( d addr -- d' ) >r 2dup r@ 2@ d-floor 2swap r> 2! ;
lf-lib set-current
: steady ( d steady -- d' )
  dup >r steady-taken steady-step r@ steady-given d+! r> steady-given 2@ ;
: steady-raise ( d steady -- ) steady-given dup >r 2@ dmax r> 2! ;
\ Run xt with the cell at addr set to x, then give the cell back its old
\ value, also when xt throws (the THROW is then passed on): a value in
\ force for one call and its callees, as a reader scope (decimal.fs's
\ in-base is base cell-with; front/simp/theorems.fs's lf-simp-with-prio;
\ front/simp/discharge.fs's discharge depth). The old value and addr wait
\ on the return stack, so xt finds the stack as cell-with's caller left it
\ below xt. Moved here from decimal.fs (re-check R6 of simp family slice 2).
: cell-with ( i*x xt x addr -- j*x ) dup @ over 2>r ! catch 2r> ! throw ;
\ Run xt ( i*x x -- j*x ) on x, then free-xt ( x -- ) on x, also when xt
\ throws: a record a call makes, given back on every path (the kernel
\ bridge's walk, comparison and instantiateMVars records). x, xt and
\ free-xt are locals. A THROW of xt is passed on after the free. One of
\ free-xt is passed on when xt returned, and dropped when xt threw: the
\ caller sees the first error, the one that ended its call.
: finally ( i*x x xt free-xt -- j*x ) {: x xt free :}
  x xt catch ?dup if x free catch if drop then throw then x free execute ;
\ A cell-counted array or text: its count in the first cell, its cells
\ or bytes after it. cell-counted, compiles text of any length as one
\ (its length in a cell, then its bytes), then aligns: for tables of
\ names and messages built while loading. cell-count reads one back: the
\ address after the count and the count, as COUNT gives a counted
\ string's (unchecked: addr holds such a record).
: cell-counted, ( c-addr u -- ) dup , bytes, align ;
macro: cell-count ( addr -- addr' n ) dup cell+ swap @ ;macro
\ A cell-counted text laid down from pieces, for a text longer than one S" (a message,
\ a list of flags): counted{ starts an empty one at HERE, counted+ appends a piece and
\ counts it, }counted aligns HERE after it; the address is the text's, as for
\ cell-count. Example: counted{ s" ab" counted+ s" cd" counted+ }counted cell-count
\ gives the text abcd.
: counted{ ( -- addr ) here 0 , ;
: counted+ ( addr c-addr u -- addr ) 2dup bytes, nip over +! ;
: }counted ( addr -- addr ) align ;
\ A line on standard error: the label c-addr2 u2, then the text c-addr1 u1 (a name, a
\ message); a failed write is ignored, as a report on the way to a THROW must not fail.
: err-labelled ( c-addr1 u1 c-addr2 u2 -- )
  stderr write-file drop stderr write-line drop ;
\ Whether two cell-counted texts hold the same bytes (one COMPARE, no
\ memory; the IL emitter's test of a self call, src/il/emit.fs).
: cell-counted= ( text1 text2 -- flag ) >r cell-count r> cell-count compare 0= ;
\ The same as a buffer of room bytes after its count cell (a record's
\ text field): cell-counted! puts the text c-addr u in it (true; false,
\ nothing changed, when u is more than room), cell-counted+! appends it
\ (unchecked: the caller made sure it fits). Lengths compare unsigned.
: cell-counted! ( c-addr u addr room -- flag )
  2 pick u< if drop 2drop false exit then 2dup ! cell+ swap move true ;
: cell-counted+! ( c-addr u addr -- ) 2dup +! cell-count + over - swap move ;
\ The same buffer, bounded: cell-counted-left gives the bytes still free
\ (room less the count), and cell-counted+? appends c-addr u only when it
\ fits (true; false, nothing changed, when it does not), so the caller
\ chooses to drop the text, clip it (`cell-counted-left min` first) or
\ fail.
: cell-counted-left ( addr room -- n ) swap @ - ;
: cell-counted+? ( c-addr u addr room -- flag )
  over swap cell-counted-left 0 max 2 pick u< if drop 2drop false exit then
  cell-counted+! true ;

module-close
base !   \ the BASE this file was loaded with
