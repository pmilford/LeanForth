\ Tables from a pair of cells to one cell, made for what a walk over a graph remembers: a
\ result by (node, depth), the pairs of nodes met. A general tool with no Lean knowledge;
\ untrusted.
\
\ When to take it, and not memo.fs: a key of two cells, a value of a few, no hook to run
\ (no stale values, no metered memory), and so many short uses that the generality of
\ memo.fs is most of their cost: it hashes and compares by hooks a key it first lays in
\ memory.
\
\ The method. The entries (k1, k2, value) lie in a slab in the order they came, and are
\ found through an index of 2^n cells, open addressing with linear probing: a slot holds 0
\ (free) or its entry's offset in the slab, plus 1. The home slot is the top n bits of
\ (k2 * m + k1) * m, m odd and near 2^w / 1.618 (Knuth's multiplicative hashing), so keys
\ that differ in any bits spread, high ones too. The index is at most half full; when it
\ would pass that, both blocks double. Two keys are equal when both cells are.
\
\ Keys are compared as numbers. A caller whose key is an address keeps the object alive
\ while the table holds the key, or an object made later at that address is taken for it.
\
\ Interface: /duo duo-find duo@ duo-claim duo-met? duo-each duo-count duo-free duo-empty
\   duo-cut duo-more!
\   duo-find ( k1 k2 duo -- a-addr | 0 )  the key's value cell
\   duo@ ( k1 k2 duo -- x true | false )  its value
\   duo-claim ( k1 k2 duo -- a-addr outcome )  its value cell, a new one 0; or 0 and full
\   duo-met? ( k1 k2 duo -- flag outcome )  whether the key was there; it is there now. Or
\       false and full
\   duo-each ( i*x xt duo -- j*x )  xt ( i*x a-addr -- j*x ) on every value cell, the
\       oldest first; xt adds nothing
\   duo-count ( duo -- n )  its entries
\   duo-free ( duo -- )  empty again, its memory given back
\   duo-empty ( duo -- )  empty again; a table of at most duo-small slots keeps its
\       memory, so one often filled and emptied does not go to the heap each time
\   duo-cut ( n duo -- )  only its n oldest entries stay (all, when it has no more); a
\       cut costs a pass over the slots
\   duo-more! ( n duo -- )  each value has n cells more than one from now on; a table of
\       another width loses its entries and its memory
\ The record is all zero bytes before its first use, and after duo-free (but for
\ duo-more!'s number, which stays): an empty table that holds no memory. Full: the heap
\ refused; nothing changed. The address of a value cell is good until the next duo-claim
\ or duo-met?. Both make room before they look, so a key that is there already can double
\ a full table, or be refused as full.
\
\ Example:
\   create seen /duo allot  seen /duo erase
\   7 3 seen duo-claim drop 49 swap !
\   7 3 seen duo@ . .  3 7 seen duo@ .  3 7 seen duo-met? drop .  seen duo-count .
\   seen duo-free
\   \ prints: -1 49 0 0 2
\
\ State: the caller's record, which may move. One table is one task's. Helpers are private
\ in lf-lib-private.

base @ decimal
require ./portability.fs
require ./macro.fs
require ./outcome.fs
require ./bits.fs       \ cell-bits
require ./blocks.fs     \ allocate0 heap-release
require ./slab.fs
require ./module.fs

lf-lib-private module-open
lf-lib set-current
begin-structure /duo
lf-lib-private set-current
  field: duo-index          \ the slots, or 0 before the first entry
  field: duo-mask           \ slots - 1
  field: duo-shift          \ from a product to its top bits, a slot's number
  field: duo-room           \ entries that still fit before it grows
  field: duo-more           \ cells of a value beyond the first
  /slab +field duo-entries  \ k1, k2, value
end-structure
lf-lib set-current
2048 constant duo-small     \ slots: a larger table gives its memory back when emptied
lf-lib-private set-current
macro: /duo-entry ( duo -- au ) duo-more @ 3 + cells ;macro
4 constant duo-first-log2   \ 16 slots, 8 entries
\ 2^64 / 1.618; on a host of 32-bit cells its low half, odd too.
$9E37 16 lshift $79B9 or 16 lshift 16 lshift
$7F4A 16 lshift $7C15 or or constant duo-m

\ ---- Finding.
macro: duo-home ( k1 k2 duo -- i )
  duo-shift @ -rot duo-m * + duo-m * swap rshift ;macro
macro: duo-value ( entry -- a-addr ) 2 cells + ;macro
macro: duo-places ( duo -- index mask base )   \ base + what a slot holds is its entry
  dup duo-index @ swap dup duo-mask @ swap duo-entries slab-base 1- ;macro
macro: duo-keyed? ( entry k1 k2 -- entry flag )
  2 pick cell+ @ = swap 2 pick @ = and ;macro
\ The key's value cell; or the free slot where the key belongs. The table has an index.
: duo-seek ( k1 k2 duo -- a-addr true | slot false )
  {: k1 k2 duo :}  k1 k2 duo duo-home  duo duo-places {: index mask base :}
  begin dup cells index + @ ?dup while   \ i, the slot's offset + 1
    base + k1 k2 duo-keyed? if nip duo-value true exit then  drop 1+ mask and
  repeat cells index + false ;

\ ---- Growing. What a slot holds of an entry, and an entry put into its slot.
macro: duo-named ( entry duo -- u ) duo-entries slab-base - 1+ ;macro
: duo-place ( duo entry -- duo )
  {: duo entry :}  entry @ entry cell+ @ duo duo-seek drop
  entry duo duo-named swap ! duo ;
\ Room for n entries in all.
: duo-hold ( n duo -- outcome )
  dup duo-entries {: duo entries :}  entries slab-live? 0= if
    duo /duo-entry entries slab-open drop then  entries slab-reserve ;
lf-lib set-current
: duo-count ( duo -- n ) duo-entries slab-count ;
lf-lib-private set-current
macro: duo-slots ( duo -- n ) duo-mask @ 1+ ;macro
\ The entries put into an index of free slots; the room they leave.
: duo-fill ( duo -- )
  dup duo-slots 2/ over duo-count - over duo-room !
  dup duo-entries ['] duo-place swap slab-each drop ;
\ index: 2^log2 free slots, the table's from now on; the entries put into it.
: duo-reindex ( index log2 duo -- )
  {: index log2 duo :}  duo duo-index heap-release  index duo duo-index !
  1 log2 lshift 1- duo duo-mask !  cell-bits log2 - duo duo-shift !  duo duo-fill ;
: duo-next-log2 ( duo -- log2 )
  dup duo-index @ if cell-bits 1+ swap duo-shift @ - else drop duo-first-log2 then ;
: duo-grow ( duo -- outcome )
  {: duo :}  duo duo-next-log2 {: log2 :}
  1 log2 1- lshift duo duo-hold dup ok? 0= if exit then drop
  1 log2 lshift cells allocate0 if drop outcome-full exit then
  log2 duo duo-reindex outcome-ok ;
macro: duo-ready ( duo -- outcome )
  dup duo-room @ if drop outcome-ok else duo-grow then ;macro
\ The cells of a wider value after its first.
macro: duo-rest0 ( entry duo -- )
  duo-more @ ?dup if swap duo-value cell+ swap cells erase else drop then ;macro
\ A new entry, its value 0, in a free slot: there is room.
: duo-new ( slot k1 k2 duo -- a-addr )
  {: slot k1 k2 duo :}  duo duo-entries slab-top {: entry :}
  1 duo duo-entries slab-commit  -1 duo duo-room +!
  k1 entry !  k2 entry cell+ !  0 entry duo-value !  entry duo duo-rest0
  entry duo duo-named slot !  entry duo-value ;

lf-lib set-current
: duo-find ( k1 k2 duo -- a-addr | 0 )
  dup duo-index @ if duo-seek and else drop 2drop 0 then ;
: duo@ ( k1 k2 duo -- x true | false ) duo-find dup if @ true then ;
: duo-claim ( k1 k2 duo -- a-addr outcome )
  {: k1 k2 duo :}  0 duo duo-ready dup ok? 0= if exit then 2drop
  k1 k2 duo duo-seek 0= if k1 k2 duo duo-new then outcome-ok ;
: duo-met? ( k1 k2 duo -- flag outcome )
  {: k1 k2 duo :}  false duo duo-ready dup ok? 0= if exit then 2drop
  k1 k2 duo duo-seek if drop true else k1 k2 duo duo-new drop false then outcome-ok ;
: duo-each ( i*x xt duo -- j*x )
  duo-entries {: xt entries :}
  entries slab-count 0 ?do i entries slab-at duo-value xt execute loop ;
: duo-free ( duo -- )
  dup duo-entries slab-base 0= if drop exit then   \ it holds no memory
  dup duo-index heap-release  dup duo-entries slab-free
  dup duo-more @ over /duo erase swap duo-more ! ;
: duo-more! ( n duo -- )
  2dup duo-more @ = if 2drop exit then  dup duo-free duo-more ! ;
lf-lib-private set-current
\ Every slot free, then the entries that are left put in again.
: duo-refill ( duo -- ) dup duo-index @ over duo-slots cells erase duo-fill ;
lf-lib set-current
: duo-cut ( n duo -- )
  {: n duo :}  n duo duo-count < 0= if exit then
  n duo duo-entries slab-cut  duo duo-refill ;
: duo-empty ( duo -- )
  dup duo-slots duo-small > if duo-free else 0 swap duo-cut then ;
module-close
base !
