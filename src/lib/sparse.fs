\ Sparse arrays of 32-bit numbers: u32 values by an index from 0 on, most of them 0. A
\ general tool with no Lean knowledge; untrusted.
\
\ When to take it, and not a table of lib/duo.fs or lib/memo.fs: the keys are numbers of
\ one range that starts at 0, a read must cost next to nothing, and only few keys have a
\ value. A plain array would take 4 bytes for every index.
\
\ The method. Sixteen indexes make a page. The pages that hold a value lie in one slab, in
\ the order they came; another slab gives for every page the number of its first element
\ there. Page 0 is all zeros and never written: every page without a value is that one, so
\ a read has no case for it. The memory is a quarter of a byte an index up to the highest
\ one given room, and 64 bytes for each page with room (up to twice that while a slab
\ grows). Limit: 2^28 pages, 16 GB of them, as an element's number has 32 bits; this is
\ not checked.
\
\ Interface: /sparse sparse-open sparse-free sparse@ sparse-room sparse!
\   sparse-index-part sparse-pages-part
\   sparse-open ( sparse -- outcome )  an empty array; full: the heap refused, and the
\       array is as if never opened (sparse-room then gives invalid)
\   sparse-free ( sparse -- )  its memory given back; every read gives 0 then
\   sparse@ ( i sparse -- u )  0 for an index that was given no value, a negative one too
\   sparse-room ( i sparse -- outcome )  room for a value at i >= 0; no value changed
\   sparse! ( u i sparse -- )  unchecked: sparse-room gave ok for i since sparse-open
\   sparse-index-part sparse-pages-part ( sparse -- addr n )  where its two slabs begin,
\       and their units: for a reader in place, who watches that neither moves or grows
\ The record is all zero bytes before sparse-open. A copy of it reads the same array, as
\ long as the first owner neither gives room nor frees it.
\
\ Example:
\   create s /sparse allot  s /sparse erase  s sparse-open drop
\   100000 s sparse-room drop  7 100000 s sparse!
\   100000 s sparse@ . 99999 s sparse@ . 5000000 s sparse@ .
\   s sparse-pages-part nip .
\   s sparse-free
\   \ prints: 7 0 0 32
\
\ State: the caller's record. One array is one task's while it changes; any number of
\ tasks may read it. Helpers are private in lf-lib-private.

base @ decimal
require ./portability.fs
require ./macro.fs
require ./outcome.fs
require ./u32.fs
require ./slab.fs
require ./module.fs

lf-lib-private module-open
lf-lib set-current
begin-structure /sparse
lf-lib-private set-current
  /slab +field sparse-index    \ a page's first element in the other slab
  /slab +field sparse-pages    \ the elements, 16 a page
end-structure
16 constant sparse-page
macro: sparse-page-of ( i -- page ) 4 rshift ;macro
macro: sparse-in-page ( i -- k ) sparse-page 1- and ;macro
macro: sparse-elements ( sparse -- addr ) sparse-pages slab-base ;macro
macro: sparse-first ( i sparse -- a-addr )   \ where the first element of i's page is told
  sparse-index slab-base swap sparse-page-of u32s + ;macro
macro: sparse-at ( i sparse -- a-addr )   \ where i's value is; the index reaches i's page
  2dup sparse-first u32@ swap sparse-elements swap u32s +
  swap sparse-in-page u32s + ;macro
\ n more units, all zero.
: sparse-zeros ( n slab -- outcome )
  2dup slab-claim ok-then? if over slab-at -rot slab-unit * erase outcome-ok
  else nip nip then ;
lf-lib set-current
: sparse-index-part ( sparse -- addr n ) sparse-index slab-data ;
: sparse-pages-part ( sparse -- addr n ) sparse-pages slab-data ;
: sparse-free ( sparse -- ) dup sparse-index slab-free sparse-pages slab-free ;
: sparse-open ( sparse -- outcome )
  1 u32s over sparse-index slab-open drop  1 u32s over sparse-pages slab-open drop
  sparse-page over sparse-pages sparse-zeros  dup ok? if nip else swap sparse-free then ;
: sparse@ ( i sparse -- u )
  over sparse-page-of over sparse-index slab-count u< 0= if 2drop 0 exit then
  sparse-at u32@ ;
lf-lib-private set-current
: sparse-reach ( i sparse -- outcome )   \ the index as far as i's page
  sparse-index tuck slab-count swap sparse-page-of 1+ swap - 0 max swap sparse-zeros ;
: sparse-paged ( i sparse -- outcome )   \ a page of its own for i
  dup sparse-pages slab-count {: i sparse first :}
  sparse-page sparse sparse-pages sparse-zeros
  dup ok? if first i sparse sparse-first u32! then ;
lf-lib set-current
: sparse-room ( i sparse -- outcome )
  2dup sparse-reach dup ok? 0= if nip nip exit then drop
  2dup sparse-first u32@ if 2drop outcome-ok else sparse-paged then ;
: sparse! ( u i sparse -- ) sparse-at u32! ;
module-close
base !
