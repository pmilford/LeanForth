\ Which parts of module files an earlier run found good (ADR 0039): tables of rows. On the
\ trust boundary: the objects of a part with a row are not looked at in a run that goes by
\ the list, and a wrong row is found by nothing that follows. Used by kept-store.fs, which
\ keeps such a table in the file of the kept proofs, and by cli/parts-known.fs, which
\ alone asks and fills one.
\
\ A row says: a part of a module, read over the parts before it, was walked to its end by
\ this very LeanForth on that day, and nothing in it was wrong. Its key is the SHA-256 of
\ the SHA-256s of these parts, the first one's first, its own last. With it are the cells
\ of the part at which its big numbers begin, the lowest first, as these are changed when
\ a part is read (rt/region.fs).
\
\ Words (lf-bridge); a table is a record of /good bytes, all 0 at first:
\   good-put ( key day a-addr n good -- )  the row of that key: that day, and the n
\       numbers at a-addr, 32 bits each (u32-le@). One that is there gets the
\       day alone: over the same bytes the numbers are the same (cli/
\       parts-known.fs sees to it)
\   good-row ( key good -- row | 0 )  valid until the next good-put
\   row-found ( row -- day ), row-numbers ( row good -- a-addr n )
\   good-each ( i*x xt good -- j*x )  xt ( i*x row -- j*x ) on each, the oldest put first
\   good#, good-numbers# ( good -- n )  how many rows, and numbers in all
\   good-rows, good-cells ( good -- slab )  the two parts of a table as they are kept in a
\       file: /good-row bytes for each row, and the numbers of all, one after the other.
\       Filled from a file, it is to be asked for good-taken ( good -- flag )  false: no
\       such table. Of what a row says only the form can be seen: as many numbers as the
\       rows say, and those of each ascending
\   good-free ( good -- )
\
\ Example (cli/parts-known.fs):
\   key today numbers 2 mine good-put   key mine good-row row-found .
\
\ State: the caller's tables.

base @ decimal
require ../lib/bounds.fs
require ../lib/memo.fs
require ../lib/sha256.fs
require ../lib/slab.fs
require ../lib/u32.fs
require ./kept.fs    \ sha-digest-bytes, digest-cells, ?room, units-anew

bridge-open
lf-bridge set-current
begin-structure /good
  /slab +field good-rows
  /slab +field good-cells
  /memo +field good-index   \ the first two cells of a key -> its row, its first number
end-structure
begin-structure /good-row
  sha-digest-bytes +field good-key
  1 u32s +field good-day
  1 u32s +field good-count
end-structure
: good-free ( good -- )
  dup good-rows slab-free  dup good-cells slab-free  good-index memo-free ;
: good# ( good -- n ) good-rows slab-count ;
: good-numbers# ( good -- n ) good-cells slab-count ;
: row-found ( row -- day ) good-day u32-le@ ;
lf-bridge-private set-current
: row-count ( row -- n ) good-count u32-le@ ;
: good-at ( k good -- row ) good-rows slab-at ;
: index-entry ( key good -- a-addr | 0 ) >r digest-cells r> good-index memo-at ;
: index-put ( k first key good -- )
  >r digest-cells r> good-index memo-claim ?room 2! ;
lf-bridge set-current
\ The rows made ready: units of their size, and an index.
: good-open ( good -- )
  dup good-rows slab-live? if drop exit then
  /good-row over good-rows units-anew  1 u32s over good-cells units-anew
  2 2 rot good-index memo-init ?room ;
: good-row ( key good -- row | 0 )
  {: key good :}  key good index-entry dup 0= if exit then
  cell+ @ good good-at  key over good-key sha-digest= 0= if drop 0 then ;
: row-numbers ( row good -- a-addr n )
  {: row good :}  row row-count dup 0= if 0 swap exit then
  row good-key good index-entry @ good good-cells slab-at swap ;
lf-bridge-private set-current
: row-filled ( day n row -- ) tuck good-count u32-le!  good-day u32-le! ;
: row-new ( key day n good -- )
  {: key day n good :}
  good good# good good-cells slab-count key good index-put
  good good-rows slab-claim-one ?room {: row :}
  key row good-key sha-digest-bytes move  day n row row-filled ;
lf-bridge set-current
: good-put ( key day a-addr n good -- )
  {: key day a n good :}  good good-open
  key good good-row ?dup if day swap good-day u32-le! exit then
  key day n good row-new  a n good good-cells slab-append ?room ;
: good-each ( i*x xt good -- j*x ) good-rows slab-each ;

\ ---- One from a file.
lf-bridge-private set-current
: rises? ( a-addr -- flag ) dup u32-le@ swap 1 u32s + u32-le@ u< ;
: ascending? ( a-addr n -- flag )   \ n > 1
  1- u32s bounds true -rot ?do i rises? and 1 u32s +loop ;
: all-ascend? ( a-addr n -- flag ) dup 2 < if 2drop true else ascending? then ;
: numbers-from ( first n good -- a-addr n )
  over 0= if drop nip 0 swap exit then  good-cells rot swap slab-at swap ;
\ False: its key is there already, for which one row's numbers would be taken for the
\ other's.
: row-indexed ( k first row good -- flag )
  {: k first row good :}  row good-key good index-entry if false exit then
  k first row good-key good index-put  true ;
\ The k-th row's numbers begin at first: they are there and ascend.
: row-taken? ( first k good -- first' flag )
  {: first k good :}  k good good-at dup row-count {: row n :}
  first n +  dup good good-cells slab-count u> if false exit then
  k first row good row-indexed 0= if false exit then
  first n good numbers-from all-ascend? ;
lf-bridge set-current
: good-taken ( good -- flag )
  {: good :}  2 2 good good-index memo-init ?room
  0 good good# 0 ?do i good row-taken? 0= if drop false unloop exit then loop
  good good-cells slab-count = ;
bridge-close
base !
