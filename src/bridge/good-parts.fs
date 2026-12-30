\ Which parts of module files an earlier run found good (ADR 0039): tables of rows. On the
\ trust boundary: the objects of a part with a row are not looked at in a run that goes by
\ the list, and a wrong row is found by nothing that follows. Used by kept-store.fs, which
\ keeps such a table in the file of the kept proofs, and by cli/kept-run.fs, which alone
\ asks and fills one.
\
\ A row says: a part of a module, read over the parts before it, was walked to its end by
\ this very LeanForth on that day, and nothing in it was wrong. Its key is the SHA-256 of
\ the SHA-256s of these parts, the first one's first, its own last. With it are the cells
\ of the part at which its big numbers begin, the lowest first, as these are changed when
\ a part is read (rt/region.fs).
\
\ Words (lf-bridge); a table is a record of /good bytes, all 0 at first:
\   good-put ( key day a-addr n good -- )  the row of that key: that day, and the n numbers
\       at a-addr, 32 bits each (u32-le@). One that is there gets the day alone: over the
\       same bytes the numbers are the same (cli/kept-run.fs compares them)
\   good-row ( key good -- row | 0 )  valid until the next good-put
\   row-found ( row -- day ), row-numbers ( row good -- a-addr n )
\   good-each ( i*x xt good -- j*x )  xt ( i*x row -- j*x ) on each, the oldest put first
\   good# ( good -- n )
\   good-rows, good-cells ( good -- slab )  the two parts of a table as they are kept in a
\       file: /good-row bytes for each row, and the numbers of all, one after the other.
\       Filled from a file, it is to be asked for good-taken ( good -- flag )  false: no
\       such table. Of what a row says only the form can be seen: as many numbers as the
\       rows say, and those of each ascending
\   good-free ( good -- )
\
\ Example (cli/kept-run.fs):
\   key today numbers 2 mine good-put   key mine good-row row-found .
\
\ State: the caller's tables, and one context record for a key, gp.

base @ decimal
require ../lib/bounds.fs
require ../lib/memo.fs
require ../lib/sha256.fs
require ../lib/slab.fs
require ../lib/u32.fs
require ./kept.fs    \ sha-digest-bytes, ?room, units-anew

bridge-open
lf-bridge set-current
begin-structure /good
  /slab +field good-rows
  /slab +field good-cells
  /memo +field good-index   \ the first two cells of a key -> its row, its first number
end-structure
begin-structure /good-row
  sha-digest-bytes +field good-key
  4 +field good-day
  4 +field good-count
end-structure
lf-bridge-private set-current
begin-structure /gp
  2 cells +field gp-key
end-structure
/gp context-record: gp
' noop context-teardown
: gp-cells ( key -- x1 x2 ) gp gp-key 2 cells move  gp gp-key 2@ ;
lf-bridge set-current
: good-free ( good -- )
  dup good-rows slab-free  dup good-cells slab-free  good-index memo-free ;
: good# ( good -- n ) good-rows dup slab-live? if slab-count else drop 0 then ;
: row-found ( row -- day ) good-day u32-le@ ;
lf-bridge-private set-current
: row-count ( row -- n ) good-count u32-le@ ;
: good-at ( k good -- row ) good-rows slab-at ;
: index-entry ( key good -- a-addr | 0 ) >r gp-cells r> good-index memo-at ;
: index-put ( k first key good -- )
  >r gp-cells r> good-index memo-claim ?room 2! ;
lf-bridge set-current
\ The rows made ready: units of their size, and an index.
: good-open ( good -- )
  dup good-rows slab-live? if drop exit then
  /good-row over good-rows units-anew  4 over good-cells units-anew
  2 2 rot good-index memo-init ?room ;
lf-bridge-private set-current
: same-row? ( key row -- flag ) good-key sha-digest-bytes tuck compare 0= ;
lf-bridge set-current
: good-row ( key good -- row | 0 )
  {: key good :}  key good index-entry dup 0= if exit then
  cell+ @ good good-at  key over same-row? 0= if drop 0 then ;
: row-numbers ( row good -- a-addr n )
  {: row good :}  row row-count dup 0= if 0 swap exit then
  row good-key good index-entry @ good good-cells slab-at swap ;
lf-bridge-private set-current
: row-new ( key day n good -- )
  {: key day n good :}
  good good# good good-cells slab-count key good index-put
  good good-rows slab-claim-one ?room {: row :}
  key row good-key sha-digest-bytes move  day row good-day u32-le!
  n row good-count u32-le! ;
lf-bridge set-current
: good-put ( key day a-addr n good -- )
  {: key day a n good :}  good good-open
  key good good-row ?dup if day swap good-day u32-le! exit then
  key day n good row-new  a n good good-cells slab-append ?room ;
: good-each ( i*x xt good -- j*x )
  {: xt good :}  good good# 0 ?do i good good-at xt execute loop ;

\ ---- One from a file.
lf-bridge-private set-current
: ascending? ( a-addr n -- flag )
  true -rot  1 ?do ( flag a )
    dup u32-le@ over 4 + u32-le@ u< rot and swap 4 + loop drop ;
: all-ascend? ( a-addr n -- flag ) dup 2 < if 2drop true else ascending? then ;
: numbers-from ( first n good -- a-addr n )
  over 0= if drop nip 0 swap exit then  good-cells rot swap slab-at swap ;
\ The k-th row's numbers begin at first: they are there and ascend.
: row-taken? ( first k good -- first' flag )
  {: first k good :}  k good good-at dup row-count {: row n :}
  first n +  dup good good-cells slab-count u> if false exit then
  k first row good-key good index-put
  first n good numbers-from all-ascend? ;
lf-bridge set-current
: good-taken ( good -- flag )
  {: good :}  2 2 good good-index memo-init ?room
  0 good good# 0 ?do i good row-taken? 0= if drop false unloop exit then loop
  good good-cells slab-count = ;
bridge-close
base !
