\ Which proofs of the imports an earlier run checked (ADR 0029). A row says of one theorem
\ of one module: this LeanForth's kernel accepted this theorem, and all that it rests on
\ lies in these bytes, the module's and those of all that it imports; of axioms it uses at
\ most these. A theorem with a row may be given to the kernel by its statement alone. On
\ the trust boundary: a row too many is found by nothing after this.
\
\ A module's key is the SHA-256 of its name, the SHA-256 of each of its parts and the keys
\ of the modules it imports, in order. A row is a place under a key, the constant's number
\ in the module, so it stands for the very object that is there. Which rows an earlier run
\ left is told by the caller (kept-store.fs reads them from a file).
\
\ What becomes a row: a theorem of the imports that the session accepted and that is
\ closed in a module. Closed in M is a slot when all that its check used or looked up is,
\ that very object or an equal theorem, in M or in a module that M imports, directly or
\ not, and is closed there; an inductive block as one. A theorem given by its statement is
\ closed where it has its row. So what lies below a row never comes from a module that its
\ key does not hold.
\
\ Words (lf-bridge), over module-view.fs's index of all modules of a run:
\   kept-keys ( sums -- flag )  the keys made from the sums of the modules' files, told
\       to file-sums.fs in the order they were read; no rows yet. False: the sums are not
\       those files'. (Files read after them have none: a module of such a file gets no
\       key.)
\   kept-key ( m -- digest | 0 ), module-rows# ( m -- n )  a module's key, 0 when it can
\       be in no view; how many rows it can have
\   kept-row@ ( k m -- row ), row-put ( k m row -- flag )  the row of its k-th constant,
\       0: none; false: no such constant, or no row
\   row-day ( row -- day ), row-axioms ( row -- bits )  the day it was checked, since
\       1970-01-01, and axiom-allowlist.fs's bits
\   kept-on ( -- ), kept-off ( c-addr u -- )  the rows may be used; not, and why
\   kept-on? ( -- flag ), kept-why ( -- c-addr u ), kept-any? ( -- flag )  there is a row
\   kept-row ( cinfo -- row )  that of this very object in the view, or 0
\   slot-row ( d -- row )  the row that an answer over slot d, a theorem given by its
\       statement, rests on: that of the object it was made from, or, when the view does
\       not have that one (a library's slot, made for another file), of the equal theorem
\       that it has. 0, none: then nobody here knows what its proof uses, nor when it was
\       checked, and the caller must refuse, never take it for "no axioms"
\   kept-proof? ( cinfo -- flag )  ks-stated!'s hook: a theorem with a row, and not among
\       those whose proof is wanted
\   kept-whole ( place -- )  the proof of the theorem at that place (unboxed) is wanted,
\       and those of all theorems that it rests on; kept-whole# ( -- n )  how many
\   kept-doubles? ( -- flag )  of each theorem of which the view has two proofs that
\       differ each has a row
\   kept-day! ( day -- )  the day that new rows say
\   rows-checked ( -- )  after a check, its session open and the view of that check in
\       use: its new rows, noted beside those noted before; a THROW (unreadable) when
\       what the kernel holds cannot be read; rows-none ( -- )  none noted
\   rows-told ( slab -- )  they, and the theorems whose proof the kernel asked for
\       (ks-asked-names), at the end of a slab of bytes: a copy's message to its process
\   rows-heard ( c-addr u -- c-addr' u' true | false )  such a text's rows put, the rest
\       of the text returned; asked-places ( -- a-addr n ) the places of the theorems
\       asked for, asked-any? ( -- flag ) also true when they are not all known. False:
\       malformed
\   rows-taken ( -- )  the rows that rows-checked noted here, put
\   rows-kept-here ( -- )  both, for a process that goes on: what it checked itself so far
\       has its rows, none is noted any more, and rows are used from now on
\   kept-gone ( -- )
\
\ Example (cli/elab-all.fs, the process of the library; then a copy after its check):
\   ... mp-index-all  sums kept-keys if (rows from the store) kept-on then
\   today kept-day!  ... rows-checked  message rows-told
\
\ State: one context record, kp, beside those of module-view.fs and session.fs.

base @ decimal
require ../lib/bits.fs
require ../lib/decimal.fs
require ../lib/file-sums.fs
require ../lib/slab.fs
require ../lib/span-sha256.fs
require ../lib/u32.fs
require ./compare.fs
require ./module-view.fs
require ./read-back.fs    \ unreadable
require ./session.fs
require ./settled.fs    \ slot-lean-name

bridge-open
lf-bridge-private set-current
begin-structure /kept-module
  sha-digest-bytes +field km-key
  field: km-keyed           \ true: it has a key
  field: km-rows            \ the number of its first row
end-structure
\ Where a slot is closed: modules in kp-homes, all of one block noted at its first slot;
\ and the axioms that it uses.
begin-structure /closed
  field: closed-from   field: closed-count   field: closed-axioms
end-structure
begin-structure /kp
  /slab +field kp-modules
  /slab +field kp-rows      \ 32 bits each
  /slab +field kp-text      \ what a key is made of
  field: kp-on              \ true: rows may be used
  2 cells +field kp-why     \ why not
  /memo +field kp-whole     \ the names of the theorems whose proofs are wanted
  /slab +field kp-reach     \ by module: a set of the modules it reaches
  /slab +field kp-closed    \ by slot: /closed
  /slab +field kp-homes     \ module numbers
  /slab +field kp-new       \ pairs of a place, unboxed, and its new row
  /slab +field kp-asked     \ places, unboxed
  field: kp-asked-more      \ true: there are others
  field: kp-day
  field: kp-cell            \ one read from a text
  2 cells +field kp-digest  \ digest-cells'
end-structure
/kp context-record: kp
lf-bridge set-current
: kept-gone ( -- )
  kp kp-modules slab-free  kp kp-rows slab-free  kp kp-text slab-free
  kp kp-whole nmap-free  kp kp-reach slab-free  kp kp-closed slab-free
  kp kp-homes slab-free  kp kp-new slab-free  kp kp-asked slab-free  kp /kp erase ;
' kept-gone context-teardown

\ ---- A row: the day, 128, and three bits of axioms.
4 chars constant /row
128 constant row-checked
: row-day ( row -- day ) 8 rshift ;
: row-axioms ( row -- bits ) lf-allowlist-bits and ;
lf-bridge-private set-current
: row-of-day ( bits day -- row ) 8 lshift or row-checked or ;
\ (Day 0 is that of a system without a clock, no day of a check.)
: row-good? ( row -- flag )
  dup 255 and row-axioms row-checked or over 255 and =
  over row-day 0<> and  swap u32-mask u> 0= and ;
: kept-module ( m -- a-addr ) kp kp-modules slab-at ;
lf-bridge set-current
: module-rows# ( m -- n ) md@ dup data? if md-names array-size else drop 0 then ;
: kept-key ( m -- digest | 0 )
  kept-module dup km-keyed @ if km-key else drop 0 then ;
lf-bridge-private set-current
: row-at ( k m -- addr ) kept-module km-rows @ + kp kp-rows slab-at ;
lf-bridge set-current
: kept-row@ ( k m -- row ) row-at u32@ ;
: row-put ( k m row -- flag )
  {: k m row :}  m mp-modules u< 0= if false exit then
  k m module-rows# u<  row row-good? and  m kept-key 0<> and
  dup if row k m row-at u32! then ;
\ The first two cells of a digest, which find it in a table.
: digest-cells ( digest -- x1 x2 ) kp kp-digest 2 cells move  kp kp-digest 2@ ;
lf-bridge-private set-current
: place-row ( place -- row ) place-parts kept-row@ ;

\ ---- The keys.
: key+ ( c-addr u -- ) kp kp-text slab-append ?room ;
: part-sums+ ( sums m -- sums )
  md@ mp-files-of  dup u>decimal key+ s\" \n" key+
  bounds ?do i over sum@ sha-digest-bytes key+ loop ;
: import-key+ ( flag import -- flag' )
  over 0= if drop exit then
  import-number dup 0< if 2drop false exit then
  kept-key ?dup if sha-digest-bytes key+ else drop false then ;
: imports+ ( m -- flag )
  true swap md@ md-imports dup array-shaped?
  if ['] import-key+ array-each else 2drop false then ;
: name-key+ ( m -- )
  mp-name@ s" " msg-new swap msg-name+ dup string-text key+ dec  s\" \n" key+ ;
\ (A module that can be in no view has none, nor one that imports such a one: a module's
\ number comes after those of its imports.)
: summed? ( sums m -- sums flag )   \ each of its files has a sum
  md@ mp-files-of + over sums# > 0= ;
: module-keyed ( sums m -- sums )
  {: m :}  kp kp-text slab-clear  m fit @ 0= if exit then  m summed? 0= if exit then
  m name-key+  m part-sums+  m imports+ if
    kp kp-text slab-data m kept-module km-key span-sha256
    true m kept-module km-keyed ! then ;
\ The k-th sum is of the k-th file that the index was read from.
: sum-named? ( sums k -- sums flag )
  2dup swap sum-file rot file@ drop string-text compare 0= ;
: sums-named? ( sums -- flag )
  dup sums# mp-files# > if drop false exit then
  true swap dup sums# 0 ?do i sum-named? 0= if nip false swap leave then loop drop ;
: rows-placed ( -- )
  0 mp-modules 0 ?do dup i kept-module km-rows !  i module-rows# + loop
  /row kp kp-rows units-zeroed ;
lf-bridge set-current
: kept-keys ( sums -- flag )
  kept-gone  dup sums-named? 0= if drop false exit then
  mp-modules /kept-module kp kp-modules units-zeroed  rows-placed
  1 kp kp-text units-anew
  mp-modules 0 ?do i module-keyed loop drop  true ;

\ ---- Whether they are used.
: kept-on ( -- ) true kp kp-on !  s" " kp kp-why 2! ;
: kept-on? ( -- flag ) kp kp-on @ ;
: kept-off ( c-addr u -- ) false kp kp-on !  kp kp-why 2! ;
: kept-why ( -- c-addr u ) kp kp-why 2@ ;
: kept-any? ( -- flag )
  kp kp-rows slab-data 0 ?do dup i /row * + u32@ if drop true unloop exit then loop
  drop false ;
lf-bridge-private set-current
: row-seen ( cinfo row cinfo' place -- cinfo row' )
  {: c row c' p :}  c  row 0= c c' = and if p place-row else row then ;
: wanted? ( name -- flag ) kp kp-whole nmap-has? ;
lf-bridge set-current
: kept-row ( cinfo -- row ) dup info-name 0 swap ['] row-seen mp-seen-each nip ;
lf-bridge-private set-current
: row-beside ( cinfo -- row | 0 )   \ that of the equal theorem that the view has
  dup info-name mp-found  dup rot swap one-declared? if kept-row else drop 0 then ;
lf-bridge set-current
: slot-row ( d -- row | 0 )
  ks-owner dup 0= if exit then  dup kept-row ?dup if nip else row-beside then ;
: kept-proof? ( cinfo -- flag )
  kept-on? 0= if drop false exit then
  dup thm? over info-name wanted? 0= and if kept-row 0<> else drop false then ;

\ ---- The proofs wanted.
lf-bridge-private set-current
: want-proof ( cinfo -- )
  dup thm? if 1 swap info-name kp kp-whole nmap-number! else drop then ;
: wanted-below ( cinfo -- true ) dup cl-hold dup want-proof gone-below true ;
lf-bridge set-current
: kept-whole ( place -- )
  ['] mp-find ['] none-pass ['] cl-at-once cl-start  ['] wanted-below cl-had!
  box placed dup want-proof  cinfo-val kind-thm val-value cl-deps  mp-closure ;
: kept-whole# ( -- n ) kp kp-whole memo-count ;

\ ---- Theorems of two proofs.
lf-bridge-private set-current
: place-lacks ( flag cinfo place -- flag' ) nip place-row 0= or ;
: lacks-row ( name -- name | 0 )
  dup seen-twice 0= if drop 0 exit then
  false over ['] place-lacks mp-seen-each 0= if drop 0 then ;
lf-bridge set-current
: kept-doubles? ( -- flag ) vw vw-proofs @ ['] lacks-row array-first 0= ;

\ ---- What a module reaches: itself and all that it imports.
lf-bridge-private set-current
: reach-of ( m -- a-addr ) mp-modules bits>cells * kp kp-reach slab-at ;
: import-reached ( m import -- m )
  import-number dup 0< if drop else reach-of over reach-of mp-modules bits-join then ;
: module-reached ( m -- )
  dup fit @ 0= if drop exit then  dup dup reach-of bit-on
  dup md@ md-imports dup array-shaped? if ['] import-reached array-each else drop then
  drop ;
: reach-made ( -- )
  kp kp-reach slab-live? if exit then
  mp-modules dup bits>cells * 1 max kp kp-reach cells-zeroed
  mp-modules 0 ?do i module-reached loop ;
: reaches? ( m m' -- flag ) swap reach-of bit@ ;

\ ---- Closed. The slots of a check come after those that they use; those of a block are
\ together. What is not closed anywhere has no home.
: closed-at ( d -- a-addr ) lf-env-first-of kp kp-closed slab-at ;
: home@ ( k -- m ) kp kp-homes slab-at @ ;
: closed-under? ( m d -- flag )   \ in m or in what it imports
  closed-at dup closed-from @ swap closed-count @ bounds
  ?do dup i home@ reaches? if drop true unloop exit then loop drop false ;
\ The constant of slot d; of a block's by its name.
: slot-object ( d -- cinfo | 0 )
  dup ks-owner ?dup if nip exit then  slot-lean-name dup ks-library-of swap dec ;
: there-one ( m cinfo flag cinfo' place -- m cinfo flag' )
  {: m c flag c' p :}  m c
  flag if true exit then  p place-module m = if c' c one-declared? else false then ;
: same-there? ( m d -- flag )   \ module m has its constant
  slot-object dup 0= if nip exit then
  dup info-name >r false r> ['] there-one mp-seen-each nip nip ;
: use-asked ( first m flag d -- first m flag' )
  {: first m flag d :}  first m
  d lf-env-first-of first = if flag exit then  flag if m d closed-under? else false then ;
: member-asked ( first m flag d -- first m flag' )
  {: d :}  d ks-accepted? and  if dup d same-there? else false then
  d ['] use-asked ks-deps  d ['] use-asked ks-looked ;
: closed-in? ( first m -- flag )
  over true swap ['] member-asked ks-block-each nip nip ;
\ (One given by its statement: where it has its row. Without one its axioms are not known,
\ and what rests on it gets none.)
: home-of-one? ( first place -- flag )
  over ks-stated? if nip place-row 0<> else place-module closed-in? then ;
: other-axiom ( -- bits ) lf-axiom-unlisted ;
: axioms+ ( bits d -- bits' ) closed-at closed-axioms @ or ;
\ (A slot that the view refuses has axioms that nobody knows, and so has what uses it.)
: read-axioms ( d -- bits ) lf-env-axioms ok? 0= if drop other-axiom then ;
: slot-axioms ( bits d -- bits' )
  dup ks-stated? if slot-row ?dup if row-axioms else other-axiom then or exit then
  dup lf-env-accepted nip ok? 0= if drop other-axiom or exit then
  dup lf-axd-axiom? if read-axioms or exit then
  ['] axioms+ ks-deps ;
: noted-new ( first place -- )
  {: first p :}  p place-row if exit then
  first closed-at closed-axioms @ dup row-axioms over <> if drop exit then
  kp kp-day @ row-of-day  p unbox swap kp kp-new slab-2push ?room ;
: new-row? ( first -- flag )
  dup ks-stated? if drop false exit then
  ks-owner ?dup if thm? else false then ;
: homed-at ( first place -- )
  {: first p :}  p place-module kept-key 0= if exit then
  first p home-of-one? 0= if exit then
  p place-module kp kp-homes slab-push ?room  1 first closed-at closed-count +!
  first new-row? if first p noted-new then ;
: home-asked ( first cinfo cinfo' place -- first cinfo )
  {: first c c' p :}  first c  c' c one-declared? if first p homed-at then ;
: step-closed ( first -- )
  dup 0 swap ['] slot-axioms ks-block-each over closed-at closed-axioms !
  kp kp-homes slab-count over closed-at closed-from !
  dup slot-object dup 0= if 2drop exit then
  dup info-name ['] home-asked mp-seen-each 2drop ;
: slot-closed ( d -- )
  dup ks-library? over lf-env-first-of 2 pick = and if step-closed else drop then ;
: pairs-none ( slab -- ) 2 cells swap units-anew ;
lf-bridge set-current
: rows-none ( -- ) kp kp-new pairs-none ;
: kept-day! ( day -- ) kp kp-day ! ;
\ (No session, a broken one or one that took an import unchecked makes no row.)
: rows-possible? ( -- flag )
  kss-open? ks-broken? 0= and ks-assumed# 0= and kp kp-modules slab-live? and ;
: rows-checked ( -- )
  kp kp-new slab-live? 0= if rows-none then  rows-possible? 0= if exit then
  lf-env-view ok? 0= if unreadable throw then
  reach-made  0 kp kp-homes cells-zeroed
  lf-input-count /closed kp kp-closed units-zeroed  ['] slot-closed ks-slots-each ;
lf-bridge-private set-current
: new-put ( pair -- ) 2@ swap box place-parts rot row-put drop ;
lf-bridge set-current
: rows-taken ( -- ) ['] new-put kp kp-new slab-each ;
: ?kept-on ( -- ) kept-on? 0= if kept-any? if kept-on then then ;
: rows-kept-here ( -- )
  ['] rows-checked catches? 0= if rows-taken then  rows-none  ?kept-on ;

\ ---- A copy's word to the process that made it: two counts, the rows, the places.
lf-bridge-private set-current
: cell+put ( slab x -- slab )
  kp kp-cell !  kp kp-cell 1 cells 2 pick slab-append ?room ;
: pair+put ( slab pair -- slab ) 2@ >r cell+put r> cell+put ;
: place-asked ( cinfo place -- ) nip unbox kp kp-asked slab-push ?room ;
: name-asked ( name -- )
  [: ( cinfo place -- ) dup place-row if place-asked else 2drop then ;] mp-seen-each ;
: asked-none ( -- ) 0 kp kp-asked cells-zeroed  false kp kp-asked-more ! ;
: asked-noted-here ( -- )
  asked-none  ks-asked-names kp kp-asked-more !
  dup scalar? if drop else ['] name-asked array-each then ;
: asked# ( -- n ) kp kp-asked slab-count ;
lf-bridge set-current
: asked-places ( -- a-addr n ) kp kp-asked slab-data ;
: asked-any? ( -- flag ) asked# 0<> kp kp-asked-more @ or ;
: asked-all? ( -- flag ) kp kp-asked-more @ 0= ;
: rows-told ( slab -- )
  asked-noted-here  kp kp-new slab-count cell+put  asked# cell+put
  kp kp-asked-more @ cell+put
  ['] pair+put kp kp-new slab-each  [: @ cell+put ;] kp kp-asked slab-each  drop ;
lf-bridge-private set-current
\ (A text need not begin where a cell can.)
: cell-taken ( c-addr u -- c-addr' u' x )
  over kp kp-cell 1 cells move  1 cells /string  kp kp-cell @ ;
: row-taken ( c-addr u flag -- c-addr' u' flag' )
  >r cell-taken >r cell-taken r> box place-parts rot row-put r> and ;
: rows-in ( c-addr u n -- c-addr' u' flag )
  true swap 0 ?do row-taken loop ;
: places-in ( c-addr u n -- c-addr' u' )
  0 ?do cell-taken kp kp-asked slab-push ?room loop ;
: counted-text? ( u rows asked -- flag )   \ the text has as many cells as it says
  {: u n m :}  u n u<  u m u< or if false exit then  n 2* m + cells u u> 0= ;
lf-bridge set-current
: rows-heard ( c-addr u -- c-addr' u' true | false )
  asked-none  dup 3 cells u< if 2drop false exit then
  cell-taken >r cell-taken >r cell-taken kp kp-asked-more !  r> r> {: asked rows :}
  dup rows asked counted-text? 0= if 2drop false exit then
  rows rows-in 0= if 2drop false exit then  asked places-in true ;
bridge-close
base !
