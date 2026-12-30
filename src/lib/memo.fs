\ Keyed memo tables: a map from keys of a fixed number of cells to values
\ of a fixed number of cells, for remembering results (a pass's result per
\ node and offset, a cache of types, an index's ordinal). A general tool
\ with no Lean knowledge; untrusted. Written for the checker's three
\ hand-written memos (src/kernel/caches.fs, replace-memo.fs and
\ src/import/ndjson.fs's index maps; library audit 2026-11-13, action 2).
\
\ The method. A memo's entries, each its key's cells then its value's,
\ live in a slab (slab.fs) and are found through an open-addressing hash
\ table (htab.fs) whose hooks hash and compare the key cells: every key
\ cell is mixed in whole (hash32.fs's hash-cell), so keys that differ only
\ in their high bits spread too (as far as hash-folded says). A key of
\ one or two cells given on the stack is hashed and compared there, without
\ a hook, by htab-find's loop written again (memo-seek). The table
\ doubles before it is 3/4 full and the slab doubles as it fills, so a
\ find or a put costs a few probes whatever the size; an entry takes its
\ key and value cells in the slab (up to twice that while it doubles) and
\ 1.3 to 2.7 slots of 4 bytes. A key is compared cell by cell, never as
\ bytes; a hash is only a hint. The table is the memo's first field, so
\ htab gives its hooks the memo's address: one read-only hooks record,
\ made when the file loads, serves every memo, and a memo record may move.
\
\ Genericity. The caller chooses the key's cells (at least one) and the
\ value's (none, for a set of keys); keys are given by address
\ (memo-find, memo-put) or, for keys of one or two cells, on the stack
\ (memo-at, memo-claim, memo@, memo-or-0, memo!; a memo of one key cell reads only
\ k1; a memo of more key cells finds nothing and refuses a put by them,
\ invalid). Two optional hooks fit callers that keep results which may go
\ stale or whose memory is metered: check ( a-addr -- flag ), given a
\ found entry's value cells, says whether the value still holds (else the
\ find is a miss; memo-put still finds the entry, to write over it); admit
\ ( memo -- flag ), asked before an entry is added, may refuse it (full).
\ Hooks may read the memo they serve (memo-count, say), never change it.
\
\ Outcomes (lib/outcome.fs): memo-init ok, invalid for a key of no cells
\ or a negative or too large shape (nothing made), full when the heap
\ refuses the table (the memo is then not live).
\ memo-put makes the table ready (it may double), then finds the key,
\ then asks admit and grows the entries for a new one: ok; full when the
\ table (so even for a key present) or the entries cannot grow or admit
\ refuses, nothing changed; invalid for a memo that is not live. A memo
\ that is not live (never made, refused by the heap, freed) finds nothing
\ and holds nothing.
\ Addresses of value cells are valid until the next memo-put, memo-claim
\ or memo! on the memo (the entries' block may move), or memo-cut,
\ memo-clear or memo-empty.
\
\ Emptying. memo-clear takes every entry out and keeps the memory;
\ memo-empty does the same for a small table and makes one of more than
\ memo-small slots small again (its blocks given back), so that emptying
\ often costs little whatever an earlier use needed. memo-cut ( n memo )
\ takes out the entries from the n-th on, newest first (Knuth's
\ Algorithm R in the table), for a caller that forgets what one call
\ kept.
\
\ Example: squares by a key of two cells; a key of three cells by address.
\   create sq /memo allot   2 1 sq memo-init drop
\   49 7 0 sq memo! drop   7 0 sq memo@ . .     \ -1 49
\   8 0 sq memo@ .                              \ 0: no entry
\   create m3 /memo allot   3 2 m3 memo-init drop
\   create key 1 , 2 , 3 ,
\   key m3 memo-put drop  10 over !  20 swap cell+ !
\   key m3 memo-find @ .                        \ 10
\   sq memo-free  m3 memo-free                 \ prints: -1 49 0 10
\
\ Interface: /memo memo-init memo-free memo-live? memo-count memo-bytes
\ memo-find memo-put memo-at memo-claim memo@ memo-or-0 memo! memo-clear
\ memo-empty
\ memo-ready memo-once memo-cut memo-each memo-check! memo-admit! memo-small. State:
\ none of its own; every word takes a memo record made by the caller (in the dictionary or
\ inside a larger record, which may move: a member of a checker context
\ moves while modules load), which owns its heap blocks (the table and
\ the entries) until memo-free. One memo is single-threaded; separate memos
\ are independent. Requires portability.fs, bounds.fs, outcome.fs,
\ u32.fs, hash32.fs, slab.fs, htab.fs, macro.fs, texts.fs and module.fs;
\ helpers are private
\ in lf-lib-private (ADR 0010). Loads in decimal whatever BASE is, then
\ restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./macro.fs
require ./bounds.fs
require ./outcome.fs
require ./u32.fs
require ./hash32.fs
require ./slab.fs
require ./htab.fs
require ./module.fs

lf-lib-private module-open

lf-lib set-current
begin-structure /memo
lf-lib-private set-current
  /htab +field memo-table       \ first: the table's hooks reach the memo from it
  /slab +field memo-entries     \ the entries: key cells, then value cells
  field: memo-kcells            \ a key's cells; 0 in a memo never initialized
  field: memo-vcells            \ a value's cells
  field: memo-check             \ xt ( a-addr -- flag ): a found value holds; or 0
  field: memo-admit             \ xt ( memo -- flag ): an entry may be added; or 0
  2 cells +field memo-probe     \ the key of a new entry of memo-claim while it is made
end-structure
4 constant memo-first-log2      \ a new table's slots: 16
lf-lib set-current
htab-small-slots constant memo-small  \ memo-empty makes a table of more slots small again
lf-lib-private set-current

\ ---- Entries, keys and their hashes.
: memo-unit ( memo -- au ) dup memo-kcells @ swap memo-vcells @ + cells ;
macro: memo-entry ( n memo -- a-addr ) memo-entries slab-at ;macro
macro: memo-value-at ( n memo -- a-addr )
  tuck memo-entry swap memo-kcells @ cells + ;macro
\ (A loop of its own, not cells-each: it runs for each look-up of every memo.)
: memo-hash ( key memo -- h )
  memo-kcells @ cells 0 -rot bounds ?do i @ hash-cell cell +loop hash-folded ;
\ The table's hooks: entry n's hash, and whether its key is the one at key
\ (the table is the memo's first field, so htab is the memo).
: memo-rehash ( n htab -- h ) tuck memo-entry swap memo-hash ;
: memo-same ( n key htab -- flag ) >r swap r@ memo-entry r> memo-kcells @ cells= ;
\ Every memo's table shares these hooks: read-only once loaded.
create memo-hooks /htab-hooks allot
' memo-rehash ' memo-same memo-hooks htab-hooks!

\ ---- Making and freeing. A shape: a key of at least one cell, a value of
\ none or more, an entry's cells within a cell's count of address units.
: memo-shape? ( kcells vcells -- flag )
  over 1 max-n cell / between? if swap max-n cell / swap - upto? else 2drop false then ;
: memo-shape! ( kcells vcells memo -- ) tuck memo-vcells ! memo-kcells ! ;
\ The slab (no heap yet; its shape is sound, so slab-init gives ok) and
\ the table of 16 slots: ok, or full with no block held.
: memo-slab ( memo -- ) dup memo-unit swap memo-entries slab-open drop ;
: memo-table-new ( memo -- outcome ) memo-first-log2 memo-hooks rot memo-table htab-init ;
: memo-release ( memo -- ) dup memo-table htab-free memo-entries slab-free ;
: memo-make ( memo -- outcome ) dup memo-slab memo-table-new ;
lf-lib set-current
\ Format a record as an empty memo of keys of kcells cells and values of
\ vcells cells, with its table made: ok; full when the heap refuses (the
\ memo not live, holding nothing); invalid for a bad shape. It must not be
\ given a memo that holds memory: memo-free first.
: memo-init ( kcells vcells memo -- outcome )
  dup /memo erase >r 2dup memo-shape? 0= if 2drop r> drop outcome-invalid exit then
  r@ memo-shape! r> memo-make ;
\ Free the blocks; the record is zero, not live.
: memo-free ( memo -- ) dup memo-release /memo erase ;
macro: memo-live? ( memo -- flag )
  dup memo-table htab-live? swap memo-entries slab-live? and ;macro
\ A memo made once: ok when it is live (its shape and entries kept, unlike
\ memo-ready's), else memo-init's outcome.
: memo-once ( kcells vcells memo -- outcome )
  dup memo-live? if drop 2drop outcome-ok else memo-init then ;
\ Entries held (0 when not live), and address units held.
macro: memo-count ( memo -- n )
  dup memo-live? if memo-entries slab-count else drop 0 then ;macro
: memo-bytes ( memo -- u )
  dup memo-live? 0= if drop 0 exit then
  dup memo-table htab-slots u32s swap memo-entries slab-bytes + ;
\ The hooks (see the header); 0 for none.
: memo-check! ( xt memo -- ) memo-check ! ;
: memo-admit! ( xt memo -- ) memo-admit ! ;
lf-lib-private set-current

\ ---- Finding: entry n, or the empty slot i where key belongs.
macro: memo-look ( key memo -- n true | i false )
  2dup memo-hash swap memo-table htab-find ;macro
: memo-valid? ( a-addr memo -- flag ) memo-check @ ?dup if execute else drop true then ;
macro: memo-found ( n memo -- a-addr | 0 )
  tuck memo-value-at tuck swap memo-valid? 0= if drop 0 then ;macro
lf-lib set-current
\ The value cells of the entry of the key at key (kcells cells), or 0 for
\ none, a value the check hook refuses, or a memo that is not live.
: memo-find ( key memo -- a-addr | 0 )
  dup memo-live? 0= if 2drop 0 exit then
  tuck memo-look if swap memo-found else 2drop 0 then ;
lf-lib-private set-current

\ ---- Putting. A new entry n at the table's empty slot i: the key copied,
\ the value cells zero.
: memo-admitted? ( memo -- flag ) dup memo-admit @ ?dup if execute else drop true then ;
macro: memo-key! ( key n memo -- ) tuck memo-entry swap memo-kcells @ cells move ;macro
macro: memo-blank ( n memo -- ) tuck memo-value-at swap memo-vcells @ cells erase ;macro
: memo-enter ( key i n memo -- a-addr )
  >r tuck swap r@ memo-table htab-put dup r@ memo-blank tuck r@ memo-key!
  r> memo-value-at ;
: memo-add ( key i memo -- a-addr outcome )
  dup memo-admitted? 0= if drop 2drop 0 outcome-full exit then
  1 over memo-entries slab-claim ok-then? 0= if >r drop 2drop 0 r> exit then
  swap memo-enter outcome-ok ;
macro: memo-place ( key memo -- a-addr outcome )
  2dup memo-look if swap memo-value-at nip outcome-ok else swap memo-add then ;macro
lf-lib set-current
\ The value cells of key's entry, found (whatever the check hook says) or
\ added, for the caller to write: a-addr and ok; or 0 and full (no room,
\ or admit refused) or invalid (not live), nothing changed.
: memo-put ( key memo -- a-addr outcome )
  dup memo-live? 0= if 2drop 0 outcome-invalid exit then
  dup memo-table htab-ready ok-then? 0= if nip 0 swap exit then
  memo-place ;
lf-lib-private set-current

\ ---- Keys of one or two cells on the stack; a memo of more key cells has no such key.
\ These are nearly all look-ups, so they take a way of their own: the hash and the
\ compare of the general way (memo-hash, memo-same), without a key in memory or a hook.
\ memo-seek's loop is that of htab.fs's htab-find, by its private words: a change of one
\ is a change of both. htab-counting does not count these searches.
macro: memo-short? ( memo -- flag ) memo-kcells @ 3 < ;macro
macro: memo-short-hash ( k1 k2 two? -- h )
  if swap 0 hash-cell hash-cell else drop 0 hash-cell then hash-folded ;macro
macro: memo-start ( h memo -- i ) memo-table htab-start ;macro
macro: memo-second? ( entry k2 two? -- flag )
  if swap cell+ @ = else 2drop true then ;macro
\ The entry of (k1 k2), or the empty slot where it belongs, as memo-look.
: memo-seek ( k1 k2 memo -- n true | i false )
  dup memo-kcells @ 2 = {: k1 k2 memo two? :}  k1 k2 two? memo-short-hash memo memo-start
  begin dup memo memo-table htab@ ?dup while  1- dup memo memo-entry dup @ k1 = if
    k2 two? memo-second? if nip true exit then else drop then
  drop memo memo-table htab-next repeat false ;
: memo-short-at ( k1 k2 memo -- a-addr | 0 )
  {: k1 k2 memo :}  memo memo-live? 0= if 0 exit then
  k1 k2 memo memo-seek if memo memo-found else drop 0 then ;
: memo-probe! ( k1 k2 memo -- key ) memo-probe tuck cell+ ! tuck ! ;
: memo-short-claim ( k1 k2 memo -- a-addr outcome )
  {: k1 k2 memo :}  memo memo-live? 0= if 0 outcome-invalid exit then
  memo memo-table htab-ready dup ok? 0= if 0 swap exit then drop
  k1 k2 memo memo-seek if memo memo-value-at outcome-ok exit then
  k1 k2 memo memo-probe! swap memo memo-add ;
lf-lib set-current
macro: memo-at ( k1 k2 memo -- a-addr | 0 )
  dup memo-short? if memo-short-at else 2drop drop 0 then ;macro
macro: memo-claim ( k1 k2 memo -- a-addr outcome )
  dup memo-short? if memo-short-claim else 2drop drop 0 outcome-invalid then ;macro
\ A memo with at least one value cell: the first value cell of (k1 k2).
macro: memo@ ( k1 k2 memo -- x true | false ) memo-at dup if @ true then ;macro
: memo-or-0 ( k1 k2 memo -- x | 0 ) memo-at dup if @ then ;
: memo! ( x k1 k2 memo -- outcome ) memo-claim ok-store ;
lf-lib-private set-current

\ ---- Emptying. The newest entry out of the table and the slab.
\ (memo-empty asks this of a live memo only, whose table is live.)
: memo-small? ( memo -- flag ) memo-table htab-small? ;
: memo-remake ( memo -- ) dup memo-release memo-make drop ;
: memo-last ( memo -- n ) memo-entries slab-count 1- ;
: memo-drop-last ( memo -- )
  dup memo-last swap 2dup memo-rehash swap >r r@ memo-table htab-remove drop
  -1 r> memo-entries slab-commit ;
lf-lib set-current
\ Every entry out, the memory kept (nothing for a memo that is not live).
: memo-clear ( memo -- )
  dup memo-live? 0= if drop exit then dup memo-table htab-clear memo-entries slab-clear ;
\ Every entry out; a table of more than memo-small slots is made again at
\ its first size and its blocks given back (a heap that refuses the new
\ table leaves the memo not live). The shape and hooks stay.
: memo-empty ( memo -- )
  dup memo-live? 0= if drop exit then
  dup memo-small? if memo-clear else memo-remake then ;
\ A memo made ready for a new run: a live one emptied (memo-empty, its
\ shape and hooks kept: kcells and vcells unread), else made with that
\ shape (memo-init); full when the heap refuses either table.
: memo-ready ( kcells vcells memo -- outcome )
  dup memo-live? 0= if memo-init exit then
  nip nip dup memo-empty memo-live? if outcome-ok else outcome-full then ;
\ xt ( i*x a-addr -- j*x ) run on the value cells of every entry, oldest first, none
\ for a memo that is not live; xt must not change the memo (a caller that
\ keeps counted objects in it lets them go this way before memo-free).
: memo-each ( i*x xt memo -- j*x ) {: xt memo :}
  memo memo-count 0 ?do i memo memo-value-at xt execute loop ;
\ Take out the entries from the n-th on, newest first.
: memo-cut ( n memo -- )
  swap 0 max swap begin 2dup memo-count < while dup memo-drop-last repeat 2drop ;

module-close
base !   \ the BASE this file was loaded with
