\ Lean 4.35.0's Std.HashMap and Std.HashSet with Lean's iteration order
\ (by-omega, batch O1; .claude/work/omega-architect.md section 4). omega
\ folds over its constraints (a HashMap Coeffs Fact) and its equalities (a
\ HashSet Coeffs), and that order picks which contradiction it finds, so
\ its proof term (Lean/Elab/Tactic/Omega/Core.lean:289-331, 481-503): a
\ port must visit the entries as Lean does. LeanForth-specific for that
\ reason: its purpose is Lean's order, not a general table (lib/htab.fs
\ is one).
\ The algorithm (Std/Data/DHashMap/Internal/Defs.lean:195-240, Index.lean:
\ 41-53; Init/Data/Hashable.lean:37-67; lean.h's lean_uint64_mix_hash):
\ - an empty map has 16 buckets (emptyWithCapacity 8); an entry's bucket
\   is mkIdx: h' = h xor (h >> 32), h' xor (h' >> 16), and the bucket
\   count minus one;
\ - insert: a key already in its bucket has its entry replaced in place
\   (AssocList.replace: key and value, the position kept); else the entry
\   is put at the bucket's head, the size grows by one, and when size * 4
\   / 3 exceeds the buckets (numBucketsForCapacity) the buckets double,
\   each old bucket in order, its entries head first, put at the head of
\   their new bucket (expand's reinsertAux);
\ - fold visits the buckets in order, each bucket's entries head first.
\ Hashes: lean-mix-hash ( h k -- h' ) mixHash; lean-int-hash ( i -- h ),
\ an integer of lib/bigint.fs: 2n for n >= 0, 2(-n-1)+1 for n < 0, mod
\ 2^64; lean-list-hash ( l -- h ), a list of lib/intlist.fs: foldl mixHash
\ from 7. All on 64-bit cells (lhm-64? false: a host whose cells are
\ narrower cannot give Lean's hashes; by-omega refuses to run there).
\ Words (m a map; key and value cells; the map's hooks hash ( key -- h )
\ and same ( key key' -- flag ), and its bignum arena, fixed when it is
\ made):
\ - lhm-new ( hash same ar -- m o ): an empty map;
\ - lhm-intlists ( ar -- m o ): a map keyed by lists of integers
\   (lean-list-hash, intlist.fs's il=);
\ - lhm-insert ( m key value -- m o ): Lean's insert (m changed in place);
\   for a set, any value;
\ - lhm-find ( m key -- value true | false ): Lean's get?;
\ - lhm-size ( m -- n );
\ - lhm-fold ( x m xt -- x' ): xt ( x key value -- x' ) on each entry in
\   Lean's order;
\ - lhm-copy ( m -- m' o ): a map of the same entries in the same order,
\   independent of m (Lean's maps are values: by-omega copies one where
\   Lean uses a value twice).
\ Example: three lists, folded in Lean's order.
\   create ar /big-arena allot  65536 allocate throw 65536 ar big-arena-init
\   ar lhm-intlists drop constant m
\   1 1 ar il-cells drop 0 m -rot lhm-insert drop ...
\ Outcomes: ok; full when the arena has no room (the map then holds what
\ it held). Untrusted: by-omega only proposes terms the kernel checks.
\ Entries, buckets and the map itself are cells claimed in the map's
\ arena, its steps run by intlist.fs's il-try, which binds that arena.
\ State: none of its own; a map lives in its arena. Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal
require ../lib/intlist.fs
require ../lib/outcome.fs

\ ---- Lean's hashes, on 64-bit cells.
cell 8 = constant lhm-64?
$c6a4 16 lshift $a793 or 32 lshift $5bd1e995 or constant lhm-m   \ 0xc6a4a7935bd1e995
: lean-mix-hash ( h k -- h' ) lhm-m * dup 47 rshift xor lhm-m xor xor lhm-m * ;
: lhm-low ( big -- u ) big-vector if @ else drop 0 then ;   \ UInt64.ofNat: the low limb
: lean-int-hash ( i -- h ) dup bigint-magnitude lhm-low 2* swap bigint-sign 0< + ;
: lhm-mix-int ( i h -- h' ) swap lean-int-hash lean-mix-hash ;
: lean-list-hash ( l -- h ) 7 swap ['] lhm-mix-int il-fold ;
: lhm-index ( h n -- i ) swap dup 32 rshift xor dup 16 rshift xor swap 1- and ;

\ ---- A map: its header, its bucket array and its entries, each claimed
\ in the bound arena by il-claim (a count cell first).
begin-structure /lhm
  field: lhm-count  field: lhm-n  field: lhm-buckets  field: lhm-hash  field: lhm-same
  field: lhm-ar
end-structure
begin-structure /lhe
  field: lhe-count  field: lhe-key  field: lhe-value  field: lhe-next
end-structure
: lhm-claim ( bytes -- addr ) cell / 1- il-claim ;
: lhm-at ( a i -- addr ) 1+ cells + ;   \ cell i of a counted array
: lhm-array ( n -- a ) dup il-claim tuck cell+ swap cells erase ;   \ n empty buckets
: lhm-nb ( m -- n ) lhm-buckets @ il-len ;
: lhm-bucket ( m i -- addr ) swap lhm-buckets @ swap lhm-at ;
: lhm-new-in ( hash same -- m )
  /lhm lhm-claim tuck lhm-same ! tuck lhm-hash ! il-arena over lhm-ar ! 0 over lhm-n !
  16 lhm-array over lhm-buckets ! ;
: lhm-slot ( m key -- addr ) over lhm-hash @ execute over lhm-nb lhm-index lhm-bucket ;
: lhm-entry ( key value next -- e )
  /lhe lhm-claim tuck lhe-next ! tuck lhe-value ! tuck lhe-key ! ;
: lhm-kv ( e -- key value ) dup lhe-key @ swap lhe-value @ ;
\ The entry of key in chain e, or 0: same ( key key' -- flag ), the outer
\ loop run once with it as its index (find.fs's way).
: lhm-seek ( key e same -- e|0 )
  dup 1+ swap ?do
    begin dup while 2dup lhe-key @ i execute 0= while lhe-next @ repeat then
  loop nip ;
: lhm-entry-of ( m key -- e|0 ) over lhm-same @ >r tuck lhm-slot @ r> lhm-seek ;
\ Insert (Defs.lean's insert, then expandIfNecessary): an entry for a new
\ key goes at its bucket's head; when the new size * 4 / 3 exceeds the
\ buckets, every entry, old buckets in order and each head first, goes at
\ the head of its bucket in an array twice as long (expand's
\ reinsertAux). Both claims come first, so a refusal leaves m as it was.
: lhm-move ( m e -- m ) 2dup lhe-key @ lhm-slot 2dup @ swap lhe-next ! ! ;
: lhm-moves ( m e -- m ) begin ?dup while dup lhe-next @ >r lhm-move r> repeat ;
: lhm-moves-from ( m old -- m )
  swap over il-len 0 ?do over i lhm-at @ lhm-moves loop nip ;
: lhm-grows? ( m -- flag ) dup lhm-n @ 1+ 4 * 3 / swap lhm-nb > ;
: lhm-new-array ( m -- a|0 ) dup lhm-grows? if lhm-nb 2* lhm-array else drop 0 then ;
: lhm-grow-into ( m a -- m ) over lhm-buckets dup @ >r ! r> lhm-moves-from ;
: lhm-new-entry ( m key value -- m )
  0 lhm-entry over lhm-new-array >r lhm-move 1 over lhm-n +!
  r> ?dup if lhm-grow-into then ;
\ A key already there: its entry's key and value replaced (AssocList.replace).
: lhm-replace ( key value e -- ) tuck lhe-value ! lhe-key ! ;
: lhm-put ( m key value -- m )
  >r 2dup lhm-entry-of r> swap ?dup if lhm-replace else lhm-new-entry then ;
\ Folding, bucket by bucket, each head first: xt ( x key value -- x' ).
: lhm-visit ( x xt e -- x' xt ) lhm-kv rot dup >r execute r> ;
: lhm-chain ( x xt e -- x' xt ) begin ?dup while dup lhe-next @ >r lhm-visit r> repeat ;
\ Copying: each bucket's entries made again in order, behind a slot.
: lhm-copy-entry ( slot e -- slot' ) lhm-kv 0 lhm-entry tuck swap ! lhe-next ;
: lhm-copy-chain ( slot e -- )
  begin ?dup while tuck lhm-copy-entry swap lhe-next @ repeat drop ;
: lhm-chains-copy ( m m' -- m' )
  over lhm-nb 0 ?do over i lhm-bucket @ over i lhm-bucket swap lhm-copy-chain loop nip ;
: lhm-copy-in ( m -- m' )
  dup /lhm lhm-claim tuck /lhm move  dup lhm-nb lhm-array over lhm-buckets !
  lhm-chains-copy ;

: lhm-new ( hash same ar -- m o ) 2 ['] lhm-new-in il-try ;
: lhm-intlists ( ar -- m o ) >r ['] lean-list-hash ['] il= r> lhm-new ;
: lhm-insert ( m key value -- m o ) 2 pick lhm-ar @ 3 ['] lhm-put il-try ;
: lhm-find ( m key -- value true | false )
  lhm-entry-of ?dup if lhe-value @ true else false then ;
: lhm-size ( m -- n ) lhm-n @ ;
: lhm-fold ( x m xt -- x' )
  swap lhm-buckets @ dup il-len 0 ?do dup i lhm-at @ swap >r lhm-chain r> loop 2drop ;
: lhm-copy ( m -- m' o ) dup lhm-ar @ 1 ['] lhm-copy-in il-try ;

base !
