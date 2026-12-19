\ Lean 4.35.0's scope cache (library/scope_cache.h): a cache of results by
\ a key of two cells, each result valid in a range of nested scopes, with
\ the C++'s lazy clean-up of entries whose scopes were left (rewind), its
\ reuse of a stored result for sharing on insert, and its generation
\ counter that tells a scope entered again from the one left. Untrusted.
\
\ A cache (/scope) holds its scope, its generation counter, the list of
\ the current scopes' generations (Lean objects: a node of one field, the
\ parent node or box 0, and its generation as a scalar) and a memo from a
\ key to its stack of entries, a Lean List, the newest first; an entry is
\ a constructor of the result and the generations' node at its store, and
\ scalars: its scope level and its result scope. scope-push and scope-pop
\ ( sc -- ) enter and leave a scope; scope-level ( sc -- n );
\ scope-lookup ( k1 k2 rs sc -- rs' r true | rs false ) a counted result,
\ rs' the larger of rs and the entry's result scope; scope-insert ( r k1
\ k2 rs sc -- r' ) stores r (consumed) and gives the stored result
\ (counted), an earlier one of the same result scope when there is one;
\ scope-init and scope-free ( sc -- ).
\
\ Example:
\   create sc /scope allot  sc scope-init
\   x 1 0 0 sc scope-insert dec  1 0 0 sc scope-lookup   \ 0 x true
\
\ State: none (each cache is its caller's record). Requires replace.fs.

base @ decimal
require ./replace.fs
require ./names.fs

bridge-open
lf-bridge set-current
begin-structure /scope
  field: sc-level       \ m_scope
  field: sc-gen         \ m_gen_counter
  field: sc-gens        \ m_scope_gens_list (a counted node)
  /memo +field sc-memo  \ key -> stack of entries (a counted List)
end-structure
lf-bridge-private set-current
\ ---- generation nodes
: node ( gen tail -- n ) 0 1 8 alloc-ctor tuck 0 rot ctor-set tuck 8 rot ctor-set-uint64 ;
: gen@ ( n -- gen ) 8 ctor-get-uint64 ;
: up ( n -- n' ) 0 ctor-get ;
: ups ( n k -- n' ) 0 ?do up loop ;
\ ---- entries: result, node; level and result scope
: entry ( r n level rs -- e )
  >r >r 0 2 16 alloc-ctor >r r@ 1 rot ctor-set r@ 0 rot ctor-set r>
  dup 16 r> ctor-set-uint64 dup 24 r> ctor-set-uint64 ;
: e-result ( e -- r ) 0 ctor-get ;
: e-gens ( e -- n ) 1 ctor-get ;
: e-level ( e -- n ) 16 ctor-get-uint64 ;
: e-rs ( e -- n ) 24 ctor-get-uint64 ;
: e-level! ( n e -- ) 16 rot ctor-set-uint64 ;
: e-gens! ( n e -- ) dup e-gens dec 1 rot ctor-set ;   \ n counted
: pop-entry ( list -- list' ) dup tl dup inc swap dec ;
: same-gen? ( n1 n2 -- flag ) gen@ swap gen@ = ;
\ ---- rewind
: stale? ( e sc -- flag ) sc-level @ swap e-rs < ;
\ Follow the entry's nodes up for the scopes that were left.
: degrade ( e sc -- )
  begin over e-level over sc-level @ > while
    over dup e-gens up dup inc swap e-gens!  over dup e-level 1- swap e-level!
  repeat 2drop ;
\ The current scopes' node at the entry's level.
: current ( e sc -- node ) dup sc-gens @ swap sc-level @ rot e-level - ups ;
\ A scope entered again: both lists down to the entry's result scope, the
\ entry moved to the first level whose generations agree (true), or none.
: re-find ( e cur -- flag )
  >r dup e-gens over e-level r> swap
  begin 3 pick e-rs over < while
    1- >r up swap up swap r>
    2 pick 2 pick same-gen? if nip rot tuck e-level! >r dup inc r> e-gens! true exit then
  repeat 2drop 2drop false ;
\ The top entry valid (perhaps moved to a lower level); false to drop it.
: settled? ( list sc -- flag )
  >r hd dup r@ stale? if drop r> drop false exit then
  dup r@ degrade dup r@ current r> drop
  over e-gens over same-gen? if 2drop true exit then re-find ;
: rewind ( list sc -- list' )
  begin over scalar? 0= while 2dup settled? if drop exit then swap pop-entry swap repeat drop ;
: list@ ( a-addr -- list ) @ dup 0= if drop 0 box then ;
\ The stack at a-addr rewound and stored back.
: fresh ( a-addr sc -- list ) over list@ swap rewind dup rot ! ;
: stack-at ( k1 k2 sc -- a-addr | 0 ) sc-memo memo-at ;
: claim ( k1 k2 sc -- a-addr ) sc-memo >r 2 1 r@ memo-once ?room r> memo-claim ?room ;
\ The top's result in place of r when its result scope is rs.
: reuse ( r list rs -- r' list )
  over scalar? if drop exit then over hd e-rs <> if exit then
  swap dec dup hd e-result dup inc swap ;
\ The entries valid from rs on dropped.
: cut ( list rs -- list' )
  >r begin dup scalar? 0= while dup hd e-level r@ < 0= while pop-entry repeat then r> drop ;
lf-bridge set-current
: scope-level ( sc -- n ) sc-level @ ;
: scope-init ( sc -- ) dup /scope erase 0 0 box node swap sc-gens ! ;
: scope-free ( sc -- ) dup sc-gens @ dec sc-memo cache-free ;
: scope-push ( sc -- )
  1 over sc-level +! 1 over sc-gen +! dup sc-gen @ over sc-gens @ node swap sc-gens ! ;
: scope-pop ( sc -- ) -1 over sc-level +! dup sc-gens @ dup up dup inc swap dec swap sc-gens ! ;
: scope-lookup ( k1 k2 rs sc -- rs' r true | rs false )
  >r -rot r@ stack-at ?dup 0= if r> drop false exit then
  r@ fresh dup scalar? if drop r> drop false exit then
  hd dup e-level r@ sc-level @ <> if drop r> drop false exit then
  r> drop tuck e-rs max swap e-result dup inc true ;
: scope-insert ( r k1 k2 rs sc -- r' )
  2>r 2r@ nip claim dup r@ fresh rot swap 2r@ drop reuse 2r@ drop cut 2 pick !
  dup dup inc r@ sc-gens @ dup inc r@ sc-level @ 2r> drop entry 2 pick @ 1 ctor-2 rot ! ;
bridge-close
base !
