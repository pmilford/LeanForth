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
\ ---- generation nodes: the parent node (or box 0), then the generation as a scalar
1 cells constant gen-at
: node ( gen tail -- n ) {: gen tail :}
  0 1 8 alloc-ctor  dup 0 tail ctor-set  dup gen-at gen ctor-set-uint64 ;
: gen@ ( n -- gen ) gen-at ctor-get-uint64 ;
: up ( n -- n' ) 0 ctor-get ;
: ups ( n k -- n' ) 0 ?do up loop ;
\ ---- entries: result, node; then the scalars level and result scope
2 cells constant level-at
level-at 8 + constant rs-at
: entry ( r n level rs -- e ) {: r n level rs :}
  0 2 16 alloc-ctor  dup 1 n ctor-set  dup 0 r ctor-set
  dup level-at level ctor-set-uint64  dup rs-at rs ctor-set-uint64 ;
: e-result ( e -- r ) 0 ctor-get ;
: e-gens ( e -- n ) 1 ctor-get ;
: e-level ( e -- n ) level-at ctor-get-uint64 ;
: e-rs ( e -- n ) rs-at ctor-get-uint64 ;
: e-level! ( n e -- ) level-at rot ctor-set-uint64 ;
: e-gens! ( n e -- ) dup e-gens dec 1 rot ctor-set ;   \ n counted
: pop-entry ( list -- list' ) 1 take-field ;   \ its tl
: same-gen? ( n1 n2 -- flag ) gen@ swap gen@ = ;
\ ---- rewind
: stale? ( e sc -- flag ) sc-level @ swap e-rs < ;
\ Follow the entry's nodes up for the scopes that were left.
: degrade ( e sc -- ) {: e sc :}
  begin e e-level sc sc-level @ > while
    e e-gens up dup inc e e-gens!  e e-level 1- e e-level!  repeat ;
\ The current scopes' node at the entry's level.
: current ( e sc -- node ) {: e sc :} sc sc-gens @  sc sc-level @ e e-level -  ups ;
\ A scope entered again: both lists down to the entry's result scope, the
\ entry moved to the first level whose generations agree (true), or none.
: re-find ( e cur -- flag ) {: e cur :}  e e-gens e e-level {: gens lvl :}
  begin e e-rs lvl < while  lvl 1- to lvl  gens up to gens  cur up to cur
    gens cur same-gen? if  lvl e e-level!  gens dup inc e e-gens!  true exit then
  repeat false ;
\ The top entry valid (perhaps moved to a lower level); false to drop it.
: settled? ( list sc -- flag ) {: sc :}  hd {: e :}  e sc stale? if false exit then
  e sc degrade  e sc current {: cur :}  e e-gens cur same-gen? if true exit then
  e cur re-find ;
: rewind ( list sc -- list' ) {: sc :}
  begin dup scalar? 0= while dup sc settled? if exit then pop-entry repeat ;
: list@ ( a-addr -- list ) @ dup 0= if drop 0 box then ;
\ The stack at a-addr rewound and stored back.
: fresh ( a-addr sc -- list ) over list@ swap rewind dup rot ! ;
: stack-at ( k1 k2 sc -- a-addr | 0 ) sc-memo memo-at ;
: claim ( k1 k2 sc -- a-addr )
  sc-memo {: memo :} 2 1 memo memo-once ?room memo memo-claim ?room ;
\ The top's result in place of r when its result scope is rs.
: reuse ( r list rs -- r' list )
  over scalar? if drop exit then over hd e-rs <> if exit then
  swap dec dup hd e-result dup inc swap ;
\ The entries valid from rs on dropped.
: cut ( list rs -- list' ) {: rs :}
  begin dup scalar? 0= while dup hd e-level rs < 0= while pop-entry repeat then ;
lf-bridge set-current
: scope-level ( sc -- n ) sc-level @ ;
: scope-init ( sc -- ) dup /scope erase 0 0 box node swap sc-gens ! ;
: scope-free ( sc -- ) dup sc-gens @ dec sc-memo cache-free ;
: scope-push ( sc -- )
  1 over sc-level +! 1 over sc-gen +! dup sc-gen @ over sc-gens @ node swap sc-gens ! ;
: scope-pop ( sc -- )
  -1 over sc-level +! dup sc-gens @ 0 take-field swap sc-gens ! ;   \ its up
: scope-lookup ( k1 k2 rs sc -- rs' r true | rs false ) {: rs sc :}
  sc stack-at ?dup 0= if rs false exit then
  sc fresh dup scalar? if drop rs false exit then
  hd dup e-level sc sc-level @ <> if drop rs false exit then
  dup e-rs rs max swap e-result dup inc true ;
: scope-insert ( r k1 k2 rs sc -- r' ) {: rs sc :}  sc claim {: slot :}
  slot sc fresh rs reuse rs cut slot !
  dup dup inc sc sc-gens @ dup inc sc sc-level @ rs entry  slot @ 1 ctor-2 slot ! ;
bridge-close
base !
