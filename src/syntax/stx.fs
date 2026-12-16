\ The syntax tree store of the Lean-source parser (converter slice 1a;
\ docs/user/PARSE.md): Lean's Syntax values (Init/Prelude.lean) as
\ numbered records, made while a command is parsed and given back when it
\ is done. Untrusted; LeanForth-specific (Lean's Syntax shapes).
\
\ A tree is a handle, a record's number. A token -- Lean's atom (a
\ keyword or symbol) or ident -- keeps where its text starts and ends in
\ the source and where the whitespace and comments after it end (Lean's
\ SourceInfo.original: the trailing text); its text is the source's. A
\ node keeps its kind, a number the caller gives (syntax/grammar.fs's
\ kinds), its arguments, handles kept in a second slab, and its first and
\ last tokens. Handle 0 is
\ Lean's Syntax.missing, made by stx-reset.
\
\ stx-reset ( -- outcome ) empties the store. stx-token ( pos end trail
\ kind -- stx outcome ) a token, kind stx-atom or stx-ident. stx-node
\ ( addr n kind -- stx outcome ) a node of the n handles at addr (a syntax
\ stack's top). stx-kind ( stx -- kind ): stx-atom, stx-ident,
\ stx-missing or a node's kind. stx-args# ( stx -- n ), stx-arg ( stx i --
\ stx' ) a node's arguments (none for the others); stx-get ( stx i --
\ stx' ) Lean's stx[i]: missing past the last. stx-range ( stx -- pos
\ end ) a token's text. stx-trail ( stx -- trail ) where a token's
\ trailing text ends. stx-tail ( stx -- tok | -1 ) the last token of a
\ tree, Lean's getTailInfo; stx-head ( stx -- tok | -1 ) its first,
\ getHeadInfo (getPos?). stx-retail ( stx trail -- stx' outcome ) the tree
\ with its last token's trailing text ending at trail, copied along its
\ right edge (Lean's setTailInfo; the old tree is unchanged, as a token
\ cache may hold it). stx-mark ( -- n1 n2 ) and stx-cut ( n1 n2 -- ) give
\ back every record made after the mark. Outcomes: ok, or full when a slab
\ has no room (the handle is then -1).
\ Unchecked: handles must be the store's, made since the last reset.
\ Recursion: none, so a tree of any height is safe on the host's stacks.
\ State: two slabs of the current context (lib/context.fs); a context is
\ single-threaded. Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs

-1 constant stx-atom   -2 constant stx-ident   -3 constant stx-missing
begin-structure /stx
  field: stx-kind-of      \ stx-atom, stx-ident, stx-missing or a node's kind
  field: stx-a            \ a token's start; a node's argument count
  field: stx-b            \ a token's end; a node's first argument in stx-args
  field: stx-c            \ a token's trailing end; a node's first token, or -1
  field: stx-d            \ a node's last token, or -1
end-structure
/stx context-slab: stx-records
1 cells context-slab: stx-args

: stx@ ( stx -- addr ) stx-records slab-at ;
: stx-kind ( stx -- kind ) stx@ stx-kind-of @ ;
: stx-token? ( stx -- flag ) stx-kind stx-ident stx-atom 1+ within ;
: stx-node? ( stx -- flag ) stx-kind 0< 0= ;
: stx-args# ( stx -- n ) dup stx-node? if stx@ stx-a @ else drop 0 then ;
: stx-arg ( stx i -- stx' ) swap stx@ stx-b @ + stx-args slab-at @ ;
: stx-get ( stx i -- stx' ) 2dup swap stx-args# u< if stx-arg else 2drop 0 then ;
: stx-range ( stx -- pos end ) stx@ stx-a cell-pair@ ;
: stx-trail ( stx -- trail ) stx@ stx-c @ ;
: stx-mark ( -- n1 n2 ) stx-records slab-count stx-args slab-count ;
: stx-cut ( n1 n2 -- ) stx-args slab-cut stx-records slab-cut ;
\ The first and last tokens (Lean's getHeadInfo? and getTailInfo?): a
\ token itself; a node's, kept when it is made (missing has none).
: stx-end ( stx offset -- tok | -1 ) over stx-token? if drop exit then swap stx@ + @ ;
: stx-head ( stx -- tok | -1 ) 0 stx-c stx-end ;
: stx-tail ( stx -- tok | -1 ) 0 stx-d stx-end ;

\ A new record: its five fields, the kind last.
: stx-fill ( a b c d kind addr -- )
  tuck stx-kind-of ! tuck stx-d ! tuck stx-c ! tuck stx-b ! stx-a ! ;
: stx-new ( a b c d kind -- stx outcome )
  stx-records slab-claim-one dup ok? 0= if >r 2drop 2drop 2drop r> no-result exit then
  drop stx-fill stx-records slab-count 1- outcome-ok ;
: stx-reset ( -- outcome )
  stx-records slab-clear stx-args slab-clear 0 0 -1 -1 stx-missing stx-new nip ;
: stx-token ( pos end trail kind -- stx outcome ) 0 swap stx-new ;
: stx-args, ( addr n -- first outcome )
  dup stx-args slab-claim dup ok? 0= if 2swap 2drop exit then
  drop dup >r stx-args slab-at swap cells move r> outcome-ok ;
\ A node's first and last tokens, from its arguments' (n handles at addr).
: stx-firsts ( addr n -- tok | -1 )
  cells bounds ?do i @ stx-head dup 0< 0= if unloop exit then drop cell +loop -1 ;
: stx-lasts ( addr n -- tok | -1 )
  begin dup while 1- 2dup cells + @ stx-tail dup 0< 0= if nip nip exit then drop
  repeat 2drop -1 ;
: stx-ends ( n first -- n first head tail )
  2dup stx-args slab-at swap 2dup stx-firsts -rot stx-lasts ;
: stx-node-at ( n first kind -- stx outcome ) >r stx-ends r> stx-new ;
: stx-node ( addr n kind -- stx outcome )
  >r tuck stx-args, dup ok? 0= if r> drop rot drop exit then drop r> stx-node-at ;

\ setTailInfo: a token copied with the new trailing end; each node along
\ the right edge (the last argument that has a token) copied with that
\ argument replaced by its copy, from the bottom up. No recursion: the
\ node k steps down the edge is found again for each k (the edge is short:
\ a node's last argument is parsed after the others, by a nested parser).
: stx-retoken ( tok trail -- tok' outcome )
  >r dup stx-range rot stx-kind r> swap stx-token ;
: stx-last-with ( stx -- i | -1 )
  dup stx-args# begin dup while 1- 2dup stx-arg stx-tail 0< 0= if nip exit then repeat
  2drop -1 ;
: stx-down ( stx k -- stx' ) 0 ?do dup stx-last-with stx-arg loop ;
: stx-edge# ( stx -- n ) \ the nodes on the right edge, down to the last token
  0 swap begin dup stx-token? 0= while 1 stx-down swap 1+ swap repeat drop ;
: stx-copy-args ( stx -- first outcome )
  dup stx-args# stx-args slab-claim dup ok? 0= if rot drop exit then drop
  swap dup stx@ stx-b @ stx-args slab-at swap stx-args#
  >r over stx-args slab-at r> cells move outcome-ok ;
: stx-renode ( stx i a' -- stx' outcome )
  >r >r dup stx-copy-args dup ok? 0= if 2r> 2drop nip nip no-result exit then drop
  r> over + stx-args slab-at r> swap ! swap
  dup stx-args# swap stx-kind >r swap r> stx-node-at ;
: stx-up ( stx new k -- stx new' outcome )
  2 pick swap stx-down dup stx-last-with rot stx-renode ;
: stx-retail ( stx trail -- stx' outcome )
  over stx-tail 0< if drop outcome-ok exit then
  over stx-edge# >r over r@ stx-down swap stx-retoken
  begin dup ok? r@ and while drop r> 1- dup >r stx-up repeat r> drop rot drop ;

base !   \ the BASE this file was loaded with
