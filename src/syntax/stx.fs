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
\ kinds), and its arguments, handles kept in a second slab. Handle 0 is
\ Lean's Syntax.missing, made by stx-reset.
\
\ stx-reset ( -- outcome ) empties the store. stx-token ( pos end trail
\ kind -- stx outcome ) a token, kind stx-atom or stx-ident. stx-node
\ ( addr n kind -- stx outcome ) a node of the n handles at addr (a syntax
\ stack's top). stx-kind ( stx -- kind ): stx-atom, stx-ident,
\ stx-missing or a node's kind. stx-args# ( stx -- n ), stx-arg ( stx i --
\ stx' ) a node's arguments (none for the others). stx-range ( stx -- pos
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
  field: stx-c            \ a token's trailing end
end-structure
/stx context-slab: stx-records
1 cells context-slab: stx-args

: stx@ ( stx -- addr ) stx-records slab-at ;
: stx-kind ( stx -- kind ) stx@ stx-kind-of @ ;
: stx-token? ( stx -- flag ) stx-kind stx-ident stx-atom 1+ within ;
: stx-node? ( stx -- flag ) stx-kind 0< 0= ;
: stx-args# ( stx -- n ) dup stx-node? if stx@ stx-a @ else drop 0 then ;
: stx-arg ( stx i -- stx' ) swap stx@ stx-b @ + stx-args slab-at @ ;
: stx-range ( stx -- pos end ) stx@ dup stx-a @ swap stx-b @ ;
: stx-trail ( stx -- trail ) stx@ stx-c @ ;
: stx-mark ( -- n1 n2 ) stx-records slab-count stx-args slab-count ;
: stx-cut ( n1 n2 -- ) stx-args slab-cut stx-records slab-cut ;

\ A new record: its four fields, the kind last.
: stx-fill ( a b c kind addr -- )
  tuck stx-kind-of ! tuck stx-c ! tuck stx-b ! stx-a ! ;
: stx-new ( a b c kind -- stx outcome )
  stx-records slab-claim-one dup ok? 0= if >r 2drop 2drop drop r> no-result exit then
  drop stx-fill stx-records slab-count 1- outcome-ok ;
: stx-reset ( -- outcome )
  stx-records slab-clear stx-args slab-clear 0 0 0 stx-missing stx-new nip ;
: stx-token ( pos end trail kind -- stx outcome ) stx-new ;
: stx-args, ( addr n -- first outcome )
  dup stx-args slab-claim dup ok? 0= if 2swap 2drop exit then
  drop dup >r stx-args slab-at swap cells move r> outcome-ok ;
: stx-node ( addr n kind -- stx outcome )
  >r tuck stx-args, dup ok? 0= if r> drop rot drop exit then drop
  0 r> stx-new ;

\ The first and last tokens: a walk down the first or last argument that
\ has one (Lean's getHeadInfo? and getTailInfo?), recursive over the
\ tree's height (stx-need states the stack it takes).
: stx-tail ( stx -- tok | -1 )
  dup stx-token? if exit then dup stx-args# begin dup while
    1- 2dup stx-arg recurse dup 0< 0= if nip nip exit then drop
  repeat 2drop -1 ;
: stx-head ( stx -- tok | -1 )
  dup stx-token? if exit then dup stx-args# 0 ?do
    dup i stx-arg recurse dup 0< 0= if nip unloop exit then drop
  loop drop -1 ;

\ setTailInfo: a token copied with the new trailing end; a node copied
\ with the argument that holds its last token replaced by its copy.
: stx-retoken ( tok trail -- tok' outcome )
  >r dup stx-range rot stx-kind r> swap stx-new ;
: stx-last-with ( stx -- i | -1 )
  dup stx-args# begin dup while 1- 2dup stx-arg stx-tail 0< 0= if nip exit then repeat
  2drop -1 ;
: stx-copy-args ( stx -- first outcome )
  dup stx-args# stx-args slab-claim dup ok? 0= if rot drop exit then drop
  swap dup stx@ stx-b @ stx-args slab-at swap stx-args#
  >r over stx-args slab-at r> cells move outcome-ok ;
: stx-renode ( stx i a' -- stx' outcome )
  >r >r dup stx-copy-args dup ok? 0= if 2r> 2drop rot drop exit then drop
  r> over + stx-args slab-at r> swap ! swap
  dup stx-args# swap stx-kind >r swap 0 r> stx-new ;
: stx-retail ( stx trail -- stx' outcome )
  over stx-token? if stx-retoken exit then
  over stx-last-with dup 0< if 2drop outcome-ok exit then
  >r over r@ stx-arg swap recurse dup ok? 0= if rot drop r> drop exit then drop
  r> swap stx-renode ;

base !   \ the BASE this file was loaded with
