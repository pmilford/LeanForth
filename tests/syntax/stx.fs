\ Tests of src/syntax/stx.fs, the syntax tree store, outside the checker:
\ tokens and nodes, the first and last token of a tree, Lean's setTailInfo
\ copied along the right edge (the old tree unchanged), marks, and every
\ heap request refused in turn (full, never another answer). Run from the
\ repository root.
include ../support/tester.fs
include ../support/heap-watch.fs
require ../../src/syntax/stx.fs

context-new throw context-use
T{ stx-reset -> outcome-ok }T
T{ 0 stx-kind 0 stx-args# 0 stx-tail 0 stx-head -> stx-missing 0 -1 -1 }T
\ Two tokens (a at 0..1, + at 2..3) and a node of kind 7 over them.
T{ 0 1 2 stx-ident stx-token 2 3 4 stx-atom stx-token -> 1 outcome-ok 2 outcome-ok }T
create two 1 , 2 ,
T{ two 2 7 stx-node -> 3 outcome-ok }T
T{ 3 stx-kind 3 stx-args# 3 0 stx-arg 3 1 stx-arg -> 7 2 1 2 }T
T{ 3 1 stx-get 3 2 stx-get 3 -1 stx-get 1 0 stx-get 0 0 stx-get -> 2 0 0 0 0 }T
T{ 1 stx-range 1 stx-trail 1 stx-kind 2 stx-args# -> 0 1 2 stx-ident 0 }T
T{ 3 stx-head 3 stx-tail -> 1 2 }T
\ A node whose last argument has no token: its tail is the one before.
create with-empty 3 , 0 ,
T{ with-empty 2 9 stx-node drop dup stx-tail swap stx-head -> 2 1 }T
create three 1 , 4 , 0 ,
T{ three 3 8 stx-node drop dup stx-tail swap stx-head -> 2 1 }T
\ setTailInfo: the token copied with the new end, the nodes along the
\ right edge copied, the old tree as it was.
T{ 3 9 stx-retail -> 7 outcome-ok }T
T{ 7 stx-kind 7 0 stx-arg 7 1 stx-arg stx-trail 3 1 stx-arg stx-trail -> 7 1 9 4 }T
T{ 1 5 stx-retail drop stx-trail -> 5 }T
T{ 0 5 stx-retail -> 0 outcome-ok }T
\ Marks: everything made after one given back.
T{ stx-mark 0 1 1 stx-ident stx-token 2drop stx-cut stx-mark -> 9 9 }T
\ The last argument with a token: past those without; none, -1.
T{ 4 stx-last-with 5 stx-last-with -> 0 1 }T
create none1 0 ,
T{ none1 1 9 stx-node drop stx-last-with -> -1 }T

\ A tree of any height: its first and last tokens are kept in each node,
\ so no walk is needed (a chain of 100,000 nodes); setTailInfo copies a
\ right edge of 1,000 nodes.
: chain ( n -- stx ) 1 swap 0 ?do sp@ 1 9 stx-node drop nip loop ;
T{ 100000 chain dup stx-head swap stx-tail -> 1 1 }T
T{ 1000 chain 9 stx-retail drop dup stx-tail dup stx-trail swap rot stx-head = -> 9 true }T

\ Every heap request refused in turn, from an empty store: each run ends
\ ok with the same tree or full, never another answer. Both slabs are
\ full (16 units, their first block) when setTailInfo copies, so its
\ own requests are refused too.
create fourteen 14 cells allot
: ones ( -- ) 14 0 do 1 fourteen i cells + ! loop ;  ones
: atoms ( n -- outcome )
  0 ?do 5 6 7 stx-atom stx-token nip dup ok? 0= if unloop exit then drop loop outcome-ok ;
: build ( -- stx outcome )
  stx-reset dup ok? 0= if 0 swap exit then drop
  0 1 2 stx-ident stx-token 2drop 2 3 4 stx-atom stx-token 2drop
  fourteen 14 7 stx-node nip dup ok? 0= if 0 swap exit then drop
  two 2 7 stx-node dup ok? 0= if exit then drop
  11 atoms dup ok? 0= if 0 swap exit then drop 9 stx-retail ;
variable fulls  variable bads
: sweep-one ( stx outcome -- )
  dup outcome-full = if 2drop 1 fulls +! exit then ok? swap 17 = and 0= if 1 bads +! then ;
: sweep ( -- fulls bads )
  0 fulls ! 0 bads ! 1 begin
    context-new throw dup >r context-use dup heap-refusals ! build sweep-one
    context-main context-use r> context-free drop 1+ heap-refusals @
  until drop 0 heap-refusals ! fulls @ bads @ ;
T{ sweep 0= swap 0> -> true true }T

bye
