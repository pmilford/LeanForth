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

\ Every heap request refused in turn, from an empty store: each run ends
\ ok with the same tree or full with -1, never another answer.
: build ( -- stx outcome )
  stx-reset dup ok? 0= if 0 swap exit then drop
  0 1 2 stx-ident stx-token 2drop 2 3 4 stx-atom stx-token 2drop
  two 2 7 stx-node dup ok? 0= if exit then drop 9 stx-retail ;
variable fulls  variable bads
: sweep-one ( stx outcome -- )
  dup outcome-full = if 2drop 1 fulls +! exit then ok? swap 5 = and 0= if 1 bads +! then ;
: sweep ( -- fulls bads )
  0 fulls ! 0 bads ! 1 begin
    context-new throw dup >r context-use dup heap-refusals ! build sweep-one
    context-main context-use r> context-free drop 1+ heap-refusals @
  until drop 0 heap-refusals ! fulls @ bads @ ;
T{ sweep 0= swap 0> -> true true }T

bye
