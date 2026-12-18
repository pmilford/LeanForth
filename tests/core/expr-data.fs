\ Unit tests of core/expr-data.fs (ADR 0022): Lean's Expr.Data without its
\ hash in one 32-bit word, and its builders, which the term store
\ (core/terms.fs) and the compact store (core/compact-exprs.fs) share.
\ 1. The layout and readers, each bit alone; no data.
\ 2. The builders: a bound variable at Lean's limit and one past it; the
\    flags of either child; the larger depth and range; a binder's body
\    range one less, never below 0; a let as Lean's letE; the depth at
\    254, 255 and past it (Lean's approxDepth saturates at 255); no data
\    from either child.
\ 3. Both stores swept (tests/support/expr-data-sweep.fs: every record's
\    word worked out again from its fields by Lean's rules): the term
\    store holding a node of every kind (bound and free variable,
\    metavariable, Sort of each level form with a parameter and a level
\    metavariable, constant with universe arguments, application, lambda,
\    Pi, let, literal, string, projection, annotation, a concrete Sort,
\    an unsupported form) and nodes over each; a compact tier of every
\    expression kind; chains to depth 256 in both; each of the term
\    store's readers of the word (lf-term-word-free?, -has?, the
\    metavariable, free-variable and loose-range questions).
\ Test-only; nothing here checks or accepts a theorem.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/core/constant-term-boundary.fs
require ../../src/core/local-context.fs
require ../../src/core/mvar-leaves.fs
require ../../src/core/literals.fs
require ../../src/core/string-literals.fs
require ../../src/core/projections.fs
require ../../src/core/annotations.fs
require ../../src/core/let-terms.fs
require ../../src/core/unsupported-forms.fs
hex require ../../src/core/compact.fs decimal
require ../support/expr-data-sweep.fs
: must ( flag -- ) 0= abort" expr-data: refused" ;

\ 1. The layout: depth bits 0-7, the free-variable bit 8, the term and
\ level metavariable bits 9 and 10, the parameter bit 11, the range bits
\ 12-31; no data is the range all ones, every other bit 0.
T{ 7 lf-data-flags lf-data -> 7 12 lshift $F00 or }T
T{ 3 0 lf-data dup lf-data-loose swap lf-data-depth -> 3 0 }T
T{ lf-data-fvar-bit dup lf-data-fvar? over lf-data-expr-mvar? rot lf-data-params? -> true false false }T
T{ lf-data-expr-mvar-bit dup lf-data-mvar? swap lf-data-level-mvar? -> true false }T
T{ lf-data-level-mvar-bit dup lf-data-mvar? swap lf-data-expr-mvar? -> true false }T
T{ lf-data-param-bit dup lf-data-params? swap lf-data-mvar? -> true false }T
T{ lf-data-unknown dup lf-data-known? swap lf-data-loose 0 lf-data-known? -> false $FFFFF true }T
T{ lf-data-unknown $FFF and -> 0 }T

\ 2. A bound variable: range i + 1; the largest index with data is
\ 2^20 - 3 (range 2^20 - 2); from 2^20 - 2 on none (Lean's limit).
T{ 0 lf-data-bvar 9 lf-data-bvar -> 1 12 lshift 10 12 lshift }T
T{ lf-data-ranges 3 - lf-data-bvar lf-data-loose -> lf-data-ranges 2 - }T
T{ lf-data-ranges 2 - lf-data-bvar -1 lf-data-bvar -> lf-data-unknown lf-data-unknown }T
\ A pair: the flags of either child, the larger range and depth, one more
\ deep; a binder's body range one less, never below 0.
3 lf-data-fvar-bit lf-data 2 + constant d-left    \ range 3, fvar, depth 2
5 lf-data-param-bit lf-data constant d-right       \ range 5, param, depth 0
T{ d-left d-right false lf-data-pair -> 5 $900 lf-data 3 + }T
T{ d-right d-left false lf-data-pair -> 5 $900 lf-data 3 + }T
T{ d-left d-right true lf-data-pair -> 4 $900 lf-data 3 + }T
T{ d-right d-left true lf-data-pair -> 5 $900 lf-data 3 + }T
T{ 0 0 true lf-data-pair 0 lf-data-expr-mvar-bit true lf-data-pair -> 1 lf-data-expr-mvar-bit 1+ }T
T{ 0 lf-data-lower 1 0 lf-data lf-data-lower -> 0 0 }T
\ No data from either child, whatever the other holds.
T{ lf-data-unknown d-right false lf-data-pair d-left lf-data-unknown true lf-data-pair
   -> lf-data-unknown lf-data-unknown }T
\ The depth: one more, at most 255; lf-data-shallower never below 0.
T{ 253 lf-data-deeper 254 lf-data-deeper 255 lf-data-deeper -> 254 255 255 }T
T{ 254 254 false lf-data-pair 255 0 false lf-data-pair -> 255 255 }T
T{ 0 lf-data-shallower 9 lf-data-shallower -> 0 8 }T
\ One child: its facts one level deeper, at most 255; no data from none.
T{ d-left lf-data-over 255 lf-data-over lf-data-unknown lf-data-over
   -> 3 lf-data-fvar-bit lf-data 3 + 255 lf-data-unknown }T
\ A let as Lean's letE of T, v and b: depth max(T, v, b) + 1, range
\ max(T, v, b - 1), from the value and the lambda fun x : T => b; equal
\ to it when the lambda's depth saturated.
: lam-of ( type body -- d ) true lf-data-pair ;
T{ d-left d-right 3 0 lf-data lam-of lf-data-let -> 5 $900 lf-data 3 + }T
T{ 0 0 lam-of 7 lf-data-expr-mvar-bit lf-data 4 + swap lf-data-let -> 7 lf-data-expr-mvar-bit lf-data 5 + }T
T{ 254 0 254 lam-of lf-data-let 0 255 0 lam-of lf-data-let -> 255 255 }T
T{ 0 0 lf-data-unknown lam-of lf-data-let lf-data-unknown 0 lf-data-let -> lf-data-unknown lf-data-unknown }T
\ lf-data-merge: the flags of both, each part's larger; the depth not
\ raised.
T{ d-left d-right lf-data-merge -> 5 $900 lf-data 2 + }T

\ ---------------------------------------------------------------------------
\ 3. The term store: a node of every kind, and nodes over each.
lf-term-reset lf-level-reset lf-name-reset lf-cref-reset lf-lctx-reset
2048 lf-term-capacity! ok? must
T{ lf-ssession-begin -> true }T
: zero ( -- l ) lf-level-tag-zero 0 0 lf-level-add must ;
: param ( -- l ) 7 lf-level-param must ;
: lhole ( -- l ) 0 0 lf-level-mvar-leaf must ;
: succ ( l -- l' ) lf-level-succ must ;
: lmax ( l1 l2 -- l ) lf-level-max must ;
: limax ( l1 l2 -- l ) lf-level-tag-imax -rot lf-level-add must ;
: sort ( l -- t ) lf-term-symbolic-sort must ;
: var ( i -- t ) lf-term-bvar must ;
: app ( f a -- t ) lf-term-app must ;
: lam ( T b -- t ) lf-term-lam must ;
: pi ( T b -- t ) lf-term-pi must ;
: hole ( -- t ) 0 0 lf-mvar-leaf must ;
: dw ( t -- d ) lf-term-data@ must ;
create pairs 4 cells allot
: const2 ( l1 l2 -- t )
  dup lf-level-identity must pairs 3 cells + ! pairs 2 cells + !
  dup lf-level-identity must pairs cell+ ! pairs !
  0 s" cc" lf-name-str must lf-name-generation @ pairs 2 lf-cref-new must
  lf-cterm-new must drop ;
\ Leaves: each bit where Lean puts it.
T{ zero sort dw param sort dw lhole sort dw -> 0 lf-data-param-bit lf-data-level-mvar-bit }T
T{ param lhole lmax succ sort dw zero param limax sort dw
   -> lf-data-param-bit lf-data-level-mvar-bit or lf-data-param-bit }T
T{ zero param const2 dw zero lhole const2 dw zero zero const2 dw
   -> lf-data-param-bit lf-data-level-mvar-bit 0 }T
T{ hole dw 4 var dw -> lf-data-expr-mvar-bit 5 12 lshift }T
\ A raw caller's leaves over what is not allocated: a level over such a
\ child counts the child as none (levels.fs's lf-level-child-bits); a
\ constant of a reference that is not live has no data.
T{ lf-level-tag-succ 60000 0 lf-level-add must lf-level-bits
   lf-level-tag-max param 60000 lf-level-add must lf-level-bits -> 0 lf-data-param-bit }T
T{ lf-tag-constant 60000 0 lf-term-add must lf-term-data@ -> false }T
zero sort constant prop
T{ prop lf-lctx-local nip -> outcome-ok }T
T{ prop lf-lctx-local drop dw -> lf-data-fvar-bit }T
T{ 99 lf-hterm-cell must drop dw s" ab" lf-str-new ok? must drop dw -> 0 0 }T
T{ 0 s" S" lf-name-str must 1 lf-hterm-proj must drop dw -> 0 }T
\ Inner nodes: application, binders, let, projection, annotation.
T{ hole 3 var app dw -> 4 lf-data-expr-mvar-bit lf-data 1+ }T
T{ prop 0 var lam dw prop 1 var pi dw -> 1 1 12 lshift 1+ }T
T{ prop 2 var lam dw -> 2 12 lshift 1+ }T
T{ 3 var prop 0 var lam false lf-let-make must dw -> 4 12 lshift 1+ }T
T{ hole prop 1 var lam true lf-let-make must dw -> 1 lf-data-expr-mvar-bit lf-data 1+ }T
T{ 0 s" S" lf-name-str must 1 lf-hterm-proj must drop hole lf-tag-projection lf-term-binary must dw
   -> lf-data-expr-mvar-bit 1+ }T
T{ hole 0 lf-annot ok? must dw -> lf-data-expr-mvar-bit }T
\ No data: a concrete Sort, an unsupported form, a bound variable at
\ Lean's limit, and every node above one; data again beside them in
\ another node.
T{ 0 lf-term-sort must lf-term-data@ -> false }T
T{ lf-form-nat lf-hterm-unsupported must drop hole app lf-term-data@ -> false }T
T{ prop lf-data-ranges 2 - var lam lf-term-data@ -> false }T
T{ prop lf-data-ranges 3 - var lam dw lf-data-loose -> lf-data-ranges 3 - }T
\ The readers: has a metavariable (either kind), holds no term one.
T{ hole lf-term-has-mvar? lhole sort lf-term-has-mvar? prop lf-term-has-mvar? -> true true false }T
T{ hole lf-term-expr-mvar-free? lhole sort lf-term-expr-mvar-free? prop lf-term-expr-mvar-free?
   -> false true true }T
T{ 0 lf-term-sort must dup lf-term-has-mvar? swap lf-term-expr-mvar-free? -> false false }T
\ Each question one read of the word: !hasMVar, !hasLevelMVar, !hasFVar
\ && !hasExprMVar, the loose range; a level metavariable is no term one,
\ a free variable none of the metavariable questions; no data (a
\ concrete Sort, an invalid node) answers none of them.
prop lf-lctx-local drop constant fv
T{ hole lf-term-mvar-free? lhole sort lf-term-mvar-free? fv lf-term-mvar-free? prop lf-term-mvar-free?
   -> false false true true }T
T{ hole lf-term-level-mvar-free? lhole sort lf-term-level-mvar-free? fv lf-term-level-mvar-free?
   -> true false true }T
T{ hole lf-term-fvar-mvar-free? fv lf-term-fvar-mvar-free? lhole sort lf-term-fvar-mvar-free?
   prop lf-term-fvar-mvar-free? -> false false true true }T
T{ fv hole app lf-term-fvar-mvar-free? fv lhole sort app lf-term-fvar-mvar-free? -> false false }T
T{ fv lf-term-has-mvar? hole fv app lf-term-has-mvar? fv lhole sort app lf-term-has-mvar? -> false true true }T
T{ fv lf-data-fvar-bit lf-term-word-has? hole lf-data-fvar-bit lf-term-word-has?
   prop 3 var lam lf-data-param-bit lf-term-word-has? -> true false false }T
T{ prop 3 var lam lf-term-loose hole 1 var app lf-term-loose -> 3 true 2 true }T
T{ 0 lf-term-sort must dup lf-term-loose swap dup lf-term-mvar-free? swap lf-term-fvar-mvar-free?
   -> false false false }T
T{ 0 lf-term-sort must lf-data-fvar-bit lf-term-word-has? lf-term-count @ lf-term-base + 9 +
   dup lf-term-has-mvar? swap lf-term-level-mvar-free? -> false false false }T
\ The depth saturates: 256 applications deep.
: chain ( n -- t ) prop swap 0 ?do prop swap app loop ;
T{ 254 chain dw 255 chain dw 256 chain dw -> 254 255 255 }T
\ Every record of the store, worked out again: all agree.
T{ term-data-sweep -> 0 }T
\ The sweep sees a wrong word: one record's word changed in place.
: poke ( t x -- ) swap lf-term-base - lf-term-at lf-term-data-at + u32! ;
T{ hole 0 poke term-data-sweep -> 1 }T

\ The compact store: an input tier with every expression kind, a scratch
\ tier over it with a free variable; both swept.
create tin /tier allot  create tsc /tier allot
T{ 4 tin ' tier-init rs-checked -> outcome-ok }T
: ex ( e outcome -- e ) outcome-ok <> abort" expr-data: tier refused" ;
name-anonymous s" u" tin name-str ex constant u-name
u-name tin level-param ex constant lu
lu tin level-succ ex constant lsu
lsu level-zero tin level-max ex constant lmx
level-zero lu tin level-imax ex constant lim
: in-sort ( l -- e ) tin expr-sort ex ;
: in-bvar ( i -- e ) tin expr-bvar ex ;
: in-app ( f a -- e ) tin expr-app ex ;
: in-make ( head a b -- e ) tin expr-make ex ;
: in-list ( l1 l2 -- t )
  tin tier-tuples tuple-start drop tin tier-tuples tuple-add drop
  tin tier-tuples tuple-add drop tin tier-tuples tuple-end ex ;
level-zero in-sort constant s0
T{ lmx in-sort tin expr-data@ lim in-sort tin expr-data@ s0 tin expr-data@
   -> lf-data-param-bit lf-data-param-bit 0 }T
T{ u-name level-zero lsu in-list tin expr-const ex tin expr-data@ -> lf-data-param-bit }T
T{ 2 in-bvar s0 in-app tin expr-data@ -> 3 12 lshift 1+ }T
T{ u-name 0 lam-head s0 1 in-bvar in-make tin expr-data@ u-name 2 pi-head s0 0 in-bvar in-make tin expr-data@
   -> 1 12 lshift 1+ 1 }T
T{ u-name false let-head s0 3 in-bvar 1 in-bvar tin expr-let ex tin expr-data@ -> 4 12 lshift 1+ }T
T{ u-name true let-head s0 lsu in-sort 0 in-bvar tin expr-let ex tin expr-data@ -> lf-data-param-bit 1+ }T
\ The type's and the body's facts too (the body's range one less).
T{ u-name false let-head lsu in-sort s0 3 in-bvar tin expr-let ex tin expr-data@
   -> 3 12 lshift lf-data-param-bit or 1+ }T
T{ u-name proj-head 4 in-bvar 0 in-make dup tin expr-data@ swap tin expr-mdata ex tin expr-data@
   -> 5 12 lshift 1+ 5 12 lshift 2 + }T
T{ lf-data-ranges 3 - in-bvar tin expr-data@ lf-data-ranges 2 - in-bvar tin expr-data@
   -> lf-data-ranges 2 - 12 lshift lf-data-unknown }T
\ A projection and an mdata over a child without data have none: the
\ word lf-data-unknown itself (lf-data-over), no depth beside it.
lf-data-ranges 2 - in-bvar constant wide
T{ u-name proj-head wide 0 in-make dup tin expr-data@ swap tin expr-mdata ex tin expr-data@
   -> lf-data-unknown lf-data-unknown }T
\ Chains to 256 deep, every record swept.
: in-chain ( n -- e ) s0 swap 0 ?do s0 swap in-app loop ;
T{ 254 in-chain tin expr-data@ 256 in-chain tin expr-data@ -> 254 255 }T
T{ tin tier-data-sweep -> 0 }T
T{ tin tier-seal -> outcome-ok }T
T{ tin tsc tier-extend -> outcome-ok }T
T{ 4 tsc expr-fvar ex dup tsc expr-data@ swap s0 swap tsc expr-app ex tsc expr-data@
   -> lf-data-fvar-bit lf-data-fvar-bit 1+ }T
T{ tsc tier-data-sweep tin tier-data-sweep -> 0 0 }T
tsc tier-free tin tier-free
bye
