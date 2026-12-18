\ Test support: the data-word sweep (ADR 0022; core/expr-data.fs). Every
\ record of the term store (core/terms.fs) and every expression of a
\ compact tier (core/compact-exprs.fs) has its data word worked out again
\ here from its fields alone, by Lean's rules (Expr.mkData and the data of
\ each constructor, Lean/Expr.lean 473-513; Level.hasParam and
\ Level.hasMVar, Lean/Level.lean 120-124), in number order (a child is
\ older than its parent), into a scratch cell per record, and compared
\ with the word the store keeps: term-data-sweep ( -- n ) and
\ tier-data-sweep ( tier -- n ) give the records whose words differ (0
\ when every one agrees). A let's depth and range are read from its type,
\ value and body directly, as Lean's letE, never through the lambda the
\ term store keeps. No builder of expr-data.fs is used, only its layout
\ constants, so the answer is an independent one. "No data" is -1 here.
\ The scratch is freed before each sweep returns.
\ Test code; nothing here checks or accepts a theorem.
require ../../src/core/expr-data.fs

\ A word from its parts, and the parts of one: depth, flags, range. Every
\ step below gives no data (-1) from no data.
: eds-word ( depth flags range -- d ) lf-data-range-shift lshift or or ;
: eds-depth ( d -- n ) lf-data-depth-max and ;
: eds-range ( d -- n ) lf-data-range-shift rshift ;
: eds-low ( d -- depth+flags ) 1 lf-data-range-shift lshift 1- and ;
: eds-none? ( d1 d2 -- flag ) -1 = swap -1 = or ;
\ Two children joined: the larger depth and range, the flags or-ed.
: eds-merge ( d1 d2 -- d )
  2dup or lf-data-flags and >r
  2dup eds-depth swap eds-depth max >r eds-range swap eds-range max
  r> r> rot eds-word ;
: eds-join ( d1 d2 -- d ) 2dup eds-none? if 2drop -1 else eds-merge then ;
\ One node above: depth one more, at most 255 (Lean's approxDepth).
: eds-up ( d -- d' )
  dup -1 = if exit then
  dup eds-depth 1+ lf-data-depth-max min swap lf-data-depth-max invert and or ;
\ A binder's body: its range one less, never below 0.
: eds-under ( d -- d' )
  dup -1 = if exit then
  dup eds-low swap eds-range 1- 0 max lf-data-range-shift lshift or ;
\ A bound variable #i: range i + 1, none from Lean's limit 2^20 - 1 on.
: eds-bvar ( i -- d ) 1+ dup lf-data-ranges 1- u< if 0 0 rot eds-word else drop -1 then ;

\ Levels: the parameter and level-metavariable bits, worked out down to
\ the leaves (levels are small in the tests that sweep).
: eds-level ( level -- bits )
  dup lf-level-tag@ case
    lf-level-tag-param of drop lf-data-param-bit endof
    lf-level-tag-mvar of drop lf-data-level-mvar-bit endof
    lf-level-tag-succ of lf-level-first@ recurse endof
    lf-level-tag-max of dup lf-level-first@ recurse swap lf-level-second@ recurse or endof
    lf-level-tag-imax of dup lf-level-first@ recurse swap lf-level-second@ recurse or endof
    nip 0 swap endcase ;
: eds-level-word ( level -- d ) dup lf-level-valid? if eds-level else drop -1 then ;

\ The term store: a record's answer in the scratch (an input node under
\ a view, below lf-term-base, by its own word).
variable eds-cells
: eds-at ( t -- addr ) lf-term-base - cells eds-cells @ + ;
: eds@ ( t -- d )
  dup lf-term-base u< if lf-term-data@ 0= if -1 then exit then eds-at @ ;
: eds-cref ( t -- d )
  dup lf-term-second@ if drop -1 exit then
  lf-term-first@ dup lf-cref-current lf-cref-levels 0= if -1 exit then
  0 swap 0 ?do over i lf-cref-pair@ drop eds-level or loop nip ;
: eds-leaf ( t -- d )
  dup lf-term-tag@ case
    lf-tag-bvar of lf-term-first@ eds-bvar endof
    lf-tag-fvar of drop lf-data-fvar-bit endof
    lf-tag-mvar of drop lf-data-expr-mvar-bit endof
    lf-tag-symbolic-sort of lf-term-first@ eds-level-word endof
    lf-tag-constant of eds-cref endof
    lf-tag-proj of drop 0 endof  lf-tag-lit of drop 0 endof  lf-tag-str of drop 0 endof
    lf-tag-annotation of lf-term-first@ eds@ endof
    nip -1 swap endcase ;
\ A let: LET(v, fun x : T => b), Lean's letE of T, v and b.
: eds-let ( t -- d )
  dup lf-term-second@ dup lf-term-first@ eds@ swap lf-term-second@ eds@ eds-under eds-join
  swap lf-term-first@ eds@ eds-join eds-up ;
\ An application or projection, a binder (its body's range one less).
: eds-node ( t -- d )
  dup lf-term-tag@ dup lf-term-let-tag? if drop eds-let exit then
  >r dup lf-term-first@ eds@ swap lf-term-second@ eds@
  r> lf-term-binder-tag? if eds-under then eds-join eds-up ;
: eds-term-of ( t -- d ) dup lf-term-binary? if eds-node else eds-leaf then ;
: eds-stored ( t -- d ) lf-term-data@ 0= if -1 then ;
: eds-term-bad? ( t -- flag ) dup eds-term-of dup rot dup eds-stored >r eds-at ! r> <> ;
: eds-block ( n -- addr ) cells 1 max allocate throw ;
: term-data-sweep ( -- n )
  lf-term-count @ eds-block eds-cells !
  0 lf-term-count @ 0 ?do i lf-term-base + eds-term-bad? - loop
  eds-cells @ free throw ;

\ A compact tier: its own expressions in number order (a letE's body
\ record skipped), an input tier's below them by their own word. A tier
\ builds no metavariable, and refuses a bound variable past Lean's limit.
variable tds-tier
variable tds-first
: tds-at ( e -- addr ) tds-first @ - cells eds-cells @ + ;
: tds@ ( e -- d ) dup tds-first @ u< if tds-tier @ expr-data@ else tds-at @ then ;
: tds-level ( l -- bits )
  dup tds-tier @ level-tag@ case
    tag-level-param of drop lf-data-param-bit endof
    tag-level-succ of tds-tier @ level-a@ recurse endof
    tag-level-max of dup tds-tier @ level-a@ recurse swap tds-tier @ level-b@ recurse or endof
    tag-level-imax of dup tds-tier @ level-a@ recurse swap tds-tier @ level-b@ recurse or endof
    nip 0 swap endcase ;
: tds-const ( list -- d )
  tds-tier @ tier-tuples cons-at dup u32@ 0 swap rot 1 u32s + swap 0 ?do
    dup i u32s + u32@ tds-level rot or swap loop drop ;
: tds-a ( e -- e d ) dup tds-tier @ expr-a@ tds@ ;
: tds-b ( e -- e d ) dup tds-tier @ expr-b@ tds@ ;
: tds-let ( e -- d )
  tds-a >r tds-b >r tds-tier @ expr-body@ tds@ eds-under r> eds-join r> eds-join eds-up ;
: tds-binder ( e -- d ) tds-a >r tds-b nip eds-under r> swap eds-join eds-up ;
: tds-expr ( e -- d )
  dup tds-tier @ expr-tag@ dup let-tag? if drop tds-let exit then
  dup binder-tag? if drop tds-binder exit then
  case
    tag-bvar of tds-tier @ expr-a@ eds-bvar endof
    tag-sort of tds-tier @ expr-a@ tds-level endof
    tag-const of tds-tier @ expr-b@ tds-const endof
    tag-app of tds-a >r tds-b nip r> swap eds-join eds-up endof
    tag-proj of tds-a nip eds-up endof  tag-mdata of tds-a nip eds-up endof
    tag-nat of drop 0 endof  tag-str of drop 0 endof
    tag-fvar of drop lf-data-fvar-bit endof
    nip -1 swap endcase ;
\ No data is the word of range 2^20 - 1 in a tier (a bound variable at
\ Lean's limit).
: tds-word ( d -- d' ) dup -1 = if drop lf-data-unknown then ;
: tds-bad? ( e -- flag ) dup tds-expr dup rot dup tds-tier @ expr-data@ >r tds-at ! tds-word r> <> ;
: tds-sweep ( end e -- n )
  0 -rot begin 2dup u> while
    dup tds-bad? >r rot r> - -rot tds-tier @ expr-next repeat 2drop ;
: tier-data-sweep ( tier -- n )
  dup tds-tier ! tier-exprs dup cons-first @ dup tds-first ! swap cons-numbers
  dup tds-first @ - eds-block eds-cells ! swap tds-sweep
  eds-cells @ free throw ;
