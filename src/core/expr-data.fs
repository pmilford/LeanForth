\ Lean's node data (Expr.Data, Lean/Expr.lean 122-160; the kernel's
\ lean_expr_mk_data and lean_expr_mk_app_data, expr.cpp 104-125): what a
\ term node keeps about the whole term below it, computed once when the
\ node is made, from its children's, and read in constant time. One
\ 32-bit word, laid out as the upper half of Lean's 64-bit Expr.Data (its
\ lower half is the hash, which LeanForth computes from a record's fields
\ instead: core/terms.fs, compact-tier.fs; ADR 0022):
\   bits 0-7    approxDepth: a leaf 0, a node one more than its deepest
\               child, saturating at 255 (expr.cpp 106, 121)
\   bit 8       hasFVar: a free variable occurs
\   bit 9       hasExprMVar: a term metavariable occurs
\   bit 10      hasLevelMVar: a level metavariable occurs (in a Sort's
\               level or a constant's universe arguments)
\   bit 11      hasLevelParam: a universe parameter occurs, likewise
\   bits 12-31  looseBVarRange: one more than the largest loose bound
\               variable index, or 0
\ A flag means "occurs at all": a metavariable counts whether or not it
\ is assigned, as in Lean, and nothing is read through an assignment.
\ LeanForth's one addition is "no data", the word lf-data-unknown (the
\ range all ones, every other bit 0), for a node whose facts cannot be
\ known when it is made: a form LeanForth does not support, a level or
\ reference that is not valid then, a range of 2^20 - 1 or more (Lean
\ panics past 2^20 - 1), and every node above one. Readers ask
\ lf-data-known? before any other fact.
\ Both term stores build their words with these words: the compact tier
\ (compact-levels.fs, compact-exprs.fs) and the term store (terms.fs,
\ with core/constant-term-boundary.fs's leaves), so that an input node
\ and an equal store node carry one word. The layout is part of the
\ snapshot format (import/snapshot-tier.fs, tier-version 2).
\ Interface: lf-data-depth-max lf-data-fvar-bit lf-data-expr-mvar-bit
\ lf-data-level-mvar-bit lf-data-param-bit lf-data-mvar-bits
\ lf-data-flags lf-data-ranges lf-data-unknown; readers lf-data-loose
\ lf-data-depth lf-data-known? lf-data-fvar? lf-data-params?
\ lf-data-expr-mvar? lf-data-level-mvar? lf-data-mvar? ( data -- x );
\ builders lf-data ( range flags -- data ), lf-data-bvar ( index -- data
\ ), lf-data-merge ( d1 d2 -- d ), lf-data-deeper lf-data-lower
\ lf-data-shallower lf-data-over ( d -- d' ), lf-data-pair ( d1 d2
\ binder? -- d ), lf-data-let ( value lam -- d ).
\ Example (the application f #0 of a free variable f to a loose #0):
\   0 lf-data-fvar-bit lf-data  0 lf-data-bvar  false lf-data-pair
\   dup lf-data-loose . dup lf-data-fvar? . lf-data-depth .   \ 1 -1 1
\ State: none; the words only compute. Requires lib/macro.fs. Portable
\ Forth-2012 (its number prefixes, so any BASE loads it): every word
\ fits 32 bits, and no reader compares whole words by sign.

require ../lib/macro.fs

#255 constant lf-data-depth-max
$100 constant lf-data-fvar-bit
$200 constant lf-data-expr-mvar-bit
$400 constant lf-data-level-mvar-bit
$800 constant lf-data-param-bit
$600 constant lf-data-mvar-bits   \ either metavariable bit: Lean's hasMVar
$F00 constant lf-data-flags
#12 constant lf-data-range-shift
1 #20 lshift constant lf-data-ranges   \ the ranges a word holds
lf-data-ranges 1- lf-data-range-shift lshift constant lf-data-unknown

\ Readers.
macro: lf-data-loose ( data -- range )
  lf-data-range-shift rshift lf-data-ranges 1- and ;macro
macro: lf-data-depth ( data -- depth ) lf-data-depth-max and ;macro
macro: lf-data-known? ( data -- flag ) lf-data-loose lf-data-ranges 1- <> ;macro
macro: lf-data-fvar? ( data -- flag ) lf-data-fvar-bit and 0<> ;macro
macro: lf-data-params? ( data -- flag ) lf-data-param-bit and 0<> ;macro
: lf-data-expr-mvar? ( data -- flag ) lf-data-expr-mvar-bit and 0<> ;
: lf-data-level-mvar? ( data -- flag ) lf-data-level-mvar-bit and 0<> ;
: lf-data-mvar? ( data -- flag ) lf-data-mvar-bits and 0<> ;

\ A leaf's word: a range below 2^20 - 1 and flags (bits of
\ lf-data-flags), depth 0.
: lf-data ( range flags -- data ) swap lf-data-range-shift lshift or ;
\ A bound variable's: its index plus one; no data from index 2^20 - 2 on
\ (compared before 1+, which would wrap at 2^32 - 1 on a 32-bit host).
: lf-data-bvar ( index -- data )
  dup lf-data-ranges 2 - u< if 1+ 0 lf-data else drop lf-data-unknown then ;
\ Two known words as one: the larger range, either's flags, the larger
\ depth (Lean's mkAppData without the hash and the extra level).
macro: lf-data-ranges-max ( d1 d2 -- bits )
  lf-data-loose swap lf-data-loose max lf-data-range-shift lshift ;macro
macro: lf-data-depths-max ( d1 d2 -- depth ) lf-data-depth swap lf-data-depth max ;macro
: lf-data-merge ( d1 d2 -- d )
  2dup or lf-data-flags and >r 2dup lf-data-depths-max >r lf-data-ranges-max r> or r> or ;
\ One level deeper, saturating at 255; one level shallower (a depth of 0
\ stays 0); a binder's body seen from outside it (its range less one,
\ never below 0). Each of a known word.
macro: lf-data-deeper ( d -- d' ) dup lf-data-depth lf-data-depth-max u< if 1+ then ;macro
: lf-data-shallower ( d -- d' ) dup lf-data-depth if 1- then ;
: lf-data-lower ( d -- d' )
  dup lf-data-loose if 1 lf-data-range-shift lshift - then ;
\ A binary node's word from its children's (the second a binder's body
\ when binder? is true): no data when either has none.
macro: lf-data-both-known? ( d1 d2 -- flag ) lf-data-known? swap lf-data-known? and ;macro
: lf-data-pair ( d1 d2 binder? -- data )
  >r 2dup lf-data-both-known? 0= if 2drop r> drop lf-data-unknown exit then
  r> if lf-data-lower then lf-data-merge lf-data-deeper ;
\ A let's, as Lean's letE: its value's, type's and body's (the body seen
\ from outside its binder), one deeper than the deepest, from the value's
\ word and that of the lambda fun x : T => b holding type and body
\ (lf-data-pair of the two as a binder, one deeper than they are).
: lf-data-let ( value lam -- data ) lf-data-shallower false lf-data-pair ;
\ A node over one child (a projection's or an mdata's, as Lean's mkData
\ of .proj and .mdata): its child's facts, one level deeper; no data
\ when the child has none.
: lf-data-over ( d -- d' ) 0 swap false lf-data-pair ;
