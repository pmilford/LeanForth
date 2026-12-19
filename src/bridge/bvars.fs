\ Loose bound variables, as Lean 4.35.0's C++ substitutes, abstracts and
\ shifts them (kernel/instantiate.cpp 15-150, abstract.cpp, expr.cpp
\ 389-475): the externs expr-instantiate, expr-instantiate1,
\ expr-instantiate-rev, expr-instantiate-range, expr-instantiate-rev-range,
\ expr-abstract, expr-abstract-range, expr-lift-loose-bvars,
\ expr-lower-loose-bvars and expr-has-loose-bvar, each a replace or for each
\ walk of replace.fs with the C++'s step. Untrusted.
\
\ Counts: every argument borrowed (Lean's @[extern] signatures), the result
\ counted; an expression with nothing to change is given back itself.
\ Numbers: a substitution's length and a range's ends are Lean's usize; a
\ lift's or lower's start and distance and has_loose_bvar's index are the
\ C++'s unsigned (their low 32 bits), and an offset that overflows 32 bits
\ changes nothing below it, as the C++'s overflow tests do. A range whose
\ ends are not scalars, or reversed, or past the array, is the C++'s
\ internal panic ("invalid range for Expr.instantiateRange", ...RevRange).
\
\ lift ( e s d -- r ) and lower ( e s d -- r ) are lift_loose_bvars and
\ lower_loose_bvars of 32-bit s and d (public, for instantiate's callers).
\
\ Example (with a seed's Lean loaded and bound): (fun x => x) applied,
\   body arg expr-instantiate1     \ body with bvar 0 replaced by arg
\
\ State: none. Requires replace.fs.

base @ decimal
require ./replace.fs
require ./level.fs
require ../rt/nat.fs

bridge-open
lf-bridge-private set-current
: u32 ( u -- u' ) $ffffffff and ;
: var? ( e -- flag ) expr-kind dup k-fvar = swap k-mvar = or ;
: has-var? ( e -- flag ) dup has-fvar? swap has-mvar? or ;
\ The walk's start below the node, s + offset (walk-s, walk-off).
: start ( w -- s1 ) dup walk-s @ swap walk-off @ + ;
\ Nothing at or past the start (or the start overflows 32 bits): m kept.
: below? ( m w -- flag ) start dup $100000000 u< 0= if 2drop true exit then
  swap loose-bvar-range u< 0= ;
: from-start? ( m w -- flag ) start box swap bvar-idx nat-le ;
: at-start? ( m w -- flag ) start box swap bvar-idx nat-eq ;
: kept ( m w -- r true ) drop dup inc true ;
: plus ( x y -- z ) nat-add ;
: minus ( x y -- z ) nat-sub ;

\ ---- lift and lower: bvar i at or past the start becomes i + d or i - d
\ (walk-n d, walk-f the operation).
: moved ( m w -- r ) swap bvar-idx over walk-n @ box rot walk-f @ execute expr-mk-bvar ;
: shift-step ( m w -- r true | false )
  2dup below? if kept exit then over expr-kind k-bvar <> if 2drop false exit then
  2dup from-start? if moved true exit then 2drop false ;
: replacer ( xt -- w ) walk-new walk-offsets ;
: shift ( e s d xt -- r )
  2 pick 4 pick loose-bvar-range u< 0= 2 pick 0= or if 2drop drop dup inc exit then
  ['] shift-step replacer tuck walk-f ! tuck walk-n ! tuck walk-s ! walk-replace ;
lf-bridge set-current
: lift ( e s d -- r ) ['] plus shift ;
: lower ( e s d -- r ) ['] minus shift ;
lf-bridge-private set-current
: scalars? ( x y -- flag ) scalar? swap scalar? and ;
: u32s ( x y -- u u' ) unbox u32 swap unbox u32 swap ;
lf-rt set-current
\ lean_expr_lift_loose_bvars, lean_expr_lower_loose_bvars: e itself when s
\ or d is not a scalar (or, lowering, s < d).
: expr-lift-loose-bvars ( e s d -- r )
  2dup scalars? 0= if 2drop dup inc exit then u32s lift ;
: expr-lower-loose-bvars ( e s d -- r )
  2dup scalars? 0= if 2drop dup inc exit then
  2dup swap unbox swap unbox u< if 2drop dup inc exit then u32s lower ;

\ ---- instantiate: bvar off+k, k < n, becomes substitution k (or n-k-1,
\ reversed: walk-s 1) lifted by the offset; past them, bvar i becomes i - n.
lf-bridge-private set-current
: subst@ ( k w -- e ) dup walk-s @ if tuck walk-n @ swap - 1- swap then walk-subst @ swap cells + @ ;
: substituted ( k w -- r ) tuck subst@ 0 rot walk-off @ lift ;
: shifted ( m w -- r ) swap bvar-idx swap walk-n @ box nat-sub expr-mk-bvar ;
: inst-bvar ( m w -- r true | false )
  over bvar-idx scalar? 0= if shifted true exit then
  over bvar-idx unbox over walk-off @ - dup 0< if drop 2drop false exit then
  dup 2 pick walk-n @ u< if rot drop swap substituted else drop shifted then true ;
: inst-step ( m w -- r true | false )
  dup walk-off @ 2 pick loose-bvar-range u< 0= if kept exit then
  over expr-kind k-bvar = if inst-bvar exit then 2drop false ;
\ The walk with n substitutions at addr, rev 1 for reversed.
: inst-walk ( a n addr rev -- r )
  ['] inst-step replacer tuck walk-s ! tuck walk-subst ! tuck walk-n ! walk-replace ;
\ a itself when it has no loose bvar, or (forward only, as instantiate_core) n is 0;
\ instantiate_rev_core tests the bvars alone, so n = 0 reversed makes a copy.
: instantiate-core ( a n addr rev -- r )
  2 pick 0= over 0= and 4 pick has-loose-bvars? 0= or if 2drop drop dup inc exit then inst-walk ;
\ Both ends scalars, b <= e <= the array's size.
: in-range? ( b e subst -- flag )
  >r 2dup scalars? 0= if 2drop r> drop false exit then
  unbox swap unbox over u> 0= swap r> array-size u> 0= and ;
: range-cells ( b e subst -- n addr ) >r unbox swap unbox tuck - swap cells r> array-cptr + ;
: all-cells ( subst -- n addr ) dup array-size swap array-cptr ;
lf-rt set-current
: expr-instantiate ( a subst -- r ) all-cells 0 instantiate-core ;
: expr-instantiate-rev ( a subst -- r ) all-cells 1 instantiate-core ;
: expr-instantiate-range ( a b e subst -- r )
  3dup in-range? 0= if s" invalid range for Expr.instantiateRange" internal-panic then
  range-cells 0 instantiate-core ;
: expr-instantiate-rev-range ( a b e subst -- r )
  3dup in-range? 0= if s" invalid range for Expr.instantiateRevRange" internal-panic then
  range-cells 1 instantiate-core ;
\ lean_expr_instantiate1: the one substitution kept in the walk's walk-f.
: expr-instantiate1 ( a e -- r )
  over has-loose-bvars? 0= if drop dup inc exit then
  ['] inst-step replacer tuck walk-f ! dup walk-f over walk-subst ! 1 over walk-n ! walk-replace ;

\ ---- apply_beta (instantiate.cpp 167-196) of n arguments at addr, the
\ last first, preserve_data false and zeta true (instantiate_mvars.cpp's
\ only use): f borrowed, the result counted.
lf-bridge-private set-current
\ f applied to addr[m-1] .. addr[0] (mk_rev_app; f consumed).
: rev-app ( f m addr -- r )
  swap begin dup while 1- 2dup cells + @ dup inc 3 roll swap expr-mk-app -rot repeat 2drop ;
\ e's bvars below i replaced by the arguments from addr + (n - i) cells, applied to the rest.
: beta-rest ( e i n addr -- r ) >r over - >r r@ cells 2r@ drop + 0 instantiate-core r> r> rev-app ;
defer beta ( e i n addr -- r )
: beta-lam ( e i n addr -- r )
  2 pick 1+ 2 pick < if >r >r 1+ swap binding-body swap r> r> beta exit then
  rot drop >r >r binding-body r> r> 0 instantiate-core ;
: beta-let ( e i n addr -- r )
  2>r >r dup let-body swap let-value expr-instantiate1 dup r> 2r> beta swap dec ;
: beta-mdata ( e i n addr -- r ) >r >r >r mdata-expr r> r> r> beta ;
: (beta) ( e i n addr -- r )
  3 pick expr-kind dup k-lam = if drop beta-lam exit then
  dup k-let = if drop beta-let exit then k-mdata = if beta-mdata exit then beta-rest ;
' (beta) is beta
lf-bridge set-current
: apply-beta ( f n addr -- r ) over 0= if 2drop dup inc exit then 0 -rot beta ;

\ ---- abstract: an fvar or mvar of the substitution, the last first,
\ becomes bvar offset + n - i - 1.
lf-bridge-private set-current
: same-var? ( m v -- flag )
  2dup ['] expr-kind 2each = if ['] fvar-name 2each name= else 2drop false then ;
\ i + 1 for the last substitution i that is m's variable, else 0.
: var-index ( m w -- k )
  dup walk-n @ begin dup while 1-
    2dup cells swap walk-subst @ + @ 3 pick swap same-var? if nip nip 1+ exit then
  repeat nip nip ;
: abs-step ( m w -- r true | false )
  over has-var? 0= if kept exit then over var? 0= if 2drop false exit then
  tuck var-index ?dup 0= if drop false exit then
  negate over walk-n @ + swap walk-off @ + box expr-mk-bvar true ;
: abstract-core ( e n subst -- r )
  2 pick has-var? 0= if 2drop dup inc exit then
  array-cptr ['] abs-step replacer tuck walk-subst ! tuck walk-n ! walk-replace ;
lf-rt set-current
: expr-abstract ( e subst -- r ) dup array-size swap abstract-core ;
\ lean_expr_abstract_range: the first min(n, size) (all when n is not a scalar).
: expr-abstract-range ( e n subst -- r )
  over scalar? if swap unbox over array-size min else nip dup array-size then swap abstract-core ;

\ ---- has_loose_bvar: a for each walk until bvar i + offset is met (walk-n).
lf-bridge-private set-current
: probe-step ( e w -- flag )
  dup walk-n @ if 2drop false exit then 2dup below? if 2drop false exit then
  over expr-kind k-bvar = if 2dup at-start? if dup walk-n on then then 2drop true ;
lf-rt set-current
: expr-has-loose-bvar ( e i -- u8 )
  dup scalar? 0= if 2drop 0 exit then over has-loose-bvars? 0= if 2drop 0 exit then
  unbox u32 ['] probe-step walk-new walk-offsets walk-partial tuck walk-s ! walk-each 0<> 1 and ;
bridge-close
base !
