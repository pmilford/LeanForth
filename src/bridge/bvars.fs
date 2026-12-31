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
\ abstract-cells ( e n addr -- r ) is expr-abstract of the n variables in the
\ cells at addr (lctx.fs's telescopes are parts of an Array).
\
\ Example (with a seed's Lean loaded and bound): (fun x => x) applied,
\   body arg expr-instantiate1     \ body with bvar 0 replaced by arg
\
\ State: none. Requires replace.fs.

base @ decimal
require ./replace.fs
require ./level.fs
require ../rt/nat.fs
require ../lib/u32.fs

bridge-open
lf-bridge-private set-current
: has-var? ( e -- flag ) dup has-fvar? swap has-mvar? or ;
\ The walk's start below the node, s + offset (walk-s, walk-off).
: start ( w -- s1 ) dup walk-s @ swap walk-off @ + ;
\ Nothing at or past the start (or the start overflows 32 bits): m kept.
: below? ( m w -- flag ) start dup u32-mask u> if 2drop true exit then
  swap loose-bvar-range u< 0= ;
: from-start? ( m w -- flag ) start box swap bvar-idx nat-le ;
: at-start? ( m w -- flag ) start box swap bvar-idx nat-eq ;
: kept ( m w -- r true ) drop dup inc true ;
: plus ( x y -- z ) nat-add ;
: minus ( x y -- z ) nat-sub ;

\ ---- lift and lower: bvar i at or past the start becomes i + d or i - d
\ (walk-n d, walk-f the operation).
: moved ( m w -- r ) {: m w :} m bvar-idx w walk-n @ box w walk-f @ execute expr-mk-bvar ;
: shift-step ( m w -- r true | false )
  2dup below? if kept exit then over expr-kind k-bvar <> if 2drop false exit then
  2dup from-start? if moved true exit then 2drop false ;
: replacer ( xt -- w ) walk-new walk-offsets ;
\ The step's parameters: start s, count n and x (the shift's operation, or the
\ substitution's address) in walk-f.
: walk-sets ( s n x w -- w ) tuck walk-f ! tuck walk-n ! tuck walk-s ! ;
: shift ( e s d xt -- r ) {: e s d xt :}
  s e loose-bvar-range u< 0= d 0= or if e dup inc exit then
  e s d xt ['] shift-step replacer walk-sets walk-replace ;
lf-bridge set-current
: lift ( e s d -- r ) ['] plus shift ;
: lower ( e s d -- r ) ['] minus shift ;
lf-bridge-private set-current
: scalars? ( x y -- flag ) scalar? swap scalar? and ;
: both-u32 ( x y -- u u' ) unbox u32-mask and swap unbox u32-mask and swap ;
lf-rt set-current
\ lean_expr_lift_loose_bvars, lean_expr_lower_loose_bvars: e itself when s
\ or d is not a scalar (or, lowering, s < d).
: expr-lift-loose-bvars ( e s d -- r )
  2dup scalars? 0= if 2drop dup inc exit then both-u32 lift ;
: expr-lower-loose-bvars ( e s d -- r )
  2dup scalars? 0= if 2drop dup inc exit then
  2dup swap unbox swap unbox u< if 2drop dup inc exit then both-u32 lower ;

\ ---- instantiate: bvar off+k, k < n, becomes substitution k (or n-k-1,
\ reversed: walk-s 1) lifted by the offset; past them, bvar i becomes i - n.
lf-bridge-private set-current
: subst@ ( k w -- e )
  dup walk-s @ if tuck walk-n @ swap - 1- swap then walk-f @ swap cells + @ ;
: substituted ( k w -- r ) {: k w :} k w subst@ 0 w walk-off @ lift ;
: shifted ( m w -- r ) swap bvar-idx swap walk-n @ box nat-sub expr-mk-bvar ;
: inst-bvar ( m w -- r true | false ) {: m w :}
  m bvar-idx scalar? 0= if m w shifted true exit then
  m bvar-idx unbox w walk-off @ - {: k :}  k 0< if false exit then
  k w walk-n @ u< if k w substituted else m w shifted then true ;
: inst-step ( m w -- r true | false )
  dup walk-off @ 2 pick loose-bvar-range u< 0= if kept exit then
  over expr-kind k-bvar = if inst-bvar exit then 2drop false ;
\ The walk with n substitutions at addr, rev 1 for reversed.
: inst-walk ( a n addr rev -- r ) -rot ['] inst-step replacer walk-sets walk-replace ;
\ a itself when it has no loose bvar, or (forward only, as instantiate_core) n is 0;
\ instantiate_rev_core tests the bvars alone, so n = 0 reversed makes a copy.
: instantiate-core ( a n addr rev -- r ) {: a n addr rev :}
  n 0= rev 0= and a has-loose-bvars? 0= or if a dup inc exit then a n addr rev inst-walk ;
\ Both ends scalars, b <= e <= the array's size.
: in-range? ( b e subst -- flag )
  >r 2dup scalars? 0= if 2drop r> drop false exit then
  unbox swap unbox over u> 0= swap r> array-size u> 0= and ;
: range-cells ( b e subst -- n addr )
  >r unbox swap unbox tuck - swap cells r> array-cptr + ;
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
\ lean_expr_instantiate1: the one substitution kept in the walk's walk-subst cell.
: expr-instantiate1 ( a e -- r )
  over has-loose-bvars? 0= if drop dup inc exit then
  0 1 rot ['] inst-step replacer tuck walk-subst !
  dup walk-subst swap walk-sets walk-replace ;

\ ---- apply_beta (instantiate.cpp 167-196) of n arguments at addr, the
\ last first, preserve_data false and zeta true (instantiate_mvars.cpp's
\ only use): f borrowed, the result counted.
lf-bridge-private set-current
\ f applied to addr[m-1] .. addr[0] (mk_rev_app; f consumed).
: rev-app ( f m addr -- r ) {: addr :}
  begin dup while 1- swap over cells addr + @ dup inc expr-mk-app swap repeat drop ;
\ e's bvars below i replaced by the arguments from addr + (n - i) cells, applied
\ to the rest.
: beta-rest ( e i n addr -- r ) {: e i n addr :}
  e i  n i - cells addr +  0 instantiate-core  n i - addr rev-app ;
defer beta ( e i n addr -- r )
: beta-lam ( e i n addr -- r ) {: e i n addr :}
  i 1+ n < if e binding-body i 1+ n addr beta exit then
  e binding-body n addr 0 instantiate-core ;
: beta-let ( e i n addr -- r ) {: e i n addr :}
  e let-body e let-value expr-instantiate1 dup i n addr beta swap dec ;
: beta-mdata ( e i n addr -- r ) {: e i n addr :} e mdata-expr i n addr beta ;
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
: var-index ( m w -- k ) {: m w :}
  w walk-n @ begin dup while
    1- dup cells w walk-f @ + @ m swap same-var? if 1+ exit then repeat ;
: abs-step ( m w -- r true | false )
  over has-var? 0= if kept exit then over local-var? 0= if 2drop false exit then
  tuck var-index ?dup 0= if drop false exit then
  negate over walk-n @ + swap walk-off @ + box expr-mk-bvar true ;
lf-bridge set-current
: abstract-cells ( e n addr -- r )
  2 pick has-var? 0= if 2drop dup inc exit then
  0 -rot ['] abs-step replacer walk-sets walk-replace ;
lf-rt set-current
: expr-abstract ( e subst -- r ) all-cells abstract-cells ;
\ lean_expr_abstract_range: the first min(n, size) (all when n is not a scalar).
: expr-abstract-range ( e n subst -- r )
  over scalar? if swap unbox over array-size min else nip dup array-size then
  swap array-cptr abstract-cells ;

\ ---- has_loose_bvar: a for each walk until bvar i + offset is met (walk-n).
lf-bridge-private set-current
: probe-step ( e w -- flag )
  dup walk-n @ if 2drop false exit then 2dup below? if 2drop false exit then
  over expr-kind k-bvar = if 2dup at-start? if dup walk-n on then then 2drop true ;
lf-rt set-current
: expr-has-loose-bvar ( e i -- u8 )
  dup scalar? 0= if 2drop 0 exit then over has-loose-bvars? 0= if 2drop 0 exit then
  unbox u32-mask and ['] probe-step walk-new walk-offsets walk-partial
  tuck walk-s ! walk-each 0<> 1 and ;
bridge-close
base !
