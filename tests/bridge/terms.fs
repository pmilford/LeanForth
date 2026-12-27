\ Unit tests of src/bridge/expr.fs, level.fs, bvars.fs, eq.fs, lt.fs and replace.fs: each
\ extern on small terms whose results Lean's documentation fixes (instantiate's bvar i to
\ subst[i], the rev forms' to subst[n-1-i], lift and lower above s, abstract's fvar to the
\ bvar of its index, eqv not comparing binder info and equal comparing it, mk_max's and
\ mk_imax's simplifications), the update words giving the node itself, the internal panics
\ of a bad range, arguments that are not scalars, the walks' closures (BridgeTest.swapNat,
\ isConstApp and step of the seed), stack effects and counts (every block freed). The
\ differential test (run-bridge.py) compares the same functions with Lean's C++ on 254 terms.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
: ex= ( e e' -- flag ) 2dup expr-equal >r dec dec r> 0<> ;
: lv= ( l l' -- flag ) 2dup level-eq >r dec dec r> 0<> ;
: c-A ( -- e ) s" A" cst ;   : c-B ( -- e ) s" B" cst ;   : c-T ( -- e ) s" T" cst ;
: ab ( -- a ) c-A c-B 2 exprs ;
\ An extern of borrowed arguments run on owned ones: ( e x xt -- r ), ( e x y xt -- r ).
: on2 ( e x xt -- r ) >r 2dup r> execute >r dec dec r> ;
: on3 ( e x y xt -- r ) >r 3dup r> execute >r dec dec dec r> ;
: on4 ( e x y z xt -- r ) >r 2over 2over r> execute >r dec dec dec dec r> ;

\ ---- instantiate and its forms
T{ 0 bv ab ' expr-instantiate on2 c-A ex= -> true }T
T{ 1 bv ab ' expr-instantiate on2 c-B ex= -> true }T
T{ 2 bv ab ' expr-instantiate on2 0 bv ex= -> true }T           \ above: lowered by n
T{ 0 bv ab ' expr-instantiate-rev on2 c-B ex= -> true }T
T{ c-T 0 bv lam ab ' expr-instantiate on2 c-T 0 bv lam ex= -> true }T   \ bound: kept
T{ c-T 1 bv lam ab ' expr-instantiate on2 c-T c-A lam ex= -> true }T
T{ 0 bv c-A ' expr-instantiate1 on2 c-A ex= -> true }T
T{ 1 bv c-A ' expr-instantiate1 on2 0 bv ex= -> true }T
T{ 0 bv 1 box 2 box ab ' expr-instantiate-range on4 c-B ex= -> true }T
T{ 0 bv 0 box 2 box ab ' expr-instantiate-rev-range on4 c-B ex= -> true }T
T{ 0 bv 2 box 1 box ab ' expr-instantiate-range ' on4 catch nip nip nip nip nip -> rt-internal-panic }T
T{ 0 bv 0 box 3 box ab ' expr-instantiate-rev-range ' on4 catch nip nip nip nip nip -> rt-internal-panic }T
s" 99999999999999999999" cstr-to-nat constant huge
: huge+ ( -- n ) huge dup inc ;   \ a counted reference, for a word that lets it go
T{ 0 bv 0 box huge ab ' expr-instantiate-range ' on4 catch nip nip nip nip nip -> rt-internal-panic }T
: shared-c ( -- e ) c-A dup dup inc app ;    \ A A, its argument shared
T{ s" x" fv dup dup inc app ab ' expr-instantiate on2 dup dup app-fn swap app-arg = swap dec -> true }T
T{ 0 bv ab ' expr-instantiate ' on2 rs-checked c-A ex= -> true }T

\ ---- lift, lower, has-loose-bvar
T{ 0 bv 0 box 2 box ' expr-lift-loose-bvars on3 2 bv ex= -> true }T
T{ c-T 0 bv lam 0 box 2 box ' expr-lift-loose-bvars on3 c-T 0 bv lam ex= -> true }T
T{ 3 bv 1 box 1 box ' expr-lower-loose-bvars on3 2 bv ex= -> true }T
T{ 3 bv 2 box 1 box ' expr-lower-loose-bvars on3 2 bv ex= -> true }T
: kept? ( e s d xt -- flag ) 3 pick dup inc >r on3 dup r@ = swap dec r> dec ;
T{ 3 bv 2 box 2 box ' expr-lower-loose-bvars kept? -> false }T
T{ 3 bv 0 box 5 box ' expr-lower-loose-bvars kept? -> true }T     \ s < d: itself
T{ 3 bv huge+ 1 box ' expr-lift-loose-bvars kept? -> true }T        \ not scalars: itself
T{ 3 bv 0 box huge+ ' expr-lower-loose-bvars kept? -> true }T
T{ c-A 0 box 1 box ' expr-lift-loose-bvars kept? -> true }T        \ no loose bvars
: loose? ( e i -- u8 ) box ['] expr-has-loose-bvar on2 ;
T{ c-T 1 bv lam 0 loose? c-T 1 bv lam 1 loose? -> 1 0 }T
T{ c-T 2 bv lam 1 loose? c-A 0 loose? -> 1 0 }T
T{ c-T 3 bv lam 1 loose? -> 0 }T                       \ bvar 2 loose, not bvar 1
T{ 0 bv huge+ ' expr-has-loose-bvar on2 -> 0 }T

\ ---- abstract
: xy ( -- a ) s" x" fv s" y" fv 2 exprs ;
T{ s" x" fv xy ' expr-abstract on2 1 bv ex= -> true }T   \ xs[i] to bvar n-1-i
T{ s" y" fv xy ' expr-abstract on2 0 bv ex= -> true }T
T{ c-T s" y" fv lam xy ' expr-abstract on2 c-T 1 bv lam ex= -> true }T
T{ s" y" fv 1 box xy ' expr-abstract-range on3 s" y" fv ex= -> true }T   \ the first one only
T{ s" x" fv 1 box xy ' expr-abstract-range on3 0 bv ex= -> true }T
T{ s" y" fv huge+ xy ' expr-abstract-range on3 0 bv ex= -> true }T        \ not a scalar: all
T{ s" z" mv s" z" mv 1 exprs ' expr-abstract on2 0 bv ex= -> true }T     \ an mvar too

\ ---- apply-beta ( f n addr -- r ): f borrowed, the arguments the last first
: beta ( f a -- r ) 2dup dup array-size swap array-cptr apply-beta >r dec dec r> ;
T{ c-T s" F" cst 0 bv app lam c-A 1 exprs beta s" F" cst c-A app ex= -> true }T
T{ c-T c-T 1 bv lam lam ab beta c-B ex= -> true }T   \ fun x y => x to B A (the last first): B
T{ s" F" cst ab beta s" F" cst c-B app c-A app ex= -> true }T   \ not a lambda: applied
T{ c-A 0 exprs beta c-A ex= -> true }T
: let0 ( b -- e ) >r s" y" nm c-T c-A r> 0 expr-mk-let ;
T{ c-T 0 bv lam let0 c-B 1 exprs beta c-B ex= -> true }T   \ zeta, then the lambda
T{ 0 box c-T 0 bv lam expr-mk-mdata c-A 1 exprs beta c-A ex= -> true }T   \ through mdata

\ ---- eqv and equal: binder info compared by equal only, binder names by neither
: lam-i ( t b -- e ) >r >r s" y" nm r> r> 1 expr-mk-lambda ;
T{ c-T 0 bv lam c-T 0 bv lam-i ' expr-eqv on2 -> 1 }T
T{ c-T 0 bv lam c-T 0 bv lam-i ' expr-equal on2 -> 0 }T
T{ c-T 0 bv lam c-T 0 bv lam ' expr-equal on2 -> 1 }T
T{ c-A c-B ' expr-eqv on2 -> 0 }T
T{ c-A 0 bv lam c-B 0 bv lam ' expr-eqv on2 -> 0 }T          \ domains differ
\ e' given e's data (a hash collision), so that the comparison reaches the children.
: forge-data ( e e' -- e e' ) over expr-data over dup ctor-num-objs cells rot ctor-set-uint64 ;
T{ c-A 0 bv lam c-B 0 bv lam forge-data ' expr-eqv on2 -> 0 }T
T{ s" s" str-lit s" s" str-lit ' expr-eqv on2 -> 1 }T          \ two objects, one text
T{ s" sa" str-lit s" sb" str-lit forge-data ' expr-eqv on2 -> 0 }T
T{ 7 nat-lit s" t" str-lit forge-data ' expr-eqv on2 -> 0 }T
T{ 5 nat-lit 5 nat-lit ' expr-eqv on2 s" s" str-lit s" t" str-lit ' expr-eqv on2 -> 1 0 }T
T{ shared-c dup dup ' expr-eqv rs-checked swap dec -> 1 }T

\ ---- lt and quick-lt: a strict order
T{ 0 bv 1 bv ' expr-lt on2 1 bv 0 bv ' expr-lt on2 -> 1 0 }T
T{ c-A c-A ' expr-lt on2 c-A c-A ' expr-quick-lt on2 -> 0 0 }T
T{ c-A c-B ' expr-quick-lt on2 c-B c-A ' expr-quick-lt on2 + -> 1 }T
T{ c-A 0 bv ' expr-lt on2 0 bv c-A ' expr-lt on2 -> 0 1 }T     \ by kind first

\ ---- levels: equality, mk_max and mk_imax
: pu ( -- l ) s" u" param ;   : pv ( -- l ) s" v" param ;
T{ zero zero ' level-eq on2 pu pu ' level-eq on2 pu pv ' level-eq on2 -> 1 1 0 }T
T{ zero succ zero ' level-eq on2 -> 0 }T
T{ zero pu mk-max pu lv= -> true }T
T{ pu succ pu mk-max pu succ lv= -> true }T
T{ zero succ zero succ succ mk-max zero succ succ lv= -> true }T     \ explicit: the deeper
T{ pu pu pv level-mk-max mk-max pu pv level-mk-max lv= -> true }T   \ u inside max u v
T{ pu zero mk-imax zero lv= -> true }T
T{ pu pv succ mk-imax pu pv succ mk-max lv= -> true }T               \ never zero: max
T{ zero pu mk-imax pu lv= -> true }T
T{ pu pv mk-imax pu pv level-mk-imax lv= -> true }T
T{ pu pv 0 level-lt? pv pu 0 level-lt? -> true false }T
T{ zero pu 0 level-lt? pu zero 0 level-lt? -> true false }T

\ ---- update words: the node itself when no child changed
: upd? ( e r -- flag ) 2dup = >r dec dec r> ;
T{ c-T 0 bv lam dup dup binding-domain dup inc over binding-body dup inc update-binding upd? -> true }T
T{ c-A c-B app dup dup app-fn dup inc c-A update-app upd? -> false }T
T{ c-A c-B app dup dup app-fn dup inc over app-arg dup inc update-app upd? -> true }T
T{ s" P" nm 0 box c-A expr-mk-proj dup dup proj-expr dup inc update-proj upd? -> true }T

\ ---- replace-expr, find-expr, find-ext-expr with Lean closures
lean' BridgeTest.swapNat constant 'swap-nat
lean' BridgeTest.isConstApp._boxed constant 'const-app?
lean' BridgeTest.step._boxed constant 'step
: closure ( xt -- c ) 1 0 alloc-closure ;
T{ s" Nat" cst 0 bv app 'swap-nat closure swap ' replace-expr on2
   s" Int" cst s" y" fv app ex= -> true }T
T{ c-A 'swap-nat closure swap ' replace-expr on2 c-A ex= -> true }T
: found ( opt -- x true | false ) option-val ;
\ opt's value equal to e (consumed), and found; false when opt is none.
: found= ( opt e -- flag true | false ) swap found if ex= true else dec false then ;
T{ 'const-app? closure c-T s" F" cst c-A app lam ' find-expr on2 s" F" cst c-A app found= -> true true }T
T{ 'const-app? closure c-A ' find-expr on2 found -> false }T
T{ 'step closure c-T s" C" cst lam ' find-ext-expr on2 found -> false }T    \ a lambda: done
T{ 'step closure s" F" cst c-T c-A lam app ' find-ext-expr on2 s" F" cst found= -> true true }T

\ ---- each allocation refused in turn (heap-throw-sweep): the walks' records and memos give
\ the answer or the out-of-memory panic, never another; the counts are the calls'
\ allocations (2026-12-19). Inputs are made before the sweeps.
: fz-fz ( -- e ) 0 bv s" F" cst swap app dup dup inc app ;   \ (F #0) (F #0), the argument shared
fz-fz constant in-1   fz-fz constant in-2   c-A constant in-a
s" F" cst c-A app dup dup inc app constant fa-fa
: fa-fa? ( r -- flag ) dup fa-fa expr-equal swap dec 0<> ;
: one? ( u8 -- flag ) 1 = ;   : zero? ( u8 -- flag ) 0= ;
: inst-run ( -- r ) in-1 in-a expr-instantiate1 ;
: loose-run ( -- u8 ) in-1 0 box expr-has-loose-bvar ;
: eqv-run ( -- u8 ) in-1 in-2 expr-eqv ;
: lt-run ( -- u8 ) in-1 in-2 expr-lt ;
'swap-nat closure constant swap-c
s" Nat" cst 0 bv app dup dup inc app constant in-nat
: replace-run ( -- r ) swap-c in-nat replace-expr ;
: int-y? ( r -- flag ) s" Int" cst s" y" fv app dup dup inc app ex= ;
T{ ' inst-run ' fa-fa? rt-internal-panic heap-throw-sweep -> 3 0 }T
T{ ' loose-run ' one? rt-internal-panic heap-throw-sweep -> 3 0 }T
T{ ' eqv-run ' one? rt-internal-panic heap-throw-sweep -> 3 0 }T
T{ ' lt-run ' zero? rt-internal-panic heap-throw-sweep -> 3 0 }T
T{ ' replace-run ' int-y? rt-internal-panic heap-throw-sweep -> 3 0 }T

\ ---- const-first: the first name that fits, of two, and below binders; none fits.
: h-name? ( name -- flag ) name-last string-text drop c@ [char] h = ;
: first-h ( e -- c-addr u ) ['] h-name? const-first dup if name-last string-text else 0 then ;
: is-h ( e c-addr u -- flag ) rot first-h compare 0= ;
T{ s" f" cst s" h1" cst app s" h2" cst app s" h1" is-h  s" h2" cst s" h1" cst app s" h2" is-h
   s" T" cst s" h1" cst s" h2" cst lam lam s" h1" is-h -> true true true }T
T{ s" f" cst s" g" cst app first-h  0 bv first-h -> 0 0 0 0 }T

\ ---- every block given back
: run-inst ( -- ) c-T 1 bv lam 0 bv app ab ['] expr-instantiate on2 dec ;
: run-eq ( -- ) shared-c c-T over dup inc lam ['] expr-equal on2 drop ;
: run-replace ( -- ) 'swap-nat closure s" Nat" cst dup dup inc app ['] replace-expr on2 dec ;
: run-find ( -- ) 'const-app? closure shared-c ['] find-expr on2 dec ;
run-inst run-eq run-replace run-find
T{ ' run-inst leaked-by ' run-eq leaked-by -> 0 0 }T
T{ ' run-replace leaked-by ' run-find leaked-by -> 0 0 }T
bye
