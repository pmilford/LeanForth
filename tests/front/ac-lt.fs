\ Unit tests of ACLt (src/front/ac-lt.fs; Lean 4.35.0's Meta/ACLt.lean),
\ by the classes of docs/development/TEST_COVERAGE_REVIEW.md: ctorWeight
\ between constructors, both ways; lexSameCtor of each constructor (bound
\ and free variables, sorts of both forms, constants, number and string
\ literals, projections, applications by head, count and arguments with
\ an instance argument skipped, binders, lets); annotations taken off;
\ reduce by mode (a closed beta redex reduced, one with a loose bound
\ variable kept, none in mode none); every refusal unsupported, never
\ false (two different metavariables, a level metavariable, two sort
\ forms, a free variable the context lacks); two literals longer than a
\ cell by their limbs; the mode put back after a call and after a throw; simp's use
\ (a perm theorem rewriting only to a smaller term) is tested in
\ tests/front/tactics/simp-1/test.fs. Every T{ }T checks the data stack's
\ depth. Nothing here checks or accepts a theorem.
include ../support/heap-watch.fs
require ../support/tester.fs
include ../support/meta-sweeps.fs
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" ac-lt: not made" ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
nat s" a" binder constant a   nat s" b" binder constant b
nat nat nat lf-term-pi lf-made! lf-term-pi lf-made! s" k" binder constant k
: k2 ( x y -- e ) >r k swap lf-mk-app r> lf-mk-app ;
: lt ( a b -- flag ) lf-ac-reduce-none lf-ac-lt ;
: lt-simple ( a b -- flag ) lf-ac-reduce-simple lf-ac-lt ;
: refused ( a b -- outcome | flag ) ['] lt catch ?dup if nip nip lf-meta-outcome then ;
: both ( a b -- ab ba ) 2dup lt -rot swap lt ;
: bvar ( i -- t ) lf-term-bvar drop ;
: lam ( type body -- t ) lf-term-lam lf-made! ;
: pi ( type body -- t ) lf-term-pi lf-made! ;
: nlit ( u -- t ) lf-nat-lit made ;   \ a raw literal
: slit ( c-addr u -- t ) lf-str-new made drop ;
: const ( c-addr u -- t ) lf-mk-const0 ;
: sort ( n -- t ) lf-term-sort drop ;
: ssort ( level -- t ) lf-term-symbolic-sort drop ;
: proj ( e i -- t ) >r s" Prod" lfa-intern r> lf-proj-of made ;
: let ( v type body -- t ) lam false lf-let-make drop ;

\ ---- ctorWeight: a lighter constructor is below (bvar 0, fvar 1, mvar
\ 2, sort 3, const 4, lit 5, proj 7, app 8, lam 9, forallE 10, letE 11).
nat 0 lf-mvar-new made constant m1   nat 0 lf-mvar-new made constant m2
T{ 0 bvar a both -> true false }T
T{ a m1 both -> true false }T
T{ m1 1 sort both -> true false }T
T{ 1 sort s" Nat" const both -> true false }T
T{ s" Nat" const 3 nlit both -> true false }T
T{ 3 nlit a 0 proj both -> true false }T
T{ a 0 proj a a k2 both -> true false }T
T{ a a k2 nat a lam both -> true false }T
T{ nat a lam nat a pi both -> true false }T
T{ nat a pi a nat a let both -> true false }T
\ A child of b at least a: a is below (someChildGe), whatever the weights.
T{ nat a lam dup b k2 both -> true false }T
\ ---- lexSameCtor.
T{ 0 bvar 1 bvar both -> true false }T
T{ a b both -> true false }T          \ the older local first
T{ a a lt -> false }T                 \ equal: never below
T{ 0 sort 1 sort both -> true false }T
T{ 0 ssort 0 lf-level-succ drop ssort both -> true false }T
T{ s" Nat" const s" Nat.add" const both -> true false }T
T{ 1 nlit 2 nlit both -> true false }T
T{ 255 nlit 256 nlit both -> true false }T   \ fewer bits
T{ s" a" slit s" b" slit both -> true false }T
T{ 5 nlit s" a" slit both -> true false }T
T{ a 0 proj a 1 proj both -> true false }T
T{ a 0 proj b 0 proj both -> true false }T
\ ltApp: heads, then the count, then the arguments left to right.
T{ a b k2 b a k2 both -> true false }T
T{ k a lf-mk-app a b k2 both -> true false }T
nat nat nat lf-term-pi lf-made! lf-term-pi lf-made! s" g" binder constant g
T{ a b k2 g a lf-mk-app b lf-mk-app both -> true false }T   \ k older than g
\ A head with a loose bound variable: no parameter facts, none skipped.
T{ 0 bvar a lf-mk-app 0 bvar b lf-mk-app both -> true false }T
T{ 2 nlit 3 nlit both -> true false }T   \ one bit length, one cell
\ A projection's leaf is no term: no ctorWeight, unsupported.
T{ a 0 proj lf-term-first@ a refused -> outcome-unsupported }T
\ Binders and lets: domain (value), then body.
T{ nat a lam nat b lam both -> true false }T
T{ 0 sort a lam nat a lam both -> true false }T
T{ a nat b let b nat a let both -> true false }T
T{ a nat a let a nat b let both -> true false }T
\ An annotation (Lean's mdata) taken off either side.
: annot ( t -- t' ) 0 lf-annot made ;
T{ a annot b both -> true false }T
T{ a b annot both -> true false }T

\ ---- An instance-implicit argument is skipped (HAdd.hAdd's fourth):
\ two sums that differ only there are below neither way; differing in a
\ later argument they are ordered by it.
: hadd ( -- f ) s" HAdd.hAdd" 0 0 0 3 lf-mk-const nat lf-mk-app nat lf-mk-app nat lf-mk-app ;
: inst-type ( -- t ) s" HAdd" 0 0 0 3 lf-mk-const nat lf-mk-app nat lf-mk-app nat lf-mk-app ;
inst-type s" i1" binder constant i1   inst-type s" i2" binder constant i2
: sum ( i x y -- t ) >r >r hadd swap lf-mk-app r> lf-mk-app r> lf-mk-app ;
T{ i2 a b sum i1 a b sum both -> false false }T
T{ i2 a a sum i1 a b sum both -> true false }T
\ allChildrenLt skips it too: i2 is newer than every other part.
T{ i2 a b sum i2 both -> false true }T

\ ltPair's last test is lt, not le: bodies below neither way.
T{ nat i2 a b sum lam nat i1 a b sum lam both -> false false }T

\ ---- isPerm (simp/theorems.fs's sth-perm?, SimpTheorems.lean:291-303):
\ two metavariables unify (isDefEq assigns them), applications part by
\ part, projections by index then structure, binders' and lets' bodies
\ with their bound variables in place, annotations taken off.
: ?m ( -- m ) nat 0 lf-mvar-new made ;
T{ ?m ?m 2dup k2 -rot swap k2 sth-perm? -> true }T
T{ ?m dup a k2 swap a swap k2 sth-perm? -> false }T
T{ a 0 proj a 1 proj sth-perm? a 0 proj a 0 proj sth-perm? -> false true }T
T{ nat 0 bvar a k2 lam nat 0 bvar a k2 lam sth-perm? nat a lam nat b lam sth-perm? -> true false }T
T{ a nat a let a nat a let sth-perm? a nat a let b nat a let sth-perm? -> true false }T
T{ a annot a sth-perm? -> true }T
T{ nat a pi nat a pi sth-perm? a nat a let a 0 sort a let sth-perm? -> true false }T
: hlet ( v type body -- t ) lam true lf-let-make drop ;   \ a have (nondep)
T{ a nat a hlet a nat a let sth-perm? -> true }T

\ ---- reduce: a closed beta redex is reduced (modes reduce and
\ reduceSimpleOnly), not in mode none, nor one with a loose bound
\ variable.
: redex ( arg -- t ) nat 0 bvar lam swap lf-mk-app ;
T{ a redex b lt a redex b lt-simple a redex b lf-ac-reduce lf-ac-lt -> false true true }T
T{ 0 bvar redex dup al-reduce = -> true }T
\ The mode in force during a call, and put back after it, a throw included.
: mode@ ( a b -- a b mode ) al-mode @ ;
T{ al-mode @ -> 0 }T
T{ a b lf-ac-reduce-none lf-ac-lt al-mode @ -> true 0 }T
T{ m1 m2 refused al-mode @ -> outcome-unsupported 0 }T

\ ---- Refusals: unsupported, never false.
T{ m1 m2 refused m1 m1 refused -> outcome-unsupported false }T
lf-level-mvar-new made constant u?
T{ 0 ssort u? ssort refused -> outcome-unsupported }T
T{ 0 sort 0 ssort refused -> outcome-unsupported }T
nat lf-lctx-local made constant stray
T{ stray a refused -> outcome-unsupported }T

\ ---- Two literals of one bit length longer than a cell, by lib/bignum.fs's
\ limbs-compare from the top limb down: 2^64 against 2^64 + 1 (the low
\ limb decides), 2^65 against 3 * 2^64 (the top one), 2^64 against itself;
\ a cell's literal below them (fewer bits).
: big ( c-addr u -- e ) lf-hterm-decimal lf-made-term made ;
s" 18446744073709551616" big constant 2^64   s" 18446744073709551617" big constant 2^64+1
s" 36893488147419103232" big constant 2^65   s" 55340232221128654848" big constant 3*2^64
T{ 2^64 2^64+1 both 2^65 3*2^64 both -> true false true false }T
T{ 2^64 2^64 both 1 nlit 2^64 both -> false false true false }T

T{ depth -> 0 }T
cr .( ac-lt.fs: all tests passed) cr
bye
