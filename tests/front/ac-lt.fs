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
\ cell by their limbs; the mode put back after a call and after a throw;
\ the masks' memo keyed by head and argument count; simp's use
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
: lt-both ( a b -- ab ba ) 2dup lt -rot swap lt ;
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
T{ 0 bvar a lt-both -> true false }T
T{ a m1 lt-both -> true false }T
T{ m1 1 sort lt-both -> true false }T
T{ 1 sort s" Nat" const lt-both -> true false }T
T{ s" Nat" const 3 nlit lt-both -> true false }T
T{ 3 nlit a 0 proj lt-both -> true false }T
T{ a 0 proj a a k2 lt-both -> true false }T
T{ a a k2 nat a lam lt-both -> true false }T
T{ nat a lam nat a pi lt-both -> true false }T
T{ nat a pi a nat a let lt-both -> true false }T
\ A child of b at least a: a is below (someChildGe), whatever the weights.
T{ nat a lam dup b k2 lt-both -> true false }T
\ ---- lexSameCtor.
T{ 0 bvar 1 bvar lt-both -> true false }T
T{ a b lt-both -> true false }T          \ the older local first
T{ a a lt -> false }T                 \ equal: never below
T{ 0 sort 1 sort lt-both -> true false }T
T{ 0 ssort 0 lf-level-succ drop ssort lt-both -> true false }T
T{ s" Nat" const s" Nat.add" const lt-both -> true false }T
T{ 1 nlit 2 nlit lt-both -> true false }T
T{ 255 nlit 256 nlit lt-both -> true false }T   \ fewer bits
T{ s" a" slit s" b" slit lt-both -> true false }T
T{ 5 nlit s" a" slit lt-both -> true false }T
T{ a 0 proj a 1 proj lt-both -> true false }T
T{ a 0 proj b 0 proj lt-both -> true false }T
\ ltApp: heads, then the count, then the arguments left to right.
T{ a b k2 b a k2 lt-both -> true false }T
T{ k a lf-mk-app a b k2 lt-both -> true false }T
nat nat nat lf-term-pi lf-made! lf-term-pi lf-made! s" g" binder constant g
T{ a b k2 g a lf-mk-app b lf-mk-app lt-both -> true false }T   \ k older than g
\ A head with a loose bound variable: no parameter facts, none skipped.
T{ 0 bvar a lf-mk-app 0 bvar b lf-mk-app lt-both -> true false }T
T{ 2 nlit 3 nlit lt-both -> true false }T   \ one bit length, one cell
\ A projection's leaf is no term: no ctorWeight, unsupported.
T{ a 0 proj lf-term-first@ a refused -> outcome-unsupported }T
\ Binders and lets: domain (value), then body.
T{ nat a lam nat b lam lt-both -> true false }T
T{ 0 sort a lam nat a lam lt-both -> true false }T
T{ a nat b let b nat a let lt-both -> true false }T
T{ a nat a let a nat b let lt-both -> true false }T
\ allChildrenLt of a let reads its body too: let x := a; L2 has its value
\ below L2 = let x := b; b but its body (L2 itself) not, so it is not
\ below L2, while L2 is below it; reduceSimpleOnly zeta-reduces both to
\ b (pinned Lean 4.35.0: false true, false false).
: let2 ( -- t ) b nat b let ;
T{ a nat let2 let let2 lt-both a nat let2 let let2 2dup lt-simple -rot swap lt-simple
   -> false true false false }T
\ An annotation (Lean's mdata) taken off either side.
: annot ( t -- t' ) 0 lf-annot made ;
T{ a annot b lt-both -> true false }T
T{ a b annot lt-both -> true false }T

\ ---- An instance-implicit argument is skipped (HAdd.hAdd's fourth):
\ two sums that differ only there are below neither way; differing in a
\ later argument they are ordered by it.
: hadd ( -- f ) s" HAdd.hAdd" 0 0 0 3 lf-mk-const nat lf-mk-app nat lf-mk-app nat lf-mk-app ;
: inst-type ( -- t ) s" HAdd" 0 0 0 3 lf-mk-const nat lf-mk-app nat lf-mk-app nat lf-mk-app ;
inst-type s" i1" binder constant i1   inst-type s" i2" binder constant i2
: sum ( i x y -- t ) >r >r hadd swap lf-mk-app r> lf-mk-app r> lf-mk-app ;
T{ i2 a b sum i1 a b sum lt-both -> false false }T
T{ i2 a a sum i1 a b sum lt-both -> true false }T
\ allChildrenLt skips it too: i2 is newer than every other part.
T{ i2 a b sum i2 lt-both -> false true }T

\ ltPair's last test is lt, not le: bodies below neither way.
T{ nat i2 a b sum lam nat i1 a b sum lam lt-both -> false false }T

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
T{ 2^64 2^64+1 lt-both 2^65 3*2^64 lt-both -> true false true false }T
T{ 2^64 2^64 lt-both 1 nlit 2^64 lt-both -> false false true false }T

\ ---- A closed head applied to more arguments than a cell has bits:
\ unsupported (the instance mask is one cell, review simp-b4 M2), never
\ a mask read at the wrong bit; one cell's bits of them still compared.
: many ( x n -- t ) k swap 0 ?do over lf-mk-app loop nip ;
T{ a 65 many b 65 many refused b 65 many a 65 many refused
   -> outcome-unsupported outcome-unsupported }T
T{ a 64 many b 64 many lt-both -> true false }T

\ ---- checkSystem (ACLt.lean:178): each lpo step spends the Meta budget.
\ Sums nested three deep, ((b+a)+a)+a against ((c+a)+a)+a with c newer
\ than b: every budget below the least that suffices ends exhausted, that
\ one gives the answer of plenty (a fuel sweep), and the budget is put
\ back after. The masks' memo: each heap allocation refused in turn
\ (heap-sweep) gives the answer or full; the memo is freed after.
nat s" c" binder constant c
: nest ( x d -- t ) 0 ?do i1 swap a sum loop ;
: deep ( -- a b ) b 3 nest c 3 nest ;
: fueled ( n -- x ) lf-meta-budget! deep refused lf-meta-default-budget lf-meta-budget! ;
: fuel-least ( -- n x ) 0 begin dup fueled dup outcome-exhausted = while drop 1+ repeat ;
T{ 0 fueled 1 fueled -> outcome-exhausted outcome-exhausted }T
T{ fuel-least swap 2 > lf-meta-budget -> deep lt true lf-meta-default-budget }T
: lt-pass ( e -- flag outcome )
  drop deep ['] lt catch ?dup if nip nip lf-meta-outcome false swap else outcome-ok then ;
T{ 0 ' lt-pass heap-sweep swept? -> true }T
T{ al-masks memo-live? -> false }T

\ ---- The memo's key is the head and the count (getFunInfoNArgs f n):
\ in one call a head of six arguments and no instance (k6) is masked
\ before HAdd.hAdd's six, and HAdd.hAdd Nat Nat Nat (three, no instance)
\ before the full sum on that very head (hx: two makings of a constant
\ are two terms here, and the memo's key is the term); each sum still
\ skips its instance, so the two terms are below neither way (pinned
\ Lean 4.35.0: false false in modes none and reduceSimpleOnly; review
\ simp-b4 re-check R1).
: arrows ( n -- t ) nat swap 0 ?do nat swap pi loop ;
6 arrows s" k6" binder constant k6   3 arrows s" h3" binder constant h3
hadd constant hx
: hx-sum ( i x y -- t ) >r >r hx swap lf-mk-app r> lf-mk-app r> lf-mk-app ;
: six ( e -- t ) k6 5 0 ?do a lf-mk-app loop swap lf-mk-app ;
: three ( e -- t ) h3 nat lf-mk-app hx lf-mk-app swap lf-mk-app ;
: both-simple ( a b -- ab ba ) 2dup lt-simple -rot swap lt-simple ;
T{ i2 a b sum six i1 a b sum six 2dup lt-both 2swap both-simple
   -> false false false false }T
T{ i2 a b hx-sum three i1 a b hx-sum three 2dup lt-both 2swap both-simple
   -> false false false false }T

\ ---- The depth guard: a lopsided term whose comparison recurses one lt
\ per level (k (k ... a a) a, and projections, against fun x => x: each
\ child is lighter, so allChildrenLt walks down) is answered below
\ al-depth-most nested lt calls (a level nests one, and its first
\ argument's test two more) and ends full past them, never a host
\ return-stack overflow (THROW -5); the count is put back after a call
\ and a throw.
: apps ( n -- t ) a swap 0 ?do a k2 loop ;
: projs ( n -- t ) a swap 0 ?do 0 proj loop ;
: idlam ( -- t ) nat 0 bvar lam ;
T{ al-depth-most 3 - apps idlam lt al-depth-most 3 - projs idlam lt -> true true }T
T{ al-depth-most apps idlam refused 100000 projs idlam refused al-depth @
   -> outcome-full outcome-full 0 }T
\ The guard follows the stacks Gforth was started with (batch 9 item 6):
\ half of each, by 12 return and 4 data cells a call, at least 150, so
\ the run passes with scripts/gforth-options' -r 1M (512 levels, 256 on
\ 0.7.3) and without them (165 on Gforth 1.0, 150 on 0.7.3); the job pool is
\ asked for the stacks it needs. al-guard on the stacks of each host:
\ Gforth 0.7.3's defaults, 1.0's, the options, -r alone, none known.
T{ 1920 2048 al-guard 3968 4096 al-guard 131072 131072 al-guard -> 150 165 5461 }T
T{ 131072 4096 al-guard 0 0 al-guard 4096 131072 al-guard -> 512 150 170 }T
\ (The host's answers read here directly, not through env-cells, so that
\ a fault of env-cells shows: review b9 M2.) Started with the options
\ (a return stack of 100,000 cells or more), the guard is above the floor.
: host ( c-addr u -- n ) environment? 0= if 0 then ;
: started ( -- r d ) s" RETURN-STACK-CELLS" host s" STACK-CELLS" host ;
T{ started al-guard al-depth-most = -> true }T
: optioned? ( -- flag ) s" RETURN-STACK-CELLS" host 100000 > ;
T{ optioned? 0= al-depth-most 150 > or -> true }T
T{ context-needs al-depth-most 12 * < 0= swap al-depth-most 4 * < 0= -> true true }T

T{ depth -> 0 }T
cr .( ac-lt.fs: all tests passed) cr
bye
