\ Unit tests of by-omega (batch O1: src/front/tactics/omega.fs, the
\ omega folder src/front/omega/, canonicalizer.fs, closure.fs and
\ meta-tactic/false-or-by-contra.fs) over omega's slice of Init in an
\ authoring run, by the classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes through LeanForth text (tests/support/tactic-text.fs):
\    accepted over Nat and Int (strict and weak bounds, equalities solved,
\    Nat subtraction's case split, a disjunction in a hypothesis split,
\    And, Not, Iff, ≠, min, max, if-then-else, / and % by a numeral, a
\    Nat cast, ∣, a pi goal, assumption first); Lean's 660 (no usable
\    constraint, a goal that is no proposition); not supported yet (99): a
\    hard equality (bmod, batch O2), a failure with constraints left (the
\    counterexample text);
\    1b. each arm of asLinearCombo, the casts, Fin, analyzeAtom, addFact,
\    pushNot, the case split and the equalities' and Fourier-Motzkin's
\    choices, one row each of one table run by one driver; 1c. the arms
\    the slice's text cannot reach, on terms made here, and the refusals
\    of the closure and mkAppMFinal;
\ 2. the hazard of the design (atoms by alpha-equivalence, not by the
\    node): one atom under two binders' bodies, f x in two hypotheses;
\    the canonicalizer's keys (implicit arguments passed over) and canon's
\    hit and miss, a let's and a projection's keys;
\ 3. stack effects: each T{ }T checks the depth;
\ 4. the closure's universes (Closure's collectLevel): each parameter met
\    renamed u_i in the order met, given back as the level arguments; a
\    level metavariable not supported yet; no room for u_i's level: full;
\ 6. resources: one run through text with every heap allocation refused
\    in turn: the answer or full, never another error.
\ Nothing here accepts a theorem: only the kernel's check does.
require ../../../support/tester.fs
include ../../../support/heap-watch.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/omega-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/omega-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
: made ( x outcome -- x ) ok? 0= abort" omega test: not made" ;
: ran ( c-addr u -- code ) s" by-omega" tactic-ran lf-tac-forget ;

\ ---- 1. Outcomes through text.
T{ s" Nat explicit: a  Nat explicit: b  a b < explicit: h  a 2 + b 1 + ≤" ran -> 0 }T
T{ s" Nat explicit: a  a 3 < explicit: h1  5 a < explicit: h2  False" ran -> 0 }T
T{ s" Nat explicit: a  2 a * 7 = explicit: h  False" ran -> 0 }T
T{ s" Int explicit: x  Int explicit: y  x y + 10 = explicit: h1  x y - 2 = explicit: h2  x 6 ="
   ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b - a ≤" ran -> 0 }T
T{ s" Nat explicit: a  a 2 < explicit: h  a 0 =  a 1 =  ∨" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b <  b a <  ∨ explicit: h  a b ≠" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b ≤  b a ≤  ∧ explicit: h  a b =" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b ≤  b a ≤  ↔ explicit: h  a b ≤ explicit: h'  b a ≤"
   ran -> 0 }T
T{ s" Nat explicit: n  n 2 % 2 <" ran -> 0 }T
T{ s" Nat explicit: n  n 3 / 3 * n ≤" ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b Min.min a ≤" ran -> 0 }T
T{ s" Int explicit: x  Int explicit: y  x  x y Max.max ≤" ran -> 0 }T
T{ s" Nat explicit: n  3 n divides explicit: h  n 3 % 0 =" ran -> 0 }T
T{ s" Nat explicit: a  a 3 <  a 4 < →" ran -> 0 }T
T{ s" Nat explicit: a  a 3 < explicit: h  a 3 <" ran -> 0 }T   \ assumption
\ Two universes, u_1 and u_2 in the theorem, the helper's the other way
\ round (process meets α's type first): cases.lf's om_univ against Lean.
T{ s" _ Sort implicit: β  _ Sort implicit: α  β Nat → explicit: g  β explicit: y  α Nat → explicit: f  α explicit: x  x f y g + 1 < explicit: h  x f 0 ="
   ran -> 0 }T
\ The hazard: f x, two nodes or one, is one atom (by alpha-equivalence).
T{ s" Nat Nat → explicit: f  Nat explicit: x  x f 3 < explicit: h1  5 x f < explicit: h2  False"
   ran -> 0 }T
T{ s" True" ran -> 660 }T
T{ s" Prop explicit: p  p" ran -> 660 }T
T{ s" Int explicit: x  Int explicit: y  3 x * 5 y * + 1 = explicit: h1  0 x ≤ explicit: h2  x 1 ≤ explicit: h3  0 y ≤ explicit: h4  y 1 ≤ explicit: h5  False"
   ran -> 99 }T
T{ s" Nat explicit: a  Nat explicit: b  a b ≤ explicit: h  b a ≤" ran -> 99 }T

\ A goal that is no proposition: False.elim's goal False (falseOrByContra).
: nat ( -- t ) s" Nat" lf-mk-const0 ;
T{ nat mv-natural lf-mvar-new made lf-goal-false-or-by-contra lf-goal-type
   s" False" lf-meta-const-named? -> true }T

\ ---- 2. The canonicalizer: @id Nat x and @id (@id Type Nat) x have one
\ key (the implicit argument passed over) and are defeq (isDefEqArgs
\ compares implicit arguments at default transparency): one entry;
\ @List.nil Nat and @List.nil Int one key, not defeq: two; x twice: one.
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
nat s" x" binder constant fx
: id-a ( -- e ) s" id" fx 1 lf-mk-app-m ;
: id-type ( -- e ) s" id" nat 1 lf-mk-app-m ;
: id-b ( -- e ) id-a lf-meta-head id-type fx 2 lf-mk-app-n ;
T{ id-a id-b lf-canon-key= -> true }T
T{ id-a fx lf-canon-key= -> false }T
T{ id-a 0 lf-canon nip id-b swap lf-canon run-count swap id-a lf-meta-eqv made -> 1 true }T
: nil-of ( type -- e ) s" List.nil" lf-level-zero-node lf-mk-const1 swap lf-mk-app ;
: nil-n ( -- e ) nat nil-of ;
: nil-i ( -- e ) s" Int" lf-mk-const0 nil-of ;
T{ nil-n nil-i lf-canon-key= -> true }T
T{ nil-n 0 lf-canon nip nil-i swap lf-canon run-count swap nil-i lf-meta-eqv made -> 2 true }T
T{ fx 0 lf-canon nip fx swap lf-canon run-count swap fx = -> 1 true }T

\ A let's key is its value's and its body's, a projection's its
\ structure's and its leaf's (one structure and index).
: let-of ( type value body -- t )
  rot swap lf-term-lam 0= abort" omega test: no lambda" false lf-let-make 0= abort" omega test: no let" ;
: bv0 ( -- t ) 0 lf-term-bvar 0= abort" omega test: no bvar" ;
: let-a ( -- t ) nat fx bv0 let-of ;
: let-b ( -- t ) nat fx fx let-of ;
T{ let-a let-a lf-canon-key= let-a let-b lf-canon-key= -> true false }T
: proj-at ( i -- t ) >r fx s" Prod" lfa-intern r> lf-proj-of made ;
T{ 0 proj-at 0 proj-at lf-canon-key= 0 proj-at 1 proj-at lf-canon-key= -> true false }T
\ A binder's key is its domain's and its body's; a bound variable at the
\ head keeps every argument (no function information); @id (Nat → Nat) g
\ x keeps x, past id's parameters.
: lam-of ( type body -- t ) lf-term-lam 0= abort" omega test: no lambda" ;
T{ nat bv0 lam-of nat bv0 lam-of lf-canon-key= nat bv0 lam-of nat fx lam-of lf-canon-key=
   -> true false }T
: bv-app ( x -- t ) bv0 swap lf-mk-app ;
T{ fx bv-app fx bv-app lf-canon-key= fx bv-app nat bv-app lf-canon-key= -> true false }T
: nat>nat ( -- t ) nat nat lf-term-pi 0= abort" omega test: no pi" ;
nat>nat s" g" binder constant fg
: id-g ( x -- t ) >r s" id" fg 1 lf-mk-app-m r> lf-mk-app ;
T{ fx id-g fx id-g lf-canon-key= fx id-g nat id-g lf-canon-key= -> true false }T

\ ---- 4. The closure's universes: HAdd.hAdd.{c, a, c} meets c, then a.
: u-param ( c-addr u -- level ) lfa-intern lf-level-param 0= abort" omega test: no level" ;
: u-at ( i -- level ) lf-universe-name lf-level-param 0= abort" omega test: no level" ;
: hadd ( l1 l2 l3 -- e ) >r >r >r s" HAdd.hAdd" r> r> r> 3 lf-mk-const ;
: false-t ( -- t ) s" False" lf-mk-const0 ;
: c-a-c ( -- e ) s" c" u-param s" a" u-param s" c" u-param hadd ;
T{ false-t c-a-c lf-value-type-closure ( fvars ) drop nip  1 u-at 2 u-at 1 u-at hadd
   lf-meta-eqv made -> true }T
T{ lf-closure-universes drop 2@ swap 1 lf-universe-name 2 lf-universe-name d= -> true }T
\ The level arguments, c then a (equal by name: a level is no shared node).
: arg-names ( l1 l2 2 -- n2 n1 2 ) >r lf-level-first@ swap lf-level-first@ r> ;
T{ lf-closure-level-args arg-names -> s" a" lfa-intern s" c" lfa-intern 2 }T
: throw-code ( outcome -- n ) lf-meta-throw-base swap - ;
: closed-code ( type value -- n ) ['] lf-value-type-closure catch >r 2drop r> ;
T{ false-t lf-level-mvar-new made s" id" rot lf-mk-const1 closed-code
   -> outcome-unsupported throw-code }T
\ u_3's level refused (the level store full): full, nothing else.
lf-level-capacity constant level-room
: a-b-c ( -- e ) s" a" u-param s" b" u-param s" c" u-param hadd ;
: no-room ( type value -- outcome n ) lf-level-count @ lf-level-capacity! >r closed-code r> swap ;
T{ false-t a-b-c no-room level-room lf-level-capacity!
   -> outcome-ok outcome-full throw-code outcome-ok }T

\ ---- 1b. Each arm of asLinearCombo, handleNatCast, handleFinVal,
\ analyzeAtom, addFact, pushNot and splitDisjunction (Frontend.lean,
\ OmegaM.lean) and of the equalities' and Fourier-Motzkin's choices
\ (Core.lean), one row each, run by one driver: the code the run must
\ give, the statement up to a bar, then the proof's tactics (by-omega
\ when none follow). A hypothesis whose type the slice's elaboration
\ cannot write (a negation, a coercion) is the statement of an omega
\ lemma, given by by-have:=. 99: not supported yet (a let variable in the
\ helper's closure, a hard equality, the counterexample text).
: arm| ( code "statement|tactics" -- )   \ texts kept as lf-text, keeps them
  , [char] | parse lf-text, 0 parse dup 0= if 2drop s" by-omega" then lf-text, ;
create arms
\ asLinearCombo: ground terms (Nat subtraction truncated), a let, + and
\ -, Neg (through Int.negSucc_eq), *, %, / by 0, a positive and a
\ negative numeral, -0 (no numeral: Expr.int?), by a variable; min,
\ max; ^ of k + 1, k.succ, k + 2, k and a variable base; Prod.fst and
\ Prod.snd of a pair and of a variable; Prod.fst applied (no row: its
\ arity); atoms the canonicalizer keys: under a binder, a bound
\ variable applied (every argument kept), x / y beside f x y (one length,
\ another base); an eleventh atom (coordinate_eval past the named
\ lemmas).
0 arm| Nat explicit: a  a 3 5 - + a =
0 arm| Nat explicit: a  a 5 3 - + a 2 + =
99 arm| Int explicit: x  x x ≤ | Int 5 by-let: y  y 6 < by-have-goal: k  by-omega  by-omega
0 arm| Int explicit: x  Int explicit: y  x y + 10 = explicit: h1  x y - 2 = explicit: h2  x 6 =
0 arm| Nat explicit: a  a Int.negSucc 0 <
0 arm| Nat explicit: a  2 a * 7 = explicit: h  False
0 arm| Int explicit: x  Int explicit: y  x y * 0 < explicit: h1  0 x y * < explicit: h2  False
0 arm| Nat explicit: n  n 2 % 2 <
0 arm| Int explicit: x  Int explicit: y  x y % 0 < explicit: h  x y % 1 <
0 arm| Int explicit: x  x 0 / 0 =
0 arm| Nat explicit: n  n 3 / 3 * n ≤
0 arm| Int explicit: x  x x ≤ | ' Int.ediv_neg x $ 3 $ by-have:= k  by-omega
0 arm| Int explicit: x  x x ≤ | ' Int.ediv_neg x $ 0 $ by-have:= k  by-omega
0 arm| Int explicit: x  Int explicit: y  x y / 0 < explicit: h1  0 x y / < explicit: h2  False
0 arm| Int explicit: x  Int explicit: y  x y Min.min x ≤
0 arm| Int explicit: x  Int explicit: y  x  x y Max.max ≤
0 arm| Nat explicit: k  2 Int : k 1 + ^  2 Int : k ^ 2 * =
0 arm| Nat explicit: k  2 Int : k Nat.succ ^  2 Int : k ^ 2 * =
0 arm| Nat explicit: k  2 Int : k 2 + ^ 0 < explicit: h  2 Int : k 2 + ^ 1 <
0 arm| Nat explicit: k  2 Int : k ^ 0 < explicit: h  2 Int : k ^ 1 <
0 arm| Int explicit: x  Nat explicit: k  x k 1 + ^ 0 < explicit: h  x k 1 + ^ 1 <
0 arm| Int explicit: x  Int explicit: y  x y Prod.mk Prod.fst x =
0 arm| Int explicit: x  Int explicit: y  x y Prod.mk Prod.snd y =
0 arm| Int Int Prod explicit: p  p Prod.fst 0 < explicit: h  p Prod.fst 1 <
0 arm| Int Int Prod explicit: p  p Prod.snd 0 < explicit: h  p Prod.snd 1 <
0 arm| Int Int → Nat Prod explicit: p  Int explicit: x  p Prod.fst x $ 0 < explicit: h  p Prod.fst x $ 1 <
0 arm| Nat Nat → Nat → Int → explicit: F  Nat Nat → explicit: g  0 g λ F 0 < explicit: h  Nat Nat → explicit: g  0 g λ F 1 <
0 arm| Int explicit: x  Int explicit: y  Int Int Int → → explicit: f  x y / 0 < explicit: h1  x y f 0 < explicit: h2  x y / 1 <
0 arm| Int Int → explicit: f  Int explicit: k  0 f 1 f + 2 f + 3 f + 4 f + 5 f + 6 f + 7 f + 8 f + 9 f + 0 = explicit: h1  k 0 < explicit: h2  0 k < explicit: h3  False
\ handleNatCast: a let, succ, +, *, /, a numeral, %, a - b - c, ^ of a
\ numeral and of a variable, Prod.fst and Prod.snd of a pair and of a
\ variable, min, max, Int.toNat, <<<, >>>, Int.natAbs, another head
\ (an if-then-else: an atom).
99 arm| Nat explicit: a  a a ≤ | Nat 5 by-let: n  n 6 < by-have-goal: k  by-omega  by-omega
0 arm| Nat explicit: a  a Nat.succ 0 >
0 arm| Nat explicit: a  Nat explicit: b  a b < explicit: h  a 2 + b 1 + ≤
0 arm| Nat explicit: a  Nat explicit: b  a b * a b * ≤
0 arm| Nat explicit: x  Nat explicit: m  x m % 0 ≥
0 arm| Nat explicit: a  Nat explicit: b  Nat explicit: c  a b - c - a ≤
0 arm| Nat explicit: x  Nat explicit: k  x 2 Nat : k ^ % 0 ≥
0 arm| Nat explicit: a  Nat explicit: k  a k ^ 0 ≥
0 arm| Nat explicit: k  2 Nat : k 1 + ^  2 Nat : k ^ 2 * =
0 arm| Nat explicit: a  Nat explicit: b  a b Prod.mk Prod.fst a =
0 arm| Nat explicit: a  Nat explicit: b  a b Prod.mk Prod.snd b =
0 arm| Nat Nat Prod explicit: p  p Prod.fst 0 ≥
0 arm| Nat Nat Prod explicit: p  p Prod.snd 0 ≥
0 arm| Nat explicit: a  Nat explicit: b  a b Min.min a ≤
0 arm| Nat explicit: a  Nat explicit: b  a b Max.max a ≥
0 arm| Int explicit: x  x Int.toNat x Int.toNat ≤
0 arm| Nat explicit: a  a 0 HShiftLeft.hShiftLeft a =
0 arm| Nat explicit: a  a 0 HShiftRight.hShiftRight a =
0 arm| Int explicit: x  x Int.natAbs x Int.natAbs ≤
0 arm| Nat explicit: a  Nat explicit: b  a b < 0 1 ite  a b < 0 1 ite ≤
\ handleFinVal: a let, +, *, - (of a numeral and of a variable n), a
\ literal (of a numeral and of a variable n), a variable; BitVec.toNat.
99 arm| Nat explicit: a  a a ≤ | 5 Fin 2 by-let: i  i Fin.val 2 = by-have-goal: k  by-omega  by-omega
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j + Fin.val 5 <
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j * Fin.val 5 <
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j - Fin.val 5 <
0 arm| Nat explicit: n  n 1 + Fin explicit: i  n 1 + Fin explicit: j  i j - Fin.val n 1 + <
0 arm| 5 Fin explicit: i  3 5 Fin : Fin.val 3 =
0 arm| Nat explicit: n  3 n 1 + Fin : Fin.val n 2 + <
0 arm| 5 Fin explicit: i  i Fin.val 5 <
0 arm| 8 BitVec explicit: x  x BitVec.toNat 256 <
\ analyzeAtom: x / y, x % b ^ k (a numeral and a variable b), a cast's
\ % of a power (a numeral and a variable base), an if-then-else over Int.
0 arm| Int explicit: x  Nat explicit: k  x 2 k ^ % 0 ≥
0 arm| Int explicit: x  Int explicit: b  Nat explicit: k  x b k ^ % 0 < explicit: h  x b k ^ % 1 <
0 arm| Nat explicit: x  Nat explicit: b  Nat explicit: k  x b k ^ % x b k ^ % ≤
0 arm| Int explicit: x  Int explicit: y  x y < x y ite x y Max.max ≤
\ addFact: an implication, a pi that is no arrow, Eq of Int (y 0 and
\ not), Nat, Fin and another type, the orders over Fin, Ne over Fin (no
\ lemma), Dvd over Nat and Int, and over Fin by a local instance (no
\ lemma), Prod.Lex, Exists, Subtype, Iff, another application (no row).
0 arm| Nat explicit: a  a 3 <  a 2 <  → explicit: h  a 3 < explicit: h2  a 2 <
0 arm| Nat explicit: n  n 5 < ∀ explicit: h  Nat explicit: a  a a ≤
0 arm| Prop explicit: p  Prop explicit: q  p q = explicit: h  Nat explicit: a  a a ≤
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j < explicit: h  i Fin.val j Fin.val <
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j ≤ explicit: h  i Fin.val j Fin.val ≤
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j = explicit: h  i Fin.val j Fin.val =
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j > explicit: h  j Fin.val i Fin.val <
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j ≥ explicit: h  j Fin.val i Fin.val ≤
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j ≠ explicit: h  i Fin.val 5 <
0 arm| Nat explicit: n  3 n divides explicit: h  n 3 % 0 =
0 arm| Int explicit: x  3 x divides explicit: h  x 3 % 0 =
0 arm| 5 Fin Dvd explicit: d  5 Fin explicit: i  5 Fin explicit: j  i j divides explicit: h  Nat explicit: a  a a ≤
0 arm| Nat explicit: a  Nat explicit: b  Nat explicit: c  Nat explicit: d  Nat Nat Prop → → explicit: r  ' r ' r a b Prod.mk c d Prod.mk Prod.Lex explicit: h  c a < explicit: h1  a c ≠
0 arm| Nat explicit: x  x 0 < ∃ explicit: h  False
0 arm| Nat explicit: x  x 0 <  λ  Subtype explicit: s  False
0 arm| Nat explicit: a  Nat explicit: b  a b ≤  b a ≤  ↔ explicit: h  a b ≤ explicit: h'  b a ≤
0 arm| Nat explicit: a  a 3 < Decidable explicit: d  a a ≤
\ pushNot: an implication, a pi over a type, < over Nat, Int and Fin, ≤
\ and = over Fin, ∣ over Nat and Int, Prod.Lex, ¬, ∧, ∨, ↔, another
\ application (Prod.of_not_lex's DecidableEq Nat meets an instance the
\ slice left out: 99), a pi over a proof (its body a proposition, as
\ Lean's isProp finds: and_not_of_not_imp).
0 arm| Nat explicit: a  a 3 <  a 2 <  → ¬ explicit: h  a 3 <
0 arm| Nat explicit: n  n 5 <  ∀  ¬ explicit: h  Nat explicit: a  a a ≤
0 arm| Nat explicit: a  a 3 < ¬ explicit: h  a 2 >
0 arm| Int explicit: x  x 0 < ¬ explicit: h  0 x ≤
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j < ¬ explicit: h  j Fin.val i Fin.val ≤
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j ≤ ¬ explicit: h  j Fin.val i Fin.val <
0 arm| 5 Fin explicit: i  5 Fin explicit: j  i j = ¬ explicit: h  i Fin.val j Fin.val ≠
0 arm| Nat explicit: n  3 n divides ¬ explicit: h  n 3 % 0 >
0 arm| Int explicit: x  3 x divides ¬ explicit: h  x 3 % 0 ≠
99 arm| Nat explicit: a  Nat explicit: b  Nat explicit: c  Nat explicit: d  Nat Nat Prop → → explicit: r  ' r ' r a b Prod.mk c d Prod.mk Prod.Lex ¬ explicit: h  a a ≤
0 arm| Nat explicit: a  a 3 < ¬ ¬ explicit: h  a 3 <
0 arm| Nat explicit: a  a 3 <  a 5 < ∧ ¬ explicit: h  a 2 < explicit: h2  False
0 arm| Nat explicit: a  a 3 <  a 5 < ∨ ¬ explicit: h  a 4 >
0 arm| Nat explicit: a  a 3 <  a 5 < ↔ ¬ explicit: h  a 2 >
0 arm| Nat Prop → explicit: P  0 P ¬ explicit: h  Nat explicit: a  a a ≤
0 arm| Prop explicit: p  p Prop → explicit: q  p explicit: hh  hh q ∀ ¬ explicit: h  Nat explicit: a  a a ≤
\ falseOrByContra: a goal with no Decidable instance (a Prop variable):
\ Classical.byContradiction.
0 arm| Prop explicit: p  Nat explicit: a  a 3 < explicit: h  5 a < explicit: h2  p
\ splitDisjunction: a first case with no new fact is passed over.
0 arm| Prop explicit: p  Nat explicit: a  a 3 <  a 2 <  ∨ explicit: h1  p p ∨ explicit: h2  a 5 <
\ selectEquality, as x = 1 solved makes several equalities at once: the
\ first easy one met kept (3y + z = 7 before y + z = 3, om_sel); a tie
\ on the least coefficient broken by the smaller largest one (2y + 3z =
\ 12 taken after 2y + 5z = 16, om_least; 2y + 7z = 16 passed over after
\ 2y + 5z = 12), each beaten by y + z = 5's smaller least.
0 arm| Int explicit: x  Int explicit: y  Int explicit: z  x 3 y * + z + 8 ≥ explicit: h1  3 y * z + 7 ≤ explicit: h2  x y + z + 4 ≥ explicit: h3  y z + 3 ≤ explicit: h4  x 1 = explicit: h5  y 3 ≥ explicit: h6  False
0 arm| Int explicit: x  Int explicit: y  Int explicit: z  x 2 y * + 3 z * + 13 ≥ explicit: h1  2 y * 3 z * + 12 ≤ explicit: h2  x 2 y * + 5 z * + 17 ≥ explicit: h3  2 y * 5 z * + 16 ≤ explicit: h4  x y + z + 6 ≥ explicit: h5  y z + 5 ≤ explicit: h6  x 1 = explicit: h7  z 3 ≥ explicit: h8  False
0 arm| Int explicit: x  Int explicit: y  Int explicit: z  x 2 y * + 5 z * + 13 ≥ explicit: h1  2 y * 5 z * + 12 ≤ explicit: h2  x 2 y * + 7 z * + 17 ≥ explicit: h3  2 y * 7 z * + 16 ≤ explicit: h4  x y + z + 6 ≥ explicit: h5  y z + 5 ≤ explicit: h6  x 1 = explicit: h7  z 3 ≥ explicit: h8  False
\ fourierMotzkinSelect: a later variable of fewer pairs, one with no
\ pair (only lower bounds), an exact one after an inexact one.
0 arm| Int explicit: x  Int explicit: y  Int explicit: z  Int explicit: w  x y - 1 ≥ explicit: h1  z x - 1 ≥ explicit: h2  y z - 1 ≥ explicit: h3  w x + 0 ≥ explicit: h4  False
0 arm| Int explicit: x  Int explicit: y  Int explicit: z  2 x * y - 1 ≥ explicit: h1  y z - 1 ≥ explicit: h2  z 2 x * - 1 ≥ explicit: h3  False
-1 ,
: arm-text ( row -- c-addr u ) cell+ cell-count ;
: text-after ( a -- a' ) cell-count + aligned ;
: arm-tactics ( row -- c-addr u ) cell+ text-after cell-count ;
: arm-next ( row -- row' ) cell+ text-after text-after ;
: arm-ran ( row -- code ) dup arm-text rot arm-tactics tactic-ran lf-tac-forget ;
: arm-bad ( row code -- ) ." omega arm: " . ." for " arm-text type cr ;
: arm-check ( bad row -- bad' ) dup arm-ran 2dup swap @ = if 2drop exit then arm-bad 1+ ;
: arms-run ( -- bad ) 0 arms begin dup @ -1 <> while tuck arm-check swap arm-next repeat drop ;
T{ arms-run -> 0 }T

\ ---- 1c. The arms the slice's text cannot reach, on terms made here
\ (asLinearCombo in OmegaM.run: the atoms made and the facts given): a
\ Nat.cast and an if-then-else at id Int (no Int: atoms with no fact),
\ y % ↑x (y no cast: no fact), OfNat.ofNat x (no literal: Expr.nat?),
\ y / ↑x (no numeral under the cast: no fact), a Fin 0 literal (m = 0) and a Fin literal
\ whose raw value is no literal (atoms with natCast_nonneg and
\ Fin.isLt), a pair of level max 0 0 under Prod.fst's cast (no zero
\ level: an atom). Then List.insert of a fact there, processFacts with a
\ fact twice (the second passed over), a row's name past the input,
\ the closure of a metavariable and of a
\ variable outside the context, a type's universes met before the
\ value's, and mkAppMFinal's second assignment, the same and another.
: int ( -- t ) s" Int" lf-mk-const0 ;
int s" y" binder constant fy
fx fx lf-mk-eq s" hx" binder constant fh
: id-int ( -- t ) s" id" int 1 lf-mk-app-m ;
: cast-in ( type n -- e ) >r s" instNatCastInt" lf-mk-const0 r> 3 s" Nat.cast" om-call0 ;
: lc-shape ( xt -- atoms facts ) execute om-lc om-res-facts run-count #atoms swap ;
: om-run ( i*x xt -- j*x ) >r ['] lf-reject ['] 2drop r> lf-omega-run ;
: shaped ( xt -- atoms facts ) ['] lc-shape om-run ;
: t-cast-id ( -- e ) id-int fx cast-in ;
: t-ite-id ( -- e ) id-int fy om-int0 lf-mk-eq fx fy fy 5 s" ite" lvl1 lf-mk-const1 lf-mk-apply ;
: hmod-int ( -- inst ) int s" Int.instMod" lf-mk-const0 2 s" instHMod" om-call0 ;
: t-ymod ( -- e ) int int int hmod-int fy int fx cast-in 6 s" HMod.hMod" om-call0 ;
: val-cast ( n x -- e ) 2 s" Fin.val" om-call int swap cast-in ;
: fin-of ( n raw -- e ) >r dup s" Fin" om-app1 r> fx 3 s" OfNat.ofNat" om-call0 val-cast ;
: t-fin0 ( -- e ) 0 om-nat>e 3 >big lf-lit-raw fin-of ;
: t-fin-raw ( -- e ) 5 om-nat>e fx fin-of ;
: max00 ( -- l ) lf-level-zero-node dup lf-level-max 0= abort" omega test: no level" ;
: pair00 ( -- p ) s" Prod.mk" max00 lf-level-zero-node 2 lf-mk-const >r nat nat fx fx 4 r>
  lf-mk-apply ;
: t-fst ( -- e ) nat nat pair00 3 s" Prod.fst" om-call0 int swap cast-in ;
: t-ofnat-raw ( -- e ) int fx fx 3 s" OfNat.ofNat" om-call0 ;
: hdiv-int ( -- inst ) int s" Int.instDiv" lf-mk-const0 2 s" instHDiv" om-call0 ;
: t-div-cast ( -- e ) int int int hdiv-int fy int fx cast-in 6 s" HDiv.hDiv" om-call0 ;
T{ ' t-cast-id shaped ' t-ite-id shaped ' t-ymod shaped -> 1 0 1 0 1 0 }T
T{ ' t-ofnat-raw shaped ' t-div-cast shaped -> 1 0 1 0 }T
T{ ' t-fin0 shaped ' t-fin-raw shaped ' t-fst shaped -> 1 2 1 2 1 1 }T
T{ 0 fx om-insert fx om-insert run-count -> 1 }T
: processed ( facts -- n ) 0 pb-new swap 0 0 om-mp om-process nip ;
: h-once ( -- n ) fh lf-run1 processed ;
: h-twice ( -- n ) fh fh lf-run2 processed ;
T{ ' h-once om-run ' h-twice om-run = -> true }T
\ The run's fail and why (lf-omega-run, lf-omega-false): x = x gives no
\ usable constraint, so the caller's fail runs; a named stop gives the
\ caller's why its reason, then throws unsupported.
: fail-77 ( -- ) 77 throw ;
variable why-u
: why-kept ( c-addr u -- ) why-u ! drop ;
T{ fh lf-run1 ' fail-77 ' why-kept ' lf-omega-false catch nip nip nip -> 77 }T
: stopped ( -- ) s" because" om-stop ;
T{ ' lf-reject ' why-kept ' stopped ' lf-omega-run catch nip nip nip
   -> outcome-unsupported throw-code }T
T{ why-u @ -> 7 }T
T{ s" om-word" ' evaluate catch nip nip -> -2 }T
T{ false-t nat mv-natural lf-mvar-new made closed-code -> outcome-unsupported throw-code }T
T{ false-t nat lf-lctx-local made closed-code -> outcome-unsupported throw-code }T
T{ c-a-c false-t lf-value-type-closure drop drop 1 u-at 2 u-at 1 u-at hadd lf-meta-eqv made
   -> true }T
T{ fx fx abm-again -> }T
T{ fx fy ' abm-again catch nip nip -> outcome-unsupported throw-code }T

\ ---- 6. Resources: one omega run through text, every heap allocation
\ refused in turn (3,968 runs, about 140 s on gforth): the answer or full.
: frames-anew ( -- )
  om-frames sweep-slab-anew lfa-brackets sweep-slab-anew ;
' frames-anew sweep-slabs-xt !
: p-omega ( x -- code outcome )
  drop s" Nat explicit: a  0 a ≤" s" by-omega" text-full ;
T{ 0 ' p-omega heap-sweep swept? -> true }T
lf-tac-forget
.( omega test.fs: all tests passed) cr
bye
