\ Unit tests of split (prover batch C, item 2) over simp's slice of Init
\ (tests/front/simp-slice.ndjson, which holds split's four simp lemmas
\ and not_not_intro), by the classes of docs/development/
\ TEST_COVERAGE_REVIEW.md:
\ 1. findSplit? (meta-tactic/split.fs's lf-split-find): an if-then-else
\    found at the top, under a one-argument application (the walk's
\    regression: a loop that skipped the one argument), the innermost of
\    a condition, none; a closed proof passed over; a condition with a
\    loose bound variable no candidate; an implicit argument not visited;
\    a matcher not supported yet (99); a projection's, an annotation's and
\    a let's children; a head with a loose bound variable, an argument
\    past the head's FunInfo; the discharger past an auxiliary local;
\ 2. the shared words: byCasesDec's goals (lf-goal-by-cases-dec: tags
\    isTrue and isFalse after the goal's, h inaccessible), isProof
\    (lf-is-proof!), hasLooseBVars (lf-closed!), a simp lemma by name
\    (lf-simp-add-named), mkCasesHint's kind (lf-split-cases-kind);
\ 3. by-split through text: the target, at[ h ], at[ ⊢ ], <;>, ¬¬c
\    discharged by c, id g (if ..); split's errors (672 none, a
\    conjunction, True, a domain simp leaves; 673 at a hypothesis, none or
\    a domain simp leaves); at[ * ], two locations and a structure's
\    cases hint not supported yet (99); a ∀'s domain split before its
\    body; a dsimp after split as Lean's (split's run leaves no mode);
\ 4. resources: a split through text with every heap allocation refused
\    in turn: the answer or full.
\ The tactic's end-to-end runs against pinned Lean are check.py's.
\ Nothing here accepts a theorem: only the kernel's check does.
include ../../../support/heap-watch.fs
require ../../../support/tester.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" split test: not made" ;
lf-meta-throw-base outcome-unsupported - constant thrown-unsupported
: code1 ( x xt -- code ) catch dup if nip then ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: goal-of ( type -- goal ) 0 lf-mctx-view lf-goal-new made ;
: eqv? ( a b -- flag ) lf-meta-eqv made ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: z ( -- t ) s" Nat.zero" lf-mk-const0 ;
: eq0 ( x -- p ) z lf-mk-nat-eq ;
: ite3 ( c t e -- e ) 2>r >r s" ite" r> 2r> 3 lf-mk-app-m ;
: succ ( e -- e' ) s" Nat.succ" lf-mk-const0 swap lf-mk-app ;
: found ( e -- c|0 ) lf-split-find 0= if 0 then ;
nat s" n" binder constant fn   nat s" a" binder constant fa   nat s" b" binder constant fb
fn eq0 fa fb ite3 constant i1
z eq0 z z ite3 constant ic

\ ---- 1. findSplit?: the 5-argument ite itself, below a one-argument
\ application, the condition's own first; none in a = b.
T{ i1 fa lf-mk-eq found i1 eqv? -> true }T
T{ i1 succ found i1 eqv? -> true }T
T{ i1 eq0 fa fb ite3 fa lf-mk-eq found i1 eqv? -> true }T
T{ fa fb lf-mk-eq found -> 0 }T
\ A closed proof is passed over; the same if-then-else as a value is not.
T{ ic lf-mk-eq-refl found -> 0 }T
T{ ic succ found ic eqv? -> true }T
\ fun x => if x = 0 then a else b: the condition has a loose bound
\ variable, so no candidate; nothing else in it splits.
create x-cell fn ,
T{ i1 x-cell 1 lf-mk-lambda-fvars found -> 0 }T
\ x : if n = 0 then Nat else Nat: x = x holds the if-then-else only in
\ Eq's implicit type argument, which the walk does not visit.
fn eq0 nat nat ite3 s" x" binder constant fx
T{ fx fx lf-mk-eq found -> 0 }T
\ A matcher's application, which Lean's splitMatch would split: 99.
T{ s" Nat.add.match_1" lf-mk-const0 fa lf-mk-app ' found code1 -> thrown-unsupported }T
\ The other children: a projection's structure, an annotation's child, a
\ let's value; a head with a loose bound variable (no FunInfo: every
\ argument visited) and an argument past the head's FunInfo (id g x).
: prod-nn ( -- t ) s" Prod" 0 0 2 lf-mk-const nat lf-mk-app nat lf-mk-app ;
prod-nn s" p" binder constant fp   prod-nn s" q" binder constant fq
nat nat lf-term-pi drop s" g" binder constant fg   create g-cell fg ,
: fst-ite ( -- e ) fn eq0 fp fq ite3 s" Prod" lfa-intern 0 lf-proj-of made ;
T{ fst-ite found fn eq0 fp fq ite3 eqv? -> true }T
\ (each open, below a binder: the walk asks the type of no open term; a
\ closed one's, lf-is-proof!'s, is not supported yet for an annotation or
\ a let)
: ite-an ( -- e ) fa eq0 fn fb ite3 ;   \ if a = 0 then n else b
: annot-ite ( -- e ) ite-an lf-annot-match lf-annot made succ x-cell 1 lf-mk-lambda-fvars ;
T{ annot-ite found 5 1 lf-term-arg fa eq0 eqv? -> true }T
: let-ite ( -- e )   \ fun n => succ (let x := if a = 0 then n else b; b)
  ite-an fb x-cell 1 lf-mk-lambda-fvars false lf-let-make drop succ x-cell 1 lf-mk-lambda-fvars ;
T{ let-ite found 5 1 lf-term-arg fa eq0 eqv? -> true }T
T{ fg i1 lf-mk-app g-cell 1 lf-mk-lambda-fvars lf-term-second@ found i1 eqv? -> true }T
T{ s" id" fg 1 lf-mk-app-m i1 lf-mk-app found i1 eqv? -> true }T
\ The discharger passes over an auxiliary declaration (isAuxDecl), whatever
\ its type.
: aux-binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap lf-local-aux-decl lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
fn eq0 constant n=0   n=0 s" rec" aux-binder drop
T{ n=0 lf-mctx-view lf-view-count 1- msp-fits? -> n=0 false }T

\ ---- 2. The shared words. byCasesDec: isTrue then isFalse, h made
\ inaccessible (Lean's h✝), the goal's tag first when it has one.
: tag= ( goal c-addr u -- flag ) rot lf-goal-tag -rot lfa-intern = ;
: tagged ( goal c-addr u -- goal ) 2 pick -rot lfa-intern lf-mvar-tag! made ;
: newest ( goal -- local ) lf-goal-view dup lf-view-count 1- lf-view-local ;
: dec-n ( -- inst ) s" instDecidableEqNat" lf-mk-const0 fn lf-mk-app z lf-mk-app ;
: cases-of ( goal -- pos neg ) fn eq0 dec-n lf-goal-by-cases-dec ;
T{ fa fa lf-mk-eq goal-of cases-of s" isFalse" tag= swap s" isTrue" tag= -> true true }T
T{ fa fa lf-mk-eq goal-of s" top" tagged cases-of s" top.isFalse" tag= nip -> true }T
T{ fa fa lf-mk-eq goal-of cases-of newest lf-local-inaccessible? swap
   newest lf-local-inaccessible? -> true true }T
\ isProof and hasLooseBVars.
fn eq0 s" hn" binder constant fh
T{ ic lf-mk-eq-refl lf-is-proof! ic lf-is-proof! fh lf-is-proof! fa lf-is-proof!
   -> true false true false }T
T{ ic lf-closed! i1 x-cell 1 lf-mk-lambda-fvars lf-term-second@ lf-closed! -> true false }T
\ A simp lemma by its name; a name the library does not declare throws.
T{ lf-simp-set-new s" ite_eq_left" lf-simp-add-named -> }T
: add-missing ( -- ) s" no_such_lemma" lf-simp-add-named ;
T{ ' add-missing catch 0= -> false }T
\ mkCasesHint's kind: a conjunction, a pair, none for Eq or True (a
\ structure-like type with no fields), a structure with fields 99.
: kind= ( type c-addr u -- flag ) rot lf-split-cases-kind compare 0= ;
: and-nn ( -- t ) s" And" lf-mk-const0 fn eq0 lf-mk-app fn eq0 lf-mk-app ;
T{ and-nn s" conjunction" kind= -> true }T
T{ s" Prod" lf-mk-const0 nat lf-mk-app nat lf-mk-app s" pair" kind= -> true }T
T{ fa fb lf-mk-eq lf-split-cases-kind s" True" lf-mk-const0 lf-split-cases-kind -> 0 0 0 0 }T
T{ s" Subtype" lf-mk-const0 ' lf-split-cases-kind code1 -> thrown-unsupported }T

\ ---- 3. by-split through text.
: s-ite ( -- c-addr u )
  s" Prop explicit: p p Decidable instance: inst Nat explicit: a Nat explicit: b p a 1 = → explicit: ha b 1 = explicit: hb p a b ite 1 =" ;
: s-at ( -- c-addr u )
  s" Prop explicit: p p Decidable instance: inst Nat explicit: a Nat explicit: b b a = explicit: hb p a b ite 1 = explicit: h a 1 =" ;
: s-not ( -- c-addr u )
  s" Prop explicit: q q Decidable instance: inst Nat explicit: a Nat explicit: b Nat explicit: c Nat explicit: d a d + 1 = explicit: h1 b c + 1 = explicit: h2 q a b ite q ¬ c d ite + 1 =" ;
: p-ite ( -- c-addr u )
  s" by-split by-next h => ' ha ' h $ by-exact by-end by-next h => ' hb by-exact by-end" ;
T{ s-ite p-ite tactic-ran -> 0 }T
T{ s-ite s" by-split at[ ⊢ ] by-next h => ' ha ' h $ by-exact by-end ' hb by-exact" tactic-ran
   -> 0 }T
T{ s-at s" by-split at[ h ] by-next => ' h by-exact by-end by-next => by-rw[ ' hb <- ] ' h by-exact by-end"
   tactic-ran -> 0 }T
T{ s-not s" by-split by-next => ' h1 by-exact by-end by-next => ' h2 by-exact by-end" tactic-ran
   -> 0 }T
T{ s" Prop explicit: p p Decidable instance: inst Nat explicit: a p a a ite a ="
   s" by-split <;> by-rfl" tactic-ran -> 0 }T
\ The two goals left open: unsolved goals.
T{ s-ite s" by-split" tactic-ran -> 89 }T
lf-tac-forget
T{ s" Nat explicit: a a a =" s" by-split" tactic-ran -> 672 }T
lf-tac-forget
T{ s" Nat explicit: a a 1 = explicit: h a 1 =" s" by-split at[ h ]" tactic-ran -> 673 }T
lf-tac-forget
T{ s" Prop explicit: p Prop explicit: q p explicit: hp q explicit: hq p q ∧" s" by-split"
   tactic-ran -> 672 }T
lf-tac-forget
T{ s" True" s" by-split" tactic-ran -> 672 }T
lf-tac-forget
T{ s" Prop explicit: p p Decidable instance: inst p Nat Nat ite explicit: x ' x ' x = ∀"
   s" by-split" tactic-ran -> 672 }T
lf-tac-forget
T{ s" Prop explicit: p p Decidable instance: inst p Nat Nat ite explicit: x ' x ' x ="
   s" by-split" tactic-ran -> 672 }T
lf-tac-forget
\ h : ∀ x : (if p then Nat else Nat), x = x: found, but h unchanged in
\ both goals (simp does not rewrite a binder's type): 673, all undone.
T{ s" Prop explicit: p p Decidable instance: inst p Nat Nat ite explicit: x ' x ' x = ∀ explicit: h True"
   s" by-split at[ h ]" tactic-ran -> 673 }T
lf-tac-forget
T{ s" Nat Nat → explicit: g Nat explicit: n Nat explicit: a Nat explicit: b Nat explicit: x ' g ' x $ 1 = ∀ explicit: hg ' g id n 0 = a b ite $ 1 ="
   s" by-split by-next => ' hg ' a $ by-exact by-end by-next => ' hg ' b $ by-exact by-end"
   tactic-ran -> 0 }T
T{ s-at s" by-split at[ * ]" tactic-ran -> 99 }T
lf-tac-forget
T{ s-at s" by-split at[ h ⊢ ]" tactic-ran -> 99 }T
lf-tac-forget
\ A Meta step not ported (Iff's cases hint, a structure's): 99, not 93.
T{ s" Prop explicit: p p p ↔" s" by-split" tactic-ran -> 99 }T
lf-tac-forget
\ A ∀'s domain before its body: p's if-then-else first, so after intro
\ the target still has q's (review M1; body first leaves a = a: 672).
T{ s" Prop explicit: p p Decidable instance: ip Prop explicit: q q Decidable instance: iq Nat explicit: a p a a ite a = q a a ite a = →"
   s" by-split <;> by-intro: _ <;> by-split <;> by-rfl" tactic-ran -> 0 }T
\ dsimp after split: split's run leaves no mode, so dsimp reduces
\ (a, b).1 = b to a = b (review H1; with split's mode left: 514).
T{ s" Prop explicit: p p Decidable instance: inst Nat explicit: a Nat explicit: b a b = explicit: h p ' Prod.fst ' Prod.mk a $ b $ $ b ite b ="
   s" by-split by-next => by-dsimp-only[ ] ' h by-exact by-end by-next => by-rfl by-end"
   tactic-ran -> 0 }T

\ ---- 4. Resources: split at the target and at h through text, every
\ heap allocation refused in turn: the answer or full.
: frames-anew ( -- )
  mex-frames sweep-slab-anew tet-frames sweep-slab-anew mpt-frames sweep-slab-anew
  ap-news sweep-slab-anew ap-goals sweep-slab-anew mex-out sweep-slab-anew
  lfa-brackets sweep-slab-anew ;
' frames-anew sweep-slabs-xt !
: p-split ( x -- code outcome ) drop s-ite p-ite text-full ;
T{ 0 ' p-split heap-sweep swept? -> true }T
lf-tac-forget
: p-at ( x -- code outcome ) drop s-at s" by-split at[ h ] <;> by-skip" text-full ;
T{ 0 ' p-at heap-sweep swept? -> true }T
lf-tac-forget
.( split test.fs: all tests passed) cr
bye
