\ Unit tests of simp group 3 (plan row FE9, docs/design/TACTIC_SIMP.md
\ slices SL1b and SL2): src/front/simp/main.fs's binder visits
\ (simpLambda, simpForall, simpArrow), telescope.fs's lf-locals-mark,
\ lf-locals-back and lf-binder-local, and infer.fs's instantiation before
\ a lambda's type is closed, over the simp slice and its format-4 data,
\ by the classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: a lambda (one and two binders) with and without a proof
\    (funext, the newest variable first); a ∀ whose domain is a
\    proposition, kept (forall_congr) or rewritten (forall_prop_domain_
\    congr, not supported yet); a ∀ that is no proposition (dsimp, not
\    supported yet); a goal with a binder through the tactic's text;
\ 2. interfaces: the binder visit's scope (the view and the local context
\    as they were after a run and after a throw below a binder);
\ 3. resources: every heap allocation of a binder walk refused in turn,
\    and sm-xs limited in turn: the answer or full.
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
: made ( x outcome -- x ) ok? 0= abort" simp-3: not made" ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: decl ( c-addr u -- d ) lfa-intern lf-menv-find made ;
: simp ( e -- e' h ) lf-simp-max-steps lf-simp ;
: simp-outcome ( e -- outcome ) ['] simp catch dup if nip lf-meta-outcome else nip nip then ;
: head? ( e c-addr u -- flag ) rot lf-meta-head -rot lf-meta-const-named? ;
: add-hyp ( h -- ) false lf-simp-stx-origin ['] lf-simp-add-term catch abort" simp-3: no rule" ;
: with-self ( -- ) lf-simp-set-new s" eq_self" decl true lf-simp-add-decl ;

\ ---- 1. simpLambda. fun x => x + 0 (from Nat.add_zero's statement) is
\ fun x => x by Nat.add_zero, an rfl theorem: no proof. fun x => x = a
\ with h : a = b is fun x => x = b, by funext (fun x => congrArg (Eq x)
\ h); two binders, funext (fun x => funext (fun y => ..)), the outer for
\ x. A body nothing rewrites: the lambda itself, no proof.
nat s" x" binder constant x0   nat s" y" binder constant y0
nat s" a" binder constant a0   nat s" b" binder constant b0
a0 b0 lf-mk-eq s" h" binder constant h0
create x-cell x0 ,   create xy-cells x0 , y0 ,
: plus0 ( fvar -- e )
  >r s" Nat.add_zero" decl lf-menv-type rp@ 1 lf-meta-instantiate-forall made
  r> drop lf-eq? drop rot drop drop ;
: lam-x ( -- e ) x0 plus0 x-cell 1 lf-mk-lambda-fvars ;
: id-x ( -- e ) x0 x-cell 1 lf-mk-lambda-fvars ;
: with-rfl ( -- ) with-self s" Nat.add_zero" decl true lf-simp-add-decl ;
: with-h ( -- ) with-self h0 add-hyp ;
: x=a ( cells n -- e ) x0 a0 lf-mk-eq -rot lf-mk-lambda-fvars ;
: x=b ( cells n -- e ) x0 b0 lf-mk-eq -rot lf-mk-lambda-fvars ;
T{ with-rfl lam-x simp swap id-x lf-meta-eqv drop -> lf-simp-none true }T
T{ with-h x-cell 1 x=a simp swap x-cell 1 x=b lf-meta-eqv drop swap s" funext" head?
   -> true true }T
T{ with-h id-x simp swap id-x lf-meta-eqv drop -> lf-simp-none true }T
\ Two binders by definition: fun x y => x + 0 is fun x y => x. With a
\ proof, the outer funext's mkAppM unifies β x with fun y => ..'s type,
\ a pi whose level is inferred nested (statement slice B; unsupported
\ before): funext (fun x => funext (fun y => ..)), as Lean's.
: xy+0 ( -- e ) x0 plus0 xy-cells 2 lf-mk-lambda-fvars ;
: xy-x ( -- e ) x0 xy-cells 2 lf-mk-lambda-fvars ;
T{ with-rfl xy+0 simp swap xy-x lf-meta-eqv drop -> lf-simp-none true }T
: inner ( h -- lam? body ) lf-term-second@ dup lf-term-tag@ lf-tag-lam = swap lf-term-second@ ;
T{ with-h xy-cells 2 x=a simp swap xy-cells 2 x=b lf-meta-eqv drop
   over s" funext" head? rot inner s" funext" head? -> true true true true }T

\ ---- 1. simpForall. A domain that is a proposition: ∀ hp : p, hp = hp
\ is ∀ hp : p, True (forall_congr of eq_self); with q : Prop and the rule
\ p = q the domain has a proof: forall_prop_domain_congr, not supported
\ yet (unsupported). A ∀ that is no proposition, ∀ n, n = n -> Nat:
\ dsimp, not supported yet.
x0 x0 lf-mk-eq lf-infer! constant prop
prop s" p" binder constant p0   prop s" q" binder constant q0
p0 s" hp" binder constant hp0   create hp-cell hp0 ,
: all-hp ( -- e ) hp0 hp0 lf-mk-eq hp-cell 1 lf-mk-forall-fvars ;
T{ with-self all-hp simp s" forall_congr" head? swap lf-term-second@ s" True" head?
   -> true true }T
p0 q0 lf-mk-eq s" hpq" binder constant hpq0
T{ with-self hpq0 add-hyp all-hp simp-outcome -> outcome-unsupported }T
\ The same refusal where the body alone would make no change: ∀ hp : p,
\ P hp, P a predicate on p's proofs (its argument a proof, kind cast,
\ never simplified). The refusal above is also reached by another way:
\ hp = hp is @Eq p hp hp, whose automatic congruence rewrites p again
\ and needs its theorem's proof; here only the domain's proof is
\ refused (fault prop-domain-proof-taken).
p0 prop lf-term-pi lf-made! s" P" binder constant pp0
T{ with-self hpq0 add-hyp pp0 hp0 lf-mk-app hp-cell 1 lf-mk-forall-fvars simp-outcome
   -> outcome-unsupported }T
\ ∀ x, x = a with h: ∀ x, x = b by forall_congr; the arrow x = a -> p:
\ x = b -> p by implies_congr, its domain alone rewritten.
: all-x=a ( -- e ) x0 a0 lf-mk-eq x-cell 1 lf-mk-forall-fvars ;
T{ with-h all-x=a simp s" forall_congr" head? swap x0 b0 lf-mk-eq x-cell 1 lf-mk-forall-fvars
   lf-meta-eqv drop -> true true }T
: dom-arrow ( -- e ) x0 a0 lf-mk-eq p0 lf-term-pi lf-made! ;
T{ with-h dom-arrow simp s" implies_congr" head? swap lf-term-first@ x0 b0 lf-mk-eq
   lf-meta-eqv drop -> true true }T
create n-cell x0 ,
: all-n ( -- e ) x0 x0 lf-mk-eq nat lf-term-pi lf-made! n-cell 1 lf-mk-forall-fvars ;
T{ with-self all-n simp-outcome -> outcome-unsupported }T

\ ---- 1. The automatic congruence (tryAutoCongrTheorem?, simp/congr.fs):
\ decide (x + 0 = x) i with Nat.add_zero alone: its eq argument changed
\ by definition, its instance (a subsingleton argument) kept: decide
\ (x = x) i, no proof. With h, decide (x = a) j is decide (x = b) with
\ the instance trySynthInstance finds (instDecidableEqNat x b), by the
\ library's realized Decidable.decide.congr_simp (format 4.1's data).
: decide-of ( p inst -- e ) s" Decidable.decide" lf-mk-const0 rot lf-mk-app swap lf-mk-app ;
: dec-type ( p -- t ) s" Decidable" lf-mk-const0 swap lf-mk-app ;
x0 plus0 x0 lf-mk-eq constant x+0=x
x+0=x dec-type s" i" binder constant i0
x0 a0 lf-mk-eq dec-type s" j" binder constant j0
: only-add0 ( -- ) lf-simp-set-new s" Nat.add_zero" decl true lf-simp-add-decl ;
T{ only-add0 x+0=x i0 decide-of simp swap x0 x0 lf-mk-eq i0 decide-of lf-meta-eqv drop
   -> lf-simp-none true }T
T{ with-h x0 a0 lf-mk-eq j0 decide-of simp s" Decidable.decide.congr_simp" head?
   swap lf-term-second@ s" instDecidableEqNat" head? -> true true }T
\ The record's kinds other than the computed ones (Lean then builds the
\ theorem itself, mkCongrSimpCore?, not ported): unsupported, the kind
\ put back after. An eq argument without a proof is Eq.refl of itself.
: sa-n-set ( e n -- ) swap sm-push sa sa-n ! ;
: dec-kinds ( -- addr )
  s" Decidable.decide" lfa-intern lf-menv-data-decl drop simp-realized 2drop
  simp-realized-kinds drop ;
T{ dec-kinds dup @ 0 rot ! with-h x0 a0 lf-mk-eq j0 decide-of simp-outcome swap dec-kinds !
   -> outcome-unsupported }T
T{ x0 lf-simp-none lf-simp-proof s" Eq.refl" head? x0 h0 lf-simp-proof -> true h0 }T
\ Result.getProof' (lf-simp-proof', Types.lean:569): a proof kept; with
\ none, Eq.refl of the new term when the two are definitionally equal
\ (b + 0 and b), else that proof with the expected type src = e (a and b:
\ id (a = b) (Eq.refl b)).
b0 plus0 constant b+0
: hinted ( -- p ) a0 b0 lf-simp-none lf-simp-proof' ;
T{ a0 b0 h0 lf-simp-proof' -> h0 }T
T{ b+0 b0 lf-simp-none lf-simp-proof' b0 lf-mk-eq-refl lf-eqv! -> true }T
T{ hinted b0 lf-mk-eq-refl a0 b0 lf-mk-eq lf-mk-expected-type-hint lf-eqv! -> true }T
T{ hinted s" id" head? -> true }T
\ tryAutoCongrTheorem?'s eq arguments (sc-eq-vals, Types.lean:902) of
\ @Eq Nat a (b + 0), a's result b by h and b + 0's b by definition: the
\ values a b h, then b + 0, b and getProof''s Eq.refl b (not of b + 0).
: eq-act ( -- )
  a0 b+0 lf-mk-eq 3 sa-n-set sc-args slab-count sa sa-xs !
  lf-ck-fixed nat sc-claim lf-ck-eq a0 sc-claim lf-ck-eq b+0 sc-claim ;
: eq-vals ( -- base )
  eq-act b0 h0 1 sc-result! b0 lf-simp-none 2 sc-result!
  sm-xs slab-count 1 sc-eq-vals 2 sc-eq-vals ;
: eq-done ( base -- ) sm-xs slab-cut sc-cut sm-pop ;
: xs@ ( base k -- x base ) over + sm-xs slab-at @ swap ;
T{ eq-vals 0 xs@ 1 xs@ 2 xs@ 3 xs@ 4 xs@ 5 xs@ eq-done b0 lf-mk-eq-refl lf-eqv!
   -> a0 b0 h0 b+0 b0 true }T
\ The words alone, on an activation of their own: the old instance kept
\ when its type is the new class; kinds of another number differ; the
\ realized theorem of a head that is no constant, a constant the data
\ does not hold, or one without a record: unsupported.
T{ j0 x0 a0 lf-mk-eq dec-type sc-new-inst -> j0 }T
: realized-of ( e -- outcome )
  sm-push ['] sc-realized catch ?dup if lf-meta-outcome else drop outcome-ok then sm-pop ;
T{ x0 a0 lf-mk-eq j0 decide-of 2 sa-n-set dec-kinds 1 sc-kinds= sm-pop -> false }T
T{ x0 x0 lf-mk-app realized-of -> outcome-unsupported }T
T{ s" zz.none" lfa-intern 0 lf-mk-const-id x0 lf-mk-app realized-of -> outcome-unsupported }T
T{ s" Nat.succ" lf-mk-const0 x0 lf-mk-app realized-of -> outcome-unsupported }T
\ A cast argument (a proof whose type mentions a rewritten argument):
\ @Fin.mk x (x + 0) h with h : x + 0 < x (kinds fixed, eq, cast), x + 0
\ to x by definition, needs the automatic theorem Fin.mk.congr_simp,
\ which this slice's data does not hold (Lean makes it in the user's
\ file, mkCongrSimpCore?): unsupported. (removeUnnecessaryCasts, simp
\ batch 6 A2: tests/front/simp-meta.fs and the Init cases.)
: lt ( a b -- e ) >r >r s" LT.lt" x+0=x lf-level! lf-mk-const1 nat lf-mk-app
  s" instLTNat" lf-mk-const0 lf-mk-app r> lf-mk-app r> lf-mk-app ;
x0 plus0 x0 lt s" hlt" binder constant hlt0
: fin-mk ( -- e ) s" Fin.mk" lf-mk-const0 x0 lf-mk-app x0 plus0 lf-mk-app hlt0 lf-mk-app ;
T{ with-rfl fin-mk simp-outcome -> outcome-unsupported }T
\ The theorem's right side and proof after the arguments (sc-uncast,
\ Types.lean:912-919), on an activation's flags set by hand: with a cast
\ the right side's unnecessary casts are removed (Nat.succ (Eq.ndrec a
\ (Eq.refl x)) is Nat.succ a, simp/types.fs's lf-simp-remove-casts) and,
\ with no argument's proof, the proof dropped (none); a proof is kept,
\ and without a cast the right side as it is.
: rec-refl ( a -- e ) >r s" Eq.ndrec" lf-mk-const0 x0 lf-mk-app x0 lf-mk-app x0 lf-mk-app
  r> lf-mk-app x0 lf-mk-app x0 lf-mk-eq-refl lf-mk-app ;
: succ-cast ( -- e ) s" Nat.succ" lf-mk-const0 a0 rec-refl lf-mk-app ;
: uncast ( flags -- e' h' ) succ-cast 1 sa-n-set sa sa-flags ! succ-cast h0 sc-uncast sm-pop ;
T{ sc-has-cast uncast lf-simp-none? swap lf-term-second@ a0 = -> true true }T
T{ sc-has-cast sc-has-proof or uncast h0 = swap lf-term-second@ a0 = -> true true }T
T{ sc-has-proof uncast h0 = swap lf-term-second@ s" Eq.ndrec" head? -> true true }T
\ visitFn: decide p j with the rule Decidable.decide = g2 (post): the
\ arguments unchanged, the head rewritten with a proof, which Lean
\ carries through each argument by Meta.mkCongrFun (its general build,
\ app-builder.fs, simp batch 5 A); then g2's application, whose kinds
\ fun-info reads from the local g2's type (simp batch 6, A1). Here g2's
\ type is Decidable.decide's, decoded from the library: its binder kinds
\ are the export's, which may be another binder's, never g2's own (review
\ of simp batch 7, M1, second round; before, simp gave g2 (x = a) j with
\ a proof), so simp stops unsupported. simp-meta.fs keeps locals whose
\ types the text made.
s" Decidable.decide" decl lf-menv-type s" g2" binder constant g20
s" Decidable.decide" lf-mk-const0 g20 lf-mk-eq s" hd" binder constant hd0
: g-app ( g -- e ) x0 a0 lf-mk-eq lf-mk-app j0 lf-mk-app ;
T{ with-self hd0 add-hyp s" Decidable.decide" lf-mk-const0 g-app simp-outcome
   -> outcome-unsupported }T

\ ---- 1, 2. Congruence lemmas (simp/congr.fs). A constant the data does
\ not hold has no lemma. ite p ip x x with p = q: ite_congr modifies the
\ condition, but no instance of Decidable q is found (synthesizeArgs
\ leaves it open), so the lemma answers none, and the automatic
\ congruence needs its theorem's proof: unsupported.
T{ s" zz.none" lfa-intern 0 lf-mk-const-id sc-congr-run -> 0 0 }T
p0 dec-type s" ip" binder constant ip0
: ite-p ( -- e ) s" ite" nat lf-level! lf-mk-const1 nat lf-mk-app p0 lf-mk-app ip0 lf-mk-app
  x0 lf-mk-app x0 lf-mk-app ;
T{ with-self hpq0 add-hyp ite-p simp-outcome -> outcome-unsupported }T
\ The @[congr] lemma comes first (congr, Main.lean:637), its instance
\ synthesized (instDecidableEqNat x b): if x = a then x else x with h is
\ proved by ite_congr, not by the library's ite.congr_simp.
: ite-xa ( -- e ) s" ite" nat lf-level! lf-mk-const1 nat lf-mk-app x0 a0 lf-mk-eq lf-mk-app
  j0 lf-mk-app x0 lf-mk-app x0 lf-mk-app ;
T{ with-h ite-xa simp nip s" ite_congr" head? -> true }T
\ forallTelescopeReducing of a hypothesis's type (sc-forall): outParam
\ (∀ n, n + 0 = n) unfolds (reducible) to the ∀, whose binder is opened:
\ the body n' + 0 = n', one local more, put back after.
: add0-ty ( -- t ) s" Nat.add_zero" decl lf-menv-type ;
: out-add0 ( -- t ) s" outParam" add0-ty lf-level! lf-mk-const1 add0-ty lf-mk-app ;
: forall-body ( -- flag n )
  lf-locals-mark sm-xs slab-clear out-add0 sc-forall lf-eq-app? sm-xs slab-count
  2swap lf-locals-back sm-xs slab-clear ;
T{ forall-body -> true 1 }T
\ An Iff lemma (simp batch 5 A): ∃ hp : p, hp = hp is ∃ hp : p, True by
\ exists_prop_congr, whose proof goes through propext; its hypotheses
\ are Iffs (mkIffOfEq: Iff.of_eq of eq_self's proof, of Eq.refl p), the
\ first's right side q' h with an argument (q' := fun h => True, over
\ zs = [h]).
: ex-of ( body -- e )
  hp-cell 1 lf-mk-lambda-fvars s" Exists" lf-level-zero-node lf-mk-const1 p0 lf-mk-app
  swap lf-mk-app ;
: ex-hp ( -- e' h ) with-self hp0 hp0 lf-mk-eq ex-of simp ;
T{ ex-hp s" propext" head? swap s" True" lf-mk-const0 ex-of lf-meta-eqv drop -> true true }T
T{ ex-hp nip lf-term-second@ s" exists_prop_congr" head? -> true }T
\ dite_congr: its hypotheses' right sides u h and v h have an argument:
\ dite (x = a) (fun _ => x) (fun _ => x) with h is dite (x = b) ..
\ (?u := fun h => x over zs = [h]), its instance synthesized.
x0 a0 lf-mk-eq s" ht" binder constant ht0   x0 a0 lf-mk-eq lf-mk-not s" hn" binder constant hn0
create ht-cell ht0 ,   create hn-cell hn0 ,
: dite-xa ( -- e )
  s" dite" nat lf-level! lf-mk-const1 nat lf-mk-app x0 a0 lf-mk-eq lf-mk-app j0 lf-mk-app
  x0 ht-cell 1 lf-mk-lambda-fvars lf-mk-app x0 hn-cell 1 lf-mk-lambda-fvars lf-mk-app ;
T{ with-h dite-xa simp s" dite_congr" head? swap 1 5 lf-meta-nth-arg x0 b0 lf-mk-eq lf-meta-eqv
   drop -> true true }T
\ mkIffOfEq's Lean error (a proof of no Eq) fails the hypothesis, false;
\ a proof that is a metavariable of an outer depth gives Lean's
\ Iff.of_eq ?h (mkAppM keeps such a metavariable, prover batch B).
T{ hp0 sc-iff-fits? -> false }T
p0 q0 lf-mk-eq mv-natural lf-mvar-new made constant mpq
T{ mpq ' lf-mk-iff-of-eq catch nip -> 0 }T

\ ---- 2. The scope: after a run below binders, and after a throw below
\ one (a let variable in a lambda's body, reduceFVar's case not ported),
\ the view and the local context are as they were.
: scope@ ( -- count view ) lf-lctx-count @ lf-mctx-view ;
: scope-kept? ( count view xt -- flag outcome )
  catch dup if lf-meta-outcome else drop outcome-ok then
  >r scope@ rot = -rot = and r> ;
: lam-xy ( -- e' ) with-rfl xy+0 simp drop ;
: lam-x-h ( -- e' ) with-h x-cell 1 x=a simp drop ;
: run-lam ( -- ) lam-x-h drop lam-xy drop ;
T{ scope@ ' run-lam scope-kept? -> true outcome-ok }T
nat x0 s" l" lfa-intern false lf-let-decl-new lf-mctx-view! constant l0
: lam-l ( -- e ) l0 x-cell 1 lf-mk-lambda-fvars ;
: run-let ( -- ) with-self lam-l simp 2drop ;
T{ scope@ ' run-let scope-kept? -> true outcome-unsupported }T
\ Each scope's own end, on an activation of its own (the whole walk's
\ lf-with-new-locals would hide a leak): a binder local opened after the
\ mark, then sm-unscope (a binder visit), sc-hyp-close (a congruence
\ hypothesis) or sc-close (the lemma's metavariables): the view, the
\ local context and sm-xs as before.
: open-x ( -- ) all-x=a nat sm-local drop ;
: unscope-run ( -- ) lam-x sm-push sm-scope open-x sm-unscope sm-pop ;
: hyp-close-run ( -- )
  lam-x sm-push 0 1 sc-push lf-locals-mark sa sa-scope 2!
  sm-xs slab-count sc sc-hxs ! open-x sc-hyp-close sc-pop sm-pop ;
: close-run ( -- )
  lam-x sm-push 0 1 sc-push sc-open x0 sm-xs slab-push lf-must sc-close sc-pop sm-pop ;
: xs-kept? ( xt -- flag outcome flag' )
  sm-xs slab-count >r scope@ rot scope-kept? sm-xs slab-count r> = ;
T{ ' unscope-run xs-kept? ' hyp-close-run xs-kept? ' close-run xs-kept?
   -> true outcome-ok true true outcome-ok true true outcome-ok true }T
\ processCongrHypothesis's modified (Main.lean:552, sc-modified?): a
\ proof, or a left side changed by definition under the hypothesis's
\ locals; a change by definition with no local, or none, is not.
: hyp-open ( lhs n -- )
  lam-x sm-push 0 1 sc-push sm-xs slab-count sc sc-hxs !
  0 ?do x0 sm-xs slab-push lf-must loop sc sc-lhs ! ;
: hyp-end ( -- ) sc sc-hxs @ sm-xs slab-cut sc-pop sm-pop ;
: modified? ( lhs n e' h -- flag ) 2>r hyp-open 2r> sc-modified? hyp-end ;
T{ b+0 1 b0 lf-simp-none modified? b+0 0 b0 lf-simp-none modified? -> true false }T
T{ b+0 1 b+0 lf-simp-none modified? b+0 0 b0 h0 modified? -> false true }T

\ ---- 3. The binder walks of fun x => x = a with h (a proof) and of
\ fun x y => x + 0 (two variables): sm-xs limited in turn (the answer
\ or full); then, for the walk with the proof, every heap allocation
\ refused in turn (the rules made before: the answer or full).
x-cell 1 x=a constant lam-a   xy+0 constant lam-xy0
: both-lams ( -- e' ) lam-a simp drop drop lam-xy0 simp drop ;
: caught ( xt -- e' outcome ) catch ?dup if lf-meta-outcome 0 swap else outcome-ok then ;
: p-lam ( x -- e' outcome ) drop ['] both-lams caught ;
with-h
' sm-xs sweep-slab-xt !   T{ 0 ' p-lam slab-sweep swept? -> true }T
: lam-anew ( -- ) sm-xs sweep-slab-anew sm-acts sweep-slab-anew ;
: just-a ( -- e' ) lam-a simp drop ;
: p-lam-a ( x -- e' outcome ) drop ['] just-a caught ;
' lam-anew sweep-slabs-xt !
T{ 0 ' p-lam-a heap-sweep swept? -> true }T
' noop sweep-slabs-xt !
\ The Iff lemma's walk (exists_prop_congr; review of simp batch 5, m2)
\ with room for j activations in sm-acts, every j in turn: the answer or
\ full, and no lemma record left in sc-acts after a throw out of the
\ lemma's hypotheses (sm-forget empties it, lf-simp-parts-reset).
: ex-e' ( -- e' ) hp0 hp0 lf-mk-eq ex-of simp drop ;
with-self
: no-records ( e' outcome -- e' outcome' ) sc-acts slab-count if drop outcome-invalid then ;
: p-ex ( x -- e' outcome ) drop ['] ex-e' caught no-records ;
' sm-acts sweep-slab-xt !   T{ 0 ' p-ex slab-sweep swept? -> true }T
\ sc-iff-proof in a lemma attempt whose conclusion is p ↔ q: a proof of
\ an Iff goes through propext (mkAppM under lf-meta-try); propext failing
\ on a proof of p (Lean's catch: none) answers false, the proof dropped;
\ with the store full its throw passes on (full, never false), the
\ record left to the walk's reset.
s" Iff" lf-mk-const0 p0 lf-mk-app q0 lf-mk-app constant iff-pq
s" Iff.refl" lf-mk-const0 p0 lf-mk-app constant refl-p
: with-iff ( i*x xt -- j*x ) 0 0 sc-push iff-pq sc sc-type ! execute sc-pop ;
T{ 0 hp0 ' sc-iff-proof with-iff -> 0 0 false }T
\ Not an Iff lemma: the proof as it is.
: with-eq ( i*x xt -- j*x ) 0 0 sc-push p0 q0 lf-mk-eq sc sc-type ! execute sc-pop ;
T{ 0 hp0 ' sc-iff-proof with-eq -> 0 hp0 true }T
T{ 0 refl-p ' sc-iff-proof with-iff swap s" propext" head? -> 0 true true }T
: iff-full-in ( -- ) 0 refl-p ['] sc-iff-proof with-iff ;
: room0-catch ( xt -- code ) 0 lf-terms sweep-room! >r catch r> lf-terms store-limit! drop ;
: iff-full ( -- outcome n )
  lf-term-sharing? false lf-term-sharing! ['] iff-full-in room0-catch lf-meta-outcome
  swap lf-term-sharing! sc-acts slab-count ;
T{ iff-full -> outcome-full 1 }T
T{ lf-simp-parts-reset sc-acts slab-count -> 0 }T
\ Every other failure of propext passes on as well, never false (re-check
\ R1 of 2026-12-10): unification out of fuel (exhausted). A proof that is
\ a metavariable of an outer depth gives Lean's propext ?h (mkAppM keeps
\ such a metavariable, as mkIffOfEq's above; prover batch B).
iff-pq mv-natural lf-mvar-new made constant m-iff
: iff-starved-in ( -- ) 1 lf-defeq-fuel! 0 refl-p ['] sc-iff-proof with-iff ;
: iff-thrown ( xt -- outcome n )
  catch 0 lf-defeq-fuel! lf-meta-outcome sc-acts slab-count lf-simp-parts-reset ;
T{ ' iff-starved-in iff-thrown -> outcome-exhausted 1 }T
T{ 0 m-iff ' sc-iff-proof with-iff swap s" propext" head? -> 0 true true }T
lf-simp-parts-reset

\ ---- 1. Through the tactic's text (each run a new authoring run: the
\ locals above are gone after it): the target ∀ a, a + 0 = a
\ (by-revert) and an arrow under a ∀ (simp-binders.lf's twins are
\ Lean's node for node, check.py); no progress below a binder (500).
T{ s" Nat explicit: a a 0 + a ="
   s" ' a by-revert by-simp-only[ ' Nat.add_zero ] by-intro: a ' True.intro by-exact"
   tactic-ran -> 0 }T
T{ s" Nat explicit: b Nat explicit: a a 0 + b = explicit: h a b ="
   s" ' h by-revert ' a by-revert by-simp-only[ ' Nat.add_zero ] by-intro: a by-intro: h ' h by-exact"
   tactic-ran -> 0 }T
T{ s" Nat explicit: b Nat explicit: c Nat explicit: d c d = explicit: h Nat explicit: a a 1 + b ="
   s" ' a by-revert by-simp-only[ ' h ]" tactic-ran lf-tac-forget -> 500 }T
\ An arrow whose domain alone is rewritten: implies_congr with Eq.refl
\ of the body.
T{ s" Nat explicit: a Nat explicit: b Nat explicit: c a c = explicit: h2 a b = explicit: h c b ="
   s" ' h by-revert by-simp-only[ ' h2 ] by-intro: h ' h by-exact" tactic-ran -> 0 }T
\ Through ite_congr (simp-congr.lf's twins): the condition, a branch; no
\ progress (500); decide's automatic theorem, the library's realized
\ Decidable.decide.congr_simp (simp-decide.lf's twin).
T{ s" Nat explicit: a Nat explicit: b a b = explicit: h a 0 = 1 2 ite b 0 = 1 2 ite ="
   s" by-simp-only[ ' h ]" tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b Nat explicit: c a b = explicit: h c 0 = a 2 ite c 0 = b 2 ite ="
   s" by-simp-only[ ' h ]" tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b Nat explicit: c a b = explicit: h c 0 = 1 2 ite c 0 = 1 3 ite ="
   s" by-simp-only[ ' h ]" tactic-ran lf-tac-forget -> 500 }T
T{ s" Nat explicit: a Nat explicit: b a b = explicit: h a 0 = Decidable.decide b 0 = Decidable.decide ="
   s" by-simp-only[ ' h ]" tactic-ran -> 0 }T
.( simp-3 test.fs: all tests passed) cr
bye
