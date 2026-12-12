\ Unit tests of local instances (src/front/local-instances.fs; Forth
\ review of small-tactics-1, 2026-11-26, finding 1) over decide's slice
\ of Init in an authoring run, by the classes of docs/development/
\ TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: isClass? (lf-class-whnf?) a class, none, none past whnf
\    (Ne, a projection), a class past whnf (DecidableEq; also at
\    synthPending's class test), unsupported under binders; through text, an instance problem of a class a
\    local instance has is answered by it (statement slice D): a header
\    parameter (explicit or instance implicit, named inferInstance too),
\    a DecidableEq parameter, a have's local, intro's local after revert
\    are taken (0), and the statement's own decide True with a local
\    Decidable True leaves rfl a goal it cannot close by reduction (Lean
\    refuses it; LeanForth's rfl answers not supported yet, 93); a local
\    of no class leaves the search as it was; the locals of by-let:,
\    by-have: with a term, by-obtain[, by-generalize: and by-intros are
\    marked, by-rename: keeps the mark, by-clear drops it; a class only
\    past default whnf (id) is none, isClassExpensive? being reducible;
\    a local instance of Π type with an instance-implicit binder ordered
\    by it (accepted), a binder named __i not supported yet (139);
\ 2. malformed input: none of its own (the types are the elaborator's);
\ 3. records: the local's class is the class's name in the context's
\    names, the one instances.fs's guard compares;
\ 4. interfaces: lf-local-classed keeps a local of no class as it is;
\ 5. resources: the locals' slab given room for j in turn, each run
\    through text (tests/support/meta-sweeps.fs): the answer or full;
\    every heap allocation refused in turn, a parameter of type Ne; the
\    search's slabs of local instances (it-out, sy-insts, sy-lorder)
\    given room for j in turn;
\ 6. state: a new copy for the mark, the local before unchanged.
\ The terms are compared with pinned Lean's in check.py here (li-*.lf).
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
T{ s" tests/front/decide-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/decide-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
: made ( x outcome -- x ) ok? 0= abort" local-instances test: not made" ;
: nm ( c-addr u -- name ) lfa-intern ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: fresh ( -- ) lf-view-empty lf-mctx-view! ;
: binder ( type c-addr u -- fvar )
  nm swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: local-of ( type -- local ) lf-lctx-local made 0 0 lf-local-new made ;
: class-named? ( local c-addr u -- flag ) rot lf-local-class -rot nm lf-name-same? ;
: ne ( a b -- t ) s" Ne" 2swap 2 lf-mk-app-m ;
: dec ( p -- t ) s" Decidable" rot 1 lf-mk-app-m ;
: ttrue ( -- t ) s" True" lf-mk-const0 ;
create xs 1 cells allot
: all-x ( e fvar -- t ) xs ! xs 1 lf-mk-forall-fvars ;
: answer ( type -- flag outcome ) lf-class-whnf? dup ok? if over if rot drop then then ;

\ ---- 1. isClass?: quick, past whnf, unsupported under binders.
fresh
nat s" a" binder constant fa
nat s" b" binder constant fb
nat s" x" binder constant fx
s" Prod" nat nat 2 lf-mk-app-m s" p" binder constant fp
T{ ttrue dec answer nat answer -> true outcome-ok false outcome-ok }T
T{ fa fb ne answer s" DecidableEq" nat 1 lf-mk-app-m answer
   -> false outcome-ok true outcome-ok }T
T{ fx fb ne fx all-x answer -> false outcome-unsupported }T
\ A projection of a local stays one past whnf: isClassApp? none.
T{ fp s" Prod" nm 0 lf-proj-of made answer -> false outcome-ok }T

\ ---- 3, 4, 6. lf-local-classed: the class's name; none kept as it is.
ttrue dec local-of constant ld
T{ ld lf-local-classed made dup ld <> swap s" Decidable" class-named? ld lf-local-class
   -> true true 0 }T
s" DecidableEq" nat 1 lf-mk-app-m local-of constant lq
T{ lq lf-local-classed made s" Decidable" class-named? -> true }T
\ An implementation detail of a class's type is kept as it is (Lean's
\ withNewLocalInstances skips it: isImplementationDetail).
ttrue dec lf-lctx-local made 0 lf-local-impl-detail lf-local-new made constant li-detail
T{ li-detail lf-local-classed made li-detail = li-detail lf-local-class -> true 0 }T
fa fb ne local-of constant ln
T{ ln lf-local-classed made ln = ln lf-local-class -> true 0 }T
T{ fx fb ne fx all-x local-of lf-local-classed nip -> outcome-unsupported }T
fresh
\ At synthPending's class test (synth.fs's sy-class-type?, isClass?;
\ review simp-family-2 L5): a synthetic metavariable whose type is a
\ reducible alias of a class (DecidableEq Nat, past whnfR a Π into
\ Decidable) passes it, as in Lean, where the quick test alone (undef)
\ used to refuse it; the search of a Π goal (Lean's preprocess under
\ forallTelescopeReducing) is not ported, so the answer is unsupported,
\ never false (no class) and never filled.
s" DecidableEq" nat 1 lf-mk-app-m mv-synthetic lf-mvar-new made constant deq-mv
: assigned? ( mvar -- flag ) lf-mvar-value dup if nip then ;
T{ deq-mv sy-pending-ok? -> true outcome-ok }T
T{ deq-mv lf-synth-pending deq-mv assigned? -> false outcome-unsupported false }T

\ ---- 1. Through text: a local instance of the class asked answers the
\ problem (0; the terms are compared with pinned Lean's in check.py's
\ li-*.lf); a local of no class leaves the
\ search alone.
: hh ( -- c-addr u ) s" Nat explicit: a Nat explicit: b a b = explicit: h a b =" ;
: hd ( -- c-addr u ) s" Nat explicit: a Nat explicit: b a b = Decidable instance: d a b = explicit: h a b =" ;
: have-ii ( -- c-addr u ) s" a b = Decidable by-have-by: e by-infer-instance by-end ' h by-exact" ;
T{ hd have-ii tactic-ran -> 0 }T
lf-tac-forget
T{ s" Nat explicit: a Nat explicit: b a b = Decidable explicit: inferInstance a b = explicit: h a b ="
   have-ii tactic-ran -> 0 }T
lf-tac-forget
T{ s" Nat DecidableEq explicit: d Nat explicit: a Nat explicit: b a b = explicit: h a b =" have-ii
   tactic-ran -> 0 }T
lf-tac-forget
T{ s" True Decidable explicit: d True True =" s" True Decidable by-have-by: e by-infer-instance by-end by-rfl"
   tactic-ran -> 0 }T
lf-tac-forget
\ The statement's decide (Lean elaborates it with d, and rfl fails: 97,
\ the sides not definitionally equal, since isDefEqProj is ported, simp
\ batch 2 B1; before it, unsupported, 93). Pinned Lean 4.35.0 refuses its
\ twin, theorem c (d : Decidable True) : decide True = true := by rfl,
\ with "Tactic `rfl` failed: The left-hand side decide True is not
\ definitionally equal to the right-hand side true" (2026-12-09), and
\ accepts it with the global instance (no d).
T{ s" True Decidable explicit: d True Decidable.decide Bool.true =" s" by-rfl" tactic-ran -> 97 }T
lf-tac-forget
\ A have's local is one (assert, then intro), and intro's after revert.
T{ hh s" a b = Decidable by-have-by: e by-infer-instance by-end a b = Decidable by-have-by: f by-infer-instance by-end ' h by-exact"
   tactic-ran -> 0 }T
lf-tac-forget
T{ s" True Decidable explicit: d True True =" s" ' d by-revert by-intro: e True Decidable by-have-by: f by-infer-instance by-end by-rfl"
   tactic-ran -> 0 }T
lf-tac-forget
\ A local of another class, or of none (Ne past whnf), changes nothing;
\ one of the class for another type is tried and fails, the global
\ instance then taken (as Lean, which tries d first).
T{ hh have-ii tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a b ≠ explicit: k a b = explicit: h a b =" have-ii tactic-ran -> 0 }T
T{ s" Nat Inhabited explicit: i Nat explicit: a Nat explicit: b a b = explicit: h a b =" have-ii tactic-ran
   -> 0 }T
T{ s" True Decidable explicit: d Nat explicit: a Nat explicit: b a b = explicit: h a b =" have-ii tactic-ran
   -> 0 }T
lf-tac-forget

\ ---- 1, 6. The other paths that make a local (re-check of the Forth
\ review, finding 2; probes li09-li14, li18, li20 and li01 of 2026-11-26
\ against pinned Lean): by-let:'s local (a dependent let; Lean uses e),
\ by-have:'s with a term, by-obtain['s, by-generalize:'s and by-intros'
\ after revert are local instances (0: Lean uses them; with Decidable
\ True Lean refuses rfl, LeanForth's rfl 97 as well since isDefEqProj
\ is ported, simp batch 2 B1: pinned Lean 4.35.0 refuses each of the four
\ twins below, have e : Decidable True := instDecidableTrue, obtain ⟨d, _⟩
\ := h2, generalize instDecidableTrue = d and revert d; intros, each then
\ have k : decide True = true := by rfl, with the message above,
\ 2026-12-09), by-rename: keeps the mark (Lean uses e2)
\ and by-clear removes the local with it (accepted, as Lean); a type that
\ is a class only past whnf at default transparency is none, as id is
\ implicit_reducible (Prelude.lean:131) and isClassExpensive? runs
\ withReducible: accepted with the global instance, as Lean.
: dec-k ( -- c-addr u ) s" True Decidable.decide Bool.true = by-have-by: k by-rfl by-end ' h by-exact" ;
: hdt ( -- c-addr u ) s" Nat explicit: a Nat explicit: b True Decidable explicit: d a b = explicit: h a b =" ;
T{ hh s" True Decidable instDecidableTrue by-let: e True Decidable by-have-by: f by-infer-instance by-end ' h by-exact"
   tactic-ran -> 0 }T   lf-tac-forget
\ A let local of a class with NO global instance is an instance (review of batch 7, round 3,
\ R1: fault sm1-local-instance-let-unmarked survived): let accepted, the have twin refused.
T{ hh s" Nat Inhabited 5 Inhabited.mk by-let: e Inhabited.default 5 = by-have-by: k by-rfl by-end ' h by-exact"
   tactic-ran -> 0 }T   lf-tac-forget
T{ hh s" Nat Inhabited 5 Inhabited.mk by-have: e Inhabited.default 5 = by-have-by: k by-rfl by-end ' h by-exact"
   tactic-ran -> 97 }T   lf-tac-forget
T{ hh s" True Decidable instDecidableTrue by-have: e True Decidable.decide Bool.true = by-have-by: k by-rfl by-end ' h by-exact"
   tactic-ran -> 97 }T   lf-tac-forget
T{ s" Nat explicit: a Nat explicit: b ' Eq instDecidableTrue $ Exists explicit: h2 a b = explicit: h a b ="
   s" ' h2 by-obtain[ << d _ >> ] True Decidable.decide Bool.true = by-have-by: k by-rfl by-end ' h by-exact"
   tactic-ran -> 97 }T   lf-tac-forget
T{ hh s" instDecidableTrue by-generalize: d True Decidable by-have-by: f by-infer-instance by-end ' h by-exact"
   tactic-ran -> 0 }T   lf-tac-forget
T{ hh s" instDecidableTrue by-generalize: d True Decidable.decide Bool.true = by-have-by: k by-rfl by-end ' h by-exact"
   tactic-ran -> 97 }T   lf-tac-forget
T{ hdt s" by-revert[ d ] by-intros True Decidable.decide Bool.true = by-have-by: k by-rfl by-end ' h by-exact"
   tactic-ran -> 97 }T   lf-tac-forget
T{ hdt s" True Decidable by-rename: e2 True Decidable by-have-by: e by-infer-instance by-end ' h by-exact"
   tactic-ran -> 0 }T   lf-tac-forget
T{ hdt s" ' d by-clear True Decidable.decide Bool.true = by-have-by: k by-rfl by-end ' h by-exact" tactic-ran
   -> 0 }T
T{ s" Nat explicit: a Nat explicit: b True Decidable id explicit: d a b = explicit: h a b ="
   s" True Decidable by-have-by: e by-infer-instance by-end ' h by-exact" tactic-ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b True Decidable id explicit: d a b = explicit: h a b =" dec-k
   tactic-ran -> 0 }T

\ ---- 1. Statement slice D: a local instance of Π type whose binder is
\ instance implicit has that binder as its synthesis order (getInstances,
\ SynthInstance.lean:231-238), a subgoal the newest local answers
\ (accepted; the term is pinned Lean's in li-statement.lf's li_pi_local);
\ a binder named __i is an implementation detail in Lean, no local
\ instance: not supported yet (139).
: pi-local ( -- c-addr u )
  s" Nat Inhabited instance: i  Nat Add  ∀  explicit: h  Nat Inhabited explicit: j  Nat explicit: a  a a +  a a +  =" ;
T{ pi-local s" by-rfl" tactic-ran -> 0 }T   lf-tac-forget
T{ s" Nat Add explicit: __i  Nat explicit: a  a a +  a a +  =" s" by-rfl" tactic-ran -> 139 }T
lf-tac-forget
T{ s" Nat Add explicit: __i  Nat explicit: a  a a = " s" by-rfl" tactic-ran -> 139 }T
lf-tac-forget
\ One underscore is no implementation detail: _i is a local instance.
T{ s" Nat Add explicit: _i  Nat explicit: a  a a +  a a +  =" s" by-rfl" tactic-ran -> 0 }T
lf-tac-forget
\ A fun's binder named __x too (elabFunBinderViews' kind, Binders.lean
\ :434); the anonymous name is none (isImplementationDetail of anonymous
\ is false).
T{ s" Nat explicit: __x  __x  fun  Nat explicit: y  y  fun  =" s" by-rfl" tactic-ran -> 139 }T
lf-tac-forget
T{ 0 eb-detail? -> false }T

\ ---- 2. Malformed input: a class record the context's names do not
\ hold: invalid, never a search without the local instances.
T{ 999999 it-locals -> outcome-invalid }T

\ ---- 5. Resources: the locals' slab short of room, each j in turn; every
\ heap allocation refused in turn: the answer, or full. Slice D: the
\ search's slabs of local instances (getInstances' cells it-out, the
\ cache lookup's sy-insts, a local's synthesis order sy-lorder) short of
\ room, each j in turn.
: p-mark ( x -- code outcome ) drop hd have-ii text-full ;
: p-ne ( x -- code outcome )
  drop s" Nat explicit: a Nat explicit: b a b ≠ explicit: k a b = explicit: h a b =" s" ' h by-exact" text-full ;
: p-pi ( x -- code outcome ) drop pi-local s" by-rfl" text-full ;
' lv-locals sweep-slab-xt !
T{ 0 ' p-mark slab-sweep swept? -> true }T
T{ 0 ' p-ne heap-sweep swept? -> true }T
' it-out sweep-slab-xt !
T{ 0 ' p-mark slab-sweep swept? -> true }T
' sy-insts sweep-slab-xt !
T{ 0 ' p-mark slab-sweep swept? -> true }T
' sy-lorder sweep-slab-xt !
T{ 0 ' p-pi slab-sweep swept? -> true }T
' sy-tried sweep-slab-xt !
T{ 0 ' p-mark slab-sweep swept? -> true }T
lf-tac-forget
.( local-instances test.fs: all tests passed) cr
bye
