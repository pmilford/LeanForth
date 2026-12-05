\ Unit tests of by-unfold and by-unfold[ ] (simp family slice 2, plan row
\ 9.4.8z19): tactics/unfold.fs over meta-tactic/unfold.fs's
\ lf-unfold-decl, delta.fs and transform.fs's lf-zeta-delta-fvar, over
\ the equation slice and its format-4.2 data, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: a definition of the text at the target, at a hypothesis,
\    at both, two names in order, a let variable at the target and at a
\    hypothesis, a hypothesis a tactic made, a recursive definition (its
\    eq_def) at the target and at a hypothesis; error 507 (no occurrence:
\    a second unfold of the same name, recursive or not, a constructor, a
\    theorem, a let variable absent from a hypothesis), error 508 (a
\    binder, a have's local); not supported yet: a definition whose data
\    the export left out (93), a term that is no constant or local, <-,
\    at[ * ] (99);
\ 2. interfaces: lf-unfold-decl on an inductive (the term itself, no
\    proof), on a library definition (its value), on a recursive one
\    (unapplied: unchanged; applied to constructors: the match reduced,
\    a proof), one left out (thrown unsupported), on an unknown name
\    (thrown invalid), and with format-4.1 data (thrown unsupported,
\    never "none");
\ 3. stack effects: each T{ }T checks the depth;
\ 5. resources: every heap allocation of a run refused in turn, the
\    transform's and delta's slabs and cache given back first: the
\    answer or full;
\ 6. state: a refused run leaves the next one working (lf-tac-forget).
\ The end-to-end runs against pinned Lean are check.py's. Nothing here
\ accepts a theorem: only the kernel's check does.
include ../../../support/heap-watch.fs
require ../../../support/tester.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/eqns-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/eqns-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
lf-meta-throw-base outcome-invalid - constant thrown-invalid
lf-meta-throw-base outcome-unsupported - constant thrown-unsupported
: code2 ( x y xt -- code ) catch dup if nip nip then ;
: dbl-def ( -- c-addr u ) s" def dbl Nat explicit: n Nat := n n + end dbl" ;
dbl-def tt-prelude 2!
: ran ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;
: nn ( -- c-addr u ) s" Nat explicit: n ' dbl n $ n n + =" ;
: nk ( -- c-addr u ) s" Nat explicit: n Nat explicit: m ' dbl n $ m = explicit: k n n + m =" ;
: nm ( -- c-addr u ) s" Nat explicit: n Nat explicit: m n m + n m + =" ;

\ ---- 1. Outcomes through LeanForth text.
T{ nn s" ' dbl by-unfold by-rfl" ran -> 0 }T
T{ nk s" ' dbl by-unfold at[ k ] ' k by-exact" ran -> 0 }T
T{ s" Nat explicit: n ' dbl n $ n = explicit: k ' dbl n $ n ="
   s" ' dbl by-unfold at[ k |- ] ' k by-exact" ran -> 0 }T
T{ s" Nat explicit: n ' dbl n $ ' dbl n $ =" s" by-unfold[ ' dbl ] by-rfl" ran -> 0 }T
T{ nm s" Nat n m + by-let: x x n m + = by-show ' x by-unfold by-rfl" ran -> 0 }T
T{ s" Nat explicit: n Nat explicit: m n m + n = explicit: h n m + n ="
   s" Nat n m + by-let: x x n = ' h by-have: k ' x by-unfold at[ k ] ' k by-exact" ran -> 0 }T
T{ s" Nat explicit: n ' dbl n $ n = True →" s" by-intro[ k ] ' dbl by-unfold at[ k ] by-trivial"
   ran -> 0 }T
\ 507: unfolded once, then nothing left; a constructor; a theorem; a let
\ variable absent from the hypothesis.
T{ nn s" by-unfold[ ' dbl ' dbl ] by-rfl" ran -> 507 }T
T{ s" Nat.zero Nat.zero =" s" ' Nat.zero by-unfold by-rfl" ran -> 507 }T
T{ s" Nat explicit: n n n =" s" ' Nat.add.eq_1 by-unfold by-rfl" ran -> 507 }T
T{ s" Nat explicit: n Nat explicit: m n m = explicit: k n m ="
   s" Nat n m + by-let: x ' x by-unfold at[ k ] ' k by-exact" ran -> 507 }T
\ The same at a hypothesis a tactic made, named in its goal's context.
T{ s" Nat explicit: n n n = True →" s" by-intro[ k ] Nat n by-let: x ' x by-unfold at[ k ]"
   ran -> 507 }T
\ 508: a binder; a have's local (no value: isLetVar).
T{ s" Nat explicit: n n n =" s" ' n by-unfold by-rfl" ran -> 508 }T
T{ s" Nat explicit: n n n = explicit: h n n =" s" n n = ' h by-have: k ' k by-unfold" ran
   -> 508 }T
\ Nat.add, recursive: its eq_def through Simp.main, at the target and at
\ a hypothesis (Eq.mp, asserted, cleared, introduced again), twice in a
\ row (the second finds the match the first left: 507), and none left
\ in the target (507).
: nz ( -- c-addr u ) s" Nat explicit: n Nat explicit: m n Nat.zero Nat.add m = explicit: k n m =" ;
T{ s" Nat explicit: n n n Nat.add n n Nat.add =" s" ' Nat.add by-unfold by-rfl" ran -> 0 }T
T{ nz s" ' Nat.add by-unfold at[ k ] ' k by-exact" ran -> 0 }T
T{ nz s" ' Nat.add by-unfold at[ k ] ' Nat.add by-unfold at[ k ]" ran -> 507 }T
T{ s" Nat explicit: n n n =" s" ' Nat.add by-unfold by-rfl" ran -> 507 }T
\ Not supported yet: instHAdd (its data left out), an application, <-,
\ at[ * ].
T{ s" Nat explicit: n n n + n n + =" s" ' instHAdd by-unfold by-rfl" ran -> 93 }T
T{ nn s" ' dbl n $ by-unfold by-rfl" ran -> 99 }T
T{ nn s" by-unfold[ ' dbl <- ] by-rfl" ran -> 99 }T
T{ nn s" ' dbl by-unfold at[ * ] by-rfl" ran -> 99 }T
\ Int.natAbs, not recursive, its eq_def in the library: rewritten with it
\ (review simp-family-2 B1); with data that names none (as the exporter
\ wrote it before), not supported yet, never delta.
: abs-goal ( -- c-addr u ) s" Nat explicit: n ' Int.natAbs ' Int.ofNat n $ $ n =" ;
T{ abs-goal s" ' Int.natAbs by-unfold by-rfl" ran -> 0 }T
: elab-open ( c-addr u -- outcome outcome ) lfc-elab-file! lfc-elab-read lfc-rooms ;
T{ s" tests/front/eqn-data/no-unfold-natabs.elab.ndjson" elab-open -> outcome-ok outcome-ok }T
T{ abs-goal s" ' Int.natAbs by-unfold by-rfl" ran -> 93 }T
T{ s" tests/front/eqns-slice.elab.ndjson" elab-open -> outcome-ok outcome-ok }T
\ 6. After every refusal above, a run still works.
T{ nn s" ' dbl by-unfold by-rfl" ran -> 0 }T

\ ---- 2. lf-unfold-decl: an inductive and a theorem leave the term, no
\ proof; a definition with no eq_def gives its value; a recursive one
\ rewrites with its eq_def, with a proof (Nat.add alone, unapplied, is no
\ instance of the eq_def's left side: unchanged); one the export left out
\ of the data (unknown, never "none") is not supported yet; an unknown
\ name is invalid.
: nm-of ( c-addr u -- name ) lfa-intern ;
: no-proof? ( e e' h -- flag ) lf-simp-none? -rot = and ;
T{ s" Nat" lf-mk-const0 dup s" Nat" nm-of lf-unfold-decl no-proof? -> true }T
T{ s" Nat.add.eq_1" lf-mk-const0 dup s" Nat.add.eq_1" nm-of lf-unfold-decl no-proof? -> true }T
T{ s" bne" 0 lf-mk-const1 s" bne" nm-of lf-unfold-decl lf-simp-none? swap lf-term-lam? -> true true }T
T{ s" Nat.add" lf-mk-const0 dup s" Nat.add" nm-of lf-unfold-decl no-proof? -> true }T
\ Nat.add Nat.zero Nat.zero: the eq_def's match reduced (reduceMatcher?)
\ to its first alternative's body, Nat.zero, with a proof.
: zz ( -- e ) s" Nat.add" lf-mk-const0 s" Nat.zero" lf-mk-const0 dup 2 lf-mk-app-n ;
T{ zz s" Nat.add" nm-of lf-unfold-decl lf-simp-none? swap s" Nat.zero" lf-meta-const-named?
   -> false true }T
T{ s" instHAdd" 0 lf-mk-const1 s" instHAdd" nm-of ' lf-unfold-decl code2
   -> thrown-unsupported }T
T{ s" Nat" lf-mk-const0 s" no.such.decl" nm-of ' lf-unfold-decl code2 -> thrown-invalid }T
\ Int.natAbs (Int.ofNat Nat.zero): its eq_def's match reduced to Nat.zero,
\ no proof (the eq_def is an rfl theorem, as Lean's id-wrapped term).
: az ( -- e ) s" Int.natAbs" lf-mk-const0 s" Int.ofNat" lf-mk-const0 s" Nat.zero" lf-mk-const0
  lf-mk-app lf-mk-app ;
T{ az s" Int.natAbs" nm-of lf-unfold-decl lf-simp-none? swap s" Nat.zero" lf-meta-const-named?
   -> true true }T
\ Its run reduces no projection (Simp.neutralConfig, proj off): at
\ (Nat.zero, Nat.add Nat.zero Nat.zero).1 = Nat.add Nat.zero Nat.zero the
\ walk meets the node, whose visit (simpProj) is not ported: unsupported,
\ never reduced first.
: prod-z ( -- e ) s" Prod.mk" 0 0 2 lf-mk-const s" Nat" lf-mk-const0 dup 2 lf-mk-app-n
  s" Nat.zero" lf-mk-const0 zz 2 lf-mk-app-n ;
: fst-z ( -- e ) prod-z s" Prod" lfa-intern 0 lf-proj-of lf-must zz lf-mk-eq ;
T{ fst-z s" Nat.add" nm-of ' lf-unfold-decl code2 -> thrown-unsupported }T
\ tuf-local-new: a hypothesis's type as it stands, and the change of its
\ instantiated type (unfoldLocalDecl compares r.expr with the type as
\ fvarId.getType gives it, Meta/Tactic/Unfold.lean:40-42; review
\ simp-family-2 M4):
\ h : ?p with ?p := Nat.zero = Nat.zero, unfolding Nat (no change).
: zprop ( -- p ) s" Nat.zero" lf-mk-const0 dup lf-mk-eq ;
0 lf-term-sort drop mv-natural lf-mvar-new lf-must constant mp
T{ mp zprop lf-mvar-assign -> outcome-ok }T
mp lf-lctx-local lf-must constant hp
: hp-new ( -- t' none? stands? ) s" Nat" lf-mk-const0 hp tuf-local-new lf-simp-none? rot mp = ;
T{ hp-new rot zprop lf-meta-eqv lf-must -> true true true }T
\ No eq_def named: unsupported for a recursive definition (Nat.mul) or
\ one whose eq_def the library holds (Int.natAbs), else none (bne).
: data-of ( c-addr u -- d' ) nm-of lf-menv-find? drop lf-menv-elab drop ;
T{ s" Nat.mul" data-of 0 ' eqs-unnamed catch nip nip -> thrown-unsupported }T
T{ s" Int.natAbs" data-of 0 ' eqs-unnamed catch nip nip -> thrown-unsupported }T
T{ s" bne" data-of 0 eqs-unnamed -> false }T

\ ---- 5. Every heap allocation refused in turn: the answer or full.
: uf-anew ( -- )
  xf-frames frame-free xf-acts sweep-slab-anew xf-vals sweep-slab-anew xf-cache memo-free
  tzd-args sweep-slab-anew mdl-args sweep-slab-anew ;
' uf-anew sweep-slabs-xt !
: p-target ( x -- code outcome ) drop nk s" ' dbl by-unfold at[ k ] ' k by-exact" text-full ;
T{ 0 ' p-target heap-sweep swept? -> true }T   lf-tac-forget
: p-let ( x -- code outcome )
  drop nm s" Nat n m + by-let: x x n m + = by-show ' x by-unfold by-rfl" text-full ;
T{ 0 ' p-let heap-sweep swept? -> true }T   lf-tac-forget
\ The eq_def path: simp's slabs, the realized names' branch and the
\ equations' answer given back first too.
: uf-rec-anew ( -- )
  uf-anew sm-acts sweep-slab-anew sm-xs sweep-slab-anew sr-frames sweep-slab-anew
  sr-xs sweep-slab-anew aux-branch sweep-slab-anew aux-tags sweep-slab-anew
  sg-frames sweep-slab-anew ;
' uf-rec-anew sweep-slabs-xt !
: p-rec ( x -- code outcome ) drop nz s" ' Nat.add by-unfold at[ k ] ' k by-exact" text-full ;
T{ 0 ' p-rec heap-sweep swept? -> true }T   lf-tac-forget
' noop sweep-slabs-xt !
0 0 tt-prelude 2!
.( unfold test.fs: all tests passed) cr
bye
