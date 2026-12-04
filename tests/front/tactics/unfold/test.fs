\ Unit tests of by-unfold and by-unfold[ ] (simp family slice 2, plan row
\ 9.4.8z19): tactics/unfold.fs over meta-tactic/unfold.fs's
\ lf-unfold-decl, delta.fs and transform.fs's lf-zeta-delta-fvar, over
\ the equation slice and its format-4.2 data, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: a definition of the text at the target, at a hypothesis,
\    at both, two names in order, a let variable at the target and at a
\    hypothesis, a hypothesis a tactic made; error 507 (no occurrence: a
\    second unfold of the same name, a constructor, a theorem, a let
\    variable absent from a hypothesis), error 508 (a binder, a have's
\    local); not supported yet: a recursive definition and one whose data
\    the export left out (93), a term that is no constant or local, <-,
\    at[ * ] (99);
\ 2. interfaces: lf-unfold-decl on an inductive (the term itself), on a
\    library definition (its value), on a recursive one and one left out
\    (thrown unsupported), on an unknown name (thrown invalid), and with
\    format-4.1 data (thrown unsupported, never "none");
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
\ Not supported yet: Nat.add (recursive: its eq_def through Simp.main),
\ instHAdd (its data left out), an application, <-, at[ * ].
T{ s" Nat explicit: n n n Nat.add n n Nat.add =" s" ' Nat.add by-unfold by-rfl" ran -> 93 }T
T{ s" Nat explicit: n n n + n n + =" s" ' instHAdd by-unfold by-rfl" ran -> 93 }T
T{ nn s" ' dbl n $ by-unfold by-rfl" ran -> 99 }T
T{ nn s" by-unfold[ ' dbl <- ] by-rfl" ran -> 99 }T
T{ nn s" ' dbl by-unfold at[ * ] by-rfl" ran -> 99 }T
\ 6. After every refusal above, a run still works.
T{ nn s" ' dbl by-unfold by-rfl" ran -> 0 }T

\ ---- 2. lf-unfold-decl: an inductive and a theorem leave the term; a
\ definition with no eq_def gives its value; a recursive one, or one the
\ export left out of the data (unknown, never "none"), is not supported
\ yet; an unknown name is invalid.
: nm-of ( c-addr u -- name ) lfa-intern ;
T{ s" Nat" lf-mk-const0 dup s" Nat" nm-of lf-unfold-decl = -> true }T
T{ s" Nat.add.eq_1" lf-mk-const0 dup s" Nat.add.eq_1" nm-of lf-unfold-decl = -> true }T
T{ s" bne" 0 lf-mk-const1 s" bne" nm-of lf-unfold-decl lf-term-lam? -> true }T
T{ s" Nat.add" lf-mk-const0 s" Nat.add" nm-of ' lf-unfold-decl code2 -> thrown-unsupported }T
T{ s" instHAdd" 0 lf-mk-const1 s" instHAdd" nm-of ' lf-unfold-decl code2
   -> thrown-unsupported }T
T{ s" Nat" lf-mk-const0 s" no.such.decl" nm-of ' lf-unfold-decl code2 -> thrown-invalid }T

\ ---- 5. Every heap allocation refused in turn: the answer or full.
: uf-anew ( -- )
  xf-frames sweep-slab-anew xf-vals sweep-slab-anew xf-cache memo-free
  tzd-args sweep-slab-anew mdl-args sweep-slab-anew ;
' uf-anew sweep-slabs-xt !
: p-target ( x -- code outcome ) drop nk s" ' dbl by-unfold at[ k ] ' k by-exact" text-full ;
T{ 0 ' p-target heap-sweep swept? -> true }T   lf-tac-forget
: p-let ( x -- code outcome )
  drop nm s" Nat n m + by-let: x x n m + = by-show ' x by-unfold by-rfl" text-full ;
T{ 0 ' p-let heap-sweep swept? -> true }T   lf-tac-forget
' noop sweep-slabs-xt !
0 0 tt-prelude 2!
.( unfold test.fs: all tests passed) cr
bye
