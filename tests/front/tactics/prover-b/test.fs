\ Unit tests of prover batch B over its slice of Init with the equation
\ layer (tests/front/prover-b-slice.ndjson, format-4.2 data): ext's Meta
\ layer (meta-tactic/ext.fs: getExtTheorems through data-index.fs's
\ lf-dix-get-match, applyExtTheoremAt) and its tactic (tactics/ext.fs:
\ tryIntros, withExt1, withExtN), apply's newGoals .all
\ (lf-goal-apply-all), appendParentTag (goal.fs's lf-append-parent-tag),
\ otherMVarIds (new-goals.fs's lf-other-mvars) and rw's side goals
\ through text; the data's lemma decoded before it is tried (no room: full
\ thrown); every heap allocation refused in turn at the end.
require ../../../support/tester.fs
include ../../../support/heap-watch.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/prover-b-slice.ndjson" true lfc-library-open -> outcome-ok }T
: data ( c-addr u -- outcome1 outcome2 ) lfc-elab-file! lfc-elab-read lfc-rooms ;
: slice-data ( -- outcome1 outcome2 ) s" tests/front/prover-b-slice.elab.ndjson" data ;
T{ slice-data -> outcome-ok outcome-ok }T
lf-author-begin
: made ( x outcome -- x ) ok? 0= abort" prover-b test: not made" ;
lf-meta-throw-base outcome-unsupported - constant thrown-unsupported
: code1 ( x xt -- code ) catch dup if nip then ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: goal-of ( type -- goal ) 0 lf-mctx-view lf-goal-new made ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: prod-nn ( -- t ) s" Prod" 0 0 2 lf-mk-const nat lf-mk-app nat lf-mk-app ;
: arrow ( dom body -- t ) lf-term-pi 0= abort" pi" ;
: nat-nat ( -- t ) nat nat arrow ;
: prop ( -- t ) 0 lf-term-symbolic-sort 0= abort" sort" ;
: name= ( d c-addr u -- flag ) rot lf-menv-name -rot lfa-intern = ;
: first-ext ( a n -- d ) drop @ lf-ext@ drop ;
prod-nn s" p" binder constant fp   prod-nn s" q" binder constant fq
nat-nat s" f" binder constant ff   nat-nat s" g" binder constant fg
nat s" n" binder constant fn

\ ---- 1. getExtTheorems: the discrimination tree's match of the type, each
\ by its priority, the lowest first (applyExtTheoremAt tries the last
\ first); none for Nat; data older than format 4.2 not supported yet (93).
T{ prod-nn lf-ext-theorems tuck first-ext s" Prod.ext" name= -> 1 true }T
T{ nat-nat lf-ext-theorems tuck first-ext s" funext" name= -> 1 true }T
T{ prop lf-ext-theorems tuck first-ext s" propext" name= -> 1 true }T
T{ nat lf-ext-theorems nip -> 0 }T
\ The data's lemma is decoded before it is tried (mex-decl): with no room
\ for a term, full is thrown, never an undecoded record read. An abort, so
\ that a planted fault stops here, before the heap sweep of class 10 (where
\ the record read is memory before the records, 2026-12-17).
lf-meta-throw-base outcome-full - constant thrown-full
: decl-code ( a -- code ) 0 ['] mex-decl catch nip nip ;
: limit-back ( limit -- ) lf-terms store-limit! ok? 0= abort" limit" ;
: no-room-decl ( a -- code ) 0 lf-terms sweep-room! >r decl-code r> limit-back ;
: decl-full ( code -- ) thrown-full <> abort" prover-b test: an ext lemma tried undecoded" ;
lf-libdec-stage lf-libdec-stage!
nat-nat lf-ext-theorems drop no-room-decl decl-full
T{ nat-nat lf-ext-theorems drop decl-code -> 0 }T
\ meta-env.fs's me-rec checks the decoding it reads too: the same index
\ read unmapped (lf-menv-type), records forgotten and no room, throws
\ full (before the fix, record -1 was read: an abort here for the same
\ reason).
: type-code ( d -- code ) ['] lf-menv-type catch nip ;
: no-room-type ( d -- code ) 0 lf-terms sweep-room! >r type-code r> limit-back ;
: type-full ( code -- ) thrown-full <> abort" prover-b test: a declaration read undecoded" ;
lf-libdec-stage lf-libdec-stage!
nat-nat lf-ext-theorems first-ext no-room-type type-full
T{ nat-nat lf-ext-theorems first-ext type-code -> 0 }T
: old-data ( ty -- code )
  elab elab-level @ >r 1 elab elab-level ! ['] lf-ext-theorems code1 r> elab elab-level ! ;
T{ nat old-data -> thrown-unsupported }T

\ ---- 2. applyExtTheoremAt: Prod.ext's goals in order (newGoals .all),
\ tagged by their binders (the parent untagged); funext's one goal.
: tag= ( goal c-addr u -- flag ) rot lf-goal-tag -rot lfa-intern = ;
T{ fp fq lf-mk-eq goal-of lf-goal-apply-ext dup run-count swap dup 0 run@ s" fst" tag=
   swap 1 run@ s" snd" tag= -> 2 true true }T
T{ ff fg lf-mk-eq goal-of lf-goal-apply-ext run-count -> 1 }T

\ ---- 3. ext through text: names (ext y), depth (funext then Prod.ext),
\ intros of every binder without names, a name left over (Lean's linter
\ warns, nothing else), propext's Iff goal kept; Lean's errors: no
\ equality (670), no theorem for Nat (671).
: s-fg ( -- c-addr u )
  s" Nat Nat → explicit: f Nat Nat → explicit: g Nat explicit: x ' f x $ ' g x $ = ∀ explicit: h ' f ' g =" ;
T{ s-fg s" by-ext[ y ] ' h ' y $ by-exact" tactic-ran -> 0 }T
T{ s-fg s" by-ext ' h by-apply" tactic-ran -> 0 }T
T{ s-fg s" by-ext[ y z ] ' h ' y $ by-exact" tactic-ran -> 0 }T
T{ s" Prop explicit: p Prop explicit: q p q → explicit: a q p → explicit: b p q ="
   s" by-ext ' Iff.intro ' a $ ' b $ by-exact" tactic-ran -> 0 }T
T{ s" Prop explicit: p p p ↔" s" by-ext" tactic-ran -> 670 }T
lf-tac-forget
T{ s" Nat explicit: n n n =" s" by-ext" tactic-ran -> 671 }T
lf-tac-forget
\ Under the first level a failure is the goal as it is (try): the
\ funext goal's Nat equation stays; any other failure passes on.
T{ s-fg s" by-ext[ y ]" tactic-ran -> 89 }T
lf-tac-forget
\ The pattern rfl substitutes in Lean (rintro): not supported yet (99),
\ never a hypothesis named rfl (review H1; Lean refuses this proof).
T{ s-fg s" by-ext[ rfl ] ' h ' rfl $ by-exact" tactic-ran -> 99 }T
lf-tac-forget
T{ s-fg s" by-ext[ y rfl ] ' h ' y $ by-exact" tactic-ran -> 0 }T

\ ---- 4. Priorities (ext-prio.elab.ndjson: funext 1000 for functions,
\ Prod.ext 100, Eq.symm 50 and Eq.refl 2000 for any type): sorted 50,
\ 100, 1000, 2000; tried from the highest: Eq.refl closes f = f
\ (funext's goal never made), Eq.symm is never tried. For n = m, Eq.refl's
\ and Prod.ext's guards fail and Eq.symm applies at each of withExtN's 100
\ levels, n = m again; for ?m = n, ?m a metavariable of the goal, the
\ guard (a new depth, ?m not assignable there) skips Eq.refl, which apply
\ alone would take (?m := n). Then the slice's data again.
: prio-data ( -- oa ob ) s" tests/front/tactics/prover-b/ext-prio.elab.ndjson" data ;
T{ prio-data -> outcome-ok outcome-ok }T
: prio@ ( a k -- priority ) cells + @ lf-ext@ nip ;
T{ nat-nat lf-ext-theorems -> nat-nat lf-ext-theorems }T
T{ nat-nat lf-ext-theorems drop dup 0 prio@ over 1 prio@ rot 2 prio@ -> 50 100 1000 }T
T{ nat-nat lf-ext-theorems swap 3 prio@ -> 4 2000 }T
T{ nat-nat s" f4" binder dup lf-mk-eq goal-of lf-goal-apply-ext run-count -> 0 }T
T{ s" Nat explicit: n Nat explicit: m n m = explicit: h n m =" s" by-ext ' h by-exact"
   tactic-ran -> 0 }T
\ The levels counted (review L1): the proof is 100 Eq.symm around h.
: t-value ( -- e ) s" t" lfa-intern lf-menv-find? drop lf-menv-value drop ;
: body3 ( e -- e' ) lf-term-second@ lf-term-second@ lf-term-second@ ;
: symm? ( e -- flag ) 4 s" Eq.symm" lf-meta-app-of? ;
: symms ( e -- n ) 0 swap begin dup symm? while lf-term-second@ swap 1+ swap repeat drop ;
T{ t-value body3 symms -> 100 }T
nat s" n8" binder constant fn8  nat mv-natural lf-mvar-new made constant vm8
T{ vm8 fn8 lf-mk-eq goal-of lf-goal-apply-ext run-count vm8 lf-mvar-open? -> 1 true }T
T{ slice-data -> outcome-ok outcome-ok }T
nat s" n" binder constant fn5

\ ---- 5. apply with newGoals .all: Eq.trans's b, h1, h2 as made (b a
\ metavariable the others' types name); plain apply puts h1, h2 first.
: x-eq-y ( -- goal ) fn5 fn5 lf-mk-eq goal-of ;
: trans ( -- e ) s" Eq.trans" lfa-intern lf-menv-find? drop lf-meta-const-fresh made ;
: eq-at? ( goals k -- flag ) run@ lf-goal-type lf-eq-app? ;
: kinds ( goals -- k0 k1 k2 ) dup 0 eq-at? over 1 eq-at? rot 2 eq-at? ;
T{ x-eq-y trans lf-goal-apply-all kinds -> false true true }T
T{ x-eq-y trans lf-goal-apply kinds -> true true false }T

\ ---- 6. appendParentTag: one metavariable takes the parent's tag; more
\ under a tagged parent their own after it, an instance binder's and an
\ assigned one's kept; an untagged parent leaves them.
: tagged ( goal c-addr u -- goal ) 2 pick -rot lfa-intern lf-mvar-tag! made ;
: mv ( c-addr u -- mvar ) nat goal-of -rot tagged ;
: no-inst ( k -- flag ) drop false ;
: inst1 ( k -- flag ) 1 = ;
T{ nat goal-of s" top" tagged s" a" mv lf-run1 ' no-inst lf-append-parent-tag
   -> }T
s" a" mv constant va  s" b" mv constant vb
: parent ( -- goal ) nat goal-of s" top" tagged ;
T{ parent va vb lf-run2 ' no-inst lf-append-parent-tag va s" top.a" tag= vb s" top.b" tag=
   -> true true }T
s" a" mv constant va2  s" b" mv constant vb2
T{ parent va2 vb2 lf-run2 ' inst1 lf-append-parent-tag va2 s" top.a" tag= vb2 s" b" tag=
   -> true true }T
s" a" mv constant va3
T{ parent va3 lf-run1 ' no-inst lf-append-parent-tag va3 s" top" tag= -> true }T
s" a" mv constant va4  s" b" mv constant vb4
T{ vb4 fn5 lf-mvar-assign -> outcome-ok }T
T{ parent va4 vb4 lf-run2 ' no-inst lf-append-parent-tag vb4 s" b" tag= -> true }T
s" a" mv constant va5  s" b" mv constant vb5
T{ nat goal-of va5 vb5 lf-run2 ' no-inst lf-append-parent-tag va5 s" a" tag= -> true }T

\ ---- 7. otherMVarIds: e's open metavariables from `from` on that are
\ no goal, oldest first.
lf-mvar-count constant from
s" oa" mv constant oa  s" ob" mv constant ob
: e12 ( -- e ) s" Nat.add" lf-mk-const0 oa lf-mk-app ob lf-mk-app ;
T{ oa lf-run1 e12 from lf-other-mvars dup run-count swap 0 run@ -> 1 ob }T
T{ 0 e12 from lf-other-mvars run-count 0 e12 lf-mvar-count lf-other-mvars run-count -> 2 0 }T

\ ---- 8. rw's side goals through text: the premise after the main goal,
\ a ?_ (otherMVarIds), two rules' (the later first: h2 then h1), left
\ open (89), three open metavariables made in the rule's step not
\ supported yet (99).
: s-nm ( -- c-addr u ) s" Nat explicit: n Nat explicit: m m n ≤ explicit: h n m - m + n =" ;
T{ s-nm s" by-rw[ ' Nat.sub_add_cancel ] ' h by-exact" tactic-ran -> 0 }T
T{ s-nm s" by-rw[ ' Nat.sub_add_cancel ?_ $ ] ' h by-exact" tactic-ran -> 0 }T
T{ s-nm s" by-rw[ ' Nat.sub_add_cancel ]" tactic-ran -> 89 }T
lf-tac-forget
T{ s-nm s" by-rw[ ' Nat.sub_add_cancel ' Nat.le_trans ?_ $ ?_ $ $ ]" tactic-ran -> 99 }T
lf-tac-forget
T{ s" Nat explicit: n Nat explicit: m Nat explicit: k Nat explicit: j m n ≤ explicit: h1 j k ≤ explicit: h2 n m - m + k j - j + + n k + ="
   s" by-rw[ ' Nat.sub_add_cancel ' Nat.sub_add_cancel ] ' h2 by-exact ' h1 by-exact"
   tactic-ran -> 0 }T
T{ s" Nat explicit: n Nat explicit: m Nat explicit: k m n ≤ explicit: h n m - m + k = explicit: e n k ="
   s" by-rw[ ' Nat.sub_add_cancel ] at[ e ] ' e by-exact ' h by-exact" tactic-ran -> 0 }T
\ finishElabRewrite: an open Prop goal becomes synthetic opaque (no later
\ unification assigns it), a Nat one stays natural, an assigned one goes.
nat s" n7" binder constant fn7
fn7 fn7 lf-mk-eq mv-natural lf-mvar-new made constant sp
nat mv-natural lf-mvar-new made constant sn
nat mv-natural lf-mvar-new made constant sa7
T{ sa7 fn7 lf-mvar-assign -> outcome-ok }T
: kind@ ( mvar -- kind ) lf-mvar-kind drop ;
T{ sp sn lf-run2 sa7 lf-run1 run-cat made trw-finished run-count -> 2 }T
T{ sp kind@ sn kind@ -> mv-opaque mv-natural }T

\ ---- 9. cases on an Iff hypothesis: Iff.intro's fields' types ?a -> ?b
\ are no class (isClassQuick? of the assigned metavariable, instances.fs;
\ through text on Init: tests/front/hand/, hand_iff_comm).
: arrow-mv ( -- t ) prop goal-of prop goal-of arrow ;
T{ prop goal-of dup arrow-mv lf-mvar-assign made lf-class? -> false outcome-ok }T
T{ prop goal-of lf-class? -> false outcome-ok }T
\ A value that is a pi ending in a class: the class (review L3).
nat s" n9" binder constant fn9
: dec-nn ( -- t ) s" Decidable" lf-mk-const0 fn9 fn9 lf-mk-eq lf-mk-app nat swap arrow ;
: class-mv ( -- mvar ) prop goal-of dup dec-nn lf-mvar-assign made ;
: class-named? ( mvar -- flag outcome ) lf-class? >r drop s" Decidable" name= r> ;
T{ class-mv class-named? -> true outcome-ok }T

\ ---- 9b. mkAppM keeps a level metavariable of an outer depth (review M1;
\ pinned Lean's MetaM: mkAppM id #[?x] with ?x : PUnit.{?v}, ?v made
\ outside, gives id.{?v} PUnit.{?v} ?x; Eq.refl ?x the same), and refuses
\ one of its own depth left open (id with no argument: id.{?u} ?α).
: eqv? ( a b -- flag ) lf-meta-eqv made ;
lf-level-mvar-new made constant lv-out
s" PUnit" lv-out lf-mk-const1 constant punit-v
punit-v mv-natural lf-mvar-new made constant vx
: id-v ( -- e ) s" id" lv-out lf-mk-const1 punit-v lf-mk-app vx lf-mk-app ;
T{ s" id" vx 1 lf-mk-app-m id-v eqv? -> true }T
: refl-v ( -- e ) s" Eq.refl" lv-out lf-mk-const1 punit-v lf-mk-app vx lf-mk-app ;
T{ s" Eq.refl" vx 1 lf-mk-app-m refl-v eqv? -> true }T
: id-bare ( -- e ) s" id" 0 lf-mk-app-m ;
T{ ' id-bare catch -> lf-meta-throw-base outcome-rejected - }T

\ ---- 10. Resources: ext and rw through text, every heap allocation
\ refused in turn: the answer or full.
: frames-anew ( -- )
  mex-frames sweep-slab-anew tet-frames sweep-slab-anew mpt-frames sweep-slab-anew
  ap-news sweep-slab-anew ap-goals sweep-slab-anew mex-out sweep-slab-anew
  lfa-brackets sweep-slab-anew ;
' frames-anew sweep-slabs-xt !
: p-ext ( x -- code outcome ) drop s-fg s" by-ext[ y ] ' h ' y $ by-exact" text-full ;
T{ 0 ' p-ext heap-sweep swept? -> true }T
lf-tac-forget
: p-rw ( x -- code outcome ) drop s-nm s" by-rw[ ' Nat.sub_add_cancel ] ' h by-exact" text-full ;
T{ 0 ' p-rw heap-sweep swept? -> true }T
lf-tac-forget
.( prover-b test.fs: all tests passed) cr
bye
