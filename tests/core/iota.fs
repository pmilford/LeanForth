\ Iota and projection reduction (src/kernel/iota.fs; plan tasks 5.2.1b,
\ 5.2.1c, 5.2.2; ADR 0015 rules R1-R3), on cases of the inductive table
\ (tests/core/check-block-cases/, each the export pinned Lean printed;
\ tests/core/check-block.fs checks their verdicts). Coverage classes of
\ docs/development/TEST_COVERAGE_REVIEW.md:
\ 3. Interfaces: the recursor record's numbers (get_rec_rule_for, the
\    major premise's place, k, the major inductive type) on Bool.rec,
\    Eq.rec and List.rec as Lean exported them; the spine words; in a
\    check, the lookups (is_constructor_app, get_first_cnstr, the
\    recursor of an application, mk_nullary_cnstr, the structure test),
\    each answer and its outcome, the stack as before.
\ 2. Malformed records: a recursor whose type is no Pi telescope names no
\    major inductive type (unknown for K, -1 for structure eta).
\ 1, 7. whnf.fs's hook through lf-whnf-on: the reduct of a case's type is
\    the minor premise Lean's rule picks, or a new node; K outside an
\    inference job in environment mode is undecided, and the major
\    premise, a constructor, still reduces; a recursor whose lookup fails
\    (its slot forged not final, undecided or unsupported) ends the whnf
\    with the lookup's outcome.
\ 5. Resources: in a check, every fuel below the least that suffices
\    exhausts the whnf, the least gives the reduct, and every allocation
\    refused in turn makes it full; whole checks through K (R2) and
\    structure eta (R3) swept the same way (every n-th budget and
\    allocation), and a crowded term store, full.
\ Test-only; nothing here accepts a theorem.
require ../support/case-sweeps.fs

\ ---------------------------------------------------------------------------
\ Helpers. A case's target type is an application of a recursor; its head
\ names the recursor's input declaration, its major premise a
\ constructor application.
: decl-index ( name -- d|-1 )
  lf-input-count 0 ?do
    dup i lf-input-decl lf-idecl-name @ lf-name-same? if drop i unloop exit then
  loop drop -1 ;
: decl-named ( name -- decl|0 ) decl-index dup 0< if drop 0 else lf-input-decl then ;
: head-decl ( node -- decl ) lf-iota-head-name decl-named ;
: rec ( -- decl ) cs-type head-decl ;
: major ( -- node ) cs-type rec lf-iota-major ;
: rule-for ( node -- rule|0 ) rec swap lf-iota-head-name lf-iota-rule ;
\ Nodes made in a check (scratch, rolled back after it): a Sort, and a
\ constant of no universe arguments.
: sort-node ( -- node ) 0 lf-term-sort cs-must ;
: const-of ( name -- node )
  lf-name-generation @ 0 0 lf-cref-new cs-must lf-cterm-new cs-must drop ;
\ The declaration being checked, which no slot holds yet.
: target-name ( -- name ) cs cs-target @ lf-input-decl lf-idecl-name @ ;
: absent-node ( -- node ) target-name const-of ;

\ ---------------------------------------------------------------------------
\ 3. The recursor's record and the spine.
\ Bool.rec (fun _ => Prop) False True Bool.true: no parameters, a motive,
\ two minor premises, no index, the major premise fourth; not K; the rule
\ for Bool.true takes no field, the recursor's own name has none.
s" iota.bool-true" cs-load
T{ rec lf-iota-prefix rec lf-iota-major-idx rec lf-iota-k? -> 3 3 false }T
T{ cs-type lf-iota-n -> 4 }T
T{ major cs-type 4 3 lf-iota-arg = -> true }T
T{ major rule-for dup 0<> swap lf-irule-nfields -> true 0 }T
T{ cs-type rule-for -> 0 }T
T{ rec lf-iota-induct major head-decl lf-idecl-data lf-ict-induct lf-more-field
   lf-name-same? -> true }T
\ lf-iota-field-of ( c k -- field|-1 ): argument k when there is one.
T{ cs-type 3 lf-iota-field-of major = cs-type 4 lf-iota-field-of -> true -1 }T
T{ cs-type 0 lf-iota-peel cs-type = cs-type 4 lf-iota-peel lf-iota-head-name
   rec lf-idecl-name @ lf-name-same? -> true true }T
cs-unload

\ Eq.rec on Eq.refl: two parameters, a motive, one minor premise, one
\ index: the major premise sixth; K.
s" iota.eq-refl" cs-load
T{ rec lf-iota-prefix rec lf-iota-major-idx rec lf-iota-k? -> 4 5 true }T
T{ major rule-for lf-irule-nfields -> 0 }T
cs-unload

\ List.rec on List.cons: a parameter, a motive, two minor premises; the
\ rule for cons takes its two fields.
s" iota.list-hypothesis" cs-load
T{ rec lf-iota-prefix rec lf-iota-major-idx rec lf-iota-k? -> 4 4 false }T
T{ major rule-for lf-irule-nfields -> 2 }T
cs-unload

\ ---------------------------------------------------------------------------
\ 3, 2. In a check of iota.bool-true: Bool, Bool.true, Bool.rec; the
\ declaration checked, no slot's yet (Lean's environment has no such
\ constant).
: true-node ( -- node ) major ;
: bool-node ( -- node ) major head-decl lf-idecl-type @ ;
: bool-name ( -- name ) rec lf-iota-induct ;
: first-ctor ( -- name ) bool-name lf-iota-first-ctor drop ;
: kind-of ( name -- kind ) decl-named lf-idecl-kind @ ;
\ The lookups give the published slot's declaration: the same name.
: named-as? ( decl1 decl2 -- flag ) lf-idecl-name @ swap lf-idecl-name @ lf-name-same? ;
\ The recursor of an application, -1 for none.
: recursors ( -- )
  T{ cs-type lf-iota-recursor swap rec named-as? -> outcome-ok true }T
  T{ sort-node lf-iota-recursor -> -1 outcome-ok }T
  T{ true-node lf-iota-recursor -> -1 outcome-ok }T
  T{ absent-node lf-iota-recursor -> -1 outcome-ok }T ;
\ is_constructor_app: the constructor's declaration, else 0.
: constructors ( -- )
  T{ true-node lf-iota-ctor swap true-node head-decl named-as? -> outcome-ok true }T
  T{ cs-type lf-iota-ctor -> 0 outcome-ok }T
  T{ sort-node lf-iota-ctor -> 0 outcome-ok }T
  T{ absent-node lf-iota-ctor -> 0 outcome-ok }T
  T{ true-node lf-iota-ctor? cs-type lf-iota-ctor? -> true outcome-ok false outcome-ok }T ;
\ get_first_cnstr: Bool.false (a constructor, not Bool.true); none for a
\ recursor; unknown for a name Lean's environment does not hold.
: first-constructors ( -- )
  T{ bool-name lf-iota-first-ctor nip -> outcome-ok }T
  T{ first-ctor kind-of first-ctor true-node lf-iota-head-name lf-name-same?
     -> lf-kind-constructor false }T
  T{ rec lf-idecl-name @ lf-iota-first-ctor -> 0 outcome-ok }T
  T{ target-name lf-iota-first-ctor -> 0 outcome-unknown }T ;
\ K's pieces: the major inductive type of a type (Bool for Bool, none for
\ a Sort or another head); mk_nullary_cnstr, unknown when the type has
\ fewer arguments than parameters asked for.
: k-pieces ( -- )
  T{ bool-node rec lf-iota-k-induct swap bool-name lf-name-same? -> outcome-ok true }T
  T{ sort-node rec lf-iota-k-induct -> 0 outcome-ok }T
  T{ cs-type rec lf-iota-k-induct -> 0 outcome-ok }T
  T{ first-ctor bool-node 1 lf-iota-k-make -> -1 outcome-unknown }T
  T{ first-ctor bool-node 0 lf-iota-k-make swap lf-iota-head-name first-ctor lf-name-same?
     -> outcome-ok true }T
  T{ sort-node rec lf-iota-k-null -> -1 outcome-ok }T
  T{ bool-node rec lf-iota-k-null swap lf-iota-head-name first-ctor lf-name-same?
     -> outcome-ok true }T ;
\ Structure eta's pieces: Bool is no structure; a Sort is no application
\ of one; the universe arguments as many as the recursor's parameters.
: eta-pieces ( -- )
  T{ rec lf-iota-structure -> 0 outcome-ok }T
  T{ rec sort-node lf-iota-of-struct? rec bool-node lf-iota-of-struct? -> false false }T
  T{ cs-type rec lf-iota-levels? -> true }T
  T{ cs-type rec major true-node rule-for lf-iota-applies? -> true }T ;
\ A recursor whose type is a Sort, not its Pi telescope (forged in the
\ input, put back at once): no major inductive type, so K is unknown and
\ eta cannot name the structure (-1).
variable saved-type
: forge ( -- ) rec lf-idecl-type @ saved-type ! sort-node rec lf-idecl-type ! ;
: unforge ( decl -- ) saved-type @ swap lf-idecl-type ! ;
: forged ( -- )
  T{ rec forge lf-iota-induct rec unforge -> 0 }T
  T{ rec forge bool-node over lf-iota-k-induct rot unforge -> 0 outcome-unknown }T
  T{ rec forge bool-node over lf-iota-k-null rot unforge -> -1 outcome-unknown }T
  T{ rec forge dup lf-iota-structure rot unforge -> -1 outcome-ok }T ;
: in-bool-true ( xt -- ) s" iota.bool-true" rot outcome-ok cs-probe-gives ;
' recursors in-bool-true
' constructors in-bool-true
' first-constructors in-bool-true
' k-pieces in-bool-true
' eta-pieces in-bool-true
' forged in-bool-true

\ ---------------------------------------------------------------------------
\ 1, 7, 5. In the target's check, Lean's whnf of its type: the reduct, its
\ outcome, every fuel below the least exhausted and the least giving the
\ same node, each allocation refused full. Notes: 0 the reduct, 1 its
\ outcome, 2 whether the sweep agreed, 3 whether every refusal was full,
\ 4 the type's minor premise at index i (what the rule gives), 5 whether
\ the reduct is another node than the type.
variable minor-at
: swept ( -- )
  cs-type ['] cs-whnf cs-pass-sweep cs-note
  cs-type ['] cs-whnf cs-pass-refusals cs-note
  cs-type dup lf-iota-n minor-at @ lf-iota-arg cs-note 0 cs-noted cs-type <> cs-note ;
: reduced ( c-addr u i -- outcome errors ) minor-at ! ['] swept cs-probed ;
: as-minor? ( -- flag ) 0 cs-noted 4 cs-noted = ;
: sweeps? ( -- flag1 flag2 ) 2 cs-noted 3 cs-noted ;
: changed? ( -- flag ) 5 cs-noted ;

\ Bool.rec motive False True Bool.true is True, the second minor premise
\ (argument 2); the wrong row's check is rejected, its reduct the same.
T{ s" iota.bool-true" 2 reduced 1 cs-noted -> outcome-ok 0 outcome-ok }T
T{ as-minor? sweeps? -> true true true }T
T{ s" iota.bool-true-wrong" 2 reduced 1 cs-noted -> outcome-rejected 0 outcome-ok }T
T{ as-minor? sweeps? -> true true true }T
\ Nat.rec motive True (fun _ _ => False) Nat.zero is True (argument 1).
T{ s" iota.nat-zero" 1 reduced 1 cs-noted -> outcome-ok 0 outcome-ok }T
T{ as-minor? sweeps? -> true true true }T
\ Reducts that are applications of the rule's right side: another node
\ than the type, with the sweeps.
T{ s" iota.nat-succ" 0 reduced 1 cs-noted changed? -> outcome-ok 0 outcome-ok true }T
T{ sweeps? -> true true }T
T{ s" iota.eq-refl" 0 reduced 1 cs-noted changed? -> outcome-ok 0 outcome-ok true }T
T{ sweeps? -> true true }T
T{ s" iota.list-hypothesis" 0 reduced 1 cs-noted changed? -> outcome-ok 0 outcome-ok true }T
T{ sweeps? -> true true }T
T{ s" iota.list-field" 0 reduced 1 cs-noted changed? -> outcome-ok 0 outcome-ok true }T
T{ sweeps? -> true true }T
T{ s" iota.argument-after-major" 0 reduced 1 cs-noted changed? -> outcome-ok 0 outcome-ok true }T
T{ sweeps? -> true true }T

\ K (Eq.rec on Eq.refl) in an inference job off environment mode: K is
\ undecided, the major premise is a constructor, and the reduct is the
\ one environment mode gives.
: off-env ( node fuel -- node' outcome ) 0 swap lf-minfer-start lf-minfer-frames lf-whnf-on ;
: both-modes ( -- )
  cs-type ['] cs-whnf cs-pass! cs-plenty cs-pass cs-note cs-note
  cs-type ['] off-env cs-pass! cs-plenty cs-pass cs-note cs-note ;
T{ s" iota.eq-refl" ' both-modes cs-probed -> outcome-ok 0 }T
T{ 0 cs-noted 2 cs-noted 1 cs-noted 3 cs-noted = -> outcome-ok outcome-ok true }T

\ ---------------------------------------------------------------------------
\ 5. Whole checks whose iota runs under binders the check opened: K (R2)
\ on Eq (accepted and rejected), structure eta (R3) on Prod. Every
\ fuel-th budget, then each alloc-th allocation refused, then a crowded
\ term store: the plenty outcome or exhausted, full, full.
: whole ( c-addr u fuel alloc -- fuel-ok? alloc-ok? outcome )
  2swap cs-load swap cs-fuel-sweep swap cs-refusal-sweep cs-crowded cs-unload ;
T{ s" k.eq-variable-proof" 97 23 whole -> true true outcome-full }T
T{ s" k.eq-different-ends" 101 29 whole -> true true outcome-full }T
T{ s" iota.prod-eta" 89 19 whole -> true true outcome-full }T

\ ---------------------------------------------------------------------------
\ 1, 7 (coverage COV2). A recursor applied to fewer arguments than its
\ major premise's place is no redex (inductive_reduce_rec, inductive.h
\ 83: major_idx >= nargs): Bool.rec motive False True, the target's type
\ without its major premise, is its own whnf, and so is the recursor
\ alone.
: whnf-of ( node -- node' outcome ) ['] cs-whnf cs-pass! cs-plenty cs-pass ;
: no-redex ( -- )
  T{ cs-type lf-term-first@ whnf-of -> cs-type lf-term-first@ outcome-ok }T
  T{ cs-type lf-term-first@ lf-term-first@ dup whnf-of -rot = -> outcome-ok true }T ;
s" iota.bool-true" ' no-redex outcome-ok cs-probe-gives

\ ---------------------------------------------------------------------------
\ 1, 7 (coverage COVFU). The recursor's lookup fails (lf-iota-recursor):
\ the failure is the answer, (-1 outcome) with the lookup's diagnostic,
\ never "no recursor" (ok), and whnf of the type ends with it. Bool.rec's
\ slot is forged in the probe: not final, as a check of a parallel run
\ sees a slot below it not yet published (env-schedule.fs runs it again;
\ until this test, only such timing under --jobs ran this branch), and
\ undecided or unsupported (K5). The forged slot stays for the target's
\ check, which ends the same way; the run's environment is freed after.
\ Notes: 0 the answer, 1 its outcome, 2 the diagnostic's code, 3 its
\ slot, 4 whnf's outcome.
: bool-true ( -- c-addr u ) s" iota.bool-true" ;
: rec-index ( -- d ) cs-type lf-iota-head-name decl-index ;
: rec-slot ( -- slot ) rec-index lf-env lf-env-slot ;
: failed-lookup ( -- )
  lf-diag-clear cs-type lf-iota-recursor swap cs-note cs-note
  lf-diag@ nip nip cs-note cs-note cs-type whnf-of nip cs-note ;
: as-early ( -- ) 0 rec-slot lf-slot-state ! failed-lookup ;
: as-outcome ( outcome -- ) rec-slot lf-slot-outcome ! failed-lookup ;
: as-undecided ( -- ) outcome-unknown as-outcome ;
: as-unsupported ( -- ) outcome-unsupported as-outcome ;
: noted ( -- answer outcome code ) 0 cs-noted 1 cs-noted 2 cs-noted ;
: slot-whnf ( -- d outcome ) 3 cs-noted 4 cs-noted ;
bool-true cs-load rec-index constant rec-d cs-unload
T{ bool-true ' as-early cs-probed noted
   -> outcome-invalid 0 -1 outcome-invalid lf-diag-too-early }T
T{ slot-whnf -> rec-d outcome-invalid }T
T{ bool-true ' as-undecided cs-probed noted
   -> outcome-unknown 0 -1 outcome-unknown lf-diag-dependency-undecided }T
T{ slot-whnf -> rec-d outcome-unknown }T
T{ bool-true ' as-unsupported cs-probed noted
   -> outcome-unsupported 0 -1 outcome-unsupported lf-diag-dependency-unsupported }T
T{ slot-whnf -> rec-d outcome-unsupported }T
\ The same forged slot met by delta (lf-whnf-delta-of, review of
\ cleanup-families-2, M1): the lookup's failure is the answer, -1 and its
\ outcome, never "does not unfold" (-1 ok) or another failure.
: failed-delta ( -- ) cs-type lf-whnf-head lf-whnf-delta-of swap cs-note cs-note ;
: delta-early ( -- ) 0 rec-slot lf-slot-state ! failed-delta ;
: delta-unsupported ( -- ) outcome-unsupported rec-slot lf-slot-outcome ! failed-delta ;
: delta-noted ( -- answer outcome ) 0 cs-noted 1 cs-noted ;
T{ bool-true ' delta-early cs-probed delta-noted -> outcome-invalid 0 -1 outcome-invalid }T
T{ bool-true ' delta-unsupported cs-probed delta-noted
   -> outcome-unsupported 0 -1 outcome-unsupported }T

\ ---------------------------------------------------------------------------
\ 1, 7 (ADR 0014 Amendment 13). The head of what a projection projects from
\ (reduce_proj_core 427, env().get): a constant the environment lacks is
\ rejected with unknown constant, and so is the whnf of the projection.
\ Any other head is not this word's to refuse: a constructor, another
\ accepted constant, no constant, one whose lookup fails otherwise
\ (lf-iota-ctor answers for that one). A declaration given alone is not in
\ the environment it is checked in, so its own name is unknown too; the
\ names a group shows are check-mutual.fs's.
: missing-node ( -- node ) 0 s" Nowhere" lf-name-str cs-must const-of ;
: known? ( node -- code outcome ) lf-diag-clear lf-iota-proj-known lf-diag@ nip nip nip swap ;
: proj-heads ( -- )
  T{ true-node known? bool-node known? cs-type known?
     -> 0 outcome-ok 0 outcome-ok 0 outcome-ok }T
  T{ sort-node known? -> 0 outcome-ok }T
  T{ absent-node known? -> lf-diag-unknown-constant outcome-rejected }T
  T{ missing-node known? -> lf-diag-unknown-constant outcome-rejected }T
  T{ missing-node sort-node lf-term-app cs-must known?   \ applied: Lean's get_app_args
     -> lf-diag-unknown-constant outcome-rejected }T ;
' proj-heads in-bool-true
\ The projection's own field, 1 of a structure Bool is not.
: proj-of ( e -- node ) bool-name 0 lf-proj-of ok? cs-must ;
: fields ( -- )
  T{ missing-node dup proj-of lf-proj-leaf lf-iota-proj-field -> -1 outcome-rejected }T
  T{ absent-node dup proj-of lf-proj-leaf lf-iota-proj-field -> -1 outcome-rejected }T
  T{ bool-node dup proj-of lf-proj-leaf lf-iota-proj-field -> -1 outcome-ok }T
  T{ missing-node proj-of whnf-of -> -1 outcome-rejected }T
  T{ missing-node sort-node lf-term-app cs-must proj-of whnf-of -> -1 outcome-rejected }T
  T{ missing-node proj-of sort-node lf-term-app cs-must whnf-of -> -1 outcome-rejected }T
  T{ true-node proj-of dup whnf-of -rot = -> outcome-ok true }T ;
' fields in-bool-true
: rec-node ( -- node ) cs-type lf-whnf-head ;
: proj-undecided ( -- )
  outcome-unknown rec-slot lf-slot-outcome !
  rec-node lf-iota-proj-known cs-note  rec-node proj-of whnf-of cs-note cs-note ;
T{ bool-true ' proj-undecided cs-probed 0 cs-noted 1 cs-noted 2 cs-noted
   -> outcome-unknown 0 outcome-ok outcome-unknown -1 }T

\ ---------------------------------------------------------------------------
\ 1, 3 (ADR 0014 Amendment 13). A projection at the head of an application is
\ a visit of its own (whnf_core 514): a stuck one is kept under itself (508),
\ the stuck application is not kept (534-535), the whnf is the application
\ with its arguments. The iota step itself has no rule for an application
\ of a projection, and never reads its argument as what is projected from.
: core-kept ( node -- node' true | false ) lf-cache-whnf-core lf-cache-node@ ;
variable applied  variable stuck
: iota-call ( node frames cont -- ... frames next ) ['] lf-iota lf-whnf-open ;
: iota-of ( node -- node'|-1 outcome ) lf-minfer-frames ['] iota-call frame-through drop ;
: stuck-head ( -- )
  cs-plenty lf-minfer-start-env
  true-node proj-of stuck !  stuck @ sort-node lf-term-app cs-must applied !
  T{ applied @ lf-minfer-frames lf-whnf-on -> applied @ outcome-ok }T
  T{ stuck @ core-kept applied @ core-kept -> stuck @ true false }T
  T{ stuck @ missing-node lf-term-app cs-must iota-of -> lf-whnf-none outcome-ok }T ;
' stuck-head in-bool-true

bye
