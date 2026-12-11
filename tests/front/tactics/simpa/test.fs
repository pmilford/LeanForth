\ Unit tests of simp family slice 3b's goal operations (plan row
\ 9.4.8z19): meta-tactic/note.fs's lf-goal-note (MVarId.note) and
\ lf-occurs-check (occursCheck), over the simp slice and its format-4.1
\ data, by the classes of docs/development/TEST_COVERAGE_REVIEW.md
\ (check.py beside this file compares simpa's proofs with pinned Lean's
\ node for node):
\ 1. outcomes: note's hypothesis, its name kept accessible, its type
\    value's, the new goal's type and tag the goal's, the goal's proof
\    the value once the new goal is closed by the hypothesis; the occurs
\    check true and false, directly, through an assignment and through a
\    delayed assignment's pending metavariable;
\ 2. malformed input: an assigned goal (invalid, nothing assigned);
\ 3. stack effects: each T{ }T checks the depth;
\ 5. resources: every heap allocation of a note refused in turn: full
\    thrown, or the answer.
\ Slice 3c, the words simpa shares, then simpa (tactics/simpa.fs):
\ 1. outcomes: lf-goal-simp-with's failIfUnchanged flag (the goal
\    itself, or 500); lf-goal-assumption-plain refusing to assign a
\    synthetic opaque metavariable that lf-goal-assumption assigns;
\    lf-goal-rename-fresh (inaccessible, the same variable, invalid on an
\    assigned goal or a variable the goal lacks); lf-tac-args-from from
\    0, 1 and past the end; tsa-applies? on each kind of type; the occurs
\    check's 220; every spelling of simpa as text, accepted, 517, 381,
\    99, closed by the target, by h or this simplified to False; a term
\    leaving a metavariable open (95 at the step);
\ 2. malformed input: at[ ] after simpa's bracket (453), no term before
\    by-simpa-using;
\ 4. state: simp's set emptied after by-simpa, by-simpa-using and
\    by-simp, accepted or refused;
\ 5. resources: a simpa run with and without using, every heap
\    allocation refused in turn.
\ binderNameHint resolved (binder-hint.fs) in simp's result, rw's new
\ goal and simpa's, as text: accepted, 89 with the goal q, 517; Lean's
\ order (simp's same-term test before the resolve, rw's test of the
\ rule's right side only); a heap sweep of the simp and rw runs.
\ (tactic-lib.fs tests lf-has-type-after-term.'s text.)
\ Nothing here accepts a theorem: only the kernel's check does.
include ../../../support/heap-watch.fs
require ../../../support/tester.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
require ../../../../src/front/meta-tactic/note.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" simpa test: not made" ;
lf-meta-throw-base outcome-invalid - constant thrown-invalid
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: goal ( type -- goal ) 0 lf-mctx-view lf-goal-new made ;
: tagged ( type -- goal ) goal dup s" t" lfa-intern lf-mvar-tag! made ;
: code3 ( x y z xt -- code ) catch dup if >r 2drop drop r> then ;
: h-name ( -- name ) s" h" lfa-intern ;
: eqv? ( a b -- flag ) lf-meta-eqv made ;
nat s" x" binder constant x0   nat s" y" binder constant y0
x0 x0 lf-mk-eq constant x=x   y0 y0 lf-mk-eq constant y=y
x=x s" hx" binder constant hx
lf-mctx-view constant view-hx

\ ---- 1. note: hx noted as h in a goal y = y tagged t, from a context
\ without hx (as Lean's, value's type is inferred in the current context;
\ a free variable carries its type).
y=y tagged constant g1
lf-view-empty lf-mctx-view!
g1 h-name hx lf-goal-note constant g1' constant h1
view-hx lf-mctx-view!
: h1-local ( -- local ) g1' lf-goal-view h1 lf-view-local-of ;
T{ h1-local lf-local-name h-name = h1-local lf-local-inaccessible? -> true false }T
T{ h1 lf-fvar-type x=x eqv? g1' lf-goal-type y=y eqv? -> true true }T
T{ g1' lf-goal-tag g1 lf-goal-tag = g1' lf-goal-view lf-view-count -> true 4 }T
\ g1 is assigned; closing g1' with h makes g1's proof hx itself (Lean:
\ (fun h => h) hx, beta reduced by instantiateMVars).
T{ g1 lf-mvar-value nip g1' h1 lf-mvar-assign g1 lf-instantiate! hx =
   -> true outcome-ok true }T
\ 2. An assigned goal: MVarId.assert's checkNotAssigned, invalid.
T{ g1 h-name hx ' lf-goal-note code3 -> thrown-invalid }T

\ ---- occursCheck: x = x holds no metavariable; a goal holds itself; g2
\ holds g2' through its assignment (?n hx) and ?n's value, fun h => ?d h,
\ whose pending metavariable is g2'; hx does not hold g2'.
x=x tagged constant g2
g2 h-name hx lf-goal-note constant g2' drop
T{ g2' x=x lf-occurs-check g2' g2' lf-occurs-check -> true false }T
T{ g2' g2 lf-occurs-check g2' hx lf-occurs-check g2 g2' lf-occurs-check -> false true true }T

\ ---- 5. Every heap allocation of a note in a new goal refused in turn:
\ full, or the answer (the new goal's type); the current context kept.
: new-goal ( type -- goal outcome ) s" t" lfa-intern lf-mctx-view lf-goal-new ;
: meta-caught ( code -- outcome ) dup lf-meta-thrown? 0= if throw then lf-meta-outcome ;
: noted ( goal -- type outcome )
  h-name hx ['] lf-goal-note catch ?dup if >r 2drop drop -1 r> meta-caught exit then
  nip lf-goal-type outcome-ok ;
: note-pass ( e -- type outcome ) new-goal ok-then? if noted else -1 swap then ;
lf-mctx-view constant view-before
T{ x=x ' note-pass heap-sweep swap 0> lf-mctx-view view-before = -> 0 true true }T
\ The occurs check's walk through g2's assignments: full thrown, or false.
: occurs-pass ( e -- flag outcome )
  g2' swap ['] lf-occurs-check catch ?dup if nip nip -1 swap meta-caught exit then
  outcome-ok ;
T{ g2 ' occurs-pass heap-sweep swap 0> -> 0 true }T

\ ==== Slice 3c: simpa (tactics/simpa.fs) and the words it shares.
\ ---- 1. lf-goal-simp-with: an unchanged goal is the answer with
\ failIfUnchanged false, error 500 with true (lf-goal-simp's).
x=x lf-infer! constant prop
prop s" p" binder constant p0
p0 goal constant goal-p
: code-of ( a b c d xt -- code ) catch dup if nip nip nip nip then ;
: code-of2 ( a b xt -- code ) catch dup if nip nip then ;
lf-simp-only-set
T{ goal-p true 0 false lf-goal-simp-with -> goal-p }T
T{ goal-p true 0 true ' lf-goal-simp-with code-of 0<> lf-author-code -> true 500 }T
lf-tac-forget lf-simp-set-new
\ lf-goal-assumption-plain: a goal whose type is a synthetic opaque ?m
\ (Prop): MVarId.assumption alone cannot assign ?m (error 381), under
\ withAssignableSyntheticOpaque the newest hypothesis, hp, closes it.
p0 s" hp" binder constant hp
prop goal constant ?m
?m goal constant gm
: code1 ( x xt -- code ) catch dup if nip then ;
T{ gm ' lf-goal-assumption-plain code1 0<> lf-author-code gm lf-goal-assigned? -> true 381 false }T
lf-tac-forget
T{ gm lf-goal-assumption gm lf-instantiate! ?m lf-instantiate! -> hp p0 }T
\ lf-goal-rename-fresh: the same free variable, the name given,
\ inaccessible; the old goal assigned the new one; lf-goal-rename's name
\ accessible again; an assigned goal, or a variable it lacks, invalid.
p0 goal constant gr
: local-in ( goal fvar -- local ) swap lf-goal-view swap lf-view-local-of ;
gr hp h-name lf-goal-rename-fresh made constant gr'
T{ gr' hp local-in dup lf-local-name h-name = swap lf-local-inaccessible? -> true true }T
T{ gr lf-goal-assigned? gr' lf-goal-type p0 = -> true true }T
gr' hp s" k" lfa-intern lf-goal-rename made constant gr''
T{ gr'' hp local-in lf-local-inaccessible? -> false }T
T{ gr hp h-name lf-goal-rename-fresh nip -> outcome-invalid }T
T{ goal-p hp h-name lf-goal-rename-fresh nip -> outcome-invalid }T

\ ---- simpa's own words, on the goals above: tsa-applies?, a pi whose
\ binder is implicit (or not known) would be applied; an explicit one,
\ or no pi, not.
: arrow ( a b -- t ) lf-term-pi lf-made! s" a" lfa-intern lf-binder-named ;
T{ p0 p0 arrow tsa-applies? p0 tsa-applies? -> false false }T
: eq-refl-type ( -- t ) s" Eq.refl" lfa-intern lf-menv-find lf-must lf-menv-type ;
T{ eq-refl-type tsa-applies? -> true }T
\ A pi with no binder recorded (kind not known): taken as applied, so
\ unsupported, never compared unapplied.
T{ prop p0 lf-term-pi lf-made! tsa-applies? -> true }T
\ tsa-types: h of such a type is not supported yet (thrown unsupported,
\ which lf-tac-ported makes 99).
lf-meta-throw-base outcome-unsupported - constant thrown-unsupported
eq-refl-type s" k" binder constant k0
T{ goal-p k0 ' tsa-types code-of2 goal-p hp tsa-types 2swap 2drop -> thrown-unsupported p0 p0 }T
\ The occurs check: e holding g is error 220.
T{ goal-p goal-p ' tsa-occurs code-of2 0<> lf-author-code -> true 220 }T
lf-tac-forget
\ lf-tac-args-from: after by-simp-only[ ' hq ' and_true ], step 1's
\ arguments are hq and and_true; from 1 only and_true; from past the
\ end none.
variable seen
: seen+ ( i k -- ) nip 1 swap lshift seen @ or seen ! ;
: seen-from ( i k0 -- bits ) 0 seen ! ['] seen+ lf-tac-args-from seen @ ;
s" Prop explicit: p Prop explicit: q  q p = explicit: hq  p explicit: h  q True ∧"
s" by-simp-only[ ' hq ' and_true ] ' h by-exact" tactic-ran drop
T{ 1 lf-tac-args# 1 0 seen-from 1 1 seen-from 1 2 seen-from 1 5 seen-from -> 2 3 2 0 0 }T
lf-tac-forget

\ ---- 1. simpa's spellings run as text (each a new authoring run: the
\ variables above are gone): each twin of simpa.lf accepted,
\ the wrong twins' errors (517 the type mismatch, 381 assumption's).
: ran ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;
: s-and ( -- c-addr u ) s" Prop explicit: p  p True ∧ explicit: h  p" ;
T{ s-and s" ' h by-simpa-using" ran s-and s" ' h by-simpa-only-using[ ' and_true ]" ran
   -> 0 0 }T
T{ s-and s" by-simpa" ran s-and s" ' h by-simpa-only-using[ ]" ran -> 381 517 }T
T{ s" Prop explicit: p  p explicit: hp  p True ∧" s" by-simpa-only[ ' and_true ]" ran
   s" Prop explicit: p Prop explicit: q  q explicit: hq  p True ∧" s" by-simpa" ran
   -> 0 381 }T
: s-rule ( -- c-addr u ) s" Prop explicit: p Prop explicit: q  q p = explicit: hq  q explicit: h  p" ;
T{ s-rule s" ' h by-simpa-using[ ' hq ]" ran s-rule s" ' h by-simpa-using" ran -> 0 517 }T
T{ s" Prop explicit: p Prop explicit: q  q p = explicit: hq  p explicit: h  q"
   s" by-simpa[ ' hq ]" ran -> 0 }T
\ Closed by the target's simp; by h or this become False.
T{ s" Nat explicit: a  False explicit: h  a a =" s" ' h by-simpa-using" ran -> 0 }T
T{ s" Prop explicit: p Prop explicit: q  p False ∧ explicit: h  q" s" ' h by-simpa-using" ran
   -> 0 }T
T{ s" Prop explicit: p Prop explicit: q  p False ∧ explicit: this  q" s" by-simpa" ran -> 0 }T
\ this simplified but not closing: then assumption, by it or by none.
T{ s" Prop explicit: p  p True ∧ explicit: this  p" s" by-simpa" ran
   s" Prop explicit: p Prop explicit: q  q True ∧ explicit: this  p" s" by-simpa" ran -> 0 381 }T
\ The rfl twins: h itself and id; without the rule only past reducible.
: s-rfl ( -- c-addr u ) s" Nat explicit: a Nat explicit: b  a 0 + b = explicit: h  a b =" ;
T{ s-rfl s" ' h by-simpa-only-using[ ' Nat.add_zero ]" ran
   s-rfl s" ' h by-simpa-only-using[ ]" ran -> 0 517 }T
\ 517's detail names h's type first, then the goal's, as Lean's
\ throwTypeMismatchError (re-check N3 of simp family slice 3: the order
\ tsa-check gives tsa-mismatch).
: detail-has? ( c-addr u -- flag )
  0 lfa-detail slab-at lfa-detail slab-count 2swap search nip nip ;
T{ s-rfl s" ' h by-simpa-only-using[ ]" tactic-ran
   s\" has type\n  a + 0 = b\nbut is expected to have type\n  a = b" detail-has? lf-tac-forget
   -> 517 true }T
\ h of an implicit ∀ type, which elaborating h applies to a hole: accepted
\ as Lean (since simp batch 6 B lifts the loose variables instantiate puts
\ under binders), its wrong twin p (n + 1) refused with Lean's 517; h :
\ True → ∀ {n}, p n, which true_implies would make one, stops before
\ (simp's congruence, 99; Lean accepts).
T{ s" Nat Prop -> explicit: p  Nat implicit: n  n p  ∀ explicit: h  0 p"
   s" ' h by-simpa-only-using[ ]" ran -> 0 }T
T{ s" Nat Prop -> explicit: p  Nat implicit: n  n 1 + p  ∀ explicit: h  0 p"
   s" ' h by-simpa-only-using[ ]" ran -> 517 }T
T{ s" Nat Prop -> explicit: p  True Nat implicit: n  n p  ∀ -> explicit: h  0 p"
   s" ' h by-simpa-using" ran -> 99 }T
\ e by-simpa-using[ ' hq ] reads one step whose arguments are e, then
\ the rules (tac-shape-term-simp-rules).
s-rule s" ' h by-simpa-using[ ' hq ]" tactic-ran drop
T{ 1 lf-tactic-step tac-kind @ tac-k-simpa-using-rules = 1 lf-tac-args# 1 1 seen-from
   -> true 2 2 }T
lf-tac-forget
\ e leaving a metavariable it made open (And.left _, its implicit b):
\ logUnassignedAndAbort at simpa's own step, error 95, never the later
\ "elaboration incomplete" at end (74); the count kept before e.
T{ s-and s" ' And.left _ $ by-simpa-using" ran -> 95 }T
\ State: simp's set emptied after each step, accepted or refused
\ (simp/args.fs's lf-simp-default-guard; simp-rw's test checks
\ lf-simp-only-guard): by-simpa, by-simpa-using and by-simp.
: emptied ( c-addr u c-addr' u' -- code n ) tactic-ran lf-simp-thms# lf-tac-forget ;
T{ s" Prop explicit: p Prop explicit: q  p False ∧ explicit: this  q" s" by-simpa" emptied
   s-and s" by-simpa" emptied -> 0 0 381 0 }T
T{ s-and s" ' h by-simpa-using" emptied s-rule s" ' h by-simpa-using" emptied -> 0 0 517 0 }T
T{ s" Nat explicit: a  a a =" s" by-simp" emptied
   s" Prop explicit: p  p explicit: hp  p" s" by-simp" emptied -> 0 0 500 0 }T
\ Malformed: a location after simpa's bracket (453), no term before
\ by-simpa-using (a value missing).
T{ s-and s" by-simpa[ ] at[ h ]" ran 453 = s-and s" by-simpa-using" ran 0<> -> true true }T

\ binderNameHint resolved (src/front/binder-hint.fs; hint.lf's twins),
\ Init's binderNameHint declared before each theorem (the slice lacks
\ it): simp's result and rw's new goal are q, which hq closes; without hq
\ q stays unsolved (89), and simpa's mismatch is 517.
\ Known gap (re-check R5 of 2026-12-09): a hint with five arguments in
\ rw's new goal (a rule whose right side is binderNameHint p p, then
\ simp only [hq]) and one with seven (the right side binderNameHint p p
\ applied to g in the goal) are not compared with Lean
\ end to end: their text stops earlier, at elaborator gaps (errors 131, a
\ coercion, and 136). tests/front/binder-hint.fs tests both arities on
\ terms; add their twins here when FE4 and S5 land.
: hint-def ( -- c-addr u )
  s" def binderNameHint universe u universe v universe w u Sort implicit: α v Sort implicit: β w Sort implicit: γ α explicit: x β explicit: binder γ explicit: e γ := e end binderNameHint" ;
: s-hint ( -- c-addr u )
  s" Prop explicit: p Prop explicit: q  p ' binderNameHint p $ ' p $ q $ = explicit: h  q explicit: hq  p" ;
hint-def tt-prelude 2!
T{ s-hint s" by-simp-only[ ' h ' hq ]" ran s-hint s" by-rw[ ' h ] by-simp-only[ ' hq ]" ran
   s-hint s" ' hq by-simpa-only-using[ ' h ]" ran -> 0 0 0 }T
T{ s-hint s" by-simp-only[ ' h ]" ran s-hint s" by-rw[ ' h ]" ran
   s-hint s" ' h by-simpa-only-using[ ' h ]" ran -> 89 89 517 }T
: unsolved-q? ( c-addr u -- code flag ) s-hint 2swap tactic-ran s" ⊢ q" detail-has? lf-tac-forget ;
T{ s" by-simp-only[ ' h ]" unsolved-q? s" by-rw[ ' h ]" unsolved-q? -> 89 true 89 true }T
\ Lean's order (re-check R4; pinned Lean 4.35.0 on these twins,
\ 2026-12-09): simp compares the rule's right side with e (and checks
\ perm) before it resolves (Simp/Rewrite.lean:138-152), so p = binderNameHint
\ q q p rewrites p to p, "unsolved goals ⊢ p", never "no progress"; rw tests
\ only the rule's right side (Meta/Tactic/Rewrite.lean:54), so a hint in the
\ goal alone stays: "⊢ binderNameHint p p t", and hs still closes it.
: shows ( c-addr u c-addr' u' c-addr'' u'' -- code flag ) 2>r tactic-ran 2r> detail-has? lf-tac-forget ;
: s-same ( -- c-addr u ) s" Prop explicit: p Prop explicit: q  p ' binderNameHint q $ ' q $ p $ = explicit: h  p" ;
: s-goal ( -- c-addr u )
  s" Prop explicit: p Prop explicit: r Prop explicit: t  r t = explicit: h  t explicit: hs  ' binderNameHint p $ ' p $ r $" ;
T{ s-same s" by-simp-only[ ' h ]" s" ⊢ p" shows -> 89 true }T
T{ s-goal s" by-rw[ ' h ]" s" ⊢ binderNameHint p p t" shows s-goal s" by-rw[ ' h ] ' hs by-exact" ran
   -> 89 true 0 }T
\ When the right side holds a hint, rw resolves the whole new goal
\ (eNew.resolveBinderNameHint), the goal's own hint too: h : r =
\ binderNameHint q q t at the goal binderNameHint p p r leaves ⊢ t in
\ pinned Lean 4.35.0 (second re-check S3, 2026-12-09), and ht closes it.
: s-both ( -- c-addr u )
  s" Prop explicit: p Prop explicit: q Prop explicit: r Prop explicit: t  r ' binderNameHint q $ ' q $ t $ = explicit: h  t explicit: ht  ' binderNameHint p $ ' p $ r $" ;
T{ s-both s" by-rw[ ' h ]" s" ⊢ t" shows s-both s" by-rw[ ' h ] ' ht by-exact" ran -> 89 true 0 }T
0 0 tt-prelude 2!

\ ---- 5. Resources: a simpa run, every heap allocation refused in turn;
\ simp's and rw's resolving too.
: p-using ( x -- code outcome ) drop s-and s" ' h by-simpa-only-using[ ' and_true ]" text-full ;
: p-assume ( x -- code outcome )
  drop s" Prop explicit: p  p explicit: hp  p True ∧" s" by-simpa-only[ ' and_true ]" text-full ;
T{ 0 ' p-using heap-sweep swept? 0 ' p-assume heap-sweep swept? -> true true }T
: p-hint-simp ( x -- code outcome ) drop s-hint s" by-simp-only[ ' h ' hq ]" text-full ;
: p-hint-rw ( x -- code outcome ) drop s-hint s" by-rw[ ' h ] ' hq by-exact" text-full ;
hint-def tt-prelude 2!
T{ 0 ' p-hint-simp heap-sweep swept? 0 ' p-hint-rw heap-sweep swept? -> true true }T
0 0 tt-prelude 2!
lf-tac-forget

.( simpa test.fs: all tests passed) cr
bye
