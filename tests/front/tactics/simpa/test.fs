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

.( simpa test.fs: all tests passed) cr
bye
