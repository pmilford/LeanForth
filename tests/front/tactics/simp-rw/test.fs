\ Unit tests of simp_rw (tactics/simp-rw.fs, plan row 9.4.8z19, simp
\ family slice 3c), over the simp slice and its format-4.1 data, by the
\ classes of docs/development/TEST_COVERAGE_REVIEW.md (check.py beside
\ this file compares the proofs with pinned Lean's node for node):
\ 1. outcomes: each twin of simp-rw.lf as text, accepted (two rules in
\    order, under a binder in the target, <-, two rules at a hypothesis,
\    the last rule closing the goal); not supported yet (99): a
\    hypothesis whose type is a ∀, a variable's function under a binder,
\    as by-simp-only[ ]'s; a rule that
\    does not fire, in the target and at a hypothesis, and the first of
\    two in order (500); the goal closed before the rule (90); the main
\    goal alone (Lean's focus): a second goal left as it was, a rule
\    after the first goal closed 90; simp's set emptied after the step;
\ 2. malformed input: simp's items -' and '* in the bracket (83), <-
\    with no rule (86), an unknown hypothesis at[ ] (455);
\ 3. stack effects: each T{ }T checks the depth;
\ 5. resources: a run with two rules at a hypothesis, every heap
\    allocation refused in turn.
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
: ran ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;

\ ---- 1. The twins.
: s-order ( -- c-addr u )
  s" Prop explicit: p Prop explicit: q Prop explicit: r  q r = explicit: h1  p q = explicit: h2  q explicit: hq  r explicit: hr  p q ∧" ;
T{ s-order s" by-simp-rw[ ' h1 ' h2 ] ' And.intro ' hq $ ' hr $ by-exact" ran -> 0 }T
T{ s-order s" by-simp-rw[ ' h1 ' h2 ] ' And.intro ' hr $ ' hr $ by-exact" ran 0<> -> true }T
T{ s" Nat explicit: n  n 0 = False ->  ∀ explicit: h  Nat explicit: n  n 0 + 0 = False ->  ∀"
   s" by-simp-rw[ ' Nat.add_zero ] by-intro: n by-intro: hn ' h ' n $ ' hn $ by-exact" ran -> 0 }T
\ Not supported yet (99), as by-simp-only[ ]'s: a hypothesis with a ∀
\ in its type that simp only [] (simp_rw's first step) leaves as it is
\ (replaceLocalDeclDefEq's Expr.equal on terms with binders), a
\ variable's function under the binder (simp's congruence).
: s-all ( -- c-addr u )
  s" Nat explicit: n  n 0 + 0 = False ->  ∀ explicit: h  Nat explicit: n  n 0 = False ->  ∀" ;
T{ s-all s" by-simp-rw[ ' Nat.add_zero ] at[ h ] ' h by-exact" ran
   s-all s" by-simp-only[ ] at[ h ] ' h by-exact" ran -> 99 99 }T
T{ s" Nat Nat -> explicit: f  Nat explicit: n  n 0 + f 0 =  ∀ explicit: h  Nat explicit: n  n f 0 =  ∀"
   s" by-simp-rw[ ' Nat.add_zero ] at[ h ] ' h by-exact" ran -> 99 }T
T{ s" Prop explicit: p Prop explicit: q  q p = explicit: h1  q explicit: h  p"
   s" by-simp-rw[ ' h1 <- ] ' h by-exact" ran -> 0 }T
: s-two ( -- c-addr u )
  s" Prop explicit: p Prop explicit: q Prop explicit: r  p q = explicit: h1  q r = explicit: h2  p explicit: h  r" ;
T{ s-two s" by-simp-rw[ ' h1 ' h2 ] at[ h ] ' h by-exact" ran -> 0 }T
T{ s" Nat explicit: a  a 0 + a =" s" by-simp-rw[ ' Nat.add_zero ]" ran -> 0 }T
\ The wrong twins: 500 at the rule that changes nothing, 90 with no goal.
T{ s" Prop explicit: p Prop explicit: q  q explicit: h  q" s" by-simp-rw[ ' and_true ] ' h by-exact" ran
   -> 500 }T
T{ s" Prop explicit: p Prop explicit: q  q explicit: h  q"
   s" by-simp-rw[ ' and_true ] at[ h ] ' h by-exact" ran -> 500 }T
T{ s" Prop explicit: p Prop explicit: q Prop explicit: r  q r = explicit: h1  p q = explicit: h2  r explicit: hr  p"
   s" by-simp-rw[ ' h1 ' h2 ] ' hr by-exact" ran -> 500 }T
T{ s" Nat explicit: a  a a =" s" by-simp-rw[ ' Nat.add_zero ]" ran -> 90 }T
\ The main goal alone: after the split, simp_rw closes the first goal and
\ leaves the second (a + 0 = a) to the next tactic; with no rule for it,
\ the second goal is never touched (focus).
T{ s" Nat explicit: a  a 0 + a = a 0 + a = ∧"
   s" ' And.intro by-apply by-simp-rw[ ' Nat.add_zero ] by-simp-rw[ ' Nat.add_zero ]" ran -> 0 }T
\ A rule after the first goal closed is error 90 (focus): never run on
\ the second goal.
T{ s" Nat explicit: a  a 0 + a = a 0 + a = ∧"
   s" ' And.intro by-apply by-simp-rw[ ' Nat.add_zero ' Nat.add_zero ]" ran -> 90 }T
\ simp's set emptied after the step, accepted or refused (simp/args.fs's
\ lf-simp-only-guard).
: emptied ( c-addr u c-addr' u' -- code n ) tactic-ran lf-simp-thms# lf-tac-forget ;
T{ s-two s" by-simp-rw[ ' h1 ' h2 ] at[ h ] ' h by-exact" emptied -> 0 0 }T
T{ s" Prop explicit: p Prop explicit: q  q explicit: h  q" s" by-simp-rw[ ' and_true ]" emptied
   -> 500 0 }T

\ ---- 2. Malformed: simp's items, <- alone, an unknown hypothesis.
T{ s-two s" by-simp-rw[ -' h1 ]" ran s-two s" by-simp-rw[ ' h1 '* ]" ran -> 83 83 }T
T{ s-two s" by-simp-rw[ <- ]" ran s-two s" by-simp-rw[ ' h1 ] at[ k ]" ran -> 86 455 }T

\ ---- 5. Resources: two rules at a hypothesis, every heap allocation
\ refused in turn.
: p-two ( x -- code outcome ) drop s-two s" by-simp-rw[ ' h1 ' h2 ] at[ h ] ' h by-exact" text-full ;
T{ 0 ' p-two heap-sweep swept? -> true }T
lf-tac-forget

.( simp-rw test.fs: all tests passed) cr
bye
