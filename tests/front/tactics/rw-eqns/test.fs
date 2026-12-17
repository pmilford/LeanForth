\ Unit tests of rw with a definition's equation theorems (prover batch A;
\ tactics/rewrite.fs, Lean's foldRWRulesSeq processId) over the equation
\ slice and its format-4.2 data, through text: eq_1 rewrites, eq_2 after
\ eq_1 fails, both rules of one step naming the same definition (its
\ theorem's record made, then found), a hypothesis (at[ h ]), error 647
\ with the eq_def hint (two equations) and without it (bne, one), a
\ definition of the text (its one equation), a theorem named (the rule
\ itself), and every heap allocation of a run refused in turn, then every
\ syntax node past room j (j up to 79).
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
: elab-open ( c-addr u -- outcome outcome ) lfc-elab-file! lfc-elab-read lfc-rooms ;
T{ s" tests/front/eqns-slice.elab.ndjson" elab-open -> outcome-ok outcome-ok }T
lf-author-begin
: ran ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;

\ ---- 1. Rewrites.
: pow-zero ( -- c-addr u ) s" Nat explicit: a a Nat.zero Nat.pow Nat.zero Nat.succ =" ;
: pow-succ ( -- c-addr u )
  s" Nat explicit: a Nat explicit: b a b Nat.succ Nat.pow a b Nat.pow a Nat.mul =" ;
T{ pow-zero s" by-rw[ ' Nat.pow ]" ran -> 0 }T
T{ pow-succ s" by-rw[ ' Nat.pow ]" ran -> 0 }T
T{ s" Nat explicit: a Nat explicit: b a Nat.zero Nat.pow b Nat.zero Nat.pow ="
   s" by-rw[ ' Nat.pow ' Nat.pow ]" ran -> 0 }T
T{ s" Nat explicit: a a Nat.zero Nat.pow a = explicit: h Nat.zero Nat.succ a ="
   s" by-rw[ ' Nat.pow ] at[ h ] ' h by-exact" ran -> 0 }T
\ A definition of the text: its one equation, realized in the file.
s" def dbl Nat explicit: n Nat := n n Nat.add end dbl" tt-prelude 2!
T{ s" Nat explicit: a ' dbl a $ a a Nat.add =" s" by-rw[ ' dbl ]" ran -> 0 }T
0 0 tt-prelude 2!
\ A theorem named is the rule itself (no equation theorems).
T{ s" Nat explicit: n n Nat.succ Nat.pred n =" s" by-rw[ ' Nat.pred.eq_2 ]" ran -> 0 }T

\ ---- 2. Refusals: 647 with the hint (two equations) and without (one).
: pair ( -- c-addr u ) s" Nat explicit: a Nat explicit: b a b Nat.add b a Nat.add =" ;
T{ pair s" by-rw[ ' Nat.pow ]" tactic-ran -> 647 }T
lf-tac-forget
T{ s" Type implicit: α α BEq instance: i α explicit: a α explicit: b a b BEq.beq Bool.true ="
   s" by-rw[ ' bne ]" ran -> 647 }T

\ ---- 3. Resources: every heap allocation refused in turn.
: frames-anew ( -- ) trw-frames sweep-slab-anew lfa-brackets sweep-slab-anew ;
' frames-anew sweep-slabs-xt !
: p-rw ( x -- code outcome ) drop pow-succ s" by-rw[ ' Nat.pow ]" text-full ;
T{ 0 ' p-rw heap-sweep swept? -> true }T
\ And with room for j syntax nodes (the store emptied first, as each run
\ begins), j from 0 to 79: each run full (the equation theorem's node in
\ the rule's place refused among them, trw-eqn-node) or the answer; the
\ last the answer.
: syn-room! ( j -- ) syn-reset syn-store store-limit! ok? 0= abort" syn-room!" ;
: syn-run ( j -- code outcome ) syn-room! 0 p-rw syn-limit syn-room! ;
variable syn-fulls  variable syn-bad
: syn-tally ( code outcome -- )
  outcome-full = if drop 1 syn-fulls +! else 0<> if 1 syn-bad +! then then ;
: syn-sweep ( n -- fulls bad )
  0 syn-fulls ! 0 syn-bad ! 0 ?do i syn-run syn-tally loop syn-fulls @ syn-bad @ ;
T{ 80 syn-sweep swap 0> 79 syn-run -> 0 true 0 outcome-ok }T
lf-tac-forget
.( rw-eqns test.fs: all tests passed) cr
bye
