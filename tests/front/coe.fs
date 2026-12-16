\ Unit tests of src/front/coerce.fs's expandCoe (batch 13; Lean's
\ coerceSimple?, Meta/Coe.lean:78-90, expandCoe, :54-64, and the
\ resumption, SyntheticMVars.lean:544-559) and of the words it reads,
\ meta-env.fs's lf-menv-coe-decl? and transform.fs's
\ lf-meta-transform-all, over tests/front/coe-slice.ndjson
\ (scripts/export.sh Init -- the names of coe-slice.roots: Nat, Int,
\ NatCast, the CoeT chain's instances and a few others) and its format-4.4
\ data (scripts/export-elab.sh with the same names: the coe_decl tags), in
\ the command line's run mode, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. accepted with Lean's term: Nat.zero against Int is @Nat.cast Int
\    instNatCastInt Nat.zero (pinned Lean's ↑Nat.zero, CoeT.coe's chain
\    unfolded), by mkCoe, by ensureHasType and by its resumption; texts
\    through binop% and an argument; Nat.zero against Option Nat (batch
\    14: coerceMonadLift?'s early return), @Option.some Nat Nat.zero;
\    e of type outParam Nat against Option Nat, its type reduced first
\    (isTypeApp?'s whnfR: Nat, no type application), @Option.some
\    (outParam Nat) e;
\ 2. refused: Nat against Bool and Bool against Option Nat (the search
\    finds none: Lean's type mismatch, 221), a pi and a type application
\    from another (131: coerceToFunction? and the monad lift, not ported);
\    rfl on i + ↑n = ↑n + i (Lean's 97);
\ 3. data older than format 4.4: a coercion found is 131, as before;
\ 4. malformed: an instance of another type (CoeT.coe unfolds to a Bool
\    against Int: Lean's "coerced expression has wrong type"; 131 here);
\    lf-menv-coe-decl? of no declaration;
\ 5. resources: the term store full at each request in turn, each heap
\    allocation refused in turn: full or Lean's term, never another one
\    (a refused reduction of e's type passed on, never the search alone);
\ 6. stack effects (every T{ }T checks the depth); the data's format
\    put back after test 3.
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ../support/tester.fs
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
decimal

: library ( -- c-addr u ) s" tests/front/coe-slice.ndjson" ;
: data ( -- c-addr u ) s" tests/front/coe-slice.elab.ndjson" ;
T{ library true lfc-library-open -> outcome-ok }T
T{ data ck-stage ck-stage stage-manifest manifest-digest elab-read -> outcome-ok }T
T{ lfc-rooms -> outcome-ok }T
lf-author-begin   \ a run's stores, where the terms below are made

\ ---- Terms by name, at given levels (as tests/front/elab.fs).
create us 4 2* cells allot
: u! ( level i -- ) >r dup lf-level-identity drop swap r> 2* cells us + 2! ;
: cst ( c-addr u n -- t )
  >r lfa-intern lf-name-generation @ us r> lf-cref-new 0= abort" ref"
  lf-cterm-new 0= abort" const" drop ;
: app ( f a -- t ) lf-term-app 0= abort" app" ;
: level1 ( -- level ) 0 lf-level-succ 0= abort" level" ;
: nat ( -- t ) s" Nat" 0 cst ;
: int ( -- t ) s" Int" 0 cst ;
: bool ( -- t ) s" Bool" 0 cst ;
: zero ( -- t ) s" Nat.zero" 0 cst ;
: same? ( a b -- flag ) lf-meta-eqv drop ;
\ ↑e: @Nat.cast.{0} Int instNatCastInt e.
: cast ( e -- t ) >r 0 0 u! s" Nat.cast" 1 cst int app s" instNatCastInt" 0 cst app r> app ;
: real-synth ( -- ) ['] lf-synth-instance is lf-meta-synth ;
: err ( -- code ) lf-elab-error drop ;

\ ---- 1. Accepted with Lean's term.
T{ zero int lf-elab-coe swap zero cast same? -> outcome-ok true }T
T{ lf-elab-reset zero int lf-elab-ensure swap zero cast same? -> outcome-ok true }T
T{ zero nat lf-elab-ensure swap zero same? -> outcome-ok true }T
\ Nat.zero against Option Nat, an application that is no proposition
\ (batch 14): coerceMonadLift? gives none at once, Nat being no type
\ application, so the search runs: optionCoe's @Option.some Nat Nat.zero,
\ pinned Lean's ↑Nat.zero. Its leaf in a text: o n = for o : Option Nat.
: option-nat ( -- t ) 0 0 u! s" Option" 1 cst nat app ;
: some-zero ( -- t ) 0 0 u! s" Option.some" 1 cst nat app zero app ;
T{ lf-elab-reset zero option-nat lf-elab-coe swap some-zero same? -> outcome-ok true }T
T{ lf-elab-reset zero option-nat lf-elab-ensure swap some-zero same? -> outcome-ok true }T
\ e's type reduced first (isTypeApp?'s whnfR, review M1 of batch 14):
\ @id.{1} (outParam.{1} Nat) Nat.zero, of type outParam Nat, an
\ application whose whnfR is Nat, against Option Nat: the search's
\ @Option.some (outParam Nat) e, as pinned Lean's (simp-init-cases/
\ coe_outparam.lf); without the reduction, the monad lift's 131.
: out-nat ( -- t ) level1 0 u! s" outParam" 1 cst nat app ;
: id-out ( -- t ) out-nat level1 0 u! s" id" 1 cst swap app zero app ;
: some-out ( -- t ) 0 0 u! s" Option.some" 1 cst out-nat app id-out app ;
T{ lf-elab-reset id-out option-nat lf-elab-coe swap some-out same? -> outcome-ok true }T
\ hasCoe (Extra.lean:232-240): the search from Nat to Int on a fresh local.
T{ nat int lf-coe-has -> true outcome-ok }T
\ The resumption of a postponed coercion: ?c : Int and Nat.zero, no longer
\ stuck: coerceCollectingNames? some, ?c := ↑Nat.zero (the retry's own
\ path; none of Init's texts tried reaches it). Not filled: against ?c :
\ Bool, Nat.zero has no coercion (none), ?c left unassigned; Int.natAbs
\ ?c's search holds ?c, which the search refuses (121, its own refusal).
: mvar ( type -- mvar ) lf-elab-pending-reset mv-opaque lf-mvar-new ok? 0= abort" mvar" ;
: retried ( e type -- mvar filled? outcome ) mvar tuck swap lf-elab-coe-resume ;
T{ zero int retried rot lf-mvar-value drop zero cast same? -> true outcome-ok true }T
T{ zero bool retried rot lf-mvar-value -> false outcome-ok false }T
variable cv
: natabs ( e -- t ) s" Int.natAbs" 0 cst swap app ;
: occurs-run ( -- filled? outcome ) int mvar dup cv ! dup natabs lf-elab-coe-resume ;
T{ occurs-run cv @ lf-mvar-value err -> false outcome-unsupported false 121 }T
\ Texts: binop%'s leaf and an argument (the Init harness compares the
\ same texts' terms node for node with pinned Lean's:
\ tests/front/simp-init-cases/coe_*.lf).
: nrun ( c-addr u -- code ) lf-author-begin lf-author-text drop lf-author-code ;
T{ s" theorem c1 Int explicit: i Nat explicit: n i n + i n + = := by by-rfl end c1" nrun
   -> 0 }T
T{ s" theorem c2 Nat explicit: n n Int.natAbs n = := by by-rfl end c2" nrun -> 0 }T
T{ s" theorem c6 Nat Option explicit: o Nat explicit: n o n = := by by-sorry end c6" nrun
   -> 0 }T

\ ---- 2. Refused.
\ No pending entry left by the refusal (class 6), here and after the
\ wrong type's 131 below.
T{ lf-elab-reset zero bool lf-elab-coe err lf-elab-pending# -> -1 outcome-invalid 221 0 }T
T{ lf-elab-reset zero nat nat lf-term-pi drop lf-elab-coe nip err
   -> outcome-unsupported 131 }T
\ A type application from another (Option Nat to Option Int): the monad
\ lift (coerceMonadLift?'s isDefEq of Option and Option, coeM), not
\ ported: 131, whatever the search. Bool.true against Option Nat is
\ searched: none, Lean's type mismatch.
: option-int ( -- t ) 0 0 u! s" Option" 1 cst int app ;
: none-nat ( -- t ) 0 0 u! s" Option.none" 1 cst nat app ;
T{ lf-elab-reset none-nat option-int lf-elab-coe nip err -> outcome-unsupported 131 }T
T{ lf-elab-reset s" Bool.true" 0 cst option-nat lf-elab-coe err
   -> -1 outcome-invalid 221 }T
T{ s" theorem w1 Int explicit: i Nat explicit: n i n + n i + = := by by-rfl end w1" nrun
   -> 97 }T

\ ---- 3. Data older than format 4.4: 131 for a coercion found.
: older ( -- level ) elab elab-level @ 3 elab elab-level ! ;
: back ( level -- ) elab elab-level ! ;
T{ older lf-elab-reset zero int lf-elab-coe nip err rot back -> outcome-unsupported 131 }T
T{ older lf-elab-reset zero option-nat lf-elab-coe nip err rot back
   -> outcome-unsupported 131 }T
T{ older nat int lf-coe-has rot back -> false outcome-unsupported }T
T{ 4 elab-format-at? -> true }T

\ ---- 4. Malformed: an instance of another type, @instCoeT.{1} Bool
\ Bool.true for CoeT Nat Nat.zero Int; and no declaration at all.
: bool-inst ( -- t )
  level1 0 u! s" instCoeT" 1 cst bool app s" Bool.true" 0 cst app ;
: head-named? ( t c-addr u -- flag ) rot lf-meta-head -rot lf-meta-const-named? ;
: coe-wrong ( type -- inst flag outcome )
  dup s" CoeT" head-named? if drop bool-inst true outcome-ok else lf-synth-instance then ;
' coe-wrong is lf-meta-synth
T{ lf-elab-reset zero int lf-elab-coe nip err lf-elab-pending#
   -> outcome-unsupported 131 0 }T
\ coerceSimple?'s check at the caller's transparency (default), as Lean's
\ isDefEq: a stand-in answering @instCoeT.{1} (id Int) (@id (id Int)
\ ↑Nat.zero), whose expansion's type, @id.{2} Type Int, is Int only when
\ the semireducible id unfolds (never with instances).
: level2 ( -- level ) level1 lf-level-succ 0= abort" level" ;
: id-int ( -- t )
  level2 0 u! s" id" 1 cst level1 lf-term-symbolic-sort 0= abort" sort" app int app ;
: id-val ( -- t ) zero cast level1 0 u! s" id" 1 cst id-int app swap app ;
: coe-id ( type -- inst flag outcome )
  dup s" CoeT" head-named? 0= if lf-synth-instance exit then
  drop level1 0 u! s" instCoeT" 1 cst id-int app id-val app true outcome-ok ;
' coe-id is lf-meta-synth
T{ lf-elab-reset zero int lf-elab-coe swap id-val same? -> outcome-ok true }T
\ The resumption's occursCheck: a stand-in answering @instCoeT.{1} Int ?c,
\ whose coe is ?c itself: ?c := ?c refused, not filled, no error.
: coe-self ( type -- inst flag outcome )
  dup s" CoeT" head-named? 0= if lf-synth-instance exit then
  drop level1 0 u! s" instCoeT" 1 cst int app cv @ app true outcome-ok ;
' coe-self is lf-meta-synth
T{ lf-elab-reset occurs-run cv @ lf-mvar-value err -> false outcome-ok false 0 }T
\ Each refusal on the way of that resumption (the occurs check's too):
\ full, or the same answer.
: r-pass ( e -- filled? outcome ) drop occurs-run ;
T{ zero ' r-pass heap-sweep swept? -> true }T
\ An instance the projection cannot reduce (a stand-in's metavariable of
\ type CoeT Nat Nat.zero Int): unfoldDefinition? none, .continue, and
\ @CoeT.coe Nat Nat.zero Int ?i stays, as in Lean.
: coe-mvar ( type -- inst flag outcome )
  dup s" CoeT" head-named? 0= if lf-synth-instance exit then
  mv-opaque lf-mvar-new ok? 0= abort" mvar" true outcome-ok ;
' coe-mvar is lf-meta-synth
T{ lf-elab-reset zero int lf-elab-coe swap s" CoeT.coe" head-named? -> outcome-ok true }T
\ hasCoe from the max type (Extra.lean:312-313): Nat first, then Int,
\ whose search to Nat finds none (a stand-in: on Init the real one finds
\ none, this slice leaves out an instance it tries), so Int becomes the
\ max type and n is coerced: n + i = n + i is ↑n + i = ↑n + i, by rfl.
: to-nat? ( type -- flag ) lf-term-second@ s" Nat" 0 cst lf-meta-eqv drop ;
: coe-no-nat ( type -- inst flag outcome )
  dup s" CoeT" head-named? if dup to-nat? if drop -1 false outcome-ok exit then then
  lf-synth-instance ;
' coe-no-nat is lf-meta-synth
T{ s" theorem c3 Nat explicit: n Int explicit: i n i + n i + = := by by-rfl end c3" nrun
   -> 0 }T
\ applyCoe's leaf when mkCoe is refused there (the second CoeT search
\ full): the run ends full, never with the leaf left uncoerced.
variable coes
: coe-second-full ( type -- inst flag outcome )
  dup s" CoeT" head-named? 0= if lf-synth-instance exit then
  1 coes +! coes @ 2 = if drop -1 false outcome-full else lf-synth-instance then ;
' coe-second-full is lf-meta-synth
T{ 0 coes ! s" theorem c4 Int explicit: i Nat explicit: n i n + i = := by by-sorry end c4"
   nrun dup lf-author-outcome coes @ -> 60 outcome-full 2 }T
\ The leaf's refusal at its own syntax (withRef): the second search
\ answers an instance of another type (131), seen at n, column 46 (the
\ statement's error stands at end).
: coe-second-wrong ( type -- inst flag outcome )
  dup s" CoeT" head-named? 0= if lf-synth-instance exit then
  1 coes +! coes @ 2 = if coe-wrong else lf-synth-instance then ;
' coe-second-wrong is lf-meta-synth
: see-at ( -- line col ) lfa-error lfa-err-see @ lfa-pos> ;
T{ 0 coes ! s" theorem c5 Int explicit: i Nat explicit: n i n + i = := by by-sorry end c5"
   nrun see-at -> 131 1 46 }T
real-synth
T{ -1 lf-menv-coe-decl? -> false outcome-invalid }T
: decl ( c-addr u -- d ) lfa-intern lf-menv-find ok? 0= abort" decl" ;
T{ s" CoeT.coe" decl lf-menv-coe-decl? s" Nat.cast" decl lf-menv-coe-decl?
   -> true outcome-ok false outcome-ok }T
T{ s" Int" decl lf-menv-coe-decl? -> false outcome-ok }T

\ ---- 5. Every refusal on the way: full, or Lean's term.
int constant c-to
: c-pass ( e -- e' outcome ) c-to lf-elab-coe lf-elab-error-reset ;
T{ zero ' c-pass room-sweep swept? -> true }T
T{ zero ' c-pass heap-sweep swept? -> true }T
option-nat constant o-to
: o-pass ( e -- e' outcome ) o-to lf-elab-coe lf-elab-error-reset ;
T{ zero ' o-pass room-sweep swept? -> true }T
T{ zero ' o-pass heap-sweep swept? -> true }T
\ e's type refused on the way: @id.{1} ((fun x => Option x) Nat) Nat.zero
\ against Option Int, its type's whnfR (isTypeApp?, a beta step) with the
\ store full at each request in turn, then each heap allocation refused
\ in turn, the later ones granted: full, or the monad lift's 131, never
\ the search that a refused reduction read as none would run (review L2
\ of batch 14).
: redex ( -- t )
  level1 lf-term-symbolic-sort drop 0 0 u! s" Option" 1 cst 0 lf-term-bvar drop app
  lf-term-lam drop nat app ;
: id-redex ( -- t ) redex level1 0 u! s" id" 1 cst swap app zero app ;
option-int constant oi-to
: oi-pass ( e -- e' outcome ) oi-to lf-elab-coe lf-elab-error-reset ;
T{ id-redex ' oi-pass room-sweep swept? -> true }T
T{ id-redex ' oi-pass heap-sweep swept? -> true }T
T{ depth -> 0 }T
cr .( coe.fs: all tests passed) cr
bye
