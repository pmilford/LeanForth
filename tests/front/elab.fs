\ The elaborator (plan S1, FE1e6-7; src/front/elab-pending.fs,
\ elab-app.fs, elab-term.fs, elab-decl.fs) over the S1 slice and its
\ elaboration data (tests/front/s1-slice.ndjson, format 3), in the
\ command line's run mode, with Lean's instance search (synth.fs) and the
\ data's default instances, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md. Stand-ins replace the search
\ (defeq.fs's hook lf-meta-synth) or the default instances
\ (lf-elab-default-instances) only where a test says so, and are put
\ back after it. tests/front/check_elab.py runs the S1 files through
\ bin/leanforth against pinned Lean.
\ 1. Every outcome: terms (numerals through default instances, 0 + 0 = 0
\    and 2 + 2 = 4, term and tactic proofs, applications with implicit
\    arguments, binrel% with and with no max type), Lean's errors 125,
\    126, 127, 129, 131 (twice: analyze and ensureHasType), 140 and 141
\    (#check inside a declaration or a tactic block), the search's own
\    refusal 119 (a
\    tried instance the slice leaves out), unsupported 132, 135, 136,
\    137, 139 (a level metavariable left in a statement), exhausted 138
\    at a declaration and at a tactic step;
\ 2. malformed: a variable slot no binder has;
\ 3. stack effects (every T{ }T checks the depth);
\ 4. whole runs: declarations in a row, a failure, then a fresh one;
\ 5. resources: the budget per declaration, and the elaborator's own
\    visits spending it;
\ 6. state: after a failure the next declaration is as in a fresh run;
\    the default instances' rollback; the pending list's window around
\    lf-elab-synth{ }lf-elab-synth; a Lean error caught by commitWhen;
\ 7. regression pins: the golden traces of C17 and C1 (with lazy delta's
\    unfolding of outParam, as pinned Lean's isDefEq.delta trace).
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ../support/tester.fs
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
decimal

: library ( -- c-addr u ) s" tests/front/s1-slice.ndjson" ;
: data ( -- c-addr u ) s" tests/front/s1-slice.elab.ndjson" ;
T{ library true lfc-library-open -> outcome-ok }T
T{ data ck-stage ck-stage stage-manifest manifest-digest elab-read -> outcome-ok }T
T{ lfc-rooms -> outcome-ok }T

\ ---- Terms by name, at given levels.
create us 4 2* cells allot
: u! ( level i -- ) >r dup lf-level-identity drop swap r> 2* cells us + 2! ;
: cst ( c-addr u n -- t )
  >r lfa-intern lf-name-generation @ us r> lf-cref-new 0= abort" ref"
  lf-cterm-new 0= abort" const" drop ;
: app ( f a -- t ) lf-term-app 0= abort" app" ;
: level1 ( -- level ) 0 lf-level-succ 0= abort" level" ;
: nat ( -- t ) s" Nat" 0 cst ;
: nlit ( u -- t ) lf-hterm-cell 0= abort" lit" drop ;
: num ( u -- t )   \ @OfNat.ofNat.{0} Nat (nat_lit u) (instOfNatNat (nat_lit u))
  >r 0 0 u! s" OfNat.ofNat" 1 cst nat app r@ nlit app s" instOfNatNat" 0 cst r> nlit app app ;
: eq-nat ( a b -- t ) >r >r level1 0 u! s" Eq" 1 cst nat app r> app r> app ;
: refl-nat ( a -- t ) >r level1 0 u! s" Eq.refl" 1 cst nat app r> app ;
: zero ( -- t ) s" Nat.zero" 0 cst ;
: nat3 ( c-addr u -- t ) 3 >r 0 0 u! 0 1 u! 0 2 u! r> cst nat app nat app nat app ;
: hadd ( a b -- t )   \ @HAdd.hAdd.{0,0,0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) a b
  >r >r s" HAdd.hAdd" nat3 0 0 u! s" instHAdd" 1 cst nat app s" instAddNat" 0 cst app app
  r> app r> app ;
: same? ( a b -- flag ) lf-meta-eqv drop ;

\ ---- Stand-ins (each test that sets one puts the real word back).
: real-synth ( -- ) ['] lf-synth-instance is lf-meta-synth ;
\ The default-instances word elab-pending.fs installs, kept before any
\ stand-in replaces it.
action-of lf-elab-default-instances constant shipped-defaults
: real-defaults ( -- ) shipped-defaults is lf-elab-default-instances ;
: no-defaults ( class -- addr n outcome ) drop 0 0 outcome-ok ;
: head-named? ( t c-addr u -- flag ) rot lf-meta-head -rot lf-meta-const-named? ;
\ No instance of Add (Lean's failed to synthesize, inside commitWhen);
\ any other problem to the search.
: add-none ( type -- inst flag outcome )
  dup s" Add" head-named? if drop -1 false outcome-ok else lf-synth-instance then ;
\ A search that fails with no Lean error for Add (as a corrupt state
\ would): invalid, recorded as 76, never caught.
: add-broken ( type -- inst flag outcome )
  dup s" Add" head-named? if drop -1 false outcome-invalid else lf-synth-instance then ;
\ OfNat problems always stuck (Lean's undef), for synthesis that fails
\ only when nothing may wait any more.
: of-nat-stuck ( type -- inst flag outcome )
  dup s" OfNat" head-named? if drop -1 false lf-meta-stuck else lf-synth-instance then ;
\ No instance of OfNat at all: failed to synthesize.
: no-of-nat ( type -- inst flag outcome )
  dup s" OfNat" head-named? if drop -1 false outcome-ok else lf-synth-instance then ;
\ OfNat's default instances: first HAdd's instHAdd, which fails to unify
\ and is rolled back, then instOfNatNat.
: dflt-named ( c-addr u -- v )
  lfa-intern lf-menv-data-decl 0= abort" decl"
  elab-default elab-count 0 ?do i elab-default@ drop nip over = if drop i unloop exit then
  loop true abort" no default" ;
create two-defaults 2 cells allot
\ HAdd's default instances twice: hasHeterogeneousDefaultInstances
\ scans them (two or more), neither heterogeneous.
: two-hadd ( class -- addr n outcome )
  drop s" instHAdd" dflt-named dup two-defaults ! two-defaults cell+ ! two-defaults 2
  outcome-ok ;
: wrong-first ( class -- addr n outcome )
  drop s" instHAdd" dflt-named two-defaults ! s" instOfNatNat" dflt-named two-defaults cell+ !
  two-defaults 2 outcome-ok ;
\ CoeT problems (analyze's hasCoe, elab-term.fs; simp batch 7, task A)
\ answered none, stuck, found (the problem itself the instance), or none
\ then found; each counted in coes, the first one's target (CoeT's last
\ argument) kept in coe-to, its term (the middle one) in coe-val; any
\ other problem to the search.
variable coes  variable coe-to  variable coe-head  variable coe-val
: coe-first ( type -- )
  dup lf-term-second@ coe-to ! dup lf-term-first@ lf-term-second@ coe-val !
  lf-meta-head coe-head ! ;
: coe-asked ( type -- ) 1 coes +! coes @ 1 = if coe-first else drop then ;
: coe? ( type -- type flag ) dup s" CoeT" head-named? ;
: coe-none ( type -- inst flag outcome )
  coe? if coe-asked -1 false outcome-ok else lf-synth-instance then ;
: coe-stuck ( type -- inst flag outcome )
  coe? if coe-asked -1 false lf-meta-stuck else lf-synth-instance then ;
: coe-found ( type -- inst flag outcome )
  coe? if dup coe-asked true outcome-ok else lf-synth-instance then ;
: coe-late ( type -- inst flag outcome )
  coe? if dup coe-asked coes @ 2 = outcome-ok else lf-synth-instance then ;

\ ---- Running texts.
: nrun ( c-addr u -- outcome ) lf-author-begin lf-author-text ;
: err ( -- code line col ) lf-author-code lfa-error lfa-err-at @ lfa-pos> ;
: see-at ( -- line col ) lfa-error lfa-err-see @ lfa-pos> ;
: nfails ( c-addr u -- code line col ) nrun drop err ;
: decl0 ( -- decl ) lf-author-count begin 1- dup lfa-library? 0= until lf-author-decl ;
: ty ( -- t ) decl0 lf-fdecl-type @ ;
: va ( -- t ) decl0 lf-fdecl-value @ ;

\ ---- 7. Golden traces (FE1E 1.6) of C17, 0 + 0 = 0, and C1, 0 + n = n,
\ first, as in a fresh run (the metavariables' numbers are a fresh run's):
\ pinned Lean's order of events (tests/front/s1-c17.lean's trace: the
\ three numerals' instance problems stuck and resumed in each tree's
\ round, elabAppArgs of HAdd.hAdd with ?α ?β ?γ ?self and the two
\ operands, finalize's HAdd problem stuck, then the default instances:
\ instHAdd rolled back while ?α is open, instOfNatNat, instHAdd again;
\ C1: analyze's max type Nat, hasHomogeneousInstance's mkAppM, finalize).
\ Lazy delta unfolds outParam where pinned Lean's isDefEq.delta trace
\ does: never for C17's statement, three times for C1's (mkAppM at
\ default transparency, the search's assignOutParams at instances).
: golden ( c-addr u -- c-addr' u' ) slurp-file ;
true lf-elab-trace!
T{ s" axiom c17 0 0 + 0 = end c17" nrun -> outcome-ok }T
T{ lf-elab-trace s" tests/front/s1-c17.trace" golden compare -> 0 }T
T{ s" axiom c1 Nat explicit: n 0 n + n = end c1" nrun -> outcome-ok }T
T{ lf-elab-trace s" tests/front/s1-c1.trace" golden compare -> 0 }T
false lf-elab-trace!

\ ---- 5. No room, at theorem t's allocations in turn (review s1-elab
\ re-check M2): the k-th from its start refused, for every 61st k from 1
\ (t makes about 4,300; all of them would take 20 s), t stops with no
\ room for terms (60), or, where only a cache could not grow (core's
\ stamps), is made as without the refusal; past the last, it is made.
: t-text ( -- c-addr u ) s" theorem t 0 0 + 0 = := by by-rfl end t" ;
: t-made? ( -- flag )
  ty 0 num 0 num hadd 0 num eq-nat same? va 0 num 0 num hadd refl-nat same? and ;
: t-refused ( k -- outcome refused? )
  heap-refusals ! t-text nrun heap-refusals @ 0= 0 heap-refusals ! ;
\ (no room for the run's saves, 88: rfl's alternatives each try from a
\ saved state, plan row TB2 batch 3a)
: t-full? ( -- flag ) lf-author-code dup 60 = swap 88 = or ;
: t-good? ( outcome refused? -- flag )
  swap ok? if drop t-made? else t-full? and then ;
variable sweep-good
: sweep-step ( k -- k' more? )
  61 + dup t-refused dup >r t-good? sweep-good @ and sweep-good ! r> ;
: sweep ( -- k flag ) true sweep-good ! -60 begin sweep-step 0= until sweep-good @ ;
T{ sweep swap 1000 > -> true true }T
T{ t-text nrun t-made? -> outcome-ok true }T

\ ---- 1. Terms. 0 = 0: binrel% with no max type, both numerals pending,
\ then default instances in the statement's synthesis (instOfNatNat,
\ priority 100, after 1000 and 500 found none); by-rfl closes it.
T{ s" theorem z0 0 0 = := by by-rfl end z0" nrun -> outcome-ok }T
T{ ty 0 num 0 num eq-nat same? va lf-term-app? -> true true }T
\ The term proof 0 Eq.refl: finalize compares @Eq Nat (OfNat.ofNat ..)
\ with @Eq ?α (OfNat.ofNat ?T ..) by lazy delta (S2 merge A).
T{ s" theorem z0b 0 0 = := 0 Eq.refl end z0b" nrun ty 0 num 0 num eq-nat same?
   va 0 num refl-nat same? -> outcome-ok true true }T
\ Nat.zero = 0: max type Nat, the numeral's ?T unified with it (applyCoe).
T{ s" axiom z1 Nat.zero 0 = end z1" nrun -> outcome-ok }T
T{ ty zero 0 num eq-nat same? -> true }T
\ A numeral against Nat (Nat.succ's binder): its instance found at once.
T{ s" axiom z2 0 Nat.succ 1 = end z2" nrun -> outcome-ok }T
: nsucc ( t -- t' ) s" Nat.succ" 0 cst swap app ;
T{ ty 0 num nsucc 1 num eq-nat same? -> true }T
\ Parameters: n : Nat, its variable in the statement and the proof.
T{ s" theorem z3 Nat explicit: n n n = := n Eq.refl end z3" nrun -> outcome-ok }T
T{ ty lf-term-pi? ty lf-term-first@ nat same? va lf-term-lam? -> true true true }T
\ A tactic proof: by-rfl on the elaborated statement; by-exact's term.
T{ s" theorem z4 Nat.zero Nat.zero = := by by-rfl end z4" nrun -> outcome-ok }T
T{ s" theorem z5 Nat.zero Nat.zero = := by Nat.zero Eq.refl by-exact end z5" nrun
   -> outcome-ok }T
T{ va zero refl-nat same? -> true }T
\ An axiom's statement alone.
T{ s" axiom z6 Nat.zero 0 = end z6" nrun ty zero 0 num eq-nat same? va -> outcome-ok true -1 }T
\ S1's end: 0 + 0 = 0 by rfl, binop% under binrel%, HAdd's default
\ instance instHAdd and then Add Nat; @Eq.refl.{1} Nat (0 + 0).
T{ s" theorem t 0 0 + 0 = := by by-rfl end t" nrun -> outcome-ok }T
T{ ty 0 num 0 num hadd 0 num eq-nat same? va 0 num 0 num hadd refl-nat same? -> true true }T
\ HAdd.hAdd applied by name (Lean.Internal.coeM is in the slice, so its
\ result is the out-parameter of its local instance: finalize
\ synthesizes, as Lean's resultIsOutParamSupport); @OfNat.ofNat ?a 0 ?i
\ against Nat.succ's Nat (pinned Lean: axiom p2 : Nat.succ (OfNat.ofNat
\ 0) = ...): finalize's trySynthesizeAppInstMVars fills OfNat Nat 0 and
\ takes it out of the list.
T{ s" theorem q4 Nat.zero Nat.zero HAdd.hAdd Nat.zero Nat.zero HAdd.hAdd = := Nat.zero Nat.zero HAdd.hAdd Eq.refl end q4"
   nrun ty zero zero hadd zero zero hadd eq-nat same? -> outcome-ok true }T
T{ s" axiom p2 0 OfNat.ofNat Nat.succ Nat.zero Nat.succ = end p2" nrun -> outcome-ok }T
\ HAdd.hAdd as an argument against Bool (Bool.and's domain): at {γ} the
\ rest ends in γ, the out-parameter of the instance binder after it
\ (isNextOutParamOfLocalInstanceAndResult, ea-binder-out?: binder k+1+j
\ of the head), so Bool is not propagated; HAdd Nat Nat ?γ gives Nat,
\ and Nat against Bool is Lean's coercion step: Bool's whnfR no type
\ application, so the CoeT search runs (131 before batch 13), and in this
\ slice it meets an instance the slice leaves out (119; on Init it finds
\ none, pinned Lean's Application type mismatch, 222). Bool propagated
\ first would make HAdd Nat Nat Bool, which has no instance (125; review
\ of simp batch 7, m1, fault b7fix-out-binder-index).
T{ s" Nat.zero Nat.zero HAdd.hAdd Bool.true Bool.and #check" nrun lf-author-code nip -> 119 }T
\ A leaf of unknown type under +, with two default instances of HAdd
\ (a stand-in list): hasHeterogeneousDefaultInstances scans them, finds
\ neither heterogeneous, and the leaf is made the max type's.
' two-hadd is lf-elab-default-instances
T{ s" axiom c1h Nat explicit: n 0 n + n = end c1h" nrun -> outcome-ok }T
\ One of them heterogeneous (a stand-in: instHSub's record twice, made
\ to name Nat.succ_sub_succ_eq_sub, whose type ends in @Eq Nat _ _, Nat
\ in a's place): the right leaf 0 is left as it is (Extra.lean:428-429),
\ not made Nat, so OfNat ?α 0, which no default of the list solves, is
\ stuck (126).
variable hsub   variable hsub-decl
: hetero-hsub ( class -- addr n outcome )
  drop hsub @ dup two-defaults ! two-defaults cell+ ! two-defaults 2 outcome-ok ;
: hsub-cell ( -- addr ) hsub @ ed-dflt ed-dflt-decl ;
: hetero-on ( -- )
  s" instHSub" dflt-named hsub ! hsub-cell @ hsub-decl !
  s" Nat.succ_sub_succ_eq_sub" lfa-intern lf-menv-data-decl 0= abort" decl" hsub-cell ! ;
' hetero-hsub is lf-elab-default-instances
T{ hetero-on s" axiom c1k Nat explicit: n n 0 + n = end c1k" nrun hsub-decl @ hsub-cell !
   lf-author-code -> outcome-invalid 126 }T
real-defaults
\ C16, 2 + 2 = 4, by rfl (Nat literals in isDefEq).
T{ s" theorem z7 2 2 + 4 = := by by-rfl end z7" nrun ty 2 num 2 num hadd 4 num eq-nat same?
   -> outcome-ok true }T

\ ---- 1. Lean's errors, each at end (or the tactic's word) with the
\ syntax's place as the second position.
\ OfNat Bool 0 (the numeral at Bool, the max type): on the slice the
\ search tries an instance the slice leaves out (119, synth.fs's code);
\ with no OfNat instance at all, Lean's failed to synthesize (125).
T{ s" theorem e1 Bool.true 0 = := Bool.true Eq.refl end e1" nfails see-at
   -> 119 1 47 1 22 }T
' no-of-nat is lf-meta-synth
T{ s" theorem e1 Bool.true 0 = := Bool.true Eq.refl end e1" nfails see-at
   -> 125 1 47 1 22 }T
real-synth
\ typeclass instance problem is stuck: no default instance to fire; at
\ the oldest pending numeral, column 12 as pinned Lean's (the smallest
\ syntax range, the earliest first).
' no-defaults is lf-elab-default-instances
T{ s" theorem e2 0 0 = := 0 Eq.refl end e2" nfails see-at -> 126 1 31 1 12 }T
real-defaults
\ numerals are data: 0 against the proposition Nat.zero = Nat.zero.
T{ s" theorem e3 Nat.zero Nat.zero = := 0 end e3" nfails see-at -> 127 1 37 1 35 }T
\ The same in a tactic's term (tactic-core.fs's lf-tac-elab-fail, review
\ tactic-fidelity L7): the error at the step, the numeral the second
\ position.
T{ s" theorem e3t Nat.zero Nat.zero = := by 0 by-exact end e3t" nfails see-at
   -> 127 1 41 1 39 }T
\ A coercion Lean would look for: in Nat.zero = Bool.true analyze asks
\ hasCoe, whose search for CoeT Bool b Nat meets an instance the slice
\ leaves out (119; 131 before simp batch 7); Bool.true as a proof of
\ Nat.zero = Nat.zero is ensureHasType's mkCoe, whose search for CoeT
\ Bool b (Nat.zero = Nat.zero) meets it too (119; 131 before batch 10).
T{ s" theorem e4 Nat.zero Bool.true = := by by-sorry end e4" nfails see-at
   -> 119 1 48 1 31 }T
\ hasCoe (Extra.lean:232-240, 307-314; simp batch 7, task A): with Nat
\ the max type, the Bool leaf asks CoeT Bool b Nat (the leaf's type to
\ the max type), then CoeT Nat n Bool. None or stuck both ways is
\ uncomparable: the tree is elaborated as it stands, HAdd Bool Nat ?c
\ then has no instance (125), and the relation's sides alone meet
\ ensureHasType's coercion, a third search, none: Lean's type mismatch
\ (221; 131 before batch 13; pinned Lean on #check Nat.zero = Bool.true).
\ Found either way is refused at once with this slice's format-3 data
\ (131: expandCoe reads format 4.4's tags), the second test not asked.
: coes-run ( c-addr u xt -- code coes to-nat? )
  is lf-meta-synth 0 coes ! nfails 2drop coes @ coe-to @ nat same? real-synth ;
: c-add ( -- c-addr u ) s" theorem c1 Nat.zero Bool.true Nat.zero + = := by by-sorry end c1" ;
T{ c-add ' coe-none coes-run c-add ' coe-stuck coes-run -> 125 2 true 125 2 true }T
T{ c-add ' coe-found coes-run c-add ' coe-late coes-run -> 131 1 true 131 2 true }T
T{ s" Nat.zero Bool.true = #check" ' coe-none coes-run -> 221 3 true }T
\ ^'s exponent is no leaf of analyze (Extra.lean:269, the base only): a
\ Bool exponent of a Nat base asks no coercion even where one would be
\ found; the search for HPow Nat Bool ?c follows (119 here: the slice
\ leaves an instance out).
: c-pow ( -- c-addr u ) s" theorem c2 Nat.zero Bool.true ^ Nat.zero = := by by-sorry end c2" ;
T{ c-pow ' coe-found coes-run nip -> 119 0 }T
\ A binder only whnf shows (simp batch 7, task B): h : ¬ Nat.zero =
\ Nat.zero, whose type as written has no binder, applied to a proof:
\ elabAppArgs reads the kind from whnf's pi, Nat.zero = Nat.zero -> False
\ (Not's body; Lean's fType.bindingInfo!). That pi is the library's,
\ decoded from the export, which may have merged it with a binder of
\ another kind (review of simp batch 7, M1; binder-table.fs's
\ lf-pres-lent?), so its kind is unknown: 136 (Lean: h (Eq.refl
\ Nat.zero) accepted; applied to a Nat, application type mismatch).
T{ s" theorem t6 Nat.zero Nat.zero = ¬ explicit: h False := ' h Nat.zero Eq.refl $ end t6"
   nfails drop drop -> 136 }T
T{ s" theorem t6w Nat.zero Nat.zero = ¬ explicit: h False := ' h Nat.zero $ end t6w"
   nfails drop drop -> 136 }T
\ CoeT.{u, v} with u the leaf's type's level, v the max type's: a True
\ leaf (True : Prop) against Nat asks CoeT.{0, 1} True t Nat.
: coe-0-1 ( -- c ) 0 0 u! level1 1 u! s" CoeT" 2 cst ;
T{ s" Nat.zero True.intro Nat.zero + = #check" ' coe-none coes-run drop 2drop
   coe-head @ coe-0-1 same? -> true }T
T{ s" theorem e4b Nat.zero Nat.zero = := Bool.true end e4b" nfails see-at
   -> 119 1 46 1 36 }T
\ type expected (ensureType): Nat.zero as a statement (pinned Lean: "type
\ expected, got (Nat.zero : Nat)").
T{ s" axiom q3 Nat.zero end q3" nfails see-at -> 130 1 19 1 10 }T
\ mkCoe where ensureHasType's isDefEq fails (front/coerce.fs; batch 10,
\ item 1b; TermElabM.lean:1294-1340, Meta/Coe.lean:259-278): the search
\ for CoeT of the term itself. Its none is Lean's type mismatch, rejected:
\ 221 for a value against the statement, 222 (Lean's application type
\ mismatch) for an argument; found is 131 with this slice's format-3 data
\ (expandCoe reads format 4.4's coe_decl tags: tests/front/coe.fs). Stuck
\ postpones the coercion (batch 11; TermElabM.lean:1308-1311): still
\ stuck when nothing may wait, it is the same mismatch, at the same
\ place (reportStuckSyntheticMVar, SyntheticMVars.lean:304-310), after
\ the search ran five times, as pinned Lean's did on batch 9's c-wrong
\ (mkCoe and four resumptions). An expected type for which coerce? may
\ do more than search (whnfR a pi: a coercion to a function; a type
\ application, not a proposition: a monad lift): 131 whatever the search;
\ Nat, no application, is searched: none, 222 (131 before batch 13).
: coe-code-of ( c-addr u xt -- code ) is lf-meta-synth nfails 2drop real-synth ;
: m-val ( -- c-addr u ) s" theorem m1 Nat.zero Nat.zero = := Bool.true end m1" ;
: m-arg ( -- c-addr u ) s" theorem m2 Nat.zero Nat.zero = := True.intro Eq.symm end m2" ;
T{ m-val ' coe-none coe-code-of m-val ' coe-found coe-code-of m-val ' coe-stuck coe-code-of
   -> 221 131 221 }T
T{ m-arg ' coe-none coe-code-of m-arg ' coe-found coe-code-of m-arg ' coe-stuck coe-code-of
   -> 222 131 222 }T
: coe-at ( c-addr u xt -- line col ) is lf-meta-synth nfails rot drop real-synth ;
T{ m-arg ' coe-stuck coe-at m-arg ' coe-none coe-at d= -> true }T
T{ m-arg ' coe-stuck coes-run drop -> 222 5 }T
\ The mismatch's second position is the argument's (elabAndAddNewArg's
\ withRef stx, App.lean:440-443; batch 12, S3): True.intro at column 35,
\ found at once or after the coercion was postponed (its entry keeps the
\ argument's place); of And.intro's two, the one that does not fit, the
\ second, then the first (pinned Lean on the twins, theorem m2 : Nat.zero
\ = Nat.zero := Eq.symm True.intro and m5/m6 : True ∧ True := And.intro
\ True.intro true and its swap: Application type mismatch at the argument).
: coe-see ( c-addr u xt -- code line col ) is lf-meta-synth nfails 2drop see-at real-synth ;
T{ m-arg ' coe-none coe-see m-arg ' coe-stuck coe-see -> 222 1 35 222 1 35 }T
T{ s" theorem m5 True True And := True.intro Bool.true And.intro end m5" ' coe-none coe-see
   -> 222 1 40 }T
T{ s" theorem m6 True True And := Bool.true True.intro And.intro end m6" ' coe-none coe-see
   -> 222 1 29 }T
\ The application's own later error is at the application again: with
\ no HAdd instance, finalize's failed to synthesize at HAdd.hAdd, not at
\ the argument that fitted last.
: hadd-none ( type -- inst flag outcome )
  dup s" HAdd" head-named? if drop -1 false outcome-ok else lf-synth-instance then ;
T{ s" Nat.zero Nat.zero HAdd.hAdd #check" ' hadd-none coe-see -> 125 1 19 }T
\ mkCoe's CoeT problem holds e itself (coerceSimple?, Meta/Coe.lean:77-82;
\ CoeDep instances read it): CoeT Bool Bool.true (Nat.zero = Nat.zero),
\ never a fresh local (review of batch 10, L1).
T{ m-val ' coe-none coes-run 2drop drop coe-val @ s" Bool.true" 0 cst same? -> true }T
T{ s" Bool.true Nat.succ #check" ' coe-none coe-code-of -> 222 }T
T{ s" theorem m3 True True → := Bool.true end m3" ' coe-none coe-code-of -> 131 }T
T{ ' coe-none is lf-meta-synth m-val nrun real-synth -> outcome-invalid }T
\ With the real search the slice's CoeT problem meets an instance it
\ leaves out: that refusal (119), never a mismatch.
T{ m-arg nfails 2drop -> 119 }T
\ Every refusal on the way, the term store full at each request in turn
\ (sharing off): full, or the mismatch, never another answer.
zero zero eq-nat constant m-to
: m-pass ( e -- e outcome ) m-to lf-elab-ensure lf-elab-error-reset ;
' coe-none is lf-meta-synth
T{ s" Bool.true" 0 cst ' m-pass room-sweep swept? -> true }T
\ Against (fun x => x = x) Nat.zero, whose whnfR makes terms: each of
\ them refused in turn too.
nat 0 lf-term-bvar drop dup eq-nat lf-term-lam drop zero app constant m-redex
: m-pass2 ( e -- e outcome ) m-redex lf-elab-ensure lf-elab-error-reset ;
T{ s" Bool.true" 0 cst ' m-pass2 room-sweep swept? -> true }T
real-synth
\ #check of a term the elaborator refuses (221, 131 before batch 13), and
\ a #check line whose printing fails (the printer limited to one nested
\ visit: no room, 60; review s1-elab L, the printer's outcome passed on).
' coe-none is lf-meta-synth
T{ s" Nat.zero Bool.true = #check" nfails see-at -> 221 1 22 1 20 }T
real-synth
1 lf-print-limit! drop
T{ s" 0 0 + 0 = #check" nfails lfa-error lfa-err-see @ -> 60 1 11 -1 }T
lf-print-default-limit lf-print-limit! drop
\ A recursor applied: elaborating as an eliminator (FE5).
T{ s" Nat.zero ' Nat.rec Nat.zero $ #check" nfails see-at -> 135 1 31 1 12 }T
\ #check of a constant alone: Lean prints its signature (FE2).
T{ s" Nat.zero #check" nfails see-at -> 137 1 10 1 1 }T
\ #check of a numeral: 0 : Nat by the default instance; with none, a
\ hole left (FE2).
T{ s" 0 #check" nrun -> outcome-ok }T
' no-defaults is lf-elab-default-instances
T{ s" 0 #check" nfails see-at -> 137 1 3 1 1 }T
real-defaults
\ The tactics' term (by-exact through lf-tac-elab, review s1-elab H2):
\ its elaboration fails, numerals are data (127 at by-exact); its
\ synthesis with no postponing finds a problem stuck (126). The same for
\ a term proof's synthesis after elabTermEnsuringType (126 at end).
T{ s" theorem x1 Nat.zero Nat.zero = := by 0 by-exact end x1" nfails see-at
   -> 127 1 40 1 38 }T
' of-nat-stuck is lf-meta-synth  ' no-defaults is lf-elab-default-instances
T{ s" theorem x2 Nat := by 0 by-exact end x2" nfails see-at -> 126 1 24 1 22 }T
T{ s" theorem x3 Nat := 0 end x3" nfails see-at -> 126 1 21 1 19 }T
real-synth real-defaults
\ #check is a command (review s1-elab M1): inside a declaration and of a
\ binder's variable it is error 140, Lean's "unexpected token '#check';
\ expected term"; inside a tactic block, which Lean would end there, 141.
T{ s" theorem m1 Nat.zero Nat.zero = #check Nat.zero Nat.zero = := by by-rfl end m1"
   nfails -> 140 1 32 }T
T{ s" theorem m2 Nat explicit: n n #check n n = := n Eq.refl end m2" nfails -> 140 1 30 }T
T{ s" theorem m3 Nat.zero Nat.zero = := by Nat.zero #check by-rfl end m3" nfails
   -> 141 1 47 }T
T{ s" theorem m4 Nat.zero Nat.zero = := Nat.zero #check Eq.refl end m4" nfails
   -> 140 1 44 }T
\ A statement left with a level metavariable (PUnit.{?u}): Lean's
\ levelMVarToParam names it (pinned Lean: h3.{u_1} : PUnit.{u_1};
\ statement slice A, elab-level.fs).
: univ0 ( -- name ) decl0 lf-fdecl-universe-names drop @ ;
T{ s" axiom h3 PUnit end h3" nrun decl0 lf-fdecl-universe-names nip -> outcome-ok 1 }T
T{ univ0 lf-name-text s" u_1" compare ty lf-term-first@ lf-cref-slot lf-cref-pairs drop
   0 lf-cref-pair@ drop lf-level-first@ univ0 = -> 0 true }T
\ The budget: three steps are not enough for a declaration (138), the
\ next declaration has the whole budget again.
T{ 3 lf-elab-fuel! s" theorem e6 Nat.zero Nat.zero = := by by-rfl end e6" nfails
   -> 138 1 45 }T
T{ lf-meta-default-budget lf-elab-fuel!
   s" theorem e7 Nat.zero Nat.zero = := by by-rfl end e7" nrun -> outcome-ok }T
\ The elaborator's own visits spend the budget too (Lean's
\ maxHeartbeats counts them): axiom a6 Nat takes six steps, two of
\ them the elaborator's visits; five are not enough (ensureType's isType
\ answers for Nat : Type, no isDefEq with Sort ?u: review N2 of 2026-11-18).
T{ 6 lf-elab-fuel! s" axiom a6 Nat end a6" nrun -> outcome-ok }T
T{ 5 lf-elab-fuel! s" axiom a7 Nat end a7" nfails -> 138 1 14 }T
lf-meta-default-budget lf-elab-fuel!
\ Sorts as the front end makes them, symbolic (review N2 of 2026-11-18):
\ Lean's isSort and isProp (core's lf-sort?, lf-prop?); ensureType's isType
\ (et-is-type?); propagateExpectedType's test of an expected Prop after
\ instantiateMVars (ea-prop?); the induction hints' isProp and isType.
: sort-of ( level -- t ) lf-term-symbolic-sort 0= abort" sort" ;
: prop0 ( -- t ) 0 sort-of ;
: type1 ( -- t ) 0 lf-level-succ drop sort-of ;
: sort-u ( -- t level ) lf-level-mvar-new drop dup sort-of swap ;
T{ prop0 lf-sort? prop0 lf-prop? type1 lf-sort? type1 lf-prop? -> true true true false }T
T{ nat lf-sort? nat lf-prop? sort-u drop lf-prop? -> false false false }T
T{ lf-tag-sort 0 0 lf-term-add drop dup lf-sort? swap lf-prop? -> true true }T
T{ lf-tag-sort 1 0 lf-term-add drop dup lf-sort? swap lf-prop? -> true false }T
lf-meta-default-budget lf-meta-budget!
T{ nat et-is-type? prop0 et-is-type? 0 nlit et-is-type? -> true outcome-ok true outcome-ok
   false outcome-ok }T
\ ensureType's isDefEq with Sort ?u, now reached only by a type whose
\ type is no Sort after whnf: ?e : ?T is a type once ?T := Sort ?w (a
\ type such as Nat.zero : Nat is not: 130 above).
: typed-hole ( -- e T )
  sort-u drop mv-natural lf-mvar-new drop dup mv-natural lf-mvar-new drop swap ;
T{ typed-hole drop et-is-type? -> false outcome-ok }T
T{ typed-hole swap et-ensure-type nip swap lf-mvar-value swap lf-sort?
   -> outcome-ok true true }T
T{ prop0 ea-prop? type1 ea-prop? -> true outcome-ok false outcome-ok }T
T{ sort-u 0 lf-level-mvar-assign drop ea-prop? -> true outcome-ok }T
T{ prop0 mel-succ-sort? type1 mel-succ-sort? sort-u drop mel-succ-sort? -> false true false }T

\ ---- 1, 6. A postponed coercion (batch 11, item 1; TermElabM.lean:
\ 1308-1311, SyntheticMVars.lean:545-560 and 304-310). Against ?p, a
\ synthetic opaque metavariable isDefEq leaves alone, Eq.refl Nat.zero
\ meets a stuck search: a new metavariable ?c takes its place, pending.
\ Once ?p is Nat.zero = Nat.zero (as a later step would make it), the
\ resumption finds the types defeq at default transparency and assigns
\ ?c := Eq.refl Nat.zero; still open when nothing may wait, the mismatch
\ with its code, also for #check (ignoreStuckTC spares only instance
\ problems); with postponing (and partial) it stays.
variable cp  variable cc
: refl0 ( -- t ) zero refl-nat ;
: zz ( -- t ) zero zero eq-nat ;
: coe-pend ( code -- )
  lf-elab-reset prop0 mv-opaque lf-mvar-new drop cp !  ['] coe-stuck is lf-meta-synth
  refl0 cp @ rot lf-elab-ensure-as drop cc ! ;
T{ 222 coe-pend cc @ lf-mvar? cc @ refl0 = lf-elab-pending# cc @ ep-coe-entry? -> true false 1 true }T
T{ cp @ zz lf-mvar-assign lf-postpone-no lf-elab-synthesize lf-elab-pending#
   -> outcome-ok outcome-ok 0 }T
T{ cc @ lf-mvar-value drop refl0 same? -> true }T
T{ 222 coe-pend lf-postpone-no lf-elab-synthesize lf-elab-error drop lf-elab-pending#
   -> outcome-invalid 222 1 }T
T{ 221 coe-pend lf-postpone-check lf-elab-synthesize lf-elab-error drop -> outcome-invalid 221 }T
T{ 222 coe-pend lf-postpone-yes lf-elab-synthesize lf-elab-pending# lf-elab-error drop
   -> outcome-ok 1 0 }T
T{ lf-postpone-partial lf-elab-synthesize lf-elab-pending# -> outcome-ok 1 }T
\ ?c is synthetic opaque (TermElabM.lean:1309), which the kind check
\ pins. Once ?p is Nat.zero = Nat.zero, ?c and Eq.refl Nat.zero are
\ defeq by proof irrelevance and ?c is left unassigned; that line alone
\ would pass for a synthetic ?c too, which LeanForth's isDefEq leaves
\ unassigned while it is pending (re-check of batch 11, N1: whether Lean
\ does the same is an open comparison with pinned Lean, not this test's).
T{ 222 coe-pend cc @ lf-mvar-kind drop mv-opaque = -> true }T
T{ cp @ zz lf-mvar-assign cc @ refl0 lf-elab-defeq cc @ lf-mvar-value
   -> outcome-ok true outcome-ok false }T
\ Two left: the newest is reported (Lean's list order); with an older
\ instance problem left too (OfNat ?α 0, no default instance), the
\ coercion first, also for #check; that problem alone is 126, or none.
: coe-more ( code pos -- )
  lf-elab-at! prop0 mv-opaque lf-mvar-new drop refl0 swap rot lf-elab-ensure-as 2drop ;
: tc-more ( -- )
  level1 sort-of mv-natural lf-mvar-new drop 0 0 u! s" OfNat" 1 cst swap app 0 nlit app
  mv-synthetic lf-mvar-new drop lf-elab-pend drop ;
T{ 221 coe-pend 222 9 coe-more lf-postpone-no lf-elab-synthesize drop lf-elab-error -> 222 9 }T
\ The report is at the coercion's syntax, where it was made (withRef).
T{ lf-elab-reset 222 6 coe-more 77 lf-elab-at! lf-postpone-no lf-elab-synthesize drop
   lf-elab-error -> 222 6 }T
' no-defaults is lf-elab-default-instances
T{ lf-elab-reset tc-more 222 4 coe-more lf-postpone-no lf-elab-synthesize drop lf-elab-error
   -> 222 4 }T
T{ lf-elab-reset tc-more 221 4 coe-more lf-postpone-check lf-elab-synthesize drop
   lf-elab-error drop -> 221 }T
T{ lf-elab-reset tc-more lf-postpone-no lf-elab-synthesize drop lf-elab-error drop -> 126 }T
T{ lf-elab-reset tc-more lf-postpone-check lf-elab-synthesize lf-elab-pending# -> outcome-ok 1 }T
\ The coercion's own position, though an instance problem made later was
\ resumed last.
T{ lf-elab-reset 222 4 coe-more 7 lf-elab-at! tc-more lf-postpone-no lf-elab-synthesize drop
   lf-elab-error -> 222 4 }T
\ Across a tactic's saved state (lf-elab-pending-keep, -kept): postponed
\ in a branch that is undone (try, first), the window is as it was and
\ nothing is reported, the entry left in ep-coes harmless (a declaration
\ never makes a metavariable twice); kept, it stays pending and is reported.
T{ lf-elab-reset lf-elab-pending-keep 222 4 coe-more true lf-elab-pending-kept
   lf-postpone-no lf-elab-synthesize lf-elab-pending# ep-coes slab-count lf-elab-error drop
   -> outcome-ok outcome-ok outcome-ok 0 1 0 }T
T{ lf-elab-reset lf-elab-pending-keep 222 4 coe-more false lf-elab-pending-kept
   lf-postpone-no lf-elab-synthesize lf-elab-error -> outcome-ok outcome-ok outcome-invalid 222 4 }T
real-defaults
\ A fresh start forgets the coercions (a new declaration's metavariables
\ are numbered again).
T{ 222 coe-pend ep-coes slab-count lf-elab-reset ep-coes slab-count -> 1 0 }T
\ Default instances pass a coercion by (Lean's .typeClass case only): a
\ coercion's metavariable of type OfNat Nat 0 stays open, where the
\ data's default instance instOfNatNat (priority 100) fills an instance
\ problem of the same type.
: ofnat-nat ( -- t ) 0 0 u! s" OfNat" 1 cst nat app 0 nlit app ;
T{ lf-elab-reset ofnat-nat mv-opaque lf-mvar-new drop cc ! cc @ refl0 222 lf-elab-coe-pend
   100 0 ep-default-entry cc @ lf-mvar-value -> outcome-ok false outcome-ok false }T
T{ lf-elab-reset ofnat-nat mv-synthetic lf-mvar-new drop cc ! cc @ lf-elab-pend
   100 0 ep-default-entry cc @ lf-mvar-value nip -> outcome-ok true outcome-ok true }T
\ The resumption alone (coerce.fs's co-resume-in through the hook): a
\ term that is no live metavariable, refused; e holding ?c itself (the
\ occurs check), the search again, stuck: pending; a type that is not
\ defeq, the search's none: pending, found: 131 (expandCoe); Nat.lt
\ Nat.zero Nat.zero against Nat.zero < Nat.zero is defeq at default
\ transparency (instLTNat unfolds), which the resumption uses whatever
\ the caller's (Lean's withDefault), not at reducible (pinned Lean the
\ same: false withReducible, true at default).
: opaque-of ( type -- mvar ) mv-opaque lf-mvar-new drop ;
: resumed ( mvar e -- filled? outcome assigned? ) over >r lf-elab-coe-resume r> ep-assigned? ;
T{ lf-elab-reset zero refl0 lf-elab-coe-resume lf-elab-error drop -> false outcome-invalid 76 }T
T{ lf-elab-reset zz opaque-of dup resumed -> false outcome-ok false }T
' coe-none is lf-meta-synth
T{ lf-elab-reset zz opaque-of s" Bool.true" 0 cst resumed -> false outcome-ok false }T
' coe-found is lf-meta-synth
T{ lf-elab-reset zz opaque-of s" Bool.true" 0 cst resumed lf-elab-error drop
   -> false outcome-unsupported false 131 }T
real-synth
T{ lf-elab-reset zz opaque-of refl0 resumed -> true outcome-ok true }T
: resumed-red ( mvar e -- filled? outcome assigned? ) ['] resumed lf-tr-reducible lf-meta-at ;
: lt-zz ( -- t ) 0 0 u! s" LT.lt" 1 cst nat app s" instLTNat" 0 cst app zero app zero app ;
: nat-lt-hole ( -- e ) s" Nat.lt" 0 cst zero app zero app mv-natural lf-mvar-new drop ;
T{ lt-zz nat-lt-hole lf-infer drop ' lf-elab-defeq lf-tr-reducible lf-meta-at drop -> false }T
T{ lf-elab-reset lt-zz opaque-of nat-lt-hole resumed-red -> true outcome-ok true }T
\ In ?c's own local context (withContext, SyntheticMVars.lean:546): x :
\ Nat a new local, ?p and Eq.refl x made in its view and the coercion
\ postponed there; resumed outside it, the search runs again in ?c's view
\ (a stand-in search notes the view in force), and once ?p is x = x the
\ resumption assigns ?c := Eq.refl x.
variable cx  variable cv  variable xv
: coe-viewed ( type -- inst flag outcome ) lf-mctx-view cv ! coe-stuck ;
: x-view ( -- view ) nat s" x" lfa-intern lf-binder-default lf-local-decl-new swap cx ! dup xv ! ;
: x-pend ( -- ) prop0 opaque-of cp !  cx @ refl-nat cp @ 222 lf-elab-ensure-as drop cc ! ;
: coe-pend-x ( -- ) lf-elab-reset ['] x-pend x-view lf-with-view 0 cv ! ;
' coe-viewed is lf-meta-synth
T{ coe-pend-x cc @ ep-coe-entry? cc @ lf-mvar-view drop xv @ = lf-mctx-view xv @ =
   -> true true false }T
T{ lf-postpone-yes lf-elab-synthesize lf-elab-pending# cv @ xv @ = -> outcome-ok 1 true }T
T{ cp @ cx @ dup eq-nat lf-mvar-assign lf-postpone-no lf-elab-synthesize lf-elab-pending#
   -> outcome-ok outcome-ok 0 }T
T{ cc @ lf-mvar-value drop cx @ refl-nat same? -> true }T
real-synth
\ The hook before coerce.fs fills it: 131.
T{ lf-elab-reset zero zero ep-coe-unported lf-elab-error drop -> false outcome-unsupported 131 }T
\ Every refusal on the way (class 5): the postponement, then the
\ resumption assigning e and the one that searches again, with the term
\ store full at each request in turn (sharing off), each heap
\ allocation refused in turn (the slabs given back first) and each
\ slab of the entries with room for j units: full, or the answer, never
\ another one.
\ A refused postponement leaves no pending entry (class 6): a full run
\ with one counts as another answer.
: clean? ( n outcome -- n outcome ) dup outcome-full = if over if drop outcome-invalid then then ;
: postponed ( e -- n outcome )
  lf-elab-pending-reset cp @ 222 lf-elab-ensure-as nip lf-elab-pending# swap clean? ;
variable ct
: resumes ( e -- filled? outcome )
  lf-elab-pending-reset ct @ mv-opaque lf-mvar-new ok-then? 0= if nip false swap exit then
  swap lf-elab-coe-resume ;
: coe-slabs ( -- ) ep-coes sweep-slab-anew ep-pending sweep-slab-anew ;
' coe-stuck is lf-meta-synth
lf-elab-reset prop0 opaque-of cp !  zz ct !
T{ refl0 ' postponed room-sweep swept? refl0 ' resumes room-sweep swept? -> true true }T
T{ s" Bool.true" 0 cst ' resumes room-sweep swept? -> true }T
' coe-slabs sweep-slabs-xt !
T{ refl0 ' postponed heap-sweep swept? refl0 ' resumes heap-sweep swept? -> true true }T
T{ s" Bool.true" 0 cst ' resumes heap-sweep swept? -> true }T
' noop sweep-slabs-xt !
' ep-coes sweep-slab-xt !
T{ refl0 ' postponed slab-sweep swept? -> true }T
' ep-pending sweep-slab-xt !
T{ refl0 ' postponed slab-sweep swept? -> true }T
real-synth

\ ---- 2. Malformed and unknown: a variable no parameter gives; a name
\ the library lacks is the reader's (error 1, before elaboration); the
\ type of a term that is no live metavariable (mvars.fs).
T{ zero lf-mvar-type-instantiated -> -1 outcome-invalid }T
T{ lf-elab-reset 7 syn-k-var 0 syn-new drop swap syn-a! -1 lf-elab-term
   -> -1 outcome-invalid }T

\ ---- 1. Direct calls: a function whose type is a metavariable, with an
\ argument (tryPostponeIfMVar, 132); a free variable of a pi type (its
\ binder's kind unknown, 136).
: sort1 ( -- t ) level1 lf-term-symbolic-sort 0= abort" sort" ;
: fvar-of ( type -- fvar ) lf-lctx-local 0<> abort" fvar" ;
: app-visit ( -- term outcome ) 0 0 ['] lf-elab-app-call lf-elab-visit ;
: app-run ( f -- term outcome ) -1 lf-elab-app-new drop app-visit ;
: app-run1 ( f a -- term outcome )
  swap -1 lf-elab-app-new drop lf-elab-app-term+ drop app-visit ;
T{ lf-elab-reset sort1 mv-natural lf-mvar-new drop fvar-of zero app-run1 nip
   -> outcome-unsupported }T
T{ lf-elab-error drop -> 132 }T
T{ lf-elab-reset nat nat lf-term-pi drop fvar-of app-run nip lf-elab-error drop
   -> outcome-unsupported 136 }T

\ ---- 6. synthesizeInstMVarCore on an instance metavariable assigned
\ already: the search's instOfNatNat 0 compared with the value; equal,
\ filled; @OfNat.mk Nat 0 1, not defeq, is Lean's containsPendingMVar
\ case, not ported (139).
: of-nat0 ( -- t ) 0 0 u! s" OfNat" 1 cst nat app 0 nlit app ;
: inst-mvar ( -- mvar ) of-nat0 mv-synthetic lf-mvar-new drop ;
: inst0 ( -- t ) s" instOfNatNat" 0 cst 0 nlit app ;
: mk1 ( -- t ) 0 0 u! s" OfNat.mk" 1 cst nat app 0 nlit app 1 nlit app ;
T{ lf-elab-reset inst-mvar dup inst0 lf-mvar-assign swap lf-elab-synth-core
   -> outcome-ok true outcome-ok }T
T{ lf-elab-reset inst-mvar dup mk1 lf-mvar-assign swap lf-elab-synth-core
   lf-elab-error drop -> outcome-ok false outcome-unsupported 139 }T

\ ---- 6. A Lean error inside commitWhen is caught: with no Add instance,
\ instHAdd's attempt for HAdd ?a ?b ?c fails ([Add ?a]: failed to
\ synthesize, caught) and is rolled back; the numerals' default instance
\ then makes HAdd Nat Nat ?c, which the search answers.
' add-none is lf-meta-synth
T{ s" 0 0 + #check" nrun lf-author-code lf-elab-error -> outcome-ok 0 0 -1 }T
\ A failure that is no Lean error (malformed state, 76) is not caught
\ (review s1-elab M3): the run stops there.
' add-broken is lf-meta-synth
T{ s" 0 0 + #check" nfails -> 76 1 7 }T
real-synth
\ A rollback the context refuses (a mark it never gave) after a failed
\ attempt: false and the refusal, the caller's cells kept, and the
\ refusal recorded as 76 in place of the Lean error before it (review
\ s1-elab re-check H1), so an outer catch never forgets it.
T{ lf-elab-reset 125 lf-elab-fail drop 12345 -77 false outcome-invalid ep-when-failed
   lf-elab-error drop -> 12345 false outcome-invalid 76 }T
T{ outcome-invalid lf-elab-catch -> false }T
\ The first error keeps its term: a second error with a term after one
\ without leaves the first's code and no term (review s1-elab re-check 2 L1).
T{ lf-elab-reset 125 lf-elab-fail drop zero 129 lf-elab-fail-term drop
   lf-elab-error drop lf-elab-error-term -> 125 -1 }T
\ synthesizePending on a list of two instance problems (a default
\ instance's binders), the newest first as Lean prepends them: OfNat ?g 0
\ is stuck until HAdd Nat Nat ?g, answered, makes ?g Nat; a second pass
\ (synthesizeUsingInstances' loop) fills it, with no default instance.
: type0 ( -- t ) 0 lf-level-succ drop lf-term-symbolic-sort drop ;
: ofnat-of ( t -- t' ) 0 0 u! s" OfNat" 1 cst swap app 0 nlit app ;
: hadd-nat-nat ( g -- t ) >r 0 0 u! 0 1 u! 0 2 u! s" HAdd" 3 cst nat app nat app r> app ;
: inst-of ( type -- mvar ) mv-synthetic lf-mvar-new drop ;
: c-run ( first -- flag outcome ) 0 ep-frames-ready ['] ep-c-call frame-through drop ;
variable g  variable i1  variable i2  variable first-goal
T{ lf-elab-reset type0 mv-natural lf-mvar-new swap g ! -> outcome-ok }T
T{ g @ hadd-nat-nat inst-of i1 !  g @ ofnat-of inst-of i2 !  ep-goals slab-count first-goal !
   i1 @ ep-goals slab-push i2 @ ep-goals slab-push -> outcome-ok outcome-ok }T
' no-defaults is lf-elab-default-instances
true lf-elab-trace!
T{ first-goal @ c-run g @ lf-instantiate-mvars drop nat same? -> true outcome-ok true }T
\ Both filled: the one removed is the one tried (review s1-elab re-check H2).
T{ i1 @ lf-instantiate-mvars drop lf-mvar? i2 @ lf-instantiate-mvars drop lf-mvar? -> false false }T
\ The first problem tried is OfNat's, the newest.
T{ lf-elab-trace s" synth @OfNat ?m." search nip swap lf-elab-trace drop - -> true 0 }T
false lf-elab-trace!
real-defaults
\ A default instance that fails to unify is rolled back, and the next one
\ is tried.
' wrong-first is lf-elab-default-instances
true lf-elab-trace!
T{ s" theorem w1 0 0 = := by by-rfl end w1" nrun ty 0 num 0 num eq-nat same?
   -> outcome-ok true }T
: trace-has? ( c-addr u -- flag ) lf-elab-trace 2swap search nip nip ;
T{ s" instHAdd: rolled back" trace-has? s" instOfNatNat: ok" trace-has? -> true true }T
false lf-elab-trace!
real-defaults

\ ---- 6. The tactics' hook (Tactic.elabTerm) and withSynthesize's end:
\ postponing (Lean's mayPostpone) leaves 0's OfNat problem pending, its
\ type ?T open; }lf-elab-synth with postponing still runs the default
\ loop, then the pending list outside the bracket is back.
: zero-node ( -- node ) syn-k-num 0 syn-new drop 0 syn-a! ;
: open-type? ( term -- flag ) lf-infer drop lf-instantiate-mvars drop lf-mvar? ;
T{ lf-elab-reset zero-node -1 true lf-tac-elab swap open-type? lf-elab-pending#
   -> outcome-ok true 1 }T
T{ lf-elab-reset zero-node -1 false lf-tac-elab swap open-type? lf-elab-pending#
   -> outcome-ok false 0 }T
variable t1  variable t2  variable outer-saved
T{ lf-elab-reset zero-node -1 true lf-tac-elab swap t1 ! lf-elab-pending# -> outcome-ok 1 }T
T{ lf-elab-synth{ outer-saved ! lf-elab-pending# zero-node -1 true lf-tac-elab swap t2 !
   lf-elab-pending# -> 0 outcome-ok 1 }T
T{ outer-saved @ lf-postpone-yes }lf-elab-synth t2 @ open-type? t1 @ open-type? lf-elab-pending#
   -> outcome-ok false true 1 }T
\ A pass that fails part-way loses no pending entry (review N4 of
\ 2026-11-18): out of fuel while it resumes 0's OfNat problem, the window
\ still holds the problem, and the step's scratch is given back.
T{ lf-elab-reset zero-node -1 true lf-tac-elab nip lf-elab-pending# -> outcome-ok 1 }T
T{ 1 lf-meta-budget! lf-postpone-yes lf-elab-synthesize lf-elab-pending# ep-scratch slab-count
   -> outcome-exhausted 1 0 }T
\ lf-elab-with-synth puts the list back when its xt throws (review C2).
: pend-throw ( -- ) zero-node -1 true lf-tac-elab 2drop -77 throw ;
T{ lf-elab-reset lf-meta-budget-start zero-node -1 true lf-tac-elab nip
   ' pend-throw lf-postpone-no ' lf-elab-with-synth catch nip nip ep ep-base @ lf-elab-pending#
   -> outcome-ok -77 0 2 }T
\ hasHeterogeneousDefaultInstances' test of one default instance's type:
\ C a b c with b (a left leaf's side) or a (a right one's) headed by the
\ max type's constant: HAdd Nat Bool Bool has Nat on the left only.
: bool ( -- t ) s" Bool" 0 cst ;
: hetero ( -- t ) 0 0 u! 0 1 u! 0 2 u! s" HAdd" 3 cst nat app bool app bool app ;
T{ s" Nat" lfa-intern true hetero et-def-hit? s" Nat" lfa-intern false hetero et-def-hit?
   -> false true }T

\ ---- 6. trySynthesizeAppInstMVars's try ... catch (review s1-elab
\ re-check H2): OfNat.ofNat Nat.zero against Nat, its instance problem
\ tried at finalize; a search that answers none once (Lean's failed to
\ synthesize, caught there) leaves it to synthesizeAppInstMVars, whose
\ search fills it.
variable armed
: none-once ( type -- inst flag outcome )
  armed @ over s" OfNat" head-named? and if 0 armed ! drop -1 false outcome-ok
  else lf-synth-instance then ;
' none-once is lf-meta-synth  true armed !
T{ s" axiom p3 Nat.zero OfNat.ofNat Nat.succ Nat.zero Nat.succ = end p3" nrun armed @
   -> outcome-ok 0 }T
real-synth
\ A search answer isDefEq cannot assign (review s1-elab re-check L2):
\ Lean's 129, the instance on the next line (indentExpr), at #check and
\ in a tactic's term.
: wrong-found ( type -- inst flag outcome )
  dup s" OfNat" head-named? if drop zero true outcome-ok else lf-synth-instance then ;
: detail ( -- c-addr u ) 0 lfa-detail slab-at lfa-detail slab-count ;
' wrong-found is lf-meta-synth
T{ s" 0 #check" nfails detail s"   Nat.zero" compare -> 129 1 3 0 }T
T{ s" theorem w2 Nat := by 0 by-exact end w2" nfails detail s"   Nat.zero" compare
   -> 129 1 24 0 }T
real-synth
\ The term goes with its error: a later error shows none.
' coe-none is lf-meta-synth
T{ s" theorem m3 True True → := Bool.true end m3" nfails 2drop detail nip lfa-error lfa-err-cut @
   -> 131 0 0 }T
real-synth

\ ---- 1. Type annotations (Expr.lean:1716-1745; review s1-elab re-check
\ H2): optParam a b and autoParam a b, outParam a, each with that many
\ arguments only; consumeTypeAnnotations gives a, again while one is at
\ the top, and leaves one inside a term as it is.
: opt ( a b -- t ) >r >r level1 0 u! s" optParam" 1 cst r> app r> app ;
: auto ( a b -- t ) >r >r level1 0 u! s" autoParam" 1 cst r> app r> app ;
: outp ( a -- t ) >r level1 0 u! s" outParam" 1 cst r> app ;
: annot? ( t -- opt-auto? out? ) dup lf-meta-opt-auto? swap lf-meta-out-param? ;
: consumed ( t -- t' ) lf-meta-consume-annotations ;
T{ nat zero opt annot? nat zero auto annot? nat outp annot? -> true false true false false true }T
T{ nat zero opt consumed nat same? nat zero auto consumed nat same? nat outp consumed nat same?
   -> true true true }T
T{ nat outp zero opt outp consumed nat same? nat zero opt outp consumed nat same? -> true true }T
: opt1 ( -- t ) level1 0 u! s" optParam" 1 cst nat app ;
: out2 ( -- t ) nat outp nat app ;
: out0 ( -- t ) level1 0 u! s" outParam" 1 cst ;
T{ opt1 annot? out2 annot? out0 annot? nat annot? -> false false false false false false false false }T
T{ opt1 dup consumed = out2 dup consumed = nat dup consumed = -> true true true }T
T{ nat outp nat lf-term-pi drop dup consumed = -> true }T
\ cleanupAnnotations (Expr.lean:1754; plan 9.4.8z17 (a)): the metadata at
\ the top and those annotations taken off, again until neither changes
\ the term; one inside stays.
: md ( t -- t' ) lf-annot-match lf-annot ok? 0= abort" annot" ;
: cleaned ( t -- t' ) lf-meta-cleanup-annotations ;
T{ nat outp md cleaned nat same? nat md zero opt cleaned nat same? nat md outp cleaned nat same?
   -> true true true }T
T{ nat outp nat lf-term-pi drop dup cleaned = nat dup cleaned = -> true true }T
\ The body under every leading pi (lf-meta-forall-body): Nat → Nat →
\ Bool gives Bool, a body's annotation kept; no pi, the term itself.
: pi2 ( -- t ) nat nat bool lf-term-pi drop lf-term-pi drop ;
T{ pi2 lf-meta-forall-body bool same? nat dup lf-meta-forall-body = -> true true }T
T{ nat nat outp lf-term-pi drop lf-meta-forall-body nat outp same? -> true }T
\ lf-meta-forall-body# also counts the pis it passes (review
\ tactic-move-c4 B3): two, none, one.
T{ pi2 lf-meta-forall-body# swap bool same? nat dup lf-meta-forall-body# swap rot =
   -> 2 true 0 true }T
T{ nat nat outp lf-term-pi drop lf-meta-forall-body# swap nat outp same? -> 1 true }T
\ Binder kinds by index (lf-menv-kind@): HAdd.hAdd {α β γ} [self] (a b);
\ k = n, a negative k and a declaration with no binder give none.
: decl-of ( c-addr u -- d ) lfa-intern lf-menv-find ok? 0= abort" decl" ;
: hadd-d ( -- d ) s" HAdd.hAdd" decl-of ;
T{ hadd-d 0 lf-menv-kind@ hadd-d 3 lf-menv-kind@ hadd-d 5 lf-menv-kind@
   -> lf-binder-implicit true lf-binder-instance true lf-binder-default true }T
T{ hadd-d 6 lf-menv-kind@ hadd-d -1 lf-menv-kind@ s" Nat" decl-of 0 lf-menv-kind@
   -> false false false }T
\ The elaboration data's declaration and back (lf-menv-of-data, the run
\ mode: the library's own number, decoded); none outside the library.
T{ s" HAdd.hAdd" lfa-intern lf-menv-data-decl drop lf-menv-of-data swap hadd-d =
   -> outcome-ok true }T
T{ -1 lf-menv-of-data lf-libdec-count lf-menv-of-data -> -1 outcome-invalid -1 outcome-invalid }T


\ ---- 6. After every failure above, a fresh declaration elaborates as in
\ a fresh run; the stack is as it was.
T{ s" theorem z8 0 0 = := by by-rfl end z8" nrun ty 0 num 0 num eq-nat same?
   -> outcome-ok true }T

\ ---- 7. Refused elaboration data (MF2's rule, src/front/instances.fs;
\ MATHLIB_FRONT.md §3), set by hand: instAddNat refused with 115. Each
\ path that meets it records 115 with the record's constant as the
\ error's term (a Meta failure, a search's failure even with a code of
\ its own, the shipped default-instances word, the synthesis step,
\ which fails whatever it found, and an error read with none recorded);
\ no try ... catch forgets it; end NAME's last word stops the run.
: data-decl ( c-addr u -- d ) lfa-intern lf-menv-data-decl 0= abort" decl" ;
: refuse ( -- )
  lf-inst-classes drop lfa-e-inst-root it it-pass ! s" instAddNat" data-decl it it-blamed ! ;
: code@ ( -- code ) lf-elab-error drop ;
: termed? ( -- flag ) lf-elab-error-term 0< 0= ;
refuse
T{ lf-elab-error-reset lfa-e-elab-instance lf-elab-fail lf-elab-catch code@
   -> false lfa-e-elab-instance }T
T{ lf-elab-error-reset outcome-invalid lf-elab-meta code@ termed? -> outcome-invalid 115 true }T
T{ lf-elab-error-reset lfa-e-not-class sy sy-error ! outcome-invalid lf-elab-synth-failed
   code@ 0 sy sy-error ! -> outcome-invalid 115 }T
T{ real-defaults lf-elab-error-reset s" HAdd" data-decl lf-elab-default-instances nip nip code@
   -> outcome-invalid 115 }T
T{ lf-elab-error-reset lf-elab-pending-reset lf-postpone-no lf-elab-synthesize code@
   -> outcome-invalid 115 }T
T{ lf-elab-error-reset outcome-invalid lf-elab-code drop termed? -> 115 true }T
T{ ' lf-front-closing catch 0<> lf-inst-reset ' lf-front-closing catch -> true 0 }T
\ The hand-over itself runs it first: refused data stops it with 115
\ before the declaration is looked at.
T{ refuse 0 lfa-error lfa-err-code ! -1 -1 ' lf-front-hand-over catch nip nip 0<> lf-author-code
   -> true 115 }T
lf-inst-reset lf-elab-error-reset
T{ depth -> 0 }T
\ elabNumLit's @OfNat.ofNat.{u} T lit i (elab-term.fs's et-of-nat-value)
\ with room for one more term only, sharing off so that each node is new:
\ its constant is made, its application refused: full, never a term (plan
\ row TB1; with room, the term).
0 et-u !
s" Nat" lf-mk-const0 constant nat-c
nat-c 2 lf-nat-lit drop et-of-nat-type drop constant ofnat-2
: room1 ( -- limit ) lf-terms dup store-limit @ swap dup store-count @ 1+ swap store-limit! drop ;
: ofnat-full ( type i -- term outcome )
  lf-term-sharing? >r false lf-term-sharing! room1 >r et-of-nat-value
  r> lf-terms store-limit! drop r> lf-term-sharing! ;
T{ ofnat-2 nat-c ofnat-full ofnat-2 nat-c et-of-nat-value nip -> -1 outcome-full outcome-ok }T
\ hasCoe (front/coerce.fs's lf-coe-has) alone: a search that fails records
\ its own code (on the slice an instance it leaves out, 119); with no
\ room for the local x the failure is caught, full, never an answer (60);
\ found, with this slice's format-3 data, 131 (batch 13: expandCoe reads
\ format 4.4's tags); with no CoeT in the environment false with no search.
: room0 ( -- limit ) lf-terms dup store-limit @ swap dup store-count @ swap store-limit! drop ;
: coe-full ( from to -- flag outcome )
  lf-term-sharing? >r false lf-term-sharing! room0 >r lf-coe-has
  r> lf-terms store-limit! drop r> lf-term-sharing! ;
: coe-code ( flag outcome -- flag outcome code ) code@ lf-elab-error-reset ;
T{ lf-elab-error-reset bool nat lf-coe-has coe-code -> false outcome-unsupported 119 }T
T{ bool nat coe-full coe-code -> false outcome-full 60 }T
' coe-found is lf-meta-synth
T{ bool nat lf-coe-has coe-code -> false outcome-unsupported 131 }T
real-synth
\ useImplicitLambda's binder test (elab-term.fs's et-lambda?; simp batch
\ 7, task B; TermElabM.lean:1771-1780) on Nat -> Nat with its binder of
\ each kind, made with sharing off as in an authoring run: explicit or
\ strict implicit makes no lambda (ok); implicit or instance is Lean's
\ implicit lambda (133, not ported); a pi with no entry, or read while
\ the store shares nodes, gives no kind: 133 too; no pi, nothing asked.
: kind-pi ( kind -- pi )
  >r false lf-term-sharing! nat nat lf-term-pi 0= abort" pi"
  dup s" a" lfa-intern r> lf-pres-binder! ok? 0= abort" entry" ;
: lam? ( t -- outcome code ) lf-elab-error-reset et-lambda? lf-elab-error drop ;
T{ lf-binder-default kind-pi lam? lf-binder-strict kind-pi lam? -> outcome-ok 0 outcome-ok 0 }T
T{ lf-binder-implicit kind-pi lam? -> outcome-unsupported 133 }T
T{ lf-binder-instance kind-pi lam? -> outcome-unsupported 133 }T
T{ nat nat lf-term-pi drop lam? nat lam? -> outcome-unsupported 133 outcome-ok 0 }T
T{ lf-binder-default kind-pi true lf-term-sharing! lam? false lf-term-sharing!
   -> outcome-unsupported 133 }T
lf-elab-error-reset
\ elabAppArgs's binder kinds where no declaration gives one (elab-app.fs's
\ ea-kind-or, simp batch 7): an activation whose head is a local with no
\ written type (ea-head and ea-tstx -1) reads the pi node's own kind;
\ isNextOutParamOfLocalInstanceAndResult's binder test (ea-binder-out?)
\ and the resulting type's walk (ea-r-step) take an explicit one and
\ refuse (136) one read while the store shares nodes.
: ea-frame ( -- ) nat -1 lf-elab-app-new ok? 0= abort" frame" ;
: ea-frame-end ( -- ) 0 outcome-ok 0 ea-end 2drop 2drop ;
: shared ( pi -- pi ) true lf-term-sharing! ;
: out? ( pi -- flag outcome code )
  lf-elab-error-reset ea-frame 0 ea-binder-out? false lf-term-sharing! ea-frame-end
  lf-elab-error drop ;
T{ lf-binder-default kind-pi out? -> false outcome-ok 0 }T
T{ lf-binder-default kind-pi shared out? -> false outcome-unsupported 136 }T
: r-step ( pi -- more? outcome code )
  lf-elab-error-reset ea-frame ea ea-rt ! 0 ea ea-rk ! ea-r-step false lf-term-sharing!
  ea-frame-end lf-elab-error drop ;
T{ lf-binder-default kind-pi shared r-step -> false outcome-unsupported 136 }T
lf-elab-error-reset
\ ---- @ (Lean's @f, simp batch 8: reader.fs's lfn-w-at, elab-app.fs's
\ explicit; the same theorems against pinned Lean node for node in
\ tests/front/s1-now.lf, check_elab.py). Every binder takes a value: _
\ at an instance binder is synthesized (@HAdd.hAdd Nat Nat Nat _ 1 2),
\ an instance term is taken as it is, implicit binders take theirs
\ (@Eq.symm Nat a b h); no eliminator (@False.rec ..., 135 without @),
\ no implicit lambda (@id (∀ n, n = n) h against ∀ {n}, n = n: its
\ type's binder left at the end unfilled; 133 without @).
: code-of ( c-addr u -- code ) nfails 2drop ;
: sum-1-2 ( -- t ) 1 num 2 num hadd ;
T{ s" theorem a1 Nat Nat Nat _ 1 2 @ HAdd.hAdd 3 = := _ Eq.refl end a1" nrun -> outcome-ok }T
T{ ty sum-1-2 3 num eq-nat same? va sum-1-2 refl-nat same? -> true true }T
T{ s" theorem a2 Nat Nat Nat Nat instAddNat @ instHAdd 1 2 @ HAdd.hAdd 3 = := _ Eq.refl end a2"
   nrun -> outcome-ok }T
T{ ty sum-1-2 3 num eq-nat same? -> true }T
T{ s" theorem a3 Nat explicit: a Nat explicit: b a b = explicit: h b a = := Nat a b h @ Eq.symm end a3"
   nrun -> outcome-ok }T
\ A variable takes a value for its written type's implicit binder too
\ (Lean: theorem a8 (h : ∀ {n : Nat}, n = n) : 0 = 0 := @h 0); ?_ at an
\ instance binder is no hole (nextArgHole?): elaborated as written, a
\ synthetic hole left in the statement, where Lean stops with "don't
\ know how to synthesize placeholder" (not ported: 139).
T{ s" theorem a8 Nat implicit: n n n = forall explicit: h 0 0 = := 0 @ h end a8" nrun
   -> outcome-ok }T
T{ s" theorem a9 Nat Nat Nat ?_ 1 2 @ HAdd.hAdd 3 = := _ Eq.refl end a9" code-of -> 139 }T
\ No argument left under @: no optParam is filled (Lean: theorem a11 :
\ optParam Nat 0 → True := @id (optParam Nat 0 → True) (fun (n :
\ optParam Nat 0) => True.intro) is accepted; without @ Lean fills it
\ and refuses the type, here 134, not ported).
T{ s" theorem a11 Nat 0 optParam True -> := Nat 0 optParam True -> Nat 0 optParam explicit: n True.intro fun @ id end a11"
   nrun -> outcome-ok }T
T{ s" theorem a11 Nat 0 optParam True -> := Nat 0 optParam explicit: n True.intro fun id end a11"
   code-of -> 134 }T
\ The resulting type's walk under @ takes a value at each binder, so the
\ type is propagated at the first one (Lean: theorem a12 (h : ∀ {α :
\ Type} {a : α}, Nat → α = α) : Int = Int := @h _ 5 0, whose trace
\ Elab.app.propagateExpectedType propagates Int = Int at {a : ?α}): 5 is
\ elaborated as an Int, its instance problem never stuck on ?α.
: traced? ( c-addr u -- flag ) lf-elab-trace 2swap search nip nip ;
true lf-elab-trace!
T{ s" theorem a12 Type implicit: α α implicit: a Nat α α = -> forall forall explicit: h Int Int = := _ 5 0 @ h end a12"
   nrun s" synth @OfNat Int 5: found" traced? s" stuck" traced? -> outcome-ok true false }T
false lf-elab-trace!
T{ s" theorem a4 Nat explicit: n n n = forall explicit: h Nat implicit: n n n = forall := Nat explicit: n n n = forall ' h @ id end a4"
   nrun -> outcome-ok }T
T{ s" theorem a5 Nat explicit: n n n = forall explicit: h Nat implicit: n n n = forall := ' h id end a5"
   code-of -> 133 }T
T{ s" theorem a6 False explicit: h False := False explicit: x False fun h @ False.rec end a6"
   nrun -> outcome-ok }T
T{ s" theorem a7 False explicit: h False := False explicit: x False fun h False.rec end a7"
   code-of -> 135 }T
\ Malformed: @ with no name after it on its line (2), before ' (Lean's
\ @f applied to nothing: not supported yet, 527), before a syntax word or
\ a number (528). A conclusion headed by a definition (LE.le) is not
\ unfolded, with @ or without (owner, 2026-12-12): Nat.le_refl takes its
\ one binder (lfc-full, lfc-arity); stated with Nat.le, as this slice has
\ no LE Nat instance search can finish (119).
T{ s" theorem e1 0 0 = := @" code-of -> 2 }T
T{ s" theorem e2 0 0 = := @ ' Eq.refl end e2" code-of -> 527 }T
T{ s" theorem e3 0 0 = := @ _ end e3" code-of s" theorem e4 0 0 = := @ 5 end e4" code-of
   -> 528 528 }T
T{ s" theorem e5 0 0 = := @ @ Eq.refl end e5" code-of -> 528 }T
T{ s" theorem e6 0 0 Nat.le := 0 @ Nat.le_refl end e6" code-of -> 0 }T
T{ s" theorem e7 0 0 Nat.le := 0 Nat.le_refl end e7" code-of -> 0 }T
T{ depth -> 0 }T
\ With no CoeT in the environment (the init slice) hasCoe is false at
\ once, no problem asked (Extra.lean:233).
T{ lfc-library-close s" tests/author/init-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ 0 coes ! ' coe-found is lf-meta-synth bool nat lf-coe-has coes @ real-synth
   -> false outcome-ok 0 }T
cr .( elab.fs: all tests passed) cr
bye
