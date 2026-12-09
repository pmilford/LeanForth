\ Unit tests of simp only [f] of a definition (simp family slice 2, plan
\ row 9.4.8z19): simp/preprocess.fs's lf-simp-add-unfold-decl
\ (mkSimpEntryOfDeclToUnfold), simp/theorems.fs's toUnfold words and
\ lf-simp-with-prio, simp/main.fs's unfold? and simpMatch, simp/args.fs's
\ error 516, defeq.fs's isDefEqProjInst, over the equation slice and its
\ format-4.2 data, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: a structural recursion, a definition by cases (its matcher
\    reduced by simpMatch), its name erased (its equation rewrites), the
\    name and the equation erased (no progress, 500), given again after
\    -' (back), a reducible definition (toUnfold alone), a constructor and
\    a class's projection (nothing unfolds: 500), <- on a definition (516,
\    also of the text), a definition of the text (closed: its constant
\    keyed by its name), equations the export left out (99), a recursive
\    definition without smart unfolding (its equations alone);
\ 2. interfaces: each kind's entries (equation theorems, priorities
\    100 - i, toUnfold), spu-prio past 100 equations, the toUnfold flags
\    of a text declaration (add, erase, add again), unfold?'s partial
\    application check (#2042) and irreducible guard, lf-meta-unfold-at's
\    mode, isDefEqProjInst: false where no side is a class projection;
\ 3. stack effects: each T{ }T checks the depth;
\ 5. resources: every heap allocation of a run refused in turn: the
\    answer or full;
\ 6. state: the priority back after a throw; a refused run leaves the
\    next one working.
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
: elab-open ( c-addr u -- outcome outcome ) lfc-elab-file! lfc-elab-read lfc-rooms ;
T{ s" tests/front/eqns-slice.elab.ndjson" elab-open -> outcome-ok outcome-ok }T
lf-author-begin
: ran ( c-addr u c-addr' u' -- code ) tactic-ran lf-tac-forget ;
: made ( x outcome -- x ) ok? 0= abort" simp-unfold: not made" ;
: decl ( c-addr u -- d ) lfa-intern lf-menv-find made ;
: add-goal ( -- c-addr u )
  s" Nat explicit: n Nat explicit: m n m Nat.succ Nat.add n m Nat.add Nat.succ =" ;
: pred-goal ( -- c-addr u ) s" Nat explicit: n n Nat.succ Nat.pred n =" ;
: bne-beq ( -- c-addr u )
  s" Type implicit: α α BEq instance: i α explicit: a α explicit: b a b BEq.beq Bool.true =" ;
: bne-not ( -- c-addr u )
  s" Type implicit: α α BEq instance: i α explicit: a α explicit: b a b bne a b BEq.beq Bool.not =" ;
: dbl-def ( -- c-addr u ) s" def dbl Nat explicit: n Nat := n n Nat.add end dbl" ;

\ ---- A probe tactic: probe-xt run inside the proof, the goal kept.
variable probe-xt  ' noop probe-xt !
: probe ( i -- ) drop probe-xt @ execute ;
tac-shape-plain lf-tactic: by-probe constant tac-k-probe
' probe tac-k-probe lf-tactic-action!
create got 8 cells allot
: got! ( x i -- ) cells got + ! ;
: got@ ( i -- x ) cells got + @ ;
: probed ( xt -- code )
  probe-xt ! pred-goal s" by-probe by-simp-only[ ' Nat.pred ]" ran ['] noop probe-xt ! ;

\ ---- 1. Outcomes through LeanForth text.
T{ add-goal s" by-simp-only[ ' Nat.add ]" ran -> 0 }T
T{ pred-goal s" by-simp-only[ ' Nat.pred ]" ran -> 0 }T
T{ pred-goal s" by-simp-only[ ' Nat.pred -' Nat.pred ]" ran -> 0 }T
T{ add-goal s" by-simp-only[ ' Nat.add -' Nat.add -' Nat.add.eq_2 ]" ran -> 500 }T
T{ add-goal s" by-simp-only[ ' Nat.add -' Nat.add -' Nat.add.eq_2 ' Nat.add ]" ran -> 0 }T
\ GE.ge, reducible (ignoreEquations): toUnfold alone, unfolded.
T{ s" Nat explicit: n Nat explicit: m m n ≤ explicit: h n m ≥"
   s" by-simp-only[ ' GE.ge ] ' h by-exact" ran -> 0 }T
\ A constructor (no equations: toUnfold, unfoldDefinition? none): 500. A
\ class's projection function the set names, which reduceProjFn?
\ unfolds at instances transparency (Main.lean:91-104; i.1 a b here):
\ not supported yet, never no progress. Not named, it is left as it is:
\ bne a b unfolds to !(a == b), and rfl closes the goal.
T{ s" Nat explicit: n Nat explicit: m n Nat.succ m Nat.succ =" s" by-simp-only[ ' Nat.succ ]"
   ran -> 500 }T
T{ bne-beq s" by-simp-only[ ' BEq.beq ]" ran -> 99 }T
T{ bne-not s" by-simp-only[ ' bne ]" ran -> 0 }T
\ <- on a definition: 516, of the library and of the text; a definition
\ of the text: closed, its constant keyed by its name (discr-keys.fs's
\ foreign key; 93 before simp batch 2, task A).
T{ pred-goal s" by-simp-only[ ' Nat.pred <- ]" ran -> 516 }T
dbl-def tt-prelude 2!
T{ s" Nat explicit: n n n Nat.add ' dbl n $ =" s" by-simp-only[ ' dbl <- ]" ran -> 516 }T
T{ s" Nat explicit: n ' dbl n $ n n Nat.add =" s" by-simp-only[ ' dbl ]" ran -> 0 }T
0 0 tt-prelude 2!
\ Equations the export left out (Nat.mul): not supported yet, never none.
T{ s" Nat explicit: n n Nat.zero Nat.mul Nat.zero =" s" by-simp-only[ ' Nat.mul ]" ran -> 99 }T
\ Nat.pred's equations realized here split its match at this level in
\ Lean (Nat.pow.match_1's splitter: one move the data names, review
\ simp-family-2 re-check R1): the helper the second simp needs is made
\ (pinned Lean's cnt4._simp_1_4, tests/front/tactics/unfold/counter.lf).
: cnt-goal ( -- c-addr u )
  s" Nat explicit: n n Nat.succ Nat.pred n = explicit: h n Nat.succ Nat.zero = False =" ;
T{ cnt-goal s" by-simp-only[ ' Nat.pred ] at[ h ] by-simp-only[ ' Nat.succ_ne_zero ]" ran
   -> 0 }T
\ getEqnsFor? giving no equations (PEmpty.elim's some #[]): Lean's simp
\ then adds no entry, not ported: not supported yet, never its toUnfold.
T{ pred-goal s" by-simp-only[ ' PEmpty.elim ' Nat.pred ]" ran -> 99 }T
\ 6. After every refusal above, a run still works.
T{ pred-goal s" by-simp-only[ ' Nat.pred ]" ran -> 0 }T
\ dsimp's brackets (simp/args.fs's lf-dsimp-args, simp family slice 4):
\ Nat.add named goes to toUnfold alone (Lean's addDeclToUnfoldCore for
\ the dsimp kind), no equation theorem; simp's (lf-simp-args) gives its
\ two equations too (mkSimpEntryOfDeclToUnfold; to unfold as well, its
\ smart unfolding).
add-goal s" by-dsimp-only[ ' Nat.add ]" tactic-ran drop
: kinds ( xt -- n unfold? )
  lf-simp-set-new 1 swap execute lf-simp-thms# s" Nat.add" decl lf-simp-unfold? ;
T{ ' lf-dsimp-args kinds ' lf-simp-args kinds -> 0 true 2 true }T
\ lf-simp-rule (simp_rw's) is simp's kind after a dsimp's arguments.
: rule-after-dsimp ( -- n )
  ['] lf-dsimp-args kinds 2drop lf-simp-set-new 1 0 lf-simp-rule lf-simp-thms# ;
T{ rule-after-dsimp -> 2 }T
lf-tac-forget lf-simp-set-new
\ by-dsimp-only[ ] takes dsimp's kind: Nat.mul, whose equations the
\ export left out (simp's 99 above), is to unfold alone.
T{ s" Nat explicit: n n Nat.zero Nat.mul Nat.zero =" s" by-dsimp-only[ ' Nat.mul ]" ran -> 0 }T

\ ---- 2. mkSimpEntryOfDeclToUnfold's entries: the theorems, the first's
\ and the last's priority (-1: none), and whether d is to unfold.
: thm-prio ( i -- n ) dup 0 lf-simp-thms# within if lf-simp-thm-prio else drop -1 then ;
: entries ( d -- n p0 p1 unfold? )
  lf-simp-set-new dup lf-simp-add-unfold-decl lf-simp-unfold?
  lf-simp-thms# 0 thm-prio lf-simp-thms# 1- thm-prio 3 roll ;
: entries! ( c-addr u -- ) decl entries 3 got! 2 got! 1 got! 0 got! ;
: got4 ( -- n p0 p1 unfold? ) 0 got@ 1 got@ 2 got@ 3 got@ ;
: e-add ( -- ) s" Nat.add" entries! ;
: e-pred ( -- ) s" Nat.pred" entries! ;
: e-bne ( -- ) s" bne" entries! ;
: e-succ ( -- ) s" Nat.succ" entries! ;
: e-beq ( -- ) s" BEq.beq" entries! ;
: e-ge ( -- ) s" GE.ge" entries! ;
T{ ' e-add probed got4 -> 0 2 100 99 true }T
T{ ' e-pred probed got4 -> 0 2 100 99 true }T
T{ ' e-bne probed got4 -> 0 1 100 100 true }T
T{ ' e-succ probed got4 -> 0 0 -1 -1 true }T
T{ ' e-beq probed got4 -> 0 0 -1 -1 true }T
T{ ' e-ge probed got4 -> 0 0 -1 -1 true }T
\ reduceProjFn? (main.fs's sm-proj-fn): a class projection the set does
\ not name is none when its instance argument (numParams on: BEq.beq's
\ second) is no constructor application, refused (the probe's 93,
\ unsupported in a meta step) when it is one or a
\ raw literal (isConstructorApp: unfoldDefinitionAny? not ported), and
\ when the set names it (withReducibleAndInstances); a structure
\ projection's partial application none (its unfolding a lambda, no
\ projection to reduce), its application to a constructor the field
\ (reduceProjCont?); a definition none.
: z-lvl ( -- l ) lf-level-zero-node ;
: nat-c ( -- e ) s" Nat" lf-mk-const0 ;
: beq-at ( major -- e ) s" BEq.beq" z-lvl lf-mk-const1 nat-c lf-mk-app swap lf-mk-app ;
: proj-fn? ( e -- flag ) sm-proj-fn dup if nip then ;
: to-list ( -- e ) s" Array.toList" z-lvl lf-mk-const1 nat-c lf-mk-app ;
: nil-nat ( -- e ) s" List.nil" z-lvl lf-mk-const1 nat-c lf-mk-app ;
: arr ( -- e ) s" Array.mk" z-lvl lf-mk-const1 nat-c lf-mk-app nil-nat lf-mk-app ;
: p-none ( -- )
  lf-simp-set-new s" Nat.add" lf-mk-const0 beq-at proj-fn? 0 got!
  to-list proj-fn? 1 got!  s" Nat.add" lf-mk-const0 proj-fn? 2 got!
  to-list arr lf-mk-app sm-proj-fn 3 got! nil-nat lf-meta-eqv drop 4 got! ;
T{ ' p-none probed 0 got@ 1 got@ 2 got@ 3 got@ 4 got@ -> 0 false false false true true }T
: p-ctor ( -- ) s" Nat.zero" lf-mk-const0 beq-at proj-fn? drop ;
: p-lit ( -- ) 5 lf-nat-lit made beq-at proj-fn? drop ;
: p-named ( -- )
  lf-simp-set-new s" BEq.beq" decl lf-simp-add-unfold s" Nat.add" lf-mk-const0 beq-at
  proj-fn? drop ;
T{ ' p-ctor probed ' p-lit probed ' p-named probed -> 93 93 93 }T
\ Past 100 equations: 1 for each, 0 for the last.
T{ 3 0 spu-prio 3 2 spu-prio 100 99 spu-prio 101 0 spu-prio 101 100 spu-prio
   -> 100 98 1 1 0 }T
\ lf-simp-with-prio: its rules at n, the default back after, a throw too.
T{ 7 ' sth-prio-now lf-simp-with-prio sth-prio-now -> 7 lf-simp-default-prio }T
: prio-throw ( -- ) 55 throw ;
T{ 0 ' prio-throw ' lf-simp-with-prio catch nip nip sth-prio-now -> 55 lf-simp-default-prio }T
\ eqns.fs's moves (review simp-family-2 re-check R1): the counter moved
\ once for each of the data's moves not yet on the branch, the constants
\ that came with them on the branch, the counter kept. Each "moves" line
\ runs its calls in turn in one proof, E-call getEqnsFor? (lf-eqns-get),
\ U-call getUnfoldEqnFor? (lf-unfold-eqn-get), and gives the code and the
\ counter's move at each call, -1 once it is not known, over the data of
\ the elab-open line above it. tests/front/test_eqn_data.py reads these
\ lines and checks that tests/front/check_eqn_moves.py's model, which
\ make reference-eqn-moves compares with pinned Lean on all of Init each
\ night, gives the same moves (slice 3b).
: idx ( -- n ) aux aux-idx @ ;
: unsure? ( -- flag ) aux aux-unsure @ 0<> ;
: eqns-get ( c-addr u -- ) decl lf-eqns-get 2drop ;
: unfold-get ( c-addr u -- ) decl lf-unfold-eqn-get if drop then ;
: moved ( c-addr u xt -- n ) idx >r execute idx r> - unsure? if drop -1 then ;
begin-structure /call  2 cells +field call-name  field: call-xt  end-structure
create calls 4 /call * allot  variable #calls
: call+ ( c-addr u xt -- ) calls #calls @ /call * + tuck call-xt ! call-name 2!  1 #calls +! ;
: E-call ( c-addr u -- ) ['] eqns-get call+ ;
: U-call ( c-addr u -- ) ['] unfold-get call+ ;
: call-moved ( i -- n ) /call * calls + dup call-name 2@ rot call-xt @ moved ;
: p-calls ( -- ) #calls @ 0 ?do i call-moved i got! loop ;
: moves ( -- code n1 .. nk ) ['] p-calls probed  #calls @ 0 ?do i got@ loop  0 #calls ! ;
\ Nat.pred: Nat.pow.match_1's splitter, eq_1, eq_2 (3), again nothing;
\ Nat.pow's eq_def (1) brings that splitter, so Nat.pred's equations then
\ move 2 (pinned Lean's brought._simp_1_4, counter.lf); Nat.pow's
\ equations (3) bring it too; bne's equation is the library's (0). The
\ counter stays known.
T{ s" Nat.pred" E-call s" Nat.pred" E-call s" bne" E-call moves -> 0 3 0 0 }T
T{ s" Nat.pow" U-call s" Nat.pred" E-call moves -> 0 1 2 }T
T{ s" Nat.pow" E-call s" Nat.pred" E-call moves -> 0 3 2 }T
\ List.merge: eq_def, its matcher's splitter (mkEqns' split: its eq_def
\ realized with no split), eq_1, eq_2, eq_3; unfold first: 1, then 4.
T{ s" List.merge" E-call s" List.merge" U-call moves -> 0 5 0 }T
T{ s" List.merge" U-call s" List.merge" E-call moves -> 0 1 4 }T
\ lf-with-simp-neutral: neutral inside, nested too; the default after,
\ a throw too.
: neutral? ( -- flag ) mcfg mcfg-neutral @ 0<> ;
: neutral2 ( -- flag flag ) ['] neutral? lf-with-simp-neutral neutral? ;
T{ ' neutral2 lf-with-simp-neutral neutral? -> true true false }T
\ Inside, a context's configuration is Simp.neutralConfig's (review
\ simp-family-2 M4): iota, beta and zeta off, projections off
\ (MetaTypes.lean:427-440); outside, as given.
lf-meta-no-iota lf-meta-no-beta or lf-meta-no-zeta or constant neutral-bits
: n-ctx ( -- flags kind ) 0 lf-proj-delta mcfg-ctx ;
T{ ' n-ctx lf-with-simp-neutral n-ctx -> neutral-bits lf-proj-no 0 lf-proj-delta }T
T{ ' prio-throw ' lf-with-simp-neutral catch nip neutral? -> 55 false }T
\ toUnfold of a declaration of the text: added, erased, added again.
: t-flags ( -- )
  lf-simp-set-new s" dbl" decl dup lf-simp-unfold? 0 got!
  dup lf-simp-add-unfold dup lf-simp-unfold? 1 got!
  dup false lf-simp-decl-origin lf-simp-erase dup lf-simp-unfold? 2 got!
  dup lf-simp-add-unfold lf-simp-unfold? 3 got! ;
dbl-def tt-prelude 2!
T{ ' t-flags probed got4 -> 0 false true false true }T
\ A definition of the text: its dbl.eq_1 realized in the theorem moves the
\ counter once (eqs-realized), a second use not at all.
: p-text ( -- )
  s" dbl" ['] eqns-get moved 0 got!  s" dbl" ['] eqns-get moved 1 got! ;
T{ ' p-text probed 0 got@ 1 got@ -> 0 1 0 }T
0 0 tt-prelude 2!
\ unfold?'s #2042 check: bne (no smart unfolding) unapplied is not
\ unfolded, applied to its four arguments it is; Nat.add (smart
\ unfolding) skips the check. An irreducible definition (Nat.div) is not
\ unfolded (unfoldDefinitionAny?): the term back as it was.
: bne-at ( -- e ) s" bne" 0 lf-mk-const1 ;
T{ bne-at s" bne" decl sm-arity-ok? s" Nat.add" lf-mk-const0 s" Nat.add" decl sm-arity-ok?
   -> false true }T
T{ bne-at dup s" bne" decl sm-unfold-decl = -> true }T
T{ s" bne" decl sm-irreducible? s" Nat.div" decl sm-irreducible? -> false true }T
: div00 ( -- e ) s" Nat.div" lf-mk-const0 s" Nat.zero" lf-mk-const0 dup 2 lf-mk-app-n ;
T{ div00 dup s" Nat.div" decl sm-unfold-decl = -> true }T
\ lf-meta-unfold-at (unfoldDefinition?'s ignoreTransparency, review
\ simp-family-2 M2: the mode on the stack, no register): the head's
\ unfoldability at the mode given, at the configured one by lf-meta-unfold,
\ before and after. So Nat.pred Nat.zero (implicit_reducible), and
\ Nat.pred alone, unfold at reducible transparency with lf-tr-all only.
: pz ( -- e ) s" Nat.pred" lf-mk-const0 s" Nat.zero" lf-mk-const0 lf-mk-app ;
: pr ( -- e ) s" Nat.pred" lf-mk-const0 ;
: unf-at? ( e mode -- flag ) lf-meta-unfold-at lf-must nip ;
: unf? ( e -- flag ) lf-meta-unfold lf-must nip ;
: any-heads ( -- flag flag flag flag flag flag )
  pz unf? pz lf-tr-all unf-at? pz unf? pr unf? pr lf-tr-all unf-at? pr unf? ;
T{ ' any-heads lf-tr-reducible lf-meta-at -> false true false false true false }T
T{ -1 lf-tr-all lf-meta-unfold-at -> -1 false outcome-invalid }T
: pz-unfolded ( -- e' ) pz s" Nat.pred" decl sm-unfold-decl ;
T{ ' pz-unfolded lf-tr-reducible lf-meta-at pz lf-meta-eqv lf-must -> false }T
\ isDefEqProjInst: no side's head a class projection, so dbl n =?= n + n
\ at implicit transparency answers false (Lean's strict check of
\ dbl.eq_1), not unsupported.
: p-strict ( -- )
  lf-tac-main lf-goal-type lf-instantiate! dup lf-term-first@ lf-term-second@
  swap lf-term-second@ ['] lf-meta-defeq lf-tr-implicit lf-meta-at 1 got! 0 got! ;
' p-strict probe-xt !
dbl-def tt-prelude 2!
T{ s" Nat explicit: n ' dbl n $ n n Nat.add =" s" by-probe ' dbl by-unfold by-rfl" ran
   0 got@ 1 got@ -> 0 false outcome-ok }T
0 0 tt-prelude 2!
\ A class projection on either side (review simp-family-2 M4): n + m
\ =?= Nat.add n m at instances transparency, in both orders, reaches
\ isDefEqProjInst (WHNF.lean's unfoldProjInst? of HAdd.hAdd on the side
\ that has it), not ported: unsupported both ways, never false.
: inst-defeq ( t s -- flag outcome ) ['] lf-meta-defeq lf-tr-instances lf-meta-at ;
: p-inst ( -- )
  lf-tac-main lf-goal-type lf-instantiate! dup lf-term-first@ lf-term-second@
  swap lf-term-second@ 2dup inst-defeq 1 got! 0 got! swap inst-defeq 3 got! 2 got! ;
' p-inst probe-xt !
T{ s" Nat explicit: n Nat explicit: m n m + n m Nat.add =" s" by-probe by-rfl" ran
   0 got@ 1 got@ 2 got@ 3 got@
   -> 0 false outcome-unsupported false outcome-unsupported }T
' noop probe-xt !

\ ---- eqns.fs and aux-lemma.fs's realizeConst. A matcher and a
\ constructor have no equation theorems (shouldGenerateEqnThms). A
\ definition of the text: dbl.eq_1 made once, its tag (the strict check:
\ false) kept and read back by lf-defeq-tag?; asked again in the same
\ theorem, the file's declaration answers.
: eqns# ( c-addr u -- n ) decl lf-eqns-get nip ;
T{ s" Nat.pow.match_1" eqns# s" Nat.succ" eqns# -> 0 0 }T
: eq1 ( -- d ) s" dbl" decl lf-eqns-get drop @ ;
: p-realize ( -- ) eq1 0 got! eq1 1 got! 0 got@ lf-defeq-tag? 2 got! ;
dbl-def tt-prelude 2!
T{ ' p-realize probed 0 got@ 1 got@ = 2 got@ -> 0 true false }T
0 0 tt-prelude 2!
\ Meta.unfold's refusal of a let anywhere in e (letToHave, not ported).
\ foldRawNatLit, reduceStep's last step and the neutral configuration's
\ only one: a raw literal made OfNat.ofNat Nat 5 (instOfNatNat 5), kept
\ raw when the set unfolds OfNat.ofNat (#788).
: refused1 ( x xt -- outcome ) catch ?dup if nip lf-meta-outcome else drop outcome-ok then ;
: refused2 ( x y xt -- outcome )
  catch ?dup if nip nip lf-meta-outcome else 2drop outcome-ok then ;
: zero-c ( -- e ) s" Nat.zero" lf-mk-const0 ;
T{ zero-c zero-c lf-tag-let lf-term-binary drop 0 ' lf-simp-unfold refused2
   -> outcome-unsupported }T
T{ lf-simp-set-new 5 lf-nat-lit made sm-fold-lit sm-of-nat? -> true }T
T{ s" OfNat.ofNat" decl lf-simp-add-unfold 5 lf-nat-lit made sm-fold-lit sm-raw? -> true }T
T{ lf-simp-set-new 5 lf-nat-lit made sm-reduce sm-of-nat? -> true }T
\ The generator of a text definition's eq_1 (review simp-family-2 M3; its
\ end-to-end caller, simp [f] of a text definition, waits for text
\ constants in the index keys, plan 9.4.8z19 slice 3): eqs-whole?, where
\ mkEqnTypes keeps the goal whole, is false for a let or an annotation at
\ the body's top (expandRHS?) or a matcher's constant anywhere in it
\ (splitMatch?), which the generator refuses; a definition whose type is
\ a proposition has no equations (shouldGenerateEqnThms).
: m1-c ( -- e ) s" Nat.pow.match_1" 0 lf-mk-const1 ;
: ann-c ( -- e ) zero-c lf-annot-match lf-annot lf-must ;
T{ zero-c eqs-whole? zero-c zero-c lf-tag-let lf-term-binary drop eqs-whole? ann-c eqs-whole?
   -> true false false }T
T{ s" Nat.succ" lf-mk-const0 m1-c lf-mk-app eqs-whole? -> false }T
: p-tp ( -- ) s" tp" eqns# 0 got! ;
: tp-def ( -- c-addr u ) s" def tp True := True.intro end tp" ;
tp-def tt-prelude 2!
T{ ' p-tp probed 0 got@ -> 0 0 }T
0 0 tt-prelude 2!
\ reduceMatcher? of no term: invalid.
T{ -1 lf-reduce-matcher -> -1 false outcome-invalid }T
\ A binder in a dependent argument is scanned in unfold's walk (the
\ type Nat -> Nat of the Eq of two functions), and the walk goes on
\ under the lambdas after it, as Lean's (Core.transform visits a
\ binder's body): Nat.add unfolds there and by-rfl closes the goal. (It
\ answered 93 while the equation slice lacked a declaration the check
\ reads; the slice since 2026-12-04, with List.merge's closure, has it.)
T{ s" Nat explicit: n Nat explicit: x x n Nat.add fun Nat explicit: x x n Nat.add fun ="
   s" ' Nat.add by-unfold by-rfl" ran -> 0 }T

\ ---- 1. A recursive definition without smart unfolding (Nat.add with
\ its smart-unfolding record dropped, tests/front/test_eqn_data.py): its
\ equations, not its name (unfoldEvenWithEqns false); eq_2 rewrites.
T{ s" tests/front/eqn-data/no-sunfold-add.elab.ndjson" elab-open -> outcome-ok outcome-ok }T
T{ ' e-add probed got4 -> 0 2 100 99 false }T
T{ add-goal s" by-simp-only[ ' Nat.add ]" ran -> 0 }T
\ An equation erased, then the definition named again: the equation is
\ back (addSimpTheorem takes its origin out of the erased set), so eq_2
\ rewrites; without the name again, no progress (review simp-family-2 M4).
T{ add-goal s" by-simp-only[ ' Nat.add -' Nat.add.eq_2 ]" ran -> 500 }T
T{ add-goal s" by-simp-only[ ' Nat.add -' Nat.add.eq_2 ' Nat.add ]" ran -> 0 }T
\ Data without moves (written before 2026-12-04, test_eqn_data.py's
\ no-moves): an on-demand realization leaves the counter not known, so
\ the helper the second simp needs is not supported yet; equations the
\ library holds (bne) leave it known; the next theorem's is known again.
T{ s" tests/front/eqn-data/no-moves.elab.ndjson" elab-open -> outcome-ok outcome-ok }T
T{ s" bne" E-call s" Nat.pred" E-call moves -> 0 0 -1 }T
T{ s" Nat.add" U-call moves -> 0 -1 }T
T{ cnt-goal s" by-simp-only[ ' Nat.pred ] at[ h ] by-simp-only[ ' Nat.succ_ne_zero ]" ran
   -> 99 }T
T{ cnt-goal s" by-simp-only[ ' Nat.succ_ne_zero ]" ran -> 0 }T
\ Each call's own flag (re-check R3): Nat.add's eq_def held by the library
\ (held-def-add), its equations on demand: unfold leaves the counter
\ known, simp [Nat.add] does not.
T{ s" tests/front/eqn-data/held-def-add.elab.ndjson" elab-open -> outcome-ok outcome-ok }T
T{ s" Nat.add" U-call s" Nat.add" E-call moves -> 0 0 -1 }T
T{ s" tests/front/eqns-slice.elab.ndjson" elab-open -> outcome-ok outcome-ok }T

\ ---- 5. Every heap allocation of a run refused in turn: the answer or full.
: su-anew ( -- )
  sm-acts sweep-slab-anew sm-xs sweep-slab-anew sr-frames sweep-slab-anew
  sr-xs sweep-slab-anew aux-branch sweep-slab-anew aux-tags sweep-slab-anew
  sg-frames sweep-slab-anew eqs-out sweep-slab-anew simp-thms sweep-slab-anew ;
' su-anew sweep-slabs-xt !
: p-pred ( x -- code outcome ) drop pred-goal s" by-simp-only[ ' Nat.pred ]" text-full ;
T{ 0 ' p-pred heap-sweep swept? -> true }T   lf-tac-forget
' noop sweep-slabs-xt !
.( simp-unfold test.fs: all tests passed) cr
bye
