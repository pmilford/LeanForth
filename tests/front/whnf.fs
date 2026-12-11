\ Unit tests of the front end's whnfCore and getStuckMVar? (plan FE1c;
\ src/front/whnf.fs) over the Init slice, with the variables of
\ tests/front/whnf-cases.fs: every step (beta, zeta, metavariable and let
\ variable heads, iota) with its result; every outcome -- ok, unsupported
\ (definition, projection, quotient and K-like heads, literal and
\ non-inert major premises), invalid (no term, a loose bound variable, a
\ malformed let), exhausted (the fuel), full (a refused allocation) --
\ and that a failed call leaves nothing that changes the next one; S2's
\ steps (matchers, casesOn, the smart path, class fields, getStuckMVar?)
\ each swept with every heap allocation and every term refused in turn,
\ and the guards against data no export gives (S2's coverage debt); the
\ decoder's smart-unfolding node kinds and levels no body of the slice
\ has, and the tier's binder kinds (lib-decode.fs). Every T{ }T checks the data stack's depth. tests/front/check_whnf.py
\ compares the results with pinned Lean's.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ./whnf-cases.fs

\ Terms equal node for node (test only: recursion on the host stack).
: leaf= ( t1 t2 -- flag )
  over lf-lit-leaf? if lf-lit-same? exit then
  over lf-term-first@ over lf-term-first@ = >r lf-term-second@ swap lf-term-second@ = r> and ;
: same? ( t1 t2 -- flag )
  2dup = if 2drop true exit then
  over lf-term-tag@ over lf-term-tag@ <> if 2drop false exit then
  over lf-term-tag@ lf-term-binary-tag? 0= if leaf= exit then
  over lf-term-first@ over lf-term-first@ recurse 0= if 2drop false exit then
  lf-term-second@ swap lf-term-second@ recurse ;
: whnf= ( term expected -- flag outcome ) >r lf-whnf-core r> swap >r same? r> ;
: same-out ( a b outcome -- flag outcome ) >r same? r> ;
: tag-out ( t outcome -- tag outcome ) >r lf-term-tag@ r> ;
: recm ( major -- t ) >r rec fm app fz app fs app r> app ;
\ Whether a call gave its term back: ( e e' outcome ) and ( e e' flag outcome ).
: same-term? ( e e' outcome -- flag outcome ) >r = r> ;
: kept? ( e e' flag outcome -- flag flag outcome ) >r >r = r> r> ;

\ ---- Full: the first call's first allocation (its spine's slab)
\ refused; the same call again works.
T{ 1 heap-refusals ! fk succ swap app recm lf-whnf-core heap-refusals @ -> -1 outcome-full 0 }T
T{ fk succ swap app recm lf-whnf-core nip -> outcome-ok }T

\ ---- Iota: Nat.rec on Nat.succ k and Nat.zero, extra arguments, stuck.
T{ fk succ swap app recm  fs fk app fk recm app whnf= -> true outcome-ok }T
T{ zero recm fz whnf= -> true outcome-ok }T
T{ zero recm fx app  fz fx app whnf= -> true outcome-ok }T
T{ fk recm dup whnf= -> true outcome-ok }T
T{ rec fm app fz app fs app dup whnf= -> true outcome-ok }T
T{ ?n recm dup whnf= -> true outcome-ok }T
\ Beta, zeta, heads.
T{ nat 0 bv lam fk app fk whnf= -> true outcome-ok }T
T{ nat fk fs 0 bv app let fs fk app whnf= -> true outcome-ok }T
T{ ?f fk app fs fk app whnf= ?h fk app dup whnf= -> true outcome-ok true outcome-ok }T
T{ fg fk app fs fk app whnf= fg sfun whnf= -> true outcome-ok true outcome-ok }T
T{ succ fk app dup whnf= -> true outcome-ok }T
\ A have (Lean's ldecl with nondep := true; plan FE1g-1): its value is
\ hidden, so whnf leaves the variable and its application as they are
\ (Lean's whnfEasyCases unfolds only a let with nondep := false).
nat sfun lf-lctx-have made constant fh
T{ fh lf-fvar-let? fh lf-fvar-nondep? fg lf-fvar-let? fg lf-fvar-nondep? -> false true true false }T
T{ fh lf-fvar-value fg lf-fvar-value fk lf-fvar-value fk lf-fvar-nondep? -> sfun sfun -1 false }T
T{ nat zero lf-lctx-have made lf-fvar-value -> zero }T
T{ fh dup whnf= fh fk app dup whnf= -> true outcome-ok true outcome-ok }T

\ ---- Frames: the major premise and a projection's structure are
\ reduced first (a let, a beta step, an assigned metavariable, an inner
\ recursor), then the step resumes.
: pair ( a b -- t ) >r >r l0 l0 2 s" Prod.mk" cn nat app nat app r> app r> app ;
T{ fa fb pair 0 proj fa whnf= fa fb pair 1 proj fb whnf= -> true outcome-ok true outcome-ok }T
T{ fp 0 proj dup whnf= fa fb pair 2 proj dup whnf= -> true outcome-ok true outcome-ok }T
T{ sfun fb pair 0 proj fk app fs fk app whnf= -> true outcome-ok }T
T{ nat fk succ 0 bv app let recm  fs fk app fk recm app whnf= -> true outcome-ok }T
T{ nat 0 bv lam fk app recm dup whnf= -> true outcome-ok }T
T{ rec fm app fz succ swap app app fs app zero app recm  fs fz app fz recm app whnf=
   -> true outcome-ok }T
T{ fk succ swap app 0 proj fk whnf= -> true outcome-ok }T
\ The structure or major premise is reduced by whnf (S2 merge A): what it
\ cannot decide is unsupported (reduceNat? of Nat.add (a, b)); a
\ definition it leaves (Nat.add alone has a `_sunfold`, so it stays)
\ leaves the projection or the recursor as they are.
T{ 0 s" Nat.add" cn fa fb pair app 0 proj lf-whnf-core -> -1 outcome-unsupported }T
T{ 0 s" Nat.add" cn 0 proj dup whnf= -> true outcome-ok }T
T{ 0 s" Nat.add" cn recm dup whnf= -> true outcome-ok }T

\ ---- A definition that the data says is no matcher and no auxiliary
\ recursor stays, as Lean's whnfCore leaves it (S1 merge B: whnfCore asks
\ the facts; without them it is unsupported, below).
T{ 0 s" Nat.add" cn fk app fk app dup whnf= -> true outcome-ok }T
\ ---- Unsupported: a quotient's lift, a K-like recursor, a structure's
\ eta, a Nat.succ that whnf may fold.
: quot ( -- t ) lv1 lv1 2 s" Quot.lift" cn nat app fx app nat app fs app fb app ;
T{ quot lv1 1 s" Quot.mk" cn nat app fx app fa app app lf-whnf-core
   -> -1 outcome-unsupported }T
T{ lv1 lv1 2 s" Eq.rec" cn nat app fa app fm app fx app fa app fk app lf-whnf-core
   -> -1 outcome-unsupported }T
: prod-rec ( -- t ) lv1 l0 l0 3 s" Prod.rec" cn nat app nat app fm app fs app ;
T{ prod-rec fp app lf-whnf-core -> -1 outcome-unsupported }T
\ cleanupNatOffsetMajor (S2 merge B): Nat.succ (Nat.succ k) is the offset
\ (k, 2), the major premise Nat.succ (k + 1).
: k+1 ( -- t ) fk 1 lf-meta-mk-offset drop ;
T{ fk succ swap app succ swap app recm fs k+1 app k+1 recm app whnf= -> true outcome-ok }T

\ ---- Invalid: no term, a loose bound variable, a malformed let.
T{ -1 lf-whnf-core 0 bv lf-whnf-core -> -1 outcome-invalid -1 outcome-invalid }T
T{ fk fs 0 lf-let-make must lf-whnf-core -> -1 outcome-invalid }T
T{ 0 bv fk app lf-whnf-core -> -1 outcome-invalid }T

\ ---- Fuel: each step spends one; none left is exhausted.
: twice ( -- t ) nat 0 bv lam  nat 0 bv lam fk app app ;
T{ 2 lf-whnf-fuel! twice lf-whnf-core -> -1 outcome-exhausted }T
T{ 3 lf-whnf-fuel! twice fk whnf= -> true outcome-ok }T
T{ 0 lf-whnf-fuel! twice fk whnf= -> true outcome-ok }T

\ ---- getStuckMVar?.
T{ ?n lf-whnf-stuck -> ?n true outcome-ok }T
T{ ?n recm lf-whnf-stuck ?h fk app lf-whnf-stuck -> ?n true outcome-ok ?h true outcome-ok }T
T{ fk recm lf-whnf-stuck fs fk app lf-whnf-stuck -> false outcome-ok false outcome-ok }T
T{ ?n succ swap app recm lf-whnf-stuck -> false outcome-ok }T
T{ 0 s" Nat.add" cn fk app fk app lf-whnf-stuck -> false outcome-ok }T
\ With a metavariable, a definition that is no projection function has no
\ stuck one (getProjectionFnInfo? none; branch s2-tactics).
T{ 0 s" Nat.add" cn ?n app fk app lf-whnf-stuck -> false outcome-ok }T
\ A term without metavariables has none stuck (branch s2-rest: Lean's
\ whnf of a projection's structure fp is fp, a free variable: none).
T{ ?f lf-whnf-stuck fp s" Prod" menv-name 0 lf-proj-of made lf-whnf-stuck
   -> false outcome-unsupported false outcome-ok }T
T{ -1 lf-whnf-stuck fk lf-whnf-stuck -> false outcome-invalid false outcome-ok }T
\ A class's projection function (Add.add, getProjectionFnInfo? fromClass;
\ WHNF.lean:345-370): stuck on a plain metavariable instance; with the
\ instance known, on the first explicit argument that is a plain
\ metavariable (issue 1408), a parameter's too (OfNat.ofNat's n), none
\ when only an implicit one holds one; an explicit argument holding one
\ under a head Lean answers none for (a constructor, a local) is passed,
\ under another (a recursor, a class projection, S.toP, a projection) or
\ one past the type's binders unsupported (not ported); a
\ projection function of no class (Array.toList) none; a definition
\ named S.toP (an auxiliary parent projection, not in the data)
\ unsupported.
: add-of ( alpha inst a b -- t ) >r >r >r >r l0 1 s" Add.add" cn r> app r> app r> app r> app ;
0 s" instAddNat" cn constant inst-add
: ofnat-of ( n inst -- t ) >r >r l0 1 s" OfNat.ofNat" cn nat app r> app r> app ;
T{ nat ?q fk fk add-of lf-whnf-stuck -> ?q true outcome-ok }T
T{ nat inst-add fk ?n add-of lf-whnf-stuck -> ?n true outcome-ok }T
T{ nat inst-add ?n ?h add-of lf-whnf-stuck -> ?n true outcome-ok }T
T{ ?n inst-add fk fk add-of lf-whnf-stuck -> false outcome-ok }T
T{ nat inst-add succ ?n app ?h add-of lf-whnf-stuck -> ?h true outcome-ok }T
T{ nat inst-add succ ?n app fk add-of lf-whnf-stuck -> false outcome-ok }T
T{ nat inst-add ?n recm fk add-of lf-whnf-stuck -> false outcome-unsupported }T
T{ nat inst-add nat inst-add ?n fk add-of fk add-of lf-whnf-stuck -> false outcome-unsupported }T
\ An explicit argument whose head is a metavariable is not passed as none
\ (review s2-tactics re-check M2).
T{ nat inst-add ?f fk app fk add-of lf-whnf-stuck -> false outcome-unsupported }T
T{ nat inst-add 0 s" List.toByteArray" cn ?n app fk add-of lf-whnf-stuck
   -> false outcome-unsupported }T
T{ nat inst-add ?q 0 proj fk add-of lf-whnf-stuck -> false outcome-unsupported }T
T{ nat inst-add fk ?n app ?h add-of lf-whnf-stuck -> ?h true outcome-ok }T
T{ nat inst-add fk fk add-of ?n app lf-whnf-stuck -> false outcome-unsupported }T
T{ ?n 0 s" instOfNatNat" cn fk app ofnat-of lf-whnf-stuck -> ?n true outcome-ok }T
T{ l0 1 s" Array.toList" cn nat app ?n app lf-whnf-stuck -> false outcome-ok }T
T{ 0 s" List.toByteArray" cn ?n app lf-whnf-stuck -> false outcome-unsupported }T
T{ 0 s" List.toByteArray" cn fk app lf-whnf-stuck -> false outcome-ok }T
\ White-box: a class projection's major with no projection record (which
\ ws-class rules out) is past every argument count, unsupported (review
\ simp-family-4 re-check R7).
T{ s" Nat.add" menv-decl ws-proj-fn -> false outcome-unsupported }T
\ A K-like recursor is never stuck (isRecStuck?).
: eq-rec ( major -- t ) >r lv1 lv1 2 s" Eq.rec" cn nat app fa app fm app fx app fa app r> app ;
T{ ?h eq-rec lf-whnf-stuck ?h eq-rec lf-whnf-core -> false outcome-ok -1 outcome-unsupported }T

\ ---- A delayed-assigned metavariable at the head: unsupported (Lean's
\ whnfDelayedAssigned? is not ported).
nat mv-natural lf-mvar-new made constant ?d
0 fx lf-delay-fvar made drop  0 ?d ?n 1 lf-mvar-delay made drop
T{ ?d fk app lf-whnf-core ?d lf-whnf-stuck -> -1 outcome-unsupported false outcome-unsupported }T
T{ ?d fk app recm lf-whnf-core -> -1 outcome-unsupported }T

\ ---- More heads: a let, a pi (done), a constant no declaration has
\ (Lean's find? none: done); leaves alone.
: unknown ( -- t ) 0 s" motive" menv-part lf-name-generation @ lv-pairs 0 lf-cref-new must
  lf-cterm-new must drop ;
T{ nat fs 0 bv let fk app fs fk app whnf= -> true outcome-ok }T
T{ nat nat lf-term-pi must fk app dup whnf= unknown fk app dup whnf=
   -> true outcome-ok true outcome-ok }T
T{ ?f sfun whnf= fk dup whnf= -> true outcome-ok true outcome-ok }T
\ More major premises: another type's constructor (no rule), a wrong
\ number of levels (Lean's failK), a structure's constructor applied to
\ exactly its parameters and fields.
T{ fa fb pair recm dup whnf= -> true outcome-ok }T
T{ 0 s" Nat.rec" cn fm app fz app fs app zero app dup whnf= -> true outcome-ok }T
T{ prod-rec fa fb pair app fs fa app fb app whnf= -> true outcome-ok }T
\ More of getStuckMVar?: a constant no declaration has, a quotient's
\ lift, a constructor at the head, a Nat.succ whnf may fold.
T{ unknown fk app lf-whnf-stuck succ fk app lf-whnf-stuck -> false outcome-ok false outcome-ok }T

\ ---- Review fe1c-2 L1: a projection of a literal (toCtorIfLit:
\ unsupported) or of a constant no declaration has (whnf leaves it, as
\ Lean's getUnfoldableConstNoEx? does: the projection stays, S2), Nat.succ
\ alone as a major premise (fewer arguments than the rule's fields: the
\ rule's right side takes none), a malformed let whose binder is an
\ application, and a recursor of a nested block (Lean.Syntax.rec, three
\ motives).
: three ( -- t ) s" 3" lf-hterm-decimal must drop ;
T{ three 0 proj lf-whnf-core unknown 0 proj dup whnf=
   -> -1 outcome-unsupported true outcome-ok }T
T{ succ recm  nat fs 0 bv app rec fm app fz app fs app 0 bv app app lam whnf=
   -> true outcome-ok }T
T{ fk fs fk app 0 lf-let-make must lf-whnf-core -> -1 outcome-invalid }T
: syntax-rec ( n -- t ) >r lv1 1 s" Lean.Syntax.rec" cn r> 0 ?do fk app loop ;
T{ 11 syntax-rec lf-whnf-core 10 syntax-rec dup whnf= -> -1 outcome-unsupported true outcome-ok }T
\ (No metavariable in it: none, branch s2-rest; with one, a quotient's
\ lift or ind is not ported.)
T{ quot fa app lf-whnf-stuck quot ?n app lf-whnf-stuck
   -> false outcome-ok false outcome-unsupported }T
T{ ?n succ swap app succ swap app recm lf-whnf-stuck -> false outcome-unsupported }T
\ A projection of a metavariable, alone or applied, is stuck on it (review
\ fe1c-2 M1); of anything else holding one it would need whnf; with none
\ in it, none (branch s2-rest).
T{ ?q 0 proj fk app lf-whnf-stuck ?q 0 proj lf-whnf-stuck -> ?q true outcome-ok ?q true outcome-ok }T
T{ fa fb pair 0 proj fk app lf-whnf-stuck fa ?n pair 0 proj fk app lf-whnf-stuck
   -> false outcome-ok false outcome-unsupported }T
\ A major premise whose head is no constant is never read as one (review
\ M2): a lambda; a free variable whose number is Nat.succ's reference's.
T{ nat 0 bv lam recm lf-whnf-stuck -> false outcome-ok }T
variable want
: fvar-at ( n -- fvar ) want ! begin nat lf-lctx-local made dup lf-term-first@ want @ < while
  drop repeat ;
succ lf-term-first@ fvar-at constant ftwin
T{ ftwin lf-term-first@ succ lf-term-first@ = -> true }T
T{ ftwin zero app recm lf-whnf-stuck -> false outcome-ok }T
\ A let variable is no shortcut (review 2026-11-19-s2-rest, finding 4):
\ Lean's whnf unfolds it (zetaDelta), so a major premise fy := ?n is
\ stuck on ?n; the walk does not whnf a major premise yet: unsupported,
\ never none; so for fyy := fy, a let reaching it through another, and
\ for fg := sfun, whose value holds a free variable (Lean: none). A have
\ (fh) keeps its value hidden and f0 := Nat.zero reaches nothing: none.
nat ?n lf-lctx-let made in-view constant fy
nat fy lf-lctx-let made in-view constant fyy
nat zero lf-lctx-let made in-view constant f0
T{ fy recm lf-whnf-stuck fyy recm lf-whnf-stuck -> false outcome-unsupported false outcome-unsupported }T
T{ fg fk app recm lf-whnf-stuck -> false outcome-unsupported }T
T{ fh recm lf-whnf-stuck f0 recm lf-whnf-stuck -> false outcome-ok false outcome-ok }T

\ ---- whnf (lf-meta-whnf, S1 appendix D) in the fed environment, with the
\ slice's format 2 facts: what whnfCore leaves, a definition that is no
\ matcher and no auxiliary recursor included, unless reduceNat? or
\ unfoldDefinition? would act (unsupported, never a guess: smart
\ unfolding is S2); at the configured transparency.
: meta-whnf= ( term expected -- flag outcome ) >r lf-meta-whnf r> swap same-out ;
: nlit ( u -- t ) lf-hterm-cell must drop ;
: inst-hadd ( -- t ) l0 1 s" instHAdd" cn nat app 0 s" instAddNat" cn app ;
: hadd-kx ( -- t ) l0 l0 l0 3 s" HAdd.hAdd" cn nat app nat app nat app inst-hadd app fk app fx app ;
: in-mode ( term mode -- e' outcome )
  lf-defeq-mode >r lf-defeq-mode! lf-meta-whnf r> lf-defeq-mode! ;
\ Sorts, binders, literals, an inert head stay; a beta step is taken.
T{ nat nat tpi dup meta-whnf= lv1 sort dup meta-whnf= 2 nlit dup meta-whnf=
   -> true outcome-ok true outcome-ok true outcome-ok }T
T{ fk fx app dup meta-whnf= nat fs 0 bv app lam fk app fs fk app meta-whnf=
   -> true outcome-ok true outcome-ok }T
\ An instance (instance-reducible): unfolded at default to its structure
\ (S2 merge A), left at reducible (whnfR); whnfCore alone leaves it (no
\ matcher, no auxiliary recursor: S1 merge B).
: hadd-mk ( -- t ) l0 l0 l0 3 s" HAdd.mk" cn nat app nat app nat app
  nat nat l0 1 s" Add.add" cn nat app 0 s" instAddNat" cn app 1 bv app 0 bv app lam lam app ;
T{ inst-hadd hadd-mk meta-whnf= inst-hadd lf-meta-whnf-r nip inst-hadd dup lf-whnf-core same-out
   -> true outcome-ok outcome-ok true outcome-ok }T
T{ inst-hadd dup lf-meta-whnf-r drop same? lf-defeq-mode -> true lf-tr-default }T
\ A projection function (semireducible in the data): unfolded at default,
\ left at reducible; Nat.add k x by the smart path (S2 merge B) is stuck
\ on x, so whnf ends there; Nat.add k 0 and Nat.add k (x + 1) reduce.
: nat-add ( a b -- t ) >r >r 0 s" Nat.add" cn r> app r> app ;
T{ hadd-kx fk fx nat-add meta-whnf= hadd-kx dup lf-meta-whnf-r drop same?
   -> true outcome-ok true }T
T{ fk zero nat-add fk meta-whnf= fk fx succ swap app nat-add succ fk fx nat-add app meta-whnf=
   -> true outcome-ok true outcome-ok }T
T{ fk zero nat-add lf-meta-unfold rot fk = -> true outcome-ok true }T
T{ fk fx nat-add dup lf-meta-unfold kept? -> true false outcome-ok }T
\ reduceMatcher? (S2 merge B): Nat.add.match_1 m k 0 z s is z k, with x + 1
\ for 0 it is s k x, with a stuck discriminant it stays; fewer arguments
\ than the alternatives stay (partialApp).
: m1 ( a b -- t ) >r >r lv1 1 s" Nat.add.match_1" cn fm app r> app r> app fz app fs app ;
T{ fk zero m1 fz fk app whnf= fk fx succ swap app m1 fs fk app fx app whnf=
   -> true outcome-ok true outcome-ok }T
T{ fk fx m1 dup whnf= fk zero m1 fa app fz fk app fa app whnf= -> true outcome-ok true outcome-ok }T
T{ 0 s" Nat.add.match_1" cn fk app dup meta-whnf= -> true outcome-ok }T
\ unfoldDefinition? leaves a matcher to whnfCore (none).
T{ fk zero m1 dup lf-meta-unfold kept? -> true false outcome-ok }T
\ At reducible, instances or implicit transparency the matcher reduces
\ too, its part under lf-meta-at-matcher (canUnfoldAtMatcher), which is
\ given back with the configuration when the call ends (check_unfold.py
\ compares the answers with pinned Lean's).
T{ fk zero m1 lf-meta-whnf-r swap fz fk app same? lf-defeq-flags -> outcome-ok true lf-meta-default }T
\ unfoldNestedDIte (not ported): at reducible a matcher's value naming
\ dite answers unsupported, one without is itself; at default dite stays
\ (no Init matcher of the slices names dite: wc-nested-dite directly).
: dite ( -- t ) lv1 1 s" dite" cn ;
: nested ( t mode -- t' outcome ) lf-defeq-mode >r lf-defeq-mode! wc-nested-dite r> lf-defeq-mode! ;
: kept-at ( t mode -- flag outcome ) over swap nested >r = r> ;
\ The smart path refuses a marker in e1's arguments, not at its head
\ (review s2-finish M3): a marked argument, and a marked head alone.
: marked ( t -- t' ) lf-annot-match lf-annot drop ;
T{ fk marked fk app fx marked app lf-whnf-args-marked? -> true outcome-ok }T
T{ fk marked fk app fx app lf-whnf-args-marked? nat fk marked lam fx app lf-whnf-args-marked?
   -> false outcome-ok false outcome-ok }T
T{ fs nat fk marked lam app lf-whnf-args-marked? -> true outcome-ok }T
T{ nat dite fk app lam lf-tr-reducible nested nat fk lam lf-tr-instances kept-at
   -> -1 outcome-unsupported true outcome-ok }T
T{ dite lf-tr-default kept-at -> true outcome-ok }T
\ An auxiliary recursor unfolds (deltaBetaDefinition, S2 merge B): Nat.casesOn
\ with its motive alone is a lambda.
T{ lv1 1 s" Nat.casesOn" cn fk app lf-whnf-core tag-out -> lf-tag-lam outcome-ok }T
\ The smart path's guards (review s2-finish M5): a recursion argument
\ past e1's arguments gives none (P5, the rec_arg bound; the data's
\ rec_arg of Nat.add's body made 99 for the test); a match stuck on a
\ metavariable answers unsupported, never none (P8, wc-sstuck); a body's
\ universe parameter past the names given is invalid (P7, lbd-sparam).
: sun-of ( t -- s ) lf-meta-const-decl drop lf-menv-sunfold drop ;
: add-rec ( -- addr ) 0 s" Nat.add" cn sun-of ed-sun ed-sun-rec ;
T{ fk zero nat-add dup lf-meta-unfold kept? -> false true outcome-ok }T
: add-k0-kept ( -- flag flag outcome ) fk zero nat-add dup lf-meta-unfold kept? ;
: rec-99 ( -- flag flag outcome ) add-rec @ >r 99 add-rec ! add-k0-kept r> add-rec ! ;
T{ rec-99 -> true false outcome-ok }T
\ (It reduces no argument: fewer steps of the budget than Nat.add k 0's
\ unfolding, which reduces its recursion argument 0.)
: used ( xt -- n ) 1000000 lf-meta-budget! execute 2drop drop 1000000 lf-meta-budget - ;
T{ lf-meta-budget ' rec-99 used ' add-k0-kept used < swap lf-meta-budget! -> true }T
T{ fk ?n nat-add lf-meta-unfold -> -1 false outcome-unsupported }T
T{ lv1 1 s" List.append" cn sun-of pad 0 lf-libdec-sunfold -> -1 outcome-invalid }T
\ A marked head that is no matcher's application gives none (review
\ reuse-front-a finding 2): a constant of no declaration (a binder's name
\ of the slice), one that is no matcher, a variable; the term itself,
\ false, ok, and the smart path's state none.
: smatch ( m -- flag flag outcome flag )
  dup >r wc-smatch rot r> = -rot wc wc-sm-out @ wc-sm-fail = ;
T{ 0 s" motive" cn fk app smatch -> true false outcome-ok true }T
T{ 0 s" Nat.succ" cn fk app smatch -> true false outcome-ok true }T
T{ fk fx app smatch -> true false outcome-ok true }T
\ unfoldDefinition? alone when the smart path's reduceMatcher? answers
\ none at once (data no export gives: Nat.add.match_1's record made one
\ alternative wider for the test, so the smart body's match is a partial
\ application): e itself and false, as whnf leaves it (plan 9.4.8l AB:
\ the smart frame resumed, not its matcher application given back).
: m1-alts ( -- addr )
  0 s" Nat.add.match_1" cn lf-meta-const-decl drop lf-menv-matcher drop ed-match ed-match-alts# ;
: wide-unfold ( e -- e' flag outcome ) 1 m1-alts +! lf-meta-unfold -1 m1-alts +! ;
T{ fk succ fx app nat-add dup wide-unfold kept? -> true false outcome-ok }T
T{ fk succ fx app nat-add dup lf-meta-unfold kept? -> false true outcome-ok }T
\ A body holding an inert node (format 3.1, MATHLIB_FRONT.md O1) is never
\ used: decoding it and unfolding by it answer unsupported (the mark set
\ on Nat.add's record here, then cleared: it unfolds again).
: add-inert! ( flag -- ) 0 s" Nat.add" cn sun-of ed-sun ed-sun-inert ! ;
: inert-decode ( -- body outcome )
  true add-inert! 0 s" Nat.add" cn sun-of pad 0 lf-libdec-sunfold false add-inert! ;
: inert-unfold ( -- e' flag outcome ) true add-inert! fk zero nat-add lf-meta-unfold false add-inert! ;
T{ inert-decode inert-unfold -> -1 outcome-unsupported -1 false outcome-unsupported }T
\ An inert node in a body not marked is refused by the decoder itself,
\ never read as an annotation (review mf1 L1): Nat.add's first annotation
\ made inert here, the decoded nodes forgotten before and after.
: add-s ( -- s ) 0 s" Nat.add" cn sun-of ;
: add-mark ( -- addr )
  add-s ed-sun ed-sun-nodes @ begin dup elab-node-kind elab-node-mdata <> while 1+ repeat
  ed-node ed-node-a ;
: inert-node ( -- body outcome )
  add-mark @ >r elab-inert add-mark ! lbd-sun-forget add-s pad 0 lf-libdec-sunfold
  r> add-mark ! lbd-sun-forget ;
T{ inert-node -> -1 outcome-unsupported }T
T{ fk zero nat-add dup lf-meta-unfold kept? -> false true outcome-ok }T
\ A let and a have of a smart-unfolding body (review re-check N1; no
\ slice's body has one): the let of the value (field c) and the lambda
\ of the type (b) and body (d), the have's nonDep; nodes made here, then
\ given back.
: lbv ( i -- t ) lf-term-bvar drop ;
: want-let ( nondep -- t ) >r 8 lbv 7 lbv 9 lbv lf-term-lam drop r> lf-let-make drop ;
: enode ( kind -- n ) 1 elab-nodes slab-claim drop tuck ed-node ed-node-kind ! ;
: efield! ( x n xt -- ) swap ed-node swap execute ! ;
: ebvar ( i -- n ) elab-node-bvar enode tuck ['] ed-node-a efield! ;
: elet ( kind -- n )
  enode 0 over ['] ed-node-a efield! 7 ebvar over ['] ed-node-b efield!
  8 ebvar over ['] ed-node-c efield! 9 ebvar over ['] ed-node-d efield! ;
: decoded ( kind -- t outcome )
  elab-nodes slab-count >r lbd-sun-forget elet lbd-snode
  r> elab-nodes slab-cut lbd-sun-forget ;
T{ elab-node-let decoded swap false want-let same? -> outcome-ok true }T
T{ elab-node-have decoded swap true want-let same? -> outcome-ok true }T
\ (Nat.add k x: reduceNat? gets no value for an operand that holds a free
\ variable, Lean's withNatValue, and reducible leaves Nat.add; s2-tactics.)
T{ 0 s" Nat.add" cn fk app fx app dup lf-meta-whnf-r drop same? -> true }T
\ (Nat.succ 2 folds to 3 since plan S3a's reduceNat?, as Lean's whnf; it
\ answered unsupported before. tests/front/reduce-nat.fs has the rest.)
T{ succ 2 nlit app 3 nlit meta-whnf= succ fk app dup meta-whnf=
   -> true outcome-ok true outcome-ok }T
\ unfoldDefinition? by transparency: Nat.add alone stays (it has a
\ `_sunfold`: a constant then never unfolds, WHNF.lean:918); Nat.div
\ (irreducible) unfolds only at all, to its value; a theorem never (S2
\ merge A: getUnfoldableConst? gives none for one); at instances a
\ projection function applied (unfoldProjInst?), not alone.
T{ 0 s" Nat.add" cn dup meta-whnf= 0 s" Nat.add" cn lf-tr-reducible in-mode nip
   -> true outcome-ok outcome-ok }T
: nat-div ( -- t ) 0 s" Nat.div" cn ;
T{ nat-div dup meta-whnf= nat-div lf-tr-all in-mode tag-out
   -> true outcome-ok lf-tag-lam outcome-ok }T
T{ 0 s" Nat.zero_add" cn dup meta-whnf= 0 s" Nat.zero_add" cn dup lf-tr-all in-mode same-out
   -> true outcome-ok true outcome-ok }T
\ (k + x at instances: HAdd.hAdd and Add.add unfold to Nat.add k x, whose
\ smart unfolding reduces its match at instances; S2 merge B.)
T{ hadd-kx lf-tr-instances in-mode swap 0 s" Nat.add" cn fk app fx app same?
   l0 l0 l0 3 s" HAdd.hAdd" cn lf-tr-instances in-mode nip
   -> outcome-ok true outcome-ok }T
\ At instances, an application of a definition that is no projection and
\ that the transparency does not unfold stays (three arguments: no Nat
\ operation reduceNat? reads).
T{ 0 s" Nat.div" cn fk app fx app fk app dup lf-tr-instances in-mode drop same?
   -> true }T
\ lf-meta-whnf-at-least-d (withAtLeastTransparency .default whnf): at
\ reducible and at default the instance unfolds, at all Nat.div unfolds
\ (all stays all, where whnfD would leave it); the configured mode is
\ the same after the call.
: least-in ( term mode -- e' outcome mode' )
  lf-defeq-mode >r lf-defeq-mode! lf-meta-whnf-at-least-d lf-defeq-mode r> lf-defeq-mode! ;
T{ inst-hadd lf-tr-reducible least-in -rot hadd-mk swap same-out
   -> lf-tr-reducible true outcome-ok }T
T{ inst-hadd lf-tr-default least-in -rot hadd-mk swap same-out
   -> lf-tr-default true outcome-ok }T
T{ nat-div lf-tr-all least-in -rot tag-out -> lf-tr-all lf-tag-lam outcome-ok }T
\ Without the facts (no data read against the stage) a definition's head
\ is unsupported, as in whnfCore.
0 lf-menv-stage!
T{ inst-hadd lf-meta-whnf-r -> -1 outcome-unsupported }T
T{ 0 s" Nat.add" cn fk app fk app lf-whnf-core -> -1 outcome-unsupported }T
menv-lib lf-menv-stage!
\ The budget: none left is exhausted, nothing spent then.
T{ 0 lf-meta-budget! nat lf-meta-whnf lf-meta-budget lf-meta-default-budget lf-meta-budget!
   -> -1 outcome-exhausted 0 }T
\ whnfForall: a pi from whnf, else the term itself; a failure passes on.
T{ nat nat tpi fk app lf-meta-whnf-forall nat lf-meta-whnf-forall
   quot lv1 1 s" Quot.mk" cn nat app fx app fa app app lf-meta-whnf-forall
   -> nat nat tpi fk app lf-whnf-core drop outcome-ok nat outcome-ok -1 outcome-unsupported }T
T{ hadd-kx dup lf-meta-whnf-forall same-term? -> true outcome-ok }T
T{ nat nat nat tpi lam fk app lf-meta-whnf-forall swap nat nat tpi same? -> outcome-ok true }T
\ A constant no declaration has stays (getUnfoldableConstNoEx?); applied,
\ it is invalid (Lean: unknown constant); a type whnf cannot decide
\ passes its failure on through instantiateForall, one that is no pi is
\ invalid.
T{ unknown dup meta-whnf= unknown fk app lf-meta-whnf -> true outcome-ok -1 outcome-invalid }T
T{ quot lv1 1 s" Quot.mk" cn nat app fx app fa app app fx 1 rxs lf-meta-instantiate-forall
   inst-hadd fx 1 rxs lf-meta-instantiate-forall hadd-kx fx 1 rxs lf-meta-instantiate-forall
   -> -1 outcome-unsupported -1 outcome-invalid -1 outcome-invalid }T
\ instantiateForall: (a : Sort 1) -> a with Nat is Nat; (fun _ => Nat ->
\ Nat) k, a pi only after whnf, with x is Nat; one parameter too many is
\ invalid (Lean throws); none leaves the term.
T{ lv1 sort 0 bv tpi nat 1 rxs lf-meta-instantiate-forall -> nat outcome-ok }T
T{ nat nat nat tpi lam fk app fx 1 rxs lf-meta-instantiate-forall -> nat outcome-ok }T
T{ nat nat tpi fk fx 2 rxs lf-meta-instantiate-forall nat 0 rxs lf-meta-instantiate-forall
   -> -1 outcome-invalid nat outcome-ok }T
\ A negative count is invalid: nothing read, no whnf step spent (review
\ s1-meta-a L4).
T{ lf-meta-budget nat fk 1 rxs drop -1 lf-meta-instantiate-forall rot lf-meta-budget -
   -> -1 outcome-invalid 0 }T

\ ---- unfoldDefinition? (lf-meta-unfold, S2 merge A; check_unfold.py
\ compares the same terms with pinned Lean). Made: outParam Nat is Nat,
\ the transparency unfolds it (reducible) or not (none); none: Nat.add
\ alone (a `_sunfold`), a matcher, a theorem, a lambda, a constant no
\ declaration has (getUnfoldableConstNoEx?), one universe argument too
\ many (deltaDefinition's count).
: outp ( t -- t' ) >r lv1 1 s" outParam" cn r> app ;
: unf ( t mode -- e' flag outcome ) ['] lf-meta-unfold at-mode ;
: stays ( t mode -- flag' outcome same? ) over >r unf rot r> same? ;
: add-kx ( -- t ) l0 1 s" Add.add" cn nat app 0 s" instAddNat" cn app fk app fx app ;
T{ nat outp lf-tr-default unf nat outp lf-tr-reducible unf -> nat true outcome-ok nat true outcome-ok }T
T{ nat outp lf-tr-none stays 0 s" Nat.add" cn lf-tr-default stays
   -> false outcome-ok true false outcome-ok true }T
: match1 ( -- t ) lv1 1 s" Nat.add.match_1" cn fk app ;
T{ match1 lf-tr-default stays 0 s" Nat.zero_add" cn lf-tr-all stays
   -> false outcome-ok true false outcome-ok true }T
T{ nat fk lam lf-tr-default stays unknown lf-tr-default stays lv1 lv1 2 s" outParam" cn nat app
   lf-tr-default stays -> false outcome-ok true false outcome-ok true false outcome-ok true }T
\ Nat.add k x takes the smart path (merge B) and gives none, stuck on x;
\ unsupported without the facts (no data read against the stage) for
\ any definition.
T{ fk fx nat-add dup lf-meta-unfold kept? -> true false outcome-ok }T
0 lf-menv-stage!
T{ nat outp lf-meta-unfold -> -1 false outcome-unsupported }T
menv-lib lf-menv-stage!
\ Invalid: no term; an application of a constant no declaration has
\ (Lean: unknown constant). Exhausted: no budget left. Full: the first
\ allocation refused; the same call again works.
T{ -1 lf-meta-unfold unknown fk app lf-meta-unfold -> -1 false outcome-invalid -1 false outcome-invalid }T
T{ 0 lf-meta-budget! nat outp lf-meta-unfold lf-meta-default-budget lf-meta-budget!
   -> -1 false outcome-exhausted }T
T{ 1 heap-refusals ! hadd-kx lf-tr-instances unf -rot 2drop heap-refusals @ -> outcome-full 0 }T
T{ hadd-kx lf-tr-instances unf rot add-kx same? -> true outcome-ok true }T
\ Class fields (unfoldProjInstWhenInstances?): HAdd.hAdd at instances
\ becomes Add.add (its instance's field, whnf of instHAdd at instances);
\ at reducible nothing; at default the projection itself; with a
\ structure no constructor (k) at instances nothing, at default k.1 k x.
T{ hadd-kx lf-tr-instances unf rot add-kx same? hadd-kx lf-tr-reducible stays
   -> true outcome-ok true false outcome-ok true }T
: hadd-kkx ( -- t ) l0 l0 l0 3 s" HAdd.hAdd" cn nat app nat app nat app fk app fk app fx app ;
: k1kx ( -- t ) fk s" HAdd" menv-name 0 lf-proj-of made fk app fx app ;
T{ hadd-kkx lf-tr-instances stays hadd-kkx lf-tr-default unf rot k1kx same?
   -> false outcome-ok true true outcome-ok true }T
\ unfoldProjInst? gives none when its result has no projection at the
\ head (the instance argument missing: a lambda) and for universe
\ arguments other than the declaration's parameters (check_unfold.py
\ compares both with pinned Lean; review s2-unfold-a).
: hadd-nnn ( -- t ) l0 l0 l0 3 s" HAdd.hAdd" cn nat app nat app nat app ;
: hadd-2kx ( -- t ) l0 l0 2 s" HAdd.hAdd" cn nat app nat app nat app inst-hadd app fk app fx app ;
T{ hadd-nnn lf-tr-instances stays hadd-2kx lf-tr-instances stays
   -> false outcome-ok true false outcome-ok true }T
\ A structure projection (Prod.fst, reducible, no class's): at reducible
\ unfoldDefault leaves its projection (no class field to reduce).
: fst-ab ( -- t ) l0 l0 2 s" Prod.fst" cn nat app nat app fa fb pair app ;
T{ fst-ab lf-tr-reducible unf rot fa fb pair 0 proj same? -> true outcome-ok true }T
\ unfoldProjInstWhenInstances? alone (lf-meta-unfold-proj-inst, simp
\ batch 5 B; isDefEqProjInst's): k + x at instances or implicit becomes
\ Add.add Nat instAddNat k x, at default or reducible nothing (unfold.fs's
\ step answers none there), as for Nat.add k x, a head that is no
\ constant (k x) and the bare HAdd.hAdd (a lambda, no projection); at
\ instances k.1 k x has no constructor: nothing. unfold.fs's step alone
\ asks whnf.fs for the field (lf-unfold-ask-none) or answers none.
: upi ( t mode -- e' flag outcome ) ['] lf-meta-unfold-proj-inst at-mode ;
: upi-stays ( t mode -- flag' outcome same? ) over >r upi rot r> same? ;
T{ hadd-kx lf-tr-instances upi rot add-kx same? hadd-kx lf-tr-implicit upi rot add-kx same?
   -> true outcome-ok true true outcome-ok true }T
T{ hadd-kx lf-tr-default upi-stays hadd-kx lf-tr-reducible upi-stays
   -> false outcome-ok true false outcome-ok true }T
T{ fk fx nat-add lf-tr-instances upi-stays fk fx app lf-tr-instances upi-stays
   -> false outcome-ok true false outcome-ok true }T
T{ hadd-nnn lf-tr-instances upi-stays hadd-kkx lf-tr-instances upi-stays
   -> false outcome-ok true false outcome-ok true }T
\ A head that is no constant (a lambda, a metavariable, a literal): none
\ (WHNF.lean:767's `| _ => return none`), its name never read.
T{ nat 0 bv lam fk app lf-tr-instances upi-stays ?n fk app lf-tr-instances upi-stays
   2 nlit fk app lf-tr-instances upi-stays
   -> false outcome-ok true false outcome-ok true false outcome-ok true }T
: upi-code ( t mode -- code outcome ) ['] lf-unfold-proj-inst at-mode rot drop ;
T{ hadd-kx lf-tr-instances upi-code hadd-kx lf-tr-default upi-code fk fx app lf-tr-instances upi-code
   -> lf-unfold-ask-none outcome-ok lf-unfold-none outcome-ok lf-unfold-none outcome-ok }T
\ Invalid: no term; a head no declaration has. Exhausted: no budget
\ left. Full: the sweeps below (s-upi).
T{ -1 lf-meta-unfold-proj-inst unknown fk app lf-tr-instances upi
   -> -1 false outcome-invalid -1 false outcome-invalid }T
T{ 0 lf-meta-budget! hadd-kx lf-tr-instances upi lf-meta-default-budget lf-meta-budget!
   -> -1 false outcome-exhausted }T
\ The transparency on entry is back after every call, a failed one too.
T{ lf-tr-instances lf-defeq-mode! hadd-kx lf-meta-unfold 2drop drop lf-defeq-mode
   0 s" Nat.add" cn fk app fx app lf-meta-unfold 2drop drop lf-defeq-mode lf-tr-default lf-defeq-mode!
   -> lf-tr-instances lf-tr-instances }T

\ ---- whnfCore's parts by whnf (S2 merge A): a projection's structure
\ (instHAdd Nat instAddNat unfolds to its constructor at default, not at
\ reducible); whnfCoreAtDefEq's by whnfAtMostI (id unfolds at default
\ and implicit, not at instances); a recursor's major premise (id Nat Nat.zero is
\ Nat.zero); a literal major premise (toCtorIfLit) unsupported.
: add-lam ( -- t ) nat nat l0 1 s" Add.add" cn nat app 0 s" instAddNat" cn app 1 bv app 0 bv app lam lam ;
T{ inst-hadd 0 proj add-lam whnf= inst-hadd 0 proj dup lf-tr-reducible ' lf-whnf-core at-mode
   same-out -> true outcome-ok true outcome-ok }T
: id-ab ( -- t ) lv1 1 s" id" cn l0 l0 2 s" Prod" cn nat app nat app app fa fb pair app 0 proj ;
T{ id-ab fa whnf= id-ab dup lf-whnf-core-at-defeq same-out lf-defeq-mode
   -> true outcome-ok true outcome-ok lf-tr-default }T
\ At implicit transparency too (id is implicit-reducible: whnf at
\ implicit would unfold it, whnfAtMostI does not; review s2-unfold-a H1).
T{ id-ab dup lf-tr-implicit ' lf-whnf-core-at-defeq at-mode same-out -> true outcome-ok }T
\ A part that fails (Nat.add ?f ?f by whnfAtMostI, ?f assigned: the
\ smart path's getStuckMVar? on the match's major premise, unsupported)
\ still gives the caller its transparency back. reduceNat? gives none for
\ an unassigned metavariable or a free variable as either argument
\ (withNatValue).
T{ 0 s" Nat.add" cn ?f app ?f app 0 proj lf-whnf-core-at-defeq nip lf-defeq-mode
   -> outcome-unsupported lf-tr-default }T
: nadd ( a b -- t ) >r >r 0 s" Nat.add" cn r> app r> app ;
T{ ?n fx nadd dup lf-meta-whnf-r drop = zero fx nadd dup lf-meta-whnf-r drop =
   ?n ?h nadd lf-meta-whnf-r nip -> true true outcome-ok }T
\ withNatValue instantiates an argument that holds a metavariable first
\ (plan 9.4.8l J): ?a := x holds a free variable then, no value, so none
\ (as ?f ?f, whose value holds s); ?c := 2 has one, which reduceNat?
\ folds (plan S3a; it answered unsupported before): ?c + ?c is 4. ?a's
\ instantiation refused (the run's second allocation, after the spine's)
\ passes its failure on (front/reduce-nat.fs's lf-meta-nat-guard), never
\ none.
nat mv-natural lf-mvar-new made constant ?a   0 ?a fx lf-mvar-assign made drop
nat mv-natural lf-mvar-new made constant ?c   0 ?c 2 nlit lf-mvar-assign made drop
T{ ?a fk nadd dup lf-meta-whnf-r drop = fk ?a nadd dup lf-meta-whnf-r drop =
   ?f ?f nadd dup lf-meta-whnf-r drop = ?a ?c nadd dup lf-meta-whnf-r drop =
   -> true true true true }T
T{ ?c ?c nadd lf-meta-whnf-r swap 4 nlit same? -> outcome-ok true }T
\ ?sn := Nat.succ ?n holds an unassigned metavariable and no free variable
\ once instantiated: no value either, so none, the term itself (review
\ tactic-fidelity L7).
nat mv-natural lf-mvar-new made constant ?sn   0 ?sn 0 s" Nat.succ" cn ?n app lf-mvar-assign made drop
T{ ?sn 2 nlit nadd dup lf-meta-whnf-r drop = 2 nlit ?sn nadd dup lf-meta-whnf-r drop =
   -> true true }T
T{ 2 heap-refusals ! ?a ?c nadd lf-meta-whnf-r heap-refusals @ 0 heap-refusals !
   -> -1 outcome-full 0 }T
\ toCtorIfLit (S2 merge B): the literal 5 is Nat.succ 4, 0 is Nat.zero.
T{ lv1 1 s" id" cn nat app zero app recm fz whnf= 5 nlit recm fs 4 nlit app 4 nlit recm app
   whnf= 0 nlit recm fz whnf= -> true outcome-ok true outcome-ok true outcome-ok }T
\ whnf goes on after an unfolding: outParam Nat is Nat; instHAdd's
\ projection applied reaches Add.add's field, Nat.add k x, which
\ reduceNat?'s guard and the smart path (merge B) leave.
T{ nat outp nat meta-whnf= hadd-kx fk fx nat-add meta-whnf= -> true outcome-ok true outcome-ok }T

\ ---- isWFRec (reduceRec, WHNF.lean:229): Acc.rec and WellFounded.rec
\ reduce their major premise at transparency all when the configured one
\ is default (wc-wf-bump, before the major premise's frame runs); any
\ other recursor, or another transparency, keeps it. The slice has
\ neither recursor: their names are added to the context's tier.
: tier-str ( prefix c-addr u -- n ) lf-name-tier name-str ok? must ;
0 s" Acc" tier-str s" rec" tier-str drop  0 s" WellFounded" tier-str s" rec" tier-str drop
: bumped ( c-addr u mode -- mode' )
  lf-defeq-mode >r lf-defeq-mode! 0 -rot cn wc wc-head ! wc-wf-bump lf-defeq-mode
  r> lf-defeq-mode! ;
T{ s" Acc.rec" lf-tr-default bumped s" WellFounded.rec" lf-tr-default bumped
   s" Nat.rec" lf-tr-default bumped -> lf-tr-all lf-tr-all lf-tr-default }T
T{ s" Acc.rec" lf-tr-reducible bumped s" WellFounded.rec" lf-tr-instances bumped
   s" Acc.rec" lf-tr-all bumped lf-defeq-mode -> lf-tr-reducible lf-tr-instances lf-tr-all
   lf-tr-default }T

\ ---- Smart-unfolding annotations (S2 merge B): whnfCore looks through
\ one at the term and at an application's head (whnfEasyCases).
: ann ( t -- t' ) lf-annot-match lf-annot ok? 0= abort" annotation" ;
T{ fk ann ann fk whnf= nat 0 bv lam ann fk app fk whnf= -> true outcome-ok true outcome-ok }T

\ ---- Spines (meta-spine.fs): f k x a in a slab, a first; mkAppRange
\ over a part (none when to <= from), mkAppN over all, the arguments'
\ cells one below the other.
: spine ( -- head ) fk fk app fx app fa app wc-args lf-meta-spine drop ;
: range ( from to -- t ) spine -rot over - swap wc-args lf-meta-apply-from drop ;
T{ 0 3 range fk fk app fx app fa app same? 1 3 range fk fx app fa app same? -> true true }T
T{ 1 2 range fk fx app same? 2 2 range fk = 3 1 range fk = -> true true true }T
T{ spine wc-args lf-meta-apply-all drop fk fk app fx app fa app same? -> true }T
T{ 2 wc-args lf-meta-arg fa = 0 wc-args lf-meta-arg-at 1 wc-args lf-meta-arg-at - -> true cell }T
\ mkAppN f e.getAppArgs (lf-meta-app-args-of): fx given k k x a's three
\ arguments; fx itself for a leaf (no arguments). Refusals: the sweeps
\ below.
: args-of ( e -- f' outcome ) fx swap wc-args lf-meta-app-args-of ;
T{ fk fk app fx app fa app args-of swap fx fk app fx app fa app same? fk args-of
   -> outcome-ok true fx outcome-ok }T


\ ---- S2's paths that the cases above do not meet (S2 coverage debt,
\ paid in the slice's batch test pass, 2026-11-19).
\ A malformed let at an application's head is invalid, as at the top.
T{ fk fs fk app 0 lf-let-make must fk app lf-whnf-core -> -1 outcome-invalid }T
\ reduceRec's clean-up: a string literal as a recursor's major premise
\ (toCtorIfLit reduces it through String.ofList: S5) and a literal past a
\ cell (toCtorIfLit's Nat.succ of n - 1 not made yet) answer unsupported.
: str ( -- t ) s" abc" lf-str-new made drop ;
: huge ( -- t ) s" 123456789012345678901234567890" lf-hterm-decimal must drop ;
T{ str recm lf-whnf-core huge recm lf-whnf-core -> -1 outcome-unsupported -1 outcome-unsupported }T
\ An auxiliary recursor (Nat.casesOn) with more universe arguments than
\ its parameters stays (deltaBetaDefinition is not applied).
T{ lv1 lv1 2 s" Nat.casesOn" cn fk app dup whnf= -> true outcome-ok }T
\ getStuckMVar? of an application whose head is a constructor, a constant
\ no declaration has or a free variable: none, a metavariable in its
\ arguments or not; of a definition's application with no metavariable
\ that the shortcut does not take (its let variable fg's value holds a
\ free variable): none (Lean's `unless e.hasExprMVar`).
T{ succ ?n app lf-whnf-stuck unknown ?n app lf-whnf-stuck fk ?n app lf-whnf-stuck
   -> false outcome-ok false outcome-ok false outcome-ok }T
T{ 0 s" Nat.add" cn fg app fk app lf-whnf-stuck -> false outcome-ok }T
\ A class field whose instance is a literal (HAdd.hAdd Nat Nat Nat 5 k x
\ at instances): toCtorIfLit would turn the structure into constructors,
\ not ported: unsupported.
T{ hadd-nnn 5 nlit app fk app fx app lf-tr-instances unf -> -1 false outcome-unsupported }T
\ The smart path's refusals of what is not ported: an e1 whose head is no
\ sunfoldMatch marker (Lean's go walks into it), a marker in e1's
\ arguments (wc-smart-ok), a reduced result whose top is no
\ sunfoldMatchAlt marker.
T{ fk fk wc-smart fk marked fk app fx marked app wc-smart-ok nip -> -1 false outcome-unsupported
   outcome-unsupported }T
T{ fk wc-sreduced -> -1 false outcome-unsupported }T
\ The recursion argument (rec_arg, getStructuralRecArgPos?) decides: made
\ the first argument k for the test, its whnf is no constructor and the
\ smart unfolding of Nat.add k (x + 1) gives none; made none (-1), the
\ match's alternative is the answer without a look at it.
: x+1 ( -- t ) succ fx app ;
: with-rec ( k xt -- i*x ) add-rec @ >r swap add-rec ! execute r> add-rec ! ;
: kept-kx1 ( -- e e' flag outcome ) fk x+1 nat-add dup lf-meta-unfold ;
: unf-kx1 ( -- e' flag outcome ) fk x+1 nat-add lf-meta-unfold ;
T{ 0 ' kept-kx1 with-rec kept? -> true false outcome-ok }T
T{ -1 ' unf-kx1 with-rec rot unf-kx1 2drop same? -> true outcome-ok true }T

\ ---- Resources (class 5) on S2's paths (tests/support/meta-sweeps.fs):
\ each scenario below -- iota, a projection, a matcher, an auxiliary
\ recursor, the smart path, a class field, getStuckMVar? of a recursor
\ and of a class projection -- is run with each heap allocation refused in
\ turn, whnf's and unfold.fs's slabs given back to the heap before each
\ run so that each slab's first claim allocates (a frame, a spine, the
\ levels, the alternatives' variables), and with each term refused in
\ turn: the scenario's answer or full, never another answer (a frame
\ refused room read as a stuck term, say), and some runs full.
: whnf-slabs-anew ( -- )
  wc-frames sweep-slab-anew wc-args sweep-slab-anew wc-margs sweep-slab-anew wc-levels sweep-slab-anew
  wc-hs sweep-slab-anew uf-args sweep-slab-anew uf-levels sweep-slab-anew ;
' whnf-slabs-anew sweep-slabs-xt !
\ The scenarios ( -- e xt ).
: field-pass ( e -- x outcome ) lf-tr-instances unf nip ;
\ getStuckMVar?'s answer as one cell: the metavariable, or 0 for none.
: stuck-pass ( e -- x outcome ) lf-whnf-stuck >r if else 0 then r> ;
: s-iota ( -- e xt ) fk succ swap app recm ['] lf-whnf-core ;
: s-proj ( -- e xt ) sfun fb pair 0 proj fk app ['] lf-whnf-core ;
: s-match ( -- e xt ) fk x+1 m1 ['] lf-whnf-core ;
: s-cases ( -- e xt ) lv1 1 s" Nat.casesOn" cn fm app fk app ['] lf-whnf-core ;
: s-smart ( -- e xt ) fk x+1 nat-add ['] lf-meta-whnf ;
: s-field ( -- e xt ) hadd-kx ['] field-pass ;
: s-stuck-rec ( -- e xt ) ?n recm ['] stuck-pass ;
: s-stuck-class ( -- e xt ) nat ?q fk fk add-of ['] stuck-pass ;
: s-stuck-proj ( -- e xt ) ?q 0 proj fk app ['] stuck-pass ;
T{ s-iota heap-sweep swept? s-iota room-sweep swept? -> true true }T
T{ s-proj heap-sweep swept? s-proj room-sweep swept? -> true true }T
T{ s-match heap-sweep swept? s-match room-sweep swept? -> true true }T
T{ s-cases heap-sweep swept? s-cases room-sweep swept? -> true true }T
T{ s-smart heap-sweep swept? s-smart room-sweep swept? -> true true }T
\ unfoldProjInstWhenInstances? of k + x at instances (its spine, the
\ field's frame and the instance's whnf): the answer or full.
: upi-pass ( e -- x outcome ) lf-tr-instances upi nip ;
: s-upi ( -- e xt ) hadd-kx ['] upi-pass ;
T{ s-upi heap-sweep swept? s-upi room-sweep swept? -> true true }T
T{ s-field heap-sweep swept? s-field room-sweep swept? -> true true }T
\ lf-meta-app-args-of: the spine's slab refused (heap) and each node of
\ the application refused (room): full, never a shorter application.
: s-args-of ( -- e xt ) fk fk app fx app fa app ['] args-of ;
T{ s-args-of heap-sweep swept? s-args-of room-sweep swept? -> true true }T
\ (getStuckMVar? makes no term: the heap only, its walk's first claim.)
T{ s-stuck-rec heap-sweep swept? s-stuck-class heap-sweep swept? s-stuck-proj heap-sweep swept?
   -> true true true }T
\ A matcher's alternatives' variables find no room in the local context:
\ full (wc-new-h).
: lctx-crowded ( e xt -- x outcome )
  lf-lctx-capacity >r lf-lctx-count @ lf-lctx-capacity! drop execute r> lf-lctx-capacity! drop ;
T{ s-match lctx-crowded s-match execute nip -> -1 outcome-full outcome-ok }T
\ More scenarios for the sweeps: getStuckMVar? of a recursor whose major
\ premise and of a projection whose structure are applications (their
\ spines' first claims); a
\ matcher at reducible transparency (unfoldNestedDIte's walk for dite)
\ and with an argument past its alternatives (applied to the
\ alternative's result); the smart path with an argument past Nat.add's
\ two (e1's arguments walked for markers, then applied to the
\ alternative's result).
: s-stuck-rec2 ( -- e xt ) ?n fk app recm ['] stuck-pass ;
: s-stuck-proj2 ( -- e xt ) ?q fk app 0 proj fk app ['] stuck-pass ;
\ A let variable in the term: getStuckMVar?'s walk for let values is refused
\ (plan 9.4.8l AA: the refusal once dropped a cell of its caller's).
: s-stuck-let ( -- e xt ) 0 s" Nat.add" cn fg app fk app ['] stuck-pass ;
: s-smart-stuck ( -- e xt ) fk fx nat-add ['] lf-meta-whnf ;

: s-match-r ( -- e xt ) fk x+1 m1 ['] lf-meta-whnf-r ;
: s-match-wide ( -- e xt ) fk x+1 m1 fa app ['] lf-whnf-core ;
: s-smart3 ( -- e xt ) fk x+1 nat-add fa app ['] lf-meta-whnf ;

T{ s-stuck-rec2 heap-sweep swept? s-stuck-proj2 heap-sweep swept? -> true true }T
T{ s-stuck-let heap-sweep swept? s-smart-stuck heap-sweep swept? -> true true }T
T{ s-match-r heap-sweep swept? s-match-wide heap-sweep swept? s-match-wide room-sweep swept?
   -> true true true }T
T{ s-smart3 heap-sweep swept? s-smart3 room-sweep swept? -> true true }T
\ unfoldDefinition? whose delta step leaves frames to resume: the smart
\ path's match frame for Nat.add k (x + 1), and the smart frame alone
\ when reduceMatcher? answers none at once (wide-unfold above, plan 9.4.8l
\ AB). Each allocation and each term refused in turn, the resumed frames'
\ among them, gives the answer or full, never another answer
\ (wc-unfold-run's refused resume; plan row TB1).
m1-alts constant m1-alts-at   \ (made here: a room sweep leaves no room to make it)
: unf-pass ( e -- x outcome ) lf-meta-unfold nip ;
: wide-pass ( e -- x outcome ) 1 m1-alts-at +! unf-pass -1 m1-alts-at +! ;
: s-unfold-smart ( -- e xt ) fk x+1 nat-add ['] unf-pass ;
: s-wide-unfold ( -- e xt ) fk succ fx app nat-add ['] wide-pass ;
T{ s-unfold-smart heap-sweep swept? s-unfold-smart room-sweep swept? -> true true }T
T{ s-wide-unfold heap-sweep swept? s-wide-unfold room-sweep swept? -> true true }T
\ getStuckMVar? of a class's projection function applied to no instance
\ argument (Add.add ?n: the instance would be its second): not supported
\ yet, never none; of an explicit argument holding a metavariable under a
\ constant no declaration has: not passed as none, unsupported.
T{ l0 1 s" Add.add" cn ?n app lf-whnf-stuck -> false outcome-unsupported }T
T{ nat inst-add unknown ?n app fk add-of lf-whnf-stuck -> false outcome-unsupported }T
\ Data that no export gives, made for the test and put back (the guards
\ against it): Nat.add.match_1's record with more discriminants than its
\ value has lambdas, and no alternative left to open (wc-take), and with
\ more alternatives (wc-open-h):
\ unsupported, never a guess; with one more alternative than the smart
\ body's match applies, reduceMatcher? sees a partial application and the
\ smart path gives none: whnf leaves Nat.add k (x + 1) as it is.
: m1-rec ( -- addr ) 0 s" Nat.add.match_1" cn lf-meta-const-decl drop lf-menv-matcher drop ed-match ;
: discrs+ ( n -- ) m1-rec ed-match-discrs +! ;
: alts+ ( n -- ) m1-rec ed-match-alts# +! ;
: wide ( -- e ) fk x+1 m1 fa app fa app fa app ;
T{ 3 discrs+ -2 alts+ wide lf-whnf-core 2 alts+ -3 discrs+ -> -1 outcome-unsupported }T
T{ 3 alts+ wide lf-whnf-core -3 alts+ -> -1 outcome-unsupported }T
T{ 1 alts+ fk x+1 nat-add dup lf-meta-whnf -1 alts+ same-term? -> true outcome-ok }T
T{ wide lf-whnf-core nip kept-kx1 kept? -> outcome-ok false true outcome-ok }T
\ The recursion argument a literal past a cell (rec_arg made 0, the
\ first argument): toCtorIfLit of it is not ported, unsupported.
: huge-kx1 ( -- e' flag outcome ) huge x+1 nat-add lf-meta-unfold ;
T{ 0 ' huge-kx1 with-rec -> -1 false outcome-unsupported }T
\ A reducible class projection function at reducible transparency
\ (backward.whnf.reducibleClassField; HAdd.hAdd made reducible in the
\ data for the test): its unfolding's projection is reduced at instances
\ when its structure is a constructor (instHAdd: Add.add Nat instAddNat k
\ x), and the unfolding stands when it is none (k: k.1 k x).
: hadd-bits ( -- addr )
  0 s" HAdd.hAdd" cn lf-meta-const-decl drop me-staged drop ed-fact ed-fact-bits ;
: reducible-hadd ( t -- e' flag outcome )
  elab-reducible hadd-bits +! lf-tr-reducible unf elab-reducible negate hadd-bits +! ;
T{ hadd-kx reducible-hadd rot add-kx same? -> true outcome-ok true }T
T{ hadd-kkx reducible-hadd rot k1kx same? -> true outcome-ok true }T
\ The decoder's guards on a smart-unfolding body (lib-decode.fs, S2's
\ coverage debt; the record changed for the test, then put back): a
\ constant the export lacks (a foreign `_proof_` lemma, its declaration
\ -1 in the data) is unsupported at use; an mdata node Lean borrows (no
\ smart-unfolding marker) is read through. Without a run's library the
\ decoder finds no declaration by name: invalid.
: add-first ( kind -- n )
  >r add-s ed-sun ed-sun-nodes @ begin dup elab-node-kind r@ <> while 1+ repeat r> drop ;
: const-a ( -- addr ) elab-node-const add-first ed-node ed-node-a ;
: add-decoded ( -- body outcome ) lbd-sun-forget add-s pad 0 lf-libdec-sunfold ;
: foreign-decode ( -- body outcome ) const-a @ >r -1 const-a ! add-decoded r> const-a ! lbd-sun-forget ;
: borrowed-decode ( -- body outcome )
  add-mark @ >r elab-borrowed add-mark ! add-decoded r> add-mark ! lbd-sun-forget ;
T{ foreign-decode borrowed-decode nip -> -1 outcome-unsupported outcome-ok }T
T{ fk zero nat-add dup lf-meta-unfold kept? -> false true outcome-ok }T
T{ s" Nat" menv-name lf-libdec-find -> -1 outcome-invalid }T
\ The decoder's other node kinds and levels of a smart-unfolding body
\ (lib-decode.fs's lbd-ntag-low, lbd-ntag-high, lbd-proj, lbd-sparam and
\ lbd-slchild; the coverage ratchet of 2026-11-20), which no body of the
\ slice has: nodes, levels and keys made here, decoded alone, then given
\ back. A forall is the Pi of its type and body; a natural literal the
\ literal of its digits; a projection of Prod's field 1 the projection of
\ its term, and one whose structure the export lacks (-1) unsupported; a
\ string literal unsupported (plan S5); a sort of the definition's
\ universe parameter 0, and of max of it and zero, the sort of that level.
: made-counts ( -- n l ) elab-nodes slab-count elab-levels slab-count ;
: given-back ( n l -- ) elab-levels slab-cut elab-nodes slab-cut lbd-sun-forget ;
: sdecoded ( xt -- t outcome ) made-counts 2>r lbd-sun-forget execute lbd-snode 2r> given-back ;
\ The outcome, and whether it is ok with t equal to t' (no term read else).
: same-ok ( t outcome t' -- outcome flag ) over ok? if rot same? else drop nip false then ;
: eforall ( -- n )
  elab-node-forall enode 7 ebvar over ['] ed-node-b efield! 8 ebvar over ['] ed-node-c efield! ;
T{ ' eforall sdecoded 7 lbv 8 lbv tpi same-ok -> outcome-ok true }T
: texted-key ( c-addr u tag -- k )
  elab-key-new drop dup elab-key-text-start >r dup elab-text-room drop swap move
  r> dup elab-key-text-end ;
: etexted ( kind tag -- n ) >r enode s" 123" r> texted-key over ['] ed-node-a efield! ;
: elit ( -- n ) elab-node-lit elab-key-lit etexted ;
: estr ( -- n ) elab-node-str elab-key-str etexted ;
: keyed ( xt -- t outcome ) elab-keys-mark 2>r sdecoded 2r> elab-keys-drop ;
T{ ' elit keyed 123 nat-lit same-ok ' estr keyed -> outcome-ok true -1 outcome-unsupported }T
: eproj ( d -- n )
  elab-node-proj enode tuck ['] ed-node-a efield! 1 over ['] ed-node-b efield!
  7 ebvar over ['] ed-node-c efield! ;
: stage-d ( c-addr u -- d ) menv-name menv-lib stage-find 0= abort" whnf.fs: no declaration" ;
: prod-proj ( -- n ) s" Prod" stage-d eproj ;
: foreign-proj ( -- n ) -1 eproj ;
T{ ' prod-proj sdecoded 7 lbv 1 proj same-ok ' foreign-proj sdecoded
   -> outcome-ok true -1 outcome-unsupported }T
: elevel ( a b kind -- l )
  1 elab-levels slab-claim drop tuck ed-level ed-node-kind ! tuck ed-level ed-node-b !
  tuck ed-level ed-node-a ! ;
: esort ( l -- n ) elab-node-sort enode tuck ['] ed-node-a efield! ;
: eparam ( -- l ) 0 0 elab-level-param elevel ;
0 s" u" lf-name-str must constant u-name
create u-names u-name ,
: u-named ( -- ) u-names 1 lbd lbd-snames# ! lbd lbd-snames ! ;
: u-sorted ( xt -- t outcome ) u-named sdecoded ;
: sort-u ( -- n ) eparam esort ;
: sort-max ( -- n ) eparam 0 0 elab-level-zero elevel elab-level-max elevel esort ;
: u-level ( -- l ) u-name lf-level-param must ;
T{ ' sort-u u-sorted u-level sort same-ok -> outcome-ok true }T
T{ ' sort-max u-sorted u-level l0 lf-level-max must sort same-ok -> outcome-ok true }T
\ (The parameter's level refused room, and each heap allocation of the
\ walks refused in turn: full, never another answer.)
: u-pass ( n -- t outcome ) u-named lbd-sun-forget lbd-snode ;
: u-swept ( -- flag flag )
  made-counts 2>r sort-max ['] u-pass 2dup heap-sweep swept? >r
  ['] lf-levels sweep-store-xt ! room-sweep swept? ['] lf-terms sweep-store-xt !
  r> swap 2r> given-back ;
T{ u-swept -> true true }T
\ Binder kinds read from the tier (lf-tier-kinds, S1 §4): id's type
\ {α : Sort u} → α → α gives implicit then default; a slab with room for
\ one kind gives full, that kind kept; each heap allocation refused in
\ turn gives full, never other kinds.
: tier-kinds ( e slab -- n outcome )
  dup >r menv-lib stage-tier swap lf-tier-kinds r> slab-count swap ;
create kinds-slab /slab allot  1 cells 16 kinds-slab slab-init drop
create one-kind /slab allot  1 cells 1 one-kind slab-init drop
: id-type ( -- e ) s" id" stage-d menv-lib staged-type@ ;
: kind@ ( i slab -- kind ) slab-at @ ;
T{ id-type kinds-slab tier-kinds 0 kinds-slab kind@ 1 kinds-slab kind@ -> 2 outcome-ok 1 0 }T
T{ id-type one-kind tier-kinds 0 one-kind kind@ -> 1 outcome-full 1 }T
: kinds-pass ( e -- n outcome ) kinds-slab tier-kinds ;
: kinds-anew ( -- ) kinds-slab sweep-slab-anew ;
: kinds-swept ( -- flag )
  sweep-slabs-xt @ >r ['] kinds-anew sweep-slabs-xt ! id-type ['] kinds-pass heap-sweep swept?
  r> sweep-slabs-xt ! ;
T{ kinds-swept -> true }T
\ ---- Stale leaves: after the contexts are emptied, every metavariable
\ and free variable made before is invalid.
lf-mctx-reset
T{ ?n lf-whnf-core ?n fk app lf-whnf-core ?n lf-whnf-stuck
   -> -1 outcome-invalid -1 outcome-invalid false outcome-invalid }T
lf-lctx-reset
T{ fk lf-whnf-core fk fa app lf-whnf-core -> -1 outcome-invalid -1 outcome-invalid }T
\ The fed input as loading left it: everything above wrote only above
\ its marks (S1 §1, trust point 3).
T{ lf-input-intact? -> true }T

bye
