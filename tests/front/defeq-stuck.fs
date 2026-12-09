\ Unit tests of getStuckMVar? complete (simp batch 2, task S;
\ src/front/whnf.fs's lf-meta-stuck-mvar) and of isDefEqOnFailure's use
\ of it (src/front/defeq.fs's de-stuck-mvar), over the Init slice with
\ the variables of tests/front/defeq-cases.fs: each arm of Lean's
\ getStuckMVar? (WHNF.lean:295-377) found, none and unsupported -- a
\ metavariable, an application with one at its head, a recursor, a
\ quotient's lift and ind, a projection, a class's projection function
\ (its instance by whnf, then its explicit arguments in order, each a
\ whole term again), any other head; every failure: invalid, exhausted
\ (the budget), a part's whnf failing, no data, full (each heap
\ allocation and each slot of the waiting arguments refused in turn,
\ never another answer); the whnf of parts at the configured
\ transparency; isDefEq answers that were unsupported before (false and
\ the stuck signal). tests/front/check_defeq.py compares those with
\ pinned Lean's. Every T{ }T checks the data stack's depth.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ./defeq-cases.fs

: gs ( e -- mvar true outcome | false outcome ) lf-meta-stuck-mvar ;
: ofnat-of ( n inst -- t ) >r >r l0 1 s" OfNat.ofNat" cn nat app r> app r> app ;
: inn ( n -- t ) 0 s" instOfNatNat" cn swap app ;
: recm ( major -- t ) >r rec fm app fz app fs app r> app ;
: add-of ( alpha inst a b -- t ) >r >r >r >r l0 1 s" Add.add" cn r> app r> app r> app r> app ;
0 s" instAddNat" cn constant inst-add
: eq-rec ( major -- t ) >r lv1 lv1 2 s" Eq.rec" cn nat app fa app fm app fx app fa app r> app ;
: idn ( t -- t' ) nat 0 bv lam swap app ;   \ (fun y => y) t
: lift5 ( -- t ) lv1 lv1 2 s" Quot.lift" cn nat app fx app nat app fs app fb app ;
: ind4 ( -- t ) lv1 1 s" Quot.ind" cn nat app fx app fm app fs app ;
: qmk ( a -- t ) >r lv1 1 s" Quot.mk" cn nat app fx app r> app ;
: pairp ( a b -- t ) >r >r l0 l0 2 s" Prod.mk" cn nat app nat app r> app r> app ;
: unknown ( -- t ) 0 s" motive" menv-part lf-name-generation @ lv-pairs 0 lf-cref-new must
  lf-cterm-new must drop ;
: to-byte ( t -- t' ) 0 s" List.toByteArray" cn swap app ;
\ fy := ?n, a let variable whose value is a metavariable; ?w := ?h; the
\ delayed-assigned ?d (pending ?n, over x).
nat ?n lf-lctx-let made in-view constant fy
nat mv-natural lf-mvar-new made constant ?w   0 ?w ?h lf-mvar-assign made drop
nat mv-natural lf-mvar-new made constant ?d
0 fx lf-delay-fvar made drop  0 ?d ?n 1 lf-mvar-delay made drop
lf-defeq-elab lf-defeq-flags!

\ ---- A metavariable: itself; an assigned one's value looked at (?f :=
\ fun y => s y: none; ?w := ?h: ?h); a delayed-assigned one stays
\ (instantiateMVars leaves it): itself, alone or applied.
T{ ?n gs ?f gs ?w gs -> ?n true outcome-ok false outcome-ok ?h true outcome-ok }T
T{ ?d gs ?d fk app gs -> ?d true outcome-ok ?d true outcome-ok }T
\ ---- An application with a metavariable at its head: the head when it
\ stays one after instantiateMVars, else the instantiated term (?f k is
\ s k: none; ?w k is ?h k: ?h).
T{ ?n fk app gs ?f fk app gs ?w fk app gs
   -> ?n true outcome-ok false outcome-ok ?h true outcome-ok }T
\ ---- A recursor (isRecStuck?): its major premise's whnf looked at: ?n,
\ (fun y => y) ?n, fy (zetaDelta), each stuck on ?n; Nat.succ ?n and
\ Nat.succ (Nat.succ ?n) constructors: none; a K-like recursor (Eq.rec)
\ none; fewer arguments than the major premise's place: none.
T{ ?n recm gs ?n idn recm gs fy recm gs
   -> ?n true outcome-ok ?n true outcome-ok ?n true outcome-ok }T
T{ succ ?n app recm gs succ succ ?n app app recm gs ?h eq-rec gs rec ?n app gs
   -> false outcome-ok false outcome-ok false outcome-ok false outcome-ok }T
\ ---- A quotient (isQuotRecStuck?): Quot.lift's argument 5 and Quot.ind's
\ 4 by whnf; Quot.mk and Quot none; a lift with fewer arguments none.
T{ lift5 ?n idn app gs ind4 ?n app gs -> ?n true outcome-ok ?n true outcome-ok }T
T{ ?n qmk gs lv1 1 s" Quot" cn nat app ?n app gs lv1 lv1 2 s" Quot.lift" cn nat app ?n app gs
   -> false outcome-ok false outcome-ok false outcome-ok }T
\ ---- A projection, alone or applied: its structure's whnf looked at.
T{ ?q 0 proj gs ?q idn 0 proj fk app gs -> ?q true outcome-ok ?q true outcome-ok }T
T{ fa ?n pairp 0 proj gs fa ?n pairp 0 proj fk app gs -> false outcome-ok false outcome-ok }T
\ ---- A class's projection function (getProjectionFnInfo? fromClass):
\ its instance's whnf first (a metavariable, one reached by whnf), then
\ its explicit arguments in order, each a whole term again (issue 1408):
\ OfNat.ofNat Nat ?n (instOfNatNat ?n), the Init harness's case, whose
\ instance is a constructor; a recursor's major premise, a nested class
\ projection, a projection; the second when the first has none (?f k);
\ none when only an implicit argument holds one; Array.toList (a
\ projection function of no class) none; Add.add short of its instance:
\ its explicit arguments alone.
T{ nat ?q fk fk add-of gs nat ?q idn fk fk add-of gs ?n ?n inn ofnat-of gs
   -> ?q true outcome-ok ?q true outcome-ok ?n true outcome-ok }T
T{ nat inst-add fk ?n add-of gs nat inst-add ?n ?h add-of gs nat inst-add ?n recm fk add-of gs
   -> ?n true outcome-ok ?n true outcome-ok ?n true outcome-ok }T
T{ nat inst-add nat inst-add ?h fk add-of fk add-of gs nat inst-add ?q 0 proj fk add-of gs
   -> ?h true outcome-ok ?q true outcome-ok }T
T{ nat inst-add ?f fk app ?h add-of gs ?n inst-add fk fk add-of gs
   -> ?h true outcome-ok false outcome-ok }T
T{ l0 1 s" Array.toList" cn nat app ?n app gs l0 1 s" Add.add" cn ?n app gs
   -> false outcome-ok false outcome-ok }T
\ An argument past the data's binder kinds (getFunInfo reduces the type
\ further): one that may reach a metavariable waits, unsupported when no
\ earlier one is stuck; one that reaches none (fk) is passed.
T{ nat inst-add fk fk add-of ?n app gs nat inst-add ?h fk add-of ?n app gs
   -> false outcome-unsupported ?h true outcome-ok }T
T{ ?n inst-add fk fk add-of fk app gs -> false outcome-ok }T
\ ---- Any other head: none -- a constructor, a constant no declaration
\ has, a free variable, a lambda, a definition that is no projection
\ function (Nat.add), one named S.toP of a known hint other than abbrev
\ (List.toByteArray: no auxiliary parent projection), a constant alone;
\ an annotation is looked through.
T{ succ ?n app gs unknown ?n app gs fk ?n app gs ?n idn gs
   -> false outcome-ok false outcome-ok false outcome-ok false outcome-ok }T
T{ 0 s" Nat.add" cn ?n app fk app gs ?n to-byte gs nat gs
   -> false outcome-ok false outcome-ok false outcome-ok }T
T{ ?n lf-annot-match lf-annot made gs -> ?n true outcome-ok }T
\ Without a metavariable (a let variable's value may hold one: Lean's
\ hasExprMVar does not look) a definition or a theorem has none; a
\ theorem not named S.toP (Eq.symm) none; one so named (gs-thm, white-box
\ with BitVec.toFin's declaration) unsupported: the auxiliary parent
\ projection to a Prop is a theorem.
T{ 0 s" Nat.add" cn fy app fk app gs lv1 1 s" Eq.symm" cn nat app fy app gs
   lv1 1 s" Eq.symm" cn nat app ?n app gs -> false outcome-ok false outcome-ok false outcome-ok }T
T{ ws-todo slab-clear ?n s" BitVec.toFin" menv-decl gs-thm -> false outcome-unsupported }T
T{ ?n s" BitVec.toFin" menv-decl lf-kind-theorem gs-plain -> false outcome-unsupported }T
\ A class projection without a metavariable, its instance a let variable
\ whose value is ?n: none (Lean's hasExprMVar test comes first).
T{ nat fy fk fk add-of gs -> false outcome-ok }T
\ gs-class (white-box) of a definition without a projection's numParams:
\ no instance looked at, its explicit arguments waiting first to last.
T{ ws-todo slab-clear 0 s" Nat.add" cn ?n app fk app wc-args lf-meta-spine 2drop
   s" Nat.add" menv-decl gs-class ws-todo slab-pop ws-todo slab-pop ws-todo slab-count
   -> false outcome-ok ?n fk 0 }T
\ An auxiliary parent projection maybe (gs-aux?, white-box): a name S.toP
\ with hints abbrev (BitVec.toFin's), not one of another hint
\ (UInt32.toNat) or name (Nat.add); for a definition that is no
\ projection function (gs-fn?), its refusal and its none.
T{ s" BitVec.toFin" menv-decl gs-aux? s" UInt32.toNat" menv-decl gs-aux?
   s" Nat.add" menv-decl gs-aux? -> true false false }T
T{ ws-todo slab-clear s" BitVec.toFin" menv-decl false gs-fn? s" Nat.add" menv-decl false gs-fn?
   ws-todo slab-count -> false outcome-unsupported false outcome-ok 0 }T

\ ---- Failures: no term (a loose bound variable reaches none: Lean's
\ none); the budget spent before a step and in a part's whnf; a part's
\ whnf that fails (?d k's delayed head, unsupported); without the data
\ (no stage), a class projection's facts unsupported (gs-proj-fn
\ white-box past lf-menv-proj-fn?'s same answer).
T{ -1 gs 0 lf-term-bvar must gs -> false outcome-invalid false outcome-ok }T
T{ 0 lf-meta-budget! ?n gs 1 lf-meta-budget! ?n recm gs lf-meta-default-budget lf-meta-budget!
   -> false outcome-exhausted false outcome-exhausted }T
T{ ?d fk app recm gs -> false outcome-unsupported }T
T{ 0 lf-menv-stage! nat inst-add fk ?n add-of gs s" Add.add" menv-decl gs-proj-fn
   menv-lib lf-menv-stage! -> false outcome-unsupported outcome-unsupported no-result }T
\ Resources: each heap allocation refused in turn (the spine's, the
\ waiting arguments' and the walks' slabs given back first), and each
\ slot of ws-todo: full, or the same answer, never another.
: gs-slabs ( -- ) ws-todo sweep-slab-anew wc-args sweep-slab-anew wc-margs sweep-slab-anew ;
' gs-slabs sweep-slabs-xt !
: gs-ans ( e -- x outcome ) gs ok-then? 0= if -2 swap exit then if else -3 then outcome-ok ;
T{ nat inst-add nat inst-add ?h fk add-of fk add-of ' gs-ans heap-sweep swept? -> true }T
T{ ?n inst-add fk fk add-of fk app ' gs-ans heap-sweep swept? -> true }T
T{ ?n ?n inn ofnat-of ' gs-ans heap-sweep swept? -> true }T
T{ ?f fk app recm ' gs-ans heap-sweep swept? -> true }T
' ws-todo sweep-slab-xt !
T{ nat inst-add fk fk ?h fk app app add-of ' gs-ans slab-sweep swept? -> true }T
' noop sweep-slabs-xt !

\ ---- isDefEq (defeq.fs's de-stuck-mvar, at the activation's
\ transparency): OfNat.ofNat Nat ?o (instOfNatNat ?o) at reducible is
\ stuck on the synthetic opaque ?o (no synthPending, no hint): false on
\ either side, the stuck signal one depth deeper under isDefEqStuckEx;
\ Nat.rec over (fun y => y) ?o the same (check_defeq.py, pinned Lean's).
: red ( t s -- flag outcome ) lf-tr-reducible lf-defeq-mode! lf-meta-defeq
  lf-tr-default lf-defeq-mode! ;
: rec-o ( -- t ) rec nat nat lam app fz app nat nat 0 bv lam lam app ?o idn app ;
T{ ?o ?o inn ofnat-of fk red fk ?o ?o inn ofnat-of red
   -> false outcome-ok false outcome-ok }T
T{ rec-o fk red rec-o fk lf-meta-defeq -> false outcome-ok false outcome-ok }T
: dstuck ( t s -- flag outcome )
  lf-defeq-elab lf-defeq-stuck or lf-defeq-flags! false lf-mctx-depth{ drop >r
  lf-meta-defeq r> }lf-mctx-depth drop lf-defeq-elab lf-defeq-flags! ;
T{ rec-o fk dstuck -> false lf-meta-stuck }T
\ The budget refused at each step in turn: exhausted (in getStuckMVar?
\ among them, which aborts the comparison), else the answer, never
\ another.
: budget-at ( k -- flag outcome )
  lf-meta-budget! ?o ?o inn ofnat-of fk red lf-meta-default-budget lf-meta-budget! ;
: budget-ok? ( flag outcome -- flag )
  dup outcome-exhausted = if 2drop true else outcome-ok = swap 0= and then ;
: budget-sweep ( -- flag ) true 80 1 do i budget-at budget-ok? and loop ;
T{ budget-sweep -> true }T

bye
