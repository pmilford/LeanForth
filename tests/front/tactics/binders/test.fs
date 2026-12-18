\ Unit tests of binders inside terms (statement slice B: the binder kinds
\ of src/front/syntax.fs, the closers and arities of src/front/reader.fs,
\ src/front/elab-binders.fs, and their callers in elab-term.fs,
\ elab-app.fs, elab-decl.fs, telescope.fs and infer.fs), over the S2
\ slice in an authoring run, by the classes of docs/development/
\ TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: forall, fun, ∃ and the arrow elaborated, a function's
\    binder applied (its arity and kinds as written); each refusal: 521
\    and 522 (Lean's instance binder checks), 523 (a binder named _),
\    524 (∃ over a binder not explicit), 13 (no binder to close), 3 (a
\    function binder short of values), 58 (∀ in kernel form), 133 (a fun
\    against a pi, an implicit lambda), 139 (fun as an application's
\    head, a default instance under a binder);
\ 2. malformed input: a binder node's kinds read past its pis, a fun
\    read as a pi, a kind past the last binder;
\ 3. stack effects (each T{ }T checks the depth);
\ 4. workflows: theorems run as text, with by-intro: on forall goals;
\ 5. resources: every heap allocation and every local's record refused
\    in turn over whole theorems with each construct, and room for j
\    term or level records over each construct alone: the answer or
\    full, never another;
\ 6. state: a refused binder leaves the next declaration as before;
\ 7. regression pins: a b c -> -> is a → (b → c), a b -> c -> is
\    (a → b) → c; ∃'s fun gets Exists' argument type.
\ The terms are checked node for node with pinned Lean by check.py.
\ Nothing here accepts a theorem: only the kernel's check does.
require ../../../support/tester.fs
include ../../../support/heap-watch.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/s2-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/s2-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
s" axiom here Prop end here" lf-author-text drop   \ lfa-this: a declaration

\ ---- syntax.fs: binder nodes made directly.
: node ( kind -- node ) 0 syn-new 0= abort" binders test: no node" ;
: bnd ( kind -- binder ) syn-k-binder node swap syn-b! syn-k-hole node syn-c! ;
: around ( binder body kind -- node ) node rot syn-b! swap syn-c! ;
: arrow ( dom rng -- node ) syn-k-arrow node rot syn-b! swap syn-c! ;
: hole ( -- node ) syn-k-hole node ;
lf-binder-implicit bnd hole syn-k-forall around constant n-all
lf-binder-default bnd hole syn-k-fun around constant n-fun
hole hole arrow constant n-arrow
lf-binder-instance bnd n-arrow syn-k-forall around constant n-deep
T{ n-all syn-binder? n-fun syn-binder? n-arrow syn-binder? -> true true true }T
T{ hole syn-binder? lf-binder-default bnd syn-binder? -> false false }T
T{ n-all syn-pi? n-arrow syn-pi? n-fun syn-pi? -> true true false }T
T{ n-arrow syn-pi-kind@ n-all syn-pi-kind@ -> lf-binder-default lf-binder-implicit }T
\ 2. A pi's kinds as written, k binders in: past the last, or on a fun or
\ a hole, none.
T{ n-deep 0 syn-pi-kind n-deep 1 syn-pi-kind -> lf-binder-instance true lf-binder-default true }T
T{ n-deep 2 syn-pi-kind n-fun 0 syn-pi-kind hole 0 syn-pi-kind -> false false false }T
\ 5. Each construct elaborated alone (no expected type), with room for j
\ more term records, then j more level records, j = 0, 1, ..: the
\ answer or full, never another (a refusal inside a binder's scope).
: cnode ( c-addr u -- node ) lfn-root-const syn-k-const node swap syn-a! ;
: bind ( name kind type -- binder ) syn-k-binder node swap syn-c! swap syn-b! swap syn-a! ;
: nat-bind ( kind -- binder ) s" n" lfa-intern swap s" Nat" cnode bind ;
: alone ( node -- term outcome ) -1 lf-elab-term ;
lf-binder-default nat-bind s" True" cnode syn-k-forall around constant s-forall
lf-binder-default nat-bind s" True" cnode syn-k-fun around constant s-fun
lf-binder-instance nat-bind s" True" cnode syn-k-forall around constant s-class
s" Nat" cnode s" True" cnode arrow constant s-arrow
\ Instance binders' parameters (Lean's checkLocalInstanceParameters):
\ ∀ [d : ∀ p : Prop, Decidable p], True, p used past its binder; ∀ [d :
\ ∀ [e : Decidable True], Decidable True], True, an instance parameter
\ unused (Lean goes on; LeanForth cannot trust a shared pi's kind: not
\ supported yet). An implicit fun against its pi (blockImplicitLambda):
\ the binder's type propagated from the expected type's domain. With
\ outParam (reducible) around the class, the binder's type and the
\ expected type, each is unfolded first (whnf, isDefEq, isClass?'s
\ expensive path).
: prop ( -- node ) syn-k-sort node -1 syn-a! ;
: var ( type c-addr u -- node ) lfa-intern syn-k-var node swap syn-a! swap syn-b! ;
: app1 ( fn arg -- node ) syn-k-app node rot syn-a! 1 syn-b! syn-k-arg node rot syn-a! drop ;
: dec ( arg -- node ) s" Decidable" cnode swap app1 ;
: inst-all ( type -- node ) s" d" lfa-intern lf-binder-instance rot bind s" True" cnode
  syn-k-forall around ;
s" p" lfa-intern lf-binder-default prop bind  prop s" p" var dec  syn-k-forall around
  inst-all constant s-param
s" e" lfa-intern lf-binder-instance s" True" cnode dec bind  s" True" cnode dec
  syn-k-forall around inst-all constant s-unused
0 lf-binder-default s" Nat" cnode bind s" True" cnode syn-k-forall around constant s-anon
lf-binder-implicit nat-bind s" Nat" cnode syn-k-forall around alone drop constant impl-pi
lf-binder-implicit nat-bind s" Nat" cnode s" n" var syn-k-fun around constant s-impl-fun
: against ( node -- term outcome ) impl-pi lf-elab-term ;
: outp ( node -- node ) s" outParam" cnode swap app1 ;
lf-binder-implicit nat-bind s" Nat" cnode syn-k-forall around outp alone drop constant out-pi
s" n" lfa-intern lf-binder-implicit s" Nat" cnode outp bind s" Nat" cnode s" n" var
  syn-k-fun around constant s-out-fun
: against-out ( node -- term outcome ) out-pi lf-elab-term ;
s" True" cnode dec outp inst-all constant s-out-class
T{ s-param alone nip s-unused alone nip s-anon alone nip s-impl-fun against nip
   -> outcome-ok outcome-unsupported outcome-unsupported outcome-ok }T
T{ s-out-fun against-out nip s-out-class alone nip -> outcome-ok outcome-ok }T
T{ s-impl-fun against drop lf-term-tag@ -> lf-tag-lam }T
: room? ( node -- flag ) ['] alone room-sweep swept? ;
: rooms ( -- 9flags ) s-forall room? s-fun room? s-class room? s-arrow room?
  s-param room? s-unused room? s-out-class room? s-impl-fun ['] against room-sweep swept?
  s-out-fun ['] against-out room-sweep swept? ;
T{ rooms -> true true true true true true true true true }T
' lf-levels sweep-store-xt !
T{ rooms -> true true true true true true true true true }T
' lf-terms sweep-store-xt !
\ Every heap allocation refused in turn (a walk's tables, made each run).
T{ s-param ' alone heap-sweep swept? s-impl-fun ' against heap-sweep swept? -> true true }T
\ 2. A pi with no binder kind recorded (made here, not elaborated): an
\ instance perhaps, so an unused parameter there is not supported yet.
: term-of ( c-addr u -- term ) cnode alone drop ;
T{ s" True" term-of s" Nat" term-of lf-term-pi swap dup lf-binder-of swap eb-maybe-instance?
   -> true false true }T

\ ---- 1, 4. Theorems as text: each construct, each refusal.
: thm ( c-addr u -- code ) lf-author-begin lf-author-text drop lf-author-code ;
: ran ( c-addr u -- code ) s" by-rfl" tactic-ran ;
T{ s" Nat explicit: n  n 0 + n =  forall" s" by-intro: n by-rfl" tactic-ran -> 0 }T
T{ s" Nat explicit: a  Nat explicit: b  a b =  b a =  →  ∀ ∀"
   s" by-intro: a by-intro: b by-intro: h ' h Eq.symm by-exact" tactic-ran -> 0 }T
T{ s" Nat explicit: x  x 1 +  fun  Nat explicit: y  y 1 +  λ  =" ran -> 0 }T
T{ s" Nat implicit: n  n  fun  Nat implicit: m  m 0 +  fun  =" ran -> 0 }T
T{ s" theorem t Nat explicit: x  x x + 4 =  ∃ := << 2 rfl >> end t" thm -> 0 }T
\ A function's binder takes one value per arrow and explicit forall, as
\ written; an implicit one is filled (its kind read from the type as
\ written, elab-app.fs's ea-written-kind).
T{ s" Nat Nat Nat -> -> explicit: g  1 2 g  1 2 g =" ran -> 0 }T
T{ s" theorem t Nat explicit: n n 0 + n = forall explicit: h 5 0 + 5 = := 5 h end t" thm -> 0 }T
T{ s" theorem t Nat implicit: n n n = forall explicit: h 3 3 = := h end t" thm -> 0 }T
T{ s" Nat Nat -> explicit: f  f 0 =" ran -> 3 }T
\ A relation as a binder's type takes no value (a Prop): h is h. Its
\ numerals' type left to a default instance is not supported yet there
\ (139).
T{ s" theorem t Nat explicit: n n 0 = explicit: h n 0 = := h end t" thm -> 0 }T
T{ s" theorem t 0 0 = explicit: h 0 0 = := h end t" thm -> 139 }T
\ Lean's instance binder checks: no class (521), a parameter with no
\ forward dependency (522).
T{ s" Nat instance: i  i i =  forall" ran -> 521 }T
T{ s" Prop explicit: p  Nat p Decidable -> instance: d  p p =  forall forall" ran -> 522 }T
T{ s" Prop explicit: p  p Decidable instance: d  p p =  forall forall explicit: h ' h ' h ="
   ran -> 0 }T
\ The binder's own refusals: _ (523), ∃ over an implicit one (524), no
\ binder to close (13), ∀ in kernel form (58).
T{ s" Nat explicit: _  True  forall" ran -> 523 }T
T{ s" Nat explicit: _  True  fun  Nat explicit: _ True fun =" ran -> 523 }T
T{ s" Nat implicit: x  x x =  ∃" ran -> 524 }T
T{ s" Nat explicit: n  n n =  forall  forall" ran -> 13 }T
T{ s" kernel-form axiom k Prop explicit: p p ∀ end k" thm -> 58 }T
\ A fun against a pi of an explicit binder makes no implicit lambda
\ (Lean's useImplicitLambda; simp batch 7, before it 133): accepted, as
\ Lean. Not supported yet: fun or forall as an application's head (139).
T{ s" theorem t Nat explicit: n n n = forall := Nat explicit: n rfl fun end t" thm -> 0 }T
\ A fun over an implicit binder makes no implicit lambda (Lean's
\ blockImplicitLambda): elaborated against the pi, as Lean.
T{ s" theorem t Nat implicit: n n n = forall := Nat implicit: n rfl fun end t" thm -> 0 }T
\ A fun against no pi: nothing propagated, then ensureHasType and mkCoe's
\ CoeT search (front/coerce.fs), which meets an instance this slice
\ leaves out (119), never a mismatch from incomplete data (pinned Lean,
\ with all of Init: "Type mismatch", LeanForth's 221).
T{ s" theorem t True := Nat explicit: x x fun end t" thm -> 119 }T
T{ s" Nat explicit: x  x  fun  0 $  0 =" ran -> 139 }T
\ 2. A head that is no name, no hole and no binder (a numeral applied):
\ malformed (76); a binder node alone, outside a forall or fun, is no
\ term (invalid); with no binder visit installed, a binder node is not
\ supported (elab-term.fs's default).
T{ s" 0 1 $  0 =" ran -> 76 }T
T{ lf-binder-default bnd alone nip -> outcome-invalid }T
T{ n-all -1 et-no-binders 2drop nip -> outcome-unsupported }T
\ A default instance for a type reverted over the binder (task B's
\ lambda inference keeps the metavariable): Nat, as Lean's ∀ k, 0 = 0.
T{ s" Nat explicit: k  0 0 =  forall" s" by-intro: k by-rfl" tactic-ran -> 0 }T
\ 7. The arrow as written: p q p → → is p → (q → p), p q → q → is
\ (p → q) → q (the third pi's domain a pi or not).
: third-pi ( -- pi ) lf-author-count 1- lf-author-decl lf-fdecl-type @
  lf-term-second@ lf-term-second@ ;
T{ s" Prop explicit: p Prop explicit: q p q p → →" s" by-intro: a by-intro: b ' a by-exact"
   tactic-ran third-pi lf-term-first@ lf-term-pi? -> 0 false }T
T{ s" theorem t Prop explicit: p Prop explicit: q p q → q → := by by-sorry end t" thm drop
   third-pi lf-term-first@ lf-term-pi? -> true }T
\ 6. A refusal inside a binder's body leaves the next declaration as
\ before: the view and the binder scopes put back.
T{ s" Nat explicit: n  n n =  forall  forall" ran s" Nat explicit: n  n 0 + n =  forall"
   s" by-intro: n by-rfl" tactic-ran -> 13 0 }T
T{ s" Nat instance: i  i i =  forall" ran s" Nat explicit: x  x x =  forall"
   s" by-intro: x by-rfl" tactic-ran -> 521 0 }T
lf-tac-forget

\ ---- 5. Resources: whole theorems, every heap allocation refused in
\ turn: the answer or full, never another answer.
: t-forall ( x -- code outcome )
  drop s" Prop explicit: a  a a →  ∀" s" by-intro: a by-intro: h ' h by-exact" text-full ;
: t-fun ( x -- code outcome )
  drop s" Nat explicit: x  x 1 +  fun  Nat explicit: y  y 1 +  λ  =" s" by-rfl" text-full ;
: t-fn ( x -- code outcome )
  drop s" Nat Nat → explicit: f  Nat explicit: n  n f n f =  forall"
  s" by-intro: n by-rfl" text-full ;
: t-class ( x -- code outcome ) drop s" Nat instance: i  i i =  forall" s" by-rfl" text-full ;
T{ 0 ' t-forall heap-sweep swept? -> true }T
T{ 0 ' t-fun heap-sweep swept? -> true }T
T{ 0 ' t-fn heap-sweep swept? -> true }T
T{ 0 ' t-class heap-sweep swept? -> true }T
\ Every local's record refused in turn (each text empties lv-locals at
\ its start): the answer or full.
' lv-locals sweep-slab-xt !
T{ 0 ' t-forall slab-sweep swept? 0 ' t-fun slab-sweep swept? -> true true }T
T{ 0 ' t-fn slab-sweep swept? -> true }T
\ Every application's record refused in turn (f applied: its head a
\ variable, its kinds as written).
' ea-acts sweep-slab-xt !
T{ 0 ' t-fn slab-sweep swept? -> true }T
lf-tac-forget
\ elab-app.fs's ea-closed? (statement review B, M1): whether a type has
\ no loose bound variable; a walk refused gives false and the refusal,
\ the caller's cells kept (an invalid term here; the heap below).
T{ 111 -7 ea-closed? lf-elab-error-reset -> 111 false outcome-invalid }T
: mvar-pi ( -- t ) s" Nat" term-of dup mv-natural lf-mvar-new drop lf-term-pi drop ;
mvar-pi constant m-pi
: bvar0 ( -- t ) 0 lf-term-bvar 0= abort" binders test: no bvar" ;
T{ m-pi ea-closed? bvar0 ea-closed? -> true outcome-ok false outcome-ok }T
\ A type whose word gives its range is answered with no walk and no
\ allocation; one without a word (a concrete Sort inside) is walked.
: csort-pi ( -- t ) 0 lf-term-sort drop dup mv-natural lf-mvar-new drop lf-term-pi drop ;
T{ m-pi ' ea-closed? heap-sweep csort-pi ' ea-closed? heap-sweep swept? -> 0 0 true }T
.( binders test.fs: all tests passed) cr
bye
