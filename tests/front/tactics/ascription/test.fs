\ Unit tests of type ascriptions and string literals (statement slice C:
\ syntax.fs's syn-k-ascription and syn-k-str, reader.fs's : and s",
\ elab-binders.fs's ascription visit, elab-term.fs's string literal,
\ blockImplicitLambda and 127's message, infer.fs's literal type and
\ author/export.fs's strVal record), over the S2 slice in an authoring
\ run, by the classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: (e : T) and "text" elaborated and accepted (a numeral at
\    its ascribed type, a hole as the type, a type ascribed in a binder);
\    each refusal: 525 (no closing quote), 526 (a backslash), 119 (a
\    mismatch: the coercion's search meets an instance the slice lacks;
\    131 before batch 13), 127 (a numeral ascribed a proposition, its
\    type shown), 130 (a type that is no sort), 119 (an instance the
\    slice lacks), 3 (: short of values), 58 (: in kernel form);
\ 2. malformed input: an ascription node whose type is a numeral;
\ 3. stack effects (each T{ }T checks the depth);
\ 4. workflows: theorems run as text with a tactic, and as a term proof;
\ 5. resources: every heap allocation refused in turn over whole
\    theorems, room for j term or level records over each construct
\    alone: the answer or full, never another;
\ 6. state: a refused ascription (its type, or after it) leaves the next
\    declaration as before (the pending list put back);
\ 7. regression pins: an ascription is no implicit lambda's place; a
\    variable whose type is ascribed takes its type's arguments.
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

\ 1, 4. The literal reaches the kernel as lean4export writes one, one
\ record (author/export.fs's lfx-str, as the command line writes them:
\ lf-author-export-reached; first, before any sweep has rolled stores
\ back, so that the names' audit passes).
variable str-lines
: str-sink ( c-addr u -- outcome )
  s\" \"strVal\":\"zq\"" search nip nip if 1 str-lines +! then outcome-ok ;
: str-text ( -- c-addr u ) s\" theorem t s\" zq\" s\" zq\" = := rfl end t" ;
T{ lf-author-begin str-text lf-author-text drop lf-author-code -> 0 }T
T{ 0 str-lines ! ' str-sink lf-author-export-reached str-lines @ 0> -> outcome-ok true }T

\ ---- syntax.fs: the two kinds, made directly.
: node ( kind -- node ) 0 syn-new 0= abort" ascription test: no node" ;
: cnode ( c-addr u -- node ) lfn-root-const syn-k-const node swap syn-a! ;
: num ( n -- node ) syn-k-num node swap syn-a! ;
: ascribe ( e T -- node ) syn-k-ascription node rot syn-b! swap syn-c! ;
: str ( c-addr u -- node ) lf-str-new nip drop syn-k-str node swap syn-a! ;
: alone ( node -- term outcome ) -1 lf-elab-term ;
0 num s" Int" cnode ascribe constant s-int
syn-k-hole node s" Nat" cnode ascribe constant s-hole
s" ab" str constant s-ab
s" ab" str s" String" cnode ascribe constant s-ab-string
T{ s-int syn-ascription? s-int syn-hole? syn-k-hole node syn-ascription? -> true false false }T
\ 7. blockImplicitLambda: a hole, an ascription; not a numeral.
T{ s-hole et-blocked? s-int et-blocked? 0 num et-blocked? -> true true false }T
\ 1. Each alone: its outcome; a string literal's type is String
\ (Literal.type), the term the reader made itself.
: same? ( a b -- flag ) lf-meta-eqv drop ;
: type-of ( node -- type ) alone drop lf-infer drop lf-instantiate-mvars drop ;
: string ( -- t ) lf-meta-string drop ;
T{ s-int alone nip s-hole alone nip s-ab alone nip s-ab-string alone nip
   -> outcome-ok outcome-ok outcome-ok outcome-ok }T
T{ s-ab dup alone drop swap syn-a@ = s-ab type-of string same? -> true true }T
T{ s-ab-string type-of string same? s-int type-of s" Int" cnode alone drop same? -> true true }T
\ 2. A numeral as the type: elabType's numeral against Sort ?u, whose
\ OfNat the slice cannot refute (119), never accepted.
T{ 0 num 1 num ascribe alone nip -> outcome-unsupported }T

\ ---- 5. Room for j more term, then level, records over each alone, its
\ metavariables instantiated (each run makes new ones); the literal alone
\ makes none.
: closed ( node -- term outcome ) alone ['] lf-instantiate-mvars ok-apply ;
: room? ( node -- flag ) ['] closed room-sweep swept? ;
: rooms ( -- 2flags ) s-int room? s-ab-string room? ;
T{ rooms -> true true }T
' lf-levels sweep-store-xt !
T{ rooms -> true true }T
' lf-terms sweep-store-xt !
T{ s-ab ' closed room-sweep -> 0 0 }T
T{ s-int ' closed heap-sweep swept? s-ab-string ' closed heap-sweep swept? -> true true }T

\ ---- 1, 4. Theorems as text: each construct, each refusal.
: thm ( c-addr u -- code ) lf-author-begin lf-author-text drop lf-author-code ;
: ran ( c-addr u -- code ) s" by-rfl" tactic-ran ;
T{ s" 0 Int :  0 =" ran s" Nat explicit: n  n Nat :  n =" ran -> 0 0 }T
T{ s" 0 _ :  0 =" ran s" 0 Nat :  Nat :  0 =" ran -> 0 0 }T
T{ s" theorem t Prop explicit: p p explicit: h h p : h = := rfl end t" thm -> 0 }T
T{ s\" s\" ab\" s\" ab\" =" ran s\" s\" ∀α β\" String :  s\" ∀α β\" =" ran -> 0 0 }T
T{ s\" s\" \" s\" \" =" ran -> 0 }T
\ 7. A variable whose type is ascribed takes its type's arguments.
T{ s" Nat Type :  explicit: x  x x =" ran s" Nat Nat -> Type :  explicit: f  0 f 0 f =" ran
   -> 0 0 }T
\ The refusals: no closing quote (525), a backslash (526), a mismatch
\ (Lean's coercion, whose search here meets an instance the slice lacks,
\ 119; on Init none, Lean's type mismatch, 221; 131 before batch 13), a
\ numeral ascribed a proposition (127), a type that is no sort (130),
\ OfNat Bool 5 (119: the slice), : short of values (3), : in kernel form
\ (58).
T{ s\" s\" ab" ran s\" s\" a\\b\" s\" a\\b\" =" ran -> 525 526 }T
T{ s" Nat explicit: n  n Bool :  n Bool :  =" ran s" 0 True :  True.intro =" ran -> 119 127 }T
T{ s" 0 True.intro :  0 =" ran s" 5 Bool :  5 Bool :  =" ran -> 130 119 }T
T{ s" 0 :  0 =" ran s" kernel-form axiom k Prop explicit: p p p : end k" thm -> 3 58 }T
\ The ascribed type's instance problems are postponed (withSynthesize's
\ postpone := .yes, BuiltinNotation.lean:430): Add ?α in _ _ + _ = stays
\ pending for e and the expected type to settle, as in Lean, which accepts
\ theorem t : 0 + 0 = 0 := (rfl : _ + _ = _); so does LeanForth since simp
\ batch 2's unifier (its term pinned Lean's: as_holes_sum, check.py), never
\ stopping at the ascription (postpone := .no would answer the stuck
\ problem there).
T{ s" theorem t 0 0 + 0 = := rfl _ _ + _ = : end t" thm -> 0 }T
\ 127 shows the expected type, as Lean's indentExpr, then " : Prop".
: detail ( -- c-addr u ) 0 lfa-detail slab-at lfa-detail slab-count ;
T{ s" 0 True :  True.intro =" ran detail s"   True : Prop" search nip nip -> 127 true }T
\ A numeral ascribed a type of Sort u: Lean's "universe polymorphic and
\ may be a proposition" (128).
T{ s" universe u u Sort explicit: a  a explicit: x  x 0 a :  =" ran -> 128 }T
\ 2. A broken expected type (no term of the store): invalid, nothing left.
T{ lf-term-count @ 100 + et-numeral-error -> outcome-invalid }T
\ 6. A refusal, in the type or after it, leaves the next declaration as
\ before: the pending list put back, the view current.
T{ s" 0 True.intro :  0 =" ran s" 1 _ :  1 =" ran -> 130 0 }T
T{ s" Nat explicit: n  n Bool :  n Bool :  =" ran s" 2 _ :  2 =" ran -> 119 0 }T
lf-tac-forget

\ ---- 5. Resources: whole theorems, every heap allocation refused in
\ turn (the literals' bytes and records, the reader's nodes included).
: t-int ( x -- code outcome ) drop s" 0 Int :  0 _ :  =" s" by-rfl" text-full ;
: t-str ( x -- code outcome ) drop s\" s\" ab\" String :  s\" ab\" =" s" by-rfl" text-full ;
T{ 0 ' t-int heap-sweep swept? 0 ' t-str heap-sweep swept? -> true true }T
lf-tac-forget
.( ascription test.fs: all tests passed) cr
bye
