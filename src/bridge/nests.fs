\ How deep Lean's kernel goes into terms to infer their types, for the recursion depth
\ that Lean.Environment.addDeclCore is given (docs/development/BRIDGE.md, "Lean's
\ exceptions and Lean's names"). Untrusted: for the report alone.
\
\ nests-past? ( e n notes -- flag )  true: infer_type_core (type_checker.cpp), checking e,
\     is more than n (unsigned) calls deep in itself. A call for each node on the way
\     down, but one for a whole row of `fun`, of arrows or of `let`, which it takes in a
\     loop. A node equal by Lean's == to one in notes is not gone into, as its type is
\     known; every node gone into is noted. notes is a /memo of the caller's, zeroed at
\     first and freed by memo-free, whose terms must live as long.
\ nests-within? ( e n -- flag )  true: surely not, by the depth that e has cached
\
\ For a closed term without a fault it is a lower bound: what whnf and the equality test
\ add on top is not counted. It can be too high for a term with a bound variable that
\ stands again below a further binder: Lean, which puts a free variable in its place,
\ knows its type; here it is another term. And a fault can end Lean's check before the
\ deep part.
\
\ Example (m a memo):  e 16 512 * m nests-past?   \ past the default limit of addDecl?
\
\ The time is a walk over e until n is passed (replace.fs's for each), with a look into
\ the notes at each node. State: none.

base @ decimal
require ./data.fs
require ./expr.fs
require ./replace.fs
require ./mdata.fs
require ../rt/externs.fs

bridge-open
lf-bridge-private set-current
\ Of the walk's record: walk-s, how many calls are left; walk-f, the notes.
: calls-left+ ( n w -- ) walk-s +! ;
: type-known? ( e w -- flag )   \ else noted
  walk-f @ {: e notes :}
  e 0 notes noted-at nip dup 0= if e 0 notes note then ;
\ A body of its binder's own kind is taken in the same call.
: row-visit ( e w body-xt -- )
  {: e w body :}  e body execute expr-kind e expr-kind = 1 and {: row :}
  row w calls-left+  e w body visit-under  row negate w calls-left+ ;
: let-visit ( e w -- )
  2dup ['] let-type visit 2dup ['] let-value visit ['] let-body row-visit ;
: binder-visit ( e w -- ) 2dup ['] binding-domain visit ['] binding-body row-visit ;
\ (No locals from here on: their stack is the smallest, and an application recurses.)
: parts-visit ( e w -- )   \ let and the binders apart, the rest as in every walk
  over expr-kind dup k-let = if drop let-visit exit then
  dup k-lam = over k-pi = or if drop binder-visit exit then
  children xt-table@ execute ;
: parts-called ( e w -- ) tuck -1 over calls-left+ parts-visit  1 swap calls-left+ ;
\ The walk's step visits the parts itself: walk-n becomes true where no call is left.
\ (Lean counts the call before it looks whether the type is known.)
: call-step ( e w -- false )
  dup walk-n @ if 2drop false exit then
  dup walk-s @ 0= if nip true swap walk-n ! false exit then
  2dup type-known? if 2drop else parts-called then  false ;
lf-bridge set-current
\ (The cached depth counts every node, and stops at 255.)
: nests-within? ( e n -- flag ) >r expr-data approx-depth dup 255 u< swap r> u< and ;
: nests-past? ( e n notes -- flag )
  ['] call-step walk-new walk-partial tuck walk-f ! tuck walk-s ! walk-each 0<> ;
bridge-close
base !
