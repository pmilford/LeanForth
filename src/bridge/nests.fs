\ How deep Lean's kernel goes into a term to infer its type, for the recursion depth that
\ Lean.Environment.addDeclCore is given (docs/development/BRIDGE.md, "Lean's exceptions and
\ Lean's names"). Untrusted: for the report alone.
\
\ nests-past? ( e n -- flag )  true: infer_type_core (type_checker.cpp), checking e, is
\     more than n (unsigned) calls deep in itself. A call for each node on the way down,
\     but one for a whole row of `fun`, of arrows or of `let`, which it takes in a loop;
\     none into a node that it met before, whose type it has. What its whnf and its
\     equality test add on top is not counted, so false does not say that Lean's limit
\     holds.
\
\ Example:  e 16 512 * nests-past?   \ past the default limit of Lean's addDecl?
\
\ The time is a walk over e until n is passed (replace.fs's for each), and none for a term
\ whose cached depth says that it is shallow. State: none.

base @ decimal
require ./data.fs
require ./expr.fs
require ./replace.fs
require ../rt/externs.fs

bridge-open
lf-bridge-private set-current
\ The cached depth counts every node, and stops at 255.
: shallow? ( e n -- flag ) >r expr-data approx-depth dup 255 u< swap r> u< and ;
: calls-left+ ( n w -- ) walk-s +! ;   \ walk-s: how many calls are left
\ A body of its binder's own kind is taken in the same call.
: row-visit ( e w body-xt -- )
  {: e w body :}  e body execute expr-kind e expr-kind = 1 and {: row :}
  row w calls-left+  e w body visit-under  row negate w calls-left+ ;
: let-visit ( e w -- )
  2dup ['] let-type visit 2dup ['] let-value visit ['] let-body row-visit ;
: binder-visit ( e w -- ) 2dup ['] binding-domain visit ['] binding-body row-visit ;
: parts-visit ( e w -- )
  over expr-kind {: k :}
  k k-let = if let-visit exit then  k k-lam = k k-pi = or if binder-visit exit then
  k children xt-table@ execute ;
\ The walk's step visits the parts itself: walk-n becomes true where no call is left.
: call-step ( e w -- false )
  {: w :}  w walk-n @ if drop false exit then
  w walk-s @ 0= if drop true w walk-n ! false exit then
  -1 w calls-left+  w parts-visit  1 w calls-left+  false ;
lf-bridge set-current
: nests-past? ( e n -- flag )
  2dup shallow? if 2drop false exit then
  ['] call-step walk-new walk-nodes walk-partial tuck walk-s ! walk-each 0<> ;
bridge-close
base !
