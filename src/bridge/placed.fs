\ Where a panic stands in its file, written into a constant. Lean makes `panic! t`,
\ `unreachable!` and `assert! c` into
\   panicWithPosWithDecl MODULE DECLARATION LINE COLUMN t
\ or panicWithPos MODULE LINE COLUMN t (Lean/Elab/BuiltinNotation.lean), and in a
\ LeanForth text it stands on another line than in the Lean file. The value of both
\ functions is `default`, whatever their texts and numbers are (Init/Util.lean), so two
\ terms that differ in LINE and COLUMN alone are equal by definition. Untrusted.
\
\ Words (lf-bridge), all arguments borrowed:
\   expr-placed ( a b -- u8 )  as eq.fs's expr-renumbered, but also when such a panic has
\       another LINE or COLUMN, all four of them numbers written out
\
\ State: none.

base @ decimal
require ./quoted.fs

bridge-open
lf-bridge-private set-current
: number? ( e -- flag ) dup numeral swap nat-literal literal-of or 0<> ;
\ Both functions have the type and its instance first, and LINE COLUMN t last.
: panic? ( e -- flag )
  dup 7 s" panicWithPosWithDecl" called? swap 6 s" panicWithPos" called? or ;
: last-number? ( e -- flag ) app-arg number? ;
: places? ( e -- flag )   \ its LINE and COLUMN are numbers
  app-fn dup last-number? swap app-fn last-number? and ;
: unplaced ( e -- e' ) app-fn app-fn app-fn ;   \ without LINE COLUMN t
\ (A panic that has its numbers is decided here: a pair once met in eq is not met again.)
: placed-decide ( a b eq -- flag true | false )
  {: a b eq :}  a b ['] panic? 2each and 0= if false exit then
  a b ['] places? 2each and 0= if false exit then
  a b ['] unplaced 2each eq false eq-node
  dup if drop a b eq ['] app-arg child= then  true ;
lf-bridge set-current
: expr-placed ( a b -- u8 ) ['] like-name? false ['] placed-decide eq-run ;
bridge-close
base !
