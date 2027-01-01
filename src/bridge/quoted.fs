\ Names that Lean made up, written out inside a constant. `local infixl " ≼ " => r`, r a
\ variable of the file, makes a helper that holds the name of r as data:
\   Lean.Name.mkNum (Lean.Name.mkStr ... "_hyg") 10
\ for r._@.M.N._hygCtx._hyg.10, where N comes from the characters of the command. So the
\ helper of the same command written as a LeanForth text holds another N. expr-quoted
\ takes two such names as equal when level.fs's like-name? does, the rule that
\ expr-renumbered has for the names of bound variables. Untrusted.
\ The numbers say which variable of that name is meant. So --compare asks expr-quoted of
\ such helpers only (sign-name?, of type Lean.Macro): no statement and no value that a
\ file gives rests on one, and what a sign stands for is compared where it is used. A
\ program of another file could read the number of a sign that is not local; what comes of
\ it is then different in that file (owner, 2026-12-29).
\
\ Words (lf-bridge), all arguments borrowed:
\   const-of? ( e c-addr u -- flag )  e is the constant of that name, whatever its levels
\   called? ( e n c-addr u -- flag )  e is that constant applied to n arguments
\   quoted-name ( e -- name | 0 )  the Name (a new one) that e writes out by
\       Lean.Name.anonymous, mkStr and mkNum over literals, a number as Lean's quotation
\       has it: OfNat.ofNat Nat k (instOfNatNat k); 0 for any other e
\   quoted-alike? ( a b -- flag )  both write out a name that ends in a number, and
\       like-name? holds of the two
\   of-both ( x1 x2 xt -- flag )  xt ( x1 x2 -- flag ) on two new objects, false when one
\       is 0; both are let go
\   sign-name? ( name -- flag )  of the helper that Lean makes for what a sign means,
\       local or not: _private.M.0._aux_M___macroRules__private_M_0_term_≼__1, and
\       A._aux_M___macroRules_A_term_≼__1
\   expr-quoted ( a b -- u8 )  as eq.fs's expr-renumbered, but also for such names
\   expr-named-by ( a b names variables -- u8 )  as expr-equal, but a name, of a constant
\       or written out, compares by names ( n1 n2 -- flag ), and a bound variable's by
\       variables, the same
\
\ State: none.

base @ decimal
require ./eq.fs
require ./closure.fs

bridge-open
lf-bridge set-current
: const-of? ( e c-addr u -- flag )
  {: e a u :}  e expr-kind k-const = if e const-name a u name-is? else false then ;
: called? ( e n c-addr u -- flag )
  2>r over app-args# = if get-app-fn 2r> const-of? else drop 2r> 2drop false then ;
lf-bridge-private set-current
0 constant nat-literal   1 constant string-literal
: literal-of ( e tag -- x | 0 )   \ what a literal of that sort holds
  over expr-kind k-lit <> if 2drop 0 exit then
  swap lit-value tuck ptr-tag = if hd else drop 0 then ;
: nat-instance? ( e -- flag )   \ e, three arguments long, ends in Nat k (instOfNatNat k)
  dup app-fn app-fn app-arg s" Nat" const-of? 0= if drop false exit then
  dup app-arg 1 s" instOfNatNat" called? 0= if drop false exit then
  dup app-fn app-arg swap app-arg app-arg expr-eqv 0<> ;
: numeral ( e -- nat | 0 )
  dup 3 s" OfNat.ofNat" called? 0= if drop 0 exit then
  dup nat-instance? if app-fn app-arg nat-literal literal-of else drop 0 then ;
: last-quoted ( e -- x xt | 0 0 )   \ a name's last part, and the word that puts it there
  dup 2 s" Lean.Name.mkStr" called?
  if app-arg string-literal literal-of ['] name-mk-str exit then
  dup 2 s" Lean.Name.mkNum" called? if app-arg numeral ['] name-mk-num exit then
  drop 0 0 ;
lf-bridge set-current
: quoted-name ( e -- name | 0 ) recursive
  dup s" Lean.Name.anonymous" const-of? if drop 0 box exit then
  dup last-quoted {: e x xt :}  x 0= if 0 exit then
  e app-fn app-arg quoted-name dup if x counted xt execute then ;
: let-gone ( x | 0 -- ) ?dup if dec then ;
: both-asked ( x1 x2 xt -- flag true | false )   \ of-both; false where one is missing
  >r 2dup both-there? if 2dup r> execute true 2swap else rdrop false -rot then
  let-gone let-gone ;
: of-both ( x1 x2 xt -- flag ) both-asked dup if drop then ;
: quoted-alike? ( a b -- flag )   \ (the cheap question first: it is asked of every pair)
  over 2 s" Lean.Name.mkNum" called? 0= if 2drop false exit then
  ['] quoted-name 2each ['] like-name? of-both ;
lf-bridge-private set-current
: sign-text? ( c-addr u -- flag )
  2dup s" _aux_" string-prefix? >r s" ___macroRules_" search nip nip r> and ;
lf-bridge set-current
: sign-name? ( name -- flag )
  dup scalar? over numbered? or if drop false exit then
  name-last string-text sign-text? ;
lf-bridge-private set-current
: quoted-decide ( a b eq -- true true | false ) drop quoted-alike? dup if true then ;
lf-bridge set-current
: expr-quoted ( a b -- u8 ) false ['] quoted-decide expr-renumbered-or ;
lf-bridge-private set-current
: name-written? ( e -- flag )   \ the cheap question, as in quoted-alike?
  dup 2 s" Lean.Name.mkNum" called? swap 2 s" Lean.Name.mkStr" called? or ;
\ Two names written out compare as names, by what the comparison has for them.
: names-decide ( a b eq -- flag true | false )
  eq-constants @ >r
  2dup ['] name-written? 2each and 0= if rdrop 2drop false exit then
  ['] quoted-name 2each r> both-asked ;
lf-bridge set-current
: expr-named-by ( a b names variables -- u8 ) ['] names-decide expr-by-names ;
bridge-close
base !
