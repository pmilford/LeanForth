\ Names that Lean made up, written out inside a constant. `local infixl " ≼ " => r`, with r a
\ variable of the file, makes a helper that holds the name of r as data:
\   Lean.Name.mkNum (Lean.Name.mkStr ... "_hyg") 10
\ for r._@.M.N._hygCtx._hyg.10, where N comes from the characters of the command. So the
\ helper of the same command written as a LeanForth text holds another N. expr-quoted
\ takes two such names as equal when level.fs's like-name? does, the rule that
\ expr-renumbered has for the names of bound variables. Untrusted.
\
\ Words (lf-bridge), all arguments borrowed:
\   const-of? ( e c-addr u -- flag )  e is the constant of that name, whatever its levels
\   called? ( e n c-addr u -- flag )  e is that constant applied to n arguments
\   quoted-name ( e -- name | 0 )  the Name (a new one) that e writes out by
\       Lean.Name.anonymous, mkStr and mkNum over literals, a number as Lean's quotation has
\       it: OfNat.ofNat Nat k (instOfNatNat k); 0 for any other e
\   expr-quoted ( a b -- u8 )  as eq.fs's expr-renumbered, but also for such names
\
\ State: none.

base @ decimal
require ./eq.fs
require ./closure.fs

bridge-open
lf-bridge set-current
: const-of? ( e c-addr u -- flag )
  2 pick expr-kind k-const <> if 3drop false exit then
  dotted tuck swap const-name name-eq 0<> swap dec ;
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
lf-bridge-private set-current
: name-gone ( name | 0 -- ) ?dup if dec then ;
: quoted-alike? ( a b -- flag )   \ (the cheap question first: it is asked of every pair)
  over 2 s" Lean.Name.mkNum" called? 0= if 2drop false exit then
  ['] quoted-name 2each {: n1 n2 :}
  n1 0<> n2 0<> and if n1 n2 like-name? else false then  n1 name-gone n2 name-gone ;
lf-bridge set-current
: expr-quoted ( a b -- u8 ) ['] like-name? false ['] quoted-alike? eq-run ;
bridge-close
base !
