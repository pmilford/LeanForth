\ What Lean's printer hides of a statement though the statement's meaning hangs on it
\ (docs/user/LF_TEXT.md, "What the report says"). Untrusted: it chooses how a statement is
\ printed, and accepts nothing.
\
\ Lean prints a sign without the instance that gives it its meaning, and an implicit
\ argument not at all, since its elaborator finds them again. A notation of a file can put
\ in others: 2 + 2 = 5 holds with an addition made for it. Looked for here:
\   - a term that gives a type class and is no instance that the imports declare (a
\     structure's constructor, a definition that nobody declared one). Of those that the
\     file itself defines only one for a number, since the report names each constant of
\     the file that a statement uses (cli/statement.fs);
\   - types that agree only when a definition is unfolded, by Lean's own check of a term
\     at the level at which its elaborator compares implicit arguments (Lean.Meta.check,
\     TransparencyMode.implicit): an order of another name of Nat, on numbers of Nat;
\   - a number that is no Nat: 2 * 3 = 1 holds in Fin 5.
\ Not found: which of several declared instances of one class and type stands there.
\
\   hides ( e env -- n )  what Lean's printer hides of the expression e over the
\       Environment env (both borrowed) and a reader must see: hides-none, hides-types,
\       the types of its numbers alone, or hides-more, any other argument
\   imported? ( name -- flag )  whether the file's imports have the constant
\
\ Example: statement env hides hides-more = if ... print it with pp.explicit
\
\ State: one record in the task's context, hn, during hides.

base @ decimal
require ./text.fs

bridge-open
import: class? Lean.isClass ( env name -- u8 )
import: declared-instance? Lean.Meta.isInstanceCore ( env name -- u8 )
import: constants-used Lean.Expr.getUsedConstants ( e -- names )
import: meta-check Lean.Meta.check._boxed ( e level context state core cstate w -- r )
import: meta-run Lean.PPContext.runMetaM._redArg ( context action w -- r )
begin-structure /hiding
  field: hn-env          \ the Environment (borrowed), or 0
end-structure
/hiding context-record: hn
0 constant hides-none   1 constant hides-types   2 constant hides-more
: imported? ( name -- flag )
  counted tx tx-imports @ counted swap 1 constant-found dup scalar? 0= swap dec ;

\ ---- Instances.
: hn-asks ( name xt -- flag )
  >r hn hn-env @ counted swap r> execute 0<> ;
\ The head of what a type gives after its arguments.
: result-head ( type -- e )
  begin peeled dup expr-kind k-pi = while binding-body repeat peeled-spine drop ;
: gives-class ( type -- name | 0 )   \ borrowed
  result-head dup expr-kind k-const <> if drop 0 exit then
  const-name dup ['] class? hn-asks 0= if drop 0 then ;
\ xt ( type -- x ) on the type of the constant, which the Environment has.
: with-type ( name xt -- x )
  >r hn hn-env @ counted swap counted 0 constant-found option-take
  dup cinfo-val val-type r> execute swap dec ;
: gives-instance? ( name -- flag ) [: gives-class 0<> ;] with-type ;
: number-class? ( type -- flag )
  gives-class dup if s" OfNat" last-part? then ;
\ (Of the file's own instances only those that a number stands for: `5` would show.)
: by-hand? ( name -- flag )
  dup imported? 0= if ['] number-class? with-type exit then
  dup gives-instance? if ['] declared-instance? hn-asks 0= else drop false then ;
\ (instOfNatNat n is that of the number n of Nat.)
: other-number? ( name -- flag )
  dup s" instOfNatNat" last-part? if drop false else ['] number-class? with-type then ;

\ ---- Types that agree as they stand.
5 constant level-implicit   \ TransparencyMode.implicit
: pp-context ( -- context )
  hn hn-env @ counted  s" Lean.instInhabitedMetavarContext" elab-constant counted
  s" Lean.LocalContext.empty" elab-constant counted
  s" Lean.Options.empty" elab-constant counted
  0 box 0 box  0 6 0 ctor-n ;
: plainly-typed? ( e -- flag )
  counted level-implicit box ['] meta-check 7 fixed-2  pp-context {: context :}
  context swap io-mk-world meta-run  dup io-result-is-ok 0<> swap dec  context dec ;

\ ---- The answer.
: one-that? ( names xt -- flag ) array-index 0< 0= ;   \ xt ( name -- flag )
: hiding ( names e -- n )
  {: names e :}
  names ['] by-hand? one-that? if hides-more exit then
  e plainly-typed? 0= if hides-more exit then
  names ['] other-number? one-that? if hides-types else hides-none then ;
: hides ( e env -- n )
  over counted constants-used {: e env names :}
  names e ['] hiding env hn hn-env cell-with  names dec ;
bridge-close
base !
