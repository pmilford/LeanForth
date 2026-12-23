\ Lean 4.35.0's printer of expressions for debugging, Expr.dbgToString (what `toString e`
\ gives of an Expr): library/print.cpp, with a level's text of kernel/level.cpp 344-384
\ and a string's of util/escaped.cpp. Untrusted: a text for a person or a message.
\
\ expr-dbg-to-string ( e -- s ) is lean_expr_dbg_to_string: e borrowed, s a new String.
\ Its ways, all the C++'s: a binder's variable is printed as a free variable of the
\ binder's name, x for a name that begins with a number, with _1, _2 .. added while the
\ body has a constant whose name begins with it or a free variable of that name; a Pi
\ with the default binder and no use of its variable is an arrow; of a string literal
\ only `"` is escaped, and it ends at its first NUL; an Int or a Syntax in an mdata
\ prints nothing.
\ Inside, the words with a + take the text so far and give it longer: ( s x -- s' ), s
\ consumed, x borrowed (bridge/kexc.fs's msg+).
\
\ Example (with a seed's Lean loaded and bound), fun (x : T) => x as built by e:
\   e expr-dbg-to-string string-text type     \ prints fun (x : T) => x
\
\ Cost: as the C++, each binder searches its body for its name and copies the body with
\ the variable put in, so n nested binders over a term of size s cost n * s. Recursion:
\ the expression's depth, on the return stack. State: none.

base @ decimal
require ../lib/bytes.fs
require ../lib/texts.fs
require ../lib/xt-table.fs
require ./bvars.fs
require ./kexc.fs

bridge-open
import: name-index-after Lean.Name.appendIndexAfter ( n i -- n' )
lf-bridge-private set-current

\ ---- Names of binders.
: name-root ( n -- n' )   \ the name of its first part; anonymous has none
  begin dup scalar? if exit then dup name-pre object? while name-pre repeat ;
: number-first? ( n -- flag ) name-root obj-tag 2 = ;
\ The constant or free variable e has a name that a binder n would hide.
: hides? ( e n -- flag )
  over expr-kind k-const = if swap const-name name-root name= exit then
  over expr-kind k-fvar = if swap fvar-name name= else 2drop false then ;
: used-step ( e w -- flag )
  dup found? if 2drop false exit then
  tuck walk-f @ hides? tuck swap walk-n +! 0= ;
: name-used? ( e n -- flag )
  ['] used-step walk-new walk-nodes walk-partial tuck walk-f ! walk-each 0<> ;
\ n, or the first of n_1, n_2 .. that e does not use (counted).
: unused-name ( e n -- n' ) {: e n :}
  n counted 0 begin over e swap name-used? while
    1+ swap dec n counted over box name-index-after swap repeat drop ;
: shown-name ( n -- n' )
  dup number-first? if drop 0 box s" x" name-dot else counted then ;
\ A binder's body and name: the name printed and the body with a variable of it (counted).
: named-body ( b n -- n' b' ) {: b n :}
  n shown-name b over unused-name swap dec
  dup counted expr-mk-fvar b over expr-instantiate1 swap dec ;

\ A text put before that of x.
: before+ ( s x c-addr u -- s' x ) 2>r swap 2r> msg+ swap ;
\ What xt ( s x -- s' ) prints of x, in parentheses unless it is bare.
: child-by+ ( s x bare? xt -- s' )
  swap if execute exit then >r s" (" before+ r> execute s" )" msg+ ;
\ The name in x's first field: a level parameter's, an fvar's, a DataValue.ofName's.
: first-name+ ( s x -- s' ) hd msg-name+ ;

\ ---- Levels: a number, else by kind; max and imax to the right without parentheses.
defer level+ ( s l -- s' )
: level-bare? ( l -- flag )
  dup level-explicit? if drop true exit then level-kind dup l-param = swap l-mvar = or ;
: level-child+ ( s l -- s' ) dup level-bare? ['] level+ child-by+ ;
: level-parts+ ( s l -- s' ) {: l :}
  l level-arg level-child+ s"  " msg+
  l level-rhs dup level-kind l level-kind = if recurse else level-child+ then ;
: level-succ+ ( s l -- s' ) level-arg s" succ " before+ level-child+ ;
: level-max+ ( s l -- s' ) s" max " before+ level-parts+ ;
: level-imax+ ( s l -- s' ) s" imax " before+ level-parts+ ;
: level-mvar+ ( s l -- s' ) s" ?" before+ first-name+ ;
6 ' first-name+ xt-table: level-texts
' level-succ+ l-succ level-texts xt-table!  ' level-max+ l-max level-texts xt-table!
' level-imax+ l-imax level-texts xt-table!  ' level-mvar+ l-mvar level-texts xt-table!
: (level+) ( s l -- s' )
  dup level-explicit? if level-depth msg-u+ exit then
  dup level-kind level-texts xt-table@ execute ;
' (level+) is level+

\ ---- Literals, and mdata's values by their constructor's tag.
: nat+ ( s nat -- s' ) nat>decimal msg+ ;
\ A text with a backslash before each quote.
: quoted+ ( s c-addr u -- s' ) {: a u :}
  a u [char] " byte-index u = if a u msg+ exit then
  a u [char] " before-char msg+ s\" \\\"" msg+ a u [char] " after-char recurse ;
: escaped+ ( s str -- s' ) string-text 0 before-char quoted+ ;
: string-value+ ( s v -- s' ) hd escaped+ ;
: bool-value+ ( s v -- s' ) 0 ctor-get-uint8 msg-u+ ;
: nat-value+ ( s v -- s' ) hd nat+ ;
4 ' drop xt-table: value-texts
' string-value+ 0 value-texts xt-table!  ' bool-value+ 1 value-texts xt-table!
' first-name+ 2 value-texts xt-table!    ' nat-value+ 3 value-texts xt-table!
: entry+ ( s pair -- s' )
  tuck hd msg-name+ s" :" msg+
  swap tl dup ptr-tag value-texts xt-table@ execute s"  " msg+ ;

\ ---- Expressions.
defer expr+ ( s e -- s' )
: no-parens? ( e -- flag )   \ printed without parentheses
  begin dup expr-kind k-proj = while proj-expr repeat
  expr-kind dup k-app k-lit within swap k-mdata = or 0= ;
: child+ ( s e -- s' ) dup no-parens? ['] expr+ child-by+ ;
: arrow? ( e -- flag )
  dup expr-kind k-pi <> if drop false exit then
  dup binding-info if drop false exit then
  binding-body 0 box expr-has-loose-bvar 0= ;
: bvar+ ( s e -- s' ) s" #" before+ bvar-idx nat+ ;
\ The name with M for a number it begins with (fix_name; counted).
: fixed-name ( n -- n' )
  dup number-first? 0= if counted exit then
  dup counted swap name-root 0 box s" M" name-dot name-replace ;
: mvar+ ( s e -- s' )
  s" ?" before+ mvar-name fixed-name dup >r msg-name+ r> dec ;
: sort+ ( s e -- s' )
  sort-level dup zero? if drop s" Prop" msg+ exit then
  dup one? if drop s" Type" msg+ exit then
  dup succ? if level-arg s" Type.{" else s" Sort.{" then before+ level+ s" }" msg+ ;
: more-level+ ( s l -- s' ) s" , " before+ level+ ;
: const+ ( s e -- s' )
  tuck const-name msg-name+ swap const-levels dup scalar? if drop exit then
  tuck hd s" .{" before+ level+ swap tl ['] more-level+ list-each s" }" msg+ ;
: app+ ( s e -- s' )
  tuck app-fn dup app? if expr+ else child+ then s"  " msg+ swap app-arg child+ ;

\ Binders: ( ), { }, {{ }} or [ ] by the binder info.
texts-begin texts+ ( { {{ [
texts-end constant openings
texts-begin texts+ ) } }} ]
texts-end constant closings
: binder+ ( s e n -- s' ) {: e n :}
  s"  " msg+ e binding-info openings texts-at msg+ n msg-name+ s"  : " msg+
  e binding-domain expr+ e binding-info closings texts-at msg+ ;
\ The binders of kind k that follow one another, but no arrow; then the body.
defer binders+ ( s e k -- s' )
: body+ ( s e k -- s' ) k-lam = if s"  => " else s" , " then before+ expr+ ;
: opened+ ( s e k n b -- s' ) {: e k n b :}   \ n and b consumed
  e n binder+ n dec b k binders+ b dec ;
: more-binders? ( e k -- flag ) over expr-kind = swap arrow? 0= and ;
: (binders+) ( s e k -- s' )
  2dup more-binders? 0= if body+ exit then
  over dup binding-body swap binding-name named-body opened+ ;
' (binders+) is binders+
: lambda+ ( s e -- s' ) s" fun" before+ k-lam binders+ ;
: arrow+ ( s e -- s' )
  tuck binding-domain child+ s"  -> " msg+ swap binding-body 1 1 lower
  dup >r dup arrow? if expr+ else child+ then r> dec ;
: pi+ ( s e -- s' ) dup arrow? if arrow+ else s" forall" before+ k-pi binders+ then ;
: let-parts+ ( s e n b -- s' ) {: e n b :}   \ n and b consumed
  n msg-name+ s"  : " msg+ e let-type expr+ s"  := " msg+ e let-value expr+
  s" ; " msg+ b expr+ n dec b dec ;
: let+ ( s e -- s' )
  dup let-nondep if s" have " else s" let " then before+
  dup dup let-body swap let-name named-body let-parts+ ;
: lit+ ( s e -- s' )
  lit-value dup hd swap ptr-tag if s\" \"" before+ escaped+ s\" \"" msg+ else nat+ then ;
: mdata+ ( s e -- s' )
  s" [mdata " before+ tuck mdata-data ['] entry+ list-each
  swap mdata-expr expr+ s" ]" msg+ ;
: proj+ ( s e -- s' )   \ the index from 1
  tuck proj-expr child+ s" ." msg+ swap proj-idx nat-succ dup >r nat+ r> dec ;
12 ' bvar+ xt-table: printers
' first-name+ k-fvar printers xt-table!     ' mvar+ k-mvar printers xt-table!
' sort+ k-sort printers xt-table!     ' const+ k-const printers xt-table!
' app+ k-app printers xt-table!       ' lambda+ k-lam printers xt-table!
' pi+ k-pi printers xt-table!         ' let+ k-let printers xt-table!
' lit+ k-lit printers xt-table!       ' mdata+ k-mdata printers xt-table!
' proj+ k-proj printers xt-table!
: (expr+) ( s e -- s' ) dup expr-kind printers xt-table@ execute ;
' (expr+) is expr+
lf-rt set-current
: expr-dbg-to-string ( e -- s ) s" " msg-new swap expr+ ;
bridge-close
base !
