\ Terms of the kernel's stores read back as Lean 4.35.0's Expr objects: what a question to
\ the kernel answers with (bridge/ask.fs), inside the check that found the term.
\ Untrusted: the object is for Lean's elaborator; nothing the kernel accepts comes of it.
\
\ The stores have no binder names and no mdata: every binder read back is named x with
\ the default binder info, and read-binders? then says that there was one.
\
\ Words (lf-bridge):
\   read-back ( term fvars -- e )  the term (borrowed) as an Expr (counted); fvars, a Lean
\       Array: element i stands for the free variable of the inference's i-th scope cell.
\       Throws unreadable for a term with another free variable, a metavariable or an
\       annotation, and a stack's own code for one too deep: the caller catches both
\   read-closed ( term -- e )  a term without free variables, such as a declaration's type
\       or value in the input (lf-idecl-type)
\   read-binders? ( -- flag )  the last term read has a lambda, a Pi or a let
\
\ Example (in a check, with one local entered):
\   type lx-fvars-array ['] read-back catch if 2drop else use-it then
\
\ Cost: each node, level and name is read once (a memo by its number), so a shared term
\ costs its size as a graph. Recursion: the term's depth, on the return stack. A THROW
\ loses the objects half made, not the memo. State: one context record, rb.

base @ decimal
require ../kernel/mixed-infer.fs
require ../lib/xt-table.fs
require ./replace.fs

bridge-open
lf-bridge set-current
-4419 constant unreadable
lf-bridge-private set-current
begin-structure /rb
  /duo +field rb-memo       \ a number and which store it is of -> the object
  field: rb-binders         \ true: a binder was read
end-structure
/rb context-record: rb
0 constant of-term   1 constant of-level   2 constant of-name
\ The object of number n of a store, made by xt ( n -- x ) the first time.
: read-once ( n store xt -- x ) {: n store xt :}
  n store rb rb-memo cache-get if exit then
  n xt execute  dup n store rb rb-memo cache-put ;

\ ---- Names and levels.
defer id>name ( id -- name )
: name-read ( id -- name )
  dup lf-name-prefix@ id>name swap
  dup lf-name-str? if lf-name-text mk-string name-mk-str
  else lf-name-payload cell-to-nat name-mk-num then ;
:noname ( id -- name ) dup if of-name ['] name-read read-once else drop 0 box then ;
is id>name
defer level>obj ( level -- l )
\ A max or an imax, made by mk ( l1 l2 -- l ).
: level-two ( level mk -- l )
  over lf-level-first@ level>obj rot lf-level-second@ level>obj rot execute ;
: succ-read ( level -- l ) lf-level-first@ level>obj level-mk-succ ;
: max-read ( level -- l ) ['] level-mk-max level-two ;
: imax-read ( level -- l ) ['] level-mk-imax level-two ;
: param-read ( level -- l ) lf-level-first@ id>name level-mk-param ;
: no-read ( node -- ) unreadable throw ;
lf-level-tag-param 1+ ' no-read xt-table: by-level-tag
' succ-read lf-level-tag-succ by-level-tag xt-table!
' max-read lf-level-tag-max by-level-tag xt-table!
' imax-read lf-level-tag-imax by-level-tag xt-table!
' param-read lf-level-tag-param by-level-tag xt-table!
: level-read ( level -- l ) dup lf-level-tag@ by-level-tag xt-table@ execute ;
:noname ( level -- l ) dup if of-level ['] level-read read-once else drop 0 box then ;
is level>obj

\ ---- Terms, by their tags.
defer term>expr ( term -- e )
: two-read ( term -- e1 e2 ) dup lf-term-first@ term>expr swap lf-term-second@ term>expr ;
: sort-read ( term -- e ) lf-term-first@ level>obj expr-mk-sort ;
: bvar-read ( term -- e ) lf-term-first@ box expr-mk-bvar ;
: app-read ( term -- e ) two-read expr-mk-app ;
\ The name of every binder read back.
: x-name ( -- name ) 0 box s" x" mk-string name-mk-str ;
: binder! ( -- ) true rb rb-binders ! ;
: binder-read ( term -- n t b info ) binder! two-read x-name -rot 0 ;
: lam-read ( term -- e ) binder-read expr-mk-lambda ;
: pi-read ( term -- e ) binder-read expr-mk-forall ;
: let-read ( term -- e )
  binder! {: t :} x-name  t lf-let-type term>expr  t lf-let-value term>expr
  t lf-let-body term>expr  t lf-let-nondep 1 and expr-mk-let ;
: const-read ( term -- e )
  dup lf-const-levels# {: c n :} c lf-const-name id>name
  0 box n 0 ?do c n 1- i - lf-const-level@ level>obj swap list-cons loop
  expr-mk-const ;
: nat-read ( term -- e ) lf-lit-vector limbs>nat 0 ctor-1 expr-mk-lit ;
: str-read ( term -- e ) lf-str-text mk-string 1 ctor-1 expr-mk-lit ;
: proj-read ( term -- e )
  dup lf-proj-leaf dup lf-proj-name id>name swap lf-proj-idx box
  rot lf-proj-struct term>expr expr-mk-proj ;
lf-tag-annotation 1+ ' no-read xt-table: by-tag
' sort-read lf-tag-symbolic-sort by-tag xt-table!
' bvar-read lf-tag-bvar by-tag xt-table!
' app-read lf-tag-app by-tag xt-table!   ' lam-read lf-tag-lam by-tag xt-table!
' pi-read lf-tag-pi by-tag xt-table!     ' const-read lf-tag-constant by-tag xt-table!
' nat-read lf-tag-lit by-tag xt-table!   ' str-read lf-tag-str by-tag xt-table!
' let-read lf-tag-let by-tag xt-table!   ' let-read lf-tag-let-nondep by-tag xt-table!
' proj-read lf-tag-projection by-tag xt-table!
: term-read ( term -- e ) dup lf-term-tag@ by-tag xt-table@ execute ;
:noname ( term -- e ) of-term ['] term-read read-once ;
is term>expr

: locals-known ( fvars -- )
  dup array-size 0 ?do
    dup i array-uget-borrowed i lf-minfer-fvar-cell @ of-term rb rb-memo cache-put
  loop drop ;
: read-free ( -- ) rb rb-memo cache-free ;
' read-free context-teardown
: reading ( term fvars -- e ) locals-known term>expr ;
\ xt with a memo of its own, which it leaves empty: around every use of these words.
: read-with ( i*x xt -- j*x ) read-free catch read-free throw ;
lf-bridge set-current
: read-binders? ( -- flag ) rb rb-binders @ ;
: read-back ( term fvars -- e )
  false rb rb-binders !  ['] reading read-with ;
: read-closed ( term -- e ) mk-empty-array dup >r read-back r> dec ;
bridge-close
base !
