\ Lean's own Kernel.Exception for a term that LeanForth's kernel has refused: the terms
\ that the refusal leaves out (kernel/type_checker.cpp's throws;
\ docs/development/BRIDGE.md, "Lean's exceptions and Lean's names"). Untrusted: an
\ exception only refuses.
\
\ How. The kernel has refused the term, and its code says by which of Lean's throws; this
\ file finds where. It goes down from the term, in the check's own step, to the first part
\ in Lean's order that the kernel refuses while all the parts asked before it pass. Each
\ part is put to the kernel's own inference, whnf and comparison: no rule of typing is
\ here, only the order of the parts. What passed is in the inference's cache. The Lean
\ expression goes down beside the stored node, for its names and metadata. A place found
\ counts only when its throw is the one of the refusal's code.
\
\ Words (lf-bridge):
\   term-fault ( e node lctx code -- exc | 0 )  in a step whose check of node was refused
\       with code: the exception, or 0 when it is not found (or lies deeper than
\       fault-depth). e is the expression node was made of, lctx its local context, whose
\       variables are lctx.fs's locals and the inference's scope (all borrowed). The
\       diagnostic is put back; the scope and lctx.fs's locals grow.
\   decl-fault ( e node decl code -- exc | 0 )  the same of a declaration: e is its type
\       applied to its value (to the type again without one)
\   fault-bare? ( -- flag )  the last exception has a type with a binder whose name Lean
\       may have otherwise: the type is of LeanForth's making, or see guess.fs's
\       names-shared?
\   apart-for-sure? ( exc -- flag )  the exception is of two types that are apart whatever
\       the constants of the file itself are
\   fault-made ( -- a )  an Array (borrowed) of its types that are of LeanForth's making,
\       which can lack an mdata of Lean's
\
\ The whole look has one amount of fuel, look-fuel, about 4 s: each step down asks again
\ about all that is left, so a term 20,000 deep would take 42 s (2026-12-24). Out of it no
\ place is found.
\
\ Not Lean's: the numbers in the names _kernel_fresh.N of the variables that the way down
\ entered. Lean counts all that its check made until then.
\
\ State: one context record, ft.

base @ decimal
require ../lib/xt-table.fs
require ./read-back.fs
require ./guess.fs
require ./kexc.fs

bridge-open
\ (Named unlike Lean's exports lean_mk_local_decl and lean_mk_let_decl, other functions,
\ which bridge-bind would find first.)
import: empty-lctx Lean.LocalContext.mkEmpty ( unit -- lctx )
import: lctx-with-local Lean.LocalContext.mkLocalDecl
  \ ( lctx id name type info kind -- lctx' )
import: lctx-with-let Lean.LocalContext.mkLetDecl
  \ ( lctx id name type value nondep kind -- lctx' )
lf-bridge-private set-current
begin-structure /ft
  field: ft-lctx            \ the local context as far as the way down has come (owned)
  field: ft-code            \ the refusal's code (core/diagnostics.fs)
  field: ft-bare            \ true: fault-bare?
  field: ft-named           \ true: a type with binders has the names of its guess
  field: ft-made            \ fault-made (owned)
end-structure
/ft context-record: ft
: ft-free ( -- ) ft ft-lctx held-go  ft ft-made held-go ;
' ft-free context-teardown
1000 constant fault-depth   \ each step down asks again for the parts above it
2000000 constant look-fuel
lf-bridge set-current
: fault-bare? ( -- flag ) ft ft-bare @ ;
: fault-made ( -- a ) ft ft-made @ ;
lf-bridge-private set-current

\ ---- The kernel's answers. What it cannot do in this second look (fuel, memory) ends the
\ look, and is never taken for a refusal.
: went ( outcome -- ) ok? 0= if unreadable throw then ;
\ (A comparison that says no leaves the job no fuel, but its own frames what was left.)
: fuel-kept ( -- )
  lf-minfer-fuel @ 0= if lf-mconvert-frames frame-fuel @ lf-minfer-fuel ! then ;
: passes? ( outcome -- flag )
  dup outcome-rejected = if drop fuel-kept false else went true then ;
: typed? ( node -- type true | false ) lf-minfer-walk passes? dup 0= if nip then ;
: sort? ( type -- flag ) 0 0 lf-minfer-sort-rule nip passes? ;
: pi-node? ( node -- flag ) lf-minfer-pi? dup if nip nip then ;
: pi-shown ( type -- type' )   \ ensure_pi_core: itself, or its normal form
  dup pi-node? 0= if lf-minfer-whnf-job went then ;
: first@ ( node -- node' ) lf-term-first@ ;
: second@ ( node -- node' ) lf-term-second@ ;

\ ---- The exceptions.
: in-context ( e -- e' )   \ e with the variables entered in it (counted)
  lx lx-fvars @ expr-instantiate-rev ;
: env-lctx ( -- env lctx ) kenv+ ft ft-lctx @ counted ;
: code? ( code -- flag ) ft ft-code @ = ;
\ The one with one term, e, when the refusal has the code.
: thrown-at ( e code tag -- exc | 0 ) {: e code tag :}
  code code? if env-lctx e in-context tag ctor-3 else 0 then ;
\ A type of the kernel's, with Lean's names when the term's guess (e) is equal to it.
: read ( node -- type )
  lx lx-fvars @ ['] read-back catch if 2drop unreadable throw then ;
: type-read ( e node xt -- type )   \ xt ( e -- type | 0 ) the guess
  {: xt :} read swap in-context lx-keep xt guessed typed-as {: t given? :}
  read-binders? if
    true  given? names-lent? 0= and if ft ft-named else ft ft-bare then ! then
  given? 0= if t counted ft ft-made held+ then  t ;
: argument-apart ( e F A -- exc | 0 ) {: e f a :}
  lf-diag-argument-apart code? 0= if 0 exit then
  e app-fn f ['] pi-guess type-read  e app-arg a ['] guess type-read {: tf ta :}
  env-lctx e in-context tf ta 9 5 0 ctor-n ;
: let-apart ( e V -- exc | 0 ) {: e v :}
  lf-diag-let-value-apart code? 0= if 0 exit then
  e let-value v ['] guess type-read {: tv :}
  env-lctx e let-name counted tv e let-type in-context 7 5 0 ctor-n ;

\ ---- One step down: the part to go on with, or the end.
: entered-name ( -- name ) 0 box s" _kernel_fresh" name-dot locals# box name-mk-num ;
: local-opened ( name type info -- )
  entered-name {: n t info x :}
  ft ft-lctx @ x counted n counted t counted info 0 lctx-with-local ft ft-lctx !
  n t info x expr-mk-fvar lx-keep known-local+ ;
: let-opened ( name type value -- )
  entered-name {: n t v x :}
  ft ft-lctx @ x counted n counted t counted v counted 0 0 lctx-with-let ft ft-lctx !
  n t v x expr-mk-fvar lx-keep known-let+ ;
\ A part that must be a type: whether the way ends or goes on there.
: no-type? ( e node code -- e' node' true true | exc|0 false true | false )
  {: e n code :}
  n typed? 0= if e n true true exit then
  sort? if false else e code 6 thrown-at false true then ;
: app-down ( e node -- e' node' true | exc|0 false ) {: e n :}
  n first@ typed? 0= if e app-fn n first@ true exit then
  pi-shown {: f :}
  f pi-node? 0= if e lf-diag-function-expected 5 thrown-at false exit then
  n second@ typed? if e f rot argument-apart false else e app-arg n second@ true then ;
: binder-opened ( e node -- )
  first@ lf-minfer-enter-binder went
  dup binding-name over binding-domain in-context lx-keep rot binding-info local-opened ;
: fun-down ( e node -- e' node' true | exc|0 false ) {: e n :}
  e binding-domain n first@ lf-diag-domain-type no-type? if exit then
  e n binder-opened  e binding-body n second@ true ;
: pi-down ( e node -- e' node' true | exc|0 false )
  fun-down dup 0= if exit then drop
  lf-diag-body-type no-type? 0= if 0 false then ;
: let-entered-too ( e node Tc -- ) {: e n t :}
  t n lf-let-value lf-minfer-let-bound went
  e let-name  e let-type in-context lx-keep  e let-value in-context lx-keep  let-opened ;
: let-checked ( V e node -- e' node' true | exc|0 false ) {: v e n :}
  n lf-let-type lf-minfer-close went {: t :}
  v t lf-minfer-compare passes? 0= if e v let-apart false exit then
  e n t let-entered-too  e let-body n lf-let-body true ;
: let-down ( e node -- e' node' true | exc|0 false ) {: e n :}
  e let-type n lf-let-type lf-diag-domain-type no-type? if exit then
  n lf-let-value typed? if e n let-checked else e let-value n lf-let-value true then ;
: proj-down ( e node -- e' node' true | exc|0 false ) {: e n :}
  n lf-proj-struct typed? if drop e lf-diag-invalid-proj 10 thrown-at false
  else e proj-expr n lf-proj-struct true then ;
: no-down ( e node -- 0 false ) 2drop 0 false ;
12 ' no-down xt-table: downs
' app-down k-app downs xt-table!   ' fun-down k-lam downs xt-table!
' pi-down k-pi downs xt-table!   ' let-down k-let downs xt-table!
' proj-down k-proj downs xt-table!
: way-down ( e node -- exc | 0 )
  fault-depth 0 do
    swap peeled tuck expr-kind downs xt-table@ execute 0= if unloop exit then
  loop 2drop 0 ;

\ ---- The declaration: its type, that it is one, its value.
: value-apart ( decl e V -- exc | 0 )
  lf-diag-value-apart code? 0= if 2drop drop 0 exit then
  ['] guess type-read {: decl t :} kenv+ decl counted t kexc-mismatch ;
: decl-down ( e node decl -- exc | 0 ) {: e n decl :}
  e app-fn n first@ lf-diag-type-expected no-type?
  if if way-down then exit then
  n second@ typed? if decl e app-arg rot value-apart exit then
  e app-arg n second@ way-down ;

\ Only an unreadable term stops the search quietly: another THROW goes on. (lctx owned.)
: search-new ( lctx code -- )
  ft-free  ft ft-code ! ft ft-lctx !  mk-empty-array ft ft-made !
  false ft ft-bare !  false ft ft-named !  look-fuel lf-minfer-fuel ! ;
: searched ( i*x lctx code xt -- exc | 0 )
  {: xt :} search-new  lf-diag@ 2>r 2>r  xt catch  2r> 2r> lf-diag! ;
\ e, the whole term, can make a name of its own another in Lean.
: names-doubted ( e -- )
  ft ft-named @ if names-shared? if true ft ft-bare ! then else drop then ;
\ ---- Whether a refusal holds whatever a constant of the file's own is (add-decl.fs, a
\ stand-in): the two types that are apart have the imports' constants alone, no variable,
\ whose value can use one, and no sorryAx, which a stand-in's type can have brought in.
: as-imported? ( name kenv -- flag )
  file-kenv dup 0= if nip nip exit then {: name kenv file :}
  name sorry-name? if false exit then
  name file found-in dup 0<> swap name kenv found-in = and ;
: file-const-step ( e w -- flag ) {: e w :}   \ walk-n: met a constant not of the imports
  w walk-n @ if false exit then
  e expr-kind k-const <> if true exit then
  e const-name w walk-s @ as-imported? 0= w walk-n !  false ;
: imports-alone? ( e kenv -- flag ) {: e kenv :}
  e has-fvar? if false exit then
  e ['] file-const-step walk-new walk-nodes walk-partial
  kenv over walk-s !  walk-each 0= ;
\ The exception's two types: fields 3 and 4 of a let's and an argument's, or the given one
\ and the declaration's.
: types-apart ( exc -- e1 e2 true | false ) {: exc :}
  exc obj-tag 2 = if exc 2 ctor-get  exc 1 ctor-get decl-val val-type  true exit then
  exc obj-tag dup 7 = swap 9 = or 0= if false exit then
  exc 3 ctor-get  exc 4 ctor-get  true ;
lf-bridge set-current
: apart-for-sure? ( exc -- flag ) {: exc :}
  exc types-apart 0= if false exit then
  exc 0 ctor-get imports-alone? if exc 0 ctor-get imports-alone? else drop false then ;
: term-fault ( e node lctx code -- exc | 0 )
  {: e n lctx code :}  e n lctx counted code ['] way-down searched
  dup unreadable = if drop 2drop 0 else throw then  e names-doubted ;
: decl-fault ( e node decl code -- exc | 0 )
  {: e n decl code :}  e n decl 0 box empty-lctx code ['] decl-down searched
  dup unreadable = if 2drop 2drop 0 else throw then  e names-doubted ;
bridge-close
base !
