\ Building terms under binders (docs/development/BRIDGE.md, "Building
\ recursors"): free variables standing for the binders a construction opens,
\ and telescopes of them closed again with Pi or lambda, as Lean 4.35.0's
\ local_ctx mk_local_decl, mk_pi and mk_lambda do. bridge/inductive.fs builds
\ recursors with it. LeanForth-specific: Lean's Expr objects. Untrusted: what
\ is built is a term the kernel checks.
\
\ Ownership: every object a build makes is kept (keep) until lx-free, so every
\ word here borrows its arguments and gives a borrowed result: a builder has no
\ counts to write, and a THROW leaks nothing (lx-start and lx-free let go of an
\ unfinished build). An object that outlives the build is counted by whoever
\ takes it.
\
\ Locals are numbered from 0 in the order they are made; a telescope is a run
\ of them, ( first n ), so binders closed together are made together. A local's
\ name is Name.num anonymous i: the terms given to a build hold no free
\ variable of their own (add-decl.fs refuses them first).
\
\ Words (lf-bridge):
\   lx-start lx-free ( -- )         a new build; everything kept let go
\   lx-keep ( x -- x )              x (owned) kept, now borrowed
\   locals# ( -- i )                locals so far: the next one's number
\   local ( i -- fvar )   local-name local-type ( i -- x )   local-info ( i -- u8 )
\   local-value ( i -- e | box0 )  a let's value
\   local+ ( name type info -- )    a new local
\   known-local+ ( name type info fvar -- )   known-let+ ( name type value fvar -- )
\       a local for a free variable that the caller already has; one with a value is
\       closed as a let, whatever xt close is given (C++'s mk_lambda)
\   last-local-gone ( -- )          the newest local is none any more
\   open-pi ( pi -- body )          a local for the binder (its type without
\       optParam, autoParam and outParam marks: C++'s mk_local_decl_for), and
\       the body with it for bvar 0
\   ap ( f x -- e )  ap-locals ( f first n -- e )  ap-last ( f e m -- e' )
\       f applied to x, to a telescope, to e's last m arguments
\   re-head ( e f -- e' )           e's arguments given to f
\   ldecl-name ldecl-type ( ldecl -- x )   ldecl-value ( ldecl -- e | 0 )
\       fields of Lean's own LocalDecl, which local-decl-find (an import) gives; all
\       borrowed, and 0 for one that is no let
\   close ( e first n xt -- e' )    e under the telescope's binders, made by xt:
\       expr-mk-forall or expr-mk-lambda (expr.fs)
\
\ Example: fun (x : A) => f x x, of borrowed name n, type a and term f
\   lx-start  n a 0 local+
\   f 0 local ap 0 local ap  0 1 ['] expr-mk-lambda close  counted  lx-free
\
\ Cost: closing n binders over a term of size s is n + 1 walks (each binder's
\ type and the term). State: one context record, lx. Requires bvars.fs.

base @ decimal
require ./bvars.fs

bridge-open
import: consume-annotations Lean.Expr.consumeTypeAnnotations ( e -- e' )
import: local-decl-find Lean.LocalContext.find? ( lctx fvar-id -- option )
lf-bridge set-current
\ A LocalDecl (Lean/LocalContext.lean): index, fvarId, userName, type, and a let's value.
: ldecl-name ( ldecl -- name ) 2 ctor-get ;
: ldecl-type ( ldecl -- e ) 3 ctor-get ;
: ldecl-value ( ldecl -- e | 0 ) dup obj-tag if 4 ctor-get else drop 0 then ;
lf-bridge-private set-current
begin-structure /lx
  field: lx-kept            \ every object the build made
  field: lx-fvars           \ local i's free variable (a telescope is its cells)
  field: lx-decls           \ local i's name, type, binder info (boxed), and a let's value
end-structure
/lx context-record: lx
: lx-cells ( -- end start ) lx /lx bounds ;
lf-bridge set-current
: lx-free ( -- ) lx-cells held-all-go ;
: lx-start ( -- ) lx-cells held-all-new ;
' lx-free context-teardown
: lx-keep ( x -- x ) dup lx lx-kept held+ ;
: locals# ( -- i ) lx lx-fvars @ array-size ;
: local ( i -- fvar ) lx lx-fvars @ swap array-uget-borrowed ;
lf-bridge-private set-current
: decl@ ( i k -- x ) lx lx-decls @ rot array-uget-borrowed swap ctor-get ;
: fvar-new ( i -- fvar ) 0 box swap box name-mk-num expr-mk-fvar ;
lf-bridge set-current
: local-name ( i -- n ) 0 decl@ ;
: local-type ( i -- e ) 1 decl@ ;
: local-info ( i -- u8 ) 2 decl@ unbox ;
: local-value ( i -- e | box0 ) 3 decl@ ;
lf-bridge-private set-current
\ (value and fvar owned, name and type borrowed)
: decl+ ( name type info value fvar -- ) {: n t info v x :}
  n counted t counted info box v 0 4 0 ctor-n lx lx-decls held+  x lx lx-fvars held+ ;
lf-bridge set-current
: local+ ( name type info -- ) 0 box locals# fvar-new decl+ ;
: known-local+ ( name type info fvar -- ) counted 0 box swap decl+ ;
: known-let+ ( name type value fvar -- ) counted >r counted 0 swap r> decl+ ;
: last-local-gone ( -- ) lx lx-fvars held-pop  lx lx-decls held-pop ;
: open-pi ( pi -- body )
  dup binding-name over binding-domain counted consume-annotations lx-keep
  2 pick binding-info local+  binding-body locals# 1- local expr-instantiate1 lx-keep ;
: ap ( f x -- e ) counted swap counted swap expr-mk-app lx-keep ;
: ap-locals ( f first n -- e ) bounds ?do i local ap loop ;
: ap-last ( f e m -- e' )
  ?dup 0= if drop exit then
  over >r 1- swap app-fn swap recurse r> app-arg ap ;
: re-head ( e f -- e' ) swap dup app-args# ap-last ;
lf-bridge-private set-current
\ e with the telescope's locals abstracted (counted).
: abstracted ( e first n -- r ) swap cells lx lx-fvars @ array-cptr + abstract-cells ;
\ b (consumed) under the binder of local first + k, whose type may use those before it.
: binder ( b first k xt -- b' ) {: b first k xt :}
  first k + {: i :}
  i local-name counted  i local-type first k abstracted
  i local-value dup object? if first k abstracted b 0 expr-mk-let exit then drop
  b i local-info xt execute ;
lf-bridge set-current
: close ( e first n xt -- e' ) {: first n xt :}
  first n abstracted  n begin dup while 1- tuck first swap xt binder swap repeat drop
  lx-keep ;
bridge-close
base !
