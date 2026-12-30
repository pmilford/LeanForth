\ The four constants of `init_quot` (docs/adr/0037-quotient-in-the-session.md) as Lean's
\ objects: what quot.cpp 57-101 builds, binder names and kinds included, since they go
\ into Lean's map and into module files; and the two types that Eq must have for them
\ (quot.cpp 27-44). Untrusted: the kernel compares each with its own (kernel/quot.fs).
\
\ Words (lf-bridge):
\   quot-infos ( -- cinfos )  a new Lean Array of the ConstantInfos of Quot, Quot.mk,
\       Quot.lift and Quot.ind, in Lean's order
\   quot-names ( -- names )  their names, a new List
\   eq-type ( l -- e )  {α : Sort l} -> α -> α -> Prop; the level is consumed
\   eq-refl-type ( l -- e )  {α : Sort l} -> (a : α) -> @Eq.{l} α a a
\
\ Example (with a seed's Lean loaded and bound):
\   quot-infos dup 0 array-uget-borrowed cinfo-val val-type expr-kind .   \ 7, a forallE
\
\ State: none. An index below is a de Bruijn index: 0 is the innermost binder's variable.

base @ decimal
require ./decl.fs
require ./closure.fs

bridge-open
lf-bridge-private set-current
\ BinderInfo, as Lean's elaborator numbers it.
0 constant explicit   1 constant implicit
: level-of ( c-addr u -- l ) dotted level-mk-param ;
: level-u ( -- l ) s" u" level-of ;
: level-v ( -- l ) s" v" level-of ;
: bound ( i -- e ) box expr-mk-bvar ;
: prop-type ( -- e ) 0 box expr-mk-sort ;
: const-at ( c-addr u l -- e ) >r dotted r> 0 box list-cons expr-mk-const ;
: pi ( type body c-addr u info -- e ) {: info :} dotted -rot info expr-mk-forall ;
: arrow ( type body -- e ) s" a" explicit pi ;   \ (body one binder deeper)
: over-sort ( body l -- e ) expr-mk-sort swap s" α" implicit pi ;   \ {α : Sort l} ->
\ α -> α -> Prop, with α the variable i.
: relation ( i -- e ) dup bound swap 1+ bound prop-type arrow arrow ;
\ {α : Sort u} -> (r : α -> α -> Prop) ->, r with that binder kind.
: over-relation ( body info -- e )
  {: info :} 0 relation swap s" r" info pi  level-u over-sort ;
\ @C.{u} α r, with r the variable i and α the next.
: over-r ( i c-addr u -- e )
  level-u const-at  over 1+ bound expr-mk-app  swap bound expr-mk-app ;
: quot-at ( i -- e ) s" Quot" over-r ;
: applied ( i j -- e ) ['] bound 2each expr-mk-app ;

: quot-type ( -- e ) level-u expr-mk-sort explicit over-relation ;
: mk-type ( -- e ) 1 bound 1 quot-at s" a" explicit pi  explicit over-relation ;
\ (a b : α) -> r a b -> f a = f b, after α, r, β and f.
: images-equal ( -- e )   \ after a, b and the proof too
  s" Eq" level-v const-at  4 bound expr-mk-app  3 2 applied expr-mk-app
  3 1 applied expr-mk-app ;
: respects ( -- e )
  4 1 applied 0 bound expr-mk-app images-equal arrow
  4 bound swap s" b" explicit pi  3 bound swap s" a" explicit pi ;
: lift-type ( -- e )
  respects  3 quot-at 3 bound arrow  arrow
  2 bound 1 bound arrow swap s" f" explicit pi
  level-v expr-mk-sort swap s" β" implicit pi  implicit over-relation ;
: ind-type ( -- e )
  2 quot-at 2 0 applied s" q" explicit pi
  2 bound  1 bound 2 s" Quot.mk" over-r 0 bound expr-mk-app expr-mk-app
  s" a" explicit pi  swap s" mk" explicit pi
  0 quot-at prop-type arrow swap s" β" implicit pi  implicit over-relation ;

: name-u ( -- names ) s" u" dotted 0 box list-cons ;
: names-uv ( -- names ) s" u" dotted s" v" dotted 0 box list-cons list-cons ;
\ The k-th of quot-texts, whose place is its QuotKind too.
: quot-info ( params type k -- cinfo )
  {: k :} k quot-texts texts-at dotted -rot cval-new k quotv-new
  dup info-quot cinfo-new swap dec ;
lf-bridge set-current
: quot-names ( -- names )
  0 box 0 3 do i quot-texts texts-at dotted swap list-cons -1 +loop ;
: quot-infos ( -- cinfos )
  mk-empty-array
  name-u quot-type 0 quot-info array-push  name-u mk-type 1 quot-info array-push
  names-uv lift-type 2 quot-info array-push  name-u ind-type 3 quot-info array-push ;
: eq-type ( l -- e ) 0 relation swap over-sort ;
: eq-refl-type ( l -- e )
  dup inc dup >r s" Eq" rot const-at
  1 bound expr-mk-app 0 bound expr-mk-app 0 bound expr-mk-app
  0 bound swap s" a" explicit pi  r> over-sort ;
bridge-close
base !
