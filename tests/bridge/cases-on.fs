\ Unit tests of src/bridge/cases-on.fs (docs/development/BRIDGE.md, "casesOn"): the
\ definition T.casesOn that mk-cases-on answers for an enumeration, a recursive type, a
\ proposition, a type with a parameter and a nested type, each accepted by LeanForth's
\ kernel; each answer Lean gives when there is none; memory running out. The definitions
\ themselves are compared with Lean's in tests/bridge/recursors-bulk.fs.
include ../support/heap-watch.fs
include support.fs
include env-double.fs

: list1 ( x -- list ) none list-cons ;
: list2 ( x y -- list ) list1 list-cons ;
: bind ( name u type body info -- e ) {: a u t b i :} a u nm t b i expr-mk-forall ;
: ctor ( c-addr u c-addr' u' type -- ctor ) >r 2swap nm -rot nm. r> 0 ctor-2 ;
\ inductive NAME.{params} : type | ctors, with n parameters.
: block ( ctors c-addr u type params n -- decl ) {: cs a u t ps n :}
  ps n box a u nm t cs 0 ctor-3 list1 kind-induct 3 1 ctor-n 0 swap 3 cells u8-field! ;

\ inductive PUnit.{u} : Sort u | unit, which a casesOn of a nested type names.
: u-name ( -- n ) s" u" nm ;
: PU ( -- e ) s" PUnit" nm u-name level-mk-param list1 expr-mk-const ;
: PUnit ( -- decl )
  s" PUnit" s" unit" PU ctor list1 s" PUnit" u-name level-mk-param sort u-name list1 0 block ;
: E ( -- e ) s" E" cst ;
: enum ( -- decl )
  s" E" s" a" E ctor s" E" s" b" E ctor list2 s" E" type0 none 0 block ;
\ inductive N | z | s (n : N)
: N ( -- e ) s" N" cst ;
: nats ( -- decl )
  s" N" s" z" N ctor s" N" s" s" s" n" N N 0 bind ctor list2 s" N" type0 none 0 block ;
\ inductive P : Prop | a | b, which eliminates into Prop alone.
: P ( -- e ) s" P" cst ;
: props ( -- decl ) s" P" s" a" P ctor s" P" s" b" P ctor list2 s" P" prop none 0 block ;
\ inductive L (A : Type) | nil | cons (a : A) (l : L A)
: lst ( e -- e' ) s" L" cst swap app ;
: lists ( -- decl )
  s" L" s" nil" s" A" type0 0 bv lst 0 bind ctor
  s" L" s" cons" s" A" type0 s" a" 0 bv s" l" 1 bv lst 2 bv lst 0 bind 0 bind 0 bind ctor
  list2 s" L" s" A" type0 type0 0 bind none 1 block ;
\ inductive T | mk (f : L T)
: T' ( -- e ) s" T" cst ;
: trees ( -- decl )
  s" T" s" mk" s" f" T' lst T' 0 bind ctor list1 s" T" type0 none 0 block ;
\ inductive R | mk (f : N -> R), whose field gives an R only under a binder.
: R' ( -- e ) s" R" cst ;
: refls ( -- decl )
  s" R" s" mk" s" f" s" x" N R' 0 bind R' 0 bind ctor list1 s" R" type0 none 0 block ;
\ mutual inductive Ma | a end, inductive Mb | b (x : Ma) (y : Mb): Mb is the block's second type.
: member ( ctors c-addr u -- ind-type ) {: cs a u :} a u nm type0 cs 0 ctor-3 ;
: pair ( -- decl )
  none 0 box  s" Ma" s" a" s" Ma" cst ctor list1 s" Ma" member
  s" Mb" s" b" s" x" s" Ma" cst s" y" s" Mb" cst s" Mb" cst 0 bind 0 bind ctor list1 s" Mb" member
  list2 kind-induct 3 1 ctor-n 0 swap 3 cells u8-field! ;

none PUnit add took enum add took nats add took props add took lists add took
trees add took refls add took pair add took constant env
: cases ( c-addr u -- r ) env ref -rot nm dup >r mk-cases-on r> dec ;
: made ( c-addr u -- decl ) cases dup obj-tag 1 <> abort" no casesOn" 0 ctor-get ;

\ ---- LeanForth's kernel accepts each; its name, kind, hints, safety, parameters.
: added? ( c-addr u -- flag ) made env ref swap add obj-tag 1 = ;
T{ s" PUnit" added? s" E" added? s" N" added? s" P" added? -> true true true true }T
T{ s" L" added? s" T" added? -> true true }T
T{ s" R" added? s" Ma" added? s" Mb" added? -> true true true }T
T{ s" N" made dup decl-kind swap decl-val dup kind-defn val-safety
   swap 2 ctor-get unbox -> kind-defn 1 1 }T
T{ s" N" made decl-val val-name s" N" nm s" casesOn" nm. name-eq -> 1 }T
\ The shared words behind it: a part put after a name, given as a text or as a String.
T{ s" N" nm s" x" name-dot s" N" nm s" x" nm. name-eq -> 1 }T
T{ s" N" nm s" x" mk-string name-child s" N" nm s" y" nm. name-eq -> 0 }T
: levels# ( c-addr u -- n ) made decl-val val-params list-length ;
T{ s" N" levels# s" P" levels# s" PUnit" levels# -> 1 0 2 }T
\ The binders: the motive, the major premise, a minor premise a constructor; L's parameter.
: pis ( e -- n ) 0 swap begin dup expr-kind k-pi = while binding-body swap 1+ swap repeat drop ;
: binders ( c-addr u -- n ) made decl-val val-type pis ;
T{ s" E" binders s" N" binders s" L" binders s" T" binders -> 4 4 5 3 }T
T{ s" R" binders s" Ma" binders s" Mb" binders -> 3 3 3 }T
\ N.s's minor premise has its field alone, without the induction hypothesis.
: last-minor ( e -- e' ) begin dup binding-body expr-kind k-pi = while binding-body repeat
  binding-domain ;
T{ s" N" made decl-val val-type last-minor pis -> 1 }T
\ So has R.mk's, whose hypothesis is a function (x : N) -> motive (f x); Mb.b keeps both fields.
T{ s" R" made decl-val val-type last-minor pis s" Mb" made decl-val val-type last-minor pis -> 1 2 }T

\ ---- An unsafe type gives an unsafe casesOn (elab refuses unsafe blocks before this, so the
\ type is marked by hand); a safe one a safe casesOn. Lean's code: 0 unsafe, 1 safe.
none enum add took constant env-u
: E-val ( kenv -- val ) ref s" E" nm environment-find option-held cinfo-val ;
: unsafe! ( ind-val -- ) 1 swap 6 cells 1+ u8-field! drop ;
: safety ( kenv -- code )
  ref s" E" nm mk-cases-on 0 ctor-get decl-val kind-defn val-safety ;
T{ env-u E-val ind-unsafe? env-u safety -> false 1 }T
T{ env-u E-val unsafe! env-u E-val ind-unsafe? env-u safety -> true 0 }T

\ ---- None: a name the environment lacks, a constant that is no inductive type, and a type
\ whose recursor is missing.
T{ s" Z" cases exc# -> 0 }T
T{ s" Z" cases 0 ctor-get 1 ctor-get s" Z" nm name-eq -> 1 }T
T{ s" E" nm s" a" nm. env ref swap mk-cases-on
   s" error in 'casesOn' generation, 'E.a' is not an inductive datatype" says? -> true }T
none enum add took tl constant no-rec
T{ no-rec ref s" E" nm mk-cases-on dup exc# swap 0 ctor-get 1 ctor-get
   s" E" nm s" rec" nm. name-eq -> 0 1 }T

\ ---- Memory: given back by a run, and running out at any point is Lean's panic.
: ok-or-memory? ( r -- flag ) dup obj-tag 1 = swap dec ;
: tree-run ( -- r ) s" T" cases ;
T{ ' tree-run ' ok-or-memory? rt-internal-panic heap-throw-sweep nip -> 0 }T
bye
