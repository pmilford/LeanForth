\ Named arguments (converter batch 1h; docs/user/CONVERT.md): f a (x := e)
\ b, a constant applied, as Lean's elabAppArgs takes it (Lean/Elab/
\ App.lean, main 926-946), written with every binder of f given, @ f, then
\ each argument past f's binders with $. f's binders in order: one that a
\ named argument names takes its value; else an implicit or instance one
\ is _ (addImplicitArg; at an instance binder @'s _ is synthesized as
\ Lean's mkInstMVar, 899-919), a strict-implicit one _ while arguments
\ remain (891-897), an explicit one the next positional argument, or _
\ when none is left but a named argument left names a later binder whose
\ type mentions it (findNamedArgDependsOn?, 320-346, 858-866). Where Lean
\ does anything else the theorem stops: an explicit binder it eta-expands
\ (867-869) or fills with its default (827-848), binders it leaves
\ unapplied (finalize; LeanForth's @ takes them all), a named argument no
\ binder takes, a function it elaborates as an eliminator
\ (shouldElabAsElim, 1322-1328), data without Lean's binder names
\ (cv-named-why), a function other than a constant (a local, @f, (f)).
\ f's binders are implicit.fs's cv-binder's; whether a type mentions an
\ earlier binder is cv-depends?'s; the command line sets both (cli/
\ convert-stored.fs, cli/leanforth-convert.fs), the tests their own.
\ Untrusted: a term other than Lean's is a bug that check's comparison
\ with Lean finds. State: the record cvn, for one application
\ while its arguments are placed (before any is written); cv-nameds and
\ cv-argv as convert.fs keeps them.
\   theorem t (a : Nat) (h : a = a) : a = a := by exact Eq.symm (h := h)
\   gives  _ _ _ h @ Eq.symm by-exact  (α, a and b holes, h named)

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/find.fs
require ./implicit.fs

defer cv-named-why ( c-addr u -- why | 0 )  \ why f's named arguments are not placed
defer cv-depends? ( k j c-addr u -- flag )  \ f's binder j's type mentions binder k

begin-structure /cvn
  2 cells +field cvn-f        \ the function's full name, kept in cv-names
  2 cells +field cvn-sought   \ a name sought among the binders or the named
  field: cvn-n   field: cvn-k   field: cvn-kind   \ f's binders, the one in hand
  field: cvn-p   field: cvn-end   \ the next positional argument, the frame's end
  field: cvn-e                    \ f's explicit binders before the one in hand
  field: cvn-left                 \ the named arguments not taken
end-structure
/cvn context-record: cvn
: cvn-stop ( why -- ) cv-stop-here ;
: cvn-unnamed ( -- why ) c" a named argument without Lean's binder names" ;
: cvn-unplaced ( -- ) c" a named argument the converter cannot place" cvn-stop ;
:noname ( c-addr u -- why ) 2drop cvn-unnamed ; is cv-named-why
:noname ( k j c-addr u -- flag ) 2drop 2drop cvn-unnamed cvn-stop ; is cv-depends?

\ ---- The named arguments, in cv-nameds: (x := e), or 0 once taken.
: cvn-name ( stx -- c-addr u ) 1 stx-get cv-name ;
: cvn-named? ( x i -- x flag )
  cv-nameds slab-at @ dup if cvn-name cvn cvn-sought 2@ compare 0= then ;
: cvn-find ( c-addr u -- i true | false )
  cvn cvn-sought 2! 0 cv-nameds slab-count ['] cvn-named? find-index ;
: cvn-take ( i -- ) \ its value placed
  cv-nameds slab-at dup @ 3 stx-get cv-push-arg 0 swap ! -1 cvn cvn-left +! ;

\ ---- f's binders: the first after k with the name sought; whether a
\ named argument left names one whose type mentions binder k.
: cvn-binder ( j -- n-addr n-u kind true | false ) cvn cvn-f 2@ rot cv-binder ;
: cvn-later? ( x i -- x flag )
  over + cvn-binder if drop cvn cvn-sought 2@ compare 0= else false then ;
: cvn-later ( c-addr u -- j true | false )
  cvn cvn-sought 2! cvn cvn-k @ 1+ dup cvn cvn-n @ over - ['] cvn-later? find-index
  if + true else drop false then ;
: cvn-dep? ( x i -- x flag )
  cv-nameds slab-at @ dup 0= if exit then cvn-name cvn-later 0= if false exit then
  cvn cvn-k @ swap cvn cvn-f 2@ cv-depends? ;
: cvn-depended? ( -- flag )
  0 cv-nameds slab-count ['] cvn-dep? find-index dup if nip then ;

\ ---- Binder k placed by its kind (Lean's numbering), each a plan entry
\ pushed on cv-argv.
: cvn-hole ( -- ) cv-hole cv-push-arg ;
: cvn-arg? ( -- flag ) cvn cvn-p @ cvn cvn-end @ < ;
: cvn-positional ( -- ) cvn cvn-p @ cv-argv slab-at @ cv-push-arg 1 cvn cvn-p +! ;
: cvn-unfilled ( -- )
  c" binders left after the named arguments (@ takes them all)" cvn-stop ;
: cvn-default? ( -- flag ) cvn cvn-f 2@ cvn cvn-e @ cv-default? ;
: cvn-left-out ( -- ) \ no positional argument: Lean's default, a hole, eta
  cvn-default? if c" an argument left out that has a default" cvn-stop then
  cvn cvn-left @ 0= if cvn-unfilled then
  cvn-depended? 0= if c" a named argument Lean eta-expands for" cvn-stop then cvn-hole ;
: cvn-explicit ( -- )
  cvn-arg? if cvn-positional else cvn-left-out then 1 cvn cvn-e +! ;
: cvn-strict ( -- ) cvn-arg? cvn cvn-left @ or 0= if cvn-unfilled then cvn-hole ;
: cvn-by-kind ( kind -- ) \ 0 explicit, 2 strict-implicit, else implicit or instance
  dup 0= if drop cvn-explicit exit then 2 = if cvn-strict else cvn-hole then ;
: cvn-step ( n-addr n-u kind -- )
  cvn cvn-kind ! cvn-find if cvn-take else cvn cvn-kind @ cvn-by-kind then ;
: cvn-walk ( -- ) \ each of f's binders, as many as @ takes
  cvn cvn-n @ 0 ?do i cvn cvn-k ! i cvn-binder 0= if cvn-unplaced then cvn-step loop ;

\ ---- The plan: the binders' arguments, then the positional ones past
\ them, in place of the frame's arguments; then written.
: cvn-rest ( -- ) cvn cvn-end @ cvn cvn-p @ ?do i cv-argv slab-at @ cv-push-arg loop ;
: cvn-planned ( -- n ) cv-argv slab-count cvn cvn-end @ - ;
: cvn-shift ( -- )
  cvn cvn-end @ cv-argv slab-at cv cv-from @ cv-argv slab-at cvn-planned cells move
  cv cv-from @ cvn-planned + cv-argv slab-cut ;
: cvn-write ( f-addr f-u n -- ) \ the first n arguments, @ f, the rest each with $
  cv cv-from @ + cv cv-from @ over cv-args >r s" @" cv-pair r> cv-rest$ ;
: cvn-start ( c-addr u -- )
  2dup cvn cvn-f 2! ['] cv-arity-all cv-taken cvn cvn-n ! 2drop cv cv-from @ cvn cvn-p !
  cv-argv slab-count cvn cvn-end ! cv-nameds slab-count cvn cvn-left ! 0 cvn cvn-e ! ;
: cvn-placed ( -- ) \ every named argument taken
  cvn cvn-left @ if c" a named argument no binder takes" cvn-stop then
  0 cv-nameds slab-cut ;
: cvn-call ( c-addr u -- ) \ f, kept
  2dup cv-named-why ?dup if cvn-stop then cvn-start cvn-walk cvn-placed cvn-rest cvn-shift
  cvn cvn-f 2@ cvn cvn-n @ cvn-write ;
:noname ( head -- )
  dup cv cv-here ! cv-constant-ident 0=
  if c" a named argument to no constant" cvn-stop then
  cv-keep cvn-call ;
is cv-named-call

base !   \ the BASE this file was loaded with
