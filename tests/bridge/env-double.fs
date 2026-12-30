\ A double of Lean's Kernel.Environment for the add path's tests (add-decl.fs, ../cli/elab.fs):
\ a Lean List of ConstantInfos, newest first, bound to the bridge's imports by their Lean
\ names; and the declarations those tests add. Included after support.fs.

\ ---- The Environment double: find? scans the List, add conses.
: cinfo-nm ( cinfo -- n ) 0 ctor-get 0 ctor-get 0 ctor-get ;
\ (A final Environment, tests/cli/elab.fs's, is an object of tag 2 that holds the List second.
\ Its map can give a constant under a name that is not the constant's: `forged` under `forged-as`.)
variable forged   variable forged-as
: forged? ( n -- flag ) forged @ 0<> dup if drop forged-as @ name-eq 0<> else nip then ;
: scan-env ( env n -- cinfo | 0 )
  over scalar? 0= if over obj-tag 2 = if
    dup forged? if 2drop forged @ exit then  swap 1 ctor-get swap then then
  swap begin dup scalar? 0= while
    2dup hd dup scalar? if 2drop 0 else cinfo-nm name-eq then if nip hd exit then tl repeat
  2drop 0 ;
: find-double ( env n -- opt )
  2dup scan-env dup if dup inc option-some else drop 0 box then >r dec dec r> ;
\ An elaboration Environment as far as it is read as an object: its base, two views, which
\ are the kernel's Environment twice (counted). Elsewhere the kernel's stands for it.
: as-env ( kenv -- env ) dup inc dup inc dup 0 ctor-2 1 ctor-1 ;
: as-env? ( x -- flag ) dup scalar? if drop false else dup ctor-num-objs dup 1 = swap 8 = or swap obj-tag 1 = and then ;
\ The same with all of an Environment's fields: x is what it realized of the imports.
: whole-env ( kenv x -- env )
  {: x :}  as-env 0 ctor-get  0 box 0 box 0 box 0 box x 0 box 0 box  1 8 1 ctor-n  0 swap 8 cells u8-field! ;
: base-of ( env -- kenv ) 0 ctor-get 0 ctor-get ;
\ (Its flag quotInit: a member of the List that is a scalar.)
0 box constant quot-mark
: quot-marked? ( env -- flag )
  begin dup scalar? 0= while dup hd scalar? if drop true exit then tl repeat drop false ;
get-current lean-code set-current
: Lean.Kernel.Environment.find? ( env n -- opt ) find-double ;
: _private.Lean.Environment.0.Lean.Kernel.Environment.add ( env c -- env' ) swap list-cons ;
: _private.Lean.Environment.0.Lean.Kernel.Environment.isQuotInit ( env -- u8 )
  dup quot-marked? 1 and swap dec ;
: _private.Lean.Environment.0.Lean.Kernel.Environment.markQuotInit ( env -- env' )
  quot-mark swap list-cons ;
: Lean.Environment.toKernelEnv ( env -- kenv )
  dup as-env? if dup base-of dup inc swap dec then ;
\ (A LocalContext: a List of LocalDecls, index, free variable's name, user's name, type
\ and value; tag 1 for a let variable.)
: Lean.LocalContext.mkEmpty ( unit -- lctx ) ;
: Lean.LocalContext.mkLocalDecl ( lctx id name type info kind -- lctx' )
  {: l id n t i k :} 0 box id n t 0 4 2 ctor-n  dup 4 cells i ctor-set-uint8  l list-cons ;
: Lean.LocalContext.mkLetDecl ( lctx id name type value nondep kind -- lctx' )
  2drop {: l id n t v :} 0 box id n t v 1 5 2 ctor-n  l list-cons ;
\ (A token here is a boxed Bool; the IO world is the compiled word's last argument.)
: IO.CancelToken.isSet ( tk w -- u8 ) drop unbox ;
: _private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd ( env k d -- env' )
  dec swap dec ;
set-current
bridge-bind
\ The Environment that the file imported, as Lean's front end marks it (0 for none).
lf-rt-private order+
: file! ( kenv | 0 -- ) dup if as-env then first-marked ! ;
previous

\ ---- Objects: names, values, declarations.
: prop ( -- e ) zero sort ;
: type0 ( -- e ) zero succ sort ;
: none ( -- list ) 0 box ;
: one ( c-addr u -- list ) nm 0 box list-cons ;
: cval ( name params type -- cval ) 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: flag-at ( o offset u -- o ) >r over swap r> ctor-set-uint8 ;
: axiom-val ( cval unsafe -- val ) >r 0 1 1 alloc-ctor 0 field! 1 cells r> flag-at ;
: regular ( h -- hints ) >r 2 0 4 alloc-ctor dup 0 r> ctor-set-uint32 ;
: defn-val ( cval value hints all safety -- val )
  >r 0 4 1 alloc-ctor 3 field! 2 field! 1 field! 0 field! 4 cells r> flag-at ;
: thm-val ( cval value all -- val ) 0 3 0 alloc-ctor 2 field! 1 field! 0 field! ;
: opaque-val ( cval value all unsafe -- val )
  >r 0 3 1 alloc-ctor 2 field! 1 field! 0 field! 3 cells r> flag-at ;
: decl ( val kind -- decl ) ctor-1 ;
: ci ( decl -- cinfo ) dup obj-tag swap decl-val swap cinfo-new ;   \ its constant, as an environment has it
s" A" nm constant nA
: A ( -- e ) nA dup inc 0 box expr-mk-const ;
\ The "all" list of a declaration: its own name, shared.
: own ( n -- n all ) dup dup inc 0 box list-cons ;
\ axiom A : Prop; theorem t : A -> A := fun x => x; def d : Prop := A (height 1);
\ opaque o : Prop := A.
: ax ( c-addr u type unsafe -- decl ) {: a u t f :} a u nm none t cval f axiom-val 0 decl ;
: ax-A ( -- decl ) s" A" prop 0 ax ;
: thm ( c-addr u type value -- decl ) {: a u t v :}
  a u nm own {: n all :} n none t cval v all thm-val 2 decl ;
: thm-t ( -- decl ) s" t" A A all A 0 bv lam thm ;
: def ( c-addr u type value safety -- decl ) {: a u t v sf :}
  a u nm own {: n all :} n none t cval v 1 regular all sf defn-val 1 decl ;
: def-d ( -- decl ) s" d" prop A 1 def ;
: opq ( c-addr u type value unsafe -- decl ) {: a u t v f :}
  a u nm own {: n all :} n none t cval v all f opaque-val 3 decl ;
: opq-o ( -- decl ) s" o" prop A 0 opq ;

\ An inductive declaration of n parameters over a List of types; a type and a constructor of
\ one.
: type-decl ( name type ctors -- ind ) 0 ctor-3 ;
: ctor-decl ( name type -- ctor ) 0 ctor-2 ;
: block-of ( params n types unsafe -- decl )
  >r >r box r> 6 3 1 ctor-n r> swap 3 cells u8-field! ;
: loosened ( decl -- decl ) dup 3 cells 1 ctor-set-uint8 ;   \ the same block, unsafe

\ ---- An add, and its answer: the new environment, the exception (its tag, its text).
: add ( kenv decl -- r ) >r 0 0 r> 0 box add-decl ;
: took ( r -- kenv ) dup obj-tag 1 <> abort" the add was refused" 0 ctor-get ;
: exc# ( r -- tag ) dup obj-tag 0= if 0 ctor-get obj-tag else drop -1 then ;
: says? ( r c-addr u -- flag ) rot 0 ctor-get 0 ctor-get string-text 2swap search nip nip ;
: ref ( x -- x ) dup inc ;
