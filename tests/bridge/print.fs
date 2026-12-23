\ Unit tests of src/bridge/print.fs (expr-dbg-to-string), and of the empty part of a name in
\ kexc.fs's msg-name+: a text for each kind of expression, the name a binder gets, the
\ argument borrowed, every object given back, and each allocation refused in turn. The texts
\ of 375 terms and of 146 more, one or more for each branch, are compared with pinned Lean's
\ by report.fs and run-bridge.py (BridgeTest.dbg and dbgLines).
include ../support/heap-watch.fs
include support.fs
include leaks.fs
: c-T ( -- e ) s" T" cst ;
\ The text of e, which is let go, is the one given; and e was only borrowed.
: prints? ( e c-addr u -- flag )
  2>r dup rc@ over expr-dbg-to-string ( e rc s )
  dup string-text 2r> compare 0= swap dec -rot over rc@ = swap dec and ;

T{ 3 bv s" #3" prints? -> true }T
T{ s" h" fv s" h" prints? -> true }T
T{ s" m" mv s" ?m" prints? -> true }T
T{ 0 box 7 nm# s" b" nm. 'mvar execute s" ?M.b" prints? -> true }T
T{ zero sort s" Prop" prints? -> true }T
T{ zero succ sort s" Type" prints? -> true }T
T{ s" u" param succ sort s" Type.{u}" prints? -> true }T
T{ s" u" param s" v" param level-mk-max sort s" Sort.{max u v}" prints? -> true }T
T{ s" C" s" u" lmvar cst-u s" C.{?u}" prints? -> true }T
T{ c-T c-T c-T app app s" T (T T)" prints? -> true }T
T{ c-T 0 bv lam s" fun (x : T) => x" prints? -> true }T
T{ c-T 0 bv all s" forall (x : T), x" prints? -> true }T
T{ c-T c-T all s" T -> T" prints? -> true }T
T{ c-T 1 bv all s" T -> #0" prints? -> true }T
T{ 12 nat-lit s" 12" prints? -> true }T
T{ s\" a\"b" str-lit s\" \"a\\\"b\"" prints? -> true }T
T{ s\" \"" str-lit s\" \"\\\"\"" prints? -> true }T

\ ---- the binder's name: x is taken by a constant x, x.y or a free variable x
T{ c-T s" x" cst 0 bv app lam s" fun (x_1 : T) => x x_1" prints? -> true }T
T{ c-T s" x" fv 0 bv app lam s" fun (x_1 : T) => x x_1" prints? -> true }T
T{ c-T s" x_1" fv s" x" cst app lam s" fun (x_2 : T) => x_1 x" prints? -> true }T
T{ c-T c-T 0 bv lam lam s" fun (x : T) (x : T) => x" prints? -> true }T
T{ c-T c-T 0 bv 1 bv app lam lam s" fun (x : T) (x_1 : T) => x_1 x" prints? -> true }T

\ ---- a name's empty part (kexc.fs)
: name-text? ( n c-addr u -- flag )
  2>r s" " msg-new over msg-name+ swap dec dup string-text 2r> compare 0= swap dec ;
T{ s" a" nm s" " nm. s" a.«»" name-text? -> true }T
T{ s" " nm s" «»" name-text? -> true }T
T{ s" a" nm 0 nm# s" a.0" name-text? -> true }T
T{ 0 box s" [anonymous]" name-text? -> true }T
\ In a module's path it stays as it is (Lean's modToFilePath).
T{ s" " msg-new s" a" nm s" " nm. s" /" msg-parts+ string-text s" a/" compare -> 0 }T

\ A literal with many quotes: a loop, no depth.
: quotes ( n -- e ) >r r@ allocate throw dup r@ [char] " fill dup r> str-lit swap free throw ;
T{ 20000 quotes dup expr-dbg-to-string dup string-text nip swap dec swap dec -> 40002 }T

\ ---- every object given back, by one expression of each kind
variable printed
: lost ( e -- n )
  printed !  [: printed @ expr-dbg-to-string dec ;] leaked-by  printed @ dec ;
T{ 3 bv lost s" h" fv lost s" m" mv lost -> 0 0 0 }T
T{ 0 box 7 nm# s" b" nm. 'mvar execute lost 0 box 7 nm# 'mvar execute lost -> 0 0 }T
T{ s" u" param s" v" param level-mk-max sort lost s" C" s" u" lmvar cst-u lost -> 0 0 }T
T{ c-T c-T app lost 12 nat-lit lost s\" a\"b" str-lit lost -> 0 0 0 }T
T{ c-T 0 bv lam lost c-T 0 bv all lost c-T c-T all lost -> 0 0 0 }T
\ An arrow whose body is lowered, a let, a binder named by a number, a name that is taken.
T{ c-T c-T 1 bv app all lost -> 0 }T
: x-let ( -- e ) s" x" nm c-T s" a" cst 0 bv 0 expr-mk-let ;
\ (Its name x taken, so that the name shown is one more object.)
: x-let2 ( -- e ) s" x" nm c-T s" a" cst s" x" cst 0 bv app 0 expr-mk-let ;
T{ x-let lost x-let2 lost -> 0 0 }T
T{ 0 box 7 nm# c-T 0 bv 0 expr-mk-lambda lost -> 0 }T
T{ c-T s" x" cst s" x_1" fv app 0 bv app lam lost -> 0 }T
\ A projection's index above a cell's small numbers, and an mdata.
: big ( -- nat ) -1 cell-to-nat ;
T{ s" S" nm big s" a" cst expr-mk-proj lost 0 box c-T expr-mk-mdata lost -> 0 0 }T

\ ---- each allocation refused in turn: the text or the panic, no other text
c-T s" x" cst 0 bv app lam constant in-lam
: lam-text ( -- s ) in-lam expr-dbg-to-string ;
: lam-text? ( s -- flag )
  dup string-text s" fun (x_1 : T) => x x_1" compare 0= swap dec ;
T{ ' lam-text ' lam-text? rt-internal-panic heap-throw-sweep -> 3 0 }T
T{ in-lam ' expr-dbg-to-string rs-checked lam-text? -> true }T
bye
