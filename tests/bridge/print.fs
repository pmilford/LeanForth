\ Unit tests of src/bridge/print.fs (expr-dbg-to-string), and of the empty part of a name in
\ kexc.fs's msg-name+: a text for each kind of expression, the name a binder gets, the
\ argument borrowed, every block given back, and each allocation refused in turn. The texts
\ of 375 terms and of 146 more, one or more for each branch, are compared with pinned Lean's
\ by report.fs and run-bridge.py (BridgeTest.dbg and dbgLines).
include ../support/heap-watch.fs
include support.fs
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

\ ---- counts, and each allocation refused in turn: the text or the panic, no other text
c-T s" x" cst 0 bv app lam constant in-lam
c-T c-T 0 bv 1 bv app all lam constant in-binders
: blocks-of ( e -- n ) live-blocks @ >r expr-dbg-to-string dec live-blocks @ r> - ;
in-lam blocks-of drop   \ (the first call may keep a block of the runtime's own)
T{ in-lam blocks-of in-binders blocks-of -> 0 0 }T
T{ s" m" mv dup blocks-of swap dec -> 0 }T
T{ 0 box 7 nm# 'mvar execute dup blocks-of swap dec -> 0 }T
: lam-text ( -- s ) in-lam expr-dbg-to-string ;
: lam-text? ( s -- flag )
  dup string-text s" fun (x_1 : T) => x x_1" compare 0= swap dec ;
T{ ' lam-text ' lam-text? rt-internal-panic heap-throw-sweep -> 3 0 }T
T{ in-lam ' expr-dbg-to-string rs-checked lam-text? -> true }T
bye
