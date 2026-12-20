\ Unit tests of src/rt/interp.fs: the IR interpreter's exports an import reaches, on stand-ins for
\ the image's hooks and Lean's exports (the image's own, src/il/image.fs, has tests/il/image.fs;
\ the whole import, tests/il/fixtures/Import.lean). Each outcome of lean_eval_const: the sorry
\ error, the unknown declaration, a nullary constant boxed by each kind of IR type, a struct's
\ "not implemented yet", a function's closure, and LeanForth's refusal of code it lacks.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/interp.fs
lf-rt order+ lf-rt-private order+ lf-rt-hooks order+

: str ( addr u -- s ) mk-string ;
: text= ( s addr u -- flag ) rot dup >r string-text compare 0= r> dec ;
: lean-name ( addr u -- n ) str 0 box swap name-mk-str ;
: leaf ( -- o ) 0 0 0 alloc-ctor ;

\ ---- The image's hooks before an image sets them: no constant, no function, no names.
T{ 0 box image-constant 0 box image-function -> false false }T
: unset-name ( -- code ) 0 box 1 ['] image-name catch nip nip ;
T{ unset-name -> rt-unlinked }T

\ ---- run-mod-init-core: no image holds no symbol; an image's answer as IO ok of a Bool.
T{ s" initialize_Init" str dup run-mod-init-core swap dec io-result-take-value -> 0 box }T
: holds-init ( c-addr u -- n ) 2dup s" initialize_Cut" compare 0= >r
  s" initialize_Init" compare 0= 1 and r> or ;
' holds-init is image-init?
T{ s" initialize_Init" str dup run-mod-init-core swap dec io-result-take-value -> 1 box }T
T{ s" initialize_Std" str dup run-mod-init-core swap dec io-result-take-value -> 0 box }T
\ One the seed cut (a P record of a --reached seed): refused, the symbol on standard error.
.( a "the seed cut the initialisers of initialize_Cut" line on stderr is expected) cr
: cut-code ( -- code ) s" initialize_Cut" str dup ['] run-mod-init-core catch nip swap dec ;
T{ cut-code -> rt-init-cut }T

\ ---- eval-const on stand-ins: a Name's text is its last component; the hooks give their
\ answers from the variables below and consume their arguments, as Lean's exports do.
:noname ( n escape -- s ) drop 1 ctor-get dup inc ; is image-name
variable sorry-answer  variable decl-answer  variable constant-answer  variable function-answer
: answer ( a-addr -- x ) @ dup inc ;
:noname ( env n -- opt ) dec dec sorry-answer answer ; is decl-get-sorry-dep
:noname ( env n -- opt ) dec dec decl-answer answer ; is ir-find-env-decl
:noname ( n -- v true | false ) drop constant-answer @ ?dup 0<> ; is image-constant
:noname ( n -- xt true | false ) drop function-answer @ ?dup 0<> ; is image-function
\ A Decl.fdecl of n parameters and the IR type t (fields f, xs, type, body, info).
: params ( n -- a ) mk-empty-array swap 0 ?do 0 box array-push loop ;
: decl ( n t -- decl ) 0 5 0 alloc-ctor >r s" f" lean-name r@ 0 rot ctor-set swap params r@ 1 rot
  ctor-set r@ 2 rot ctor-set r@ 3 0 box ctor-set r@ 4 0 box ctor-set r> ;
: some ( x -- opt ) option-some ;
: no-sorry ( -- ) 0 box sorry-answer ! ;
: eval ( -- r ) leaf leaf s" f" lean-name 3dup eval-const >r dec dec dec r> ;
: except-text ( r -- c-addr u ) dup obj-tag 0= swap 0 ctor-get string-text ;
\ The sorry error, before any lookup; the unknown declaration.
T{ s" bad" lean-name some sorry-answer ! eval except-text
   s" cannot evaluate code because 'bad' uses 'sorry' and/or contains errors" compare -> true 0 }T
T{ no-sorry 0 box decl-answer ! eval except-text s" (interpreter) unknown declaration 'f'" compare
   -> true 0 }T
\ A constant: an object's count raised; scalars boxed by their IR type (box_t); a struct none.
: const-eval ( v t -- r ) no-sorry 0 swap decl some decl-answer ! constant-answer ! eval ;
T{ leaf dup 7 box const-eval dup obj-tag swap 0 ctor-get rot tuck = swap rc@ -> 1 true 2 }T
T{ 9 1 box const-eval dup obj-tag swap 0 ctor-get -> 1 9 box }T
T{ 5 4 box const-eval dup obj-tag swap 0 ctor-get unbox-uint64 -> 1 5 }T
T{ 3 0 box const-eval 0 ctor-get ptr-tag -> 0 }T
T{ 2 9 box const-eval 0 ctor-get ptr-tag -> 0 }T
T{ 9 box 12 box const-eval 0 ctor-get -> 9 box }T
T{ 1 0 0 alloc-ctor 2 const-eval except-text s" not implemented yet" compare -> true 0 }T
\ A function of two parameters: a closure of its code taking both.
: two ( a b -- c ) drop ;
T{ no-sorry 2 7 box decl some decl-answer ! ' two function-answer ! eval dup obj-tag swap
   0 ctor-get dup closure-arity over closure-num-fixed rot closure-fun@ -> 1 2 0 ' two }T
\ Code the image lacks: refused, the name on standard error.
.( a "no compiled code" line on stderr is expected) cr
T{ 0 constant-answer ! 0 7 box decl some decl-answer ! ' eval catch -> rt-no-interpreter }T
T{ 0 function-answer ! 2 7 box decl some decl-answer ! ' eval catch -> rt-no-interpreter }T
cr .( src/rt/interp.fs: all tests passed) cr
bye
