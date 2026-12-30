\ Unit tests of src/rt/interp.fs: the IR interpreter's exports an import reaches, on stand-ins for
\ the image's hooks and Lean's exports (the image's own, src/il/image.fs, has tests/il/image.fs;
\ the whole import, tests/il/fixtures/Import.lean). Each outcome of lean_eval_const: the sorry
\ error, the unknown declaration, a nullary constant boxed by each kind of IR type, a struct's
\ "not implemented yet", a function's closure, and LeanForth's refusal of code it lacks; and
\ of lean_run_init: an ok value kept by its type, an IO error, an exception.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/rt/interp.fs
lf-rt order+ lf-rt-private order+ lf-rt-hooks order+

: str ( addr u -- s ) mk-string ;
: text= ( s addr u -- flag ) rot dup >r string-text compare 0= r> dec ;
: lean-name ( addr u -- n ) str 0 box swap name-mk-str ;
: leaf ( -- o ) 0 0 0 alloc-ctor ;

\ ---- The hooks before an image sets them: no code, no names.
: hook-code ( xt -- code ) 0 box 0 box rot catch nip nip ;
T{ ' code-value hook-code ' code-boxed hook-code -> rt-no-interpreter rt-no-interpreter }T
T{ 7 ' code-init! hook-code nip -> rt-no-interpreter }T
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
\ Option.getBool on a stand-in: the options hold prefer (or nothing, -1) under Lean's name.
variable prefer  -1 prefer !
: prefer-name? ( n -- flag ) dup 1 ctor-get string-text s" prefer_native" compare 0=
  swap 0 ctor-get 1 ctor-get string-text s" interpreter" compare 0= and ;
:noname ( opts n default -- flag ) over prefer-name? 0= throw  heartbeats@ 7 + heartbeats!
  prefer @ 0< 0= if drop prefer @ then swap dec swap dec ; is options-get-bool
:noname ( env n -- opt ) dec dec sorry-answer answer ; is decl-get-sorry-dep
:noname ( env n -- opt ) dec dec decl-answer answer ; is ir-find-env-decl
:noname ( env n -- v ) 2drop constant-answer @ ; is code-value
:noname ( env n -- xt ) 2drop function-answer @ ; is code-boxed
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
\ The name of the sorry given back: the one count left is the answer's.
T{ s" bad" lean-name dup some sorry-answer ! eval dec rc@ -> 1 }T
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
\ Every scalar type of the tables, boxed by eval-const as its own words box it and unboxed again
\ by run-init: Float UInt8 UInt16 UInt32 UInt64 USize and Float32, each at its largest value.
create scalar-types  0 , -1 , ' box-float , ' unbox-float ,  1 , 255 , ' box , ' unbox ,
  2 , 65535 , ' box , ' unbox ,  3 , 4294967295 , ' box-uint32 , ' unbox-uint32 ,
  4 , -1 , ' box-uint64 , ' unbox-uint64 ,  5 , -1 , ' box-usize , ' unbox-usize ,
  9 , 4294967295 , ' box-float32 , ' unbox-float32 ,
7 constant /scalar-types
: scalar-row ( i -- xt-unbox xt-box v t )
  4 * cells scalar-types + dup 2 cells + 2@ rot 2@ ;
: scalar-boxed? ( i -- flag ) scalar-row {: un bx v t :}
  v t box const-eval 0 ctor-get dup scalar? v bx execute scalar? = swap un execute v = and ;
: all-scalars ( xt -- n ) 0 /scalar-types 0 ?do over i swap execute - loop nip ;
T{ ' scalar-boxed? all-scalars -> /scalar-types }T
\ A function of two parameters: a closure of its code taking both.
: two ( a b -- c ) drop ;
T{ no-sorry 2 7 box decl some decl-answer ! ' two function-answer ! eval dup obj-tag swap
   0 ctor-get dup closure-arity over closure-num-fixed rot closure-fun@ -> 1 2 0 ' two }T
\ The arguments stay the caller's: each hook got a count of its own.
: borrowed ( -- n1 n2 n3 ) leaf leaf s" f" lean-name 3dup eval-const dec
  rc@ rot rc@ rot rc@ rot ;
T{ borrowed -> 1 1 1 }T
\ A THROW that is not Lean's exception goes on (the code lacks a word, say).
:noname ( env n -- xt ) rt-no-interpreter throw ; is code-boxed
T{ ' eval catch -> rt-no-interpreter }T
:noname ( env n -- xt ) 2drop function-answer @ ; is code-boxed

\ ---- run-init on stand-ins: the action is a function of the world only, so code-boxed's
\ word takes one argument; code-init! notes the value it is given.
variable init-value  variable init-name
:noname ( s -- e ) option-some ; is mk-io-user-error   \ any object holding the text
:noname ( v env n -- ) init-name ! drop init-value ! ; is code-init!
: action! ( xt t -- ) swap function-answer ! 1 swap decl some decl-answer ! ;
: init ( -- r ) leaf leaf s" d" lean-name s" act" lean-name run-init ;
: io-text ( r -- c-addr u ) dup io-result-is-ok throw 0 ctor-get 0 ctor-get string-text ;
: give-leaf ( w -- r ) drop leaf io-result-mk-ok ;
: give-9 ( w -- r ) drop 9 box io-result-mk-ok ;
: give-error ( w -- r ) drop s" no luck" str mk-io-user-error io-result-mk-error ;
T{ ' give-leaf 7 box action! init io-result-is-ok init-value @ rc@ init-name @ 1 ctor-get
   string-text s" d" compare -> true 0 0 }T
T{ ' give-9 1 box action! init io-result-take-value init-value @ -> 0 box 9 }T
T{ ' give-9 7 box action! init io-result-is-ok init-value @ -> true 9 box }T
variable given   : give-given ( w -- r ) drop given @ io-result-mk-ok ;
: scalar-kept? ( i -- flag ) scalar-row {: un bx v t :}  v bx execute given ! 0 init-value !
  ['] give-given t box action! init io-result-is-ok init-value @ v = and ;
T{ ' scalar-kept? all-scalars -> /scalar-types }T
T{ 0 init-value ! ' give-error 7 box action! init io-text s" no luck" compare init-value @ -> 0 0 }T
\ A value of a struct type cannot be kept; an unknown action; both userErrors of the text.
T{ ' give-9 2 action! init io-text s" not implemented yet" compare -> 0 }T
T{ 0 box decl-answer ! init io-text s" (interpreter) unknown declaration 'act'" compare -> 0 }T
\ No sorry check: Lean's run_init has none.
T{ s" bad" lean-name some sorry-answer ! ' give-leaf 7 box action! init io-result-is-ok -> true }T

\ ---- interpreter.prefer_native: set to true as unset; both hand its value to the program before
\ any code is asked for; the options stay the caller's and the look costs no heartbeats.
variable native-asked   variable order-ok
:noname ( flag -- ) native-asked ! ; is code-native!
: options-kept ( -- n beats ) leaf 0 heartbeats! dup options-taken rc@ heartbeats@ ;
T{ options-kept native-asked @ -> 1 0 1 }T
: given-9 ( w -- r ) native-asked @ order-ok ! give-9 ;
: asked-by ( value xt -- flag flag )   \ what the hook was told, and what the code found
  swap prefer !  2 native-asked !  2 order-ok !  execute drop native-asked @ order-ok @ ;
T{ ' given-9 7 box action! 1 ' init asked-by 0 ' init asked-by -> 1 1 0 0 }T
: eval-asked ( value -- flag ) ['] eval asked-by drop ;
T{ 1 eval-asked 0 eval-asked -1 eval-asked -> 1 0 1 }T
-1 prefer !
\ The option as Lean's C++ registers it (cpp 1213); without the export, nothing.
: as-registered? ( decl -- flag ) {: d :}  d 0 ctor-get prefer-name?
  d 1 ctor-get 0 box = and  d 2 ctor-get dup obj-tag 1 = swap 0 ctor-get-uint8 1 = and and
  d 3 ctor-get string-text s" (interpreter) whether to use precompiled code where available"
  compare 0= and  d 4 ctor-get 0 box = and ;
T{ options-ready -> }T
variable registered
:noname ( n decl -- r ) over prefer-name? over as-registered? and registered !
  dec dec io-ok-unit ; is register-option
T{ options-ready registered @ -> true }T

\ ---- the texts of cpp 873-875, 920-923 and 966-973, and an exception's text kept
T{ s" X" lean-name dup init-read-text swap dec
   s" cannot evaluate `[init]` declaration 'X' in the same module" text= -> true }T
T{ s" X" lean-name dup no-ir-text swap dec
   s" (interpreter) IR of declaration 'X' not available; this may point to a missing `meta` check in a metaprogram"
   text= -> true }T
:noname ( env n -- s ) dec dec s" lp_pkg_X" str ; is get-symbol-stem
:noname ( s -- s' ) s" ___boxed" push-chars ; is mk-mangled-boxed-name
: native-text ( -- s ) leaf s" X" lean-name 2dup no-native-text >r dec dec r> ;
: native-line1 ( -- c-addr u ) s" Could not find native implementation of external declaration 'X' (symbols 'lp_pkg_X___boxed' or 'lp_pkg_X')." ;
: native-line2 ( -- c-addr u ) s\" \nFor declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`." ;
T{ native-text native-line1 str native-line2 push-chars string-text text= -> true }T
\ raise keeps the last text: one thrown past a caught-text is given back, not leaked.
: raise-code ( c-addr u -- code ) str ['] raise catch dup if nip then ;
T{ s" one" raise-code s" two" raise-code caught-text s" two" text= swap -> true rt-exception }T
T{ -9 ' caught-text catch nip -> -9 }T
cr .( src/rt/interp.fs: all tests passed) cr
bye
