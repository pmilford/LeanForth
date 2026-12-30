\ Unit tests of src/il/program.fs: the declarations of an environment that the image lacks,
\ compiled when first called. The environment here is an array of Decl objects (ir-build.fs)
\ and the nine exports of Lean that program.fs and interp.fs ask are stand-ins on it; a name
\ is one component, its text that component (a stand-in Lean.Name.toString in a small seed).
\ Tested: which code runs (the image's by getSymbolStem, never by the bare name), stubs, keys
\ (two environments with different code under one name; one Decl in two), the memo of names,
\ constants, [init] constants, interpreter.prefer_native=false, Lean's errors, refusals of malformed and unsupported IR, the
\ heartbeats, nested compiles, a heap that refuses, the counts of the objects.
\ Run from the repository root:  gforth tests/il/program.fs
include ../support/tester.fs
include ../support/checks.fs
include ../support/scratch.fs
include ../support/heap-watch.fs
s" il-program.err" scratch-file 2constant err-name
err-name w/o create-file throw constant err-fid
: stderr ( -- fid ) err-fid ;
require ../../src/load/run.fs
lf-rt order+ lf-rt-private order+ lf-rt-hooks order+ lf-il-private order+ lf-il order+
include ir-build.fs

\ ---- the image: Name.toString, k (a constant), g, h with a boxed form, and a failed one
s" il-program.seed" scratch-file 2constant seed-name
1000000 load-new drop constant ld
: image ( -- outcome ) seed{ s" M Img.A 0" l+
  s" F Lean.Name.toString obj 2 1 1 obj 2 1 u8" l+ s" V 3 obj proj 1 1" l+ s" I 3 1 1 0" l+
  s" R 3" l+ s" F k tobj 0" l+ s" V 1 tobj num 7" l+ s" R 1" l+
  s" F g tobj 1 1 1 tobj" l+ s" R 1" l+ s" F h tobj 1 1 1 tobj" l+ s" R 1" l+
  s" F h._boxed tobj 1 1 1 tobj" l+ s" V 2 tobj num 9" l+ s" R 2" l+
  s" F bad tobj 1 1 1 tobj" l+ s" V 2 tobj fap nowhere 1 1" l+ s" R 2" l+ s" end 1 6 0" l+
  seed-name }seed seed-name true ld load-seed ;
T{ image -> outcome-ok }T
lean-code-seal

\ ---- stand-ins of Lean's exports, each taking its arguments owned
: name-text ( n -- c-addr u ) 1 ctor-get string-text ;
: name= ( n n' -- flag ) name-text rot name-text compare 0= ;
variable lookups   \ calls of ir-find-env-decl
: find-in ( env n -- d | 0 ) {: env n :}
  env array-size 0 ?do env i array-get-core dup 0 ctor-get n name= if unloop exit then drop loop 0 ;
: opt-of ( d|0 -- opt ) dup if dup inc option-some else drop 0 box then ;
: used ( env n x -- x ) rot dec swap dec ;
: find-export ( env n -- opt ) 1 lookups +! 2dup find-in opt-of used ;
' find-export is ir-find-env-decl
\ NAME._boxed is another declaration of the environment, here named NAMEb.
: b-name ( n -- n' ) name-text mk-string s" b" push-chars 0 box swap name-mk-str ;
:noname ( env n -- opt ) dup b-name 2 pick over find-in opt-of swap dec used ; is ir-find-env-decl-boxed
\ A name that starts with a capital letter is of a package, any other of the toolchain.
:noname ( env n -- s ) dup name-text drop c@ [char] a < if s" lp_pkg_x" else s" l_x" then
  mk-string used ; is get-symbol-stem
:noname ( s -- s' ) s" ___boxed" push-chars ; is mk-mangled-boxed-name
\ Declarations named i... have a regular init function.
:noname ( env n -- opt ) dup name-text drop c@ [char] i = if s" act" nm option-some else 0 box then
  used ; is get-regular-init-fn-name-for
\ Those named b... have a builtin one, which only this export tells.
: marked ( env n -- opt ) dup name-text drop c@ dup [char] i = swap [char] b = or
  if s" act" nm option-some else 0 box then used ;
' marked is get-init-fn-name-for
\ A name that ends in ! is exported under a C name.
:noname ( env n -- opt ) dup name-text + 1- c@ [char] ! = if s" lean_nat_gcd" nm option-some
  else 0 box then used ; is get-export-name-for
:noname ( env n -- opt ) 0 box used ; is decl-get-sorry-dep
:noname ( s -- e ) option-some ; is mk-io-user-error

\ ---- declarations
: fun ( c-addr u b -- d ) >r nm p1 7 r> d-fdecl ;
: const ( c-addr u ty e -- d ) {: ty e :} nm p0 ty 1 ty e 1 a-var b-ret b-vdecl d-fdecl ;
: ret-num ( n -- b ) >r 2 7 r> box e-num 2 a-var b-ret b-vdecl ;
: call1 ( c-addr u -- b )   \ x_2 := NAME x_1; ret x_2
  2>r 2 7 2r> nm 1 a-var 1 arr e-fap 2 a-var b-ret b-vdecl ;
: read1 ( c-addr u -- b )   \ x_2 := NAME; ret x_2
  2>r 2 7 2r> nm 0 arr e-fap 2 a-var b-ret b-vdecl ;
: env1 ( d1 .. dn n -- env ) arr ;
: run1 ( x env c-addr u -- y ) nm code-boxed-of execute ;
: run-code ( x env c-addr u -- code ) nm ['] code-boxed-of catch ?dup if nip nip nip exit then
  catch dup if nip then ;
: thrown-text ( code c-addr u -- flag ) 2>r caught-text dup string-text 2r> compare 0= swap dec ;

\ ---- a function of the environment, its callee, both compiled at the first call only
s" One" 41 ret-num fun s" Two" s" One" call1 fun 2 env1 constant e1
T{ 5 box e1 s" Two" run1 program-counts -> 41 box 2 2 }T
T{ 5 box e1 s" Two" run1 program-counts -> 41 box 2 2 }T
\ A callee never called is a stub: a record, no body.
s" Un" s" One" call1 fun s" One" 3 ret-num fun 2 env1 constant e2
T{ e2 s" Un" nm code-boxed-of drop program-counts -> 3 2 }T
T{ 5 box e2 s" Un" run1 program-counts -> 3 box 4 4 }T
\ e1 and e2 hold different code under the name One: each runs its own (rule: the key is the
\ Decl object). The environment with e1's own Decl of One gives e1's record.
T{ 0 box e1 s" One" run1 0 box e2 s" One" run1 0 box e1 s" One" run1 -> 41 box 3 box 41 box }T
e1 0 array-get-core dup inc 1 env1 constant e3
T{ 0 box e3 s" One" run1 program-counts -> 41 box 4 4 }T
\ A recursive function finds itself by its record, not by a second body.
s" Rec" s" Rec" call1 fun 1 env1 constant e4
T{ e4 s" Rec" nm code-boxed-of drop program-counts -> 5 4 }T

\ A call of itself in tail position is a jump, though its callee is known by its record and not
\ by a name: Walk goes down a List of 1,000,000 cells without nesting a call for each.
: walk-body ( -- b ) s" L" nm 1 8
  s" nil" nm 0 0 0 0 ci 1 a-var b-ret alt-ctor
  s" cons" nm 1 2 0 0 ci 2 8 1 1 e-proj 3 7 s" Walk" nm 2 a-var 1 arr e-fap 3 a-var b-ret
  b-vdecl b-vdecl alt-ctor 2 arr b-case ;
s" Walk" nm 1 1 8 par 1 arr 7 walk-body d-fdecl 1 env1 constant e4b
: cells-list ( n -- l ) 0 box swap 0 ?do 7 box swap list-cons loop ;
T{ 3 cells-list e4b s" Walk" run1 1000000 cells-list e4b s" Walk" run1 -> 0 box 0 box }T
\ The environment is counted by a stub until its body is compiled, then given back.
s" Ev" 6 ret-num fun 1 env1 constant e4c
T{ e4c s" Ev" nm code-boxed-of e4c rc@ 5 box rot execute e4c rc@ -> 2 6 box 1 }T

\ ---- the image's code by the symbol stem, the environment's otherwise
s" k" 7 0 box e-num const s" g" 1 ret-num fun s" h" 1 ret-num fun s" G" 6 ret-num fun
s" none" 8 ret-num fun  s" gg" s" g" call1 fun  6 env1 constant e5
T{ e5 s" k" nm code-value-of 5 box e5 s" g" run1 -> 7 box 5 box }T
T{ 5 box e5 s" h" run1 -> 9 box }T                          \ its boxed form
T{ 5 box e5 s" none" run1 -> 8 box }T                       \ of the toolchain, not in the image
T{ 5 box e5 s" gg" run1 -> 5 box }T                         \ a callee of the image
\ The image's function whose body does not compile, asked for by name: a THROW of it, not
\ Lean's error of a function without native code.
T{ 5 box s" bad" 1 ret-num fun 1 env1 s" bad" run-code -> decl-failed-throw }T
\ A package's function with the name of an image function runs its own code: getSymbolStem
\ says so, not the name.
:noname ( env n -- s ) s" lp_pkg_g" mk-string used ; is get-symbol-stem
s" g" 12 ret-num fun 1 env1 constant e6
T{ 5 box e6 s" g" run1 -> 12 box }T
:noname ( env n -- s ) dup name-text drop c@ [char] a < if s" lp_pkg_x" else s" l_x" then
  mk-string used ; is get-symbol-stem
\ The environment's own boxed form, when it declares one.
s" Fn" 1 ret-num fun s" Fnb" 2 ret-num fun 2 env1 constant e7
T{ 5 box e7 s" Fn" run1 5 box e7 s" Fn" run1 -> 2 box 2 box }T
\ An image constant asked for as a function: Lean's error.
T{ e5 s" k" nm ' code-boxed-of catch nip nip caught-text string-text
   s" Could not find native implementation of " string-prefix? -> true }T

\ ---- interpreter.prefer_native=false (cpp 848): the environment's own IR, though the image has
\ code of the name; the image's for an extern and for a declaration with an init attribute.
s" k" 7 0 box e-num const s" g" 1 ret-num fun s" gg" s" g" call1 fun 3 env1 constant n1
false prefer-native!
T{ n1 s" k" nm code-value-of 5 box n1 s" g" run1 5 box n1 s" gg" run1 -> 0 box 1 box 1 box }T
\ A Decl's first lookup decides: e5's are the image's still, and n1's their own afterwards.
T{ 5 box e5 s" g" run1 -> 5 box }T
true prefer-native!
T{ 5 box n1 s" g" run1 n1 s" k" nm code-value-of -> 1 box 0 box }T
\ A new Decl is the image's again, though the name was met in this environment before.
s" g" 1 ret-num fun s" gg" s" g" call1 fun 2 env1 constant n2
false prefer-native!  n2 s" gg" nm code-boxed-of constant own-gg
true prefer-native!
\ The callee of code that was asked for under false is compiled later, under true, and is the
\ environment's; one asked for under true is the image's, though it is compiled under false.
T{ 5 box own-gg execute -> 1 box }T
s" g" 1 ret-num fun s" gg" s" g" call1 fun 2 env1 constant n3
true prefer-native!  n3 s" gg" nm code-boxed-of constant image-gg  false prefer-native!
T{ 5 box image-gg execute -> 5 box }T
\ An extern; a regular and a builtin init attribute, on functions as on constants.
false prefer-native!
s" g" nm p1 7 d-extern 1 env1 constant n4
T{ 5 box n4 s" g" run1 -> 5 box }T
: all-marked ( env n -- opt ) s" act" nm option-some used ;
' all-marked is get-init-fn-name-for
s" k" 7 0 box e-num const s" g" 1 ret-num fun 2 env1 constant n5
T{ n5 s" k" nm code-value-of 5 box n5 s" g" run1 -> 7 box 5 box }T
' marked is get-init-fn-name-for
\ An @[export] name matters only where Lean looks for a symbol: own code runs, an extern that
\ the image lacks is refused as before.
s" J!" 3 ret-num fun s" X!" nm p1 7 d-extern s" JK!" 7 4 box e-num const 3 env1 constant n6
T{ 5 box n6 s" J!" run1 n6 s" JK!" nm code-value-of -> 3 box 4 box }T
T{ 5 box n6 s" X!" run-code -> ir-refused-throw }T
\ What was asked for under false is the environment's own when it is called under true.
s" J!" 3 ret-num fun 1 env1 constant n9  n9 s" J!" nm code-boxed-of constant own-J
T{ true prefer-native! 5 box own-J execute  false prefer-native! -> 3 box }T
\ A Decl that is not well formed is refused by its name, as under true.
s" BadN" nm 5 box 7 1 a-var b-ret d-fdecl 1 env1 constant n7
T{ 5 box n7 s" BadN" run-code -> ir-refused-throw }T
\ The environment is counted once by the memo of names, and let go when the option changes.
s" Cn" 1 ret-num fun s" Cg" s" Cn" call1 fun 2 env1 constant n8  false prefer-native!
T{ 5 box n8 s" Cg" run1 n8 rc@ true prefer-native! n8 rc@ true prefer-native! n8 rc@
   -> 1 box 2 1 1 }T

\ ---- constants: made at the first read, kept; one of unboxed type; one read by a function
s" Ku" 4 77 box e-num const s" Kr" s" Kt" read1 fun s" Kt" 7 11 box e-num const 3 env1 constant e8
T{ e8 s" Ku" nm code-value-of e8 s" Ku" nm code-value-of -> 77 77 }T
T{ 0 box e8 s" Kr" run1 0 box e8 s" Kr" run1 -> 11 box 11 box }T
\ A constant called as a function's value and a function read as a constant: Lean's error of
\ a missing symbol (cpp 966), never a wrong word.
T{ e8 s" Kr" nm ' code-value-of catch nip nip caught-text string-text
   s" Could not find native implementation of " string-prefix? -> true }T

\ ---- [init] constants
s" i1" 7 0 box e-num const s" i2" 4 0 box e-num const s" Ri" s" i1" read1 fun 3 env1 constant e9
T{ e9 s" i1" nm ' code-value-of catch nip nip
   s" cannot evaluate `[init]` declaration 'i1' in the same module" thrown-text -> true }T
T{ 21 box e9 s" i1" nm init-value! e9 s" i1" nm code-value-of 0 box e9 s" Ri" run1
   -> 21 box 21 box }T
T{ 99 e9 s" i2" nm init-value! e9 s" i2" nm code-value-of -> 99 }T
\ Another environment's Decl of the same name reads the value kept under the name.
s" i1" 7 1 box e-num const 1 env1 constant e10
T{ e10 s" i1" nm code-value-of -> 21 box }T
s" i2" 4 1 box e-num const 1 env1 constant e10b
T{ e10b s" i2" nm code-value-of -> 99 }T
\ Also when the environment does not say that the constant is [init] (a file with a
\ `module` header does not see the attribute on an import's constant).
s" m1" 7 0 box e-num const 1 env1 constant e10c
s" m1" 7 1 box e-num const 1 env1 constant e10d
T{ 22 box e10c s" m1" nm init-value! e10d s" m1" nm code-value-of -> 22 box }T
\ A function has no value to set.
T{ 0 e9 s" Ri" nm ' init-value! catch nip nip nip caught-text string-text nip 0> -> true }T

\ ---- a name that the environment does not declare
T{ e1 s" Nil" nm ' code-boxed-of catch nip nip
   s" (interpreter) unknown declaration 'Nil'" thrown-text -> true }T
\ A callee that is not declared: the caller compiles, and its call raises the error.
s" Un2" s" Nil" call1 fun  s" Un3" s" Ext" call1 fun
s" Ext" nm p1 7 d-extern 3 env1 constant e11
T{ 5 box e11 s" Un2" run-code s" (interpreter) unknown declaration 'Nil'" thrown-text -> true }T
\ A closure made of it (a pap): the caller compiles, and making the closure raises the error.
s" Pu" 2 7 s" Nil" nm 1 a-var 1 arr e-pap 2 a-var b-ret b-vdecl fun 1 env1 constant e11a
T{ 5 box e11a s" Pu" run-code s" (interpreter) unknown declaration 'Nil'" thrown-text -> true }T
\ An extern the image lacks: Lean's error at the call.
T{ 5 box e11 s" Un3" run-code caught-text string-text
   s" Could not find native implementation of external declaration 'Ext' (symbols 'lp_pkg_x___boxed' or 'lp_pkg_x')."
   string-prefix? -> true }T

\ The same extern read as a constant, and its closure run (it has no boxed form): Lean asks for
\ its body, another error (cpp 183-188), also through a function that reads it.
s" Kx" nm p0 7 d-extern  s" Rx" s" Kx" read1 fun  s" Fx" nm p1 7 d-extern 3 env1 constant e11b
: no-ir? ( code c-addr u -- flag ) s" (interpreter) IR of declaration '" mk-string -rot push-chars
  s" ' not available; this may point to a missing `meta` check in a metaprogram" push-chars
  string-text thrown-text ;
T{ e11b s" Kx" nm ' code-value-of catch nip nip s" Kx" no-ir? -> true }T
T{ 5 box e11b s" Rx" run-code s" Kx" no-ir? -> true }T
T{ 5 box e11b s" Fx" run-code s" Fx" no-ir? -> true }T

\ ---- refusals: each named on standard error, nothing compiled, again at the next call
: refused ( env c-addr u -- code ) {: env a u :} 5 box env a u run-code ;
: bodies ( -- n ) program-counts nip ;
\ A body that is not an FnBody (found at the first call); a parameter list that is not an
\ array (found when the name is first asked).
s" Bad" nm p1 7 s" text" mk-string d-fdecl  s" Bad2" nm 5 box 7 1 a-var b-ret d-fdecl
s" Uses" s" Bad2" call1 fun  s" BadK" nm p0 7 7 box d-fdecl  4 env1 constant e12
bodies constant before
T{ e12 s" Bad" refused e12 s" Bad" refused -> ir-refused-throw ir-refused-throw }T
T{ e12 s" Bad2" refused e12 s" Uses" refused -> ir-refused-throw ir-refused-throw }T
T{ e12 s" BadK" nm ' code-value-of catch nip nip -> ir-refused-throw }T
T{ bodies before = -> true }T
\ A box of a struct: a form without words (Lean: not implemented yet), refused too; the
\ record keeps failing and no other call reaches a half-made word. A constant alike.
: a-struct ( -- ty ) 0 box 0 arr 10 2 0 ob ;
: st-body ( -- b ) 2 7 a-struct 1 box 9 2 0 ob 2 a-var b-ret b-vdecl ;
s" St" st-body fun s" StK" nm p0 7 st-body d-fdecl 2 env1 constant e13
T{ e13 s" St" refused e13 s" St" refused -> ir-refused-throw decl-failed-throw }T
: value-code ( env c-addr u -- code ) nm ['] code-value-of catch dup if nip nip then ;
T{ e13 s" StK" value-code e13 s" StK" value-code -> ir-refused-throw decl-failed-throw }T
T{ bodies before = -> true }T

\ A declaration with an @[export] name: Lean runs the function of that C name when its
\ executable has one, so it is refused when it would run, never compiled in silence: called,
\ called by another, read as a constant, an [init] one, an extern.
s" G!" 72 ret-num fun  s" UseG" s" G!" call1 fun  s" K!" 7 1 box e-num const
s" i!" 7 1 box e-num const  s" F!" nm p1 7 d-extern  s" Q!" nm p0 7 d-extern
6 env1 constant e13b
T{ e13b s" G!" refused e13b s" UseG" refused e13b s" F!" refused
   -> ir-refused-throw ir-refused-throw ir-refused-throw }T
T{ e13b s" K!" value-code e13b s" i!" value-code e13b s" Q!" value-code
   -> ir-refused-throw ir-refused-throw ir-refused-throw }T
T{ bodies before - -> 1 }T   \ UseG's
\ What is no Decl at all is no extern: whoever compiles it refuses it by its name.
T{ 5 box extern? -> false }T
\ The order of Lean's questions (re-check of M1, R2): [init] before an extern without a body,
\ an @[export] name before an extern called, a value that run-init kept before the name.
s" ix" nm p0 7 d-extern  s" UseF" s" F!" call1 fun  s" F!" nm p1 7 d-extern
s" iv!" 7 1 box e-num const  4 env1 constant e13c
T{ e13c s" ix" nm ' code-value-of catch nip nip
   s" cannot evaluate `[init]` declaration 'ix' in the same module" thrown-text -> true }T
T{ e13c s" UseF" refused -> ir-refused-throw }T
T{ 21 box e13c s" iv!" nm init-value! e13c s" iv!" nm code-value-of -> 21 box }T
\ some? gives the Option and its value back: the one count left is the test's.
T{ s" v" nm dup inc dup option-some some? swap rc@ 0 box some? -> true 1 false }T
: said? ( c-addr u -- flag ) err-fid flush-file drop err-name slurp-file 2swap search nip nip ;
T{ s" refused: the IR of G!" said? s" its @[export] name" said? -> true true }T

\ No room: an arena too small for a body is named so; a table that the heap refuses is an
\ out-of-memory of the runtime.
: full-code ( -- code ) e13 s" St" nm name-record seed-throw-base outcome-full -
  ['] refuse-read catch nip nip ;
T{ full-code -> ir-refused-throw }T
T{ s" join points and case arms nest deeper" said? nest-limit u>decimal said? -> true true }T
T{ outcome-ok ?room outcome-full ' ?room catch nip 0<> -> true }T

\ ---- heartbeats: the compiles above and Lean's own code of a lookup leave the count as it was
s" Hb" 4 ret-num fun s" Hc" s" Hb" call1 fun 2 env1 constant e14
:noname ( env n -- opt ) heartbeats@ 1000 + heartbeats! find-export ; is ir-find-env-decl
e14 s" Hc" nm code-boxed-of constant hc
T{ 500 heartbeats! 5 box hc execute heartbeats@ -> 4 box 500 }T
\ The same when the compile fails.
s" Hd" nm p1 7 1 box d-fdecl 1 env1 s" Hd" nm code-boxed-of constant hd
T{ 700 heartbeats! 5 box hd catch nip heartbeats@ -> ir-refused-throw 700 }T
' find-export is ir-find-env-decl

\ ---- a compile inside another's lookup (Lean's code waits for a task that calls new code)
s" Na" s" Nb" call1 fun s" Nb" 2 ret-num fun s" Nc" 5 ret-num fun 3 env1 constant e15
e15 s" Nc" nm code-boxed-of constant nc   variable nested
: nest ( env n -- opt ) nested @ if false nested ! 5 box nc execute nested ! then find-export ;
' nest is ir-find-env-decl
e15 s" Na" nm code-boxed-of constant na   true nested !
live-blocks @ constant blocks-before
T{ 5 box na execute nested @ -> 2 box 5 box }T
\ The second emitter that the nested compile took is given back: one is kept, as before.
T{ live-blocks @ blocks-before - -> 0 }T
' find-export is ir-find-env-decl

\ ---- the memo of names is of one environment: a Name object asked in e1, then in e2
s" One" nm constant one-name
T{ e1 one-name name-record e2 one-name name-record e1 one-name name-record
   rot over = -rot = -> true false }T
\ Asked again of the same environment, no lookup.
T{ e1 one-name name-record drop 0 lookups ! e1 one-name name-record drop lookups @ -> 0 }T
T{ e1 1 env1 drop e1 rc@ e1 one-name name-record drop e1 rc@ = -> true }T
\ An environment freed and another made at its address is not taken for it: the memo counts
\ the environment it is of.
T{ program prog-env @ e1 = e1 rc@ 1 > -> true true }T

\ ---- the shutdown gives the tables back; a second time finds nothing
T{ program-free program prog-em @ program prog-codes memo-live? program-free -> 0 false }T
cr .( src/il/program.fs: all tests passed) cr
bye
