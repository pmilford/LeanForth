\ Unit tests of src/il/ir-object.fs, the reader of Lean.IR.Decl objects: every constructor
\ read into il.fs's records with each field in its place, and every malformed shape refused
\ (outcome invalid, or full when the arena is): a wrong constructor index, a wrong count of
\ object fields, a scalar where an object belongs and the other way round, a missing or a
\ wrong Bool byte, an index past il-count-limit.
\ Run from the repository root:  gforth tests/il/ir-object.fs
include ../support/tester.fs
include ../support/checks.fs
require ../../src/load/rt.fs
require ../../src/il/ir-object.fs
lf-rt order+ lf-rt-private order+ lf-il-private order+ lf-il order+
include ir-build.fs

1000000 il-arena-new drop constant ar
\ Callees: the number of times one was asked for, and 1000 plus x as its record.
variable asked
: resolve ( n x -- info ) nip 1 asked +! 1000 + ;
: decl-read ( d -- decl ) ar il-empty ['] resolve 5 ar read-decl ;
: outcome-in ( d arena -- outcome ) ['] resolve 5 rot ['] read-decl catch
  dup if >r 2drop 2drop r> seed-caught else nip then ;
: ir-outcome ( d -- outcome ) ar dup il-empty outcome-in ;
\ A Decl f of one parameter and a body; its first statement read.
: fn ( b -- d ) >r s" f" nm p1 7 r> d-fdecl ;
: first ( b -- node ) fn decl-read decl-body @ ;
: bad? ( b -- flag ) fn ir-outcome outcome-invalid = ;
: ret1 ( -- b ) 1 a-var b-ret ;

\ ---- the declaration: its parameters, type and kind
T{ ret1 fn decl-read dup decl-kind @ over decl-ty @ rot decl-xs @ dup items swap 0 triple
   dup param-x @ over param-ty @ rot param-borrow @ -> il-fdecl ty-obj 1 1 ty-obj false }T
: two-params ( -- d ) s" f" nm 1 1 7 par 2 0 3 par 2 arr 12 2 a-var b-ret d-fdecl ;
T{ two-params decl-read decl-xs @ dup 0 triple param-borrow @ swap 1 triple
   dup param-x @ swap param-ty @ -> true 2 ty-u32 }T
T{ two-params decl-shape swap array-size swap -> false 2 ty-tagged }T
T{ s" g" nm p2 13 d-extern decl-shape swap array-size swap -> true 2 ty-void }T
: a-struct ( tag -- ty ) >r 0 box 0 arr r> 2 0 ob ;
: struct-decl ( tag -- d ) >r s" f" nm p0 0 ret1 d-fdecl dup 2 r> a-struct ctor-set ;
T{ 10 struct-decl decl-read decl-ty @ 11 struct-decl decl-read decl-ty @ -> ty-struct ty-union }T

\ ---- expressions: x_2 := e; ret x_2, e's record
: ex ( e -- rec ) >r 2 7 r> 2 a-var b-ret b-vdecl first node-e @ ;
: args2 ( -- ys ) 1 a-var a-erased 2 arr ;
: info ( -- ci ) s" C" nm 3 2 1 8 ci ;
: ys@ ( rec -- y1 y2 n ) expr-ys @ dup 0 item @ over 1 item @ rot items ;
: ci@ ( rec -- cidx size usize ssize ) expr-info @
  dup ci-cidx @ swap dup ci-size @ swap dup ci-usize @ swap ci-ssize @ ;
T{ info args2 e-ctor ex dup expr-kind @ over ci@ 5 roll ys@ -> il-ctor 3 2 1 8 1 -1 2 }T
T{ 4 1 e-reset ex dup expr-kind @ over expr-i @ rot expr-x @ -> il-reset 4 1 }T
T{ 1 info 1 args2 e-reuse ex dup expr-kind @ over expr-x @ 2 pick expr-updt @ 3 pick ci@
   7 roll ys@ -> il-reuse 1 true 3 2 1 8 1 -1 2 }T
T{ 1 info 0 args2 e-reuse ex expr-updt @ -> false }T
T{ 4 1 e-proj ex dup expr-kind @ over expr-i @ rot expr-x @ -> il-proj 4 1 }T
T{ 4 1 e-uproj ex dup expr-kind @ over expr-i @ rot expr-x @ -> il-uproj 4 1 }T
T{ 4 16 1 e-sproj ex dup expr-kind @ over expr-i @ 2 pick expr-offset @ 3 roll expr-x @
   -> il-sproj 4 16 1 }T
T{ 0 asked ! s" h" nm args2 e-fap ex dup expr-kind @ over expr-callee @ rot ys@ asked @
   -> il-fap 1005 1 -1 2 1 }T
T{ s" h" nm args2 e-pap ex dup expr-kind @ over expr-callee @ rot ys@
   -> il-pap 1005 1 -1 2 }T
T{ 1 args2 e-ap ex dup expr-kind @ over expr-x @ rot ys@ -> il-ap 1 1 -1 2 }T
T{ 4 1 e-box ex dup expr-kind @ over expr-ty @ rot expr-x @ -> il-box ty-u64 1 }T
T{ 1 e-unbox ex dup expr-kind @ swap expr-x @ -> il-unbox 1 }T
T{ 41 box e-num ex dup expr-kind @ over expr-lit @ rot expr-big @ -> il-num 41 0 }T
: digits ( -- c-addr u ) s" 123456789012345678901234567890" ;
T{ digits cstr-to-nat e-num ex dup expr-kind @ over expr-big @ rot expr-lit @ cell-count
   digits compare -> il-num true 0 }T
T{ s" a text" e-str ex dup expr-kind @ swap expr-lit @ cell-count s" a text" compare
   -> il-str 0 }T
T{ 1 e-shared ex dup expr-kind @ swap expr-x @ -> il-isshared 1 }T

\ ---- statements
T{ 2 4 9 box e-num ret1 b-vdecl first dup node-kind @ over node-x @ 2 pick node-ty @
   3 roll node-next @ node-kind @ -> il-vdecl 2 ty-u64 il-ret }T
: j-args ( node -- k y ) dup node-next @ dup node-kind @ swap node-ys @ 0 item @ rot drop ;
T{ 3 2 0 7 par 1 arr 2 a-var b-ret 3 1 a-var 1 arr b-jmp b-jdecl first
   dup node-kind @ over node-j @ 2 pick node-xs @ items 3 pick node-v @ node-y @
   4 roll j-args -> il-jdecl 3 1 2 il-jmp 1 }T
T{ 1 2 a-erased ret1 b-set first dup node-kind @ over node-x @ 2 pick node-i @
   3 roll node-y @ -> il-set 1 2 -1 }T
T{ 1 5 ret1 b-settag first dup node-kind @ over node-x @ rot node-i @ -> il-settag 1 5 }T
T{ 1 5 6 ret1 b-uset first dup node-kind @ over node-x @ 2 pick node-i @ 3 roll node-y @
   -> il-uset 1 5 6 }T
T{ 1 5 8 6 1 ret1 b-sset first dup node-kind @ over node-x @ 2 pick node-i @
   3 pick node-offset @ 4 pick node-y @ 5 roll node-ty @ -> il-sset 1 5 8 6 ty-u8 }T
: counts ( node -- kind x n c persistent ) dup node-kind @ swap dup node-x @ swap
  dup node-i @ swap dup node-c @ swap node-persistent @ ;
T{ 1 2 1 0 ret1 b-inc first counts -> il-inc 1 2 true false }T
T{ 1 1 0 1 ret1 b-dec first counts -> il-dec 1 1 false true }T
T{ 1 ret1 b-del first dup node-kind @ swap node-x @ -> il-del 1 }T
: a-case ( -- b ) s" T" nm 1 7 info ret1 alt-ctor b-unreachable alt-default 2 arr b-case ;
T{ a-case first dup node-kind @ over node-x @ 2 pick node-ty @ 3 roll node-cs @
   dup items over 0 triple alt-cidx @ 2 pick 1 triple alt-cidx @
   3 roll 1 triple alt-body @ node-kind @ -> il-case 1 ty-obj 2 3 -1 il-unreachable }T
\ A long body is read by a loop: 20,000 statements.
: long ( n -- b ) ret1 swap 0 ?do >r 1 1 1 0 r> b-inc loop ;
20000000 il-arena-new drop constant big
: length ( node -- n ) 0 swap begin ?dup while node-next @ swap 1+ swap repeat ;
T{ 20000 long fn ' resolve 0 big read-decl decl-body @ length -> 20001 }T

\ ---- malformed objects. Each field of each constructor holding a String object, which
\ no field but a string literal's and DeclInfo's takes, is refused.
: wrong ( -- o ) s" wrong" mk-string ;
\ The object made by xt with its field i wrong, put by wrap ( o -- b ) into a body.
: field-bad? ( xt wrap i -- flag ) {: make wrap i# :}
  make execute dup i# wrong ctor-set wrap execute bad? ;
: fields-bad ( xt wrap n -- n' ) {: make wrap n :}
  0 n 0 ?do make wrap i field-bad? - loop ;
: as-e ( e -- b ) >r 2 7 r> ret1 b-vdecl ;
: as-b ( b -- b ) ;
: as-alt ( alt -- b ) 1 arr >r s" T" nm 1 7 r> b-case ;
: as-ci ( ci -- b ) args2 e-ctor as-e ;
: as-arg ( arg -- b ) b-ret ;
: as-par ( p -- b ) 1 arr >r 3 r> ret1 ret1 b-jdecl ;
T{ :noname info args2 e-ctor ; ' as-e 2 fields-bad -> 2 }T
T{ :noname 4 1 e-reset ; ' as-e 2 fields-bad -> 2 }T
T{ :noname 1 info 1 args2 e-reuse ; ' as-e 3 fields-bad -> 3 }T
T{ :noname 4 1 e-proj ; ' as-e 2 fields-bad -> 2 }T
T{ :noname 4 1 e-uproj ; ' as-e 2 fields-bad -> 2 }T
T{ :noname 4 16 1 e-sproj ; ' as-e 3 fields-bad -> 3 }T
T{ :noname s" h" nm args2 e-fap ; ' as-e 2 fields-bad -> 2 }T
T{ :noname s" h" nm args2 e-pap ; ' as-e 2 fields-bad -> 2 }T
T{ :noname 1 args2 e-ap ; ' as-e 2 fields-bad -> 2 }T
T{ :noname 4 1 e-box ; ' as-e 2 fields-bad -> 2 }T
T{ :noname 1 e-unbox ; ' as-e 1 fields-bad -> 1 }T
T{ :noname 1 e-shared ; ' as-e 1 fields-bad -> 1 }T
T{ :noname 7 box e-num ; ' as-e 1 fields-bad -> 1 }T
T{ :noname 2 4 9 box e-num ret1 b-vdecl ; ' as-b 4 fields-bad -> 4 }T
T{ :noname 3 0 arr ret1 ret1 b-jdecl ; ' as-b 4 fields-bad -> 4 }T
T{ :noname 1 2 a-erased ret1 b-set ; ' as-b 4 fields-bad -> 4 }T
T{ :noname 1 5 ret1 b-settag ; ' as-b 3 fields-bad -> 3 }T
T{ :noname 1 5 6 ret1 b-uset ; ' as-b 4 fields-bad -> 4 }T
T{ :noname 1 5 8 6 1 ret1 b-sset ; ' as-b 6 fields-bad -> 6 }T
T{ :noname 1 2 1 0 ret1 b-inc ; ' as-b 3 fields-bad -> 3 }T
T{ :noname 1 1 1 0 ret1 b-dec ; ' as-b 3 fields-bad -> 3 }T
T{ :noname 1 ret1 b-del ; ' as-b 2 fields-bad -> 2 }T
T{ ' a-case ' as-b 4 fields-bad -> 4 }T
T{ ' ret1 ' as-b 1 fields-bad -> 1 }T
T{ :noname 3 0 arr b-jmp ; ' as-b 2 fields-bad -> 2 }T
T{ ' info ' as-ci 5 fields-bad -> 5 }T
T{ :noname info ret1 alt-ctor ; ' as-alt 2 fields-bad -> 2 }T
T{ :noname ret1 alt-default ; ' as-alt 1 fields-bad -> 1 }T
T{ :noname 1 a-var ; ' as-arg 1 fields-bad -> 1 }T
T{ :noname 1 0 7 par ; ' as-par 2 fields-bad -> 2 }T
\ The declaration's own fields (the last, DeclInfo, is not read); and its shape's.
: d-bad? ( i -- flag ) ret1 fn dup rot wrong ctor-set ir-outcome outcome-invalid = ;
T{ 0 d-bad? 1 d-bad? 2 d-bad? 3 d-bad? 4 d-bad? -> true true true true false }T
: shape-code ( d -- outcome ) ['] decl-shape catch nip seed-caught ;
: shape-bad? ( i -- flag ) ret1 fn dup rot wrong ctor-set shape-code outcome-invalid = ;
T{ 0 shape-bad? 1 shape-bad? 2 shape-bad? -> true true true }T
\ An extern is no body to read; other constructors, counts of fields and scalars.
T{ s" g" nm p2 7 d-extern ir-outcome -> outcome-invalid }T
T{ 5 box ir-outcome wrong ir-outcome 0 box 0 1 0 ob ir-outcome -> outcome-invalid outcome-invalid
   outcome-invalid }T
: d-of ( tag n -- d ) dup >r 0 ?do 0 box swap loop r> 0 ob ;
T{ 0 4 d-of shape-code 1 5 d-of shape-code 2 5 d-of shape-code 0 box shape-code
   -> outcome-invalid outcome-invalid outcome-invalid outcome-invalid }T
\ A constructor index past the last, one field too many or too few, for each kind.
T{ 13 0 0 ob bad? 12 0 0 ob bad? 11 box bad? 13 box bad? -> true true true true }T
T{ 1 a-var 0 box 10 2 0 ob bad? 10 0 0 ob bad? -> true true }T
T{ 1 box 13 1 0 ob as-e bad? 1 box 1 1 0 ob as-e bad? 0 box as-e bad? -> true true true }T
T{ 7 box 2 1 0 ob 11 1 0 ob as-e bad? 7 box 11 1 0 ob as-e bad? -> true true }T
T{ ret1 2 1 0 ob as-alt bad? ret1 0 1 0 ob as-alt bad? 1 box as-alt bad? -> true true true }T
T{ 1 box 1 1 0 ob as-arg bad? 0 box as-arg bad? 2 box as-arg bad? -> true true true }T
\ Types: a struct as a bare number, a number past void, a struct of another tag.
: ty-bad? ( ty -- flag ) >r 2 box r> 7 box e-num ret1 0 4 0 ob bad? ;
T{ 10 box ty-bad? 11 box ty-bad? 14 box ty-bad? 9 a-struct ty-bad? 12 a-struct ty-bad?
   10 a-struct ty-bad? -> true true true true true false }T
\ Names: a number other than anonymous's, and another constructor's tag.
: name-bad? ( n -- flag ) 0 arr e-fap as-e bad? ;
T{ 0 box name-bad? 1 box name-bad? 0 box 0 box 0 2 0 ob name-bad?
   0 box 0 box 3 2 0 ob name-bad? 0 box 4 box name-mk-num name-bad?
   -> false true true true false }T
\ A Bool that is neither 0 nor 1, and one the object has no room for.
T{ 1 1 2 0 ret1 b-inc bad? 1 1 0 2 ret1 b-inc bad? -> true true }T
T{ 1 box 1 box ret1 6 3 0 ob bad? -> true }T
\ An index at the limit is refused, the one before it read; a big Nat as an index.
T{ il-count-limit a-var b-ret bad? il-count-limit 1- a-var b-ret bad? -> true false }T
T{ digits cstr-to-nat 10 1 0 ob drop digits cstr-to-nat 1 box swap 3 2 0 ob as-e bad? -> true }T
\ An array longer than the limit (its size alone: no element is read).
: huge ( -- a ) 0 arr dup array-m-size il-count-limit swap ! ;
T{ 3 huge b-jmp bad? -> true }T
\ An empty field cell (a corrupt object) is no statement.
T{ 1 ret1 b-del dup 1 0 ctor-set bad? -> true }T
\ The arena too small, wherever it fills: full, never a THROW of another kind.
: small-read ( size -- outcome ) il-arena-new drop {: a :}
  a-case fn a outcome-in a il-arena-free ;
: sweep ( n -- others ) 0 swap 0 ?do i 8 * small-read
  dup outcome-full = swap outcome-ok = or 0= - loop ;
T{ 100 sweep 0 small-read 4000 small-read -> 0 outcome-full outcome-ok }T
\ Bodies nested to the limit are read; one more is outcome full, not a stack overflow, in a case
\ arm and in a join point; bodies side by side do not add up.
: arms ( n -- b ) ret1 swap 1 ?do alt-default 1 arr >r s" T" nm 1 7 r> b-case loop ;
: joins ( n -- b ) ret1 swap 1 ?do >r 3 0 arr r> ret1 b-jdecl loop ;
: beside ( n -- b ) ret1 swap 0 ?do >r 3 0 arr ret1 r> b-jdecl loop ;
T{ nest-limit arms fn ir-outcome nest-limit joins fn ir-outcome -> outcome-ok outcome-ok }T
T{ nest-limit 1+ arms fn ir-outcome nest-limit 1+ joins fn ir-outcome
   -> outcome-full outcome-full }T
T{ nest-limit 2* beside fn ir-outcome -> outcome-ok }T
cr .( src/il/ir-object.fs: all tests passed) cr
bye
