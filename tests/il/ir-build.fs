\ Lean.IR objects made by hand, for the tests of src/il/ir-object.fs and src/il/program.fs:
\ words named after the constructors of Lean/Compiler/IR/Basic.lean (pinned Lean 4.35.0),
\ each taking its fields in Lean's order (an index and a type as a number, a Bool as 0 or 1,
\ a name as a Name object) and giving a new object. Needs lf-rt in the search order.
\ A constructor of the object fields x0 .. xn-1 and bytes of scalars.
: ob ( x0 .. xn-1 tag n bytes -- o ) {: tag n bytes :} tag n bytes alloc-ctor {: o :}
  begin n while n 1- to n o n rot ctor-set repeat o ;
: nm ( c-addr u -- n ) mk-string 0 box swap name-mk-str ;
: arr ( x0 .. xn-1 n -- a ) dup 0 swap alloc-array {: n a :} n a array-m-size !
  begin n while n 1- to n a array-cptr n cells + ! repeat a ;
: a-var ( x -- arg ) box 0 1 0 ob ;
: a-erased ( -- arg ) 1 box ;
: par ( x borrow ty -- p ) box rot box swap 0 2 1 ob dup rot 16 swap ctor-set-uint8 ;
: ci ( name cidx size usize ssize -- info )
  >r >r >r box r> box r> box r> box 0 5 0 ob ;
\ Expr
: e-ctor ( ci ys -- e ) 0 2 0 ob ;
: e-reset ( n x -- e ) swap box swap box 1 2 0 ob ;
: e-reuse ( x ci updt ys -- e ) swap >r rot box -rot 2 3 1 ob dup 24 r> ctor-set-uint8 ;
: e-proj ( i x -- e ) swap box swap box 3 2 0 ob ;
: e-uproj ( i x -- e ) swap box swap box 4 2 0 ob ;
: e-sproj ( n offset x -- e ) rot box rot box rot box 5 3 0 ob ;
: e-fap ( name ys -- e ) 6 2 0 ob ;
: e-pap ( name ys -- e ) 7 2 0 ob ;
: e-ap ( x ys -- e ) swap box swap 8 2 0 ob ;
: e-box ( ty x -- e ) swap box swap box 9 2 0 ob ;
: e-unbox ( x -- e ) box 10 1 0 ob ;
: e-num ( nat -- e ) 0 1 0 ob 11 1 0 ob ;
: e-str ( c-addr u -- e ) mk-string 1 1 0 ob 11 1 0 ob ;
: e-shared ( x -- e ) box 12 1 0 ob ;
\ Alt and FnBody
: alt-ctor ( ci b -- alt ) 0 2 0 ob ;
: alt-default ( b -- alt ) 1 1 0 ob ;
: b-vdecl ( x ty e b -- b' ) 2>r box swap box swap 2r> 0 4 0 ob ;
: b-jdecl ( j xs v b -- b' ) 2>r swap box swap 2r> 1 4 0 ob ;
: b-set ( x i y b -- b' ) 2>r box swap box swap 2r> 2 4 0 ob ;
: b-settag ( x cidx b -- b' ) >r box swap box swap r> 3 3 0 ob ;
: b-uset ( x i y b -- b' ) >r box rot box rot box rot r> 4 4 0 ob ;
: b-sset ( x i offset y ty b -- b' )
  >r box >r box >r box >r box swap box swap r> r> r> r> 5 6 0 ob ;
: count-b ( x n c persistent b tag -- b' ) >r -rot 2>r >r box swap box swap r> 2r> r>
  -rot 2>r 3 2 ob dup 24 2r@ drop ctor-set-uint8 dup 25 2r> nip ctor-set-uint8 ;
: b-inc ( x n c persistent b -- b' ) 6 count-b ;
: b-dec ( x n c persistent b -- b' ) 7 count-b ;
: b-del ( x b -- b' ) swap box swap 8 2 0 ob ;
: b-case ( name x ty alts -- b ) >r box swap box swap r> 9 4 0 ob ;
: b-ret ( arg -- b ) 10 1 0 ob ;
: b-jmp ( j ys -- b ) swap box swap 11 2 0 ob ;
: b-unreachable ( -- b ) 12 box ;
\ Decl (no sorry; ExternAttrData as its list, empty)
: d-fdecl ( name xs ty body -- d ) >r box r> 0 box 0 5 0 ob ;
: d-extern ( name xs ty -- d ) box 0 box 1 4 0 ob ;
\ One owned object parameter x_1, two of them, none.
: p1 ( -- xs ) 1 0 7 par 1 arr ;
: p2 ( -- xs ) 1 0 7 par 2 0 7 par 2 arr ;
: p0 ( -- xs ) 0 arr ;
\ Seeds in a scratch file.
create sbuf 20000 allot  variable s#
: text+ ( c-addr u -- ) tuck sbuf s# @ + swap move s# +! ;
: l+ ( c-addr u -- ) text+ s\" \n" text+ ;
: seed{ ( -- )
  0 s# ! s" lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc unit" l+ ;
: }seed ( file-addr file-u -- ) w/o create-file throw >r sbuf s# @ r@ write-file throw
  r> close-file throw ;
