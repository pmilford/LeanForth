\ The reader of Lean's own IR objects: a Lean.IR.Decl of an environment (Lean/Compiler/IR/
\ Basic.lean of pinned Lean 4.35.0, as findInterpDecl gives it) into the records of il.fs,
\ which emit.fs compiles, as seed-read.fs reads the same IR from a seed's text. Untrusted.
\
\ read-decl ( d resolve x arena -- decl ) the Decl.fdecl d as an il.fs declaration in
\ arena; each callee's Name n is given to resolve ( n x -- info ), whose record (decls.fs)
\ the call keeps (expr-callee); no name becomes text. decl-shape ( d -- extern? xs type )
\ d's kind, its parameters (their array object) and its result's type number, the shape
\ checked. Every object is checked before it is used (the constructor's index, its counts
\ of object fields and of scalar bytes, each field's kind, a Bool's byte): one that is not
\ a well-formed Decl THROWs seed-fail of outcome invalid (outcome full: the arena is
\ full, or join points and case arms nest deeper than nest-limit), so nothing of it is
\ compiled. The objects are borrowed.
\
\ Layout. A Lean constructor object holds its object fields in order, then its scalar
\ fields: here only Bools, a byte each after the object fields (checkRef and persistent of
\ inc and dec, updtHeader of reuse, borrow of a Param). VarId, JoinPointId, DeclInfo and
\ ExternAttrData have one field and are that field. Constructors without fields are boxed
\ scalars: Arg.erased is box 1, FnBody.unreachable box 12, an IRType its number but struct
\ and union (objects, 10 and 11). Each constructor is read by a row (header of the rows,
\ below): its count of object fields, the reader and the record field of each, then the
\ record field of each Bool.
\
\ State: none. Example (tests/il/ir-object.fs), with d the Decl of `def f (x : Nat) := x`
\ and no call in it:
\   d ' 2drop 0 arena read-decl decl-xs @ items .   \ prints: 1

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/bounds.fs
require ./il.fs
require ./decls.fs

lf-il-private module-open
rt-needs scalar? unbox ptr-tag cs-sz ctor-get ctor-get-uint8 ptr-other max-ctor-tag
rt-needs tag-array tag-string tag-mpz array-size array-get-core string-text nat>decimal
begin-structure /ir-reader
  field: ir-arena
  field: ir-resolve   \ xt ( n x -- info ) of a callee's Name
  field: ir-x
  field: ir-depth     \ the bodies being read, one inside another
end-structure
\ The deepest nesting read (the deepest of the seeds is 100): 65536 at run's stacks, 85 at
\ Gforth's default ones. A body takes up to 32 cells of the stack of locals, whose size
\ cannot be asked; by default and in run it has at least the cells of the data stack.
s" stack-cells" environment? 0= [if] 4096 [then] 48 / 65536 min constant nest-limit

\ ---- checked parts of an object
: ctor? ( x -- flag )
  dup [rt] scalar? if drop false exit then [rt] ptr-tag [rt] max-ctor-tag > 0= ;
\ x, a constructor object of n object fields.
: ctor-of ( x n -- x ) over ctor? 0= ?bad over [rt] ptr-other <> ?bad ;
\ x of one kind of object (tag), or refused.
: kind-of ( x tag -- x ) over [rt] scalar? ?bad over [rt] ptr-tag <> ?bad ;
: small ( x -- u ) dup [rt] scalar? 0= ?bad [rt] unbox ;
\ The k-th Bool of a constructor, after its object fields; its size has room for it.
: bool-at ( x k -- flag ) over [rt] ptr-other cells +
  2dup cell+ swap [rt] cs-sz u< 0= ?bad [rt] ctor-get-uint8 dup 1 u> ?bad 0<> ;
: array-of ( x -- x n ) [rt] tag-array kind-of dup [rt] array-size
  dup il-count-limit u< 0= ?bad ;

\ ---- readers of a field ( x rd -- v )
: new ( n rd -- addr ) ir-arena @ il-allot ;
\ An index or a count (il-count-limit bounds the emitter's maps).
: >index ( x rd -- u ) drop small dup il-count-limit u< 0= ?bad ;
: >arg ( x rd -- a ) over [rt] scalar? if drop small 1 <> ?bad -1 exit then
  over 1 ctor-of [rt] ptr-tag 0<> ?bad swap 0 [rt] ctor-get swap >index ;
: >type ( x rd -- ty ) drop
  dup [rt] scalar? if small dup ty-void u> ?bad dup struct-type? ?bad exit then
  2 ctor-of [rt] ptr-tag dup struct-type? 0= ?bad ;
\ A Name: anonymous, or a part after a Name; its text is not needed (0).
: >name ( x rd -- 0 ) drop dup [rt] scalar? if small 0<> ?bad 0 exit then
  2 ctor-of [rt] ptr-tag 1 3 within 0= ?bad 0 ;
: >callee ( x rd -- info ) 2dup >name drop dup ir-x @ swap ir-resolve @ execute ;
: >unread ( x rd -- 0 ) 2drop 0 ;
\ The statement after this one, kept as the object: >body reads it next.
: >later ( x rd -- x ) drop dup 0= ?bad ;

\ ---- rows: the count of object fields n, then ( reader-xt field ) of each, then the
\ record field of each Bool, then -1. A record field is named as its offset (0 node-x).
: row-pair ( row i -- xt offset ) 2* 1+ cells + cell-pair@ ;
: read-field ( x rd to row i -- ) {: x rd to# row i# :}
  x i# [rt] ctor-get rd row i# row-pair to# + >r execute r> ! ;
: row-bools ( row -- addr ) dup @ 2* 1+ cells + ;
: read-bools ( x to row -- ) row-bools 0 {: x to# at k :}
  begin at k cells + @ dup 0< 0= while x k bool-at swap to# + ! k 1+ to k repeat drop ;
\ The constructor object x read into the record at to by row.
: read-row ( x rd to row -- ) {: x rd to# row :}
  x row @ ctor-of drop row @ 0 ?do x rd to# row i read-field loop x to# row read-bools ;
: read-new ( x rd size row -- rec ) {: x rd size row :}
  size rd new x rd 2 pick row read-row ;
\ An array's elements, each read by xt ( x rd to -- ) into an item of size bytes.
: read-items ( x rd size xt -- arr ) {: rd size xt :} array-of {: x n :}
  n size * cell+ rd new n over ! n 0 ?do
    x i [rt] array-get-core rd 2 pick cell+ i size * + xt execute loop ;
: arg! ( x rd to -- ) >r >arg r> ! ;
: >args ( x rd -- arr ) cell ['] arg! read-items ;
create param-row 2 , ' >index , 0 param-x , ' >type , 0 param-ty , 0 param-borrow , -1 ,
: param! ( x rd to -- ) param-row read-row ;
: >params ( x rd -- arr ) /il-triple ['] param! read-items ;
create info-row 5 , ' >name , 0 ci-name , ' >index , 0 ci-cidx , ' >index , 0 ci-size ,
  ' >index , 0 ci-usize , ' >index , 0 ci-ssize , -1 ,
: >ctor-info ( x rd -- info ) /ctor-info info-row read-new ;

\ ---- expressions
create ctor-row 2 , ' >ctor-info , 0 expr-info , ' >args , 0 expr-ys , -1 ,
create field-row 2 , ' >index , 0 expr-i , ' >index , 0 expr-x , -1 ,   \ reset proj uproj
create reuse-row 3 , ' >index , 0 expr-x , ' >ctor-info , 0 expr-info ,
  ' >args , 0 expr-ys , 0 expr-updt , -1 ,
create sproj-row 3 , ' >index , 0 expr-i , ' >index , 0 expr-offset ,
  ' >index , 0 expr-x , -1 ,
create call-row 2 , ' >callee , 0 expr-callee , ' >args , 0 expr-ys , -1 ,
create ap-row 2 , ' >index , 0 expr-x , ' >args , 0 expr-ys , -1 ,
create box-row 2 , ' >type , 0 expr-ty , ' >index , 0 expr-x , -1 ,
create x-row 1 , ' >index , 0 expr-x , -1 ,
\ By Expr's constructor (lit, 11, is read apart): the row and the kind in il.fs.
create expr-rows ctor-row , il-ctor ,  field-row , il-reset ,  reuse-row , il-reuse ,
  field-row , il-proj ,  field-row , il-uproj ,  sproj-row , il-sproj ,
  call-row , il-fap ,  call-row , il-pap ,  ap-row , il-ap ,  box-row , il-box ,
  x-row , il-unbox ,  0 , 0 ,  x-row , il-isshared ,
11 constant tag-lit  12 constant tag-isshared
\ LitVal.num: its value, or past a boxed scalar its decimal digits; LitVal.str.
: num! ( v rd e -- ) il-num over expr-kind ! {: rd e :}
  dup [rt] scalar? if [rt] unbox e expr-lit ! exit then
  [rt] tag-mpz kind-of [rt] nat>decimal rd ir-arena @ il-text e expr-lit !
  true e expr-big ! ;
: str! ( v rd e -- ) il-str over expr-kind ! {: rd e :}
  [rt] tag-string kind-of [rt] string-text rd ir-arena @ il-text e expr-lit ! ;
: lit! ( v rd e -- ) {: v rd e :} v 1 ctor-of 0 [rt] ctor-get rd e
  v [rt] ptr-tag dup 1 u> ?bad if str! else num! then ;
\ An expression but a literal, by its constructor's row.
: expr! ( x rd e -- ) 2 pick [rt] ptr-tag 2* cells expr-rows + cell-pair@
  2 pick expr-kind ! read-row ;
: >expr ( x rd -- e ) over ctor? 0= ?bad /il-expr over new {: x rd e :}
  x [rt] ptr-tag dup tag-isshared u> ?bad
  tag-lit = if x 1 ctor-of 0 [rt] ctor-get rd e lit! else x rd e expr! then e ;

\ ---- statements
defer >body ( x rd -- node )
create arm-row 2 , ' >ctor-info , 0 alt-info , ' >body , 0 alt-body , -1 ,
create default-row 1 , ' >body , 0 alt-body , -1 ,
: alt! ( x rd to -- ) {: x rd to# :} x ctor? 0= ?bad x [rt] ptr-tag dup 1 u> ?bad
  if x rd to# default-row read-row -1 to# alt-cidx ! exit then
  x rd to# arm-row read-row to# alt-info @ ci-cidx @ to# alt-cidx ! ;
: >alts ( x rd -- arr ) /il-triple ['] alt! read-items ;
create vdecl-row 4 , ' >index , 0 node-x , ' >type , 0 node-ty , ' >expr , 0 node-e ,
  ' >later , 0 node-next , -1 ,
create jdecl-row 4 , ' >index , 0 node-j , ' >params , 0 node-xs , ' >body , 0 node-v ,
  ' >later , 0 node-next , -1 ,
create set-row 4 , ' >index , 0 node-x , ' >index , 0 node-i , ' >arg , 0 node-y ,
  ' >later , 0 node-next , -1 ,
create settag-row 3 , ' >index , 0 node-x , ' >index , 0 node-i ,
  ' >later , 0 node-next , -1 ,
create uset-row 4 , ' >index , 0 node-x , ' >index , 0 node-i , ' >index , 0 node-y ,
  ' >later , 0 node-next , -1 ,
create sset-row 6 , ' >index , 0 node-x , ' >index , 0 node-i , ' >index , 0 node-offset ,
  ' >index , 0 node-y , ' >type , 0 node-ty , ' >later , 0 node-next , -1 ,
create count-row 3 , ' >index , 0 node-x , ' >index , 0 node-i , ' >later , 0 node-next ,
  0 node-c , 0 node-persistent , -1 ,                                  \ inc dec
create del-row 2 , ' >index , 0 node-x , ' >later , 0 node-next , -1 ,
create case-row 4 , ' >name , 0 node-tid , ' >index , 0 node-x , ' >type , 0 node-ty ,
  ' >alts , 0 node-cs , -1 ,
create ret-row 1 , ' >arg , 0 node-y , -1 ,
create jmp-row 2 , ' >index , 0 node-j , ' >args , 0 node-ys , -1 ,
\ By FnBody's constructor, whose numbers are il.fs's kinds.
create stmt-rows vdecl-row , jdecl-row , set-row , settag-row , uset-row , sset-row ,
  count-row , count-row , del-row , case-row , ret-row , jmp-row ,
: new-node ( kind rd -- node ) /il-node swap new tuck node-kind ! ;
: >node ( x rd -- node ) {: x rd :}
  x [rt] scalar? if x small il-unreachable <> ?bad il-unreachable rd new-node exit then
  x ctor? 0= ?bad x [rt] ptr-tag dup il-unreachable u< 0= ?bad
  dup rd new-node swap cells stmt-rows + @ {: node row :} x rd node row read-row node ;
: into-body ( rd -- ) 1 over ir-depth +! ir-depth @ nest-limit >
  if outcome-full seed-fail then ;
\ A body: its statements one after another; only an arm's or a join point's nests.
:noname ( x rd -- node ) {: rd :} rd into-body rd >node dup
  begin dup node-next @ ?dup while rd >node tuck swap node-next ! repeat drop
  -1 rd ir-depth +! ; is >body

\ ---- declarations
create fdecl-row 5 , ' >name , 0 decl-name , ' >params , 0 decl-xs , ' >type , 0 decl-ty ,
  ' >body , 0 decl-body , ' >unread , 0 decl-cname , -1 ,
\ Whether d is Decl.extern (four fields), not Decl.fdecl (five).
: extern-decl? ( d -- flag ) dup ctor? 0= ?bad dup [rt] ptr-tag dup 1 u> ?bad
  tuck 5 swap - ctor-of drop 0<> ;
lf-il set-current
: decl-shape ( d -- extern? xs type )
  dup extern-decl? swap dup 0 [rt] ctor-get 0 >name drop
  dup 1 [rt] ctor-get array-of drop swap 2 [rt] ctor-get 0 >type ;
: read-decl ( d resolve x arena -- decl )
  /ir-reader over il-allot {: rd :} rd ir-arena ! rd ir-x ! rd ir-resolve !
  dup extern-decl? ?bad rd /il-decl fdecl-row read-new il-fdecl over decl-kind ! ;
module-close
base !   \ the BASE this file was loaded with
