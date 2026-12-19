\ The emitter: one IL declaration (il.fs) compiled to a Forth word by
\ COMPILE, and the compilation semantics of Forth's control words, never
\ by evaluating source text (docs/design/TRANSLATION_ROUTE.md, stage 7;
\ the rules R1-R17 of the 2026-12-18 speed experiment and what they
\ lacked). The C that Lean 4.35.0 emits (Lean/Compiler/LCNF/EmitC.lean)
\ is the reference for every form. Untrusted: compiled code is never
\ evidence for a proof.
\
\ What a body becomes. A function of n parameters is a word ( arg1 ..
\ argn -- result ) of its Lean name in lean-code; a declaration with none
\ is a constant: a cell of its name and a nameless word that computes it
\ (load.fs runs it when the module loads, as Lean's module initialiser
\ does). Every variable is a slot of the word's frame (frame.fs); a
\ statement leaves the data stack as it found it. A runtime word takes
\ its arguments in the order of Lean's C function (lean_ctor_set(o, i,
\ v): ( o i v -- )). Forms:
\ - vdecl: the value, then a store to the slot; ret: the value, the frame
\   removed, EXIT; inc dec del set setTag uset sset: runtime words;
\ - case: the scrutinee (obj-tag of an object, the scalar itself), then
\   per alternative `dup CIDX = IF drop ARM THEN`, the last (or default)
\   one `drop ARM` (every arm ends in ret, jmp or unreachable);
\ - jdecl: the continuation first, then the join point's body; a jmp
\   stores its arguments in the join point's parameters and branches
\   forward (AHEAD), resolved by THEN where the body starts;
\ - a self tail call (`let x := f ys; ret x` in f) stores ys in the
\   parameters and branches back (BEGIN ... AGAIN, EmitC's goto _start);
\ - fap: a constant's cell read, else the arguments and a call: of the
\   Lean word, or of the runtime word (lf-rt, decls.fs) of an extern's C
\   name, an immediate one executed (inlined); pap: alloc-closure and
\   closure-set; ap: apply-1 .. apply-16, apply-m beyond; an erased
\   argument is box 0;
\ - literals as EmitC makes them: a Nat below 2^63 its box, a larger one
\   cstr-to-nat of its digits, a string mk-string-unchecked of its bytes
\   (both kept in the word, run when the statement runs).
\ Forth's control-flow stack is the data stack, so the emitter's words
\ keep their own values in locals (not the data stack) whenever they
\ compile a control word, and a shadow of that stack (an entry per
\ orig or dest: an IF, a jump to join point j, the tail loop's BEGIN)
\ says which item CS-ROLL and CS-PICK must reach. Compiled code uses only
\ the runtime words of rt-used below, Lean's words, the frame's
\ primitives, LITERAL and SLITERAL, IF ELSE THEN AHEAD BEGIN AGAIN EXIT,
\ DUP DROP = @ (case dispatch, a constant's cell) and failed-call
\ (tests/il/emit-words.py checks this file for it).
\
\ emit-new ( arena -- em outcome ) makes an emitter that allots its maps
\ in arena (the reader's, emptied per declaration), and the not-yet words
\ of the runtime words lf-rt lacks; emit-free ( em -- ). emit-forward ( em
\ c-addr u n -- ) prepares a name used before its declaration (a Q record
\ of n parameters): a deferred word, or a constant's cell. emit-decl ( em
\ decl -- outcome ) compiles a declaration: ok, or unsupported with the
\ reason kept (emit-why ( em -- why ): why-callee, why-type, why-room,
\ why-other); the declaration's record (decls.fs) is then info-failed and
\ a call of it THROWs decl-failed-throw. emit-count ( em why -- n ) how
\ many failed for a reason; emit-stats ( em -- bodies statements slots
\ cf ) the bodies compiled, their statements, the largest frame and the
\ deepest control-flow stack.
\
\ Example (tests/il/il.fs runs it on its own seeds): after
\ the declarations of `double` are emitted, `21 2* 1+ double 2/ .` prints
\ 42 (a Nat n is the cell 2n+1).
\
\ State: an emitter record per caller; the word lists of decls.fs, which
\ the declarations compiled add to.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/outcome.fs
require ../lib/xt-table.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ./il.fs
require ./frame.fs
require ./decls.fs

lf-il-private module-open
lf-il set-current
1 constant why-callee     \ a call of a name with no usable declaration
2 constant why-type       \ a form refused: a type without words, a dec of n > 1
3 constant why-room       \ the arena or the control-flow shadow is full
4 constant why-other      \ another THROW (a malformed body)
lf-il-private set-current
5 constant /whys
lf-il set-current
\ Entries of the control-flow shadow: what the data stack, Gforth's control-flow
\ stack, holds at four cells an entry with half to spare, at most 65536: 512 at
\ Gforth's default 4096 cells, 65536 at run's -d 16M (Lean's deepest body needs 242).
s" stack-cells" environment? 0= [if] 4096 [then] 8 / 65536 min constant cf-room
lf-il-private set-current
-4320 constant emit-throw-base
: emit-fail ( why -- ) emit-throw-base swap - throw ;
begin-structure /emit
  field: em-arena
  field: em-decl
  field: em-slots      \ variable index -> slot + 1 (0: none), a cell array
  field: em-joins      \ join point index -> its jdecl node
  field: em-size       \ entries of the two maps
  field: em-nslots
  field: em-tail       \ the body has a self tail call
  field: em-fwd        \ the deferred word to set when the word is done, or 0
  field: em-cf         \ the shadow: two cells an entry (kind, id)
  field: em-cf-depth
  field: em-why
  field: em-bodies  field: em-stmts  field: em-maxslots  field: em-maxcf
  /whys cells +field em-failed
  256 +field em-buf
end-structure
0 constant cf-if  1 constant cf-jump  2 constant cf-dest

\ Every runtime word compiled code calls (src/il/RUNTIME_WORDS.md).
create rt-used
  s" alloc-ctor" counted,   s" ctor-set" counted,       s" ctor-get" counted,
  s" ctor-release" counted, s" is-exclusive" counted,   s" dec-ref" counted,
  s" scalar?" counted,      s" ctor-set-tag" counted,   s" obj-tag" counted,
  s" ctor-get-usize" counted, s" ctor-set-usize" counted,
  s" ctor-get-float" counted, s" ctor-get-uint8" counted, s" ctor-get-uint16" counted,
  s" ctor-get-uint32" counted, s" ctor-get-uint64" counted, s" ctor-get-float32" counted,
  s" ctor-set-float" counted, s" ctor-set-uint8" counted, s" ctor-set-uint16" counted,
  s" ctor-set-uint32" counted, s" ctor-set-uint64" counted, s" ctor-set-float32" counted,
  s" alloc-closure" counted, s" closure-set" counted,  s" apply-m" counted,
  s" apply-1" counted,  s" apply-2" counted,  s" apply-3" counted,  s" apply-4" counted,
  s" apply-5" counted,  s" apply-6" counted,  s" apply-7" counted,  s" apply-8" counted,
  s" apply-9" counted,  s" apply-10" counted, s" apply-11" counted, s" apply-12" counted,
  s" apply-13" counted, s" apply-14" counted, s" apply-15" counted, s" apply-16" counted,
  s" box" counted,      s" box-usize" counted, s" box-uint32" counted,
  s" box-uint64" counted, s" box-float" counted, s" box-float32" counted,
  s" unbox" counted,    s" unbox-usize" counted, s" unbox-uint32" counted,
  s" unbox-uint64" counted, s" unbox-float" counted, s" unbox-float32" counted,
  s" cstr-to-nat" counted, s" mk-string-unchecked" counted, s" is-shared" counted,
  s" inc" counted,  s" inc-n" counted,  s" inc-ref" counted,  s" inc-ref-n" counted,
  s" dec" counted,  s" free-object" counted,  s" internal-panic-unreachable" counted,
  0 c, align
: rt-need-all ( -- )
  rt-used begin dup c@ while dup count rt-need counted-next repeat drop ;

\ ---- the walk of a body (no control words compiled: data stack free)
defer walk ( em xt node -- )
: walk-alts ( em xt cs -- ) {: em xt cs :}
  cs items 0 ?do em xt cs i triple alt-body @ walk loop ;
: walk-in ( em xt node -- )
  dup node-kind @ il-jdecl = if node-v @ walk exit then
  dup node-kind @ il-case = if node-cs @ walk-alts exit then drop 2drop ;
\ Run xt ( em node -- em ) on every node of the body at node.
:noname ( em xt node -- )
  begin dup while >r 2dup r@ swap execute drop 2dup r@ walk-in r> node-next @ repeat
  drop 2drop ; is walk

\ ---- variables: slots and join points
: bigger ( em n -- em ) 1+ over em-size @ max over em-size ! ;
: params-bigger ( em xs -- em )
  dup items 0 ?do dup i triple param-x @ swap >r bigger r> loop drop ;
: note-size ( em node -- em )
  dup node-kind @ il-vdecl = if node-x @ bigger exit then
  dup node-kind @ il-jdecl = if
    dup node-j @ swap >r bigger r> node-xs @ params-bigger exit then
  drop ;
: in-range ( em var -- em var ) 2dup swap em-size @ u< 0= if why-other emit-fail then ;
: slot-cell ( em var -- addr ) in-range cells swap em-slots @ + ;
: slot ( em var -- k ) slot-cell @ 1- dup 0< if why-other emit-fail then ;
: assign ( em var -- )
  2dup slot-cell dup @ if drop 2drop exit then
  >r drop dup em-nslots @ 1+ dup r> ! swap em-nslots ! ;
: assign-params ( em xs -- ) dup items 0 ?do 2dup i triple param-x @ assign loop 2drop ;
: same-text? ( text1 text2 -- flag ) >r cell-count r> cell-count compare 0= ;
: ret-of? ( node x -- flag ) swap dup node-kind @ il-ret = >r node-y @ = r> and ;
\ `let x := f ys; ret x` with f the declaration compiled, ys of its arity.
: fap? ( vdecl -- flag ) node-e @ expr-kind @ il-fap = ;
\ The call of e is of the declaration compiled, with its arity.
: self-call? ( em e -- flag ) swap em-decl @ {: e d :}
  d decl-name @ e expr-name @ same-text? d decl-xs @ items e expr-ys @ items = and ;
\ Asked of vdecl nodes only (note-node, vdecl,).
: tail-call? ( em vdecl -- flag )
  dup fap? 0= if 2drop false exit then
  dup node-next @ over node-x @ ret-of? 0= if 2drop false exit then node-e @ self-call? ;
: note-join ( em node -- ) 2dup node-j @ in-range cells swap em-joins @ + ! drop ;
: count-stmt ( em node -- em node ) over 1 swap em-stmts +! ;
: note-vdecl ( em node -- em )
  2dup tail-call? if over true swap em-tail ! then node-x @ over swap assign ;
: note-jdecl ( em node -- em ) 2dup note-join node-xs @ over swap assign-params ;
: note-node ( em node -- em )
  count-stmt dup node-kind @ il-vdecl = if note-vdecl exit then
  dup node-kind @ il-jdecl = if note-jdecl exit then drop ;
: map ( em -- addr ) dup em-size @ cells swap em-arena @ il-allot ;
: reset ( em decl -- em )
  over em-decl ! 0 over em-size ! 0 over em-nslots ! 0 over em-tail ! 0 over em-cf-depth !
  0 over em-fwd ! ;
: walk-decl ( em xt -- em ) over swap over em-decl @ decl-body @ walk ;
: prepare ( em decl -- )
  reset dup em-decl @ decl-xs @ params-bigger ['] note-size walk-decl
  dup map over em-slots ! dup map over em-joins !
  dup dup em-decl @ decl-xs @ assign-params ['] note-node walk-decl
  dup em-nslots @ over em-maxslots @ max swap em-maxslots ! ;

\ ---- the shadow of the control-flow stack
: cf-entry ( em i -- addr ) 2* cells swap em-cf @ + ;
: cf-push ( em kind id -- ) {: em kind id :}
  em em-cf-depth @ dup cf-room < 0= if why-room emit-fail then
  >r kind id em r> cf-entry 2! 1 em em-cf-depth +!
  em em-cf-depth @ em em-maxcf @ max em em-maxcf ! ;
\ CS-ROLL the k-th item to the top, and its shadow entry with it.
: cf-roll ( em k -- ) {: em k :}
  k cs-roll em em-cf-depth @ 1- k - {: i :}
  em i cf-entry 2@ em i 1+ cf-entry em i cf-entry k 2* cells move
  em em-cf-depth @ 1- em swap cf-entry 2! ;
: cf-then ( em -- ) {: em :} postpone then -1 em em-cf-depth +! ;
\ The index of the topmost entry (kind, id), or -1.
: cf-find ( em kind id -- i ) {: em kind id :}
  -1 em em-cf-depth @ 0 ?do em i cf-entry 2@ id = swap kind = and if drop i then loop ;
: cf-top-k ( em i -- k ) swap em-cf-depth @ 1- swap - ;
\ Resolve every jump to join point j: THEN for each, brought to the top.
: resolve-join ( em j -- ) {: em j :}
  begin em cf-jump j cf-find dup 0< 0= while
    em swap cf-top-k em swap cf-roll em cf-then repeat drop ;

\ ---- compiling small things
: literal, ( x -- ) postpone literal ;
: rt, ( c-addr u -- ) rt-xt if execute else compile, then ;
: var, ( em var -- ) slot frame@, ;
: var! ( em var -- ) slot frame!, ;
: arg, ( em a -- ) dup 0< if 2drop 1 literal, else var, then ;
: args, ( em array -- ) dup items 0 ?do 2dup i item @ arg, loop 2drop ;
\ A runtime word named prefix + the suffix of a scalar type (ctor-get-uint8 ..).
create ty-suffixes s" float" counted, s" uint8" counted, s" uint16" counted,
  s" uint32" counted, s" uint64" counted, s" usize" counted, 0 c, align
: ty-name ( ty -- c-addr u )
  dup ty-float32 = if drop s" float32" exit then
  dup ty-usize u> if drop why-type emit-fail then ty-suffixes swap counted-nth count ;
\ The runtime word named by text2 followed by text1, joined in em's buffer.
: joined-rt, ( c-addr1 u1 c-addr2 u2 em -- )
  em-buf dup >r bytes-put bytes-put r> tuck - rt, ;
: typed-rt, ( em c-addr u ty -- ) {: em a u ty :} ty ty-name a u em joined-rt, ;
\ Types as bit masks: objects; box and unbox by a type's own word.
: ty-bit ( ty -- mask ) 1 swap lshift ;
ty-obj ty-bit ty-tobj ty-bit or ty-tagged ty-bit or ty-void ty-bit or constant obj-types
ty-usize ty-bit ty-u32 ty-bit or ty-u64 ty-bit or ty-float ty-bit or ty-float32 ty-bit or
constant own-boxes
: obj-type? ( ty -- flag ) ty-bit obj-types and 0<> ;
: boxed-own? ( ty -- flag ) ty-bit own-boxes and 0<> ;
\ ( o -- o ) each argument stored in a new object by a runtime word ( o i a -- ).
: sets, ( em ys c-addr u -- ) {: em ys a u :}
  ys items 0 ?do postpone dup i literal, em ys i item @ arg, a u rt, loop ;

\ ---- expressions ( em e ty -- ): the value on the stack
: ci-scalar? ( info -- flag ) dup ci-size @ over ci-usize @ or swap ci-ssize @ or 0= ;
: ctor-alloc, ( info -- ) dup ci-cidx @ literal, dup ci-size @ literal,
  dup ci-usize @ cells swap ci-ssize @ + literal, s" alloc-ctor" rt, ;
: fields, ( em ys -- ) s" ctor-set" sets, ;
: ctor, ( em e ty -- )
  drop dup expr-info @ dup ci-scalar? if ci-cidx @ 2* 1+ literal, 2drop exit then
  ctor-alloc, expr-ys @ fields, ;
: releases, ( em x n -- ) 0 ?do 2dup var, i literal, s" ctor-release" rt, loop 2drop ;
: reset, ( em e ty -- ) {: em e ty :}
  em e expr-x @ var, s" is-exclusive" rt, postpone if
  em e expr-x @ e expr-i @ releases, em e expr-x @ var,
  postpone else em e expr-x @ var, s" dec-ref" rt, 1 literal, postpone then ;
: retag, ( e -- ) dup expr-updt @ 0= if drop exit then
  postpone dup expr-info @ ci-cidx @ literal, s" ctor-set-tag" rt, ;
: reuse, ( em e ty -- ) {: em e ty :}
  em e expr-x @ var, s" scalar?" rt, postpone if e expr-info @ ctor-alloc, postpone else
  em e expr-x @ var, e retag, postpone then em e expr-ys @ fields, ;
: x-i, ( em e -- ) tuck expr-x @ var, expr-i @ literal, ;
: proj, ( em e ty -- ) drop x-i, s" ctor-get" rt, ;
: uproj, ( em e ty -- ) drop x-i, s" ctor-get-usize" rt, ;
: sproj, ( em e ty -- )
  >r 2dup expr-x @ var, dup expr-i @ cells swap expr-offset @ + literal,
  s" ctor-get-" r> typed-rt, ;
: callee ( e -- info )
  expr-name @ cell-count info-find dup 0= if why-callee emit-fail then ;
\ What compiled code calls in place of a declaration that did not compile.
: failed-call ( info -- )
  ." call of a declaration that did not compile: " info-name@ type cr
  decl-failed-throw throw ;
: failed, ( info -- ) literal, postpone failed-call ;
: call, ( info -- )
  dup info-kind @ info-failed = if failed, exit then
  dup info-kind @ info-none = if drop why-callee emit-fail then
  dup info-xt @ swap info-imm @ if execute else compile, then ;
\ The arguments of a call, those an extern does not take (erased) left out.
: kept-args, ( em ys skip -- ) {: em ys skip :}
  ys items 0 ?do skip i ty-bit and 0= if em ys i item @ arg, then loop ;
: fap, ( em e ty -- )
  drop dup callee dup info-kind @ info-constant =
  if info-cell @ literal, postpone @ 2drop exit then
  dup >r info-skip @ swap expr-ys @ swap kept-args, r> call, ;
: closure, ( info n -- ) over info-xt @ literal, swap info-arity @ literal, literal,
  s" alloc-closure" rt, ;
: pap, ( em e ty -- )
  drop dup callee dup info-kind @ info-failed = if failed, 2drop exit then
  dup info-kind @ info-function <> if why-callee emit-fail then
  over expr-ys @ items closure, expr-ys @ s" closure-set" sets, ;
: apply, ( em n -- )
  dup 16 > if literal, drop s" apply-m" rt, exit then
  swap >r u>decimal s" apply-" r> joined-rt, ;
: ap, ( em e ty -- ) {: em e ty :}
  em e expr-x @ var, em e expr-ys @ args, em e expr-ys @ items apply, ;
: box, ( em e ty -- ) {: em e ty :}
  em e expr-x @ var, e expr-ty @ dup boxed-own? if >r em s" box-" r> typed-rt, exit then
  drop s" box" rt, ;
: unbox, ( em e ty -- ) {: em e ty :}
  em e expr-x @ var, ty boxed-own? if em s" unbox-" ty typed-rt, exit then s" unbox" rt, ;
: big-nat, ( c-addr u -- ) postpone sliteral s" cstr-to-nat" rt, ;
\ A Nat literal (EmitC's emitNumLit): an object type's boxed when it fits
\ (the reader keeps one past max-n as digits), else made at run time; a
\ scalar type's the number itself, a UInt64 or USize past max-n included.
: num, ( em e ty -- ) {: em e ty :}
  ty obj-type? 0= if
    e expr-lit @ e expr-big @ if cell-count decimal>u then literal, exit then
  e expr-big @ if e expr-lit @ cell-count big-nat, exit then e expr-lit @ 2* 1+ literal, ;
: str, ( em e ty -- )
  drop nip expr-lit @ cell-count 2dup utf8-count >r postpone sliteral r> literal,
  s" mk-string-unchecked" rt, ;
: isshared, ( em e ty -- ) drop expr-x @ var, s" is-shared" rt, ;
: bad-form ( em x ty | em node -- ) why-other emit-fail ;
14 ' bad-form xt-table: expr-emitters
' ctor, il-ctor expr-emitters xt-table!    ' reset, il-reset expr-emitters xt-table!
' reuse, il-reuse expr-emitters xt-table!  ' proj, il-proj expr-emitters xt-table!
' uproj, il-uproj expr-emitters xt-table!  ' sproj, il-sproj expr-emitters xt-table!
' fap, il-fap expr-emitters xt-table!      ' pap, il-pap expr-emitters xt-table!
' ap, il-ap expr-emitters xt-table!        ' box, il-box expr-emitters xt-table!
' unbox, il-unbox expr-emitters xt-table!  ' num, il-num expr-emitters xt-table!
' str, il-str expr-emitters xt-table!      ' isshared, il-isshared expr-emitters xt-table!
: expr, ( em e ty -- ) over expr-kind @ expr-emitters xt-table@ execute ;

\ ---- statements ( em node -- next )
defer body, ( em node -- )
: params! ( em xs -- )
  dup items 0 ?do 2dup dup items i - 1- triple param-x @ var! loop 2drop ;
: tail, ( em node -- ) {: em node :}
  em node node-e @ expr-ys @ args, em em em-decl @ decl-xs @ params!
  em 0 cf-top-k cs-pick postpone again ;
: vdecl, ( em node -- next ) {: em node :}
  em node tail-call? if em node tail, 0 exit then
  em node node-e @ node node-ty @ expr, em node node-x @ var! node node-next @ ;
: jdecl, ( em node -- next ) {: em node :}
  em node node-next @ body, em node node-j @ resolve-join em node node-v @ body, 0 ;
: xv, ( em node -- em node ) 2dup node-x @ var, ;
: i, ( node -- node ) dup node-i @ literal, ;
: y, ( em node -- em node ) 2dup node-y @ arg, ;
: set, ( em node -- next ) xv, i, y, s" ctor-set" rt, nip node-next @ ;
: settag, ( em node -- next ) xv, i, s" ctor-set-tag" rt, nip node-next @ ;
: uset, ( em node -- next ) xv, i, y, s" ctor-set-usize" rt, nip node-next @ ;
: sset, ( em node -- next )
  xv, dup node-i @ cells over node-offset @ + literal, y,
  2dup s" ctor-set-" rot node-ty @ typed-rt, nip node-next @ ;
create inc-names s" inc" counted, s" inc-n" counted, s" inc-ref" counted,
  s" inc-ref-n" counted, 0 c, align
\ inc of n > 1 takes n; inc-ref and inc-ref-n skip the scalar check (c false).
: inc, ( em node -- next )
  xv, dup node-i @ 1 <> dup if over node-i @ literal, then 1 and
  over node-c @ 0= 2 and or inc-names swap counted-nth count rt, nip node-next @ ;
: dec, ( em node -- next )
  dup node-i @ 1 <> if why-type emit-fail then
  xv, dup node-c @ if s" dec" else s" dec-ref" then rt, nip node-next @ ;
: del, ( em node -- next ) xv, s" free-object" rt, nip node-next @ ;
: guard, ( em cidx -- p ) {: em cidx :}
  postpone dup cidx literal, postpone = postpone if em cf-if 0 cf-push
  em em-cf-depth @ 1- ;
: arm-close ( em p -- ) {: em p :} em p cf-top-k {: k :} em k cf-roll em cf-then ;
: arm-guarded, ( em alt p -- ) {: em alt p :}
  postpone drop em alt alt-body @ body, em p arm-close ;
: arm, ( em alt last? -- ) {: em alt last? :}
  last? alt alt-cidx @ 0< or if postpone drop em alt alt-body @ body, exit then
  em alt alt-cidx @ guard, >r em alt r> arm-guarded, ;
: arms, ( em cs -- ) {: em cs :}
  cs items 0 ?do em cs i triple i 1+ cs items = arm,
  cs i triple alt-cidx @ 0< if leave then loop ;
: case, ( em node -- next ) {: em node :}
  em node node-x @ var, node node-ty @ obj-type? if s" obj-tag" rt, then
  node node-cs @ items 0= if postpone drop s" internal-panic-unreachable" rt, 0 exit then
  em node node-cs @ arms, 0 ;
: ret, ( em node -- next ) y, drop em-nslots @ frame-leave, postpone exit 0 ;
: join-params ( em j -- xs )
  in-range cells over em-joins @ + @ dup 0= if why-other emit-fail then node-xs @ nip ;
: jmp, ( em node -- next ) {: em node :}
  em node node-ys @ args, em em node node-j @ join-params params! postpone ahead
  em cf-jump node node-j @ cf-push 0 ;
: unreachable, ( em node -- next ) 2drop s" internal-panic-unreachable" rt, 0 ;
13 ' bad-form xt-table: stmt-emitters
' vdecl, il-vdecl stmt-emitters xt-table!  ' jdecl, il-jdecl stmt-emitters xt-table!
' set, il-set stmt-emitters xt-table!      ' settag, il-settag stmt-emitters xt-table!
' uset, il-uset stmt-emitters xt-table!    ' sset, il-sset stmt-emitters xt-table!
' inc, il-inc stmt-emitters xt-table!      ' dec, il-dec stmt-emitters xt-table!
' del, il-del stmt-emitters xt-table!      ' case, il-case stmt-emitters xt-table!
' ret, il-ret stmt-emitters xt-table!      ' jmp, il-jmp stmt-emitters xt-table!
' unreachable, il-unreachable stmt-emitters xt-table!
: stmt, ( em node -- next ) dup node-kind @ stmt-emitters xt-table@ execute ;
:noname ( em node -- ) {: em node :} node begin ?dup while em swap stmt, repeat ; is body,

\ ---- a declaration
\ The deferred word made for a function used before its declaration.
: fwd-note ( em info -- )
  dup info-kind @ info-function = if info-xt @ swap em-fwd ! else 2drop then ;
\ Start the word: a constant's nameless one, or a function's of its name.
: start-word ( em decl -- ) {: em decl :}
  decl decl-xs @ items 0= if :noname exit then
  decl decl-name @ cell-count 2dup info-make dup em swap fwd-note >r
  lean-code ['] : named-in info-function r@ info-kind ! latestxt r> info-xt ! ;
: body-word, ( em decl -- ) {: em decl :}
  decl decl-xs @ items em em-nslots @ frame-enter,
  em em-tail @ if postpone begin em cf-dest 0 cf-push then em decl decl-body @ body,
  em em-tail @ if postpone again then postpone ; ;
: cell-make ( info -- )
  dup info-name@ lean-code ['] create named-in here 0 , swap info-cell ! ;
\ A constant's record: its cell (made once) and the word that computes it.
: constant-done ( xt decl -- )
  decl-name @ cell-count info-make dup info-cell @ 0= if dup cell-make then
  info-constant over info-kind ! info-thunk ! ;
\ A finished function: the deferred word used before it is set to it.
: word-done ( em decl -- )
  decl-name @ cell-count info-find info-xt @ swap em-fwd @ ?dup if defer! else drop then ;
: compile-decl ( em decl -- ) {: em decl :}
  em decl prepare em decl start-word em decl body-word,
  decl decl-xs @ items 0= if decl constant-done else em decl word-done then
  1 em em-bodies +! ;
\ An extern: the runtime word of its C name (of its own name when it has none).
\ The erased parameters of a declaration as a mask (a parameter past 63 is passed).
: erased-mask ( decl -- mask )
  0 swap decl-xs @ dup items 64 min 0 ?do dup i triple param-ty @ ty-erased = if
    swap 1 i lshift or swap then loop drop ;
: extern-name ( decl -- c-addr u )
  dup decl-cname @ ?dup if nip else decl-name @ then cell-count ;
: extern-done ( em decl -- ) {: em decl | info :}
  decl decl-name @ cell-count info-make to info  decl erased-mask info info-skip !
  decl extern-name em em-buf rt-name 2dup rt-need rt-xt info info-imm ! info info-xt !
  info-extern info info-kind ! ;
: why-of ( code -- why )
  emit-throw-base over - dup 1 /whys within if nip exit then drop
  seed-throw-base swap - outcome-full = if why-room else why-other then ;
: forward-failed ( -- ) decl-failed-throw throw ;
\ After a THROW in the middle of a word: back to interpreting, the reason kept.
: abandon ( em decl code -- ) {: em decl code :}
  postpone [ [defined] clear-litstack [if] clear-litstack [then]
  code why-of dup em em-why ! cells em em-failed + 1 swap +!
  em em-fwd @ ?dup if ['] forward-failed swap defer! then
  info-failed decl decl-name @ cell-count info-make info-kind ! ;
lf-il set-current
: emit-new ( arena -- em outcome )
  /emit allocate if 2drop 0 outcome-full exit then dup /emit erase tuck em-arena !
  cf-room 2* cells allocate if drop free drop 0 outcome-full exit then over em-cf !
  rt-need-all outcome-ok ;
: emit-free ( em -- ) dup em-cf @ free drop free drop ;
: emit-forward ( em c-addr u n -- )
  >r info-make r@ over info-arity ! nip dup info-kind @ info-none <> if r> 2drop exit then
  r> if noname defer latestxt over info-xt ! info-function swap info-kind ! exit then
  dup cell-make info-constant swap info-kind ! ;
lf-il-private set-current
\ A declaration's arity and whether it gives an object, in its record.
: decl-info ( decl -- decl ) dup decl-name @ cell-count info-make
  over decl-xs @ items over info-arity ! over decl-ty @ obj-type? swap info-obj ! ;
\ The name declared before (Lean's environment holds each name once: a second
\ F or E record of it, as when a module is loaded twice, is a malformed seed).
: declared-before? ( decl -- flag )
  decl-name @ cell-count info-make info-declared dup @ swap true swap ! ;
lf-il set-current
: emit-decl ( em decl -- outcome )
  dup declared-before? if 2drop outcome-invalid exit then
  decl-info dup decl-kind @ il-extern = if extern-done outcome-ok exit then
  2dup ['] compile-decl catch ?dup if nip nip abandon outcome-unsupported exit then
  2drop outcome-ok ;
: emit-why ( em -- why ) em-why @ ;
: emit-count ( em why -- n ) cells swap em-failed + @ ;
: emit-stats ( em -- bodies statements slots cf )
  >r r@ em-bodies @ r@ em-stmts @ r@ em-maxslots @ r> em-maxcf @ ;
module-close
base !   \ the BASE this file was loaded with
