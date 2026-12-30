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
\ does), except a closed term (an L record: lazy-mark), computed at its first
\ read and kept, as Lean's lean_obj_once (the image's one write after it is
\ sealed, see State). A variable is a slot of the word's frame (frame.fs), and the
\ variables of an alternative or of a join point's body give their slots back after it;
\ but a variable whose value is known here (a number that fits a cell, a constructor
\ without fields) has no slot and is a literal at each use, and one that the next
\ statement returns, or jumps with as its one argument, stays on the data stack.
\ Otherwise a statement leaves the data stack as it found it. A runtime
\ word takes its arguments in the order of Lean's C function
\ (lean_dec_ref(o): ( o -- )), but for ctor-put and closure-put ( value
\ object i -- ), lean_ctor_set with the value first. Forms:
\ - vdecl: the value, then a store to the slot; ret: the value, the frame
\   removed, EXIT; inc dec del set setTag uset sset: runtime words;
\ - case: the scrutinee (obj-tag of an object, the scalar itself), then per alternative
\   `dup CIDX = IF drop ARM THEN`, for the last two `CIDX = IF ARM THEN ARM` (0= for a
\   CIDX of 0; every arm ends in ret, jmp or unreachable). An object with two
\   alternatives, one of them a constructor without fields, is compared itself with that
\   constructor's box: no obj-tag;
\ - ctor: alloc-known with the header and the size class made here, when the size is one
\   of the small classes, else alloc-ctor; then a ctor-put for each field;
\ - jdecl: the continuation first, then the join point's body; a jmp
\   stores its arguments in the join point's parameters and branches
\   forward (AHEAD), resolved by THEN where the body starts;
\ - a self tail call (`let x := f ys; ret x` in f) stores ys in the
\   parameters and branches back (BEGIN ... AGAIN, EmitC's goto _start);
\ - fap: a constant's cell read (lazy@ for a closed term, constant-value for one whose
\   body is not compiled yet), else the arguments
\   and a call: of the Lean word, or of the runtime word (lf-rt, decls.fs) of
\   an extern's C name (its body in place where src/rt/words.fs makes it so); pap:
\   alloc-closure and closure-put; ap: apply-1 .. apply-16, apply-m beyond; an erased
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
\ DUP DROP = 0= OVER @ (case dispatch, a field's object, a constant's cell) and
\ failed-call (tests/il/emit-words.py checks this file for it).
\
\ emit-new ( arena -- em outcome ) makes an emitter that allots its maps
\ in arena (the reader's, emptied per declaration), and the not-yet words
\ of the runtime words lf-rt lacks; emit-free ( em -- ). emit-forward ( em
\ c-addr u n -- ) prepares a name used before its declaration (a Q record
\ of n parameters): a deferred word, or a constant's cell. emit-decl ( em
\ decl -- outcome ) compiles a declaration: ok, or unsupported with the
\ reason kept (emit-why ( em -- why ): why-callee, why-type, why-room,
\ why-other); the declaration's record (decls.fs) is then info-failed and
\ a call of it THROWs decl-failed-throw. emit-later ( decl -- info | 0 ) declares a
\ seed's F declaration without compiling it (0: its name is declared before); its maker,
\ which the caller sets, compiles it at its first use by emit-code (stubs.fs).
\ emit-count ( em why -- n ) how many failed for a reason; emit-stats ( em -- bodies
\ statements slots cf ) the bodies compiled, their statements, the largest frame and the
\ deepest control-flow stack. bodies-refused ( -- a-addr ) how many
\ bodies the machine code's generator (native/compile.fs) gave back, and
\ are Forth words. emit-code ( em decl info -- outcome ) compiles into a
\ record of the caller's (a run's program, program.fs), the image sealed
\ or not: a nameless word, no name looked up or made. lazy-mark ( info
\ -- ) makes a constant a closed term (before its uses are compiled);
\ constant-value ( info -- v ) reads a constant, a closed term computed
\ first when unread.
\
\ Example (tests/il/il.fs runs it on its own seeds): after
\ the declarations of `double` are emitted, `21 2* 1+ double 2/ .` prints
\ 42 (a Nat n is the cell 2n+1).
\
\ State: an emitter record per caller; the word lists of decls.fs, which
\ the declarations compiled add to. One exception to the sealed image being
\ read-only (review tr-p3b M3, step 4a; the other is stubs.fs's): a closed term's cell
\ and its info-lazy are written at its first read, during a run, without a lock, and its
\ value is allocated in the heap of the context that reads it first. That is Lean's
\ process global of lean_obj_once, but Lean takes the once token's
\ lock (lean_obj_once_cold) and its heap outlives every thread; until part
\ P6 gives it a lock and a heap that outlives contexts (or computes every
\ closed term before the first context-new), only one task may run compiled
\ code (heap.fs, docs/development/RUNTIME.md "Objects and memory").

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/outcome.fs
require ../lib/xt-table.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ../lib/bounds.fs
require ../lib/bits.fs
require ../lib/context.fs
require ./il.fs
require ./frame.fs
require ./decls.fs
require ./stubs.fs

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
-4420 constant emit-throw-base
: emit-fail ( why -- ) emit-throw-base swap - throw ;
begin-structure /emit
  field: em-arena
  field: em-decl
  field: em-info       \ the record it compiles into (decls.fs)
  field: em-slots      \ variable index -> slot + 1; 0: not bound; negative: the vdecl
                       \ node, negated, of one without a slot (known or passed)
  field: em-joins      \ join point index -> its jdecl node, 0: not declared
  field: em-size       \ entries of the two maps
  field: em-nslots     \ slots taken by the variables in scope, while they are assigned
  field: em-frame      \ the most of them at once: the frame's size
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

\ Every runtime word compiled code calls (src/il/RUNTIME_WORDS.md): these, the
\ typed ones (typed-rt,: ctor-get-T ctor-set-T box-T unbox-T) and apply-1 .. apply-16,
\ which rt-need-all names from the same tables the emitter compiles them by.
create rt-used
  s" alloc-ctor" counted,   s" ctor-put" counted,       s" ctor-get" counted,
  s" alloc-known" counted,
  s" ctor-release" counted, s" is-exclusive" counted,   s" dec-ref" counted,
  s" scalar?" counted,      s" ctor-set-tag" counted,   s" obj-tag" counted,
  s" ctor-get-usize" counted, s" ctor-set-usize" counted,
  s" alloc-closure" counted, s" closure-put" counted,  s" apply-m" counted,
  s" box" counted,  s" unbox" counted,  s" cstr-to-nat" counted,
  s" mk-string-unchecked" counted,
  s" inc" counted,  s" inc-n" counted,  s" inc-ref" counted,  s" inc-ref-n" counted,
  s" dec" counted,  s" del-object" counted,  s" internal-panic-unreachable" counted,
  0 c, align

\ ---- the walk of a body (no control words compiled: data stack free)
defer walk ( em xt node -- em xt )
\ A body whose variables nothing outside it reads (an alternative's, a join point's): the
\ slots taken for them are free again after it, for the next one's.
: scoped-walk ( em xt node -- em xt )
  {: em xt node :} em em-nslots @ {: slots :} em xt node walk slots em em-nslots ! ;
: walk-alts ( em xt cs -- em xt )
  dup items 0 ?do dup i triple alt-body @ swap >r scoped-walk r> loop drop ;
: walk-in ( em xt node -- em xt )
  dup node-kind @ il-jdecl = if node-v @ scoped-walk exit then
  dup node-kind @ il-case = if node-cs @ walk-alts exit then drop ;
\ Run xt ( em node -- em ) on every node of the body at node; em and xt kept.
:noname ( em xt node -- em xt )
  begin dup while >r 2dup r@ swap execute drop r@ walk-in r> node-next @ repeat drop ;
is walk

\ ---- types
\ Types as bit masks: objects; box and unbox by a type's own word.
: ty-bit ( ty -- mask ) 1 swap lshift ;
ty-obj ty-bit ty-tobj ty-bit or ty-tagged ty-bit or ty-void ty-bit or constant obj-types
ty-usize ty-bit ty-u32 ty-bit or ty-u64 ty-bit or ty-float ty-bit or ty-float32 ty-bit or
constant own-boxes
: obj-type? ( ty -- flag ) ty-bit obj-types and 0<> ;
: boxed-own? ( ty -- flag ) ty-bit own-boxes and 0<> ;

\ ---- variables: slots and join points
\ (Each index is below il-count-limit: the reader refuses a larger one, review M3.)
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
\ Each index is bound once in a body, as Lean's checkDecls has it: the map keeps one
\ entry an index for the whole body, and slots are shared, so a second one is malformed.
: bound-once ( em var -- em var ) 2dup slot-cell @ if why-other emit-fail then ;
: assign ( em var -- )
  bound-once 2dup slot-cell >r drop dup em-nslots @ 1+ dup r> !
  2dup swap em-nslots !  over em-frame @ max swap em-frame ! ;
: assign-params ( em xs -- ) dup items 0 ?do 2dup i triple param-x @ assign loop 2drop ;
: ret-of? ( node x -- flag ) swap dup node-kind @ il-ret = >r node-y @ = r> and ;
\ `let x := f ys; ret x` with f the declaration compiled, ys of its arity.
: fap? ( vdecl -- flag ) node-e @ expr-kind @ il-fap = ;
\ The callee of e is the declaration compiled: the same record, or the same name.
: calls-self? ( em e -- flag )
  dup expr-callee @ ?dup if nip swap em-info @ = exit then
  expr-name @ swap em-decl @ decl-name @ cell-counted= ;
: arity-args? ( em e -- flag ) expr-ys @ items swap em-decl @ decl-xs @ items = ;
\ The call of e is of the declaration compiled, with its arity.
: self-call? ( em e -- flag ) 2dup calls-self? if arity-args? exit then 2drop false ;
\ Asked of vdecl nodes only (note-node, vdecl,).
: tail-call? ( em vdecl -- flag )
  dup fap? 0= if 2drop false exit then
  dup node-next @ over node-x @ ret-of? 0= if 2drop false exit then node-e @ self-call? ;
: note-join ( em node -- ) 2dup node-j @ in-range cells swap em-joins @ +
  dup @ if why-other emit-fail then ! drop ;
: count-stmt ( em node -- em node ) over 1 swap em-stmts +! ;
\ A callee's record found once, kept in the call's node, and what the call compiles of it
\ made when its body is not compiled yet (the call itself reports an unusable one).
: callee-found ( e -- info | 0 ) dup expr-callee @ ?dup if nip exit then
  expr-name @ cell-count info-find dup if dup info-kind @ 0= if drop 0 then then ;
: call? ( e -- flag ) expr-kind @ dup il-fap = swap il-pap = or ;
: callee-noted ( em e -- ) dup callee-found tuck swap expr-callee ! {: em info :}
  info 0<> info em em-info @ <> and if info callee-ready then ;
: note-callee ( em node -- em node )
  2dup node-e @ dup call? if callee-noted else 2drop then ;
\ A constructor without fields is a scalar.
: ci-scalar? ( info -- flag ) dup ci-size @ over ci-usize @ or swap ci-ssize @ or 0= ;
\ Its box, when it is one.
rt-needs box known-ctor? known-ctor mark-persistent
: known-box ( n -- x ) [rt] box ;
: scalar-box ( info -- x true | false )
  dup ci-scalar? if ci-cidx @ known-box true else drop false then ;
\ A Nat literal (EmitC's emitNumLit): an object type's boxed when it fits
\ (the reader keeps one past max-n as digits), else made at run time; a
\ scalar type's the number itself, a UInt64 or USize past max-n included.
: lit-value ( e -- u ) dup expr-lit @ swap expr-big @ if cell-count decimal>u then ;
: num-known ( e ty -- x true | false )
  obj-type? 0= if lit-value true exit then
  dup expr-big @ if drop false else expr-lit @ known-box true then ;
\ The value of a vdecl known when it is compiled: a number that fits or a constructor
\ without fields. No code computes it and it has no slot: each use compiles it.
: known ( node -- x true | false )
  dup node-e @ dup expr-kind @ il-num = if swap node-ty @ num-known exit then nip
  dup expr-kind @ il-ctor <> if drop false exit then expr-info @ scalar-box ;
: known? ( node -- flag ) known dup if nip then ;
\ Whether a vdecl's value is what the next statement returns, or the one argument of its
\ jump: nothing after reads it, so it stays on the stack and has no slot.
: jump-of? ( node x -- flag ) swap dup node-kind @ il-jmp <> if 2drop false exit then
  node-ys @ dup items 1 = if 0 item @ = else 2drop false then ;
: next-takes? ( node xt -- flag ) >r dup node-next @ swap node-x @ r> execute ;
: passed? ( node -- flag ) dup ['] ret-of? next-takes? swap ['] jump-of? next-takes? or ;
\ A known or passed variable's entry in the map: its node, negated.
: note-slotless ( em node -- ) tuck node-x @ bound-once slot-cell swap negate swap ! ;
: note-vdecl ( em node -- em ) note-callee
  2dup tail-call? if over true swap em-tail ! then
  dup known? over passed? or if over swap note-slotless exit then
  node-x @ over swap assign ;
: note-jdecl ( em node -- em ) 2dup note-join node-xs @ over swap assign-params ;
: note-node ( em node -- em )
  count-stmt dup node-kind @ il-vdecl = if note-vdecl exit then
  dup node-kind @ il-jdecl = if note-jdecl exit then drop ;
: map ( em -- addr ) dup em-size @ cells swap em-arena @ il-allot ;
: reset ( em decl -- em )
  over em-decl ! 0 over em-size ! 0 over em-nslots ! 0 over em-frame !
  0 over em-tail ! 0 over em-cf-depth ! 0 over em-fwd ! ;
: walk-decl ( em xt -- em ) over swap over em-decl @ decl-body @ walk 2drop ;
: sized ( em decl -- em )   \ the maps made
  reset dup em-decl @ decl-xs @ params-bigger ['] note-size walk-decl
  dup map over em-slots ! dup map over em-joins ! ;
: assigned ( em xt -- )   \ xt ( em node -- em ) notes a statement
  over dup em-decl @ decl-xs @ assign-params walk-decl
  dup em-frame @ over em-maxslots @ max swap em-maxslots ! ;
: prepare ( em decl -- ) sized ['] note-node assigned ;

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
\ A variable without a slot is read as its known value; a passed one is not read again.
: slotless, ( node -- ) known 0= if why-other emit-fail then literal, ;
: var, ( em var -- )
  2dup slot-cell @ dup 0< if negate slotless, 2drop exit then drop slot frame@, ;
: var! ( em var -- ) slot frame!, ;
: arg, ( em a -- ) dup 0< if 2drop 1 literal, else var, then ;
: args, ( em array -- ) dup items 0 ?do 2dup i item @ arg, loop 2drop ;
\ A runtime word named prefix + the suffix of a scalar type (ctor-get-uint8 ..).
create ty-suffixes s" float" counted, s" uint8" counted, s" uint16" counted,
  s" uint32" counted, s" uint64" counted, s" usize" counted, 0 c, align
: ty-name ( ty -- c-addr u )
  dup ty-float32 = if drop s" float32" exit then
  dup ty-usize u> if drop why-type emit-fail then ty-suffixes swap counted-nth count ;
\ A name built in em's buffer (255 bytes; the names here are at most 16), empty first.
: em-text ( em -- buf 0 ) em-buf 0 ;
\ The runtime word named by a prefix and a scalar type's suffix (ctor-get-uint8 ..).
: ty-word ( em c-addr u ty -- c-addr' u' )
  >r rot em-text 2swap bytes-append r> ty-name bytes-append ;
: typed-rt, ( em c-addr u ty -- ) ty-word rt, ;
\ ( o -- o ) each argument stored in a new object by a runtime word ( a o i -- ).
: puts, ( em ys c-addr u -- ) 2swap dup items 0 ?do
  2dup i item @ arg, postpone over i literal, 2over rt, loop 2drop 2drop ;

\ ---- expressions ( em e ty -- ): the value on the stack
\ A constructor's tag, its count of object fields and the bytes of its scalar ones.
: ci-shape ( info -- tag n u )
  {: info :} info ci-cidx @ info ci-size @ info ci-usize @ cells info ci-ssize @ + ;
: ctor-alloc, ( info -- ) ci-shape 2dup [rt] known-ctor? if
    [rt] known-ctor swap literal, literal, s" alloc-known" rt, exit then
  rot literal, swap literal, literal, s" alloc-ctor" rt, ;
: fields, ( em ys -- ) s" ctor-put" puts, ;
: ctor, ( em e ty -- ) drop dup expr-info @ ctor-alloc, expr-ys @ fields, ;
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
\ ---- constants: a cell read; a closed term's computed at its first read
\ A constant's object value marked persistent (a scalar or unboxed one left).
: persistent ( info v -- v )
  swap info-obj @ if dup 1 and 0= if dup [rt] mark-persistent then then ;
\ (Late: a constant that Lean computes when it starts, and LeanForth at its first read when
\ the seeds have an index, ADR 0036. Odd: not read yet.)
1 constant lazy-unread  2 constant lazy-read  3 constant lazy-late
\ A closed term's value computed by its word, kept in its cell, marked persistent and
\ read from then on (lean_obj_once_cold); a THROW leaves it unread.
\ A late one's work is no part of the heartbeats of what reads it.
rt-needs heartbeats@ heartbeats!
: beats-back! ( beats -- ) [rt] heartbeats! ;
: uncounted ( info beats -- v ) drop info-thunk @ execute ;
: computed ( info -- v )
  dup info-lazy @ lazy-late <> if info-thunk @ execute exit then
  [rt] heartbeats@ ['] uncounted ['] beats-back! finally ;
: once ( info -- ) made-usable dup computed over swap persistent
  over info-cell @ ! lazy-read swap info-lazy ! ;
: lazy@ ( info -- v ) dup info-lazy @ 1 and if dup once then info-cell @ @ ;
lf-il set-current
lf-il-private set-current
\ A constant is made just before its cell is written (load.fs, init-one), so one that a
\ read still had to make was never written (Lean's order of declarations rules that out):
\ it is info-failed from then on, for later reads and bodies too.
: ?written ( info unmade -- info )
  0= if exit then  info-failed over info-kind !
  ." constant read before it is initialised: " info-name@ type cr
  decl-failed-throw throw ;
lf-il set-current
\ A constant's value, whoever asks and whenever: one that does not compile, or whose
\ initialisation has not come yet, THROWs.
: constant-value ( info -- v )
  dup info-lazy @ if lazy@ exit then
  dup info-maker @ swap made-usable swap ?written info-cell @ @ ;
lf-il-private set-current
\ A constant's read compiled: of its cell when its body is compiled, else by its record.
\ (A late one may still get an initialiser, whose value a read must not come before.)
: const, ( info -- )
  dup info-lazy @ lazy-late = if literal, postpone constant-value exit then
  dup info-lazy @ if literal, postpone lazy@ exit then
  dup info-maker @ if literal, postpone constant-value exit then
  info-cell @ literal, postpone @ ;
\ The record of a call's callee: the one its reader found, else the one of its name; a
\ name never declared has none usable.
: no-callee ( info -- info ) dup 0= if why-callee emit-fail then ;
: callee ( e -- info ) dup expr-callee @ ?dup if nip exit then
  expr-name @ cell-count info-find no-callee
  dup info-kind @ info-none = if why-callee emit-fail then ;
: failed, ( info -- ) literal, postpone failed-call ;
: unusable? ( info -- flag ) dup missing? swap info-kind @ info-failed = or ;
\ A usable record: callee refused info-none.
: call, ( info -- )
  dup info-kind @ info-failed = if failed, exit then
  dup info-xt @ swap info-imm @ if execute else compile, then ;
\ The arguments of a call, those an extern does not take (erased or void, the
\ bits of skip) left out: y compiled unless bit 0 of skip leaves it out, skip moved
\ on to the next parameter (past the mask's width it is 0: never left out).
: kept-arg, ( em skip y -- em skip' )
  over 1 and if drop else >r over r> arg, then 1 rshift ;
: kept-args, ( em ys skip -- ) swap item-bounds ?do i @ kept-arg, cell +loop 2drop ;
\ A call with as many arguments as the callee's parameters, a partial application
\ with fewer (EmitC's emitFap and emitPap); another count is a malformed body.
: ys# ( e info -- e info n m ) over expr-ys @ items over info-arity @ ;
: ys-fit ( e info -- e info ) ys# <> if why-other emit-fail then ;
: ys-fewer ( e info -- e info ) ys# < 0= if why-other emit-fail then ;
: fap, ( em e ty -- )
  drop dup callee dup missing? if failed, 2drop exit then
  ys-fit dup info-kind @ info-constant = if const, 2drop exit then
  dup >r info-skip @ swap expr-ys @ swap kept-args, r> call, ;
: closure, ( info n -- ) over info-xt @ literal, swap info-arity @ literal, literal,
  s" alloc-closure" rt, ;
: pap, ( em e ty -- )
  drop dup callee dup unusable? if failed, 2drop exit then
  dup info-kind @ info-function <> if why-callee emit-fail then
  ys-fewer over expr-ys @ items closure, expr-ys @ s" closure-put" puts, ;
\ apply-1 .. apply-16 (closureMaxArgs), apply-m with the count beyond
\ ( a1 .. an f n -- r ).
16 constant max-apply
: apply-word ( em n -- c-addr u )
  >r em-text s" apply-" bytes-append r> u>decimal bytes-append ;
: apply, ( em n -- )
  dup max-apply > if literal, drop s" apply-m" rt, exit then apply-word rt, ;
\ The arguments, then the closure (src/rt puts the function last: a1 .. an f).
: ap, ( em e ty -- ) drop 2dup expr-ys @ args, 2dup expr-x @ var, expr-ys @ items apply, ;
\ A struct or a union has no boxed form (box_t: "not implemented yet").
: boxable ( ty -- ty ) dup struct-type? if why-type emit-fail then ;
: box, ( em e ty -- ) drop 2dup expr-x @ var, expr-ty @ boxable dup boxed-own?
  if >r s" box-" r> typed-rt, else 2drop s" box" rt, then ;
: unbox, ( em e ty -- ) boxable >r 2dup expr-x @ var, drop r>
  dup boxed-own? if >r s" unbox-" r> typed-rt, else 2drop s" unbox" rt, then ;
: big-nat, ( c-addr u -- ) postpone sliteral s" cstr-to-nat" rt, ;
\ A Nat too big for a scalar (the others are known).
: num, ( em e ty -- ) drop nip expr-lit @ cell-count big-nat, ;
: str, ( em e ty -- )
  drop nip expr-lit @ cell-count 2dup utf8-count >r postpone sliteral r> literal,
  s" mk-string-unchecked" rt, ;
\ isShared is !lean_is_exclusive (EmitC), not lean_is_shared: true for a persistent
\ object, whose count is 0.
: isshared, ( em e ty -- )
  drop expr-x @ var, s" is-exclusive" rt, 1 literal, postpone xor ;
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
: leave, ( em -- ) em-frame @ frame-leave, postpone exit ;
: join-params ( em j -- xs )
  in-range cells over em-joins @ + @ dup 0= if why-other emit-fail then node-xs @ nip ;
\ A jump's join point's parameters, as many as its arguments (EmitC's emitJmp).
: jmp-xs ( em node -- xs ) tuck node-j @ join-params
  swap node-ys @ items over items <> if why-other emit-fail then ;
\ A jump whose arguments are on the stack; a ret or a jump of the one value there.
: jump, ( em node -- ) {: em node :} em em node jmp-xs params! postpone ahead
  em cf-jump node node-j @ cf-push ;
: pass, ( em node -- ) dup node-kind @ il-ret = if drop leave, else jump, then ;
\ The value just computed, left for the next statement or put into its variable's slot.
: keep, ( em node -- next ) {: em node :}
  node passed? if em node node-next @ pass, 0 exit then
  em node node-x @ var! node node-next @ ;
: vdecl, ( em node -- next ) {: em node :}
  em node tail-call? if em node tail, 0 exit then
  node known? if node node-next @ exit then
  em node node-e @ node node-ty @ expr, em node keep, ;
: jdecl, ( em node -- next ) {: em node :}
  em node node-next @ body, em node node-j @ resolve-join em node node-v @ body, 0 ;
: xv, ( em node -- em node ) 2dup node-x @ var, ;
: i, ( node -- node ) dup node-i @ literal, ;
: y, ( em node -- em node ) 2dup node-y @ arg, ;
: set, ( em node -- next ) y, xv, i, s" ctor-put" rt, nip node-next @ ;
: settag, ( em node -- next ) xv, i, s" ctor-set-tag" rt, nip node-next @ ;
: uset, ( em node -- next ) xv, i, y, s" ctor-set-usize" rt, nip node-next @ ;
: sset, ( em node -- next )
  xv, dup node-i @ cells over node-offset @ + literal, y,
  2dup s" ctor-set-" rot node-ty @ typed-rt, nip node-next @ ;
create inc-names s" inc" counted, s" inc-n" counted, s" inc-ref" counted,
  s" inc-ref-n" counted, 0 c, align
\ inc of n > 1 takes n; inc-ref and inc-ref-n skip the scalar check (c false).
: inc-rt, ( em node -- next )
  xv, dup node-i @ 1 <> dup if over node-i @ literal, then 1 and
  over node-c @ 0= 2 and or inc-names swap counted-nth count rt, nip node-next @ ;
: dec-rt, ( em node -- next )
  dup node-i @ 1 <> if why-type emit-fail then
  xv, dup node-c @ if s" dec" else s" dec-ref" then rt, nip node-next @ ;
\ inc and dec of a persistent object compile nothing (EmitC's emitBasicBlock).
: refcount, ( em node xt -- next )
  over node-persistent @ if drop nip node-next @ exit then execute ;
: inc, ( em node -- next ) ['] inc-rt, refcount, ;
: dec, ( em node -- next ) ['] dec-rt, refcount, ;
\ del is lean_del_object, which leaves a scalar alone (EmitC's emitDel).
: del, ( em node -- next ) xv, s" del-object" rt, nip node-next @ ;
\ IF compiled, the scrutinee compared with u before it; the IF's place in the shadow.
: guard, ( em u -- p ) {: em u :}
  u if u literal, postpone = else postpone 0= then postpone if em cf-if 0 cf-push
  em em-cf-depth @ 1- ;
: arm-close ( em p -- ) {: em p :} em p cf-top-k {: k :} em k cf-roll em cf-then ;
: alt, ( em alt -- ) alt-body @ body, ;
\ An alternative with more than one after it: the scrutinee stays for them.
: early-arm, ( em alt -- ) {: em alt :}
  postpone dup em alt alt-cidx @ guard, {: p :} postpone drop em alt alt, em p arm-close ;
\ The last two: a where the scrutinee, consumed, is u, else b.
: last-arms, ( em a b u -- ) {: em a b u :}
  em u guard, {: p :} em a alt, em p arm-close em b alt, ;
\ The alternatives that count: up to the first default one, which takes the rest.
: arms# ( cs -- n ) dup items 0 ?do i over swap triple alt-cidx @ 0< if
  drop i 1+ unloop exit then loop items ;
: arms, ( em cs n -- ) {: em cs n :} n 2 - 0 ?do em cs i triple early-arm, loop
  em cs n 2 - triple cs n 1- triple over alt-cidx @ last-arms, ;
\ Whether an alternative is a constructor without fields: its values are one scalar.
: alt-scalar? ( alt -- flag )
  dup alt-cidx @ 0< if drop false exit then alt-info @ ci-scalar? ;
: alt-box ( alt -- x ) alt-cidx @ known-box ;
\ Two alternatives on an object x, one of them such a scalar: x itself compared with it
\ (false, nothing compiled, when neither is).
: object-arms, ( em x a b -- flag ) {: em x a b :}
  a alt-scalar? if em x var, em a b a alt-box last-arms, true exit then
  b alt-scalar? if em x var, em b a b alt-box last-arms, true exit then false ;
: two-on-object? ( node n -- flag ) 2 = swap node-ty @ obj-type? and ;
: arms-on-object, ( em node -- flag ) {: em node :} node node-cs @ {: cs :}
  em node node-x @ cs 0 triple cs 1 triple object-arms, ;
: scrutinee, ( em node -- )
  tuck node-x @ var, node-ty @ obj-type? if s" obj-tag" rt, then ;
\ A case with n alternatives that count, two at least.
: many-arms, ( em node n -- ) {: em node n :}
  node n two-on-object? if em node arms-on-object, if exit then then
  em node scrutinee, em node node-cs @ n arms, ;
: case, ( em node -- next ) {: em node :} node node-cs @ arms# {: n :}
  n 0= if s" internal-panic-unreachable" rt, 0 exit then
  n 1 = if em node node-cs @ 0 triple alt, else em node n many-arms, then 0 ;
: ret, ( em node -- next ) y, drop leave, 0 ;
: jmp, ( em node -- next ) 2dup node-ys @ args, jump, 0 ;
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
\ The void parameters at the end of a function's (the IO world of an IO action):
\ whether parameter k from the end (0 the last) is one, and how many there are.
: void-param? ( xs i -- flag ) triple param-ty @ ty-void = ;
: void-from-end? ( xs k -- flag )
  over items swap - dup 0> if 1- void-param? else 2drop false then ;
: trailing-voids ( decl -- n ) decl-xs @ 0 begin 2dup void-from-end? while 1+ repeat nip ;
: void-count ( decl -- n ) decl-xs @ 0 over items 0 ?do over i void-param? - loop nip ;
\ The trailing voids an export's C call leaves out, or -1 when a void parameter comes
\ before another one: Lean's C call leaves out every void parameter, export-xt (load.fs)
\ gives back trailing ones only, so such a function is never bound (review tr-s1 L4).
: export-voids ( decl -- n ) dup trailing-voids tuck swap void-count <> if drop -1 then ;
\ A constant, and any declaration of a run's program (program.fs: two environments may
\ hold different code under one name), compiles to a nameless word.
: nameless? ( em -- flag )
  dup em-decl @ decl-xs @ items 0= swap em-info @ info-decl @ 0<> or ;
\ Start the image's word of a function, of its name; its record has the word at once, for
\ the calls in its own body.
: named-word ( info -- ) \ : leaves its colon-sys above info
  dup >r info-name@ lean-code ['] : named-in
  info-function r@ info-kind ! latestxt r> info-xt ! ;
: start-word ( em -- )
  dup nameless? if drop :noname exit then
  em-info @ named-word ;
: body-word, ( em -- ) {: em :} em em-decl @ {: decl :}
  decl decl-xs @ items em em-frame @ frame-enter,
  em em-tail @ if postpone begin em cf-dest 0 cf-push then em decl decl-body @ body,
  em em-tail @ if postpone again then postpone ; ;
\ A constant's record: its cell (made once) and the word that computes it.
: constant-done ( xt info -- )
  dup cell-ready info-constant over info-kind ! info-thunk ! ;
\ A finished nameless word in its record.
: nameless-done ( xt em -- )
  dup em-info @ swap em-decl @ decl-xs @ items if info-xt ! else constant-done then ;
\ The deferred word that calls compiled before used, set to the finished function.
: forward-done ( em -- )
  dup em-info @ info-xt @ swap em-fwd @ ?dup if stub-set else drop then ;
: compile-threaded ( em decl -- )
  over swap prepare {: em :} em dup em-info @ fwd-note
  em start-word em body-word, em nameless? if em nameless-done then em forward-done
  1 em em-bodies +! ;
\ Deferred for machine code (native/compile.fs), which falls back to this and counts it.
lf-il set-current
1 cells context-record: bodies-refused
lf-il-private set-current
defer compile-decl ( em decl -- )   ' compile-threaded is compile-decl
\ An extern: the runtime word of its C name (of its own name when it has none).
\ The parameters its call leaves out, erased or void (EmitC's emitFap), as a
\ mask; one past the mask's width refuses the extern (none in 4.35.0's seeds).
: dropped? ( ty -- flag ) dup ty-erased = swap ty-void = or ;
: skip-bit ( mask i -- mask' ) dup cell-bits < 0= if why-type emit-fail then ty-bit or ;
: erased-mask ( decl -- mask )
  0 swap decl-xs @ dup items 0 ?do dup i triple param-ty @ dropped? if
    swap i skip-bit swap then loop drop ;
: extern-name ( decl -- c-addr u )
  dup decl-cname @ ?dup if nip else decl-name @ then cell-count ;
\ The runtime word of an extern's C name (a name over 255 bytes is refused).
: extern-rt ( em decl -- xt imm? )
  extern-name rot em-buf rt-name 0= if why-type emit-fail then 2dup rt-need rt-xt ;
: extern-done ( em decl -- )
  over em-info @ >r dup erased-mask r@ info-skip !
  extern-rt r@ info-imm ! r@ info-xt ! info-extern r> info-kind ! ;
\ (A full dictionary is no room too: THROW -8.)
: why-of ( code -- why ) dup -8 = if drop why-room exit then
  emit-throw-base over - dup 1 /whys within if nip exit then drop
  seed-throw-base swap - outcome-full = if why-room else why-other then ;
\ After a THROW in the middle of a word: back to interpreting, the reason kept.
: abandon ( em code -- ) {: em code :}
  postpone [ [defined] clear-litstack [if] clear-litstack [then]
  code why-of dup em em-why ! cells em em-failed + 1 swap +!
  info-failed em em-info @ info-kind ! ;
\ Each runtime word named by a prefix and a type of mask (typed-rt,'s names).
: typed-need ( em c-addr u mask -- ) {: em a u mask :}
  ty-float32 1+ 0 do mask i ty-bit and if em a u i ty-word rt-need then loop ;
ty-float ty-bit ty-u8 ty-bit or ty-u16 ty-bit or ty-u32 ty-bit or ty-u64 ty-bit or
ty-float32 ty-bit or constant field-types
: apply-need ( em -- ) max-apply 1+ 1 do dup i apply-word rt-need loop drop ;
\ Every runtime word the emitter compiles made ready (its not-yet word when missing).
: rt-need-all ( em -- )
  rt-used begin dup c@ while dup count rt-need counted-next repeat drop
  dup s" ctor-get-" field-types typed-need  dup s" ctor-set-" field-types typed-need
  dup s" box-" own-boxes typed-need  dup s" unbox-" own-boxes typed-need apply-need ;
lf-il set-current
: emit-new ( arena -- em outcome )
  /emit allocate if 2drop 0 outcome-full exit then dup /emit erase tuck em-arena !
  cf-room 2* cells allocate if drop free drop 0 outcome-full exit then over em-cf !
  dup rt-need-all outcome-ok ;
: emit-free ( em -- ) dup em-cf @ free drop free drop ;
: emit-forward ( em c-addr u n -- )
  lean-code-sealed? if outcome-invalid seed-fail then
  >r info-make r@ over info-arity ! nip dup info-kind @ info-none <> if r> 2drop exit then
  ['] undeclared over info-maker !
  r> if function-stub else info-constant swap info-kind ! then ;
: lazy-mark ( info -- ) lazy-unread swap info-lazy ! ;
: late-mark ( info -- ) lazy-late swap info-lazy ! ;
\ One with an initialiser: computed by that, when the modules are initialised.
: late-unmark ( info -- ) dup info-lazy @ lazy-late = if 0 swap info-lazy ! else drop then ;
lf-il-private set-current
\ A declaration's arity, its trailing voids and whether it gives an object, in its record.
: decl-info ( decl info -- ) over export-voids over info-voids !
  over decl-xs @ items over info-arity ! swap decl-ty @ obj-type? swap info-obj ! ;
\ The name declared before (Lean's environment holds each name once: a second
\ F or E record of it, as when a module is loaded twice, is a malformed seed).
: declared-before? ( decl -- flag )
  decl-name @ cell-count info-make info-declared dup @ swap true swap ! ;
\ Compile a declaration by xt ( em decl -- ): ok, or unsupported with the reason kept.
: decl-try ( em decl xt -- outcome )
  >r 2dup r> catch ?dup if nip nip nip abandon outcome-unsupported exit then
  2drop outcome-ok ;
: compile-unplaced ( em decl -- ) ['] compile-decl without-positions ;
: decl-xt ( decl -- xt )
  decl-kind @ il-extern = if ['] extern-done else ['] compile-unplaced then ;
lf-il set-current
\ The arena its maps are in, which the caller empties and reads each declaration into.
: emit-arena ( em -- arena ) em-arena @ ;
\ A seed's F declaration declared, its body to compile at its first use: its record, or 0
\ for a name declared before.
: emit-later ( decl -- info | 0 ) dup declared-before? if drop 0 exit then
  dup decl-name @ cell-count info-make 2dup decl-info
  swap decl-xs @ items if info-function else info-constant then over info-kind ! ;
\ Compile a declaration into the record info: ok, or unsupported with the reason kept.
: emit-code ( em decl info -- outcome ) {: em decl info :}
  info em em-info ! 0 em em-fwd ! decl info decl-info em decl dup decl-xt decl-try ;
: emit-decl ( em decl -- outcome )
  lean-code-sealed? if 2drop outcome-invalid exit then
  dup declared-before? if 2drop outcome-invalid exit then
  dup decl-name @ cell-count info-make 0 over info-maker ! emit-code ;
: emit-why ( em -- why ) em-why @ ;
\ A reason in words.
create why-names s" a call of a name with no usable declaration" counted,
  s" a form without runtime words" counted, s" no room" counted,
  s" a malformed body" counted, 0 c, align
: why-text ( why -- c-addr u ) 1- why-names swap counted-nth count ;
: emit-count ( em why -- n ) cells swap em-failed + @ ;
: emit-stats ( em -- bodies statements slots cf )
  >r r@ em-bodies @ r@ em-stmts @ r@ em-maxslots @ r> em-maxcf @ ;
module-close
base !   \ the BASE this file was loaded with
