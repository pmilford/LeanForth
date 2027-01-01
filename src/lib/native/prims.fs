\ The table of primitives: what machine code each makes. A general tool with no Lean
\ knowledge; untrusted. Loaded only where native-host? is true (noted.fs).
\
\ A word after prim: runs when that primitive is translated. It takes the primitive's
\ items off regs.fs's stack and puts the results on. Comparisons look one step ahead:
\ before 0=, 0<> or ?branch no flag is made. engine: names primitives that run in the
\ engine, by a call, as any word that is not translated: those that only take and give
\ items of the data stack. refused: names those that make their word stay threaded, as
\ they use the floating-point stack or move a stack pointer. Such a word is still read
\ to its end: it may also use its caller's return address, which its callers must know.
\ A primitive in none of the lists ends the reading at once.
\
\ call-word ( xt -- ) lays down a call whose target is set later (translate.fs): the
\ list calls holds its place and the xt. op-number is the step being translated.
\ State: the list of calls, op-number. Single-threaded.

base @ decimal
require ./labels.fs

lf-native module-open
variable op-number
create calls /slab allot   2 cells 2000000 calls slab-init ok-or-full   \ place, xt
: call-word ( xt -- )
  canonical  call-later, swap calls slab-2push ok-or-full  after-call ;
: call-code ( addr -- ) canonical  call,  after-call ;
: engine-run ( prim -- xt )
  >r :noname r> postpone literal postpone call-word postpone ; ;
: engine: ( "name1 .. namen" -- )
  begin parse-name dup while
    primitive dup engine-run  align over swap 0 op, swap op-entered
  repeat 2drop ;

\ ---- The step after this one, when they can be joined: no jump comes to it.
: joined-prim ( n -- prim | 0 )
  op-number @ + dup steps slab-count < 0= if drop 0 exit then
  dup label? if drop 0 else step step-op @ op-prim @ then ;
: next-prim ( -- prim | 0 ) 1 joined-prim ;
: step-used ( -- ) 1 op-number +! ;
: its-target ( -- i ) op-number @ step step-operand @ ;

\ ---- Conditions: cc holds, by the flags.
: turned ( cc -- cc' true | cc false )   \ by a 0= or 0<> that follows
  next-prim dup ['] 0= = if drop step-used 1 xor true exit then
  ['] 0<> = if step-used true else false then ;
: condition ( cc -- )
  begin turned 0= until
  next-prim ['] ?branch = if step-used 1 xor its-target goes-if exit then
  new-reg tuck flag, >reg ;
: condition-next? ( -- flag )
  next-prim dup ['] 0= =  over ['] 0<> = or  swap ['] ?branch = or ;
: compared-number ( n reg -- )
  over if tuck cmp#, else nip dup tested then let-go ;
: compare-items ( cc -- )
  item> 2dup number? if nip clean> compared-number condition exit then
  cleaned clean> 2dup cmp, let-go let-go condition ;
: compare-0 ( cc -- ) clean> dup tested let-go condition ;
prim: = ( -- ) cc-= compare-items ;     prim: <> ( -- ) cc-<> compare-items ;
prim: < ( -- ) cc-< compare-items ;     prim: > ( -- ) cc-> compare-items ;
prim: <= ( -- ) cc-<= compare-items ;   prim: >= ( -- ) cc->= compare-items ;
prim: u< ( -- ) cc-u< compare-items ;   prim: u> ( -- ) cc-u> compare-items ;
prim: u<= ( -- ) cc-u<= compare-items ; prim: u>= ( -- ) cc-u>= compare-items ;
prim: 0= ( -- ) cc-= compare-0 ;        prim: 0<> ( -- ) cc-<> compare-0 ;
prim: 0< ( -- ) cc-0< compare-0 ;       prim: 0>= ( -- ) cc-0>= compare-0 ;
prim: 0> ( -- ) cc-> compare-0 ;        prim: 0<= ( -- ) cc-<= compare-0 ;
prim: within ( -- )   \ u-low below high-low, unsigned
  clean> clean> clean> owned {: high low u :}
  high owned to high  low high sub,  low u sub,  high u cmp,
  low let-go high let-go u let-go  cc-u< condition ;

\ ---- The data stack.
prim: dup ( -- ) 0 th-item copied ;      prim: over ( -- ) 1 th-item copied ;
prim: third ( -- ) 2 th-item copied ;    prim: fourth ( -- ) 3 th-item copied ;
prim: drop ( -- ) dropped ;              prim: 2drop ( -- ) dropped dropped ;
prim: swap ( -- ) item> item> 2swap >item >item ;
prim: nip ( -- ) item> dropped >item ;
prim: 2nip ( -- ) item> item> dropped dropped >item >item ;
prim: tuck ( -- ) item> item> 2over copied >item >item ;
prim: 2dup ( -- ) 1 th-item copied  1 th-item copied ;
prim: 2over ( -- ) 3 th-item copied  3 th-item copied ;
: three-items ( -- c-reg c-disp b-reg b-disp a-reg a-disp ) item> item> item> ;
prim: rot ( -- ) three-items 2swap >item 2swap >item >item ;
prim: -rot ( -- ) three-items 2rot >item >item >item ;
prim: 2swap ( -- ) item> three-items 2rot >item 2rot >item >item >item ;

\ ---- Numbers. A sum goes into the offset as far as it can.
: sum-reg ( a b -- reg )   \ of two registers
  {: a b :}
  a alone? if b a add,  b let-go a exit then
  b alone? if a b add,  a let-go b exit then
  new-reg a b 2 pick lea+,  a let-go b let-go ;
: sum ( reg1 disp1 reg2 disp2 -- reg disp )
  rot + >r  dup 0< if drop else over 0< if nip else sum-reg then then r> ;
prim: + ( -- ) item> item> sum >item ;
: less-reg ( reg disp b -- reg' disp' )   \ less a register, which is let go
  >r  over 0< if cleaned 0 then  swap owned r@ over sub,  r> let-go swap ;
: difference ( a a-disp b b-disp -- reg disp )
  >r dup 0< if drop else less-reg then r> - ;
prim: - ( -- ) item> item> 2swap difference >item ;
prim: 1+ ( -- ) item> 1+ >item ;         prim: 1- ( -- ) item> 1- >item ;
prim: char+ ( -- ) item> 1+ >item ;      prim: cell+ ( -- ) item> cell+ >item ;
prim1: lit ( n -- ) >number ;
prim1: lit+ ( n -- ) >r item> r> + >item ;
prim: bounds ( -- )
  item> item> {: n n-disp a a-disp :}
  a held  a a-disp n n-disp sum >item  a a-disp >item ;
prim: /string ( -- ) item> item> item> {: n n-disp u u-disp a a-disp :}
  n held  a a-disp n n-disp sum >item  u u-disp n n-disp difference >item ;
: shifted ( n -- )
  item> {: n reg disp :}  reg 0< 0= if reg owned to reg  n reg shl#, then
  reg disp n lshift >item ;
prim: cells ( -- ) 3 shifted ;           prim: 2* ( -- ) 1 shifted ;
prim: sfloats ( -- ) 2 shifted ;
prim: 2/ ( -- ) own> 1 over sar#, >reg ;
prim: invert ( -- ) own> dup not, >reg ;
prim: negate ( -- ) own> dup neg, >reg ;
prim: aligned ( -- ) own> 7 over add#, -8 over and#, >reg ;
\ An operation on registers, and its form for a number.
: by-number ( xt# n -- ) own> {: xt# n a :}  n a xt# execute  a >reg ;
: both ( xt xt# -- )
  item> 2dup number? if nip rot drop by-number exit then
  cleaned own> {: xt xt# b a :}  b a xt execute  b let-go a >reg ;
prim: or ( -- ) ['] or, ['] or#, both ;  prim: xor ( -- ) ['] xor, ['] xor#, both ;
: anded-only ( -- )   \ for a condition: the flags are enough
  item> 2dup number? if nip clean> tuck test#, else
    cleaned clean> 2dup test, swap let-go then
  let-go cc-<> condition ;
prim: and ( -- )
  condition-next? if anded-only else ['] and, ['] and#, both then ;
prim: * ( -- )
  item> 2dup number? if nip clean> new-reg {: n a new :} a n new imul#,  a let-go new >reg
  else cleaned own> {: b a :} b a imul,  b let-go a >reg then ;
: shift-by ( xt-cl xt# -- )
  item> over 0< if nip 63 and own> {: xt xt# n a :} n if n a xt# execute then a >reg
  else cleaned own> {: xt xt# n a :} n rcx mov,  a xt execute  n let-go a >reg then ;
prim: lshift ( -- ) ['] shl-cl, ['] shl#, shift-by ;
prim: rshift ( -- ) ['] shr-cl, ['] shr#, shift-by ;
prim: arshift ( -- ) ['] sar-cl, ['] sar#, shift-by ;
: chosen ( cc -- )   \ the upper item instead of the lower when lower cc upper is false
  clean> own> {: cc b a :}  b a cmp,  b a cc 1 xor cmov,  b let-go a >reg ;
prim: max ( -- ) cc->= chosen ;          prim: min ( -- ) cc-<= chosen ;
prim: umax ( -- ) cc-u>= chosen ;        prim: umin ( -- ) cc-u<= chosen ;

\ ---- Memory.
: address> ( -- reg disp ) item> over 0< if cleaned 0 then ;
: loaded ( xt -- )   \ xt: ld, or one of its kind
  address> new-reg {: xt a disp new :}  disp a new xt execute  a let-go new >reg ;
: stored ( xt -- )
  address> clean> {: xt a disp x :}  x disp a xt execute  a let-go x let-go ;
prim: @ ( -- ) ['] ld, loaded ;          prim: l@ ( -- ) ['] ld32, loaded ;
prim: c@ ( -- ) ['] ld8, loaded ;        prim: w@ ( -- ) ['] ld16, loaded ;
prim: l! ( -- ) ['] st32, stored ;       prim: c! ( -- ) ['] st8, stored ;
prim: w! ( -- ) ['] st16, stored ;       prim: +! ( -- ) ['] add-to, stored ;
prim: ! ( -- )
  1 th-item number? 0= if ['] st, stored exit then
  address> item> nip {: a disp n :}  n disp a st#,  a let-go ;
prim: 2@ ( -- )
  address> new-reg new-reg {: a disp x1 x2 :}
  disp cell+ a x1 ld,  disp a x2 ld,  a let-go  x1 >reg x2 >reg ;
prim: 2! ( -- )
  address> clean> clean> {: a disp x2 x1 :}
  x2 disp a st,  x1 disp cell+ a st,  a let-go x1 let-go x2 let-go ;
prim: count ( -- )
  address> new-reg {: a disp n :}  disp a n ld8,  a disp 1+ >item  n >reg ;

\ ---- The user area.
: user-reg ( -- reg )   \ held
  user 0 known-in if dup held exit then
  new-reg dup user-area,  dup user 0 now-known ;
prim: up@ ( -- ) user-reg >reg ;
prim2: u#+ ( addr -- )
  user-reg new-reg {: addr area new :}  addr @ area new ld,  area let-go
  new addr cell+ @ >item ;
prim2: u#exec ( addr -- )
  canonical  rax user-area,  dup @ rax rax ld,  -8 rax rax ld,
  cell+ @ cells rax rax ld,  execute-code call-code ;

\ ---- An execution token is run through rax.
: run-rax ( -- ) canonical execute-code call-code ;
prim: execute ( -- ) clean> dup rax mov, let-go run-rax ;
prim: perform ( -- ) address> over dup >r rax ld, drop r> let-go run-rax ;

\ ---- The return stack and counted loops.
: dropped-return ( -- ) 1 returns-dropped ;
prim: >r ( -- ) clean> >returns ;        prim: r> ( -- ) 0 th-return dropped-return ;
prim: i ( -- ) 0 th-return ;             prim: j ( -- ) 2 th-return ;
prim: rdrop ( -- ) dropped-return ;      prim: unloop ( -- ) 2 returns-dropped ;
prim: 2rdrop ( -- ) 2 returns-dropped ;
prim: 2>r ( -- ) clean> clean> >returns >returns ;
prim: 2r> ( -- ) 1 th-return 0 th-return 2 returns-dropped ;
prim: 2r@ ( -- ) 1 th-return 0 th-return ;
prim: (do) ( -- ) clean> clean> >returns >returns ;
prim1: (?do) ( i -- )
  clean> clean> {: to from limit :}  from held limit held
  limit >returns from >returns  limit from cmp,  limit let-go from let-go
  cc-= to goes-if ;   jumps (?do)
\ The loop's own two cells, and its index in rax, which is about to change.
: index-loaded ( -- ) 1 below-own?  0 return-key forget-one  0 rsp rax ld, ;
: index-stored ( -- ) rax 0 rsp st, ;
prim1: (loop) ( i -- )
  index-loaded  1 rax add#,  index-stored  cell rsp rax cmp-with,  cc-<> swap goes-if ;
jumps (loop)
\ The loop ends where index - limit changes its sign, unless the step's own sign says
\ that it cannot have: Gforth's rule.
prim1: (+loop) ( i -- )
  clean> {: to n :}  index-loaded  rax rdx mov,  n rax add,  index-stored
  cell rsp rcx ld,  rcx rdx sub,  n rax mov,  rdx rax add,  rdx rax xor,
  n rcx mov,  rdx rcx xor,  rcx rax test,  n let-go  cc-0>= to goes-if ;   jumps (+loop)
prim1: (/loop) ( i -- )
  clean> {: to n :}  index-loaded  n rax add,  index-stored
  cell rsp rcx ld,  rcx rax sub,
  n rax cmp,  n let-go  cc-u>= to goes-if ;   jumps (/loop)

\ ---- Locals.
: locals+ ( n -- ) nw w-locals +! ;
prim: >l ( -- ) -1 cells locals+ 0 local! ;
prim: lp+ ( -- ) 1 cells locals+ ;       prim: lp+2 ( -- ) 2 cells locals+ ;
prim: lp- ( -- ) -1 cells locals+ ;
: locals-moved ( reg disp -- )
  over 0< if nip locals+ exit then
  cleaned  locals-settled  dup rbp add,  let-go forget-all ;
prim: lp+! ( -- ) item> locals-moved ;
: local-address ( n -- ) nw w-locals @ + rbp new-reg dup >r lea, r> >reg ;
prim: lp@ ( -- ) 0 local-address ;
prim: @local0 ( -- ) 0 local@ ;          prim: !local0 ( -- ) 0 local! ;
prim: @local1 ( -- ) 1 cells local@ ;    prim: !local1 ( -- ) 1 cells local! ;
prim: @local2 ( -- ) 2 cells local@ ;    prim: !local2 ( -- ) 2 cells local! ;
prim: @local3 ( -- ) 3 cells local@ ;    prim: !local3 ( -- ) 3 cells local! ;
prim: @local4 ( -- ) 4 cells local@ ;    prim: !local4 ( -- ) 4 cells local! ;
prim: @local5 ( -- ) 5 cells local@ ;    prim: !local5 ( -- ) 5 cells local! ;
prim: @local6 ( -- ) 6 cells local@ ;    prim: !local6 ( -- ) 6 cells local! ;
prim: @local7 ( -- ) 7 cells local@ ;    prim: !local7 ( -- ) 7 cells local! ;
: offset> ( -- n ) item> swap 0< 0= if unknown then ;
prim: lp+n ( -- ) offset> local-address ;
prim: @localn ( -- ) offset> local@ ;    prim: !localn ( -- ) offset> local! ;
\ Whether a step takes a local's address: then its locals stay in memory.
: takes-address? ( step -- flag )
  step-op @ op-prim @ dup ['] lp@ = swap ['] lp+n = or ;

\ ---- Jumps.
prim1: branch ( i -- ) goes ;            jumps branch
prim1: ?branch ( i -- ) clean> dup tested let-go cc-= swap goes-if ;   jumps ?branch
\ ?dup: the item stays only on the way where it is not 0.
: ?dup-if ( -- )   \ kept in rax over the jump
  step-used  clean> dup rax mov, let-go  rax tested
  cc-= its-target goes-if  new-reg rax over mov, >reg ;
: ?dup-0=-if ( -- )
  step-used step-used  clean> dup tested >reg  cc-<> its-target goes-if  dropped ;
: ?dup-joined ( -- )
  next-prim dup ['] ?branch = if drop ?dup-if exit then
  ['] 0= =  2 joined-prim ['] ?branch = and if ?dup-0=-if else unknown then ;
prim: ?dup ( -- ) ?dup-joined ;

\ ---- Calls and returns; a spliced body has its own part of the return stack.
create floors /slab allot   1 cells 16 floors slab-init ok-or-full
: own-part-left? ( -- flag ) nw w-returns @ nw w-floor @ <> ;
: balanced ( -- ) own-part-left? if native-caller throw then ;
: floor-raised ( -- )
  nw w-floor @ floors slab-push ok-or-full  nw w-returns @ nw w-floor ! ;
: floor-lowered ( -- ) floors slab-pop nw w-floor ! ;
: return-code ( -- ) canonical balanced ret, true nw w-dead ! ;
: spliced-here? ( -- flag ) floors slab-count 0<> ;
' floor-raised is entered
:noname ( -- ) spliced-here? if balanced floor-lowered else return-code then ; is left
:noname ( i -- ) spliced-here? if balanced goes else drop return-code then ; is returned
' call-word is called
prim: noop ( -- ) ;


\ ---- What runs in the engine.
engine: /f /f-stage2m /modf modf modf-stage2m /modf-stage2m
engine: um* um/mod sm/rem m* m+ d+ d- d= d< du< abs pick move compare fill scan toupper
engine: open-file close-file create-file read-file write-file flush-file file-size
engine: file-status file-position reposition-file resize-file delete-file rename-file
engine: open-dir close-dir utime ntime cputime getenv strerror stdout stderr
engine: d0= 2rot
engine: d2/ pagesize =mkdir get-dir open-pipe close-pipe (bye)

\ ---- What makes a word stay threaded.
: refuse ( -- ) true nw w-refused ! ;
: refuse1 ( x -- ) drop refuse ;
: refused: ( xt n "name1 .. namen" -- )
  {: run n :}  begin parse-name dup while
    primitive  align dup run n op, swap op-entered  repeat 2drop ;
' refuse1 1 refused: flit
' refuse 0 refused: f@ f! sf@ sf! df@ df! f+ f- f* f/ f** f= f< f<= f0= f0< fdup fdrop
' refuse 0 refused: fover fswap frot fnegate fabs floor fsqrt fln flog fexp f>d d>f s>f
' refuse 0 refused: f>s fsin fcos ftan fasin facos fatan fatan2 fsinh fcosh ftanh fasinh
' refuse 0 refused: facosh fatanh sp@ fp@
\ (Of these two body.fs makes steps of its own.)
' refuse 0 refused: ;s
' refuse1 1 refused: call
module-close
base !
