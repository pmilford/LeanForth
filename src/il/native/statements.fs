\ The machine code of a function's statements: one word for each kind (il.fs), as emit.fs
\ has one for each, which is the reference for what they do. Untrusted; loaded where
\ native-host? is true.
\
\ statements, ( node -- ) makes the code from this node to where the path ends. Each word
\ is ( node -- next ), next the node that follows or 0. How paths meet:
\ - a join point's parameters are written to their homes by each jump, and everything is at
\   home before the body with the jumps begins; so at the join point nothing is in a
\   register;
\ - the arms of a case each begin with the registers' state at the case;
\ - a call of the function itself in tail position writes the parameters' homes and goes to
\   lw-loop, where nothing is in a register. When an argument is another parameter, all go
\   by cells below the frame first.
\
\ State: in lw (places.fs).

base @ decimal
require ./words.fs

lf-native order+  lf-il-private order+  lf-native order+  lf-il-native module-open
defer statements, ( node -- )

\ ---- A call of itself in tail position.
: own-params ( -- xs ) lw lw-em @ em-decl @ decl-xs @ ;
: param-var ( xs i -- var ) triple param-x @ ;
: a-param? ( a xs -- flag )
  dup items 0 ?do 2dup i param-var = if 2drop true unloop exit then loop 2drop false ;
: param-moves? ( ys xs -- flag )   \ whether an argument is another place's parameter
  {: ys xs :}  ys items 0 ?do
    ys i item @ dup xs i param-var <> swap xs a-param? and if true unloop exit then
  loop false ;
: stays ( var -- ) dup held-in if stored then used ;
: param-home ( i -- disp ) own-params swap param-var home ;
: spare-cell ( i -- disp ) cells negate ;
: new-param ( a i spare? -- )
  {: a i spare? :}  own-params i param-var a = if a stays exit then
  a  i spare? if spare-cell else param-home then  r13 arg-stored ;
: from-spare, ( ys i -- )
  dup >r item @ own-params r@ param-var = if r> drop exit then
  r@ spare-cell r13 rax ld,  rax r> param-home r13 st, ;
: new-params ( ys -- )
  dup own-params param-moves? {: ys spare? :}
  ys items 0 ?do ys i item @ i spare? new-param loop
  spare? if ys items 0 ?do ys i from-spare, loop then ;
: again, ( node -- ) node-e @ expr-ys @ new-params  lw lw-loop @ jump, ;

\ ---- Variables and join points.
: variable, ( node -- next )
  lw lw-em @ over tail-call? if again, 0 exit then
  dup known? 0= if
    dup node-e @ over node-ty @ 2 pick node-x @ value, then node-next @ ;
: jumps-to ( j -- a-addr ) cells lw lw-jumps @ + ;
: jump-noted ( at j -- )
  2 cells lw-arena il-allot {: at j jump :}
  j jumps-to @ at jump 2!  jump j jumps-to ! ;
: ends-here? ( at -- flag ) 4 + code-here = ;
: last-dropped ( j -- )   \ a jump that would go to the next instruction
  jumps-to dup @ 2@ ends-here? if swap !  -5 code-allot else 2drop then ;
: joined ( j -- )
  dup jumps-to @ if dup last-dropped then
  jumps-to @ begin ?dup while 2@ lands repeat ;
: join-point, ( node -- next )
  flushed  dup node-next @ statements,
  dup node-j @ joined  all-forgotten  node-v @ ;
: param-given ( a param -- )
  dup live? if home r13 arg-stored else drop dup 0< if drop else used then then ;
: jump-out, ( node -- next )
  lw lw-em @ over jmp-xs over node-ys @ {: node xs ys :}
  ys items 0 ?do ys i item @ xs i param-var param-given loop
  jump-later, node node-j @ jump-noted  0 ;

\ ---- Objects changed in place, and counted.
: set-field, ( node -- next )
  dup node-y @ over node-i @ field-at 2 pick node-x @ use arg-stored  node-next @ ;
: set-tag, ( node -- next )
  dup node-x @ use  over node-i @ rax lit,  rax tag-at rot st8,  node-next @ ;
: set-scalar, ( node -- next )
  dup node-x @ use over node-y @ use {: node to from :}
  from  node node-i @ field-at node node-offset @ +  to
  node node-ty @ stores xt-table@ execute  node node-next @ ;
: count-up, ( node -- next )
  dup node-x @ over node-persistent @ if used else
    use over node-c @ 0<> 2 pick node-i @ up, then node-next @ ;
: count-down, ( node -- next )
  dup node-x @ over node-persistent @ if used else
    over node-i @ 1 <> if why-type emit-fail then
    use over node-c @ 0<> down, then node-next @ ;
: deleted, ( node -- next )
  dup node-x @ rax var-to  delete-code call,  node-next @ ;

\ ---- Cases. (A jump past an arm comes from before it: the state of then is put back.)
: arm, ( alt -- ) alt-body @ statements, ;
: arms, ( cs n reg -- )   \ reg has the alternative's number
  places-kept {: cs n reg state :}
  n 1- 0 ?do
    cs i triple dup alt-cidx @ reg cmp#,  cc-<> jump-if-later,
    swap arm,  lands  state places-back loop
  cs n 1- triple arm, ;
: either-arm, ( reg a b -- )   \ a's when reg is a's box, else b's
  places-kept {: reg a b state :}
  a alt-box reg cmp#,  cc-<> jump-if-later,
  a arm,  lands  state places-back  b arm, ;
: arms-by-box, ( cs reg -- flag )   \ false: neither is one scalar
  over 0 triple 2 pick 1 triple {: reg a b :} drop
  a alt-scalar? if reg a b either-arm, true exit then
  b alt-scalar? if reg b a either-arm, true exit then  false ;
: number-in-rax, ( reg ty -- )   \ obj-tag
  swap {: reg :}  ty-obj = if tag-at reg rax ld8, exit then
  reg bit0-tested,  cc-= jump-if-soon,  reg rax mov,  1 rax shr#,  jump-soon,
  swap lands-soon  tag-at reg rax ld8,  lands-soon ;
: many-arms, ( node n -- )
  over node-x @ use {: node n reg :}
  node n two-on-object? if node node-cs @ reg arms-by-box, if exit then then
  node node-ty @ obj-type? if reg node node-ty @ number-in-rax,  rax to reg then
  node node-cs @ n reg arms, ;
: never, ( -- ) args-begun s" internal-panic-unreachable" runtime called-with, ;
: one-arm, ( node -- ) dup node-x @ used  node-cs @ 0 triple arm, ;
: case, ( node -- next )
  dup node-cs @ arms# {: node n :}
  n 0= if never, else n 1 = if node one-arm, else node n many-arms, then then  0 ;

\ ---- The ends, and the table.
: returned, ( node -- 0 ) node-y @ r8 arg-to  lw lw-frame @ r13-moved, ret,  0 ;
: unreachable, ( node -- 0 ) drop never, 0 ;
: bad-statement ( node -- next ) why-other emit-fail ;
13 ' bad-statement xt-table: statement-kinds
' variable, il-vdecl statement-kinds xt-table!
' join-point, il-jdecl statement-kinds xt-table!
' set-field, il-set statement-kinds xt-table!     ' set-tag, il-settag statement-kinds xt-table!
' set-field, il-uset statement-kinds xt-table!    ' set-scalar, il-sset statement-kinds xt-table!
' count-up, il-inc statement-kinds xt-table!      ' count-down, il-dec statement-kinds xt-table!
' deleted, il-del statement-kinds xt-table!       ' case, il-case statement-kinds xt-table!
' returned, il-ret statement-kinds xt-table!      ' jump-out, il-jmp statement-kinds xt-table!
' unreachable, il-unreachable statement-kinds xt-table!
: statement, ( node -- next )
  unpin-all args-begun  dup node-kind @ statement-kinds xt-table@ execute ;
:noname ( node -- ) begin ?dup while statement, repeat ; is statements,
module-close order- order- order-
base !
