\ Calls from the machine code of Lean's functions, and the counting of references.
\ Untrusted; loaded where native-host? is true.
\
\ A call takes three steps: the arguments are gathered in a list (arg+, number+), then
\ called, ( x xt -- ) stores every live variable at home, puts them on the data stack, the
\ last in r8, calls, and notes that the result, in r8, is variable x. A gathered argument
\ counts as used only when it is put in place, so one that dies in this call is not
\ stored first. args-begun ( -- ) empties the list.
\
\ A Lean function is called through its entry's cell. The address of any other word may
\ still have to be made (a way into the engine), which cannot be done inside a function,
\ so the place of the call is kept and calls-directed fills it in after the function.
\
\ up, ( reg maybe? n -- ) and down, ( reg maybe? -- ) count an object's references, as
\ object.fs's inc-n and dec do; maybe? true: the register may hold a scalar. A count of 0
\ is a persistent object's and stays. They change rax, down, rcx and rdx too.
\
\ State: the two lists, in the function's record (places.fs).

base @ decimal
require ./places.fs

lf-il order+  lf-il-private order+  lf-native order+  lf-il-native module-open
: args-begun ( -- ) 0 lw lw-args# ! ;
: args# ( -- n ) lw lw-args# @ ;
: arg-at ( i -- a-addr ) 2* cells lw lw-args @ + ;
: gathered ( value number? -- )
  args# lw lw-args-most @ < 0= if why-other emit-fail then
  args# arg-at 2!  1 lw lw-args# +! ;
: number+ ( n -- ) true gathered ;
: arg+ ( a -- ) arg-number gathered ;
: nth-arg ( i -- value number? ) arg-at 2@ ;
: runtime ( c-addr u -- xt )   \ a runtime word of that name
  rt-xt if why-type emit-fail then ;

\ ---- The arguments in place.
: uses-moved ( n -- )   \ the uses that these arguments are, n for each
  args# 0 ?do i nth-arg if drop else over swap uses-of +! then loop drop ;
: nth-stored ( i -- )
  dup nth-arg rot negate cells r13 rot if number-stored else var-stored then ;
: last-in-r8 ( -- ) args# 1- nth-arg if r8 lit, else r8 var-to then ;
: args-placed ( -- )
  -1 uses-moved flushed 1 uses-moved
  args# 0= if exit then
  args# 1- 0 ?do i nth-stored loop  last-in-r8  1 args# - r13-moved, ;
\ A call to fill in: the one before it, its word, its place.
: call-late, ( xt -- )
  call-later, 3 cells lw-arena il-allot {: xt at call :}
  at xt call cell+ 2!  lw lw-late @ call !  call lw lw-late ! ;
: call-xt, ( xt -- ) dup native-entry? if call-abs, else call-late, then ;
: call-directed ( a-addr -- ) 2@ entry-code swap lands-at ;
: calls-directed ( -- )
  lw lw-late @ begin ?dup while dup cell+ call-directed @ repeat ;
: called-with, ( xt -- ) args-placed call-xt, all-forgotten unpin-all ;
: result-in ( x -- )   \ a word without arguments has pushed r8
  args# 0= if 1 r13-moved, then  r8 now-in ;
: called, ( x xt -- ) called-with, result-in ;
\ A routine with one argument, a number, and a result in rax.
: asked, ( x n addr -- )
  swap rax lit, call,  fresh-reg rax over mov, now-in ;

\ ---- Counting.
: unless-scalar, ( reg maybe? -- at | 0 )
  if bit0-tested, cc-<> jump-if-soon, else drop 0 then ;
: ?lands ( at | 0 -- ) ?dup if lands-soon then ;
: up, ( reg maybe? n -- )
  {: reg maybe? n :}  reg maybe? unless-scalar,
  0 0 reg cmp#-with32,  cc-= jump-if-soon,
  n 0 reg add#-to32,  lands-soon  ?lands ;
: down, ( reg maybe? -- )
  {: reg maybe? :}  reg maybe? unless-scalar,
  0 reg rax ld32,  1 rax sub32#,  cc-u< jump-if-soon,  cc-= jump-if-soon,
  rax 0 reg st32,  jump-soon,
  swap lands-soon  reg rax mov, dying call,  lands-soon  lands-soon  ?lands ;
module-close order- order- order-
base !
