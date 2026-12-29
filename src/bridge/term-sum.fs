\ A term's identity as 32 bytes: two terms have the same sum when they are the same term
\ but for the names and kinds of their binders and the marks (mdata) that the kernel does
\ not see, and else another one (by SHA-256). For comparing the statement that the kernel
\ judged with another one (docs/user/WARM.md); no verdict rests on it.
\
\   term-sum ( e -- outcome )  takes the sum of the Expr e (borrowed); refused as
\       bridge/export.fs refuses: a term that the kernel does not take, or no memory
\   term-digest ( -- addr )  its sha-digest-bytes, after an ok, until the next term-sum
\   term-size ( -- n )  how many nodes and bytes of text e has when it is written out,
\       each shared part as often as it is used; size-most when it is more
\
\ The sum of a node is the SHA-256 of a letter for its kind, the sums of its parts, and
\ its text or its number in digits, last. A name's is made of its parts, so no two names
\ can be confused, however they are spelled. The constants of a term count by name alone.
\ The parts come from export.fs's walk, the one that gives the kernel its declarations.
\
\ Example (a seed's Lean loaded and bound):
\   e term-sum throw  term-digest hex-at sha256-hex
\ Cost: one hash for each object of the term, shared parts once. State: a context record,
\ tsm. One at a time in a context, and never inside a run of export.fs.

base @ decimal
require ../lib/slab.fs
require ../lib/decimal.fs
require ../lib/span-sha256.fs
require ./export.fs

bridge-open
lf-bridge set-current
1000000000 constant size-most
lf-bridge-private set-current
begin-structure /sum
  sha-digest-bytes +field sum-digest
  field: sum-size
end-structure
begin-structure /ts
  3 /slab * +field ts-sums  \ a sum for each number of export.fs's: names, levels, exprs
  /slab +field ts-text      \ the message being made
  field: ts-size            \ the size of the node being made
  field: ts-letter          \ its letter
  field: ts-root            \ the number of the term
end-structure
/ts context-record: tsm
: name-sums ( -- slab ) tsm ts-sums ;
: level-sums ( -- slab ) name-sums /slab + ;
: expr-sums ( -- slab ) level-sums /slab + ;
: each-sums ( xt -- )   \ xt ( slab -- )
  >r name-sums level-sums expr-sums r@ execute r@ execute r> execute ;
: sums-free ( -- ) ['] slab-free each-sums  tsm ts-text slab-free ;
' sums-free context-teardown

\ ---- A node: its letter, its parts, its text; then its sum, in its place.
: sum-text+ ( c-addr u -- ) tsm ts-text slab-append memo-ok ;
: node-of ( char -- )
  tsm ts-text slab-clear  1 tsm ts-size !  tsm ts-letter tuck c!  1 sum-text+ ;
\ (After a refusal numbers come that have no sum: refused as well.)
: sum+ ( i slab -- )
  2dup slab-count u< 0= if 2drop outcome-invalid lrw-refuse exit then
  slab-at dup sum-digest sha-digest-bytes sum-text+
  sum-size @ tsm ts-size @ + size-most umin tsm ts-size ! ;
: name-sum+ ( in -- ) name-sums sum+ ;
: level-sum+ ( il -- ) level-sums sum+ ;
: expr-sum+ ( ie -- ) expr-sums sum+ ;
: chars+ ( c-addr u -- ) dup tsm ts-size @ + size-most umin tsm ts-size !  sum-text+ ;
: digits+ ( u -- ) u>decimal chars+ ;
: summed ( addr -- )
  tsm ts-size @ over sum-size !  tsm ts-text slab-data rot sum-digest span-sha256 ;
: node-end ( i slab -- )
  tuck slab-count <> if drop outcome-invalid lrw-refuse exit then
  slab-claim-one dup ok? if drop summed else lrw-refuse drop then ;
: name-end ( in -- ) name-sums node-end ;
: level-end ( il -- ) level-sums node-end ;
: expr-end ( ie -- ) expr-sums node-end ;

\ ---- The taker's words (export.fs's /taker).
: sum-name-str ( in pre c-addr u -- ) [char] s node-of rot name-sum+ chars+ name-end ;
: sum-name-num ( in pre u -- ) [char] n node-of swap name-sum+ digits+ name-end ;
: sum-succ ( il l -- ) [char] S node-of level-sum+ level-end ;
: sum-param ( il name -- ) [char] P node-of name-sum+ level-end ;
: sum-max ( il l1 l2 -- ) [char] M node-of swap level-sum+ level-sum+ level-end ;
: sum-imax ( il l1 l2 -- ) [char] I node-of swap level-sum+ level-sum+ level-end ;
: sum-bvar ( ie u -- ) [char] b node-of digits+ expr-end ;
: sum-sort ( ie l -- ) [char] o node-of level-sum+ expr-end ;
: sum-item ( level -- ) level# level-sum+ ;
: sum-const ( ie name levels -- )
  [char] c node-of swap name-sum+ ['] sum-item list-each expr-end ;
: sum-app ( ie fn arg -- ) [char] a node-of swap expr-sum+ expr-sum+ expr-end ;
: sum-binder ( ie info name type body char -- )
  node-of swap expr-sum+ expr-sum+ 2drop expr-end ;
: sum-lam ( ie info name type body -- ) [char] l sum-binder ;
: sum-forall ( ie info name type body -- ) [char] p sum-binder ;
: sum-let ( ie name type value body -- )
  [char] t node-of {: t v b :} drop t expr-sum+ v expr-sum+ b expr-sum+ expr-end ;
: sum-proj ( ie name idx struct -- )
  [char] j node-of rot name-sum+ expr-sum+ digits+ expr-end ;
: sum-nat ( ie c-addr u -- ) [char] # node-of chars+ expr-end ;
: sum-str ( ie c-addr u -- ) [char] " node-of chars+ expr-end ;
create sum-taker   \ in /taker's order
  ' sum-name-str , ' sum-name-num , ' sum-succ , ' sum-param , ' sum-max , ' sum-imax ,
  ' sum-bvar , ' sum-sort , ' sum-const , ' sum-app , ' sum-lam , ' sum-forall ,
  ' sum-let , ' sum-proj , ' sum-nat , ' sum-str ,

\ ---- The run.
: sums-ready ( slab -- ) /sum swap slab-open memo-ok ;
\ The anonymous name and level zero have number 0 and no line.
: zero-sums ( -- ) [char] 0 node-of 0 name-end  [char] 0 node-of 0 level-end ;
: sums-begun ( -- )
  sums-free
  ['] sums-ready each-sums  1 chars tsm ts-text slab-open memo-ok  zero-sums ;
lf-bridge set-current
: term-sum ( e -- outcome )
  [: 2drop outcome-ok ;] bx-start  sum-taker bx-taken-by  sums-begun
  expr# tsm ts-root !  bx-end ;
lf-bridge-private set-current
: root ( -- addr ) tsm ts-root @ expr-sums slab-at ;
lf-bridge set-current
: term-digest ( -- addr ) root sum-digest ;
: term-size ( -- n ) root sum-size @ ;
bridge-close
base !
