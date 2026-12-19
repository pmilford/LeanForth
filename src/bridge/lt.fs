\ The total orders on expressions of Lean 4.35.0's C++ (library/expr_lt.cpp
\ 15-75, 193-199; literal and data value orders of kernel/expr.cpp 51-58,
\ util/kvmap.cpp 28-38, runtime/list_ref.h 69-85): expr-lt (lean_expr_lt)
\ and expr-quick-lt (lean_expr_quick_lt, the hashes first). Untrusted.
\
\ is_lt: the same object is not below; the kinds; the hashes (quick); two
\ equal expressions (is_equal, expr-eqv, with its heartbeats) are not
\ below; then by kind: a literal, bvar index, fvar or mvar name, sort
\ level (level.fs); for the others the first field that is not equal
\ decides (an application's function, then its argument; a binder's
\ domain, then body; a let's nondep flag, type, value, body; an mdata's
\ expression, then its map; a projection's expression, name, index; a
\ constant's name, then levels). A data value: by kind, then a string,
\ Bool (false below true), name or Nat; an Int or Syntax is never below.
\ No local context: fvars by name.
\
\ Both arguments borrowed; the result 0 or 1. Recursion as the C++'s.
\
\ Example (with a seed's Lean loaded and bound):
\   e1 e2 expr-lt .      \ 1 when e1 is below e2
\
\ State: none. Requires eq.fs.

base @ decimal
require ../lib/xt-table.fs
require ./eq.fs

bridge-open
lf-bridge-private set-current
\ a < b by key xt, when the keys differ.
: key-lt ( a b xt -- flag true | false ) 2each 2dup <> if < true exit then 2drop false ;
: expr= ( a b -- flag ) expr-eqv 0<> ;
lf-bridge set-current
: literal< ( l1 l2 -- flag )
  2dup ['] ptr-tag key-lt if nip nip exit then
  over ptr-tag >r ['] hd 2each r> if string-lt else nat-lt then ;
lf-bridge-private set-current
: string-v< ( v1 v2 -- flag ) ['] hd 2each string-lt ;
: bool-v< ( v1 v2 -- flag ) 0 ctor-get-uint8 swap 0 ctor-get-uint8 0= and 0<> ;
: name-v< ( v1 v2 -- flag ) ['] hd 2each name< ;
: nat-v< ( v1 v2 -- flag ) ['] hd 2each nat-lt ;
: never< ( v1 v2 -- flag ) 2drop false ;
6 ' never< xt-table: value-orders
' string-v< 0 value-orders xt-table!  ' bool-v< 1 value-orders xt-table!
' name-v< 2 value-orders xt-table!    ' nat-v< 3 value-orders xt-table!
lf-bridge set-current
: data-value< ( v1 v2 -- flag )
  2dup ['] ptr-tag key-lt if nip nip exit then
  over ptr-tag value-orders xt-table@ execute ;
lf-bridge-private set-current
: entry< ( p1 p2 -- flag )
  2dup ['] hd 2each 2dup name= if 2drop ['] tl 2each data-value< else name< nip nip then ;
lf-bridge set-current
lf-bridge-private set-current
: entry<=> ( p1 p2 -- n ) ['] entry< by-lt ;
lf-bridge set-current
\ Lexicographic, pair by pair; a list's shared tail is not below.
: kvmap< ( m1 m2 -- flag )
  begin both-cons? while 2dup = if 2drop false exit then
    2dup ['] hd 2each entry<=> ?dup if nip nip 0< exit then ['] tl 2each
  repeat scalar? 0= swap scalar? and ;
lf-bridge-private set-current

\ ---- expressions ( a b quick -- flag )
defer lt ( a b quick -- flag )
: lt-decided ( a b quick -- flag true | false ) {: a b q :}
  a b = if false true exit then  a b ['] expr-kind key-lt if true exit then
  q if a b ['] expr-hash key-lt if true exit then then
  a b expr= if false true exit then false ;
: done ( a b quick flag -- flag ) >r 3drop r> ;
\ The fields xt of a and b, when not equal: their order (flag true).
: sub-lt ( a b q xt -- a b q flag true | a b q false )
  >r 2 pick 2 pick r> 2each 2dup expr= if 2drop false exit then 2 pick lt true ;
: last-lt ( a b q xt -- flag ) swap >r 2each r> lt ;
: lit< ( a b q -- flag ) drop ['] lit-value 2each literal< ;
: bvar< ( a b q -- flag ) drop ['] bvar-idx 2each nat-lt ;
: var< ( a b q -- flag ) drop ['] fvar-name 2each name< ;
: sort< ( a b q -- flag ) >r ['] sort-level 2each r> level-lt? ;
: mdata< ( a b q -- flag )
  ['] mdata-expr sub-lt if done exit then drop ['] mdata-data 2each kvmap< ;
: proj< ( a b q -- flag )
  ['] proj-expr sub-lt if done exit then drop
  2dup ['] proj-sname 2each 2dup name=
  if 2drop ['] proj-idx 2each nat-lt else name< nip nip then ;
: const< ( a b q -- flag ) {: a b q :}
  a b ['] const-name 2each 2dup name=
  if 2drop a b ['] const-levels 2each q levels-lt? else name< then ;
: app< ( a b q -- flag ) ['] app-fn sub-lt if done exit then ['] app-arg last-lt ;
: binding< ( a b q -- flag )
  ['] binding-domain sub-lt if done exit then ['] binding-body last-lt ;
: let< ( a b q -- flag )
  >r 2dup ['] let-nondep key-lt if nip nip r> drop exit then r>
  ['] let-type sub-lt if done exit then ['] let-value sub-lt if done exit then
  ['] let-body last-lt ;
12 ' bvar< xt-table: orders
' var< k-fvar orders xt-table!     ' var< k-mvar orders xt-table!
' sort< k-sort orders xt-table!    ' const< k-const orders xt-table!
' app< k-app orders xt-table!      ' binding< k-lam orders xt-table!
' binding< k-pi orders xt-table!   ' let< k-let orders xt-table!
' lit< k-lit orders xt-table!      ' mdata< k-mdata orders xt-table!
' proj< k-proj orders xt-table!
: (lt) ( a b quick -- flag )
  3dup lt-decided if done exit then 2 pick expr-kind orders xt-table@ execute ;
' (lt) is lt
lf-rt set-current
: expr-lt ( a b -- u8 ) false lt 1 and ;
: expr-quick-lt ( a b -- u8 ) true lt 1 and ;
bridge-close
base !
