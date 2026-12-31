\ Expression equality as Lean 4.35.0's C++ decides it (kernel/expr_eq_fn.cpp;
\ literal, kvmap and data value equality of expr.cpp 42-49, util/kvmap.cpp
\ 23-26, runtime/list_ref.h 52-66, and the derived BEq of DataValue): expr-eqv
\ (lean_expr_eqv, binder names and infos ignored) and expr-equal (lean_expr_equal,
\ compared). Untrusted.
\
\ The order of the C++'s tests: the same object; the hashes; the kinds; a
\ bvar, literal, mvar, fvar or sort by its field; then, below the root, a
\ pair of shared nodes met before is equal (the pair is remembered on the
\ way down: a pair found unequal ends the whole comparison, so the table is
\ sound); then the children, an application's arguments from the last
\ along its spine, binder domain then body, let type, value, body. Each
\ node compared past the cache counts a heartbeat, added when the
\ comparison ends (add_heartbeats in the destructor). A data value's
\ equality is the same object or Lean's own (lean_data_value_beq).
\
\ Both arguments borrowed; the result 0 or 1. Recursion as the C++'s.
\
\ Example (with a seed's Lean loaded and bound):
\   e1 e2 expr-eqv .      \ 1 when e1 and e2 are the same up to binder names
\
\ State: none (a record per comparison that goes past the root's tests).
\ Requires level.fs.

base @ decimal
require ../lib/duo.fs
require ../lib/xt-table.fs
require ../lib/bounds.fs
require ./level.fs
require ../rt/ir.fs

bridge-open
lf-bridge-private set-current
begin-structure /eq
  field: eq-binders     \ how binder names compare (an xt; infos too), or 0
  field: eq-constants   \ how the names of constants compare (an xt)
  field: eq-count       \ nodes compared past the cache: heartbeats
  field: eq-notes       \ true: two places in the source text that Lean notes are equal
  field: eq-alike       \ an xt ( a b -- flag ) that can call two applications equal, or 0
  /duo +field eq-met    \ the pairs of shared nodes met
end-structure
lf-bridge set-current
\ Literals: the kind, then the Nat or the String.
: literal= ( l1 l2 -- flag )
  2dup ['] ptr-tag 2each <> if 2drop false exit then
  over ptr-tag >r ['] hd 2each r> if string-eq else nat-eq then ;
\ Data values: the same object; then Lean's derived BEq of DataValue
\ (Lean/Data/KVMap.lean) for its kinds of a String, Bool, Name, Nat or Int (tags 0
\ to 4): one kind, equal fields; a Syntax (5) by Lean's own beq (both counted once
\ more).
lf-bridge-private set-current
: bool-byte ( v -- u ) 0 ctor-get-uint8 ;
: value-field= ( v1 v2 tag -- flag )
  dup 1 = if drop ['] bool-byte 2each = exit then
  dup 4 > if drop over inc dup inc data-value-beq 0<> exit then
  -rot ['] hd 2each rot case 0 of string-eq endof 2 of name-eq 0<> endof 3 of nat-eq endof
    drop int-eq 0 endcase ;
lf-bridge set-current
: data-value= ( v1 v2 -- flag )
  2dup = if 2drop true exit then
  2dup ['] ptr-tag 2each <> if 2drop false exit then over ptr-tag value-field= ;
lf-bridge-private set-current
: entry= ( p1 p2 -- flag )
  2dup ['] hd 2each name= if ['] tl 2each data-value= else 2drop false then ;
lf-bridge set-current
\ An MData's lists of (Name, DataValue): pair by pair; one list's own tail
\ shared with the other's is equal; both must end together.
: kvmap= ( m1 m2 -- flag )
  begin both-cons? while
    2dup = if 2drop true exit then 2dup ['] hd 2each entry= 0= if 2drop false exit then
    ['] tl 2each
  repeat scalar? swap scalar? and ;
\ Where a recursive call stands in the file, a number that Lean notes beside the call
\ (Lean/Elab/RecAppSyntax.lean): two of these are equal here whatever they say.
lf-bridge-private set-current
3 constant nat-value
: noted-place? ( entry -- flag )
  dup hd dup s" _recAppPos" last-text? 0= if 2drop false exit then
  0 ctor-get scalar? swap tl ptr-tag nat-value = and ;
: noted-entry= ( p1 p2 -- flag )
  2dup entry= if 2drop true else ['] noted-place? 2each and then ;
: noted-map= ( m1 m2 -- flag ) ['] noted-entry= lists= ;
lf-bridge set-current
\ Lists of levels: of one length, level= pair by pair.
: levels= ( ls1 ls2 -- flag ) ['] level= lists= ;
lf-bridge-private set-current

\ ---- the nodes
defer eq-node ( a b eq root -- flag )
: child= ( a b eq xt -- flag ) swap >r 2each r> false eq-node ;
: sub= ( a b eq xt -- a b eq flag ) >r 3dup r> child= ;
: fields= ( a b xt xt2 -- flag ) >r 2each r> execute ;
: name-fields= ( a b xt -- flag ) ['] name= fields= ;
: constant-fields= ( a b eq xt -- flag ) swap eq-constants @ fields= ;
: nat-fields= ( a b xt -- flag ) ['] nat-eq fields= ;
: kind-fields= ( a b xt -- flag ) ['] = fields= ;
: atom= ( a b -- flag ) 2drop true ;
: bvar= ( a b -- flag ) ['] bvar-idx nat-fields= ;
: lit= ( a b -- flag ) ['] lit-value ['] literal= fields= ;
: var= ( a b -- flag ) ['] fvar-name name-fields= ;
: sort= ( a b -- flag ) ['] sort-level ['] level= fields= ;
12 ' atom= xt-table: atoms
' bvar= k-bvar atoms xt-table!
  ' var= k-fvar atoms xt-table!   ' var= k-mvar atoms xt-table!
' sort= k-sort atoms xt-table!   ' lit= k-lit atoms xt-table!
: atom-kind? ( k -- flag ) dup k-sort 1+ < swap k-lit = or ;
: mdata= ( a b eq -- flag )
  ['] mdata-expr sub= 0= if 3drop false exit then
  eq-notes @ if ['] noted-map= else ['] kvmap= then ['] mdata-data swap fields= ;
: proj= ( a b eq -- flag )
  ['] proj-expr sub= 0= if 3drop false exit then
  {: eq :}  2dup eq ['] proj-sname constant-fields=
  if ['] proj-idx nat-fields= else 2drop false then ;
: const= ( a b eq -- flag )
  {: eq :}  2dup eq ['] const-name constant-fields= if ['] const-levels
  ['] levels= fields= else 2drop false then ;
\ With expr-equal, binder names, then infos.
: names= ( a b eq xt -- flag )
  swap eq-binders @ dup 0= if 2drop 2drop true exit then
  {: a b xt how :}
  a b xt how fields= if a b ['] binding-info kind-fields= else false then ;
: binding= ( a b eq -- flag )
  ['] binding-domain sub= 0= if 3drop false exit then
  ['] binding-body sub= 0= if 3drop false exit then ['] binding-name names= ;
: let-name= ( a b eq -- flag )
  eq-binders @ ?dup if ['] let-name swap fields= else 2drop true then ;
: let= ( a b eq -- flag )
  ['] let-type sub= 0= if 3drop false exit then
  ['] let-value sub= 0= if 3drop false exit then
  ['] let-body sub= 0= if 3drop false exit then
  >r 2dup ['] let-nondep kind-fields= r> swap if let-name= else 3drop false then ;
: app-decided ( a b eq -- flag true | false )
  dup eq-alike @ dup if execute else 2drop 2drop false then ;
\ The arguments along the spines, from the last; then the heads. (Each step is asked of
\ eq-alike: a panic of a function's type stands before an argument.)
: spine-step ( a b eq -- a' b' eq false | flag true )
  over app? 0= if 3drop false true exit then
  3dup app-decided if >r 3drop r> true exit then
  ['] app-arg sub= 0= if 3drop false true exit then  >r ['] app-fn 2each r> false ;
: app= ( a b eq -- flag )
  begin 2 pick app? while spine-step if exit then repeat  false eq-node ;
: bad= ( a b eq -- flag ) 3drop internal-panic-unreachable false ;
12 ' bad= xt-table: compounds
' const= k-const compounds xt-table!   ' app= k-app compounds xt-table!
' binding= k-lam compounds xt-table!   ' binding= k-pi compounds xt-table!
' let= k-let compounds xt-table!       ' mdata= k-mdata compounds xt-table!
' proj= k-proj compounds xt-table!

\ The root's tests: the same object, the hashes, the kinds (flag true
\ when they decide). Where eq-alike can call two of other hashes equal, no hash decides.
: kinds-decide ( a b -- flag true | false )
  ['] expr-kind 2each <> if false true else false then ;
: decided ( a b -- flag true | false )
  2dup = if 2drop true true exit then
  2dup ['] expr-hash 2each <> if 2drop false true exit then  kinds-decide ;
: tested ( a b eq -- flag true | false )
  eq-alike @ 0= if decided exit then  2dup = if 2drop true true exit then
  kinds-decide ;
: shared-pair? ( a b -- flag ) is-exclusive swap is-exclusive or 0= ;
\ The pair met before; else remembered (both shared).
: met? ( a b eq -- flag ) {: a b eq :}
  a b shared-pair? 0= if false exit then  a b eq eq-met duo-met? ?room ;
: compound= ( a b eq -- flag )
  1 over eq-count +! 2 pick expr-kind compounds xt-table@ execute ;
: atom-node= ( a b -- flag ) over expr-kind atoms xt-table@ execute ;
: below-root= ( a b eq -- flag ) 3dup met? if 3drop true exit then compound= ;
: (eq-node) ( a b eq root -- flag ) {: a b eq root :}
  a b eq tested if exit then  a expr-kind atom-kind? if a b atom-node= exit then
  root if a b eq compound= else a b eq below-root= then ;
' (eq-node) is eq-node
: eq-free ( eq -- )
  dup eq-count @ ?dup if add-heartbeats then
  dup eq-met duo-free free drop ;
: eq-root ( a b eq -- flag ) true eq-node ;
\ The comparison with a record of its own, freed also on a THROW.
: eq-new ( -- eq )
  /eq allocate if out-of-memory then dup /eq erase  ['] name= over eq-constants ! ;
: eq-run-with ( a b eq -- u8 ) ['] eq-root ['] eq-free finally 1 and ;
: eq-run ( a b binders notes? alike -- u8 )
  eq-new tuck eq-alike ! tuck eq-notes ! tuck eq-binders ! eq-run-with ;
: eq-by ( a b binders notes? -- u8 )
  2>r 2dup decided if nip nip 2r> 2drop 1 and exit then 2r> 0 eq-run ;
: eq ( a b binders -- u8 ) false eq-by ;
lf-rt set-current
: expr-eqv ( a b -- u8 ) 0 eq ;
: expr-equal ( a b -- u8 ) ['] name= eq ;
lf-bridge set-current
\ As expr-equal, but for the numbers in names that Lean made up (level.fs, like-name?).
: expr-renumbered ( a b -- u8 ) ['] like-name? eq ;
\ As one of these two (notes?: the second), but also where alike ( a b eq -- flag true |
\ false ) decides a pair itself.
: expr-renumbered-or ( a b notes? alike -- u8 )
  {: notes? alike :}  ['] like-name? notes? alike eq-run ;
\ Every name of the two, of constants too, compares by names ( n1 n2 -- flag ), but one of
\ a bound variable by variables, the same; alike as above, and not 0 (constants of other
\ names have other hashes).
: expr-by-names ( a b names variables alike -- u8 )
  {: names variables alike :}  eq-new  variables over eq-binders !
  names over eq-constants !  alike over eq-alike ! eq-run-with ;
\ As that, but also for the places of recursive calls that Lean noted.
: expr-noted ( a b -- u8 ) ['] like-name? true eq-by ;
bridge-close
base !
