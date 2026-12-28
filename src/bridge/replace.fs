\ Lean 4.35.0's two walks over expressions, as kernel/replace_fn.cpp and
\ for_each_fn.cpp write them, and the three externs on Lean closures made
\ of them: replace-expr (lean_replace_expr), find-expr (lean_find_expr) and
\ find-ext-expr (lean_find_ext_expr). Untrusted.
\
\ A walk record (/walk, ALLOCATEd per call, so walks nest: a step may start
\ another walk) holds the caller's step, the binders above the node (an
\ offset), the step's own fields and a table (lib/duo.fs) of the shared nodes
\ met. Both walks recurse over the children, as the C++ does, in
\ its order: the order the step sees nodes is the C++'s.
\
\ Replace (replace_rec_fn, replace_fn): walk-replace ( e w -- r ) gives the
\ step's result for e, or else e rebuilt from its children's results by
\ the update words of expr.fs (e itself when none changed). The step is
\ ( e w -- r true | false ). A node that walk-shared ( e -- flag ) calls
\ shared has its result cached under (e, offset): replace_rec_fn caches a
\ node whose count is not 1 (is_likely_unshared false; persistent nodes,
\ count 0, too), and lean_replace_expr one that is not exclusive
\ (is_shared). walk-depth is what a binder body adds to the offset: 1, or
\ 0 for lean_replace_expr's cache by node alone. Counts: the step and the
\ walk borrow e and give a counted result; a cached result is counted by
\ the table, and let go when the walk ends.
\
\ For each (for_each_fn, for_each_offset_fn): walk-each ( e w -- ) calls
\ the step ( e w -- flag ) on a const, bvar or sort every time it meets
\ one, on any other node the first time (a shared node is remembered), and
\ visits the node's children when the step gives true. walk-head is the
\ walk of an application's function: walk-each, or walk-spine, which visits
\ the arguments of the spine but not its partial applications. walked ( e step -- x )
\ is the usual one: each node, partial applications too, for what the step puts in walk-n.
\ unmarked-copy ( e -- e' ) gives e without its mdata nodes (counted), and
\ const-first ( e xt -- name | 0 ) is made of it: the first constant's name in e that xt
\ ( name -- flag ) is true of (borrowed).
\
\ walk-replace and walk-each free w (and let its table's results go) also when
\ the walk THROWs, the THROW passed on (lib/bounds.fs's finally).
\
\ Recursion: depth is the expression's depth, on the return stack (16M
\ cells in bin/leanforth run); the C++ recurses the same way.
\
\ Example (with a seed's Lean loaded and bound): Lean's replace with a
\ closure f that gives some x for one subterm,
\   f e replace-expr     \ e with every subterm f maps replaced
\
\ State: none (each walk's record is its own). Requires expr.fs and src/rt.

base @ decimal
require ../lib/duo.fs
require ../lib/bounds.fs
require ../lib/xt-table.fs
require ./expr.fs
require ../rt/closure.fs
require ../rt/ir.fs

bridge-open
lf-bridge set-current
begin-structure /walk
  field: walk-step      \ replace ( e w -- r true | false ), for each ( e w -- flag )
  field: walk-shared    \ xt ( e -- flag ): e's result is cached; 0 for no cache
  field: walk-depth     \ added to the offset under a binder: 1, or 0
  field: walk-off       \ the offset: binders above the node, times walk-depth
  field: walk-head      \ for each: xt ( e w -- ) of an application's function
  field: walk-s         \ the step's own fields
  field: walk-n
  field: walk-subst
  field: walk-f
  /duo +field walk-met  \ (node, offset) -> its result (replace), or met (for each)
end-structure
\ The sharing tests: is_likely_unshared false (a count other than 1; this
\ runtime has no count of -1), and is_shared (not exclusive).
macro: likely-shared? ( e -- flag ) rc@ 1 <> ;macro
macro: shared? ( e -- flag ) is-exclusive 0= ;macro
\ A zeroed walk record with step xt.
: walk-new ( xt -- w )
  /walk allocate if out-of-memory then dup /walk erase tuck walk-step ! ;
\ The caches: replace_rec_fn's and for_each_offset_fn's, by node and
\ offset; for_each_fn's, by node; lean_replace_expr's, by node, of a node
\ that is not exclusive. (A new record has no cache.)
: walk-offsets ( w -- w ) ['] likely-shared? over walk-shared ! 1 over walk-depth ! ;
: walk-nodes ( w -- w ) ['] likely-shared? over walk-shared ! ;
: walk-shared-nodes ( w -- w ) ['] shared? over walk-shared ! ;
lf-bridge-private set-current
macro: let-go ( a-addr -- ) @ dec ;macro
lf-bridge set-current
\ Caches of counted objects by two key cells (C++'s maps of expr values), each a table
\ of lib/duo.fs: a found value counted once more; a put counts x for the cache;
\ cache-free lets every value go, the oldest first, and empties it. A key that is an
\ object's address: the object lives until then, kept by its cache's user, since one
\ made later at that address would be taken for it. (A walk's nodes are below the
\ term it walks, which its caller holds.)
macro: cache-get ( k1 k2 duo -- x true | false )
  duo-find dup if @ dup inc true then ;macro
macro: cache-put ( x k1 k2 duo -- ) duo-claim ?room over inc ! ;macro
: cache-free ( duo -- ) ['] let-go over duo-each duo-free ;
lf-bridge-private set-current
\ The record given back, and first its table's results let go (replace).
: walk-free ( w -- ) dup walk-met duo-free free drop ;
: results-free ( w -- ) dup walk-met cache-free walk-free ;
macro: key ( e w -- e off duo ) dup walk-off @ swap walk-met ;macro
\ Into a binder's body and out: the offset counts the binder.
: in ( w -- w ) dup walk-depth @ over walk-off +! ;
: out ( w -- ) dup walk-depth @ negate swap walk-off +! ;
\ run ( e w xt -- i*x ) on a binder's body, w's offset counting the binder meanwhile.
: in-body ( e w xt run -- i*x ) {: w xt run :} w in xt run execute w out ;
: cached? ( e w -- flag ) walk-shared @ ?dup if execute else drop false then ;

\ ---- replace
defer replace-node ( e w -- r )
macro: hit ( e w -- r true | false ) key cache-get ;macro
: remember ( e w r -- r ) {: e w r :} r e w key cache-put r ;
: sub ( e w xt -- e w x' ) >r over r> execute over replace-node ;
: sub-last ( e w xt -- e x' ) >r over r> execute swap replace-node ;
: sub-under ( e w xt -- e x' ) ['] sub-last in-body ;
: leaf ( e w -- r ) drop dup inc ;
: in-mdata ( e w -- r ) ['] mdata-expr sub-last update-mdata ;
: in-proj ( e w -- r ) ['] proj-expr sub-last update-proj ;
: in-app ( e w -- r ) ['] app-fn sub >r ['] app-arg sub-last r> swap update-app ;
: in-binding ( e w -- r )
  ['] binding-domain sub >r ['] binding-body sub-under r> swap update-binding ;
: in-let ( e w -- r )
  ['] let-type sub >r ['] let-value sub >r
  ['] let-body sub-under r> r> swap rot update-let ;
12 ' leaf xt-table: rebuilds
' in-app k-app rebuilds xt-table!       ' in-binding k-lam rebuilds xt-table!
' in-binding k-pi rebuilds xt-table!    ' in-let k-let rebuilds xt-table!
' in-mdata k-mdata rebuilds xt-table!   ' in-proj k-proj rebuilds xt-table!
\ The step's result, else e rebuilt from its children's.
: rebuild ( e w -- r )
  2dup dup walk-step @ execute if nip nip exit then
  over expr-kind rebuilds xt-table@ execute ;
: (replace-node) ( e w -- r )
  2dup cached? 0= if rebuild exit then
  2dup hit if nip nip exit then 2dup rebuild remember ;
' (replace-node) is replace-node
lf-bridge set-current
: walk-replace ( e w -- r ) ['] replace-node ['] results-free finally ;
\ Without mdata nodes: notes of Lean's elaborators, and options of its printer.
: unmark-step ( e w -- r true | false )
  over marked? if swap mdata-expr swap replace-node true else 2drop false then ;
: unmarked-copy ( e -- e' ) ['] unmark-step walk-new walk-nodes walk-replace ;
lf-bridge-private set-current

\ ---- for each
defer each-node ( e w -- )
\ A node met before; else remembered (when shared).
: seen? ( e w -- flag )
  2dup cached? 0= if 2drop false exit then
  key duo-met? ?room ;
: visit ( e w xt -- ) >r swap r> execute swap each-node ;
: visit-head ( e w -- ) >r app-fn r@ r> walk-head @ execute ;
: visit-under ( e w xt -- ) ['] visit in-body ;
: no-children ( e w -- ) 2drop ;
: of-mdata ( e w -- ) ['] mdata-expr visit ;
: of-proj ( e w -- ) ['] proj-expr visit ;
: of-app ( e w -- ) 2dup visit-head ['] app-arg visit ;
: of-binding ( e w -- ) 2dup ['] binding-domain visit ['] binding-body visit-under ;
: of-let ( e w -- )
  2dup ['] let-type visit 2dup ['] let-value visit ['] let-body visit-under ;
12 ' no-children xt-table: children
' of-app k-app children xt-table!       ' of-binding k-lam children xt-table!
' of-binding k-pi children xt-table!    ' of-let k-let children xt-table!
' of-mdata k-mdata children xt-table!   ' of-proj k-proj children xt-table!
: step ( e w -- flag ) dup walk-step @ execute ;
\ A const, bvar or sort: the step only, every time.
: atom? ( e -- flag ) expr-kind dup k-const = over k-bvar = or swap k-sort = or ;
: (each-node) ( e w -- )
  over atom? if step drop exit then 2dup seen? if 2drop exit then
  2dup step 0= if 2drop exit then over expr-kind children xt-table@ execute ;
' (each-node) is each-node
\ for_each_fn<false>'s apply_fn: down the spine, each argument visited.
: walk-spine ( e w -- )
  over expr-kind k-app <> if each-node exit then
  2dup >r app-fn r> recurse ['] app-arg visit ;
\ An application's function visited as a node (find_expr's partial
\ applications), or down its spine (findExt?'s).
lf-bridge set-current
: walk-partial ( w -- w ) ['] each-node over walk-head ! ;
: walk-spines ( w -- w ) ['] walk-spine over walk-head ! ;
lf-bridge-private set-current
: each-answer ( e w -- x ) tuck each-node walk-n @ ;
lf-bridge set-current
\ The walk, then the step's answer: what it left in walk-n.
: walk-each ( e w -- x ) ['] each-answer ['] walk-free finally ;
: walked ( e step -- x ) walk-new walk-nodes walk-partial walk-each ;
lf-bridge-private set-current
: found? ( w -- flag ) walk-n @ 0<> ;
: const-step ( e w -- flag ) {: e w :}
  w found? if false exit then
  e expr-kind k-const <> if true exit then
  e const-name dup w walk-f @ execute if w walk-n ! else drop then false ;
lf-bridge set-current
: const-first ( e xt -- name | 0 )
  ['] const-step walk-new tuck walk-f ! walk-nodes walk-partial walk-each ;

\ ---- the externs on closures
lf-bridge set-current
\ An Option's value, counted, the Option let go.
macro: option-val ( opt -- x true | false )
  option-take dup if true then ;macro
\ An Option's value not counted, or 0, the Option let go: the value lives only
\ while another reference holds it (an environment's map).
: option-held ( opt -- x | 0 ) dup scalar? if drop 0 exit then dup 0 ctor-get swap dec ;
lf-bridge-private set-current
\ The closure's answer for e (lean_apply_1 of both, counted once more).
macro: ask ( e w -- r ) walk-f @ dup inc swap dup inc swap apply-1 ;macro
: replace-step ( e w -- r true | false ) ask option-val ;
: find-step ( e w -- flag )
  dup found? if 2drop false exit then
  2dup ask unbox if walk-n ! false else 2drop true then ;
\ FindStep: 0 found, 1 visit, 2 done.
: find-ext-step ( e w -- flag )
  dup found? if 2drop false exit then 2dup ask unbox ?dup 0= if walk-n ! false exit then
  nip nip dup 1 = if drop true exit then 2 <> if internal-panic-unreachable then false ;
: as-option ( e | 0 -- opt ) ?dup if dup inc option-some else 0 box then ;
: closure-walk ( f e xt -- e w ) walk-new rot over walk-f ! ;
\ The node found by step's walk of p over e, its spines by shape ( w -- w ), as an Option.
: find-run ( p e step shape -- opt ) {: step shape :}
  step closure-walk walk-nodes shape execute walk-each as-option ;
lf-rt set-current
\ lean_replace_expr, lean_find_expr, lean_find_ext_expr (f and e borrowed).
: replace-expr ( f e -- r ) ['] replace-step closure-walk walk-shared-nodes walk-replace ;
: find-expr ( p e -- opt ) ['] find-step ['] walk-partial find-run ;
: find-ext-expr ( p e -- opt ) ['] find-ext-step ['] walk-spines find-run ;
bridge-close
base !
