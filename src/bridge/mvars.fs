\ Lean 4.35.0's instantiateMVars in C++ (library/instantiate_mvars.cpp):
\ instantiate-level-mvars (lean_instantiate_level_mvars) and
\ instantiate-expr-mvars (lean_instantiate_expr_mvars), ported with the
\ C++'s two passes, caches, write-backs and order of visits. Untrusted.
\
\ ( mctx x -- pair ): both consumed (owned, as Lean's @[extern] says); the
\ result the pair (mctx', x') of Prod.mk. The MetavarContext is read and
\ written only through Lean's own exported functions (the imports
\ get-lmvar-assignment, assign-lmvar, get-mvar-assignment,
\ get-delayed-mvar-assignment, assign-mvar); a DelayedMetavarAssignment's
\ two fields (fvars, mvarIdPending) are read as its structure lays them
\ out, which is all Lean's accessors do.
\
\ Levels (instantiate_lmvars_all_fn): a level with no mvar is itself; a
\ shared one is cached; succ, max and imax rebuilt by update_succ and the
\ simplifying update_max (level.fs); an assigned mvar becomes its
\ assignment, visited in turn, the new value written back when it
\ changed. Pass 1 (instantiate_direct_fn): every expression with an mvar
\ visited, shared ones cached; a direct mvar's assignment normalised once
\ (and written back), an application of an assigned mvar beta-reduced
\ with its visited arguments (apply_beta, zeta), a constant's levels by
\ map_reuse (the last first), a non-mvar application down its spine with
\ its prefixes shared; a delayed-assigned mvar whose pending mvar is
\ assigned asks for pass 2. Pass 2 (instantiate_delayed_fn): a delayed
\ mvar applied to enough arguments whose pending mvar is resolvable is
\ replaced by the pending value under the substitution of its fvars by the
\ arguments (lifted by the binders crossed, lift_fn with its origin map),
\ cached in the scope cache (scope.fs) by node and depth; outer pending
\ values are normalised and written back. Every input of a raw-pointer key
\ and every value overwritten is kept until the end (m_saved), so no
\ address is reused while a cache holds it.
\
\ Recursion as the C++'s. State: a record per call (/mv), freed at the
\ end, also on a THROW. Requires bvars.fs, level.fs, names.fs, scope.fs.
\
\ Example (with a seed's Lean loaded and bound):
\   mctx e instantiate-expr-mvars   \ the pair (mctx', e with mvars instantiated)

base @ decimal
require ../lib/bounds.fs
require ./bvars.fs
require ./level.fs
require ./names.fs
require ./scope.fs
require ../lib/u32.fs

bridge-open
lf-bridge-private set-current
begin-structure /mv
  field: mv-mctx        \ the MetavarContext (counted)
  field: mv-saved       \ an Array of what is kept to the end (m_saved)
  field: mv-visit       \ xt ( e m -- r ): this pass's visit
  field: mv-delayed     \ pass 1: a delayed mvar's pending mvar is assigned
  field: mv-depth       \ pass 2: binders crossed
  field: mv-rscope      \ pass 2: m_result_scope
  field: mv-live        \ pass 2: entries of the fvar substitution
  /memo +field mv-lcache    \ levels: node -> level
  /memo +field mv-cache1    \ pass 1: node -> expr
  /memo +field mv-norm1     \ pass 1: mvars normalised (a name map)
  /memo +field mv-norm2     \ pass 2: the same
  /memo +field mv-subst     \ pass 2: fvar -> (value; depth, scope)
  /memo +field mv-rexpr     \ pass 2: node -> resolvable (box flag)
  /memo +field mv-rpend     \ pass 2: pending mvar -> box (1 busy, 2 yes, 3 no)
  /memo +field mv-lift      \ pass 2: (node, cutoff amount) -> lifted
  /memo +field mv-origin    \ pass 2: lifted -> (origin, box amount)
  /scope +field mv-scope    \ pass 2: the scope cache
end-structure
: save ( x m -- ) {: x m :} x inc  m mv-saved @ x array-push m mv-saved ! ;
: pass-visit ( e m -- r ) dup mv-visit @ execute ;
\ r stored for e in m's memo at xt ( m -- memo ), r kept.
: memo-result ( e m r xt -- r ) {: e m r xt :} r e 0 m xt execute cache-put r ;
\ ---- the MetavarContext, through Lean's functions (arguments counted for them)
: ctx+ ( mid m -- mctx mid ) mv-mctx @ dup inc swap dup inc ;
: lassign@ ( mid m -- opt ) ctx+ get-lmvar-assignment ;
: eassign@ ( mid m -- opt ) ctx+ get-mvar-assignment ;
: dassign@ ( mid m -- opt ) ctx+ get-delayed-mvar-assignment ;
: assigned ( x mid m xt -- ) {: x mid m xt :}
  m mv-mctx @  mid dup inc  x dup inc  xt execute  m mv-mctx ! ;
: lassign! ( l mid m -- ) ['] assign-lmvar assigned ;
: eassign! ( e mid m -- ) ['] assign-mvar assigned ;
: d-fvars ( d -- a ) 0 ctor-get ;
: d-pending ( d -- mid ) 1 ctor-get ;
\ a visited to a': a kept and mid assigned a' (by xt) when they differ; a let go.
: written ( mid m a a' xt -- a' ) {: mid m a a' xt :}
  a a' <> if a m save  a' mid m xt execute then  a dec a' ;
: shared-key ( e memo -- e 0 memo ) 0 swap ;

\ ---- levels
defer lvisit ( l m -- r )
: lsucc ( l m -- r ) over level-arg swap lvisit update-succ ;
: lmax ( l m -- r )
  over level-arg over lvisit >r over level-rhs swap lvisit r> swap update-max ;
\ A kind no visit reaches: zero and param have no mvar (Lean's lean_unreachable).
: no-node ( x m -- 0 ) 2drop internal-panic-unreachable 0 ;
6 ' no-node xt-table: lnodes
' lsucc 1 lnodes xt-table!   ' lmax 2 lnodes xt-table!   ' lmax 3 lnodes xt-table!
: lnode ( l m -- r ) over level-kind lnodes xt-table@ execute ;
: lmvar ( l m -- r ) {: l m :}
  l 0 ctor-get m lassign@ option-val 0= if l dup inc exit then
  dup level-has-mvar? 0= if exit then  {: a :}
  l 0 ctor-get m a  a m lvisit  ['] lassign! written ;
: (lvisit) ( l m -- r )
  over level-has-mvar? 0= if drop dup inc exit then
  over level-kind 5 = if lmvar exit then  over shared? 0= if lnode exit then
  2dup mv-lcache shared-key cache-get if nip nip exit then
  2dup lnode ['] mv-lcache memo-result ;
' (lvisit) is lvisit
\ map_reuse of lvisit: the last level first; the list itself when none changed.
: lmap ( ls m -- ls' changed? ) over scalar? if drop dup inc false exit then {: ls m :}
  ls tl m recurse {: t' t? :}  ls hd m lvisit {: h' :}
  h' ls hd <> t? or if h' t' 1 ctor-2 true exit then  h' dec t' dec ls dup inc false ;

\ ---- applications, shared by the passes
\ A non-mvar application: its argument, then its function (an application
\ again down the spine, not cached), rebuilt.
: nonmvar ( e m -- r )
  over app-arg over pass-visit >r
  over app-fn dup app? if swap recurse else swap pass-visit then r> update-app ;
\ The visited arguments of the spine, the last first (an Array).
: args ( e m -- a ) {: m :} 0 box mk-empty-array-with-capacity swap
  begin dup app? while
    dup app-arg m pass-visit rot swap array-push swap app-fn repeat drop ;
\ f' (consumed) applied to the arguments (consumed), beta-reduced.
: beta-args ( f' a -- r ) {: f a :} f a array-size a array-cptr apply-beta f dec a dec ;
: head-mvar ( e -- mid | 0 )
  get-app-fn dup expr-kind k-mvar = if mvar-name else drop 0 then ;
\ mid's assignment a (a has an mvar): visited by m's pass and written back once, mid
\ marked in the map at xt ( m -- map ); a itself when mid was marked before.
: normalised ( mid m a xt -- a' ) {: mid m a xt :}
  mid m xt execute nmap@ if drop a exit then
  1 box mid m xt execute nmap!  mid m a  a m pass-visit  ['] eassign! written ;

\ ---- pass 1
defer visit1 ( e m -- r )
: assignment1 ( mid m -- a true | false )
  2dup eassign@ option-val 0= if 2drop false exit then
  dup has-mvar? 0= if nip nip true exit then  ['] mv-norm1 normalised true ;
\ A delayed-assigned mvar's pending mvar assigned (and normalised): pass 2 needed.
: note-delayed ( mid m -- ) {: m :}
  m dassign@ option-val 0= if exit then  dup d-pending dup inc swap dec {: p :}
  p m assignment1 p dec if dec true m mv-delayed ! then ;
: app1 ( e m -- r ) {: e m :}
  e head-mvar ?dup 0= if e m nonmvar exit then
  dup m assignment1 if nip e m args beta-args exit then  m note-delayed e m nonmvar ;
: mvar1 ( e m -- r )
  over mvar-name over assignment1 if nip nip exit then
  over mvar-name swap note-delayed dup inc ;
: sort1 ( e m -- r ) over sort-level swap lvisit update-sort ;
: const1 ( e m -- r ) over const-levels swap lmap drop update-const ;
: mdata1 ( e m -- r ) over mdata-expr swap visit1 update-mdata ;
: proj1 ( e m -- r ) over proj-expr swap visit1 update-proj ;
: binding1 ( e m -- r ) {: e m :}
  e  e binding-domain m visit1  e binding-body m visit1  update-binding ;
: let1 ( e m -- r ) {: e m :}
  e  e let-type m visit1  e let-value m visit1  e let-body m visit1  update-let ;
12 ' no-node xt-table: nodes1
' sort1 k-sort nodes1 xt-table!     ' const1 k-const nodes1 xt-table!
' app1 k-app nodes1 xt-table!       ' binding1 k-lam nodes1 xt-table!
' binding1 k-pi nodes1 xt-table!    ' let1 k-let nodes1 xt-table!
' mdata1 k-mdata nodes1 xt-table!   ' proj1 k-proj nodes1 xt-table!
: node1 ( e m -- r ) over expr-kind nodes1 xt-table@ execute ;
: (visit1) ( e m -- r )
  over has-mvar? 0= if drop dup inc exit then over expr-kind k-mvar = if mvar1 exit then
  over shared? 0= if node1 exit then
  2dup mv-cache1 shared-key cache-get if nip nip exit then  2dup node1 ['] mv-cache1
  memo-result ;
' (visit1) is visit1

\ ---- lift_fn: k is cutoff * 2^32 + amount
defer lift ( e k m -- r )
: cutoff ( k -- c ) 32 rshift ;
: amount ( k -- a ) u32-mask and ;
: under ( k -- k' ) 1 32 lshift + ;
: lift-bvar ( e k -- r ) amount box swap bvar-idx swap nat-add expr-mk-bvar ;
: origin@ ( e m -- o a true | false )
  mv-origin shared-key memo@ dup if drop dup hd swap tl unbox true then ;
: origin! ( r e a m -- ) {: r e a m :}
  r 0 m mv-origin memo-at if exit then
  e dup inc a box 0 ctor-2 {: p :}  p r 0 m mv-origin cache-put  p dec ;
\ A lift of a lift: the origin lifted by the sum (when the cutoff allows).
: redirect ( e k m -- r true | false ) {: e k m :}
  e likely-shared? 0= if false exit then  e m origin@ 0= if false exit then {: o s :}
  k cutoff s u> if false exit then  o  s k amount + u32-mask and  m lift true ;
: l-mdata ( e k m -- r ) {: e k m :} e  e mdata-expr k m lift  update-mdata ;
: l-proj ( e k m -- r ) {: e k m :} e  e proj-expr k m lift  update-proj ;
: l-app ( e k m -- r ) {: e k m :} e  e app-fn k m lift  e app-arg k m lift  update-app ;
: l-binding ( e k m -- r ) {: e k m :}
  e  e binding-domain k m lift  e binding-body k under m lift  update-binding ;
: l-let ( e k m -- r ) {: e k m :}
  e  e let-type k m lift  e let-value k m lift  e let-body k under m lift  update-let ;
: l-none ( e k m -- r ) 3drop internal-panic-unreachable 0 ;
12 ' l-none xt-table: lifts
' l-mdata k-mdata lifts xt-table!   ' l-proj k-proj lifts xt-table!
' l-app k-app lifts xt-table!       ' l-binding k-lam lifts xt-table!
' l-binding k-pi lifts xt-table!    ' l-let k-let lifts xt-table!
: lift-node ( e k m -- r ) 2 pick expr-kind lifts xt-table@ execute ;
: lift-cached? ( e k -- flag ) cutoff 0= swap likely-shared? or ;
: lift-origin ( e k m r -- r ) {: e k m r :}
  k cutoff 0= if r e k amount m origin! then r ;
\ r cached under (e, k), e kept to the end: lift_fn's m_cache and m_saved.
: lift-remember ( e k m r -- e k m r ) {: e k m r :}
  e m save  r e k m mv-lift cache-put  e k m r ;
: lift-cache ( e k m -- r )
  3dup mv-lift cache-get if >r 3drop r> exit then  3dup lift-node lift-remember
  lift-origin ;
: (lift) ( e k m -- r ) {: e k m :}
  k cutoff e loose-bvar-range u< 0= if e dup inc exit then
  e expr-kind k-bvar = if e k lift-bvar exit then  e k m redirect if exit then
  e k m  e k lift-cached? if lift-cache else lift-node then ;
' (lift) is lift
: lifted ( e amount m -- r ) over 0= if 2drop dup inc exit then lift ;

\ ---- pass 2: the fvar substitution, entries of the value, then the scalars depth
\ and scope
1 cells constant depth-at
depth-at 8 + constant scope-at
: s-entry ( v depth scope -- o ) {: v depth scope :}
  0 1 16 alloc-ctor  dup 0 v ctor-set
  dup depth-at depth ctor-set-uint64  dup scope-at scope ctor-set-uint64 ;
: s-value ( o -- v ) 0 ctor-get ;
: s-depth ( o -- n ) depth-at ctor-get-uint64 ;
: s-scope ( o -- n ) scope-at ctor-get-uint64 ;
: outer? ( m -- flag ) mv-live @ 0= ;
: present-in? ( fid m -- flag ) mv-subst nmap@ dup if nip then ;
\ x (box 0: none) for fid, the count of entries kept.
: subst! ( x fid m -- ) {: x fid m :}
  fid m present-in?  x fid m mv-subst nmap!  fid m present-in? -  m mv-live +! ;
: rscope-max ( n m -- ) {: n m :} m mv-rscope @ n max m mv-rscope ! ;
: lookup-fvar ( fid m -- v true | false ) {: m :}
  m mv-subst nmap@ 0= if false exit then {: o :}  o s-scope m rscope-max
  m mv-depth @ o s-depth - ?dup 0= if o s-value dup inc true exit then
  o s-value swap m lifted true ;
defer visit2 ( e m -- r )
: assignment2 ( mid m -- a true | false )
  2dup eassign@ option-val 0= if 2drop false exit then
  over outer? 0= if tuck swap visit2 swap dec nip true exit then  ['] mv-norm2 normalised
  true ;

\ ---- pass 2: resolvability
defer resolvable? ( e m -- flag )
: pend! ( state pend m -- ) {: state pend m :} state 1+ box pend m mv-rpend nmap! ;
: resolvable-pending? ( pend m -- flag ) {: p m :}
  p m mv-rpend nmap@ if unbox 2 = exit then  0 p m pend!
  p m eassign@ option-val 0= if 2 p m pend! false exit then
  dup m resolvable? swap dec  dup if 1 else 2 then p m pend! ;
: both? ( e m xt1 xt2 -- flag ) {: e m xt1 xt2 :}
  e xt1 execute m resolvable? if e xt2 execute m resolvable? else false then ;
: args-resolvable? ( e m -- flag )
  begin over app? while
    over app-arg over resolvable? 0= if 2drop false exit then swap app-fn swap
  repeat 2drop true ;
: short? ( e d -- flag ) d-fvars array-size swap app-args# > ;
\ mid's delayed assignment d, when e applies mid to enough arguments.
: delayed-of ( e m mid -- d true | false )
  swap dassign@ option-val 0= if drop false exit then
  tuck short? if dec false exit then true ;
: rc-delayed ( e m mid -- flag )
  2 pick 2 pick rot delayed-of 0= if 2drop false exit then
  dup d-pending 2 pick resolvable-pending? swap dec 0= if 2drop false exit then
  args-resolvable? ;
: rc-app ( e m -- flag )
  over head-mvar ?dup if rc-delayed exit then ['] app-fn ['] app-arg both? ;
: rc-binding ( e m -- flag ) ['] binding-domain ['] binding-body both? ;
: rc-let ( e m -- flag )
  2dup ['] let-type ['] let-value both?
  if swap let-body swap resolvable? else 2drop false then ;
: rc-mdata ( e m -- flag ) swap mdata-expr swap resolvable? ;
: rc-proj ( e m -- flag ) swap proj-expr swap resolvable? ;
: rc-yes ( e m -- flag ) 2drop true ;
: rc-no ( e m -- flag ) 2drop false ;
12 ' rc-yes xt-table: resolvables
' rc-no k-mvar resolvables xt-table!       ' rc-app k-app resolvables xt-table!
' rc-binding k-lam resolvables xt-table!   ' rc-binding k-pi resolvables xt-table!
' rc-let k-let resolvables xt-table!       ' rc-mdata k-mdata resolvables xt-table!
' rc-proj k-proj resolvables xt-table!
: resolvable-core ( e m -- flag ) over expr-kind resolvables xt-table@ execute ;
: (resolvable?) ( e m -- flag )
  over has-expr-mvar? 0= if 2drop true exit then
  over shared? 0= if resolvable-core exit then
  2dup mv-rexpr shared-key cache-get if nip nip unbox 0<> exit then
  2dup resolvable-core 1 and box ['] mv-rexpr memo-result unbox 0<> ;
' (resolvable?) is resolvable?

\ ---- pass 2: delayed mvars; fvar i of d bound to the argument n - i - 1 of a
: fid@ ( i fvars -- fid ) swap array-get-core fvar-name ;
: arg@ ( i a -- v ) dup array-size rot - 1- array-get-core ;
: old-of ( fid m -- old ) mv-subst nmap@ if dup inc else 0 box then ;
: old-pair ( fid m -- pair ) over dup inc swap old-of 0 ctor-2 ;
: new-entry ( v m -- o ) over inc dup mv-depth @ swap mv-scope scope-level s-entry ;
: bind1 ( saved i a fvars m -- saved' ) {: i a fvars m :}
  i fvars fid@ m old-pair  i a arg@ m new-entry  i fvars fid@ m subst!  array-push ;
: bind-fvars ( a fvars m -- saved ) {: a fvars m :}
  0 box mk-empty-array-with-capacity  fvars array-size 0 ?do i a fvars m bind1 loop ;
: unbind ( saved m -- ) {: saved m :}
  saved array-size 0 ?do saved i array-get-core dup tl dup inc swap hd m subst! loop
  saved dec ;
: leave-scope ( m -- ) {: m :}
  m mv-scope dup scope-pop scope-level m mv-rscope @ min m mv-rscope ! ;
: pending-value ( d m -- e )
  swap d-pending swap eassign@ option-val 0= if internal-panic-unreachable then ;
: delayed ( e m d -- r ) {: e m d :}
  e m args {: a :}  m mv-scope scope-push  a d d-fvars m bind-fvars {: saved :}
  d m pending-value dup m visit2 swap dec {: v :}  m leave-scope  saved m unbind
  v  a array-size d d-fvars array-size -  a array-cptr apply-beta  v dec a dec d dec ;
: app2 ( e m -- r ) {: e m :}
  e head-mvar ?dup 0= if e m nonmvar exit then
  e m rot delayed-of 0= if e m nonmvar exit then
  {: d :}  d d-pending m resolvable-pending? if e m d delayed exit then
  d d-pending m assignment2 if dec then  d dec e m nonmvar ;

\ ---- pass 2: the visit
: fvar2 ( e m -- r ) over fvar-name swap lookup-fvar if nip exit then dup inc ;
: leaf2 ( e m -- r ) over expr-kind k-fvar = if fvar2 else drop dup inc then ;
: mdata2 ( e m -- r ) over mdata-expr swap visit2 update-mdata ;
: proj2 ( e m -- r ) over proj-expr swap visit2 update-proj ;
: deeper ( m n -- ) swap mv-depth +! ;
: binding2 ( e m -- r ) {: e m :}
  e  e binding-domain m visit2  m 1 deeper  e binding-body m visit2  m -1 deeper
  update-binding ;
: let2 ( e m -- r ) {: e m :}
  e  e let-type m visit2  e let-value m visit2
  m 1 deeper  e let-body m visit2  m -1 deeper  update-let ;
12 ' no-node xt-table: nodes2
' app2 k-app nodes2 xt-table!       ' binding2 k-lam nodes2 xt-table!
' binding2 k-pi nodes2 xt-table!    ' let2 k-let nodes2 xt-table!
' mdata2 k-mdata nodes2 xt-table!   ' proj2 k-proj nodes2 xt-table!
: node2 ( e m -- r ) over expr-kind nodes2 xt-table@ execute ;
: trivial2? ( e m -- flag ) over has-fvar? 0= swap outer? or swap has-expr-mvar? 0= and ;
: hit2 ( e m -- r true | false ) {: m :}
  m mv-depth @ m mv-rscope @ m mv-scope scope-lookup
  if swap m mv-rscope ! true exit then  m mv-rscope ! false ;
: put2 ( e m r -- r' ) {: e m r :}
  r e m mv-depth @ m mv-rscope @ m mv-scope scope-insert ;
\ The node's result with the result scope reset around it (and merged back),
\ stored in the scope cache when shared (not for a variable).
: scoped ( e m shared -- r ) {: e m sh :}  m mv-rscope @ {: rs :}  0 m mv-rscope !
  e local-var? if e m leaf2 else e m 2dup node2 sh if put2 else nip nip then then
  rs m rscope-max ;
: (visit2) ( e m -- r )
  2dup trivial2? if drop dup inc exit then
  over shared? dup if drop 2dup hit2 if nip nip exit then true then scoped ;
' (visit2) is visit2

\ ---- the record and the externs
: mv-new ( mctx -- m )
  /mv allocate if out-of-memory then dup /mv erase tuck mv-mctx !
  0 box mk-empty-array-with-capacity over mv-saved !  dup mv-scope scope-init ;
: mv-caches-free ( m -- )
  dup mv-lcache cache-free  dup mv-cache1 cache-free  dup mv-rexpr cache-free
  dup mv-lift cache-free  mv-origin cache-free ;
: mv-maps-free ( m -- )
  dup mv-norm1 nmap-free  dup mv-norm2 nmap-free  dup mv-subst nmap-free  mv-rpend
  nmap-free ;
\ The record given back: its mctx (when still there), caches, maps, scope cache and the
\ inputs it kept.
: mv-free ( m -- )
  dup mv-mctx @ ?dup if dec then  dup mv-caches-free  dup mv-maps-free
  dup mv-scope scope-free  dup mv-saved @ dec  free drop ;
\ The pair (mctx', r), the mctx moved out of the record (its field cleared).
: mv-pair ( r m -- pair ) mv-mctx dup @ swap off swap 0 ctor-2 ;
: level-run ( l m -- pair ) tuck lvisit swap mv-pair ;
: both-passes ( e m -- r ) {: e m :}
  ['] visit1 m mv-visit !  e m visit1  m mv-delayed @ 0= if exit then
  ['] visit2 m mv-visit !  dup m visit2 swap dec ;
: passes ( e m -- pair ) tuck both-passes swap mv-pair ;
\ x's instantiation by xt ( x m -- pair ) in a record of its own, freed (with its mctx
\ when it is still there) also on a THROW (lib/bounds.fs's finally); x let go after.
: mv-run ( mctx x xt -- pair ) {: x xt :} mv-new x swap xt ['] mv-free finally x dec ;
lf-rt set-current
: instantiate-level-mvars ( mctx l -- pair ) ['] level-run mv-run ;
: instantiate-expr-mvars ( mctx e -- pair ) ['] passes mv-run ;
bridge-close
base !
