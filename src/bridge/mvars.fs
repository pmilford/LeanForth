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
  field: mv-args        \ pass 2: the arguments and fvars being bound
  field: mv-fvars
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
: save ( x m -- ) >r dup inc r@ mv-saved @ swap array-push r> mv-saved ! ;
: pass-visit ( e m -- r ) dup mv-visit @ execute ;
\ ---- the MetavarContext, through Lean's functions (arguments counted for them)
: ctx+ ( mid m -- mctx mid ) mv-mctx @ dup inc swap dup inc ;
: lassign@ ( mid m -- opt ) ctx+ get-lmvar-assignment ;
: eassign@ ( mid m -- opt ) ctx+ get-mvar-assignment ;
: dassign@ ( mid m -- opt ) ctx+ get-delayed-mvar-assignment ;
: assigned ( x mid m xt -- ) >r >r dup inc swap dup inc r@ mv-mctx @ -rot r> r> swap >r execute r> mv-mctx ! ;
: lassign! ( l mid m -- ) ['] assign-lmvar assigned ;
: eassign! ( e mid m -- ) ['] assign-mvar assigned ;
: d-fvars ( d -- a ) 0 ctor-get ;
: d-pending ( d -- mid ) 1 ctor-get ;
\ a visited to a': a kept and mid assigned a' (by xt) when they differ; a let go.
: written ( mid m a a' xt -- a' )
  >r 2dup <> if over 3 pick save dup 4 pick 4 pick r@ execute then r> drop swap dec nip nip ;
: shared-key ( e memo -- e 0 memo ) 0 swap ;

\ ---- levels
defer lvisit ( l m -- r )
: lsucc ( l m -- r ) over level-arg swap lvisit update-succ ;
: lmax ( l m -- r ) over level-arg over lvisit >r over level-rhs swap lvisit r> swap update-max ;
: lnone ( l m -- r ) 2drop internal-panic-unreachable 0 ;   \ zero or param (or not a level)
6 ' lnone xt-table: lnodes
' lsucc 1 lnodes xt-table!   ' lmax 2 lnodes xt-table!   ' lmax 3 lnodes xt-table!
: lnode ( l m -- r ) over level-kind lnodes xt-table@ execute ;
: lmvar ( l m -- r )
  over 0 ctor-get over lassign@ option-val 0= if drop dup inc exit then
  dup level-has-mvar? 0= if nip nip exit then
  rot 0 ctor-get -rot 2dup swap lvisit ['] lassign! written ;
: (lvisit) ( l m -- r )
  over level-has-mvar? 0= if drop dup inc exit then over level-kind 5 = if lmvar exit then
  over shared? 0= if lnode exit then
  2dup mv-lcache shared-key cache-get if nip nip exit then
  2dup lnode dup 2swap mv-lcache shared-key cache-put ;
' (lvisit) is lvisit
\ map_reuse of lvisit: the last level first; the list itself when none changed.
: lmap ( ls m -- ls' flag )
  over scalar? if drop dup inc false exit then
  over tl over recurse >r >r over hd swap lvisit
  2dup swap hd <> r> swap r> or if rot drop 1 ctor-2 true exit then
  dec dec dup inc false ;

\ ---- applications, shared by the passes
\ A non-mvar application: its argument, then its function (an application
\ again down the spine, not cached), rebuilt.
: nonmvar ( e m -- r )
  over app-arg over pass-visit >r over app-fn dup app? if swap recurse else swap pass-visit then r> update-app ;
\ The visited arguments of the spine, the last first (an Array).
: args ( e m -- a )
  0 box mk-empty-array-with-capacity -rot
  begin over app? while over app-arg over pass-visit >r rot r> array-push -rot swap app-fn swap repeat 2drop ;
\ f' (consumed) applied to the arguments (consumed), beta-reduced.
: beta-args ( f' a -- r ) 2dup dup array-size swap array-cptr apply-beta >r dec dec r> ;
: head-mvar ( e -- mid | 0 ) get-app-fn dup expr-kind k-mvar = if mvar-name else drop 0 then ;

\ ---- pass 1
defer visit1 ( e m -- r )
: assignment1 ( mid m -- a true | false )
  2dup eassign@ option-val 0= if 2drop false exit then
  dup has-mvar? 0= if nip nip true exit then
  2 pick 2 pick mv-norm1 nmap@ if drop nip nip true exit then
  1 box 3 pick 3 pick mv-norm1 nmap! 2dup swap visit1 ['] eassign! written true ;
\ A delayed-assigned mvar's pending mvar assigned (and normalised): pass 2 needed.
: note-delayed ( mid m -- )
  tuck dassign@ option-val 0= if drop exit then dup d-pending dup inc swap dec
  dup >r over assignment1 r> dec if dec true swap mv-delayed ! else drop then ;
: app1 ( e m -- r )
  over head-mvar ?dup 0= if nonmvar exit then
  dup 2 pick assignment1 if nip -rot args beta-args exit then over note-delayed nonmvar ;
: mvar1 ( e m -- r )
  over mvar-name over assignment1 if nip nip exit then over mvar-name swap note-delayed dup inc ;
: sort1 ( e m -- r ) over sort-level swap lvisit update-sort ;
: const1 ( e m -- r ) over const-levels swap lmap drop update-const ;
: mdata1 ( e m -- r ) over mdata-expr swap visit1 update-mdata ;
: proj1 ( e m -- r ) over proj-expr swap visit1 update-proj ;
: binding1 ( e m -- r )
  over binding-domain over visit1 >r over binding-body swap visit1 r> swap update-binding ;
: let1 ( e m -- r )
  over let-type over visit1 >r over let-value over visit1 >r over let-body swap visit1
  r> r> swap rot update-let ;
: none1 ( e m -- r ) 2drop internal-panic-unreachable 0 ;
12 ' none1 xt-table: nodes1
' sort1 k-sort nodes1 xt-table!     ' const1 k-const nodes1 xt-table!
' app1 k-app nodes1 xt-table!       ' binding1 k-lam nodes1 xt-table!
' binding1 k-pi nodes1 xt-table!    ' let1 k-let nodes1 xt-table!
' mdata1 k-mdata nodes1 xt-table!   ' proj1 k-proj nodes1 xt-table!
: node1 ( e m -- r ) over expr-kind nodes1 xt-table@ execute ;
: (visit1) ( e m -- r )
  over has-mvar? 0= if drop dup inc exit then over expr-kind k-mvar = if mvar1 exit then
  over shared? 0= if node1 exit then
  2dup mv-cache1 shared-key cache-get if nip nip exit then
  2dup node1 dup 2swap mv-cache1 shared-key cache-put ;
' (visit1) is visit1

\ ---- lift_fn: k is cutoff * 2^32 + amount
defer lift ( e k m -- r )
: cutoff ( k -- c ) 32 rshift ;
: amount ( k -- a ) $ffffffff and ;
: under ( k -- k' ) 1 32 lshift + ;
: lift-bvar ( e k -- r ) amount box swap bvar-idx swap nat-add expr-mk-bvar ;
: origin@ ( e m -- o a true | false ) mv-origin shared-key memo@ dup if drop dup hd swap tl unbox true then ;
: origin! ( r e a m -- )
  >r 2 pick 0 r@ mv-origin memo-at if r> drop 2drop drop exit then
  box swap dup inc swap 0 ctor-2 tuck swap 0 r> mv-origin cache-put dec ;
\ A lift of a lift: the origin lifted by the sum (when the cutoff allows).
: redirect ( e k m -- r true | false )
  2 pick likely-shared? 0= if 3drop false exit then
  2 pick over origin@ 0= if 3drop false exit then
  3 pick cutoff over u> if 2drop 3drop false exit then
  3 pick amount + $ffffffff and rot lift nip nip true ;
: l-mdata ( e k m -- r ) >r over mdata-expr swap r> lift update-mdata ;
: l-proj ( e k m -- r ) >r over proj-expr swap r> lift update-proj ;
: l-app ( e k m -- r ) 2>r dup app-fn 2r@ lift over app-arg 2r> lift update-app ;
: l-binding ( e k m -- r )
  2>r dup binding-domain 2r@ lift over binding-body 2r> >r under r> lift update-binding ;
: l-let ( e k m -- r )
  2>r dup let-type 2r@ lift over let-value 2r@ lift 2 pick let-body 2r> >r under r> lift update-let ;
: l-none ( e k m -- r ) 3drop internal-panic-unreachable 0 ;
12 ' l-none xt-table: lifts
' l-mdata k-mdata lifts xt-table!   ' l-proj k-proj lifts xt-table!   ' l-app k-app lifts xt-table!
' l-binding k-lam lifts xt-table!   ' l-binding k-pi lifts xt-table!  ' l-let k-let lifts xt-table!
: lift-node ( e k m -- r ) 2 pick expr-kind lifts xt-table@ execute ;
: lift-cached? ( e k -- flag ) cutoff 0= swap likely-shared? or ;
: lift-origin ( e k m r -- r )
  2 pick cutoff if nip nip nip exit then dup >r swap >r -rot amount r> origin! r> ;
\ r cached under (e, k), e kept to the end: lift_fn's m_cache and m_saved.
: lift-remember ( e k m r -- e k m r ) {: e k m r :} e m save  r e k m mv-lift cache-put  e k m r ;
: lift-cache ( e k m -- r )
  3dup mv-lift cache-get if >r 3drop r> exit then  3dup lift-node lift-remember lift-origin ;
: (lift) ( e k m -- r )
  over cutoff 3 pick loose-bvar-range u< 0= if 2drop dup inc exit then
  2 pick expr-kind k-bvar = if drop lift-bvar exit then
  3dup redirect if >r 3drop r> exit then
  2 pick 2 pick lift-cached? if lift-cache else lift-node then ;
' (lift) is lift
: lifted ( e amount m -- r ) over 0= if 2drop dup inc exit then lift ;

\ ---- pass 2: the fvar substitution
: s-entry ( v depth scope -- o )
  2>r 0 1 16 alloc-ctor tuck 0 rot ctor-set dup 8 2r@ drop ctor-set-uint64 dup 16 2r> nip ctor-set-uint64 ;
: s-value ( o -- v ) 0 ctor-get ;
: s-depth ( o -- n ) 8 ctor-get-uint64 ;
: s-scope ( o -- n ) 16 ctor-get-uint64 ;
: outer? ( m -- flag ) mv-live @ 0= ;
: present-in? ( fid m -- flag ) mv-subst nmap@ dup if nip then ;
\ x (box 0: none) for fid, the count of entries kept.
: subst! ( x fid m -- )
  2dup present-in? >r 2dup 2>r mv-subst nmap! 2r> tuck present-in? r> swap - swap mv-live +! ;
: rscope-max ( n m -- ) mv-rscope dup @ rot max swap ! ;
: lookup-fvar ( fid m -- v true | false )
  tuck mv-subst nmap@ 0= if drop false exit then dup s-scope 2 pick rscope-max
  over mv-depth @ over s-depth - ?dup 0= if nip s-value dup inc true exit then
  swap s-value swap rot lifted true ;
defer visit2 ( e m -- r )
: assignment2 ( mid m -- a true | false )
  2dup eassign@ option-val 0= if 2drop false exit then
  over outer? 0= if tuck swap visit2 swap dec nip true exit then
  2 pick 2 pick mv-norm2 nmap@ if drop nip nip true exit then
  1 box 3 pick 3 pick mv-norm2 nmap! 2dup swap visit2 ['] eassign! written true ;

\ ---- pass 2: resolvability
defer resolvable? ( e m -- flag )
: pend! ( state pend m -- ) >r swap 1+ box swap r> mv-rpend nmap! ;
: resolvable-pending? ( pend m -- flag )
  2dup mv-rpend nmap@ if nip nip unbox 2 = exit then
  0 2 pick 2 pick pend!
  2dup eassign@ option-val 0= if 2 -rot pend! false exit then
  dup 2 pick resolvable? swap dec dup >r if 1 else 2 then -rot pend! r> ;
: both? ( e m xt1 xt2 -- flag )
  >r >r 2dup swap r> execute swap resolvable? if swap r> execute swap resolvable? else r> drop 2drop false then ;
: args-resolvable? ( e m -- flag )
  begin over app? while over app-arg over resolvable? 0= if 2drop false exit then swap app-fn swap repeat
  2drop true ;
: short? ( e d -- flag ) d-fvars array-size swap app-args# > ;
: rc-delayed ( e m mid -- flag )
  over dassign@ option-val 0= if 2drop false exit then
  2 pick over short? if dec 2drop false exit then
  dup d-pending 2 pick resolvable-pending? swap dec 0= if 2drop false exit then args-resolvable? ;
: rc-app ( e m -- flag )
  over head-mvar ?dup if rc-delayed exit then ['] app-fn ['] app-arg both? ;
: rc-binding ( e m -- flag ) ['] binding-domain ['] binding-body both? ;
: rc-let ( e m -- flag )
  2dup ['] let-type ['] let-value both? if swap let-body swap resolvable? else 2drop false then ;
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
  over has-expr-mvar? 0= if 2drop true exit then over shared? 0= if resolvable-core exit then
  2dup mv-rexpr shared-key cache-get if nip nip unbox 0<> exit then
  2dup resolvable-core dup >r 1 and box -rot mv-rexpr shared-key cache-put r> ;
' (resolvable?) is resolvable?

\ ---- pass 2: delayed mvars
: fid@ ( i m -- fid ) mv-fvars @ swap array-get-core fvar-name ;
: arg@ ( i m -- v ) mv-args @ dup array-size rot - 1- array-get-core ;
: old-of ( fid m -- old ) mv-subst nmap@ if dup inc else 0 box then ;
: old-pair ( i m -- pair ) tuck fid@ dup inc tuck swap old-of 0 ctor-2 ;
: new-entry ( i m -- o ) tuck arg@ dup inc over mv-depth @ rot mv-scope scope-level s-entry ;
: bind1 ( saved i m -- saved' ) 2dup old-pair >r 2dup new-entry -rot tuck fid@ swap subst! r> array-push ;
: bind-fvars ( m -- saved )
  0 box mk-empty-array-with-capacity over mv-fvars @ array-size 0 ?do i 2 pick bind1 loop nip ;
: unbind ( saved m -- )
  over array-size 0 ?do over i array-get-core dup tl dup inc swap hd 2 pick subst! loop drop dec ;
: leave-scope ( m -- ) dup mv-scope dup scope-pop scope-level over mv-rscope @ min swap mv-rscope ! ;
: pending-value ( d m -- e ) swap d-pending swap eassign@ option-val 0= if internal-panic-unreachable then ;
: delayed ( e m d -- r )
  >r tuck args 2dup swap mv-args ! r@ d-fvars 2 pick mv-fvars !
  over mv-scope scope-push over bind-fvars
  r@ 3 pick pending-value dup 4 pick visit2 swap dec
  3 pick leave-scope swap 3 pick unbind
  over array-size r@ d-fvars array-size - 2 pick array-cptr >r >r dup r> r> apply-beta
  swap dec swap dec nip r> dec ;
: app2 ( e m -- r )
  over head-mvar ?dup 0= if nonmvar exit then
  over dassign@ option-val 0= if nonmvar exit then
  2 pick over short? if dec nonmvar exit then
  dup d-pending 2 pick resolvable-pending? if delayed exit then
  dup d-pending 2 pick assignment2 if dec then dec nonmvar ;

\ ---- pass 2: the visit
: fvar2 ( e m -- r ) over fvar-name swap lookup-fvar if nip exit then dup inc ;
: leaf2 ( e m -- r ) over expr-kind k-fvar = if fvar2 else drop dup inc then ;
: mdata2 ( e m -- r ) over mdata-expr swap visit2 update-mdata ;
: proj2 ( e m -- r ) over proj-expr swap visit2 update-proj ;
: deeper ( m n -- ) swap mv-depth +! ;
: binding2 ( e m -- r )
  over binding-domain over visit2 >r dup 1 deeper over binding-body over visit2 swap -1 deeper
  r> swap update-binding ;
: let2 ( e m -- r )
  over let-type over visit2 >r over let-value over visit2 >r
  dup 1 deeper over let-body over visit2 swap -1 deeper r> r> swap rot update-let ;
12 ' none1 xt-table: nodes2
' app2 k-app nodes2 xt-table!       ' binding2 k-lam nodes2 xt-table!
' binding2 k-pi nodes2 xt-table!    ' let2 k-let nodes2 xt-table!
' mdata2 k-mdata nodes2 xt-table!   ' proj2 k-proj nodes2 xt-table!
: node2 ( e m -- r ) over expr-kind nodes2 xt-table@ execute ;
: trivial2? ( e m -- flag ) over has-fvar? 0= swap outer? or swap has-expr-mvar? 0= and ;
: hit2 ( e m -- r true | false )
  >r r@ mv-depth @ r@ mv-rscope @ r@ mv-scope scope-lookup
  if swap r> mv-rscope ! true else r> mv-rscope ! false then ;
: put2 ( e m r -- r' ) -rot >r r@ mv-depth @ r@ mv-rscope @ r> mv-scope scope-insert ;
\ The node's result with the result scope reset around it (and merged back),
\ stored in the scope cache when shared (not for a variable).
: scoped ( e m shared -- r )
  over >r over mv-rscope @ >r 0 2 pick mv-rscope !
  >r over local-var? if leaf2 r> drop else 2dup node2 r> if put2 else nip nip then then
  r> r> rscope-max ;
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
  dup mv-norm1 nmap-free  dup mv-norm2 nmap-free  dup mv-subst nmap-free  mv-rpend nmap-free ;
\ The record given back: its mctx (when still there), caches, maps, scope cache and the
\ inputs it kept.
: mv-free ( m -- )
  dup mv-mctx @ ?dup if dec then  dup mv-caches-free  dup mv-maps-free
  dup mv-scope scope-free  dup mv-saved @ dec  free drop ;
\ The pair (mctx', r), the mctx moved out of the record (its field cleared).
: mv-pair ( r m -- pair ) mv-mctx dup @ swap off swap 0 ctor-2 ;
: level-run ( l m -- pair ) tuck lvisit swap mv-pair ;
: both-passes ( e m -- r )
  ['] visit1 over mv-visit ! tuck visit1 over mv-delayed @ 0= if nip exit then
  ['] visit2 2 pick mv-visit ! tuck swap visit2 swap dec ;
: passes ( e m -- pair ) tuck both-passes swap mv-pair ;
\ x's instantiation by xt ( x m -- pair ) in a record of its own, freed (with its mctx
\ when it is still there) also on a THROW (lib/bounds.fs's finally); x let go after.
: mv-run ( mctx x xt -- pair ) {: x xt :} mv-new x swap xt ['] mv-free finally x dec ;
lf-rt set-current
: instantiate-level-mvars ( mctx l -- pair ) ['] level-run mv-run ;
: instantiate-expr-mvars ( mctx e -- pair ) ['] passes mv-run ;
bridge-close
base !
