\ Unit tests of src/bridge/mvars.fs: instantiate-level-mvars and instantiate-expr-mvars on
\ the metavariable contexts of BridgeTest.ctx (tests/bridge/fixtures/Bridge.lean; bit 0
\ assigns ?c): results, write-backs, the input given back itself, counts (every block
\ freed), a malformed node's panic with the record freed, and every heap allocation of a
\ call refused in turn (each run the answer or the out-of-memory panic, never another).
\ Lean's own results for these contexts are in the differential test (run-bridge.py).
include ../support/heap-watch.fs
include support.fs
lean' BridgeTest.ctx constant 'ctx
: ctx ( k -- mctx ) box 'ctx execute ;
: c-A ( -- e ) s" A" cst ;   : c-B ( -- e ) s" B" cst ;
: split ( pair -- mctx x ) dup 0 ctor-get dup inc over 1 ctor-get dup inc rot dec ;
: ex= ( e e' -- flag ) 2dup expr-equal >r dec dec r> 0<> ;
: lv= ( l l' -- flag ) 2dup level-eq >r dec dec r> 0<> ;
: f-of ( x -- e ) s" f" cst swap app ;
\ Expected values: f (g c0) (g c0), and P (S A) c-B (S A) (g c0).
: g-c0 ( -- e ) s" g" cst s" c0" cst app ;
: a-value ( -- e ) g-c0 f-of g-c0 app ;
: s-of ( x -- e ) s" S" cst swap app ;
: d1-value ( -- e ) s" P" cst c-A s-of app c-B app c-A s-of app g-c0 app ;
: d1-AB ( -- e ) s" d1" mv c-A app c-B app ;
\ The level ?u gives succ (max ?w (succ 0)) in every context with ?w unassigned.
: u-value ( -- l ) s" w" lmvar zero succ level-mk-max succ ;
: assignment ( mctx c-addr u xt -- x ) >r nm r> execute option-val 0= abort" no assignment" ;

\ ---- levels
T{ 0 ctx s" u" lmvar instantiate-level-mvars split u-value lv= swap dec -> true }T
T{ 0 ctx s" u" lmvar instantiate-level-mvars split dec
   s" u" ' get-lmvar-assignment assignment u-value lv= -> true }T
: same-level ( k l -- flag ) dup inc >r ctx r@ instantiate-level-mvars split dup r@ = >r dec dec r> r> dec ;
T{ 0 s" p" param same-level -> true }T          \ no mvar: itself
T{ 0 s" zz" lmvar same-level -> true }T         \ unassigned: itself
T{ 0 zero same-level -> true }T
T{ 0 s" u" lmvar same-level -> false }T
T{ 0 ctx s" u" lmvar dup dup inc level-mk-max instantiate-level-mvars split u-value lv= swap dec -> true }T

\ ---- expressions: direct, delayed, unassigned, write-back
T{ 1 ctx s" a" mv instantiate-expr-mvars split a-value ex= swap dec -> true }T
T{ 1 ctx d1-AB instantiate-expr-mvars split d1-value ex= swap dec -> true }T
: same-expr ( k e -- flag ) dup inc >r ctx r@ instantiate-expr-mvars split dup r@ = >r dec dec r> r> dec ;
T{ 0 s" z" mv same-expr -> true }T
T{ 0 s" x" fv same-expr -> true }T
T{ 0 d1-AB same-expr -> true }T                 \ ?c unassigned: d1 not resolvable
T{ 1 d1-AB same-expr -> false }T
\ Context 0: d1 stays, its pending value normalised and written back.
: p1-value ( -- e )
  s" P" cst s" x" fv s-of app s" y" fv app s" x" fv s-of app s" g" cst s" c" mv app app ;
T{ 0 ctx d1-AB instantiate-expr-mvars split dec
   s" p1" ' get-mvar-assignment assignment p1-value ex= -> true }T
\ Stack effects.
T{ 1 ctx s" a" mv ' instantiate-expr-mvars rs-checked split dec dec -> }T
T{ 0 ctx s" u" lmvar ' instantiate-level-mvars rs-checked split dec dec -> }T

\ ---- a lift of a lifted value (the review's H1): in BridgeTest.ctxP, ?dA's x is F z, its
\ pending value fun w => ?dB (G x) and ?dB's fun v => y, so that y's value G (F #1) is lifted
\ again under v; pinned Lean gives fun z w v => G (F #2) (bridge.expected's line pm 0).
lean' BridgeTest.ctxP constant 'ctx-p
: ctx-p ( -- mctx ) 'ctx-p execute @ dup inc ;   \ a constant's word gives its cell
: ex~ ( e e' -- flag ) 2dup expr-eqv >r dec dec r> 0<> ;
: c-T ( -- e ) s" T" cst ;
: f-z ( i -- e ) s" F" cst swap bv app ;
T{ ctx-p c-T s" dA" mv 0 f-z app lam instantiate-expr-mvars split swap dec
   c-T c-T c-T s" G" cst 2 f-z app lam lam lam ex~ -> true }T

\ ---- every block given back (the inputs, the record, its caches and the pair)
: blocks-after ( xt -- n ) live-blocks @ >r execute live-blocks @ r> - ;
: run-a ( -- ) 1 ctx s" a" mv instantiate-expr-mvars dec ;
: run-d1 ( -- ) 1 ctx d1-AB instantiate-expr-mvars dec ;
: run-u ( -- ) 0 ctx s" u" lmvar dup dup inc level-mk-max instantiate-level-mvars dec ;
run-a run-d1 run-u    \ first runs: Lean's constants made once
T{ ' run-a blocks-after -> 0 }T
T{ ' run-d1 blocks-after -> 0 }T
T{ ' run-u blocks-after -> 0 }T

\ ---- malformed: a bvar whose data claims an mvar, a level zero that does (the record freed)
: forged-bvar ( -- e ) 0 1 8 alloc-ctor dup 0 0 box ctor-set dup 8 1 41 lshift ctor-set-uint64 ;
: forged-zero ( -- l ) 0 0 8 alloc-ctor dup 0 1 32 lshift ctor-set-uint64 ;
T{ 0 ctx forged-bvar ' instantiate-expr-mvars catch nip nip -> rt-internal-panic }T
T{ 0 ctx forged-zero ' instantiate-level-mvars catch nip nip -> rt-internal-panic }T
: bad-run ( -- ) 0 ctx forged-bvar dup >r ['] instantiate-expr-mvars catch drop 2drop r> dec ;
bad-run
T{ ' bad-run blocks-after -> 0 }T

\ ---- each allocation refused in turn (heap-throw-sweep): the answer or the out-of-memory
\ panic, never another; the counts are the calls' allocations (2026-12-19). Inputs and
\ answers are made before the sweeps.
variable in-ctx  variable in-e  variable in-want
: inst-run ( -- e ) in-ctx @ dup inc in-e @ dup inc instantiate-expr-mvars split swap dec ;
: inst-ok? ( e -- flag ) dup in-want @ expr-equal swap dec 0<> ;
: swept ( mctx e want -- fulls bad )
  in-want ! in-e ! in-ctx ! ['] inst-run ['] inst-ok? rt-internal-panic heap-throw-sweep ;
T{ 1 ctx d1-AB d1-value swept -> 11 0 }T
\ ?dF: lift_fn's cache, its origins and its redirect (BridgeTest.ctxP; bridge.expected's pm 29).
c-T s" dF" mv 0 f-z app lam constant df-in
ctx-p df-in dup inc instantiate-expr-mvars split swap dec constant df-want
T{ ctx-p df-in df-want swept -> 17 0 }T
bye
