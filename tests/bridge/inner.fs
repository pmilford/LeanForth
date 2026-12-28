\ Unit tests of the bridge's branches the differential test cannot reach through the externs
\ (src/bridge/): words that Lean's own code never meets in these forms, called directly
\ through the private word list (ADR 0010): the level flags of expr.fs, level.fs's equality of
\ levels of unequal depth under one hash, its order of equal levels and by hash, eq.fs's kinds with no
\ node, lt.fs's name values and shared lists, names.fs's names of one hash (numbers of 2^64 and
\ more hash alike), scope.fs's walk down past several levels, replace.fs's step of no kind and
\ walk without a cache, bvars.fs's indexes past a scalar, and mvars.fs's lift of an unshared node
\ under a binder, a lift's origin, and pass 2 on an unassigned pending mvar. Expected values are
\ the C++'s (docs/development/BRIDGE.md names each rule); each answer is checked by value.
include ../support/heap-watch.fs
include support.fs
include leaks.fs
: lvar ( c-addr u -- l ) lmvar ;   \ before mvars.fs's private lmvar hides it
lf-bridge-private order+
lean' BridgeTest.ctxP constant 'ctx-p
: ex= ( e e' -- flag ) 2dup expr-equal >r dec dec r> 0<> ;
: c-A ( -- e ) s" A" cst ;   : c-B ( -- e ) s" B" cst ;
s" 99999999999999999999" cstr-to-nat constant huge
s" 99999999999999999998" cstr-to-nat constant huge-1
s" 18446744073709551616" cstr-to-nat constant two64
s" 1267650600228229401496703205376" cstr-to-nat constant two100

\ ---- expr.fs: the level flags of an expression and of a level
T{ s" u" param sort has-level-param? -> true }T
T{ s" u" lvar sort has-level-param? -> false }T
T{ s" u" lvar sort has-level-mvar? -> true }T
T{ s" u" param sort has-level-mvar? -> false }T
T{ s" u" param level-has-param? -> true }T
T{ s" u" lvar level-has-param? -> false }T
T{ zero level-has-param? -> false }T

\ ---- level.fs: levels of unequal depth meeting under one hash, equal levels in the order
T{ zero zero zero= -> true }T
T{ s" u" param succ s" u" param succ succ succ= -> false }T
T{ s" u" param s" v" param level-mk-max s" u" param succ s" v" param level-mk-max max= -> false }T
T{ s" u" param dup 0 level-lt? -> false }T          \ the same object
T{ s" u" param s" u" param 0 level-lt? -> false }T  \ equal, two objects
T{ s" u" param s" v" param 0 level-lt? -> true }T   \ the names decide
\ With the hash (quickLt's), equal depth and kind: the hashes decide, the smaller below. Lean
\ hashes u as 2600233236 and v as 689783931, so v is below u, against the names' order.
T{ s" u" param level-hash s" v" param level-hash -> 2600233236 689783931 }T
T{ s" u" param s" v" param true level-lt? s" v" param s" u" param true level-lt? -> false true }T

\ ---- eq.fs: a kind with no comparison, and a panic on a kind with no node
T{ 1 box 2 box atom= -> true }T
T{ 0 0 0 ' bad= catch nip nip nip -> rt-internal-panic }T
\ An application against a non-application along a spine: unequal.
T{ c-A c-B app c-A 0 spine= -> false }T

\ ---- lt.fs: values that are names, lists of one object
: ofname ( n -- v ) >r 2 1 0 alloc-ctor dup 0 r> ctor-set ;
T{ s" a" nm ofname s" b" nm ofname name-v< -> true }T
T{ s" b" nm ofname s" a" nm ofname name-v< -> false }T
T{ 7 box 0 box list-cons dup kvmap< -> false }T

\ ---- names.fs: two names of one hash in one bucket
create m /memo allot  m /memo erase
: n64 ( -- n ) s" a" nm two64 name-mk-num ;
: n100 ( -- n ) s" a" nm two100 name-mk-num ;
T{ 1 box n64 m nmap!  2 box n100 m nmap!  n64 m nmap@ n100 m nmap@ -> 1 box true 2 box true }T
T{ s" b" nm m nmap@ -> false }T
T{ n64 m nmap-of  s" b" nm m nmap-of -> 1 box 0 }T
T{ m nmap-free -> }T

\ ---- scope.fs: an entry whose scopes were all left and entered again, three levels down
create sc /scope allot
sc scope-init
: at-key ( k -- rs r true | rs false ) 0 0 sc scope-lookup ;
: store ( r k rs -- r' ) >r 0 r> sc scope-insert ;
T{ sc scope-push sc scope-push sc scope-push 33 box 7 0 store drop
   sc scope-pop sc scope-pop sc scope-pop sc scope-push sc scope-push sc scope-push 7 at-key -> 0 false }T
T{ sc scope-free -> }T

\ ---- replace.fs: a walk without a cache, a step of no kind
: no-cache? ( -- flag ) 0 c-A ['] noop closure-walk 2dup cached? >r nip walk-free r> ;
T{ no-cache? -> false }T
: closure ( xt -- c ) 1 0 alloc-closure ;
: bad-step ( e -- r ) dec 3 box ;
T{ ' bad-step closure c-A ' find-ext-expr catch nip nip -> rt-internal-panic }T

\ ---- bvars.fs: an index past a scalar (a forged node: expr-mk-bvar refuses one) is lowered by the
\ count of substitutions, and the new bvar of Lean's mkBVar then panics as Lean's mkData does
: forged-big ( -- e ) 0 1 8 alloc-ctor dup 0 huge dup inc ctor-set dup 8 1048575 44 lshift ctor-set-uint64 ;
: inst-big ( -- r ) forged-big c-A expr-instantiate1 ;
T{ ' inst-big catch -> rt-internal-panic }T
\ The walk's start past 32 bits keeps every node.
T{ ' shift-step replacer dup 4294967296 swap walk-s !  3 bv swap below? -> true }T

\ ---- mvars.fs: pass 2's words on a record of their own
: new-m ( -- m ) 'ctx-p execute @ dup inc mv-new ;
T{ c-A 0 new-m lifted c-A ex= -> true }T                       \ lifted by nothing
T{ 5 bv dup 0 new-m lifted = -> true }T                        \ the input itself
T{ 5 bv 2 new-m lifted 7 bv ex= -> true }T                     \ lifted by two
T{ 0 0 0 ' l-none catch nip nip nip -> rt-internal-panic }T
T{ c-A new-m rc-yes -> true }T
: d-of ( c-addr u m -- d ) >r nm r> dassign@ option-val drop ;
: pv-run ( -- ) s" dU" new-m d-of new-m pending-value ;
T{ ' pv-run catch -> rt-internal-panic }T                  \ a pending mvar nothing assigns
T{ s" nope" nm new-m assignment2 -> false }T               \ no assignment
T{ s" nope" nm new-m resolvable-pending? -> false }T
\ A node of a value in the scope of a substitution: its assignment visited, not normalised.
: inside? ( -- flag ) 1 new-m dup >r mv-live ! s" e1" nm r> assignment2 nip ;
T{ inside? -> true }T
\ A lift under a binder of a node nothing else holds: not cached, lifted by one.
: lift-1 ( e -- r ) 1 32 lshift 1 or new-m lift ;
T{ 5 bv c-A app lift-1 6 bv c-A app ex= -> true }T
\ A lift's origin kept once (the second kept out), and a lift of r by k redirected to it: the
\ origin lifted by its amount and k's, when k's cutoff is within its amount; refused past it.
: origin-run ( k -- r true | false ) new-m {: k m :}  c-A dup inc {: r :}
  r 5 bv 2 m origin!  r 9 bv 1 m origin!  r k m redirect ;
T{ 1 32 lshift 1 or origin-run swap 8 bv ex= -> true true }T   \ #5 lifted by 2 + 1
T{ 2 32 lshift 1 or origin-run swap 8 bv ex= -> true true }T   \ the cutoff at the amount
T{ 3 32 lshift 1 or origin-run -> false }T                     \ the cutoff past it
\ A delayed record is only read. The seed's own are constants without a count, so Lean's lookup
\ stands aside for one that answers a record made here (no variables, pending ?p1) and held here.
variable held-d
: fresh-d ( -- d ) mk-empty-array s" p1" nm 0 ctor-2 ;
: held-d@ ( mctx mid -- opt ) dec dec held-d @ dup inc option-some ;
: d-count ( -- n ) ['] get-delayed-mvar-assignment >body im-xt {: a :}  a @ {: old :}
  ['] held-d@ a !  s" d1" nm dup new-m note-delayed dec  old a !  held-d @ rc@ ;
T{ fresh-d held-d ! d-count held-d @ dec -> 1 }T
\ ---- Caches by address (replace.fs, eq.fs, mvars.fs over lib/duo.fs): what a key speaks of,
\ and each value, is held as long as the cache, so that no object made later at its address
\ is taken for it; and all are let go with the record.
: leaf-app ( -- e ) 5 bv c-A app ;
\ A value lifted: held by the test, by the record and as its lift's origin; the lift by the
\ test and the cache; then both by the test alone.
: lift-counts ( -- e# r# e#' r#' ) new-m {: m :}  leaf-app {: e :}  e 2 m lifted {: r :}
  e rc@ r rc@  m mv-free  e rc@ r rc@  e dec r dec ;
T{ lift-counts -> 3 2 1 1 }T
\ The lift of that lift finds its origin by the lift's address: 5 lifted by 2, then by 1.
: lift-again ( -- e ) new-m {: m :}  leaf-app {: e :}  e 2 m lifted {: r :}  e dec
  r 1 m lifted  r dec  m mv-free ;
T{ lift-again 8 bv c-A app ex= -> true }T
\ An assignment written over is kept, its nodes being keys; one left as it was is not.
: unwritten ( a' mid m -- ) 3drop ;
: written-counts ( same? -- a# a#' ) {: same :} new-m {: m :}  leaf-app {: a :}  a inc
  0 m a  same if a dup inc else c-B then  ['] unwritten written dec
  a rc@  m mv-free  a rc@  a dec ;
T{ false written-counts true written-counts -> 2 1 1 1 }T
\ A pass's result under its node: held once by the cache, given counted, let go at the end.
: result-counts ( -- r# r#' r#'' ) new-m {: m :}  leaf-app {: r :}  c-A {: e :}
  e m r ['] mv-cache1 memo-result rc@  e 0 m mv-cache1 cache-get drop rc@
  m mv-free  r rc@  r dec r dec e dec ;
T{ result-counts -> 2 3 2 }T
\ A replaced shared node: one result for its two places, held by the term made of it alone.
variable step-r
: to-b ( e w -- r true | false )
  drop expr-kind k-fvar = if step-r @ dup inc true else false then ;
: twice-same ( -- r# )
  c-B step-r !  s" x" fv dup dup inc app dup ['] to-b replacer walk-replace swap dec
  step-r @ rc@ swap dec  step-r @ dec ;
T{ twice-same -> 3 }T
\ The same node at two depths is two entries: #1 is B's place below a binder, and beside it
\ the variable after B's.
: at-depths ( -- e )
  1 bv {: x :}  x inc  c-A x lam x app {: e :}  e c-B expr-instantiate1  e dec ;
T{ at-depths c-A c-B lam 0 bv app ex= -> true }T
\ Walks and comparisons of terms with shared nodes give their tables back.
: twins ( -- e ) c-A dup inc dup app  dup inc dup app ;   \ (A A) (A A), two shared nodes
: go-on ( e w -- flag ) 2drop true ;
: walk-twins ( -- )
  twins {: e :}  e ['] to-b replacer walk-replace dec  e ['] go-on walked drop  e dec ;
: compare-twins ( -- ) twins twins 2dup expr-eqv drop dec dec ;
T{ ' walk-twins leaked-by ' compare-twins leaked-by -> 0 0 }T
\ ---- Both cells of a key decide (review 2026-12-27-speed-steps-4.md, M1).
: fun ( info -- e ) >r s" x" nm c-A c-B r> expr-mk-lambda ;
: held-twice ( e -- e ) dup inc ;
\ (F a a) and (F c b): a = b; a and c differ in the binder's kind alone, so in no hash.
: pair-second ( -- flag )
  0 fun held-twice 0 fun held-twice 1 fun held-twice {: a b c :}
  c-A a app a app  c-A c app b app  expr-equal 0<> ;
: pair-first ( -- flag )   \ the same, its sides turned
  0 fun held-twice 0 fun held-twice 1 fun held-twice {: a b c :}
  c-A c app b app  c-A a app a app  expr-equal 0<> ;
T{ pair-second pair-first -> false false }T
\ One shared node below a binder and beside it, in both orders.
: two-cutoffs ( -- e ) new-m {: m :} 0 bv 1 bv app dup inc {: s :}
  c-A s lam s app {: e :}  e 2 m lifted ;
T{ two-cutoffs  c-A 0 bv 3 bv app lam  2 bv 3 bv app app ex= -> true }T
: cutoffs-turned ( -- e ) new-m {: m :} 0 bv 1 bv app dup inc {: s :}
  s  c-A s lam app {: e :}  e 2 m lifted ;
T{ cutoffs-turned  2 bv 3 bv app  c-A 0 bv 3 bv app lam app ex= -> true }T
\ A result kept at one depth is not found at another.
: at-two-depths ( -- flag flag ) new-m {: m :} c-A {: e :}  e m c-B put2 drop
  e m hit2 dup if nip then  m 1 deeper  e m hit2 dup if nip then ;
T{ at-two-depths -> true false }T
bye
