\ What LeanForth's stores leave out of an expression and Lean's == asks for: its metadata
\ nodes (Expr.mdata) and the mark of a `have` (a let whose nondep flag is set). The terms
\ under the one and each `have` are noted, and an expression that came out of the stores
\ is asked for a node which may have been one (bridge/ask.fs: Lean's kernel keeps both in
\ what it copies out of a type or a value, but for an mdata at the head of a normal form).
\ Untrusted.
\
\ A term noted is a pattern: its loose bound variables stand for anything, as an
\ instantiation puts anything there, and its universe levels are not looked at. So a node
\ asked about can match by chance: "may have had one"; a parameter alone under its mdata
\ (`@& x` for a bound x) matches everything. A free variable stands for itself. The
\ mdata of a binder's type (`@& Nat`, by far the most) stays the type of a binder, so it
\ is matched with those alone; but Lean's infer_lambda takes the type of a fun's variable
\ out of it (mdatas-of-own), and infer_proj a field's (ask.fs's fields-kept). An mdata
\ around a `fun`, or around one applied, stops Lean's cheap_beta_reduce, so what stands in
\ its place here can be anything: it matches every node.
\
\ Words (lf-bridge), notes a /memo of the caller's, zeroed at first and freed by
\ memo-free; the terms noted are borrowed and must live as long:
\   mdatas-in ( e notes -- )  the term under every mdata node of e noted, and every `have`
\   mdatas-of-own ( e notes -- )  the same for a term whose type is inferred
\   mdata-lost? ( e whnf? notes -- flag )  e has a node that matches a term noted; whnf?
\       true: e itself, a normal form, is not asked about
\
\ Example (n a memo): md n mdatas-in   answer false n mdata-lost? if say-so then
\ Cost: a term is compared with each pattern as a graph: a pair found alike is remembered
\ until the answer (one that is not ends its comparison). State: that memo, alike, one a
\ context, empty between two calls, also after a THROW.

base @ decimal
require ../lib/memo.fs
require ./replace.fs
require ./eq.fs
require ../lib/context.fs

bridge-open
lf-bridge-private set-current
\ ---- Noted: under its hash and whether it is a binder's type (1 or 0; two terms of one
\ hash and use at the next number but one), the term, with that bit.
\ Where e's term is, or the first free place for it.
: noted-at ( e use notes -- use' flag ) {: e u notes :}
  u begin e expr-hash over notes memo@ while
    -2 and e expr-eqv if true exit then 2 + repeat false ;
: note ( e use notes -- ) {: e u notes :}
  2 1 notes memo-once ?room  e u notes noted-at if drop exit then
  e u 1 and or  e expr-hash  rot notes memo! ?room ;
: have? ( e -- flag ) dup expr-kind k-let = if let-nondep 0<> else drop false then ;
: note-node ( e use notes -- ) {: u notes :}
  dup marked? over have? or if peeled u notes note else drop then ;
: two-noted ( e1 e2 notes -- ) {: notes :} 0 notes note-node 0 notes note-node ;
: app-noted ( e notes -- ) >r dup app-fn swap app-arg r> two-noted ;
: binding-noted ( e notes -- ) {: notes :}
  dup binding-domain 1 notes note-node  binding-body 0 notes note-node ;
: let-noted ( e notes -- ) {: e notes :}
  e let-type e let-value notes two-noted  e let-body 0 notes note-node ;
: proj-noted ( e notes -- ) >r proj-expr 0 r> note-node ;
12 ' 2drop xt-table: noting
' app-noted k-app noting xt-table!   ' binding-noted k-lam noting xt-table!
' binding-noted k-pi noting xt-table!   ' let-noted k-let noting xt-table!
' proj-noted k-proj noting xt-table!
: noting-step ( e w -- flag ) walk-s @ over expr-kind noting xt-table@ execute true ;
: var-noted ( e notes -- ) {: notes :} binding-domain 0 notes note-node ;
: fun-step ( e w -- flag )   \ the type of a fun's variable, as a node like any other
  walk-s @ over expr-kind k-lam = if var-noted else 2drop then true ;
: noted-by ( e notes xt -- )
  walk-new walk-nodes walk-partial  tuck walk-s !  walk-each drop ;
lf-bridge set-current
: mdatas-in ( e notes -- ) 2dup 0 swap note-node  ['] noting-step noted-by ;
: mdatas-of-own ( e notes -- ) 2dup mdatas-in  ['] fun-step noted-by ;
lf-bridge-private set-current

\ ---- An expression e that matches the pattern p (e has no mdata).
/memo context-record: alike    \ the pairs found alike
: free-alike ( -- ) alike cache-free ;
' free-alike context-teardown
defer like? ( e p -- flag )
: like-by ( e p xt -- flag ) 2each like? ;
: any-like ( e p -- true ) 2drop true ;
: sort-like ( e p -- flag ) ['] expr-kind 2each = ;
: const-like ( e p -- flag ) ['] const-name 2each name-eq 0<> ;
: fvar-like ( e p -- flag ) ['] fvar-name 2each name-eq 0<> ;
: lit-like ( e p -- flag ) ['] lit-value 2each literal= ;
: app-like ( e p -- flag )
  2dup ['] app-arg like-by if ['] app-fn like-by else 2drop false then ;
: binding-like ( e p -- flag )
  2dup ['] binding-domain like-by if ['] binding-body like-by else 2drop false then ;
: let-like ( e p -- flag )
  2dup ['] let-type like-by 0= if 2drop false exit then
  2dup ['] let-value like-by if ['] let-body like-by else 2drop false then ;
: proj-like ( e p -- flag )
  2dup ['] proj-idx 2each nat-eq if ['] proj-expr like-by else 2drop false then ;
12 ' any-like xt-table: likes
' sort-like k-sort likes xt-table!     ' const-like k-const likes xt-table!
' fvar-like k-fvar likes xt-table!
' app-like k-app likes xt-table!       ' binding-like k-lam likes xt-table!
' binding-like k-pi likes xt-table!    ' let-like k-let likes xt-table!
' lit-like k-lit likes xt-table!       ' proj-like k-proj likes xt-table!
: kinds-like? ( e p -- flag )   \ a loose variable is like anything
  expr-kind dup k-bvar = if 2drop true else swap expr-kind = then ;
: alike! ( e p -- ) {: e p :} 0 box e p alike cache-put ;
: walked-like? ( e p -- flag )
  2dup dup expr-kind likes xt-table@ execute
  if alike! true else 2drop false then ;
:noname ( e p -- flag )
  peeled 2dup kinds-like? 0= if 2drop false exit then
  2dup alike cache-get if drop 2drop true else walked-like? then ;
is like?

\ ---- A node asked about: itself with the terms noted (not the normal form, walk-f), the
\ type of its binder with those noted as one.
: binder-type ( e -- e' | 0 )
  dup expr-kind k-lam k-pi 1+ within if binding-domain else drop 0 then ;
: stops-beta? ( p -- flag ) peeled-spine drop expr-kind k-lam = ;
: node-like? ( e p -- flag ) dup stops-beta? if 2drop true else like? then ;
: matches ( e1|0 e2|0 flag a-addr -- e1|0 e2|0 flag' )
  over if drop exit then nip @
  dup 1 and if 1- over else 2 pick then dup if swap node-like? else nip then ;
: matched? ( e1|0 e2|0 notes -- flag )
  false swap ['] matches swap memo-each nip nip ;
: lost-step ( e w -- flag ) {: e w :}
  w walk-n @ if false exit then
  e dup w walk-f @ <> and  e binder-type  w walk-s @ matched?  dup w walk-n !  0= ;
: lost-in? ( e whnf? notes -- flag ) {: e head? notes :}
  ['] lost-step walk-new walk-nodes walk-partial
  notes over walk-s !  head? if e over walk-f ! then  e swap walk-each ;
lf-bridge set-current
: mdata-lost? ( e whnf? notes -- flag ) ['] lost-in? catch free-alike throw ;
bridge-close
base !
