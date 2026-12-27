\ The type of a small term as Lean's kernel writes it, with the names, infos, metadata and
\ `have` marks that LeanForth's stores drop (docs/development/BRIDGE.md, "Lean's
\ exceptions and Lean's names"). A guess: whoever uses it asks Lean's ==
\ whether it is the type that the kernel found. Untrusted: it is for Lean's elaborator.
\
\ Words (lf-bridge):
\   guess ( e -- type | 0 )  of a free variable among lctx.fs's locals its declared type,
\       of a constant its type at the levels, of an application the function's type with
\       the argument put in, of a `fun` the forall over its body's, of a let its body's;
\       0 for another term, and when a step of Lean's that is not known here is needed.
\       Nothing is checked. e is borrowed, the type kept (lx-keep).
\   pi-guess ( f -- type | 0 )  the guess for a function that is applied: a type that is
\       no forall is reduced until it is one, as Lean's ensure_pi_core does (reduce.fs);
\       0 when that needs another step, or more than pi-steps
\   guessed ( e xt -- type | 0 )  xt, one of these two, asked anew for names-lent?
\   names-lent? ( -- flag )  the last `guessed` reduced a type. Lean's caches of normal
\       forms find a type by ==, so that of another constant, equal but for its binders'
\       names and kinds, can have given its own (not its mdata, as == compares those)
\   named-as ( answer e|0 -- answer' flag )  answer (owned), or e (borrowed) counted when
\       Lean's == says they are equal: flag true
\   typed-as ( answer e|0 -- answer' flag )  the same but for the mdata in e, a guess:
\       Lean copies that of a constant's type too, as `@&` in `Nat.add`'s
\
\ Example (a build of lctx.fs running, the Environment in kd):
\   answer e guess typed-as if so-it-is-exact then
\
\   names-shared? ( e -- flag )  Lean's cache of types can give a part of e the names of
\       another part: it finds a term by ==, which does not look at the names and kinds of
\       binders, and e (borrowed) has two binders that are equal so and not the same.
\       Each is looked at under variables for the binders around it, as Lean enters
\       them; two of one depth count as one variable. Of more than binders-most
\       different ones: true.
\       The build of lctx.fs must be running, and keeps what is made.
\
\ Recursion: the term's depth. State: two context records: a memo, binders-met,
\ empty between two calls, and the flag type-reduced, which `guessed` sets anew and
\ names-lent? reads after it.

base @ decimal
require ../lib/xt-table.fs
require ../lib/find.fs
require ./lctx.fs
require ./inductive.fs
require ./add-decl.fs
require ./lt.fs
require ./mdata.fs
require ./reduce.fs

bridge-open
lf-bridge set-current
defer guess ( e -- type | 0 )
lf-bridge-private set-current
\ ---- A binder's body under one more local, for its variable.
: let-opened-in ( let -- body ) dup let-name over let-type 0 local+ let-body ;
: fun-opened-in ( fun -- body ) {: e :}
  e binding-name e binding-domain e binding-info local+  e binding-body ;
: opened-in ( binder -- body )
  dup expr-kind k-let = if let-opened-in else fun-opened-in then
  locals# 1- local expr-instantiate1 lx-keep ;

\ ---- The guess.
: local-is? ( e i -- e flag ) local fvar-name over fvar-name name-eq 0<> ;
: local-guess ( fvar -- type | 0 )
  locals# ['] local-is? find-index if local-type else 0 then ;
: const-guess ( const -- type | 0 )
  dup const-name find+ dup if
    cinfo-val dup val-type swap rot const-levels at-levels else nip then ;
cell context-record: type-reduced   \ a flag: names-lent?
1000 constant pi-steps   \ in Mathlib a type shows its forall after a few
\ Lean's ensure_pi_core, which is whnf for a type that is no forall as it stands.
: as-pi ( type|0 -- pi | 0 )
  pi-steps 0 do
    dup if dup pi? else true then if unloop exit then
    true type-reduced !  ['] find+ head-reduced
  loop drop 0 ;
lf-bridge set-current
: pi-guess ( f -- pi | 0 ) guess as-pi ;
: guessed ( e xt -- type | 0 ) false type-reduced ! execute ;
: names-lent? ( -- flag ) type-reduced @ ;
lf-bridge-private set-current
: app-guess ( app -- type | 0 )
  dup app-fn pi-guess dup
  if binding-body swap app-arg expr-instantiate1 lx-keep else nip then ;
\ Lean's infer_lambda and infer_let: cheap_beta_reduce once, after the last binder of
\ that kind.
: last-beta ( type|0 body kind -- type'|0 )
  swap expr-kind = if exit then  dup if cheap-beta then ;
: fun-guess ( fun -- type | 0 )
  dup opened-in guess  swap binding-body k-lam last-beta
  dup if locals# 1- 1 ['] expr-mk-forall close then  last-local-gone ;
\ (Lean keeps a let around a type that uses its variable: no guess.)
: free-of-last ( type -- type | 0 )
  dup locals# 1- 1 abstracted lx-keep has-loose-bvars? if drop 0 then ;
: let-guess ( let -- type | 0 )
  dup opened-in guess  swap let-body k-let last-beta
  dup if free-of-last then
  last-local-gone ;
: no-guess ( e -- 0 ) drop 0 ;
12 ' no-guess xt-table: guesses
' local-guess k-fvar guesses xt-table!   ' const-guess k-const guesses xt-table!
' app-guess k-app guesses xt-table!   ' fun-guess k-lam guesses xt-table!
' let-guess k-let guesses xt-table!
:noname ( e -- type | 0 ) peeled dup expr-kind guesses xt-table@ execute ; is guess

\ ---- names-shared?
/memo context-record: binders-met
: met-free ( -- ) binders-met memo-free ;
' met-free context-teardown
256 constant binders-most   \ each costs a walk of its body
defer names-met? ( e -- flag )
: body-met? ( binder -- flag ) opened-in names-met? last-local-gone ;
: parts-met? ( binder -- flag )
  dup expr-kind k-let = if
    dup let-type names-met? if drop true exit then  dup let-value names-met?
  else dup binding-domain names-met? then
  if drop true else body-met? then ;
\ One met before is not looked into again, nor does Lean.
: binder-met? ( binder -- flag )
  binders-met memo-count binders-most = if drop true exit then
  dup 0 binders-met noted-at if
    over expr-hash swap binders-met memo@ drop expr-equal 0= exit then
  drop  dup 0 binders-met note  parts-met? ;
: names-step ( e w -- flag ) {: e w :}
  w walk-n @ if false exit then
  e expr-kind k-lam k-let 1+ within if e binder-met? w walk-n ! false else true then ;
:noname ( e -- flag ) ['] names-step walked ;
is names-met?
lf-bridge set-current
: names-shared? ( e -- flag ) ['] names-met? catch met-free throw ;
: as-equal ( answer e e' -- answer' flag )   \ e, when e' is what the answer is
  {: a e e' :} a e' expr= if e counted a dec true else a false then ;
: named-as ( answer e|0 -- answer' flag ) dup if dup as-equal then ;
: typed-as ( answer e|0 -- answer' flag ) dup if dup unmarked as-equal then ;
bridge-close
base !
