\ The type of a small term as Lean's kernel writes it, with the names, infos, metadata and
\ `have` marks that LeanForth's stores drop (docs/development/BRIDGE.md, "Lean's
\ exceptions and Lean's names"). A guess: whoever uses it asks Lean's ==
\ whether it is the type that the kernel found. Untrusted: it is for Lean's elaborator.
\
\ Words (lf-bridge):
\   guess ( e -- type | 0 )  of a free variable among lctx.fs's locals its declared type,
\       of a constant its type at the levels, of an application the function's type with
\       the argument put in, while it is a visible forall, of a `fun` the forall over its
\       body's; 0 for another term. Nothing is checked. e is borrowed, the type kept
\       (lx-keep).
\   named-as ( answer e|0 -- answer' flag )  answer (owned), or e (borrowed) counted when
\       Lean's == says they are equal: flag true
\   typed-as ( answer e|0 -- answer' flag )  the same but for the mdata in e, a guess:
\       Lean copies that of a constant's type too, as `@&` in `Nat.add`'s
\
\ Example (a build of lctx.fs running, the Environment in kd):
\   answer e guess typed-as if so-it-is-exact then
\
\ Recursion: the term's depth. State: none of its own.

base @ decimal
require ../lib/xt-table.fs
require ../lib/find.fs
require ./lctx.fs
require ./inductive.fs
require ./add-decl.fs
require ./lt.fs

bridge-open
lf-bridge set-current
defer guess ( e -- type | 0 )
lf-bridge-private set-current
: local-is? ( e i -- e flag ) local fvar-name over fvar-name name-eq 0<> ;
: local-guess ( fvar -- type | 0 )
  locals# ['] local-is? find-index if local-type else 0 then ;
: const-guess ( const -- type | 0 )
  dup const-name find+ dup if
    cinfo-val dup val-type swap rot const-levels at-levels else nip then ;
: app-guess ( app -- type | 0 )
  dup app-fn guess dup if dup pi? else false then
  if binding-body swap app-arg expr-instantiate1 lx-keep else 2drop 0 then ;
: fun-guess ( fun -- type | 0 )
  locals# {: e k :}
  e binding-name e binding-domain e binding-info local+
  e binding-body k local expr-instantiate1 lx-keep guess
  dup if k 1 ['] expr-mk-forall close then  last-local-gone ;
: no-guess ( e -- 0 ) drop 0 ;
12 ' no-guess xt-table: guesses
' local-guess k-fvar guesses xt-table!   ' const-guess k-const guesses xt-table!
' app-guess k-app guesses xt-table!   ' fun-guess k-lam guesses xt-table!
:noname ( e -- type | 0 ) peeled dup expr-kind guesses xt-table@ execute ; is guess
lf-bridge set-current
: as-equal ( answer e e' -- answer' flag )   \ e, when e' is what the answer is
  {: a e e' :} a e' expr= if e counted a dec true else a false then ;
: named-as ( answer e|0 -- answer' flag ) dup if dup as-equal then ;
: typed-as ( answer e|0 -- answer' flag ) dup if dup unmarked as-equal then ;
bridge-close
base !
