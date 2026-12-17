\ Lean 4.35.0's canonicalizer (src/lean/Lean/Meta/Canonicalizer.lean:
\ mkKey and canon); its first caller is by-omega's atoms (omega/linear.fs,
\ OmegaM.lean's lookup). A term's class is its key, a hash that passes
\ over what instances may change: a constant's universe levels, an
\ application's implicit, instance and proof arguments (getFunInfo),
\ binder names and kinds. canon gives back the newest recorded term of
\ the class that is definitionally equal at instances transparency, else
\ records the term and gives it back.
\ - lf-canon ( e seen -- e' seen' ): seen a run (lib/runs.fs) of the terms
\   recorded so far, the newest first (0 at first; Lean's keyToExprs, each
\   key's list newest first). The caller keeps seen across its own
\   backtracking, as OmegaM's commitWhen keeps CanonM's state.
\ - lf-canon-key= ( a b -- flag ): whether a and b have the same key.
\ The key, as mkKey builds it: a sort, a free or bound variable, a
\ literal or a metavariable hashes the term itself; a constant its name;
\ an application mixes its head's key with each argument's that is
\ explicit and no proof (every one past the head's parameters, and every
\ one of a head that is a bound variable); a binder (lambda or pi) mixes
\ its type's and its body's keys, a let its value's and its body's; an
\ annotation is passed over. Keys are compared as the trees of mixes they
\ are: two terms whose 64-bit hashes collide by chance, which Lean would
\ put in one class, are not; a projection mixes its structure's key into
\ its leaf, compared by alpha-equivalence (its structure's name and its
\ index), where Lean's hash mixes the index alone.
\ Example: Nat.cast n under two instance paths has one key, so the
\ second's canon is the first when the instances unfold to the same.
\ Throws as meta-must.fs's words do (unsupported where getFunInfo or
\ isDefEq is). Untrusted: canon only chooses which of two equal terms
\ stands for both. State: none of its own (the caller holds seen).

require ./meta-must.fs
require ./meta-config.fs
require ./term-eqv.fs
require ./fun-info.fs
require ../core/projections.fs
require ../lib/runs.fs

\ ---- A term's key as a spine: the terms mixed in, the last first, then
\ its base (a constant or a leaf), in one run.
\ Argument i kept: past the parameters, or explicit and no proof.
: cnz-kept? ( i m -- flag )
  over > if lf-meta-param 0= swap lf-binder-default = and else drop true then ;
: cnz-info ( f n -- m ) over lf-meta-loose lf-must if 2drop 0 else lf-meta-fun-info
  lf-must then ;
: cnz-arg ( run e i -- run' e ) over swap lf-meta-app-arg >r swap r> lf-run+ swap ;
: cnz-arg? ( run e i m -- run' e ) over swap cnz-kept? if cnz-arg else drop then ;
\ An application: its kept arguments, the last first, then its head.
: cnz-app ( run e -- run' f )
  dup lf-meta-args# over lf-meta-head over cnz-info swap
  begin ?dup while 1- 2>r 2r@ swap cnz-arg? 2r> repeat drop lf-meta-head ;
: cnz-binder? ( e -- flag ) dup lf-term-lam? swap lf-term-pi? or ;
: cnz-let? ( e -- flag ) lf-term-tag@ dup lf-tag-let = swap lf-tag-let-nondep = or ;
: cnz-bind ( run e -- run' t true )
  tuck lf-term-second@ lf-run+ swap lf-term-first@ true ;
: cnz-let ( run e -- run' v true ) tuck lf-let-body lf-run+ swap lf-let-value true ;
: cnz-proj ( run e -- run' leaf true )
  tuck lf-proj-struct lf-run+ swap lf-proj-leaf true ;
: cnz-step ( run e -- run' e' go? )
  lf-annot-strip dup lf-term-app? if cnz-app true exit then
  dup cnz-binder? if cnz-bind exit then  dup cnz-let? if cnz-let exit then
  dup lf-proj? if cnz-proj exit then false ;
: cnz-spine ( e -- run ) 0 swap begin cnz-step 0= until lf-run+ ;
: cnz-base= ( a b -- flag )
  over lf-term-const? over lf-term-const? 2dup and if 2drop lf-const-name swap
  lf-const-name =
  exit then or if 2drop false else lf-eqv! then ;
defer cnz=
: cnz-pair ( ra rb i -- x y ) tuck run@ >r run@ r> ;
: cnz-elems= ( ra rb -- flag )   \ the mixed terms by their keys, the bases last
  2dup run-count swap run-count <> if 2drop false exit then
  dup run-count 1- 0 ?do 2dup i cnz-pair cnz= 0= if 2drop false unloop exit then loop
  dup run-count 1- cnz-pair cnz-base= ;
: cnz-keys= ( a b -- flag ) cnz-spine swap cnz-spine cnz-elems= ;
' cnz-keys= is cnz=

\ ---- canon: the newest recorded term with e's key that is defeq to e.
: cnz-defeq? ( e x -- flag ) ['] lf-defeq! lf-tr-instances lf-meta-at ;
: cnz-same? ( e x -- flag ) 2dup cnz= if cnz-defeq? else 2drop false then ;
: cnz-hit ( e x -- e|x flag ) 2dup cnz-same? if nip true else drop false then ;

: lf-canon-key= ( a b -- flag ) cnz= ;
: lf-canon ( e seen -- e' seen' )
  tuck ['] cnz-hit run-any? if swap exit then tuck lf-run1 swap run-cat lf-must ;
