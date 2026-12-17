\ Constructor applications of the Meta layer (prover batch A, the goal
\ equations library): Lean 4.35.0's src/lean/Lean/Meta/CtorRecognizer.lean,
\ litToCtor (Meta/LitValues.lean:250-271), matchConstructorApp?
\ (Meta/MatchUtil.lean:80) and mkNoConfusion (Meta/AppBuilder.lean:
\ 450-508), for cases' equations (meta-tactic/unify-eq.fs), injection
\ (meta-tactic/injection.fs) and contradiction. Every word throws on
\ failure (meta-must.fs), as Lean's do.
\ Public words (stack effect; the Lean function ported):
\   lf-lit-to-ctor ( e -- e' )  litToCtor: e instantiated; a Nat value
\       (num/lit-values.fs's lf-nat-value?) Nat.zero, or Nat.succ of
\       mkNatLit (n - 1); an Int value Int.ofNat of mkNatLit n, or below
\       0 Int.negSucc of mkNatLit (-n - 1); a Fin value (num/lit-values.fs's
\       lf-fin-value?: n, v) Fin.mk n v (of_decide_eq_true (v < n)
\       (Nat.decLt v n) (Eq.refl true)), n and v made mkNatLit; anything
\       else e itself
\   lf-ctor-app? ( e -- d app true | false )  constructorApp? (useRaw
\       false; isConstructorApp? is its d): app := litToCtor e, its head a
\       constructor's constant (d) applied to numParams + numFields
\       arguments (isConstructorAppCore?), the arguments app's
\   lf-ctor-app'? ( e -- d app true | false )  constructorApp'?: isOffset?
\       e = (s, k) gives none for k = 0, else Nat.succ with app Nat.succ s
\       (k = 1) or Nat.succ (s + (k - 1)) (nat-offset.fs's
\       lf-meta-cleanup-offset: mkNatAdd, mkNatLit); else lf-ctor-app? of
\       e, else of e put through whnf (Lean's try .. catch _ => none: the
\       front end's whnf gives no Lean error, only a failure, which is
\       thrown on); isConstructorApp'? is its d
\   lf-match-ctor-app? ( e -- d true | false )  matchConstructorApp?:
\       isConstructorApp? of e, else of e put through whnf (matchHelper?)
\   lf-ctor-cidx lf-ctor-fields ( d -- n )  a constructor's ConstructorVal
\       cidx and numFields, from its inductive data (none, a text's
\       constructor: not supported yet); numParams is meta-env.fs's
\       lf-menv-ctor-params
\   lf-mk-no-confusion ( target h -- e )  mkNoConfusion: h's type through
\       infer and whnf an equation a = b (else rejected, Lean's "equality
\       expected"), its type through whnfD an inductive type T us params
\       (else rejected); both sides constructorApp'? (else rejected, "No
\       manifest constructors"); different constructors (cidx):
\       False.elim.{u} target (noConfusion_of_Nat.{v} α (T.ctorIdx.{us}
\       params) a b h), u target's level, v α's; the same one: with no
\       field fun (P : target) => P, else C.noConfusion.{u, us} params
\       target fields1 fields2, then an HEq.refl or Eq.refl of each index
\       equation its type names next (whnfForall, then whnf), then h, or
\       heq_of_eq h where the next binder is an HEq. A constant the
\       environment lacks (T.ctorIdx, noConfusion_of_Nat, C.noConfusion)
\       is not supported yet (Lean's "Missing", which Init's export never
\       meets)
\ Untrusted: only the kernel's check of the finished term decides.
\ State: cnc-frames (a frame per mkNoConfusion open, meta-must.fs's
\ lf-with-record), in the checker context (ADR 0009). Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/context.fs
require ../core/terms.fs
require ../core/input.fs
require ../core/constant-term-boundary.fs
require ../author/declarations.fs
require ./meta-env.fs
require ./meta-spine.fs
require ./term-eqv.fs
require ./meta-must.fs
require ./nat-offset.fs
require ./app-builder.fs
require ./telescope.fs
require ./num/lit-values.fs

\ ---- A constructor's data.
: cta-data ( d -- data ) lf-menv-data ?dup 0= if lf-unported 0 then ;
: lf-ctor-cidx ( d -- n ) cta-data lf-ict-cidx lf-more-field ;
: lf-ctor-fields ( d -- n ) cta-data lf-ict-fields lf-more-field ;
: cta-ctor? ( d -- flag ) lf-menv-kind lf-kind-constructor = ;
: cta-decl ( name -- d true | false )
  lf-menv-find? 0= if false exit then dup cta-ctor? dup 0= if nip then ;
: cta-full? ( e d -- flag ) lf-menv-ctor-arity lf-must swap lf-meta-args# = ;
\ isConstructorAppCore?: the head a constructor's constant, fully applied.
: cta-core ( e -- d true | false )
  dup lf-meta-head-name 0= if drop false exit then cta-decl 0= if drop false exit then
  tuck cta-full? dup 0= if nip then ;

\ ---- litToCtor: mkNatLit (n - 1) of a raw literal n > 0 is the
\ argument of toCtorIfLit's Nat.succ made an OfNat.ofNat.
: cta-pred ( lit -- term )
  lf-meta-ctor-if-lit lf-must lf-term-second@ lf-meta-nat-of-lit lf-must ;
: cta-nat ( lit -- e )
  dup 0 lf-lit-u> 0= if drop s" Nat.zero" lf-mk-const0 exit then
  s" Nat.succ" lf-mk-const0 swap cta-pred lf-mk-app ;
: cta-int ( lit neg? -- e )
  over 0 lf-lit-u> and if s" Int.negSucc" lf-mk-const0 swap cta-pred lf-mk-app exit then
  s" Int.ofNat" lf-mk-const0 swap lf-meta-nat-of-lit lf-must lf-mk-app ;
\ A Fin value: Fin.mk n i with Lean's proof made by hand.
: cta-lit ( lit -- e ) lf-meta-nat-of-lit lf-must ;
: cta-lt ( i n -- p )   \ LT.lt.{0} Nat instLTNat i n
  2>r s" LT.lt" 0 1 lf-mk-const s" Nat" lf-mk-const0 s" instLTNat" lf-mk-const0
  2 lf-mk-app-n 2r> 2 lf-mk-app-n ;
: cta-dec-lt ( i n -- dec ) 2>r s" Nat.decLt" lf-mk-const0 2r> 2 lf-mk-app-n ;
: cta-fin-proof ( i n -- h )   \ of_decide_eq_true (i < n) (Nat.decLt i n) (Eq.refl true)
  2dup cta-lt -rot cta-dec-lt s" Bool.true" lf-mk-const0 lf-mk-eq-refl
  3 s" of_decide_eq_true" lf-mk-const0 lf-mk-apply ;
: cta-fin ( n v -- e )
  swap cta-lit swap cta-lit 2dup swap cta-fin-proof
  3 s" Fin.mk" lf-mk-const0 lf-mk-apply ;
: lf-lit-to-ctor ( e -- e' )
  lf-instantiate! dup lf-nat-value? if nip cta-nat exit then
  dup lf-int-value? if rot drop cta-int exit then
  dup lf-fin-value? if rot drop cta-fin then ;

\ ---- constructorApp?, constructorApp'?, matchConstructorApp?.
: lf-ctor-app? ( e -- d app true | false )
  lf-lit-to-ctor dup cta-core if swap true else drop false then ;
: cta-succ ( -- d ) s" Nat.succ" lfa-intern lf-menv-find lf-must ;
: cta-offset ( e s k -- d app true | false )
  0= if 2drop false exit then drop lf-meta-cleanup-offset lf-must cta-succ swap true ;
: cta-whnf ( e -- d app true | false ) lf-whnf! lf-ctor-app? ;
: lf-ctor-app'? ( e -- d app true | false )
  dup lf-meta-offset lf-must if cta-offset exit then 2drop
  dup lf-ctor-app? if rot drop true exit then cta-whnf ;
: lf-match-ctor-app? ( e -- d true | false )
  dup lf-ctor-app? if drop nip true exit then
  lf-whnf! lf-ctor-app? if drop true else false then ;

\ ---- mkNoConfusion: a frame per call open.
begin-structure /cnc
  field: cnc-target      \ the target
  field: cnc-h           \ the proof of a = b
  field: cnc-lhs         \ a
  field: cnc-rhs         \ b
  field: cnc-alpha       \ their type through whnfD
  field: cnc-ind         \ its inductive type (matchConstInduct)
  field: cnc-u           \ the target's level
  field: cnc-ca          \ a's constructor
  field: cnc-ya          \ and its application (constructorApp'?)
  field: cnc-cb          \ b's constructor
  field: cnc-yb          \ and its application
  field: cnc-e           \ the term so far
end-structure
/cnc context-slab: cnc-frames
: cnc ( -- frame ) cnc-frames slab-last ;
: cnc-alpha@ ( -- α ) cnc cnc-alpha @ ;
: cnc-eq ( -- )   \ type ← whnf (inferType h); type.eq?
  cnc cnc-h @ lf-infer! lf-whnf! lf-eq? 0= if lf-reject then
  cnc cnc-rhs ! cnc cnc-lhs ! lf-whnf-d! cnc cnc-alpha ! ;
: cnc-ind! ( -- )
  cnc-alpha@ lf-meta-head lf-match-const-induct 0= if lf-reject then cnc cnc-ind ! ;
: cnc-ctor ( e -- d app ) lf-ctor-app'? 0= if lf-reject then ;
: cnc-ctors ( -- )
  cnc cnc-lhs @ cnc-ctor cnc cnc-ya ! cnc cnc-ca !
  cnc cnc-rhs @ cnc-ctor cnc cnc-yb ! cnc cnc-cb ! ;
\ hasConst: a constant Init's export lacks is not supported yet.
: cnc-has ( name -- name ) dup lf-menv-find? if drop else lf-unported then ;
: cnc-levels ( -- l1..ln n ) cnc-alpha@ lf-meta-head lf-const-levels ;
: cnc-push ( x -- ) cnc cnc-e @ swap lf-mk-app cnc cnc-e ! ;

\ Different constructors: noConfusion_of_Nat with T.ctorIdx.
: cnc-ctor-idx ( -- e )
  cnc cnc-ind @ lf-menv-name s" ctorIdx" lfa-intern-part cnc-has cnc-levels
  lf-mk-const-id cnc-alpha@ lf-mk-app-args-of ;
: cnc-of-nat ( -- e )
  s" noConfusion_of_Nat" lfa-intern cnc-has cnc-alpha@ lf-level! 1 lf-mk-const-id
  cnc-alpha@ lf-mk-app cnc-ctor-idx lf-mk-app cnc cnc-lhs @ lf-mk-app
  cnc cnc-rhs @ lf-mk-app cnc cnc-h @ lf-mk-app ;
: cnc-differ ( -- e ) cnc cnc-target @ cnc-of-nat lf-mk-false-elim ;

\ The same constructor with no field: fun (P : target) => P.
: cnc-lam ( fvar -- e ) dup cnc cnc-e ! cnc cnc-e 1 lf-mk-lambda-fvars ;
: cnc-trivial ( -- e )
  cnc cnc-target @ s" P" lfa-intern lf-binder-default ['] cnc-lam lf-with-local-decl ;
\ x's arguments from..to-1 applied to the term so far.
: cnc-args ( t to from -- ) ?do dup i lf-meta-app-arg cnc-push loop drop ;
: cnc-params ( -- n ) cnc cnc-ca @ lf-menv-ctor-params lf-must ;
: cnc-fields ( app -- ) dup lf-meta-args# cnc-params cnc-args ;
: cnc-nc-name ( -- name )
  cnc cnc-ca @ lf-menv-name s" noConfusion" lfa-intern-part cnc-has ;
: cnc-nc ( -- name )   \ C.noConfusion.{u :: us} params target fields1 fields2
  cnc-nc-name dup cnc cnc-u @ cnc-levels 1+ lf-mk-const-id cnc cnc-e !
  cnc-alpha@ cnc-params 0 cnc-args cnc cnc-target @ cnc-push
  cnc cnc-ya @ cnc-fields cnc cnc-yb @ cnc-fields ;
\ The index equations: arity less params, fields, target, h and the
\ continuation; each the next binder's domain (whnfForall), after whnf
\ an HEq (HEq.refl of its left side) or an Eq (Eq.refl), else rejected.
: cnc-domain ( -- t )
  cnc cnc-e @ lf-infer! lf-meta-whnf-forall lf-must
  dup lf-term-pi? 0= if lf-reject then lf-term-first@ ;
: cnc-refl ( t -- h )
  dup lf-heq-app? if 1 4 lf-meta-nth-arg lf-mk-heq-refl exit then
  lf-eq? 0= if lf-reject then drop nip lf-mk-eq-refl ;
: cnc-arity ( name -- n ) lf-menv-find lf-must lf-menv-type lf-meta-forall-body# nip ;
: cnc-ind-eqs# ( name -- n ) cnc-arity cnc cnc-e @ lf-meta-args# 2 + - ;
: cnc-ind-eqs ( n -- ) 0 ?do cnc-domain lf-whnf! cnc-refl cnc-push loop ;
: cnc-h-last ( -- )
  cnc-domain lf-heq-app? cnc cnc-h @ swap if lf-mk-heq-of-eq then cnc-push ;
: cnc-same ( -- e )
  cnc cnc-ca @ lf-ctor-fields 0= if cnc-trivial exit then
  cnc-nc cnc-ind-eqs# cnc-ind-eqs cnc-h-last cnc cnc-e @ ;
: cnc-differ? ( -- flag ) cnc cnc-ca @ lf-ctor-cidx cnc cnc-cb @ lf-ctor-cidx <> ;
: cnc-run ( -- e )
  cnc-eq cnc-ind! cnc cnc-target @ lf-level! cnc cnc-u ! cnc-ctors
  cnc-differ? if cnc-differ else cnc-same then ;
: cnc-framed ( target h -- e ) cnc cnc-target cell-pair! cnc-run ;
: lf-mk-no-confusion ( target h -- e ) cnc-frames ['] cnc-framed lf-with-record ;
base !   \ the BASE this file was loaded with
