\ Term builders of the tactic library (docs/design/TACTIC_PLUGINS.md 2.2;
\ plan slice a2-i): Lean 4.35.0's mkConst and mkAppN (Expr.lean) and
\ Meta/AppBuilder.lean, each word making the term the Lean function
\ makes, node for node. Every word throws on failure (meta-must.fs):
\ Lean's throwAppBuilderException and throwAppTypeMismatch as rejected,
\ a step not ported as unsupported, no room as full.
\ Public words (stack effect; the Lean function, AppBuilder.lean line):
\   lf-mk-const ( c-addr u l1..ln n -- e )  mkConst name [l1, ..., ln]
\   lf-mk-const0 ( c-addr u -- e ), lf-mk-const1 ( c-addr u l -- e )
\   lf-level-zero-node ( -- l )            Level.zero, for lf-mk-const1
\   lf-mk-const-id ( name l1..ln n -- e )  the same of a name ID
\       (Expr.constLevels! is core/constant-term-boundary.fs's lf-const-levels)
\   lf-mk-app ( f a -- e ), lf-mk-app-n ( f a1..an n -- e )  mkApp, mkAppN
\   lf-mk-apply ( a1..an n f -- e )    mkAppN with f given last: lf-mk-app-n's
\                                      argument-order variant (no deep roll
\                                      when f is made after its arguments)
\   lf-mk-app-cells ( f addr n -- e )  mkAppN of the n arguments in cells
\       at addr
\   lf-mk-app-run ( f run -- e )      mkAppN of the cells of a run (lib/runs.fs)
\   lf-mk-app-args-of ( f e -- f' )   mkAppN f e.getAppArgs: f applied to
\       e's arguments in order (f when e is no application)
\   lf-mk-eq ( a b -- e )                 mkEq (40)
\   lf-mk-not ( p -- e )                  mkNot (Expr.lean): Not p
\   lf-mk-eq-refl ( a -- h )              mkEqRefl (65)
\   lf-mk-eq-symm ( h -- h' )             mkEqSymm (98)
\   lf-mk-eq-trans ( h1 h2 -- h )         mkEqTrans (110)
\   lf-mk-congr-fun ( h a -- h' )         mkCongrFun (232): mkEqRefl (f a) for
\       an Eq.refl proof; a congrArg or congrFun proof fused (fun x : α =>
\       f1.beta #[x, a], then mkCongrArg of it and h1); else congrFun.{u, v}
\       α β' f g h a, h's type through infer an Eq whose type whnfD makes a
\       pi ∀ n : α, β (else rejected), β' its lf-pi-lam, u α's level, v that
\       of β' a (getLevel)
\   lf-mk-congr ( h1 h2 -- h )            mkCongr (255): its two shortcuts
\       (an Eq.refl h1: mkCongrArg; an Eq.refl h2: mkCongrFun); the
\       general build (both proofs) unsupported
\   lf-pi-lam ( α pi -- lam )             Lean.mkLambda n .default α β of the
\                                         pi ∀ n : _, β: its body over α,
\                                         named as the pi, default kind
\                                         (mkCongrFun's β'; simp/types.fs's
\                                         mkCongrFun')
\   lf-mk-of-eq-true, lf-mk-eq-true, lf-mk-eq-false ( h -- h' )  mkOfEqTrue,
\       mkEqTrue, mkEqFalse (636-660) with their shortcuts
\   lf-mk-heq ( a b -- e )                mkHEq (46): HEq.{u} α a β b, α and
\                                         β the sides' types, u α's level
\   lf-mk-heq-refl ( a -- h )             mkHEqRefl (71): HEq.refl.{u} α a
\   lf-heq-app? ( t -- flag )  t an application of HEq to four arguments
\   lf-mk-heq-of-eq ( h -- h' )           mkHEqOfEq (179): heq_of_eq.{u} α a
\                                         b h, h's type through infer an Eq
\                                         (Expr.eq?; else rejected)
\   lf-mk-eq-of-heq ( h -- h' )           mkEqOfHEq (166, check true):
\                                         eq_of_heq.{u} α a b h, h's type
\                                         through infer HEq α a β b with α
\                                         and β defeq (else rejected)
\   lf-heq-homogeneous? ( heq -- heq flag )  its isDefEq α β on the HEq term
\   lf-heq-sides ( heq -- a b )           the two sides of an HEq term
\   lf-match-heq-term? ( t -- heq true | false )  matchHEq? leaving the term
\   lf-mk-eq-ndrec ( motive h1 h2 -- e ), lf-mk-eq-rec ( motive h1 h2 -- e )
\       mkEqNDRec (413), mkEqRec (428): h1 when h2 is an Eq.refl
\       application; else c.{u1, u2} α a motive h1 b h2, α a b the
\       equation of h2's type through infer, u2 α's level, u1 the sort
\       that ends the motive's type through infer after one binder (two
\       for Eq.rec); any other shape rejected (Lean's "equality proof
\       expected", "invalid motive"); substitution's (meta-tactic/subst.fs)
\   lf-mk-expected-prop-hint ( h p -- h' ) mkExpectedPropHint (29)
\   lf-mk-expected-type-hint ( e type -- e' ) mkExpectedTypeHint (35):
\                                         id.{u} type e, u type's level
\   lf-mk-absurd ( e hp hnp -- e' )       mkAbsurd (77): absurd.{u} p e hp
\                                         hnp, p hp's type, u e's level
\   lf-mk-false-elim ( e h -- e' )        mkFalseElim (83): False.elim.{u} e h
\   lf-binder-named ( t name -- t )       a binder node t named name, of the
\                                         default kind (present/binder-table.fs;
\                                         see below: not for name 0 nor an input
\                                         node); assert.fs's pi
\   lf-mk-congr-arg ( f h -- h' )         mkCongrArg (212), with congrArg?
\                                         (199) fusing nested congrArg
\   lf-mk-app-m ( c-addr u x1..xn n -- e ) mkAppM (345), lf-mk-app-m-of
\                                         ( d x1..xn n -- e ) of a declaration
\   lf-mk-eq-mp ( h p -- e ), lf-mk-eq-mpr ( h p -- e )  mkEqMP, mkEqMPR
\                                         (444-447)
\   lf-const-meta-applied ( d -- app body ) the constant d at new level
\                                         metavariables applied to a new
\                                         metavariable per binder (telescope.fs's
\                                         lf-forall-meta-telescope-reducing,
\                                         the transparency in force), and
\                                         the body (symm's lemma, rfl's
\                                         Iff.rfl and HEq.rfl)
\   lf-mk-app-opt-m ( c-addr u x1..xn mask n -- e ) mkAppOptM (402): n
\                                         entries (at most abl-most - 1, the
\                                         mask stored beside them), entry i
\                                         some x(i+1) when bit i of mask is
\                                         set, else none (that cell ignored)
\   lf-mk-decide ( p -- e )               mkDecide (570): Decidable.decide p
\                                         with its instance synthesized
\   lf-mk-decide-proof ( p -- h )         mkDecideProof (574): of_decide_eq_true
\                                         p I (id (decide p I = true)
\                                         (Eq.refl true)); lf-mk-decide-proof-of
\                                         ( p dec -- h ) the same of mkDecide
\                                         p's term dec, made already
\   lf-mk-of-decide-eq-true ( p -- h )    mkOfDecideEqTrue (Simp/Builtin-
\                                         Simprocs/Nat.lean:212): the same
\                                         with Eq.refl true, no hint
\   lf-mk-nat-le, lf-mk-nat-lt, lf-mk-nat-eq ( x y -- p )  mkLENat,
\       mkLTNat, mkEqNat (Simp/BuiltinSimprocs/Nat.lean:190, 200-208):
\       LE.le.{0} Nat instLENat x y, LT.lt.{0} Nat instLTNat x y, Eq.{1}
\       Nat x y, made as they stand (no type checked)
\   lf-mk-propext ( h -- h' )             mkPropExt (602): mkAppM propext #[h]
\   lf-mk-propext-app ( a b h -- e )      mkApp3 (mkConst propext) a b h, no
\                                         check (MVarId.rewrite's Iff rule,
\                                         Rewrite.lean:99; h may hold open
\                                         metavariables, which mkAppM refuses)
\   lf-mk-iff-of-eq ( h -- h' )           mkIffOfEq (738): h' of propext _ _ h',
\                                         else mkAppM Iff.of_eq #[h]
\   lf-eq? ( t -- α a b true | false )    Expr.eq?: Eq α a b's arguments
\   lf-iff? ( t -- a b true | false )     Expr.iff?: Iff a b's arguments
\   lf-eq-or-iff? ( t -- a b true | false ) Expr.eqOrIff?: the sides of an
\                                         Eq or an Iff (simp/congr.fs)
\   lf-eq-refl-app? ( h -- flag )         h.isAppOf ``Eq.refl: an Eq.refl
\                                         application, any arity (the
\                                         builders' shortcuts; simp/types.fs's
\                                         removeUnnecessaryCasts)
\   lf-match-eq? ( t -- α a b true | false ) matchEq? (MatchUtil.lean:28):
\                                         the same after whnf when t is no Eq
\   lf-match-not? ( t -- p true | false ), lf-match-ne? ( t -- α a b true
\       | false ), lf-match-heq? ( t -- α a β b true | false )  matchNot?,
\       matchNe?, matchHEq? (MatchUtil.lean:62, 71, 31): t, else t after
\       whnf, is Not p or p -> False; Ne α a b or a negated equation; HEq
\   lf-eq-app? ( t -- flag )              Expr.isAppOfArity Eq 3: an equation
\                                         as it stands (lf-eq?'s test; simp-only.fs)
\   lf-arrow? ( t -- flag )               Expr.isArrow: a pi whose body has
\                                         no loose bound variable (simp/main.fs)
\   lf-meta-has-mvar? ( e -- flag outcome ) Expr.hasMVar: a term or level
\                                         metavariable among e's own nodes
\                                         (term-find.fs's walk, each node
\                                         once, an annotation a leaf)
\   lf-meta-has-assignable? ( e -- flag )  hasAssignableMVar: a term or level
\                                         metavariable of the current depth
\                                         reached, unassigned (mkAppM's check;
\                                         simp/rewrite.fs, simp/congr.fs)
\ Levels pass on the stack (never through a global); at most abl-most
\ levels or arguments a call. AppBuilder's private infer is inferType then
\ whnfD. mkAppM walks the constant's type in a new metavariable depth
\ (withNewMCtxDepth): an implicit binder a natural metavariable, an
\ instance binder a synthetic one filled at the end by instance search
\ (synth.fs's lf-synth-instance!, through defeq.fs's lf-meta-synth hook;
\ none found: Lean's "failed to synthesize", error 122, thrown
\ rejected), an explicit one
\ the next argument, which isDefEq at default transparency at least must
\ fit (else rejected); whnfD where the type shows no pi (none: rejected,
\ too many arguments); the result instantiated must reach no assignable
\ metavariable (rejected) nor any other one (unsupported: the level
\ metavariables' assignability is not told apart). Binder kinds come
\ from telescope.fs's lf-binder-kind-at (the declaration's, until whnf).
\ mkAppOptM walks the same way, each binder taking the next entry: none a
\ new metavariable (synthetic for an instance binder, filled as
\ mkAppM's), some x, which plain isDefEq (the transparency in force) must
\ fit; entries left at a type whnfD makes no pi: rejected.
\ Not ported yet: mkCongr's general build (both proofs no Eq.refl).
\ mkNoConfusion (450), which needs the constructor recognizers, is
\ ctor-app.fs's lf-mk-no-confusion.
\ Untrusted: only the kernel's check of the finished term decides.
\ State: abl-cells (one call's levels or arguments, read before any other
\ builder runs), abl-args (lf-mk-app-args-of's arguments, the same),
\ abm-frames (a frame per mkAppM open, meta-must.fs's lf-with-record) and
\ abr-frames (one per mkEqNDRec or mkEqRec open), in
\ the checker context (ADR 0009). Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/bits.fs
require ../lib/slab.fs
require ../lib/runs.fs
require ../lib/bounds.fs
require ../lib/context.fs
require ../core/terms.fs
require ../core/levels.fs
require ../core/names.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/tagged-sort-boundary.fs
require ../present/binder-table.fs
require ../author/declarations.fs
require ./mvars.fs
require ./meta-config.fs
require ./meta-env.fs
require ./meta-spine.fs
require ./term-eqv.fs
require ./term-find.fs
require ./instantiate.fs
require ./meta-must.fs
require ./synth.fs
require ./telescope.fs

16 constant abl-most     \ levels or arguments a builder call takes
0 constant lf-level-zero-node   \ Level.zero: core/levels.fs's record 0
abl-most cells context-record: abl-cells
\ x1 .. xn kept in order (x1 first) in abl-cells.
: abl-stored ( x1..xn n -- addr n )
  dup abl-most u> if outcome-invalid lf-must then
  dup 0 ?do dup 1- i - cells abl-cells + rot swap ! loop abl-cells swap ;

\ ---- mkConst, mkApp, mkAppN.
: abl-const-at ( name addr n -- e )
  2>r lf-name-generation @ 2r> lf-meta-const-at lf-must ;
: lf-mk-const ( c-addr u l1..ln n -- e ) abl-stored 2>r lfa-intern 2r> abl-const-at ;
: lf-mk-const-id ( name l1..ln n -- e ) abl-stored abl-const-at ;
: lf-mk-const0 ( c-addr u -- e ) 0 lf-mk-const ;
: lf-mk-const1 ( c-addr u l -- e ) 1 lf-mk-const ;
: lf-mk-app ( f a -- e ) lf-term-app lf-made! ;
: abl-fold ( f addr n -- e ) ['] lf-mk-app cells-each ;
: lf-mk-app-n ( f a1..an n -- e ) abl-stored abl-fold ;
: lf-mk-apply ( a1..an n f -- e ) >r abl-stored r> -rot abl-fold ;
: lf-mk-app-cells ( f addr n -- e ) abl-fold ;
: abl-app-ok ( f x -- f' outcome ) lf-mk-app outcome-ok ;
: lf-mk-app-run ( f run -- e ) ['] abl-app-ok run-each lf-must ;
\ mkAppN f e.getAppArgs: e's arguments taken once into abl-args
\ (meta-spine.fs's lf-meta-app-args-of, O(n), no host recursion), f
\ applied to them in order; f itself when e is no application.
1 cells context-slab: abl-args
: lf-mk-app-args-of ( f e -- f' ) abl-args lf-meta-app-args-of lf-must ;
: abl-app2 ( a b f -- e ) >r swap r> swap lf-mk-app swap lf-mk-app ;   \ mkApp2 f a b

\ ---- Shapes and AppBuilder's helpers.
: abl-decl ( c-addr u -- d ) lfa-intern lf-menv-find lf-must ;   \ getConstVal's
: abl-infer-d ( e -- type ) lf-infer! lf-whnf-d! ;
\ An application's last argument and its function (abl-peel); the three
\ arguments of Eq α a b or Ne α a b and the four of HEq α a β b, in order.
: abl-peel ( t -- a f ) dup lf-term-second@ swap lf-term-first@ ;
: abl-args3 ( t -- x y z ) abl-peel abl-peel lf-term-second@ swap rot ;
: abl-args4 ( t -- w x y z ) abl-peel abl-peel abl-peel lf-term-second@ swap 2swap swap ;
\ Expr.eq?: Eq α a b's three arguments; Expr.iff?: Iff a b's two;
\ Expr.eqOrIff?: the two sides of either.
: lf-eq-app? ( t -- flag ) 3 s" Eq" lf-meta-app-of? ;
: lf-eq? ( t -- α a b true | false )
  dup lf-eq-app? if abl-args3 true else drop false then ;
: lf-iff? ( t -- a b true | false )
  dup lf-iff-app? if lf-meta-args2 true else drop false then ;
: lf-eq-or-iff? ( t -- a b true | false )
  dup lf-eq-app? if lf-meta-args2 true else lf-iff? then ;
: abl-eq ( t -- α a b ) lf-eq? 0= if lf-reject then ;
: abl-sides ( t -- a b ) dup lf-eq-app? 0= if lf-reject then lf-meta-args2 ;
: lf-eq-refl-app? ( h -- flag ) lf-meta-head s" Eq.refl" lf-meta-const-named? ;
: abl-refl-arg? ( h -- a true | h false )   \ isRefl?
  dup 2 s" Eq.refl" lf-meta-app-of? if lf-term-second@ true else false then ;
\ A constant at one level, by name ID; the constant at α's level
\ (getLevel α); c.{u} α a b for an Eq α a b.
: abl-const-named ( level name -- c )
  swap abl-cells ! lf-name-generation @ abl-cells 1 lf-meta-const-at lf-must ;
: abl-const-of ( α c-addr u -- c ) lfa-intern swap lf-level! swap abl-const-named ;
: abl-eq-app ( α a b c-addr u -- e )
  2>r rot dup 2r> abl-const-of swap lf-mk-app abl-app2 ;
: abl-bvar0 ( -- e ) 0 lf-term-bvar lf-made! ;
\ Expr.beta f #[x]: a lambda's body opened with x, else f applied to x.
: abl-beta1 ( f x -- e ) over lf-term-lam? if lf-meta-open lf-must else lf-mk-app then ;
\ The binder's name and default kind in the presentation table. Not for
\ the anonymous name (0), and not for an input node (a node made with no
\ scratch tier open, as in a test over an export, keeps its binder in
\ its own record, which no builder writes): those stay unrecorded, and a
\ telescope refuses an unrecorded pi's kind (telescope.fs).
: lf-binder-named ( t name -- t )
  over lf-term-input? if drop exit then
  ?dup if over swap lf-binder-default lf-pres-binder! lf-must then ;
: abl-lam-x ( dom body -- e ) lf-term-lam lf-made! s" x" lfa-intern lf-binder-named ;

\ ---- mkEq, mkEqRefl, mkEqSymm, mkEqTrans, mkExpectedPropHint.
: abl-typed ( a c-addr u -- a c' )   \ c.{u} T, T a's type of level u
  2>r dup lf-infer! dup 2r> abl-const-of swap lf-mk-app ;
: lf-mk-eq ( a b -- e ) swap s" Eq" abl-typed swap lf-mk-app swap lf-mk-app ;
: lf-mk-not ( p -- e ) s" Not" lf-mk-const0 swap lf-mk-app ;
: lf-mk-eq-refl ( a -- h ) s" Eq.refl" abl-typed swap lf-mk-app ;
: lf-mk-heq-refl ( a -- h ) s" HEq.refl" abl-typed swap lf-mk-app ;
: lf-mk-heq ( a b -- e )
  swap s" HEq" abl-typed swap lf-mk-app over lf-infer! lf-mk-app swap lf-mk-app ;
: lf-mk-eq-symm ( h -- h' )
  dup lf-eq-refl-app? if exit then
  dup abl-infer-d abl-eq s" Eq.symm" abl-eq-app swap lf-mk-app ;
\ Eq.trans.{u} α a b c h1 h2.
: abl-trans ( h1 h2 α a b c -- h )
  >r s" Eq.trans" abl-eq-app r> lf-mk-app abl-app2 ;
: lf-mk-eq-trans ( h1 h2 -- h )
  over lf-eq-refl-app? if nip exit then dup lf-eq-refl-app? if drop exit then
  over abl-infer-d over abl-infer-d >r abl-eq r> abl-sides nip abl-trans ;
: lf-mk-expected-prop-hint ( h p -- h' )
  s" id" lf-level-zero-node lf-mk-const1 swap lf-mk-app swap lf-mk-app ;

\ ---- mkExpectedTypeHint (35), mkAbsurd (77), mkFalseElim (83): the
\ constant at the level of the type it proves (getLevel).
: lf-mk-expected-type-hint ( e type -- e' )
  dup s" id" abl-const-of swap lf-mk-app swap lf-mk-app ;
\ ---- A constant at new level metavariables applied to a new metavariable
\ per binder of its type (mkConstWithFreshMVarLevels, then
\ forallMetaTelescopeReducing and mkAppN): symm's lemma, rfl's Iff.rfl.
: abl-apply-mvar ( app mvar kind -- app' ) drop lf-mk-app ;
: lf-const-meta-applied ( d -- app body )
  dup lf-meta-const-fresh lf-must dup lf-infer! rot ['] abl-apply-mvar
  lf-forall-meta-telescope-reducing ;
: lf-mk-false-elim ( e h -- e' )
  swap dup s" False.elim" abl-const-of swap lf-mk-app swap lf-mk-app ;
: abl-absurd ( e hp -- f )   \ absurd.{u} p e hp, p hp's type
  over s" absurd" abl-const-of over lf-infer! lf-mk-app rot lf-mk-app swap lf-mk-app ;
: lf-mk-absurd ( e hp hnp -- e' ) -rot abl-absurd swap lf-mk-app ;

\ ---- mkCongrArg (a loop: congrArg? fuses a nested congrArg).
\ congrArg?: congrArg's α, f and h; congrFun's made into one.
: abl-arg ( t i -- a ) 6 lf-meta-nth-arg ;
: abl-from-arg ( h -- α f h1 ) dup 0 abl-arg swap dup 4 abl-arg swap 5 abl-arg ;
: abl-fun-type ( h -- α' )   \ α' := ∀ x : α, β x
  dup 0 abl-arg swap 1 abl-arg abl-bvar0 abl-beta1 lf-term-pi lf-made! s" x" lfa-intern
  lf-binder-named ;
: abl-at-arg ( α' a -- f' )   \ f' := fun f : α' => f a
  abl-bvar0 swap lf-mk-app lf-term-lam lf-made! s" f" lfa-intern lf-binder-named ;
: abl-from-fun ( h -- α' f' h1 )
  dup abl-fun-type swap 2dup 5 abl-arg abl-at-arg swap 4 abl-arg ;
: abl-congr-arg? ( h -- α f h1 true | h false )
  dup 6 s" congrArg" lf-meta-app-of? if abl-from-arg true exit then
  dup 6 s" congrFun" lf-meta-app-of? if abl-from-fun true exit then false ;
\ fun x : α => f (f1 x), then mkCongrArg of it and h1.
: abl-fused ( f α f1 h1 -- f' h1 )
  >r abl-bvar0 abl-beta1 rot swap abl-beta1 abl-lam-x r> ;
\ fType.arrow?: a pi whose body has no loose bound variable.
: abl-arrow ( t -- α β )
  dup lf-term-pi? 0= if lf-reject then dup lf-term-second@ lf-meta-loose lf-must
  0> if lf-reject then dup lf-term-first@ swap lf-term-second@ ;
: abl-levels ( α β -- u v ) swap lf-level! swap lf-level! ;
: abl-at2 ( α β u v c-addr u -- e ) 2swap 2 lf-mk-const abl-app2 ;   \ c.{u, v} α β
: abl-congr-head ( α β -- c ) 2dup abl-levels s" congrArg" abl-at2 ;
\ (hType, then fType, inferred first, as Lean's; arrow? checked before eq?)
: abl-congr-plain ( f h -- h' )
  dup abl-infer-d >r over abl-infer-d abl-arrow abl-congr-head r> abl-sides
  2 lf-mk-app-n abl-app2 ;
: abl-congr-step ( f h -- f' h' true | h' false )
  abl-refl-arg? if lf-mk-app lf-mk-eq-refl false exit then
  abl-congr-arg? if abl-fused true exit then abl-congr-plain false ;
: lf-mk-congr-arg ( f h -- h' ) begin abl-congr-step 0= until ;

\ ---- mkCongrFun (232): an Eq.refl proof gives mkEqRefl (f a); a
\ congrArg or congrFun proof is fused, fun x : α => f1.beta #[x, a]
\ (Expr.beta of two arguments is abl-beta1 of each in turn), then
\ mkCongrArg of it and h1; else congrFun.{u, v} α β' f g h a, h's type
\ through infer an Eq (Lean's "equality proof expected") whose type whnfD
\ makes a pi ∀ n : α, β (Lean's "equality proof between functions
\ expected"), both rejected; β' := fun n : α => β (lf-pi-lam), u α's
\ level, v that of β' a (getLevel of the application, as Lean's).
: lf-pi-lam ( α pi -- lam )
  tuck lf-term-second@ lf-term-lam lf-made! swap lf-binder-name lf-binder-named ;
: abl-pi-parts ( pi -- α β' )
  dup lf-term-pi? 0= if lf-reject then dup lf-term-first@ tuck swap lf-pi-lam ;
: abl-fun-fused ( a α f1 h1 -- h' )
  >r abl-bvar0 abl-beta1 rot abl-beta1 abl-lam-x r> lf-mk-congr-arg ;
: abl-fun-head ( ρ a -- c )   \ congrFun.{u, v} α β' of ρ's whnfD
  >r lf-whnf-d! abl-pi-parts 2dup r> lf-mk-app abl-levels s" congrFun" abl-at2 ;
: abl-fun-built ( h a -- h' )
  over abl-infer-d abl-eq 2>r over abl-fun-head 2r> rot abl-app2 abl-app2 ;
: lf-mk-congr-fun ( h a -- h' )
  swap abl-refl-arg? if swap lf-mk-app lf-mk-eq-refl exit then
  abl-congr-arg? if abl-fun-fused exit then swap abl-fun-built ;
\ mkCongr (255): an Eq.refl h1 gives mkCongrArg of its argument and h2;
\ an Eq.refl h2 mkCongrFun of h1 and its argument; the general build
\ (congr.{u, v} α β f g a b h1 h2) is not supported yet.
: lf-mk-congr ( h1 h2 -- h )
  over lf-eq-refl-app? if swap lf-term-second@ swap lf-mk-congr-arg exit then
  dup lf-eq-refl-app? 0= if lf-unported then lf-term-second@ lf-mk-congr-fun ;

\ ---- The shortcuts of AppBuilder.lean:630-660: mkOfEqTrue (of_eq_true h,
\ or h' when h is eq_true _ h'), mkEqTrue (eq_true p h, or h' of
\ of_eq_true _ h'), mkEqFalse (eq_false h, or h' of of_eq_false _ h').
: lf-mk-eq-true ( h -- h' )
  dup 2 s" of_eq_true" lf-meta-app-of? if lf-term-second@ exit then
  s" eq_true" lf-mk-const0 over lf-infer! lf-mk-app swap lf-mk-app ;


\ ---- Expr.hasMVar: a metavariable leaf, or a level metavariable in a
\ Sort's level or a constant's universes, anywhere below (an annotation's
\ child too, as Lean's mdata has its child's flag). Lean reads a flag
\ cached in each node, and so does this, from the term's word
\ (core/terms.fs, ADR 0022); only a term without one (a concrete Sort or
\ an unsupported form below) is walked, its nodes with a word that shows
\ none skipped, each leaf answered by its own word (an annotation, a leaf
\ to the walk, by its child's; a leaf without a word, a concrete Sort or
\ an unsupported form, holds none; an annotation over a child without
\ one is not entered). A level test's answer on a leaf (mvars.fs); its
\ own failure, a level walk's heap refused, ends the term's walk with that
\ outcome (true stops it).
: abl-level? ( flag outcome -- flag )
  dup ok? if drop else lf-term-find-refuse drop true then ;
: abl-holes? ( term -- flag outcome )
  ['] lf-term-has-mvar? ['] lf-term-mvar-free? lf-term-holds-skip? ;
: lf-meta-has-mvar? ( term -- flag outcome )
  dup lf-term-has-mvar? if drop true outcome-ok exit then
  dup lf-term-mvar-free? if drop false outcome-ok exit then abl-holes? ;

\ ---- mkAppM and mkAppOptM: a frame per call open.
begin-structure /abm
  field: abm-app         \ the application so far
  field: abm-type        \ the rest of its type
  field: abm-d           \ the declaration whose binder kinds are read, or -1
  field: abm-k           \ binders passed
  field: abm-i           \ explicit arguments (mkAppOptM: entries) used
  field: abm-n           \ explicit arguments (mkAppOptM: entries) given
  abl-most cells +field abm-xs
  field: abm-insts#      \ instance metavariables made
  abl-most cells +field abm-insts
  field: abm-opt         \ true: mkAppOptM's entries, abm-mask their somes
  field: abm-mask        \ bit i set: entry i is some x, else none
end-structure
/abm context-slab: abm-frames
: abm ( -- addr ) abm-frames slab-last ;
: abm-xs! ( addr n frame -- ) 2dup abm-n ! abm-xs swap cells move ;
: abm-open ( d addr n frame -- ) dup >r abm-xs! r> abm-d ! ;
: abm-done? ( -- flag ) abm abm-i @ abm abm-n @ < 0= ;
: abm-x ( -- x ) abm abm-i @ cells abm abm-xs + @ ;
: abm-enter ( pi x -- )
  abm abm-app @ over lf-mk-app abm abm-app ! lf-meta-open lf-must abm abm-type !
  1 abm abm-k +! ;
: abm-inst+ ( mvar -- )
  abm abm-insts# @ dup abl-most < 0= if outcome-full lf-must then
  cells abm abm-insts + ! 1 abm abm-insts# +! ;
: abm-hole ( pi kind -- )
  2dup lf-binder-mvar swap lf-binder-instance = if dup abm-inst+ then abm-enter ;
\ isDefEq at default transparency at least (withAtLeastTransparency).
: abl-defeq-d ( t s -- flag ) ['] lf-defeq! lf-tr-default lf-with-at-least ;
: abm-explicit ( pi -- )
  dup lf-term-first@ abm-x lf-infer! abl-defeq-d 0= if lf-reject then
  abm-x abm-enter 1 abm abm-i +! ;
: abm-kind ( pi -- kind ) abm abm-d lf-walk-kind ;
\ mkAppOptMAux (370): some x, which plain isDefEq must fit; none, a new
\ metavariable, synthetic for an instance binder.
: abo-some? ( -- flag ) abm abm-mask @ abm abm-i @ mask-bit? ;
: abo-some ( pi -- )
  dup lf-term-first@ abm-x lf-infer! lf-defeq! 0= if lf-reject then abm-x abm-enter ;
: abo-entry ( pi -- )
  abo-some? if abo-some else dup abm-kind abm-hole then 1 abm abm-i +! ;
: abm-binder ( pi -- )
  abm abm-opt @ if abo-entry exit then
  dup abm-kind dup lf-binder-default = if drop abm-explicit else abm-hole then ;
: abm-reduce ( -- )
  abm abm-type @ lf-whnf-d! dup lf-term-pi? 0= if lf-reject then
  abm abm-type ! -1 abm abm-d ! ;
: abm-step ( -- ) abm abm-type @ dup lf-term-pi? if abm-binder else drop abm-reduce then ;
\ mkAppMFinal (AppBuilder.lean:275-282): the instances (synthInstance:
\ none is Lean's "failed to synthesize", synth.fs's lf-synth-instance!),
\ each assigned to its metavariable, the result instantiated and closed.
\ Lean's assign overwrites one an argument's type fixed already (as
\ le_of_le_of_eq's, by h's a <= b): the same instance changes nothing;
\ another is not supported yet (the store keeps a first assignment).
: abm-again ( value old -- ) lf-meta-eqv lf-must 0= if lf-unported then ;
: abm-synth ( mvar -- )
  dup lf-mvar-type drop lf-synth-instance! over lf-mvar-value if abm-again drop exit then
  lf-mvar-assign lf-must ;
\ Not cells-each: abm is found again for each instance, because
\ lf-synth-instance! reaches defeq's deferred hooks, which may open a nested
\ mkAppM frame and grow abm-frames, and a RESIZE may move this frame.
: abm-synths ( -- ) abm abm-insts# @ 0 ?do abm abm-insts i cells + @ abm-synth loop ;
\ hasAssignableMVar (HasAssignableMVar.lean:26-50): a term metavariable,
\ or a level one in a Sort or a constant's universe arguments, that the
\ current depth may assign. A node whose word shows no metavariable of
\ either kind is skipped, the root first (:27, !e.hasMVar).
: abl-assignable? ( leaf -- flag )
  dup lf-mvar? if lf-mvar-assignable? else lf-leaf-level-assignable? abl-level? then ;
: lf-meta-has-assignable? ( e -- flag )
  dup lf-term-mvar-free? if drop false exit then
  ['] abl-assignable? ['] lf-term-mvar-free? lf-term-holds-skip? lf-must ;
\ mkAppMFinal's hasAssignableMVar: one of the new depth left unassigned
\ (the constant's own level metavariables included) is Lean's error; one
\ of an outer depth stays in the term (rw at h's side goal, prover batch
\ B; id.{?v} PUnit.{?v} ?x for an outer ?v).
: abl-closed ( e -- e )
  dup lf-meta-has-assignable? if lf-reject then ;
: abm-run ( -- e )
  abm abm-d @ lf-meta-const-fresh lf-must dup abm abm-app ! lf-infer! abm abm-type !
  begin abm-done? 0= while abm-step repeat abm-synths abm abm-app @ lf-instantiate!
  abl-closed ;
: abm-deeper ( -- e ) ['] abm-run lf-with-new-depth ;
: abm-framed ( d addr n -- e ) abm abm-open abm-deeper ;
: abm-of ( d addr n -- e ) abm-frames ['] abm-framed lf-with-record ;
: lf-mk-app-m-of ( d x1..xn n -- e ) abl-stored abm-of ;
\ The constant c-addr u's declaration under a call's stored cells.
: abl-decl-under ( c-addr u addr n -- d addr n ) 2>r abl-decl 2r> ;
: lf-mk-app-m ( c-addr u x1..xn n -- e ) abl-stored abl-decl-under abm-of ;
: abl-mp-by ( h p c-addr u -- e ) abl-decl -rot 2 lf-mk-app-m-of ;
: lf-mk-eq-mp ( h p -- e ) s" Eq.mp" abl-mp-by ;
: lf-mk-eq-mpr ( h p -- e ) s" Eq.mpr" abl-mp-by ;
\ mkOfEqTrue and mkEqFalse (AppBuilder.lean:636, 657): mkAppM but for
\ their shortcut (above, mkEqTrue).
: abl-app-m1 ( h c-addr u -- e ) abl-decl swap 1 lf-mk-app-m-of ;
: lf-mk-of-eq-true ( h -- h' )
  dup 2 s" eq_true" lf-meta-app-of?
  if lf-term-second@ else s" of_eq_true" abl-app-m1 then ;
: lf-mk-eq-false ( h -- h' )
  dup 2 s" of_eq_false" lf-meta-app-of?
  if lf-term-second@ else s" eq_false" abl-app-m1 then ;
\ mkPropExt (602) and mkIffOfEq (738): mkAppM, the second but for its
\ shortcut, the Iff proof inside propext _ _ h'.
: lf-mk-propext ( h -- h' ) s" propext" abl-app-m1 ;
\ mkApp3 (mkConst propext) a b h, as it stands (Rewrite.lean:99): no
\ type inferred, so h may hold open metavariables, as rw's rule does.
: lf-mk-propext-app ( a b h -- e ) 3 s" propext" lf-mk-const0 lf-mk-apply ;
: lf-mk-iff-of-eq ( h -- h' )
  dup 3 s" propext" lf-meta-app-of?
  if lf-term-second@ else s" Iff.of_eq" abl-app-m1 then ;
\ mkAppOptM (402): the mask stored after the entries, then kept in the
\ frame, which it marks as mkAppOptM's.
: abo-framed ( d addr n -- e )
  2dup cells + @ abm tuck abm-mask ! true swap abm-opt ! abm-framed ;
: abo-stored ( x1..xn mask n -- addr n ) 1+ abl-stored 1- ;
: abo-of ( d addr n -- e ) abm-frames ['] abo-framed lf-with-record ;
: lf-mk-app-opt-m ( c-addr u x1..xn mask n -- e ) abo-stored abl-decl-under abo-of ;
\ mkDecide (570): mkAppOptM Decidable.decide #[p, none]: entry 0 some p
\ (mask bit 0), entry 1 none (its cell 0 ignored).
: lf-mk-decide ( p -- e ) s" Decidable.decide" rot 0 1 2 lf-mk-app-opt-m ;
\ mkDecideProof (574): of_decide_eq_true p I h, h the hint id (decide p
\ I = true) (Eq.refl true) (mkExpectedPropHint), I the instance of dec,
\ mkDecide p's term (mkAppM's p and I, read off h's type).
: abd-refl ( dec -- h ) s" Bool.true" lf-mk-const0 tuck lf-mk-eq swap lf-mk-eq-refl
  swap lf-mk-expected-prop-hint ;
: abd-of-decide ( p i h -- e ) 3 s" of_decide_eq_true" lf-mk-const0 lf-mk-apply ;
: lf-mk-decide-proof-of ( p dec -- h ) dup lf-term-second@ swap abd-refl abd-of-decide ;
: lf-mk-decide-proof ( p -- h ) dup lf-mk-decide lf-mk-decide-proof-of ;
\ mkOfDecideEqTrue (BuiltinSimprocs/Nat.lean:212): of_decide_eq_true p I
\ (Eq.refl true), I mkDecide p's instance, no expected-prop hint.
: abd-true-refl ( -- h ) s" Bool.true" lf-mk-const0 lf-mk-eq-refl ;
: lf-mk-of-decide-eq-true ( p -- h )
  dup lf-mk-decide lf-term-second@ abd-true-refl abd-of-decide ;

\ ---- mkEqNat, mkLENat and mkLTNat (Simp/BuiltinSimprocs/Nat.lean:190,
\ 200-208): mkAppN of R.{l} on Nat, its instance, x and y; the Nat
\ simprocs' terms (simprocs/nat.fs, simprocs/fixed.fs), Lean's one copy.
: abn-head ( c-addr u l -- f ) lf-mk-const1 s" Nat" lf-mk-const0 lf-mk-app ;   \ R.{l} Nat
: abn-names ( lt? -- c-addr u c-addr2 u2 )
  if s" LT.lt" s" instLTNat" else s" LE.le" s" instLENat" then ;
: abn-rel-head ( lt? -- f )   \ R.{0} Nat inst
  abn-names 2>r lf-level-zero-node abn-head 2r> lf-mk-const0 lf-mk-app ;
: abn-rel ( x y lt? -- p ) abn-rel-head 2 swap lf-mk-apply ;
: lf-mk-nat-le ( x y -- p ) false abn-rel ;
: lf-mk-nat-lt ( x y -- p ) true abn-rel ;
: abn-one ( -- l ) lf-level-zero-node lf-level-succ room-result lf-must ;   \ Level.one
: lf-mk-nat-eq ( x y -- p ) s" Eq" abn-one abn-head 2 swap lf-mk-apply ;

\ ---- matchEq? (Meta/MatchUtil.lean:28, matchHelper?): Expr.eq? of t,
\ else of t put through whnf (the transparency in force; its failure
\ thrown). Rewriting's equation; omega and simp later (plan 9.4.8l-I).
: lf-match-eq? ( t -- α a b true | false ) dup lf-eq-app? 0= if lf-whnf! then lf-eq? ;

\ ---- matchNot? (62), matchNe? (71) and matchHEq? (31), each tried on t,
\ then on t put through whnf (matchHelper?, 22): Not p, or an arrow
\ p -> False (Expr.arrow?, its body False or False after whnf:
\ matchFalse); Ne α a b, or a negation of an equation (matchNot?, then
\ matchEq?); HEq α a β b. contradiction's tests (meta-tactic/
\ contradiction.fs). Each X-at word leaves t below false, for the retry.
: abl-false? ( t -- flag )
  dup lf-meta-false? if drop true exit then lf-whnf! lf-meta-false? ;
: abl-closed-body? ( pi -- flag ) lf-term-second@ lf-meta-loose lf-must 0= ;
: abl-arrow? ( t -- dom body true | false )   \ Expr.arrow?
  dup lf-term-pi? if dup abl-closed-body? else false then
  if dup lf-term-first@ swap lf-term-second@ true else drop false then ;
: lf-arrow? ( t -- flag ) dup lf-term-pi? if abl-closed-body? else drop false then ;
: abl-arrow-false? ( t -- p true | false )
  abl-arrow? 0= if false exit then abl-false? if true else drop false then ;
\ matchHelper?: xt ( t -- i*x true | t false ) on t, then on t after whnf.
: abl-helper ( t xt -- i*x true | false )
  >r r@ execute ?dup if r> drop exit then
  lf-whnf! r> execute ?dup if exit then drop false ;
: abl-not-at ( t -- p true | t false )
  dup 1 s" Not" lf-meta-app-of? if lf-term-second@ true exit then
  dup abl-arrow-false? if nip true else false then ;
: lf-match-not? ( t -- p true | false ) ['] abl-not-at abl-helper ;
: abl-eq-of-not ( t -- α a b true | false )
  lf-match-not? if lf-match-eq? else false then ;
\ (matchHelper?'s retry on t after whnf finds nothing more here: whnf
\ unfolds Ne, and matchNot? retries after whnf itself.)
: lf-match-ne? ( t -- α a b true | false )
  dup 3 s" Ne" lf-meta-app-of? if abl-args3 true else abl-eq-of-not then ;
: lf-heq-app? ( t -- flag ) 4 s" HEq" lf-meta-app-of? ;
: abl-heq-at ( t -- α a β b true | t false )
  dup lf-heq-app? if abl-args4 true else false then ;
: lf-match-heq? ( t -- α a β b true | false ) ['] abl-heq-at abl-helper ;
\ The same as one term: t, or t after whnf, an HEq application.
: abl-heq-term ( t -- t flag ) dup lf-heq-app? ;
: lf-match-heq-term? ( t -- heq true | false ) ['] abl-heq-term abl-helper ;
: abl-heq-arg ( heq i -- x ) 4 lf-meta-nth-arg ;

\ ---- mkEqOfHEq (166): eq_of_heq.{u} α a b h when α and β are defeq.
\ lf-heq-homogeneous? is its isDefEq α β and lf-heq-sides its a and b, both
\ shared with heqToEq (subst.fs); they read the HEq term, so nothing is
\ carried four deep.
: lf-heq-homogeneous? ( heq -- heq flag ) dup 0 abl-heq-arg over 2 abl-heq-arg lf-defeq! ;
: lf-heq-sides ( heq -- a b ) dup 1 abl-heq-arg swap 3 abl-heq-arg ;
: abl-heq-parts ( heq -- α a b ) dup 0 abl-heq-arg swap lf-heq-sides ;
: abl-homogeneous ( t -- heq )
  abl-heq-term 0= if lf-reject then lf-heq-homogeneous? 0= if lf-reject then ;
: lf-mk-eq-of-heq ( h -- h' )
  dup abl-infer-d abl-homogeneous abl-heq-parts s" eq_of_heq" abl-eq-app swap lf-mk-app ;
: lf-mk-heq-of-eq ( h -- h' )
  dup abl-infer-d abl-eq s" heq_of_eq" abl-eq-app swap lf-mk-app ;

\ ---- mkEqNDRec (413), mkEqRec (428): a frame per call open.
begin-structure /abr   \ the first six fields in mkAppN's order (abr-apps)
  field: abr-alpha       \ h2's equation: α,
  field: abr-lhs         \ a,
  field: abr-motive      \ the motive,
  field: abr-minor       \ h1,
  field: abr-rhs         \ b
  field: abr-major       \ and h2
  field: abr-opener      \ abr-lam1 or abr-lam2: the motive's level
  2 cells +field abr-name   \ the eliminator's name (c-addr u, 2! and 2@)
end-structure
/abr context-slab: abr-frames
: abr ( -- frame ) abr-frames slab-last ;
\ The motive's type through infer, its one or two binders, then a sort:
\ inferType of the motive with its lambdas opened by new locals, as
\ inferType opens a lambda (lambdaTelescope; infer.fs takes no lambda
\ over a pi, plan FE1c): the type of the body, which must be a sort
\ (else rejected, "invalid motive"). A motive that is no lambda (none of
\ subst's) is not supported yet (thrown unsupported).
: abl-sort-level ( t -- u )
  dup lf-tag-symbolic-sort lf-term-tag? 0= if lf-reject then lf-term-first@ ;
: abr-open ( lam x -- body ) swap lf-term-second@ swap lf-meta-instantiate1 lf-must ;
: abr-lambda ( lam -- lam dom name bi )
  dup lf-term-lam? 0= if lf-unported then
  dup lf-term-first@ 0 lf-binder-default ;
: abr-in1 ( lam x -- u1 ) abr-open lf-infer! abl-sort-level ;
: abr-lam1 ( lam -- u1 ) abr-lambda ['] abr-in1 lf-with-local-decl ;
: abr-in2 ( lam x -- u1 ) abr-open abr-lam1 ;
: abr-lam2 ( lam -- u1 ) abr-lambda ['] abr-in2 lf-with-local-decl ;
: abr-levels ( -- u1 u2 )
  abr abr-motive @ abr abr-opener @ execute abr abr-alpha @ lf-level! ;
: abr-eq! ( -- )
  abr abr-major @ abl-infer-d abl-eq abr abr-rhs ! abr abr-alpha cell-pair! ;
: abr-apps ( c -- e ) abr abr-alpha 6 abl-fold ;   \ mkAppN c #[α, a, motive, h1, b, h2]
: abr-run ( -- e )
  abr abr-major @ lf-eq-refl-app? if abr abr-minor @ exit then
  abr-eq! abr abr-name 2@ abr-levels 2 lf-mk-const abr-apps ;
: abr-framed ( motive h1 h2 xt c-addr u -- e )
  abr abr-name 2! abr abr-opener ! abr abr-major ! abr abr-motive cell-pair! abr-run ;
: abl-rec ( motive h1 h2 xt c-addr u -- e ) abr-frames ['] abr-framed lf-with-record ;
: lf-mk-eq-ndrec ( motive h1 h2 -- e ) ['] abr-lam1 s" Eq.ndrec" abl-rec ;
: lf-mk-eq-rec ( motive h1 h2 -- e ) ['] abr-lam2 s" Eq.rec" abl-rec ;
base !   \ the BASE this file was loaded with
