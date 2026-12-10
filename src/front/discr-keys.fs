\ Discrimination-tree keys (plan FE1e2; docs/design/FE1E_APPLICATIONS.md
\ §3.2 and §4; S1_INTERFACE.md §2, §4, §9): ports of Lean 4.35.0's
\ DiscrTree.mkPath and getUnifyKeyArgs (Lean/Meta/DiscrTree/Main.lean,
\ lines 200-421) with reduceDT, toNatLit?, isOffset and ignoreArg. Keys
\ go into front/elab-keys.fs's store, where the elaboration data keeps
\ the instances' keys, so a key made here compares with a data key by
\ elab-key=; a constant's key names the declaration of the data's stage
\ (elab-decl-of), a constant the data lacks but the environment has (a
\ definition of the LeanForth text) is a foreign key of its name
\ (elab-key-foreign-new), a query's free variable has its own tag.
\ - lf-dt-path ( type -- k n outcome ): mkPath (Main.lean:329), at
\   reducible transparency: the n keys of type from key k, in Lean's
\   order (a key, then the terms it has: a constant's arguments, first to
\   last, a projection's arguments then its structure, an arrow's domain).
\   Each argument ignoreArg drops is a star: an instance-implicit one, an
\   implicit or strict-implicit one that is no type (isType: whnfD of its
\   type is a Sort; a literal never is), a proof.
\ - lf-dt-key ( e root? list -- k list' outcome ): getUnifyKeyArgs
\   (Main.lean:350, isMatch false), at the configured transparency (the
\   caller's withReducible): e's key at k, e's arguments put on the todo
\   list (a key's first argument comes first off the list). With
\   isDefEqStuckEx (lf-defeq-stuck) a constant application holding a
\   metavariable answers lf-meta-stuck when the constant is reducible, a
\   matcher with a metavariable in a discriminant, or a recursor
\   (Main.lean:359-397); a metavariable is a star; else a read-only or
\   synthetic-opaque one is other.
\ - lf-dt-path-head ( type -- k n outcome ): mkPath with noIndexAtArgs
\   (Main.lean:258-279; simp's hypotheses and bracket terms,
\   SimpTheorems.lean:502, 509): as lf-dt-path, but every argument of an
\   application (not a projection's structure, not an arrow's domain) is
\   a star.
\ - lf-dt-reduce-root ( e -- e' outcome ): reduceDT e with root := true
\   (Main.lean:227-240) alone, outside a path (simp's checkBadRewrite,
\   SimpTheorems.lean:306), under the configuration in force.
\ - lf-dt-reduce ( e -- e' outcome ): DiscrTree.reduce e (Main.lean:204;
\   reduceDT with root := false) alone, under the configuration in force:
\   whnfCore, unfoldDefinition? and strict eta until none acts (ACLt's
\   reduce, ac-lt.fs).
\ - lf-dt-match-key ( e root? list -- k list' outcome ): getMatchKeyArgs
\   (Main.lean:421, isMatch true), as lf-dt-key but a metavariable is
\   always other, never a star (getMatch, discr-tree.fs).
\ - lf-dt-nat-lit ( e -- u flag outcome ): toNatLit? (Main.lean:111).
\ - Todo lists, persistent: lf-dt-nil (-1), lf-dt-cons ( term list --
\   list' outcome ), lf-dt-first ( list -- term ), lf-dt-rest ( list --
\   list' ); lf-dt-star, an entry that is Lean's tmpStar. A list is a
\   chain of (rest, term) cells in the slab dk-cells, shared by every list
\   that extends it, forgotten from a mark (lf-dt-release): lib/runs.fs's
\   runs append at the end and keep no marks, lib/cons.fs hash-conses
\   records; neither is a cons list.
\ - lf-dt-mark ( -- keys texts cells ) and lf-dt-release ( keys texts
\   cells -- ): forget every key, text and list cell made since the mark
\   (a failed lf-dt-path leaves its keys until then); lf-dt-scoped ( i*x
\   xt -- j*x ) runs xt between the two (its results must not be keys).
\ - lf-dt-const? ( head -- const true | false ): a constant head;
\   lf-dt-const-decl ( const -- d true | false ): its declaration in the
\   data's stage (meta-env.fs's lf-menv-data-decl, fed or run mode).
\ reduceDT (Main.lean:203-245) is whnfCore, unfoldDefinition? (whnf.fs's
\ lf-meta-unfold, at the configured transparency) and strict eta,
\ repeated; at a root (reduceUntilBadKey) an unfolding whose head is a
\ bad key (isBadKey: no literal, constant, free variable, projection or
\ pi) is not taken, so `List.map f ∘ List.map g` keeps its constant key.
\ Unsupported: a literal beyond one cell and a string literal (S5), and
\ where the Meta words the keys read (whnf, unfoldDefinition?,
\ inferType, getFunInfoNArgs) are.
\ Outcomes: ok; lf-meta-stuck as above (Meta layer only); unsupported;
\ exhausted when meta-config.fs's budget runs out (one step a key);
\ invalid for a constant no declaration has, a structure the data's stage
\ lacks or a term that is not live; full when a store or the heap has no
\ room. Untrusted.
\ State: the record dk (the key being made) and the slabs dk-cells
\ (todo list cells), dk-args (a spine's arguments, the last first) and
\ dk-kinds (the head's binder kinds), in the checker context (ADR 0009).
\ Not reentrant: the Meta words it calls make no keys. Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/decimal.fs
require ../lib/ucell.fs
require ../core/terms.fs
require ../core/literals.fs
require ../core/string-literals.fs
require ../core/projections.fs
require ../core/local-context.fs
require ../core/mvar-leaves.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../present/binder-table.fs
require ./meta-config.fs
require ./meta-spine.fs
require ./meta-env.fs
require ./term-eqv.fs
require ./mvars.fs
require ./whnf.fs
require ./infer.fs
require ./fun-info.fs
require ./elab-keys.fs
require ./elab-data.fs

-1 constant lf-dt-nil
-2 constant lf-dt-star
begin-structure /tcell   \ a todo list's cell
  field: tc-rest   \ the list after this cell
  field: tc-term   \ its term
end-structure
begin-structure /dk
  field: dk-root   \ true: the root term (no toNatLit? or offset test)
  field: dk-path   \ true: mkPath's pushArgs, false: getUnifyKeyArgs
  field: dk-list   \ the todo list the arguments go on
  field: dk-term   \ the term reduced
  field: dk-h      \ its head (getAppFn)
  field: dk-n      \ its number of arguments
  field: dk-head-only   \ mkPath's noIndexAtArgs: every argument a star
  field: dk-match  \ getMatchKeyArgs (isMatch): a metavariable is other
end-structure
/dk context-record: dk
/tcell context-slab: dk-cells
1 cells context-slab: dk-args
1 cells context-slab: dk-kinds

\ ---- Todo lists.
: dk-at ( list -- addr ) dk-cells slab-at ;
: lf-dt-first ( list -- term ) dk-at tc-term @ ;
: lf-dt-rest ( list -- list' ) dk-at tc-rest @ ;
: dk-cell! ( term list i -- i outcome )
  tuck dk-at tuck tc-rest ! rot swap tc-term ! outcome-ok ;
: lf-dt-cons ( term list -- list' outcome ) 1 dk-cells slab-claim ['] dk-cell! ok-apply3 ;
: lf-dt-mark ( -- keys texts cells ) elab-keys-mark dk-cells slab-count ;
: lf-dt-release ( keys texts cells -- ) dk-cells slab-cut elab-keys-drop ;
: lf-dt-scoped ( i*x xt -- j*x ) lf-dt-mark 2>r >r execute r> 2r> lf-dt-release ;

\ ---- Names and shapes (Lean's constant names, by text).
: dk-head ( -- head ) dk dk-h @ ;
: dk-e ( -- e ) dk dk-term @ ;
: lf-dt-const-decl ( const -- d true | false ) lf-const-name lf-menv-data-decl ;
: lf-dt-const? ( head -- const true | false )
  dup lf-term-const? if true else drop false then ;
: dk-last ( e -- a ) lf-term-second@ ;

\ ---- toNatLit? (Main.lean:111-146): a literal, Nat.zero, Nat.succ x and
\ OfNat.ofNat _ x _ of a numeral x; its value, flag false for none.
: dk-lit-small ( leaf -- u outcome )
  dup lf-lit-small? if lf-lit-cell outcome-ok else drop -1 outcome-unsupported then ;
: dk-ofnat? ( e -- flag ) 3 s" OfNat.ofNat" lf-meta-app-of? ;
: dk-zero? ( e -- flag ) 0 s" Nat.zero" lf-meta-app-of? ;
: dk-end? ( e -- flag ) dup lf-lit-leaf? swap dk-zero? or ;
\ One step down a numeral: ( acc e -- acc' e' more? ).
: dk-nat-step ( acc e -- acc' e' more? )
  dup lf-meta-succ? if dk-last swap 1+ swap true exit then
  dup dk-ofnat? if 1 lf-meta-app-arg true exit then false ;
: dk-numeral? ( e -- flag )
  begin dup dk-end? if drop true exit then 0 swap dk-nat-step rot drop while repeat
  drop false ;
: dk-sum ( acc u -- n outcome ) u+? if outcome-ok else drop -1 outcome-unsupported then ;
: dk-nat-end ( acc e -- u outcome )
  dup dk-zero? if drop outcome-ok exit then
  dk-lit-small ['] dk-sum ok-apply2 ;
: dk-nat-value ( e -- u outcome )
  0 swap begin dup dk-end? 0= while dk-nat-step drop repeat dk-nat-end ;
: lf-dt-nat-lit ( e -- u flag outcome )
  dup dk-numeral? 0= if drop 0 false outcome-ok exit then
  dk-nat-value ok-then? if true outcome-ok else no-result-flag then ;

\ ---- Making keys.
: dk-new ( tag -- k outcome ) lf-meta-spend? if elab-key-new else drop -1
  outcome-exhausted then ;
: dk-text ( c-addr n k -- outcome )
  dup elab-key-text-start >r dup elab-text-room ok-then? 0= if nip nip r> drop exit then
  swap move r> elab-key-text-end outcome-ok ;
: dk-lit-key ( u -- k outcome )
  elab-key-lit dk-new ok-then? 0= if nip no-result exit then
  tuck >r u>decimal r> dk-text ;
: dk-declared ( name -- d outcome )
  lf-menv-data-decl if outcome-ok else -1 outcome-invalid then ;
: dk-ref-key ( d n tag -- k outcome )
  dk-new ok-then? 0= if nip nip no-result exit then
  tuck elab-key-arity! tuck elab-key-ref! outcome-ok ;
\ A constant the data lacks that the environment has (a definition of the
\ LeanForth text, review M3 of 2026-12-04): Lean's key .const name n
\ (Main.lean:290) as the foreign key of its name, which equals another
\ key exactly when that names the same constant; one no declaration has
\ is invalid (lf-menv-find's outcome).
: dk-foreign-key ( name n -- k outcome )
  lf-meta-spend? if elab-key-foreign-new else 2drop -1 outcome-exhausted then ;
: dk-text-key ( name n -- k outcome )
  over lf-menv-find nip dup ok? if drop dk-foreign-key else nip nip no-result then ;
: dk-const-key ( const n -- k outcome )
  swap lf-const-name dup lf-menv-data-decl if nip swap elab-key-const dk-ref-key exit then
  swap dk-text-key ;
: dk-fvar-key ( fvar n -- k outcome ) elab-key-fvar dk-ref-key ;
: dk-idx! ( leaf k -- k ) tuck swap lf-proj-idx swap elab-key-idx! ;
: dk-proj-key ( leaf n -- k outcome )
  over lf-proj-name dk-declared ok-then? 0= if nip nip no-result exit then
  swap elab-key-proj dk-ref-key ok-then? if dk-idx! outcome-ok else nip no-result then ;

\ ---- Putting terms on the list: the spine's arguments, the last first,
\ so that the first comes off first.
: dk-push ( term -- outcome )
  dk dk-list @ lf-dt-cons ok-then? if dk dk-list ! outcome-ok then ;
: dk-arg@ ( j -- a ) dk-args slab-at @ ;
: dk-push-at ( j -- outcome ) dk-arg@ dk-push ;
: dk-push-all ( -- outcome ) dk-args slab-count ['] dk-push-at ok-each ;

\ ---- ignoreArg (Main.lean:77-92), with getFunInfoNArgs' binder kinds.
: dk-kind-copy ( i -- outcome ) lf-meta-param drop dk-kinds slab-push ;
: dk-kinds-copy ( m -- outcome ) dk-kinds slab-clear ['] dk-kind-copy ok-each ;
: dk-kinds-make ( head n -- outcome ) lf-meta-fun-info ok-then? if dk-kinds-copy then ;
: dk-kind ( i -- kind|-1 ) dup dk-kinds slab-count < if dk-kinds slab-at @ else drop -1
  then ;
\ isType: the type's whnf at default transparency (whnfD) is a Sort.
: dk-type? ( a -- flag outcome )
  lf-infer ok-then? 0= if false swap exit then
  lf-meta-whnf-d ok-then? if lf-sort? outcome-ok else false swap then ;
: dk-proof? ( a -- flag outcome ) lf-infer ok-then? if lf-meta-is-prop else false swap
  then ;
: dk-implicit? ( kind -- flag ) lf-binder-implicit lf-binder-strict one-of2? ;
: dk-not-type? ( a -- flag outcome ) dk-type? swap 0= swap ;
\ A literal's type is Nat or String (inferType): no proof and no type,
\ so ignored exactly under an implicit or strict-implicit binder.
: dk-literal? ( a -- flag ) lf-term-tag@ lf-literal-tag? ;
: dk-ignore? ( a kind -- flag outcome )
  dup lf-binder-instance = if 2drop true outcome-ok exit then
  over dk-literal? if nip dk-implicit? outcome-ok exit then
  dk-implicit? if dk-not-type? else dk-proof? then ;
\ Argument j of the slab is parameter n-1-j.
: dk-param ( j -- kind ) dk dk-n @ swap - 1- dk-kind ;
: dk-indexed ( j -- term outcome )
  dup dk-arg@ swap dk-param over swap dk-ignore? ok-then? 0= if nip no-result exit then
  if drop lf-dt-star then outcome-ok ;
: dk-push-arg ( j -- outcome ) dk-indexed ok-then? if dk-push then ;
: dk-push-indexed ( -- outcome ) dk-args slab-count ['] dk-push-arg ok-each ;
\ noIndexAtArgs (Main.lean:258-279, pushWildcards): a star per argument.
: dk-push-star ( j -- outcome ) drop lf-dt-star dk-push ;
: dk-push-stars ( -- outcome ) dk-args slab-count ['] dk-push-star ok-each ;
: dk-push-args ( head -- outcome )
  dk dk-path @ 0= if drop dk-push-all exit then
  dk dk-head-only @ if drop dk-push-stars exit then
  dk dk-n @ dk-kinds-make dup ok? if drop dk-push-indexed then ;

\ ---- reduceDT (Main.lean:203-245): whnfCore, unfoldDefinition?, strict
\ eta, until none acts; at a root (reduceUntilBadKey) an unfolding whose
\ head is a bad key is not taken: the term before it stays.
\ isBadKey (Main.lean:218): a head that is no literal, constant, free
\ variable, projection or pi.
lf-tag-lit lf-tag-str lf-tag-constant lf-tag-fvar lf-tag-projection lf-tag-pi 6 lf-tags
constant dk-key-heads
: dk-bad-key? ( e -- flag ) lf-meta-head lf-term-tag@ dk-key-heads lf-tag-in? 0= ;
: dk-root? ( -- flag ) dk dk-root @ ;
: dk-keep? ( e' -- flag ) dk-bad-key? dk-root? and ;
: dk-unfolded ( e e' -- e'' flag ) dup dk-keep? if drop false else nip true then ;
: dk-unfold ( e -- e' flag outcome )   \ unfoldDefinition? (lf-meta-unfold)
  dup lf-meta-unfold ok-then2? 0= if nip no-result-flag exit then
  if dk-unfolded else drop false then outcome-ok ;
: dk-eta ( e -- e' flag outcome )
  dup lf-term-lam? if lf-meta-eta-expanded else false outcome-ok then ;
: dk-reduce-step ( e -- e' again? outcome )
  lf-whnf-core ok-then? 0= if no-result-flag exit then
  dk-unfold ok-then2? 0= if no-result-flag exit then
  if true outcome-ok else dk-eta then ;
: dk-reduce ( e -- e' outcome )
  begin dk-reduce-step ok-then? 0= if nip no-result exit then 0= until outcome-ok ;
\ DiscrTree.reduceDT e root alone, outside a path, the root flag set for
\ it: with root (reduceUntilBadKey) simp's checkBadRewrite
\ (SimpTheorems.lean:306); without, DiscrTree.reduce (Main.lean:204),
\ ACLt's (ac-lt.fs).
: dk-reduce-as ( e root? -- e' outcome )
  dk-root? >r dk dk-root ! dk-reduce r> dk dk-root ! ;
: lf-dt-reduce-root ( e -- e' outcome ) true dk-reduce-as ;
: lf-dt-reduce ( e -- e' outcome ) false dk-reduce-as ;

\ ---- isOffset (Main.lean:156-170), mkPath's nested constants only; a
\ numeral last argument is tested first, which gives Lean's answer with
\ fewer whnf calls.
: dk-nat-type? ( e -- flag outcome )
  lf-meta-whnf ok-then? if s" Nat" lf-meta-const-named? outcome-ok else false swap then ;
: dk-numeral-last? ( e -- flag ) dk-last dk-numeral? ;
: dk-typed-offset ( e i -- flag outcome )
  over dk-numeral-last? if lf-meta-app-arg dk-nat-type? else 2drop false outcome-ok then ;
: dk-offset? ( e -- flag outcome )
  dup 2 s" Nat.add" lf-meta-app-of? if dk-numeral-last? outcome-ok exit then
  dup 4 s" Add.add" lf-meta-app-of? if 0 dk-typed-offset exit then
  dup 6 s" HAdd.hAdd" lf-meta-app-of? if 1 dk-typed-offset exit then
  lf-meta-succ? outcome-ok ;

\ ---- The keys of each head.
: dk-star ( -- k outcome ) elab-key-star dk-new ;
: dk-other ( -- k outcome ) elab-key-other dk-new ;
: dk-nested? ( -- flag ) dk-root? 0= ;
: dk-args-key ( k outcome -- k outcome ) dup ok? if drop dk-head dk-push-args then ;
: dk-fvar ( -- k outcome ) dk-head dk dk-n @ dk-fvar-key dk-args-key ;
: dk-lit ( leaf -- k outcome )
  dup lf-tag-str lf-term-tag? if drop -1 outcome-unsupported exit then
  dk-lit-small ['] dk-lit-key ok-apply ;
\ A projection (Main.lean:290-299): its structure goes on before the
\ arguments; under mkPath a class's structure is no_index, a star.
: dk-class-struct? ( leaf -- flag ) lf-proj-name lf-menv-class? ;
: dk-struct ( proj -- term )
  dup lf-proj-struct swap lf-proj-leaf dk-class-struct? dk dk-path @ and
  if drop lf-dt-star then ;
: dk-proj ( -- k outcome )
  dk-head dup dk-struct dk-push dup ok? 0= if nip no-result exit then drop
  lf-proj-leaf dk dk-n @ dk-proj-key dk-args-key ;
\ A metavariable: a star, or other when read-only or synthetic opaque
\ (getUnifyKeyArgs: always a star under isDefEqStuckEx).
: dk-stuck-ex? ( -- flag ) lf-defeq-stuck lf-meta-flag? dk dk-path @ 0= and ;
: dk-mvar ( -- k outcome )
  dk dk-match @ if dk-other exit then
  dk-stuck-ex? dk-head lf-mvar-assignable? or if dk-star else dk-other then ;
: dk-arrow ( -- k outcome )
  dk-head lf-term-first@ dk-push dup ok? 0= if no-result exit then
  drop elab-key-arrow dk-new ;

\ A constant: mkPath's nested numerals and offsets, getUnifyKeyArgs'
\ stuck tests, then the key and its arguments.
: dk-decl ( -- d outcome ) dk-head lf-meta-const-decl ;
: dk-mvar-in? ( from to -- flag )
  swap false -rot ?do dk-e i lf-meta-app-arg lf-meta-mvar-free?
  0= or loop ;
: dk-match-span ( m -- from to ) elab-matcher@ rot drop swap 1+ tuck + ;
: dk-match-arity ( m -- n ) dup elab-matcher-alts nip swap elab-matcher@ rot drop + 1+ + ;
: dk-matcher-stuck? ( d -- flag )
  lf-menv-matcher 0= if false exit then
  dup dk-match-arity dk dk-n @ > if drop false else dk-match-span dk-mvar-in? then ;
: dk-rec? ( d -- flag ) lf-menv-kind lf-kind-recursor = ;
: dk-stuck-const? ( d -- flag outcome )
  dup lf-menv-reducible? ok-then? 0= if nip false swap exit then
  if drop true outcome-ok exit then
  dup dk-matcher-stuck? if drop true else dk-rec? then outcome-ok ;
: dk-unify-stuck ( -- outcome )
  dk-stuck-ex? dk-e lf-meta-mvar-free? 0= and 0= if outcome-ok exit then
  dk-decl ok-then? 0= if exit then
  dk-stuck-const? ok-then? if if lf-meta-stuck else outcome-ok then then ;
: dk-const-plain ( -- k outcome ) dk-head dk dk-n @ dk-const-key dk-args-key ;
: dk-path-nested ( -- k flag outcome )
  dk-e lf-dt-nat-lit ok-then? 0= if nip no-result-flag exit then
  if dk-lit-key true swap exit then drop
  dk-e dk-offset? ok-then? 0= if -1 false rot exit then
  if dk-star true swap else -1 false outcome-ok then ;
: dk-const-path ( -- k outcome )
  dk-nested? if dk-path-nested ok-then? 0= if nip no-result exit then
    if outcome-ok exit then drop then
  dk-const-plain ;
: dk-const ( -- k outcome )
  dk dk-path @ if dk-const-path exit then
  dk-unify-stuck dup ok? if drop dk-const-plain else no-result then ;

: dk-other-head ( head tag -- k outcome )
  case lf-tag-fvar of drop dk-fvar endof   lf-tag-mvar of drop dk-mvar endof
    lf-tag-pi of drop dk-arrow endof   >r drop dk-other r> endcase ;
: dk-dispatch ( -- k outcome )
  dk-head dup lf-term-tag@ case
    lf-tag-constant of drop dk-const endof   lf-tag-projection of drop dk-proj endof
    lf-tag-lit of dk-lit endof   lf-tag-str of dk-lit endof   dup >r dk-other-head r>
    endcase ;
\ getUnifyKeyArgs' nested numeral (Main.lean:353-355), before the head.
: dk-unify-lit ( -- k flag outcome )
  dk dk-path @ dk-nested? 0= or if -1 false outcome-ok exit then
  dk-e lf-dt-nat-lit ok-then? 0= if nip no-result-flag exit then
  if dk-lit-key true swap else drop -1 false outcome-ok then ;
: dk-keyed ( -- k outcome )
  dk-unify-lit ok-then? 0= if nip no-result exit then if outcome-ok exit then drop
  dk-dispatch ;
: dk-spined ( e -- outcome )
  dup dk dk-term ! dk-args lf-meta-spine ok-then? 0= if exit then
  dk dk-h ! dk-args slab-count dk dk-n ! outcome-ok ;
: dk-reduced ( e -- k outcome )
  dk-reduce ok-then? 0= if no-result exit then
  dk-spined dup ok? if drop dk-keyed else no-result then ;
: dk-start ( e root? list path? -- e ) dk dk-path ! dk dk-list ! dk dk-root ! ;
: dk-key ( e root? list path? -- k list' outcome )
  dk-start dup lf-dt-star = if drop dk-star else dk-reduced then dk dk-list @ swap ;
: dk-query ( e root? list match? -- k list' outcome ) dk dk-match ! false dk-key ;
: lf-dt-key ( e root? list -- k list' outcome ) false dk-query ;
: lf-dt-match-key ( e root? list -- k list' outcome ) true dk-query ;

\ ---- mkPath: pushArgs from the root until the list is empty, at
\ reducible transparency.
: dk-path-step ( list root? -- list' outcome )
  >r dup lf-dt-first swap lf-dt-rest r> swap true dk-key rot drop ;
: dk-path-loop ( type -- outcome )
  lf-dt-nil lf-dt-cons ok-then? 0= if exit then true
  begin over lf-dt-nil <> while dk-path-step ok-then? 0= if exit then false repeat
  2drop outcome-ok ;
: dk-path-count ( k0 outcome -- k n outcome ) elab-keys# rot tuck - rot ;
: dk-path-run ( type -- k n outcome )   \ the list cells it made forgotten
  elab-keys# swap dk-cells slab-count >r dk-path-loop r> dk-cells slab-cut dk-path-count ;
: dk-path-with ( type head-only? -- k n outcome )
  dk dk-head-only ! false dk dk-match ! ['] dk-path-run lf-tr-reducible lf-meta-at ;
: lf-dt-path ( type -- k n outcome ) false dk-path-with ;
: lf-dt-path-head ( type -- k n outcome ) true dk-path-with ;

base !   \ the BASE this file was loaded with
