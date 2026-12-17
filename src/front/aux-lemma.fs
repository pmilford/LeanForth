\ Helper theorems in the user's file (plan row FE9, simp family slice 1;
\ .claude/work/briefs/simp-family-plan.md recommendation 1 with its
\ review's B1, B2, SHOULD FIX 1, 5 and 8): Lean 4.35.0's mkAuxLemma
\ (src/lean/Lean/Meta/Tactic/AuxLemma.lean:43-78), mkAuxDeclName and
\ mkUniqueName (CoreM.lean:149-155, 102-120) and inferDefEqAttr
\ (DefEqAttrib.lean:121-141, 159-188). A tactic that restates a theorem
\ (simp's ← and non-Eq rules, SimpTheorems.lean:453-469) declares the
\ restatement as a theorem of its own, named after the theorem being
\ proved, and its proof names it: the declaration is handed to the
\ kernel before that theorem (author/export.fs), so the kernel checks it.
\ - lf-aux-decl-name ( kind -- name ): THM.<infix>_1_<k>, THM the theorem
\   being made, 1 its elaboration's child index (Lean elaborates a
\   theorem's proof asynchronously, MutualDef.lean:1237-1241 and
\   1316-1320: wrapAsyncAsSnapshot's mkChild), k the first index at or
\   above the theorem's counter that no declaration has (mkUniqueName's
\   isConflict: the library's and the file's names); the counter set to
\   k (setDeclNGen). One counter a declaration, from 1, shared by every
\   kind; never put back when a tactic fails (Core.SavedState.restore,
\   CoreM.lean:421-424, keeps auxDeclNGen); each helper's addDecl moves it
\   on by one (AddDecl.lean:169-171, Core.wrapAsync's mkChild,
\   CoreM.lean:576-583). Outside a theorem (a definition: Lean's
\   synchronous elaboration, THM._simp_k with no child index, and the
\   file's shared cache, AuxLemma.lean:29-30): not supported yet (review
\   item 8).
\ - lf-aux-lemma ( type value src defeq kind -- d rfl ): mkAuxLemma
\   (levelParams := src's, cache := true): a helper of type and value
\   (closed terms over src's universe parameters, all kept as Lean keeps
\   them, used or not: handover.fs's lf-handover-aux) made at once, or
\   the one this theorem made already for the same key: its type equal up
\   to alpha-equivalence (Lean's BEq Expr is Expr.eqv, Expr.lean:811;
\   term-eqv.fs's lf-meta-eqv), the same defeq flag and the same universe
\   parameter names (AuxLemma.lean:70-74; isPrivate is the same for every
\   key of a file). d is its declaration (meta-env.fs, visible at once,
\   as addDecl makes it), rfl whether it carries Lean's defeq tag: defeq
\   (the caller's: simp passes inv and the source's tag, SimpTheorems.lean:
\   467-469), else inferDefEqAttr's strict tag (every kind infers it):
\   lf-rfl-proof? of its value and lhs and rhs definitionally equal at
\   implicit transparency, its type opened at transparency all
\   (withEqLhsRhs, DefEqAttrib.lean:37-44, 169), found before the helper
\   is made (a comparison not supported yet stops before anything is
\   made, 93; n + 0 = n's, through isDefEqProjInst since simp batch 5 B,
\   is made and tagged, as Lean's).
\ - lf-aux-lemma-over ( type value addr n defeq kind -- d rfl ): the same
\   with the universe parameters' n names in cells at addr (mkAuxTheorem's
\   levelParams, the closure's u_1 .. u_k: omega/omega.fs).
\ - lf-aux-realized ( name -- flag ): realizeConst's counter step
\   (Meta/Basic.lean:2728-2748): a constant not yet on the theorem's
\   branch (containsOnBranch) is put there and moves the counter on by one
\   (Core.wrapAsyncAsSnapshot's mkChild), true; one there already changes
\   nothing, false. A constant an earlier theorem of the file realized is
\   not on this theorem's branch: pinned Lean's two theorems each
\   realizing dbl.eq_1 both name their next helper _simp_1_2 (simp family
\   slice 2's probe, review SHOULD FIX 13).
\ - lf-aux-brought ( name -- ): a constant that came onto the branch
\   with another's realization (realizeConst's nested realizations run
\   in a state of their own, realizeAndReport, and move nothing on the
\   caller's side): on the branch, the counter kept.
\ - lf-aux-unsure ( -- ): the counter moved by realizations the caller
\   cannot count (equation data that does not name them, eqns.fs):
\   until the next declaration starts, each helper name asked for
\   (lf-aux-decl-name) is not supported yet, never a name other than
\   Lean's.
\ - lf-aux-realize ( type value src name -- d ): the declaration a
\   realization makes in the user's file: a theorem name of type and value
\   (closed terms over src's universe parameters, all kept), handed to the
\   kernel before the theorem being made, visible at once; the file's own
\   declaration of that name when an earlier theorem made it (a
\   realization is shared across the file). Its tag is inferDefEqAttr's
\   (as a helper's), lf-defeq-tag?'s answer for d while the theorem runs.
\   The counter is the caller's (lf-aux-realized).
\ - lf-aux-simp ( -- kind ): simp's kind, infix _simp, the tag inferred.
\ - lf-rfl-proof? ( type proof -- flag ): isRflProofCore
\   (DefEqAttrib.lean:121-141): under the binders both have, Eq.refl a or
\   rfl a, Eq.symm of one, or an application of a constant with Lean's
\   defeq tag (lf-defeq-tag?), for a type that is an Eq.
\ - lf-defeq-tag? ( d -- flag ): Lean's defeq tag of declaration d: a
\   helper's own, else the elaboration data's (simp-data.fs's
\   simp-defeq?); a text theorem's, or one the data lacks, unsupported.
\   The data holds no backward_defeq tag: a head tagged backward_defeq
\   alone counts as untagged, which the strict check would refuse anyway
\   for every theorem Lean tags so itself (DefEqAttrib.lean:175-188).
\ Rollback: a tactic's saved state (tactic-run.fs's tac-state:) keeps the
\ declarations, the visible texts and the cache; a failed branch drops
\ the helpers it made, never the counter.
\ Throws as meta-must.fs's words do: unsupported outside a theorem, for
\ an unknown tag, or where the hand-over refuses. Untrusted: each helper
\ goes to the kernel, which checks it like any theorem.
\ State: the record aux (the counter and a name part being built) and
\ the slabs aux-cache, aux-branch (the names realized on the theorem's
\ branch) and aux-tags (the realized declarations' tags), reset when a
\ declaration starts (author/form.fs's lfa-declaration-fresh), and the
\ slab aux-saves, one entry a save open, forgotten with the saves a run
\ left open (tactic-run.fs's lfr-forget-saves).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/context.fs
require ../lib/decimal.fs
require ../lib/find.fs
require ../author/declarations.fs
require ./meta-must.fs
require ./meta-env.fs
require ./meta-config.fs
require ./term-eqv.fs
require ./telescope.fs
require ./instantiate.fs
require ./app-builder.fs
require ./simp-data.fs
require ./handover.fs
require ./tactic-run.fs

begin-structure /aux
  field: aux-idx              \ the counter: DeclNameGenerator.idx
  field: aux-unsure           \ true: realizations moved it by an amount not known
  /lfa-text +field aux-text   \ the name part being built (namespaces.fs)
end-structure
/aux context-record: aux
begin-structure /auxc       \ a helper made: its key and its declaration
  field: auxc-type  field: auxc-defeq  field: auxc-d  field: auxc-rfl
end-structure
/auxc context-slab: aux-cache
1 cells context-slab: aux-branch   \ names realized on the theorem's branch
begin-structure /auxt       \ a declaration realized in the file: its tag
  field: auxt-d  field: auxt-rfl
end-structure
/auxt context-slab: aux-tags
begin-structure /auxs       \ a tactic's save: the counts as they stood
  field: auxs-decls  field: auxs-texts  field: auxs-cache
  field: auxs-branch  field: auxs-tags
end-structure
/auxs context-slab: aux-saves

\ A kind: the token of a word giving its infix. Every kind's tag is
\ inferred (mkAuxLemma's inferRfl, which simp's call passes true,
\ Meta/Tactic/Simp/SimpTheorems.lean:465); a kind without would add it.
: aux-simp ( -- c-addr u ) s" _simp" ;
' aux-simp constant lf-aux-simp
: aux-infix ( kind -- c-addr u ) execute ;

\ ---- A declaration starts: its counter at 1, its cache empty.
action-of lfa-declaration-fresh constant aux-fresh-before
: aux-fresh ( -- )
  aux-fresh-before execute 1 aux aux-idx ! false aux aux-unsure !
  aux-cache aux-branch aux-tags 3 slabs-clear ;
' aux-fresh is lfa-declaration-fresh
\ Only inside a theorem's proof (review item 8): tactics run inside the
\ declaration being made, whose counter this is.
: aux-in-theorem ( -- ) lfa-this-kind lf-decl-theorem = 0= if lf-unported then ;

\ ---- mkUniqueName: <infix>_1_<k>, the first k free.
: aux+ ( c-addr u -- ) aux aux-text lfa-text+ ;
: aux-part ( kind k -- c-addr u )
  aux aux-text lfa-text-clear swap aux-infix aux+ s" _1_" aux+ u>decimal aux+
  aux aux-text lfa-text ;
: aux-this ( -- name ) lfa-this lf-fdecl-name @ ;
: aux-name-at ( kind k -- name )
  aux-part aux-this -rot lf-name-str 0= if outcome-full lf-must then ;
\ isConflict: a declaration of the file, or one the library has.
: aux-taken? ( name -- flag )
  dup lfa-declared? swap lf-menv-contains? or ;
: aux-next ( -- ) 1 aux aux-idx +! ;
: aux-free ( kind -- name )
  begin dup aux aux-idx @ aux-name-at dup aux-taken? while drop aux-next repeat nip ;
: lf-aux-decl-name ( kind -- name )
  aux-in-theorem aux aux-unsure @ if lf-unported then aux-free ;

\ ---- Lean's defeq tag of a declaration.
: aux-at ( i -- addr ) aux-cache slab-at ;
: aux-d? ( d i -- d flag ) aux-at auxc-d @ over = ;
: aux-made ( d -- i true | false )   \ a helper of this theorem: its entry
  aux-cache slab-count ['] aux-d? find-index ;
: aux-t ( i -- addr ) aux-tags slab-at ;
: aux-t-d? ( d i -- d flag ) aux-t auxt-d @ over = ;
: aux-tagged ( d -- i true | false ) aux-tags slab-count ['] aux-t-d? find-index ;
: lf-defeq-tag? ( d -- flag )
  dup aux-made if nip aux-at auxc-rfl @ exit then
  dup aux-tagged if nip aux-t auxt-rfl @ exit then
  lf-menv-elab 0= if lf-unported then simp-defeq? lf-must ;

\ ---- isRflProofCore (DefEqAttrib.lean:121-141).
: aux-peel ( type proof -- type' proof' flag )   \ both binders: their bodies
  over lf-term-pi? over lf-term-lam? and dup if >r lf-terms-second@ r> then ;
: aux-refl? ( proof -- flag )
  dup 2 s" Eq.refl" lf-meta-app-of? swap 2 s" rfl" lf-meta-app-of? or ;
: aux-symm? ( proof -- flag ) 4 s" Eq.symm" lf-meta-app-of? ;
: aux-head-tagged? ( proof -- flag )
  lf-meta-head dup lf-term-const? 0= if drop false exit then
  lf-meta-const-decl lf-must lf-defeq-tag? ;
: aux-rfl-leaf? ( proof -- flag )
  begin dup aux-symm? while 3 lf-meta-app-arg repeat
  dup aux-refl? if drop true else aux-head-tagged? then ;
: lf-rfl-proof? ( type proof -- flag )
  begin aux-peel 0= until over lf-term-pi? if 2drop false exit then
  swap lf-eq-app? if aux-rfl-leaf? else drop false then ;

\ ---- inferDefEqAttr's strict check (DefEqAttrib.lean:169): the type's
\ binders opened (forallTelescopeReducing at transparency all, then
\ whnf), its sides compared at implicit transparency. The type is an Eq
\ (lf-rfl-proof? found it one, and whnf keeps it), so the refusal of
\ another (Lean's "Not a definitional equality") is only a guard.
: aux-sides ( type -- lhs rhs )
  ['] drop lf-forall-open lf-whnf! lf-eq? 0= outcome-unsupported and lf-must rot drop ;
: aux-strict ( type -- flag )
  ['] aux-sides lf-tr-all lf-meta-at ['] lf-defeq! lf-tr-implicit lf-meta-at ;
: aux-strict? ( type -- flag ) ['] aux-strict lf-with-new-locals ;
: aux-inferred ( type value -- flag )
  over swap lf-rfl-proof? if aux-strict? else drop false then ;

\ ---- The call's request, kept while it runs (it makes no helper inside).
begin-structure /auxr
  field: auxr-type  field: auxr-value  2field: auxr-params   \ the names' cells, count
  field: auxr-defeq  field: auxr-kind
end-structure
/auxr context-record: auxr
: auxr! ( type value addr n defeq kind -- )
  auxr auxr-kind ! 0<> auxr auxr-defeq ! auxr auxr-params 2!
  auxr auxr-value ! auxr auxr-type ! ;
: ar-type ( -- type ) auxr auxr-type @ ;
: ar-value ( -- value ) auxr auxr-value @ ;
: ar-params ( -- addr n ) auxr auxr-params 2@ ;
: ar-defeq ( -- flag ) auxr auxr-defeq @ ;
: ar-kind ( -- kind ) auxr auxr-kind @ ;

\ ---- The cache (AuxLemma.lean:70-74): defeq, the universe parameter
\ names, then the type up to alpha-equivalence.
: aux-params= ( d -- flag ) lf-menv-params cells ar-params cells compare 0= ;
: aux-same? ( e -- flag )
  dup auxc-defeq @ ar-defeq = 0= if drop false exit then
  dup auxc-d @ aux-params= 0= if drop false exit then
  auxc-type @ ar-type lf-meta-eqv lf-must ;
: aux-same-at? ( x i -- x flag ) aux-at aux-same? ;
: aux-hit ( -- d rfl true | false )
  0 aux-cache slab-count ['] aux-same-at? find-index 0= if false exit then
  aux-at dup auxc-d @ swap auxc-rfl @ true ;
: aux-remember ( d rfl -- )   \ under the request's key
  aux-cache slab-claim-one lf-must >r r@ auxc-rfl ! r@ auxc-d !
  ar-defeq r@ auxc-defeq ! ar-type r> auxc-type ! ;

\ ---- A new helper: named, recorded, handed over, visible, the counter
\ on (addDecl), and its tag (AuxLemma.lean:52-69). The tag reads only
\ the type and value, so it is found first: a check not supported yet
\ stops before anything is made.
: aux-record ( addr n name -- i ) lfa-helper-new dup >r lfa-helper-universes! r> ;
: aux-handed ( type value i -- d )
  lfa-decl dup >r -rot lf-handover-aux lf-must r@ lf-menv-add lf-must
  r@ lf-front-aux-handed r> lf-fdecl-name @ lf-menv-find lf-must ;
: aux-new ( -- d )
  ar-type ar-value ar-params ar-kind lf-aux-decl-name aux-record aux-handed aux-next ;
: aux-tag ( -- rfl ) ar-defeq if true exit then ar-type ar-value aux-inferred ;
: aux-made-new ( -- d rfl ) aux-tag aux-new swap 2dup aux-remember ;
: lf-aux-lemma-over ( type value addr n defeq kind -- d rfl )
  aux-in-theorem auxr! aux-hit 0= if aux-made-new then ;
: lf-aux-lemma ( type value src defeq kind -- d rfl )
  2>r lf-menv-params 2r> lf-aux-lemma-over ;

\ ---- realizeConst (Meta/Basic.lean:2728-2748): the branch's names, the
\ counter moved for each new one; the file's declaration made once, its
\ tag kept for the theorem.
: aux-b-named? ( name i -- name flag ) aux-branch slab-at @ over = ;
: aux-on-branch? ( name -- flag )
  aux-branch slab-count ['] aux-b-named? find-index dup if nip then ;
: aux-onto ( name -- flag )   \ put on the branch: whether it was not there
  dup aux-on-branch? if drop false exit then aux-branch slab-push lf-must true ;
: lf-aux-realized ( name -- flag ) aux-in-theorem aux-onto dup if aux-next then ;
: lf-aux-brought ( name -- ) aux-in-theorem aux-onto drop ;
: lf-aux-unsure ( -- ) aux-in-theorem true aux aux-unsure ! ;
: aux-file-decl ( name -- d true | false )
  dup lfa-declared? if lf-menv-find lf-must true else drop false then ;
: aux-tag! ( d rfl -- )
  aux-tags slab-claim-one lf-must tuck auxt-rfl ! auxt-d ! ;
: aux-realize-new ( type value src name -- d )
  dup aux-file-decl if nip nip nip nip exit then
  >r lf-menv-params r> aux-record aux-handed ;
: lf-aux-realize ( type value src name -- d )
  aux-in-theorem 2over aux-inferred >r aux-realize-new
  dup aux-tagged if drop r> drop exit then dup r> aux-tag! ;

\ ---- In a tactic's saved state: the declarations, the visible texts
\ and the cache as they were, put back on a failure (tactic-run.fs).
: aux-fill ( addr -- )
  lfa-decl-count over auxs-decls !  lf-menv-texts# over auxs-texts !
  aux-cache slab-count over auxs-cache !  aux-branch slab-count over auxs-branch !
  aux-tags slab-count swap auxs-tags ! ;
: aux-keep ( -- outcome ) aux-saves slab-claim-one ok-then? if aux-fill outcome-ok then ;
: aux-cut ( addr -- )
  dup auxs-decls @ lfa-decls-cut  dup auxs-texts @ lf-menv-texts-cut
  dup auxs-cache @ aux-cache slab-cut  dup auxs-branch @ aux-branch slab-cut
  auxs-tags @ aux-tags slab-cut ;
: aux-kept ( undo? -- outcome )
  aux-saves slab-last swap if aux-cut else drop then aux-saves slab-drop outcome-ok ;
' aux-keep ' aux-kept tac-state:

base !   \ the BASE this file was loaded with
