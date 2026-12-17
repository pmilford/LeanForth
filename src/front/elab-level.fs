\ Universe levels and sorts of the elaborator (statement slice A; the
\ owner's decision of 2026-12-02, docs/project/OWNER_DECISIONS.md "Levels
\ read by position"), ports of Lean 4.35.0's Elab/Level.lean (elabLevel,
\ checkUniverseOffset), Elab/BuiltinTerm.lean (elabProp, elabSort,
\ elabTypeStx) and MetavarContext.lean's LevelMVarToParam.
\ - lf-elab-level ( node -- level outcome ): a level as written
\   (front/level-syntax.fs) as elabLevel reads it: a universe parameter's
\   name its level; _ a new level metavariable (mkFreshLevelMVar); a
\   numeral n Level.ofNat n; l + n l with n successors (addOffset, no
\   simplification); a max or imax its two sides, the right one first as
\   Lean's foldrM, joined by mkLevelMax' or mkLevelIMax' (level-simp.fs).
\   A numeral or an offset above 32 is Lean's error 520 ("Universe level
\   offset `33` exceeds maximum offset `32`", maxUniverseOffset's
\   default; the note Lean adds below is left out); a right side of +
\   that is no numeral is error 32 (Lean's parser takes a numeral only);
\   any other term is error 6; a level nested deeper than el-depth-most
\   is not supported yet (139). Each node visited is the error's place.
\ - lf-elab-sort ( node -- term outcome ): a sort node: Sort l for Sort,
\   Sort (l + 1) for Type, l 0 when none is written (Prop and Sort alone
\   are Sort 0, Type alone Sort 1).
\ - lf-level-culprit ( node -- node|-1 ): where a level as written that
\   reached a term's place fails as Lean's term elaborator meets it, with
\   no auto-bound universe (autoImplicit false): the first imax, which
\   names no constant, or universe parameter's name in elaboration order
\   (max is Max.max, + HAdd.hAdd: their arguments are elaborated in
\   order, left first); elab-term.fs gives Lean's Unknown identifier,
\   455, there. -1 when none fails (a max of holes and numerals, Lean's
\   Max.max of terms, which natural text has no constant for: error 1,
\   the name unknown, as level-syntax.fs reads it; or one nested deeper
\   than el-depth-most).
\ - lf-level-mvar-to-param ( term -- outcome ): Lean's levelMVarToParam
\   as Term.levelMVarToParam calls it (prefix u, the index from 1, every
\   unassigned level metavariable named, none excepted): each unassigned
\   level metavariable of term, in the order Lean's walk meets it (a
\   binder's type before its body, a function before its arguments, a
\   constant's universe arguments from the left, a max's or imax's left
\   side first, an assigned metavariable's value in its place), gets the
\   next name u_i that is no universe parameter of the declaration yet,
\   which becomes the declaration's universe parameter after those it
\   has, so that the declaration's parameters are in Lean's order
\   (sortDeclLevelParams: the user's in their order, then the others by
\   Name.lt, which is the order of u_1 .. u_8 made). A declaration holds
\   at most lf-decl-universe-capacity (8) parameters: one more is not
\   supported yet (139), so the index never passes 8. Naming one at a
\   time (the first unassigned one found, then the walk again) gives
\   Lean's names; the caller instantiates term afterwards with mvars.fs's
\   lf-instantiate-named, which, as levelMVarToParam does, keeps a Sort
\   or constant with no level metavariable and otherwise rebuilds its
\   level, or every universe argument of the constant, one with no
\   metavariable too, each max and imax by Lean's updateMax! and
\   updateIMax! (imax 1 ?u named u_1 is imax 1 u_1, max 1 (succ ?u) is
\   succ u_1, and PProd.{max 1 (succ w), ?v} is PProd.{succ w, u_1}).
\ - lf-level-mvar-first ( term -- level|0 outcome ): the first unassigned
\   level metavariable of term in that order, 0 when none (elab-decl.fs:
\   a def's, which Lean names after the value, is not supported yet).
\ - lf-level-first ( term xt -- level|0 outcome ): the first level in that
\   order that xt ( level -- flag ) answers true for (closure.fs: a
\   universe parameter not yet met, Closure's collectLevel); xt must not
\   start a walk.
\ - lf-universe-name ( i -- name ): u_i, for i from 1 to 8.
\ - lf-level-add-offset ( level n -- level' outcome ): Lean's
\   Level.addOffset, n successors.
\ Codes: 520 (455, Lean's Unknown identifier, is elab-pending.fs's).
\ Untrusted front-end code: the kernel checks the declaration made.
\ No state of its own: the walks are mvars.fs's search and level walks
\ (mctx-hwalk, mctx-lwalk), the name table u_1 .. u_8 is written while
\ loading.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/bounds.fs
require ../lib/find.fs
require ../lib/texts.fs
require ../lib/decimal.fs
require ../core/terms.fs
require ../core/levels.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/tagged-sort-boundary.fs
require ../present/print-forth.fs
require ../present/print-analysis.fs
require ../author/errors.fs
require ../author/declarations.fs
require ./syntax.fs
require ./level-syntax.fs
require ./dag-walk.fs
require ./mvars.fs
require ./level-simp.fs
require ./elab-pending.fs

520 lfa-lean s" Universe level offset" lfa-code: lf-e-level-offset

\ ---- Offsets: addOffset, and checkUniverseOffset's bound.
32 constant el-offset-most     \ maxUniverseOffset's default
32 constant el-depth-most      \ levels nested deeper are not supported yet
: lf-level-add-offset ( level n -- level' outcome ) lf-level-succs room-result ;
: el-n+ ( n -- ) ['] lf-elab-n+ lf-elab-quoted+ ;
: el-too-far ( n -- n outcome )
  dup el-n+ s"  exceeds maximum offset" lf-elab-rest+ el-offset-most el-n+
  lf-e-level-offset lf-elab-fail ;
: el-offset ( n -- n outcome ) dup el-offset-most > if el-too-far else outcome-ok then ;

\ ---- elabLevel by the node's kind, each node the error's place.
defer el-level ( node depth -- level outcome )
: el-deeper ( node depth -- level outcome ) 1+ el-level ;
: el-number ( n -- level outcome )
  el-offset ok-then? if 0 swap lf-level-add-offset lf-elab-meta else no-result then ;
: el-count ( node -- n outcome )
  dup syn-at@ lf-elab-at! dup syn-kind@ syn-k-num = if syn-a@ el-offset exit then
  drop lfa-e-count lf-elab-fail no-result ;
: el-plus ( level node -- level' outcome )
  syn-c@ el-count ok-then? if lf-level-add-offset lf-elab-meta else nip no-result then ;
: el-add ( node depth -- level outcome )
  over syn-b@ swap el-deeper ok-then? 0= if nip no-result exit then swap el-plus ;
: el-joined ( l r tag -- level outcome )
  lf-level-tag-max = if lf-meta-max else lf-meta-imax then lf-elab-meta ;
\ A max's or imax's right side, then its left (Lean's foldrM).
: el-right ( node depth -- node depth r outcome ) over syn-c@ over el-deeper ;
: el-left ( node depth r -- node l r outcome ) >r over syn-b@ swap el-deeper r> swap ;
: el-op ( node depth -- level outcome )
  el-right ok-then? 0= if nip nip no-result exit then
  el-left ok-then? if rot syn-a@ el-joined else nip nip no-result then ;
: el-universe ( node depth -- level outcome ) drop syn-a@ outcome-ok ;
: el-hole ( node depth -- level outcome ) 2drop lf-level-mvar-new lf-elab-meta ;
: el-numeral ( node depth -- level outcome ) drop syn-a@ el-number ;
: el-term ( node depth -- -1 outcome ) 2drop lfa-e-not-level lf-elab-fail no-result ;
: el-deep ( node depth -- -1 outcome ) 2drop lfa-e-elab-step lf-elab-fail no-result ;
: el-kind ( node depth -- level outcome )
  over lf-level-add? if el-add exit then over syn-kind@ case
    syn-k-universe of el-universe endof  syn-k-hole of el-hole endof
    syn-k-num of el-numeral endof  syn-k-level-op of el-op endof
    drop el-term 0 endcase ;
: el-visit ( node depth -- level outcome )
  over syn-at@ lf-elab-at! dup el-depth-most > if el-deep else el-kind then ;
' el-visit is el-level
: lf-elab-level ( node -- level outcome ) 0 el-level ;

\ ---- elabProp, elabSort and elabTypeStx.
: el-sort-level ( node -- level outcome )
  syn-a@ dup 0< if drop 0 outcome-ok else lf-elab-level then ;
: el-typed ( level node -- level' outcome )
  syn-b@ if lf-level-succ room-result lf-elab-meta else outcome-ok then ;
: lf-elab-sort ( node -- term outcome )
  dup el-sort-level ok-then? 0= if nip no-result exit then
  swap el-typed ok-then? if lf-term-symbolic-sort room-result else no-result then ;

\ ---- A level as written in a term's place: the node Lean fails at,
\ first in elaboration order (a max's sides and a +'s base, left first),
\ or -1 when none fails (deeper than el-depth-most: -1).
: el-max? ( node -- flag )
  dup syn-kind@ syn-k-level-op = if syn-a@ lf-level-tag-max = else drop false then ;
defer el-culprit ( node depth -- node|-1 )
: el-in ( node depth xt -- node|-1 ) rot swap execute swap el-culprit ;
: el-sides ( node depth -- node|-1 )
  1+ 2dup ['] syn-b@ el-in dup 0< if drop ['] syn-c@ el-in else nip nip then ;
: el-leaf-fails ( node -- node|-1 )
  dup syn-kind@ syn-k-universe syn-k-level-op one-of2? 0= if drop -1 then ;
: el-fails ( node depth -- node|-1 )
  over lf-level-add? if 1+ swap syn-b@ swap el-culprit exit then
  over el-max? if el-sides else drop el-leaf-fails then ;
: el-culprit-at ( node depth -- node|-1 )
  dup el-depth-most > if 2drop -1 else el-fails then ;
' el-culprit-at is el-culprit
: lf-level-culprit ( node -- node|-1 ) 0 el-culprit ;

\ ---- levelMVarToParam. The search: a walk down a term's binary nodes
\ (mvars.fs's search walk) whose image is the first unassigned level
\ metavariable met, else 0 (level 0 is zero, never a metavariable); a
\ Sort's level and each universe argument of a constant are searched by
\ mvars.fs's level walk (its edges: a max's or imax's sides, a
\ successor's part, an assigned metavariable's value).
: elv-unset? ( level -- flag ) lf-level-mvar-value dup if nip then 0= ;
: elv-free? ( level -- flag ) dup lf-level-mvar-live? if elv-unset? else drop false then ;
1 cells context-record: elv-want   \ the search's test ( level -- flag )
: elv-build ( node walk -- image )
  over elv-want @ execute if drop exit then
  over mvl-binary? if lf-meta-level-images first-nonzero exit then
  over mvl-succ? if swap mvl-first swap dw-image exit then
  swap mvl-value-of if swap dw-image else drop 0 then ;
: elv-twalk ( -- walk ) mctx mctx-hwalk ;
: elv-in-level ( level -- image )
  ['] elv-build mvl-walk dw-run dup ok? if drop else elv-twalk dw-refuse drop 0 then ;
: elv-has? ( addr k -- addr flag ) over swap lf-pp-level-at elv-in-level 0<> ;
: elv-const ( node -- image )
  lf-const-slot lf-cref-pairs over swap ['] elv-has? find-index
  if lf-pp-level-at elv-in-level else drop 0 then ;
: elv-leaf ( node -- image )
  dup lf-term-tag@ case lf-tag-symbolic-sort of lf-term-first@ elv-in-level endof
    lf-tag-constant of elv-const endof nip 0 swap endcase ;
: elv-tbuild ( node walk -- image )
  over lf-term-binary? if dw-part-images first-nonzero else drop elv-leaf then ;
: lf-level-first ( term xt -- level|0 outcome )
  elv-want ! ['] elv-tbuild ['] dw-want-binary elv-twalk dw-on-terms dw-run ;
: lf-level-mvar-first ( term -- level|0 outcome ) ['] elv-free? lf-level-first ;

\ The names: u_i, mkParamName's prefix u with appendIndexAfter i.
texts-begin texts+ u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8
texts-end constant elv-names
lf-decl-universe-capacity 8 <> [if]
  .( elab-level.fs: names u_1 .. u_8 serve a capacity of 8 universes only) cr abort
[then]
: elv-name ( i -- name ) 1- elv-names texts-at lfa-intern ;
synonym lf-universe-name elv-name   ( i -- name )
\ The next name from index i on that is no universe of the declaration.
: elv-fresh ( i -- i' name )
  begin dup elv-name dup lfa-has-universe? while drop 1+ repeat swap 1+ swap ;
: elv-room? ( -- flag ) lfa-universes nip lf-decl-universe-capacity < ;
: elv-unported ( mvar i -- i outcome ) nip lfa-e-elab-step lf-elab-fail ;
\ mvar named u_i, i from index i on: the declaration's next parameter.
: elv-named ( mvar i -- i' outcome )
  elv-room? 0= if elv-unported exit then
  elv-fresh dup lfa-universe-add lf-level-param 0= if nip outcome-full exit then
  rot swap lf-level-mvar-assign lf-elab-meta ;
\ One round: the first unassigned metavariable named; i' 0 when none is left.
: elv-round ( term i -- term i' outcome )
  over lf-level-mvar-first ok-then? 0= if nip 0 swap exit then
  ?dup if swap elv-named else drop 0 outcome-ok then ;
\ Rounds from index i until none is left or one fails.
: elv-rounds ( term i -- term outcome )
  begin elv-round dup ok? 0= if nip exit then drop dup 0= until drop outcome-ok ;
: lf-level-mvar-to-param ( term -- outcome ) 1 elv-rounds nip ;

base !   \ the BASE this file was loaded with
