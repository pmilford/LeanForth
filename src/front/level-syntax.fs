\ Universe levels and sorts in natural LeanForth (statement slice A; the
\ owner's decision of 2026-12-02, docs/project/OWNER_DECISIONS.md "Levels
\ read by position"): the words of the natural reader (reader.fs) that
\ build Prop, Sort and Type, and the shape of a level as written, which
\ front/elab-level.fs elaborates (Lean 4.35.0's Elab/Level.lean elabLevel,
\ Elab/BuiltinTerm.lean elabProp, elabSort and elabTypeStx). There are no
\ level words: a level is written with the ordinary ones and read by its
\ place, as Lean reads the argument of Sort and Type with its level parser.
\ - A level as written (lf-level-node?): a universe parameter's name (u,
\   reader.fs's syn-k-universe), _ (a new level metavariable), u v max or
\   u v imax (syn-k-level-op), each with any number of + n after it (the
\   + of reader.fs's notation words, binop% HAdd.hAdd, unchanged: Lean's
\   addLit); a numeral inside one is Level.ofNat.
\ - Prop takes nothing. Sort and Type take the value below them only when
\   it is a level as written (lf-level-value?: a universe's name not yet
\   taken counts), else none: Sort alone is Lean's Sort, Sort 0, which is
\   Prop, and Type alone Type 0. A numeral is never taken (0 Type is the
\   numeral 0, then Type): Lean's Type 2 cannot be written yet. _ is
\   taken, so _ Type is Lean's Type _; f applied to _ and Type is written
\   ' f _ $ Type $.
\ - max and imax stay names (export Max (max) is not built, so no
\   constant has either name yet); in natural text with no ' pending,
\   they build the level's max or imax of the two values below them
\   instead (lfa-const-run's natural meaning here, before the name is
\   resolved), as Lean's level parser reads max and imax, when a
\   universe parameter is among the two (lf-universe-value?), or when
\   both are level operands (_, a numeral, a max or imax, each with any
\   + n after it; the owner's decision of 2026-12-02 on item (h): Sort
\   (max 1 _), imax _ _, max _ 1) and no constant has the name there;
\   otherwise the name is resolved as before (error 1 for both today).
\   Such a max of holes and numerals that no Sort or Type takes is, in
\   a term's place, error 1 at max, as the name's reading gave
\   (elab-term.fs); Lean reads Max.max there, which is not built.
\ - A level that no Sort or Type takes stays a term: front/elab-level.fs
\   answers Lean's Unknown identifier (455) at its universe's name.
\ - A variable named like one of the declaration's universe parameters
\   hides the parameter's name; such a variable below Sort or Type is not
\   supported yet (139), since Lean would read the parameter there.
\ Untrusted: the nodes say what was written; the kernel checks the
\ declaration the elaborator makes. No state of its own; the table
\ lsx-ops is written while loading and read-only afterwards.

require ../lib/lib.fs
require ../lib/texts.fs
require ../core/levels.fs
require ../author/errors.fs
require ../author/declarations.fs
require ../author/runner.fs
require ./syntax.fs
require ./reader.fs

\ ---- The shapes of a level as written.
: lsx-hadd ( -- name ) s" HAdd.hAdd" lfa-intern ;
\ + of a node (u 1 +: Lean's addLit when it is a level).
: lf-level-add? ( node -- flag )
  dup syn-kind@ syn-k-binop = if syn-a@ lsx-hadd = else drop false then ;
\ The node under its chain of +: u 1 + 2 + is u.
: lf-level-base ( node -- node' ) ['] lf-level-add? syn-first-while ;
: lsx-base-kind ( node -- kind ) lf-level-base syn-kind@ ;
: lf-level-node? ( node -- flag )
  lsx-base-kind syn-k-universe syn-k-hole syn-k-level-op one-of3? ;
\ A level as written that names a universe (a max or imax always does).
: lf-universe-node? ( node -- flag )
  lsx-base-kind syn-k-universe syn-k-level-op one-of2? ;

\ ---- The same of a value on the stack: a universe's name (an item of
\ kind name: reader.fs takes a variable's at once) counts, a syntax
\ value by its node, anything else (a number, a stale cell) not.
: lsx-item ( value -- item true | false )
  dup lfa-live? if lfa-slot true else drop false then ;
: lsx-name? ( item -- flag ) lfa-item-kind @ lfa-kind-name = ;
: lsx-syntax? ( item -- flag ) lfa-item-kind @ lfa-kind-syntax = ;
: lsx-node-of ( item xt -- flag )
  over lsx-syntax? if swap lfa-item-first @ swap execute else 2drop false then ;
: lsx-of ( value xt -- flag )
  swap lsx-item 0= if drop false exit then
  dup lsx-name? if 2drop true else swap lsx-node-of then ;
: lf-level-value? ( value -- flag ) ['] lf-level-node? lsx-of ;
: lf-universe-value? ( value -- flag ) ['] lf-universe-node? lsx-of ;

\ ---- Prop, Sort and Type: a sort node at the word, its level's node or -1.
: lsx-sort ( level succ -- t )
  syn-k-sort lfa-here lfn-new swap syn-b! swap syn-a! lfn-value ;
\ A variable named like a universe parameter of the declaration hides it
\ from here on, but Lean keeps the two apart ((u : Nat) (α : Type u) is
\ valid there): such a variable below Sort or Type is not read as the
\ level yet (139, at the sort, with the reason as its detail; statement
\ review G1, 2026-12-02), rather than taken as a term.
: lsx-hiding? ( node -- flag )
  dup syn-kind@ syn-k-var = if syn-a@ lfa-has-universe? else drop false then ;
: lsx-hidden ( -- )
  s" a variable hides the universe parameter of its name" lfa-detail+
  lfa-e-elab-step lfa-fail ;
: lsx-hides? ( value -- flag ) ['] lsx-hiding? lsx-of ;
\ True when value is read as the level; a variable hiding a universe
\ parameter fails the run (lsx-hidden) and gives false (re-check style
\ note: a test that also refuses is no ? word).
: lsx-level-or-refuse ( value -- flag )
  dup lf-level-value? if drop true exit then lsx-hides? if lsx-hidden then false ;
: lsx-level ( [l] -- node|-1 )
  lfa-above 0> if dup lsx-level-or-refuse if lfn>syntax exit then then -1 ;
: lsx-w-prop ( -- t ) -1 0 lsx-sort ;
: lsx-w-sort ( [l] -- t ) lsx-level 0 lsx-sort ;
: lsx-w-type ( [l] -- t ) lsx-level 1 lsx-sort ;
' lsx-w-prop lfa-natural! Prop
' lsx-w-sort lfa-natural! Sort
' lsx-w-type lfa-natural! Type

\ ---- max and imax: the current token's level tag, the test of the two
\ values and the group word's body above the frame, then the node.
texts-begin texts+ max imax
texts-end constant lsx-ops
\ texts-index's test, which takes a cell for the caller: the token needs
\ none, so lsx-tag passes 0, dropped here.
: lsx-token? ( x c-addr u -- flag ) lfa-token compare 0= nip ;
: lsx-tag ( -- tag | -1 )
  0 ['] lsx-token? lsx-ops texts-index dup 0< if exit then lf-level-tag-max + ;
: lsx-plain? ( -- flag ) lfa-kernel-form? lfa-ticked? or ;
: lsx-op ( -- tag | -1 ) lsx-plain? if -1 else lsx-tag then ;
\ An operand of a level's max or imax: a numeral, or a level as written
\ or a numeral's node, each with any + n after it.
: lsx-num? ( node -- flag ) lsx-base-kind syn-k-num = ;
: lsx-operand-node? ( node -- flag ) dup lf-level-node? swap lsx-num? or ;
: lsx-operand? ( value -- flag )
  dup 0< if ['] lsx-operand-node? lsx-of else drop true then ;
: lsx-operands? ( a b -- flag ) lsx-operand? swap lsx-operand? and ;
\ No constant has the token's name here (the resolution the name's
\ reading makes, run before it: its errors stop the run the same way).
: lsx-unresolved? ( -- flag ) lfa-name-space lfa-resolve dup if nip then 0= ;
: lsx-universe? ( a b -- flag ) lf-universe-value? swap lf-universe-value? or ;
: lsx-levels? ( a b -- flag )
  2dup lsx-universe? if 2drop true else lsx-operands? lsx-unresolved? and then ;
: lsx-pair? ( a b body -- a b body flag )
  lfa-above 3 < if false exit then >r 2dup lsx-levels? r> swap ;
: lsx-level-op ( a b body -- a b body tag | a b body -1 )
  lsx-pair? if lsx-op else -1 then ;
: lsx-op-node ( lhs rhs tag -- node )
  syn-k-level-op lfa-here lfn-new swap syn-a! lfn-operands ;
: lsx-w-op ( a b tag -- t ) >r lfn-two r> lsx-op-node lfn-value ;
\ lfa-const-run's meaning before this file, run when the word is no level
\ operation. Every later re-pointing of lfa-const-run must chain to the
\ meaning it finds (action-of, as here): a plain `is` would drop max and
\ imax silently.
action-of lfa-const-run constant lsx-const-before
: lsx-const-run ( body -- )
  lsx-level-op dup 0< if drop lsx-const-before execute else nip lsx-w-op then ;
' lsx-const-run is lfa-const-run
