\ Unit test of src/text over all its words at once, without Lean: each word of the table
\ (rows.fs), some words by- and some names, put into each of the places below; and made-up
\ commands of words picked at random. Whatever stands where, the text is a command, a refusal or
\ nothing: never another THROW, a place outside the text, or a change in the cells that
\ lay on the stack before (a word that finds no value of its own takes one of those).
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/texts.fs
require ../../src/text/rows.fs
lf-text order+   lf-text-private order+

\ ---- A text, and what stands under it on the stack.
create tried-text 4000 allot   variable tried-text#
: text+ ( c-addr u -- ) tuck tried-text tried-text# @ + swap move  tried-text# +! ;
: word+ ( c-addr u -- ) text+ s"  " text+ ;
: cells-under ( -- 11 22 33 44 ) 11 22 33 44 ;
: as-they-were? ( x1 x2 x3 x4 -- flag ) 44 = swap 33 = and swap 22 = and swap 11 = and ;
: answered? ( -- flag )   \ one of the three answers, and a place in the text
  tried-text tried-text# @ 0 ['] command-read catch if 2drop drop false exit then
  3 u<  read-to tried-text# @ 1+ u< and ;
variable tried   variable wrong   variable to-show   20 to-show !
: trial ( -- )
  1 tried +!  cells-under answered? >r as-they-were? r> and if exit then
  1 wrong +!  wrong @ to-show @ < if cr tried-text tried-text# @ type then ;

\ ---- Each word in each place: @ is the word.
texts-begin
s" @" text, s" @ x" text, s" @ x end x" text, s" @ x ]" text, s" @ x := 1 end x" text,
s" 1 @" text, s" @[ @ ] def f := 1 end f" text, s" @[ simp[[ @ ]] ] def f := 1 end f" text,
s" def @ := 1 end f" text, s" def f @ := 1 end f" text, s" def f 1 @ := 1 end f" text,
s" def f Nat @ x x := 1 end f" text, s" def f 1 2 @ x := 1 end f" text,
s" def f := @ end f" text, s" def f := 1 @ end f" text, s" def f := 1 2 @ end f" text,
s" def f := 1 2 3 @ end f" text, s" def f := @ x end f" text, s" def f := 1 @ x end f" text,
s" def f := 1 2 @ x end f" text, s" def f := 1 @ x ] end f" text,
s" def f := 1 2 @ x ] end f" text, s" def f := Nat @ x x fun end f" text,
s" def f := [ @ ] end f" text, s" def f := [ 1 @ ] end f" text,
s" def f := << 1 @ >> end f" text, s" def f := 1 @ 2 end f" text,
s" def f := 1 let:= x @ in end f" text, s" def f := 1 end @" text,
s" def f := by @ by-end end f" text, s" def f := by 1 @ by-end end f" text,
s" def f := by 1 2 @ by-end end f" text, s" def f := by 1 2 3 @ by-end end f" text,
s" def f := by @ x by-end end f" text, s" def f := by 1 @ x by-end end f" text,
s" def f := by 1 2 @ x by-end end f" text, s" def f := by @ x ] by-end end f" text,
s" def f := by 1 @ x ] by-end end f" text, s" def f := by @ by-rfl by-end by-end end f" text,
s" def f := by by-simp[ @ ] by-end end f" text, s" def f := by by-simp[ 1 @ ] by-end end f" text,
s" def f := by by-rfl <;> @ by-end end f" text, s" def f := by { @ } by-end end f" text,
s" def f := by 1 by-cases-with | a => @ end by-cases by-end end f" text,
s" def f := 1 calc[ @ 2 = _ by by-rfl by-end ] end f" text,
s" def f := do[ @ ]do end f" text, s" def f := do[ 1 @ ]do end f" text,
s" def f := do[ 1 2 @ ]do end f" text, s" def f := do[ @ x ]do end f" text,
s" def f := do[ 1 @ x ]do end f" text, s" def f := do[ 1 2 @ x ]do end f" text,
s" def f := do[ 1 @ x ] 1 do-run ]do end f" text, s" def f := do[ 1 @ x | 1 do-run ] ]do end f" text,
s" def f := do[ 1 if @ then ]do end f" text, s" def f := do[ 1 if 1 do-run @ ]do end f" text,
s" def f := do[ 1 if 1 do-run else 1 @ 1 do-run then ]do end f" text,
s" def f := do[ try @ end try ]do end f" text, s" def f := do[ try 1 do-run @ ]do end f" text,
s" def f := do[ begin @ again ]do end f" text, s" def f := do[ begin 1 @ 1 do-run repeat ]do end f" text,
s" def f := do[ 1 for: x @ end for ]do end f" text, s" def f := do[ 1 for: x 1 do-run end @ ]do end f" text,
s" def f := do[ 1 match-with | a => @ end match ]do end f" text,
s" def f := do[ 1 match-with | a => 1 do-run @ ]do end f" text,
s" def f := do[ 1 if-let[ @ ] 1 do-run then ]do end f" text,
s" def f := do[ 1 do-let[ x | @ ] ]do end f" text, s" def f := do[ 1 if 1 do-run then @ x ]do end f" text,
s" def f := 1 matches[ @ ] end f" text, s" def f := 1 matches[ x | @ ] end f" text,
s" def f := ~q( @ ) end f" text, s\" def f := 1 @ \"a{_}\" end f" text,
s" def f := 1 match[ | a => @ ] end f" text, s" def f := struct[ field a @ ] end f" text,
s" def f := where field a @ end f" text, s" structure S where @ end S" text,
s" structure S where field a @ end S" text, s" inductive I | @ end I" text,
s" theorem t @" text, s" lean[ x ]lean @" text,
texts-end constant places

: texts# ( table -- n ) 0 swap begin dup c@ while count + swap 1+ swap repeat drop ;
: with-word ( place-addr place-u word-addr word-u -- )
  {: p n a u :}  0 tried-text# !
  p n bounds ?do i c@ [char] @ = if a u else i 1 then text+ loop ;
: in-place ( c-addr u k -- c-addr u ) places texts-at 2over with-word trial ;
: everywhere ( c-addr u -- ) places texts# 0 ?do i in-place loop 2drop ;

\ ---- The words: the table's, and these.
texts-begin
texts+ zer o tw add_comm.{u} h.symm .1 .symm 0 17 + × = f x := end by by-rfl by-exact by-simp
texts+ by-simp[ by-simp-only[ by-simp-only-using[ by-nth-rw[ by-convert-using by-rfl? by- by-:
texts+ by-specialize: +contextual -zeta f} «odd } , ( ) | => ← ]] lean[ ]lean -/ simp[[
s\" \"a\"" text, texts+ `a ``a 'c' ' foo[[ ( )? 
s\" s!\"a{_}\"" text, s\" m!\"a{x}\"" text, s\" \"a{_}{_}\"" text, texts+ do-it do-1 do-
s\" \"" text, s\" \\" text, s\" \n" text,
texts-end constant other-words
: other-word ( k -- c-addr u ) other-words texts-at ;
: others# ( -- n ) other-words texts# ;
create table-words 1000 cells allot   variable table#
: table-word+ ( entry -- ) table# @ cells table-words + !  1 table# +! ;
0 table# !   lf-spellings ' table-word+ name-table-each
: words# ( -- n ) table# @ others# + ;
: a-word ( k -- c-addr u )
  dup others# < if other-word else others# - cells table-words + @ name-entry-name then ;

\ ---- Doubles: a name takes as many values as it has letters, or the rest by 3; + and =
\ are signs, and every notation has two operands.
: takes-double ( c-addr u -- n ) nip 3 mod ;
: sign-double ( c-addr u -- level left right true | false )
  2dup sign-row? if 2>r >r 2drop r> 2r> true exit then
  2dup s" +" compare 0= >r s" =" compare 0= r> or if 65 65 66 true else false then ;
: levels-double ( c-addr u -- level true )
  levels-none  0 level+ sign+ 0 level+ 65 true ;
: every-word ( -- ) words# 0 ?do i a-word everywhere loop ;

T{ words# 300 u> table# @ 1000 u< -> true true }T
T{ every-word wrong @ -> 0 }T       \ without Lean every name is unknown and no sign binds
\ ---- The words that bind the name behind them, and those that take a pattern there. A name
\ that Lean takes for a constructor or leaves as it was would make the text read as
\ another one: tests/elab/text/bound-names.lf has the words that name a value, each with a
\ proof that Lean binds the name, and no-names.lf what is refused. (The others name the
\ variable of a statement, a fact, a name alone, or need Mathlib.) A new word needs a line.
texts-begin
texts+ do-if: where-def termination-by[ termination-by-structural[ open[ open-scoped[
texts+ assert_not_imported[ assert_not_exists[ export[ universe[ include[ omit[
texts+ explicit: explicit:[ default: default:[ implicit: implicit:[ strict-implicit:
texts+ strict-implicit:[ instance: ∈: ∉: ⊆: ⊂: ⊇: ⊃: <: ≤: >: ≥: ≠: by-if: equation:
texts+ if: field by-next by-cases: by-cases!: by-by-contra: by-by-contra!: by-wlog:
texts+ by-wlog!: by-ext: by-suffices: by-tfae-have:
texts-end constant name-words
texts-begin
texts+ do-let:= do-let: do-let← do-let<- do-let←: do-let<-: do-mut:= do-mut: do-mut←
texts+ do-mut<- do-mut←: do-mut<-: do-to:= do-to← do-to<- do-have:= do-have:
texts+ do-haveI': do-haveI':= do-letI': do-letI':= for: for:[ catch: var: var:[ with[
texts+ by-intro[ by-intros[ by-rintro[ by-funext[ by-rename-i[ by-rcases[ by-obtain[
texts+ let: have: letI: haveI: let:= letI:= haveI:= have:= by-have: by-haveI: by-let:
texts+ by-letI: by-set: by-replace: by-have:= by-let:= by-haveI:= by-letI:= by-set:=
texts+ by-replace:= by-by-contra![ by-ext1[ by-introv[ by-ext[ by-choose[ by-choose![
texts-end constant pattern-words
\ Names that a step takes away: behind it none of them is one of the text's.
texts-begin
texts+ by-subst[ by-clear[ by-revert[
texts-end constant taking-words
texts-begin
s" def f := by 1 @ fast by-end end f" text,
s" def f := do[ 1 2 @ fast ]do end f" text,
s" def f := by 1 by-rfl @ fast ] by-end end f" text,
s" def f := do[ 1 @ fast ] ]do end f" text,
s" @ fast end f" text,
s" def f := by 1 2 @ fast by-end end f" text,
s" def f := do[ try 1 do-run @ fast ]do end f" text,
s" structure S where @ fast end S" text,
texts-end constant name-places
texts-begin
s" def f := do[ 1 @ << fast b >> ] ]do end f" text,
s" def f := do[ 1 2 @ << fast b >> ]do end f" text,
s" def f := by 1 @ << fast b >> by-end end f" text,
s" def f := by 1 by-rfl @ << fast b >> by-end end f" text,
s" def f := by 1 2 @ << fast b >> by-end end f" text,
s" def f := do[ try 1 do-run @ << fast b >> ] ]do end f" text,
texts-end constant pattern-places
\ What was bound is still in the memory of the names, though they are let go.
16 constant looked-at
: names-wiped ( -- ) looked-at 0 do 0 0 local+ loop rd rd-locals slab-clear ;
: fast-there? ( -- flag )
  false looked-at 0 do i rd rd-locals slab-at 2@ s" fast" compare 0= or loop ;
: bound-in? ( place-addr place-u word-addr word-u -- flag )
  names-wiped with-word trial fast-there? ;
: binds-in? ( c-addr u places -- flag )
  {: a u table :}  false table texts# 0 ?do i table texts-at a u bound-in? or loop ;
: in-table? ( c-addr u table -- flag )
  {: a u table :}  false table texts# 0 ?do i table texts-at a u compare 0= or loop ;
: as-listed? ( c-addr u -- flag )
  2dup pattern-places binds-in? >r 2dup pattern-words in-table? r> = >r
  2dup name-places binds-in? >r
  2dup name-words in-table? >r 2dup pattern-words in-table? >r
  2dup taking-words in-table? r> or r> or r> = r> and
  dup if nip nip else -rot cr type ."  binds otherwise than listed" then ;
: all-as-listed? ( -- flag ) true words# others# ?do i a-word as-listed? and loop ;
T{ all-as-listed? -> true }T
: fast-given? ( -- flag )   \ a word of the text gives the name; not only: it is known
  false bound# 0 ?do i nth-bound binding-from @ tried-text + 4 s" fast" compare 0= or loop ;
: gives-in? ( c-addr u places -- flag )
  {: a u table :}  false table texts# 0 ?do i table texts-at a u with-word trial fast-given? or loop ;
: any-gives? ( words -- flag )
  {: words :}  false words texts# 0 ?do i words texts-at name-places gives-in? or loop ;
T{ taking-words any-gives?  s" by-intros[" name-places gives-in? -> false true }T
T{ s" def" name-places binds-in?  s" var:" pattern-places binds-in? -> false true }T

' takes-double is takes-of   ' sign-double is sign-of   ' levels-double is levels-of
:noname ( c-addr u -- false ) 2drop false ; is pattern-variable?
T{ every-word wrong @ -> 0 }T

\ ---- Commands of words picked at random, the same in each run.
variable newest-number   2026 newest-number !
: picked ( n -- u )   \ below n
  newest-number @ 1103515245 * 12345 + $7fffffff and dup newest-number !  8 rshift swap mod ;
texts-begin s"  " text, s" def f := " text, s" theorem t " text, s" def f := by " text,
s" structure S where " text, s" @[ " text, s" theorem t 0 0 = := by 1 by-cases-with | a => " text,
texts-end constant beginnings
texts-begin s"  " text, s" end f" text, s" by-end end f" text, s" ] by-end end t" text,
s" end S" text, texts-end constant endings
: one-of ( texts -- c-addr u ) dup texts# picked swap texts-at ;
: random-words ( n -- ) 0 ?do words# picked a-word word+ loop ;
: random-command ( -- )
  0 tried-text# !  beginnings one-of text+  12 picked 1+ random-words  endings one-of text+ ;
: random-commands ( n -- ) 0 ?do random-command trial loop ;
T{ 20000 random-commands wrong @ -> 0 }T

\ ---- The test sees a word that takes a cell of the caller's, and one that THROWs.
: cell-taken ( x -- 'x ) drop 0 ;
: other-throw ( -- ) -4 throw ;
' cell-taken spelled takes-a-cell   ' other-throw spelled throws-another
: seen? ( c-addr u -- flag ) 0 to-show !  0 wrong !  everywhere wrong @ 0<> ;
T{ s" takes-a-cell" seen? s" throws-another" seen? -> true true }T
.( tests/text/every-word.fs: all tests passed) cr bye
