\ The spellings of a LeanForth text: one table, so that another spelling is a change of
\ one line (docs/design/LEANFORTH_TEXT.md, sections 3, 4 and 11; docs/user/LF_TEXT.md).
\ Untrusted, as read.fs, whose words these are.
\
\ spelled ( xt "spelling" -- ) makes a word of the text. A sign that Lean's own source
\ parses has no entry in the grammar's data, so how it binds stands here: sign-row
\ ( level left right "sign" -- ); sign-row? ( c-addr u -- level left right true | false ).
\ The owner chose `$`, `lean[ ... ]lean` and `var:` on 2026-12-27.
\
\ Example:  s" ->" sign-row? . . . .     \ prints -1 25 0 25
\
\ State: none after loading.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./command.fs
require ./notation.fs

text-open
lf-text-private set-current
: spelled ( xt "spelling" -- ) parse-name lf-spellings name-entry , ;

\ ---- Commands.
' declaration spelled theorem
' declaration spelled def
' declaration spelled lemma
' declaration spelled abbrev
' instance-named spelled instance
' unnamed spelled example
' variables spelled variable
' ended spelled end
' assigned spelled :=
' doc-comment spelled /--
' module-comment spelled /-!
' marked spelled protected
' marked spelled private
' marked spelled public
' marked spelled noncomputable
' marked spelled nonrec
' marked spelled meta
' marked spelled partial
' marked spelled unsafe
' attributes spelled @[
' block-named spelled namespace
' block-named spelled section
' names-command spelled open
' names-all spelled open[
' names-command spelled universe
' names-all spelled universe[
' names-command spelled include
' names-all spelled include[
\ A header is Lean's to read, before the first command, and Lean knows no \ comment.
: late-import ( -- )
  s" imports stand before all else, and only /- -/ comments before them:" why+
  s"  Lean itself reads them"
  refuse ;
' late-import spelled import
' late-import spelled module
' late-import spelled prelude

\ ---- Variables, and the words that close them.
' explicit spelled explicit:
' explicit-all spelled explicit:[
' implicit spelled implicit:
' implicit-all spelled implicit:[
' strict-implicit spelled strict-implicit:
' strict-implicit-all spelled strict-implicit:[
' instance spelled instance:
' untyped spelled var:
' untyped-all spelled var:[
\ In a set, below something: the sign with a colon.
' bounded spelled ∈:
' bounded spelled ∉:
' bounded spelled ⊆:
' bounded spelled ⊂:
' bounded spelled ⊇:
' bounded spelled ⊃:
' bounded spelled <:
' bounded spelled ≤:
' bounded spelled >:
' bounded spelled ≥:
' bounded spelled ≠:
' arrow-closed spelled fun
' comma-closed spelled ∀
' exists-closed spelled ∃
' exists-closed spelled ∃!
' set-closed spelled {_|_}
' subtype-closed spelled {_//_}

\ ---- Values.
: next-name ( "name" -- v ) ?open next-token ?tickable here-token ;
' next-name spelled '
' itself spelled _
' itself spelled ?_
' itself spelled ..
' itself spelled Prop
' itself spelled Type*
' itself spelled Sort*
' sort-word spelled Type
' sort-word spelled Sort
\ A variable's arguments, one by one.
: argument-given ( f arg -- v ) ?open 2 ?values applied ;
' argument-given spelled $
' named-argument spelled named:
' kept-apart spelled apart
' in-parentheses spelled parens
' indexed spelled _[_]

\ ---- Brackets.
bracket: angle-signs ⟨ ⟩
bracket: list-signs [ ]
: angle-opened ( -- ) angle-signs bracket-opened ;
: angle-closed ( v1 .. vn -- v ) angle-signs bracket-closed ;
: list-opened ( -- ) list-signs bracket-opened ;
bracket: set-signs { }
: set-opened ( -- ) set-signs bracket-opened ;
bracket: tuple-signs ( )
: tuple-opened ( -- ) tuple-signs bracket-opened ;
: opened-square ( -- bracket )   \ which of those that ] closes is open
  set-signs opened-by? if set-signs exit then
  tuple-signs opened-by? if tuple-signs else list-signs then ;
: list-closed ( v1 .. vn -- v ) opened-square bracket-closed ;
' angle-opened spelled <<
' angle-closed spelled >>
' list-opened spelled [
' list-closed spelled ]
' set-opened spelled set[
' tuple-opened spelled tuple[

\ ---- Comments.
' line-skipped spelled \
' comment-skipped spelled /-

\ ---- Lean text, for what has no spelling here.
: lean-opener ( -- c-addr u ) s" lean[" ;
: lean-closer ( -- c-addr u ) s" ]lean" ;
: lean-piece ( "text ]lean" -- | v ) lean-closer lean-text ;
' lean-piece spelled lean[
:noname ( "text" -- p ) 1 rd rd-lean +! lean-closer lean-to ; is lean-part
:noname ( c-addr u -- flag ) lean-opener lfa-token= ; is lean-opener?

\ ---- Signs of Lean's own source (Lean/Parser/Term.lean: arrow, subst): they take any
\ term at their left, and at their right one that can hold the same sign again.
name-table: sign-rows
: sign-row ( level left right "sign" -- )
  parse-name sign-rows name-entry rot , swap , , ;
25 0 25 sign-row →
25 0 25 sign-row ->
75 0 75 sign-row ▸

\ ---- Notations whose kind has another name than their pattern, or whose word has.
pattern-row ¬ ¬_ term¬_
pattern-row if_then_else_ if_then_else_ termIfThenElse
pattern-row _on_ _on_ term_On_
pattern-row ↑_ ↑_ coeNotation
pattern-row ⇑_ ⇑_ coeFunNotation
pattern-row ↥_ ↥_ coeSortNotation
name-table: binding-signs
s" →" binding-signs name-entry   s" ->" binding-signs name-entry
s" ×" binding-signs name-entry   s" ×'" binding-signs name-entry
:noname ( c-addr u -- flag ) binding-signs name-table-find 0<> ; is binding-sign?
lf-text set-current
: sign-row? ( c-addr u -- level left right true | false )
  sign-rows name-table-find dup 0= if exit then
  name-entry-data dup @ swap cell+ dup @ swap cell+ @ true ;
lf-text-private set-current

\ ---- Where reading goes on after a refusal: at the words that begin a command.
name-table: openers
: opener ( "word" -- ) parse-name openers name-entry ;
opener theorem  opener def  opener lemma  opener abbrev  opener instance  opener example
opener namespace  opener section  opener open  opener open[  opener variable
opener universe  opener universe[  opener @[  opener /--  opener /-!
opener protected  opener private  opener public  opener noncomputable
:noname ( c-addr u -- flag )
  2dup lean-opener lfa-token= if 2drop between? exit then
  openers name-table-find 0<> ; is command-begins?
:noname ( "text" c-addr u -- flag )
  2dup s" \" lfa-token= if 2drop line-skipped true exit then
  2dup s" /-" lfa-token= if 2drop comment-skipped true exit then
  lean-opener lfa-token= dup if lean-closer lean-to drop then ; is passed-over?

\ (Last, so that scripts/forth-metrics.py does not take the next row for a definition.)
' ascribed spelled :

text-close
base !   \ the BASE this file was loaded with
