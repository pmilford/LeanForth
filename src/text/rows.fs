\ The spellings of a LeanForth text: one table, so that another spelling is a change of one
\ line (docs/design/LEANFORTH_TEXT.md, sections 3, 4 and 11; docs/user/LF_TEXT.md).
\ Untrusted, as read.fs, whose words these are.
\
\ spelled ( xt "spelling" -- ) makes a word of the text. A sign that Lean's own source
\ parses has no entry in the grammar's data, so how it binds stands here: sign-row
\ ( level left right "sign" -- ); sign-row? ( c-addr u -- level left right true | false ).
\ The words that wait for an answer of the owner are marked with their question.
\
\ Example:  s" ->" sign-row? . . . .     \ prints -1 25 0 25
\
\ State: none after loading.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./read.fs
require ../lib/name-table.fs

text-open
lf-text-private set-current
: spelled ( xt "spelling" -- )
  get-current >r lf-spellings set-current create , r> set-current does> @ execute ;

\ ---- Commands.
' declaration spelled theorem
' declaration spelled def
' ended spelled end
' assigned spelled :=
' doc-comment spelled /--
' module-comment spelled /-!
\ A header is Lean's to read, before the first command, and Lean knows no \ comment.
: late-import ( -- )
  s" imports stand before all else, and only /- -/ comments before them: Lean itself reads them"
  refuse ;
' late-import spelled import
' late-import spelled module
' late-import spelled prelude

\ ---- Variables of a declaration.
' binder spelled explicit:
' binders spelled explicit:[

\ ---- Values.
: next-name ( "name" -- v ) ?open name-token 2drop here-token ;
' next-name spelled '
: lean-word ( -- v ) ?open here-token ;
' lean-word spelled _
' lean-word spelled Prop
' lean-word spelled Type
\ Question 2: a variable's arguments, one by one.
: argument-given ( f arg -- v ) ?open 2 ?values applied ;
' argument-given spelled $

\ ---- Comments.
' line-skipped spelled \
' comment-skipped spelled /-

\ ---- Question 3: Lean text for what has no spelling here.
: lean-opener ( -- c-addr u ) s" lean[" ;
: lean-closer ( -- c-addr u ) s" ]lean" ;
: lean-piece ( "text ]lean" -- | v ) lean-closer lean-text ;
' lean-piece spelled lean[

\ ---- Signs of Lean's own source: an arrow reads any term at its left, and on at its right.
name-table: sign-rows
: sign-row ( level left right "sign" -- )
  parse-name sign-rows name-entry rot , swap , , ;
25 0 25 sign-row →
25 0 25 sign-row ->
lf-text set-current
: sign-row? ( c-addr u -- level left right true | false )
  sign-rows name-table-find dup 0= if exit then
  name-entry-data dup @ swap cell+ dup @ swap cell+ @ true ;
lf-text-private set-current

\ ---- Where reading goes on after a refusal: at the words that begin a command.
name-table: openers
: opener ( "word" -- ) parse-name openers name-entry ;
opener theorem   opener def   opener /--   opener /-!
:noname ( c-addr u -- flag )
  2dup lean-opener is? if 2drop rd rd-phase @ between = exit then
  openers name-table-find 0<> ; is command-begins?
:noname ( "text" c-addr u -- flag )
  2dup s" \" is? if 2drop line-skipped true exit then
  2dup s" /-" is? if 2drop comment-skipped true exit then
  lean-opener is? dup if lean-closer lean-to drop then ; is passed-over?

text-close
base !   \ the BASE this file was loaded with
