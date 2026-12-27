\ LeanForth text made from a Lean file, command by command (docs/design/LEANFORTH_TEXT.md,
\ section 4; docs/user/LF_TEXT.md, "From Lean to LeanForth"). Untrusted: cli/text-out.fs
\ reads each command back and compares Lean's trees, and the text is run as any other.
\
\ The text grows at its end. What stands between two commands, blanks and comments, stays
\ in its place: a line comment -- becomes \, a comment /- -/ keeps its text. A command is
\ written as words where it has some, else whole between lean[ and ]lean: on one line, or
\ below lean[ at the column that it has in the Lean file, since Lean may read its lines by
\ their columns.
\
\   text-new ( -- )  an empty text; text-made ( -- c-addr u ) what was written so far
\   header-out ( c-addr u -- )  the file's beginning, up to its first command: as it is,
\       since Lean reads it itself
\   between-out ( c-addr u -- )  what stands before a command, or behind the last
\   in-words ( c-addr u -- flag )  the command written as words; false, nothing written:
\       it has none
\   in-lean ( c-addr u column -- )  the command written as Lean text
\   text-back ( n -- )  the text as it was at the length n
\
\ Example:
\   text-new  s" -- one" between-out  s" end A" 0 in-lean  text-made type
\                              \ prints \ one, and on the next line lean[ end A ]lean
\
\ State: one record in the task's context, wr: the text. Memory that runs out THROWs
\ text-full.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./rows.fs
require ../lib/text-run.fs

text-open
begin-structure /writing
  /slab +field wr-out
end-structure
/writing context-record: wr
: out+ ( c-addr u -- ) wr wr-out slab-append ?room ;
lf-text set-current
: text-new ( -- ) 1 chars wr wr-out slab-ready  wr wr-out slab-clear ;
: text-made ( -- c-addr u ) wr wr-out slab-data ;
: text-back ( n -- ) wr wr-out slab-cut ;
: header-out ( c-addr u -- ) out+ ;
lf-text-private set-current

\ ---- What stands between two words.
: white? ( char -- flag ) bl 1+ < ;
: white-first? ( c-addr u -- flag ) if c@ white? else drop true then ;
: line-begun? ( -- flag )   \ nothing but blanks stands in the last line
  text-made begin dup while 2dup + 1- c@ dup 10 = if drop 2drop true exit then
    white? 0= if 2drop false exit then 1- repeat 2drop true ;
: out-newline ( -- ) s\" \n" out+ ;
: line-ready ( -- ) line-begun? 0= if out-newline then ;
\ The rest of a comment behind its sign, which must stand as a word of its own.
: behind-sign ( c-addr u -- ) 2dup white-first? 0= if s"  " out+ then out+ ;
: up-to ( c-addr u c-addr' -- c-addr u' ) nip over - ;
: line-comment ( c-addr u -- c-addr' u' )   \ from its --
  s" \" out+  2 /string 2dup text-line-end drop {: a u n :}
  a n behind-sign  a u n /string ;
: block-comment ( c-addr u -- c-addr' u' )   \ from its /-
  s" /-" out+  2 /string 2dup comment-rest drop {: a u b v :}
  a u b up-to behind-sign  b v ;
: byte-out ( c-addr u -- c-addr' u' ) over 1 out+ 1 /string ;
: between-step ( c-addr u -- c-addr' u' )
  2dup s" --" string-prefix? if line-comment exit then
  2dup s" /-" string-prefix? if block-comment else byte-out then ;
lf-text set-current
: between-out ( c-addr u -- )
  2dup white-first? 0= if s"  " out+ then
  begin dup while between-step repeat 2drop ;
lf-text-private set-current

\ ---- A command.
80 constant short-command   \ bytes of a Lean text that shares its line with lean[ ]lean
: one-line? ( c-addr u -- flag )
  dup short-command > if 2drop false else text-line-end nip 0= then ;
: spaces-out ( n -- ) 0 ?do s"  " out+ loop ;
: opener-out ( -- ) lean-opener out+ ;
: closer-out ( -- ) lean-closer out+ ;
lf-text set-current
: in-lean ( c-addr u column -- )
  line-ready opener-out  >r 2dup one-line?
  if rdrop s"  " out+ out+ s"  " out+ else out-newline r> spaces-out out+ out-newline then
  closer-out ;
\ A comment on the module, /-! ... -/, has a word of its own.
: in-words ( c-addr u -- flag )
  2dup s" /-!" string-prefix? 0= if 2drop false exit then
  2dup 3 /string white-first? 0= if 2drop false exit then
  line-ready out+ true ;
text-close
base !   \ the BASE this file was loaded with
