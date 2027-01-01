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
\   fresh-line ( n -- )  a new line, n blanks in
\   line-alone ( xt -- flag )   whether what xt ( -- ) writes stays in the line; the text
\       is then as it was
\   word-out ( c-addr u -- )  a word behind a blank, on a new line where there is no room
\   lean-words-out ( c-addr u column -- )  lean[ ]lean around a part of such a command
\   between-out ( c-addr u -- )  what stands before a command, or behind the last
\   in-words ( c-addr u -- flag )  the command written as words; false, nothing written:
\       it has none
\   in-lean ( c-addr u column -- )  the command written as Lean text
\   text-back ( n -- )  the text as it was at the length n
\   blanks-cut ( -- n )  the blanks at the end taken off, n of them;
\   blanks-again ( n k -- )  the text as it was at the length k, with n blanks behind it
\   mark-out ( -- )  a last line, a comment, with the SHA-256 of all before it
\   as-made? ( c-addr u -- flag )  whether a text ends with such a line and is what it was
\       then: nobody has changed it since
\
\ Example:
\   text-new  s" -- one" between-out  s" end A" 0 in-lean  text-made type
\                              \ prints \ one, and on the next line lean[ end A ]lean
\
\ State: one record in the task's context, wr: the text, and a sum being made. Memory that
\ runs out THROWs text-full.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./rows.fs
require ../lib/text-run.fs
require ../lib/sha256.fs

text-open
begin-structure /writing
  /slab +field wr-out
  field: wr-indent           \ where the lines of the command in words go on
  field: wr-alone            \ true: one line is asked for, and another begins no more
  /sha256 +field wr-sha
  32 chars +field wr-digest
  64 chars +field wr-hex
end-structure
/writing context-record: wr
-4463 constant no-line       \ THROW: it does not stay in the line
: out+ ( c-addr u -- ) wr wr-out slab-append ?room ;
: ?another-line ( -- ) wr wr-alone @ if no-line throw then ;
lf-text set-current
: text-new ( -- ) 1 chars wr wr-out slab-ready  wr wr-out slab-clear ;
: text-made ( -- c-addr u ) wr wr-out slab-data ;
: text-back ( n -- ) wr wr-out slab-cut ;
: header-out ( c-addr u -- ) out+ ;
lf-text-private set-current

\ ---- What stands between two words.
: line-begun? ( -- flag )   \ nothing but blanks stands in the last line
  text-made begin dup while 2dup + 1- c@ dup 10 = if drop 2drop true exit then
    lfa-blank? 0= if 2drop false exit then 1- repeat 2drop true ;
: out-newline ( -- ) s\" \n" out+ ;
: line-ready ( -- ) line-begun? 0= if out-newline then ;
\ The rest of a comment behind its sign, which must stand as a word of its own.
: white-first? ( c-addr u -- flag ) if c@ lfa-blank? else drop true then ;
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
: comments-out ( c-addr u -- ) begin dup while between-step repeat 2drop ;
: between-out ( c-addr u -- )
  2dup white-first? 0= if s"  " out+ then comments-out ;
lf-text-private set-current

\ ---- A command.
80 constant short-command   \ bytes of a Lean text that shares its line with lean[ ]lean
: one-line? ( c-addr u -- flag )
  dup short-command > if 2drop false else text-line-end nip 0= then ;
: spaces-out ( n -- ) 0 ?do s"  " out+ loop ;
: opener-out ( -- ) lean-opener out+ ;
: closer-out ( -- ) lean-closer out+ ;
: lean-between-out ( c-addr u column -- )
  >r 2dup one-line?
  if rdrop s"  " out+ out+ s"  " out+
  else out-newline r> spaces-out out+ out-newline then ;
lf-text set-current
: in-lean ( c-addr u column -- ) line-ready opener-out lean-between-out closer-out ;
\ A comment on the module, /-! ... -/, has a word of its own.
: in-words ( c-addr u -- flag )
  2dup s" /-!" string-prefix? 0= if 2drop false exit then
  2dup 3 /string white-first? 0= if 2drop false exit then
  line-ready out+ true ;
lf-text-private set-current

\ ---- The lines of a command in words.
96 constant line-width
: line-length ( -- n ) text-made 10 after-last-char utf8-count ;
: room-for? ( n -- flag ) line-length + 1+ line-width > 0= ;
lf-text set-current
: blanks-cut ( -- n )   \ the blanks at the end taken off: how many
  0 begin text-made dup if + 1- c@ bl = else 2drop false then while
    text-made nip 1- text-back 1+ repeat ;
: blanks-again ( n k -- ) text-back spaces-out ;   \ the text of length k, and n blanks
: fresh-line ( n -- ) ?another-line dup wr wr-indent !
  blanks-cut drop line-ready spaces-out ;
lf-text-private set-current
: ?room-for ( n -- )   \ a blank, or a new line: what comes next has n characters
  line-begun? if drop exit then
  room-for? if s"  " out+ else wr wr-indent @ fresh-line then ;
\ (Lean text over several lines leaves the line of its closer; so do long ones.)
: lean-length ( c-addr u -- n ) 2dup one-line? if utf8-count 12 + else 2drop 5 then ;
lf-text set-current
: word-out ( c-addr u -- ) 2dup utf8-count ?room-for out+ ;
\ (opener: lean[ or by-lean[, for a term or for a step, with ]lean behind it; or `[[ .)
: lean-within ( c-addr u column opener-addr opener-u -- )
  2>r >r 2dup one-line? 0= if ?another-line then 2dup lean-length ?room-for r> 2r> out+
  lean-between-out  line-begun? if wr wr-indent @ spaces-out then ;
: lean-words-out ( c-addr u column opener-addr opener-u -- ) lean-within closer-out ;
lf-text-private set-current
: alone! ( flag -- ) wr wr-alone ! ;
lf-text set-current
: line-alone ( xt -- flag )
  text-made nip >r  true alone!  catch  false alone!  r> text-back
  dup no-line = if drop false exit then  throw true ;
lf-text-private set-current

\ ---- The mark of a text that nobody has changed.
: mark-says ( -- c-addr u )
  s" \ Made by bin/leanforth convert; SHA-256 of all before this line: " ;
: sum-of ( c-addr u -- c-addr' u' )   \ 64 digits, in wr
  wr wr-sha sha256-init  wr wr-sha sha256-update
  wr wr-digest wr wr-sha sha256-final  wr wr-digest wr wr-hex sha256-hex  wr wr-hex 64 ;
lf-text set-current
\ The last line of a text that ends with a line end, or nothing.
: last-line ( c-addr u -- c-addr' u' )
  2dup s\" \n" text-ends? 0= if + 0 exit then  1- 10 after-last-char ;
: mark-out ( -- ) line-ready  text-made sum-of  mark-says out+ out+ out-newline ;
: as-made? ( c-addr u -- flag )
  2dup last-line {: a u l m :}  l m mark-says string-prefix? 0= if false exit then
  a l over - sum-of  l m mark-says nip /string compare 0= ;
text-close
base !   \ the BASE this file was loaded with
