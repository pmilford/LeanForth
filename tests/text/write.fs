\ Unit tests of src/text/write.fs, without Lean: what stands between two commands (blanks,
\ each kind of comment, one that is not closed), a command whole in Lean (short, long, on
\ several lines, at a column), the comments that have a word; what is taken back; and all of
\ it read again by text/read.fs. Whole files are tests/elab/elab_text.py's.
include ../support/tester.fs
hex require ../../src/text/write.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
T{ [defined] text-made [defined] out+ -> false false }T
lf-text order+

: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
: made= ( c-addr u -- flag ) text-made 2swap is= dup 0= if text-made type cr then ;
: between= ( from-addr from-u c-addr u -- flag ) 2>r text-new between-out 2r> made= ;

\ ---- Between two commands.
T{ text-new s" " made=  s" " s" " between=  s\" \n\n  \t" s\" \n\n  \t" between= -> true true true }T
\ A line comment: its sign becomes \, with a blank behind it; its text stays.
T{ s\" \n-- one -- two\nx" s\" \n\\ one -- two\nx" between= -> true }T
T{ s\" \n--one\n" s\" \n\\ one\n" between=  s\" \n--" s\" \n\\" between=  s\" \n--\n\n" s\" \n\\\n\n" between= -> true true true }T
T{ s\" \n---- a\n" s\" \n\\ -- a\n" between= -> true }T
\ Behind a command on its line a blank comes first.
T{ s\" -- one" s\"  \\ one" between=  s" /- a -/" s"  /- a -/" between= -> true true }T
\ A comment /- -/, also over lines, one in another, and with a line comment's sign inside.
T{ s\" \n/- a\n-- b /- c -/ d -/\n" s\" \n/- a\n-- b /- c -/ d -/\n" between= -> true }T
T{ s\" \n/-a-/-- b" s\" \n/- a-/\\ b" between= -> true }T
\ (One that nothing closes, which Lean's parser refuses before: all of it.)
T{ s\" \n/- a -- b" s\" \n/- a -- b" between= -> true }T
T{ s\" \n-- π≤\n" s\" \n\\ π≤\n" between= -> true }T

\ ---- A command in Lean.
: leaned= ( from-addr from-u column c-addr u -- flag ) 2>r text-new in-lean 2r> made= ;
T{ s" end A" 0 s" lean[ end A ]lean" leaned=  s" end A" 4 s" lean[ end A ]lean" leaned= -> true true }T
T{ s\" a\n  b" 0 s\" lean[\na\n  b\n]lean" leaned=  s\" a\n  b" 2 s\" lean[\n  a\n  b\n]lean" leaned= -> true true }T
\ 80 bytes share the line, 81 do not.
create xs 81 allot   xs 81 char x fill
: long= ( u column -- flag ) text-new xs -rot in-lean  text-made s\" lean[\n" string-prefix? ;
T{ 80 0 long= 81 0 long= -> false true }T
\ It begins a line, or goes on behind blanks.
T{ text-new s" end" 0 in-lean s" end" 0 in-lean  s\" lean[ end ]lean\nlean[ end ]lean" made= -> true }T
T{ text-new s\" \n  " between-out s" end" 2 in-lean  s\" \n  lean[ end ]lean" made= -> true }T
\ A header stays as it is, comments and all.
T{ text-new s\" -- c\nimport A\n" header-out s" end" 0 in-lean  s\" -- c\nimport A\nlean[ end ]lean" made= -> true }T

\ ---- A command in words: so far a comment on the module.
T{ text-new s" /-! # A -/" in-words s" /-! # A -/" made= -> true true }T
T{ text-new s" end A" in-words s" /-!# A -/" in-words s" /-- a -/" in-words s" " in-words s" " made=
   -> false false false false true }T

\ ---- Taken back.
T{ text-new s" end" 0 in-lean text-made nip s\" \nfoo" between-out text-back s" lean[ end ]lean" made= -> true }T
T{ 0 text-back s" " made= -> true }T

\ ---- The mark: the last line holds the sum of what is before it, so a change of any byte
\ shows: in the text, in the line, behind it, or a line taken away.
create copy 400 allot   variable copy#
: kept ( -- ) text-made dup copy# ! copy swap move ;   : copied ( -- c-addr u ) copy copy# @ ;
: byte+ ( n c-addr -- ) dup >r c@ + r> c! ;
: changed-at ( n -- flag )   \ as-made? with the byte at n another one
  kept copy + 1 over byte+ copied as-made? swap -1 swap byte+ ;
: changes-seen ( -- n ) 0 copied nip 0 ?do i changed-at if 1+ then loop ;
T{ text-new s" abc" header-out mark-out text-made as-made?
   s\" abc\n\\ Made by bin/leanforth convert; SHA-256 of all before this line: edeaaff3f1774ad2888673770c6d64097e391bc362d7d6fb34982ddf0efd18cb\n" made=
   -> true true }T
T{ kept changes-seen  copied 1- as-made?  copied 1 /string as-made? -> 0 false false }T
T{ s\" \n" between-out text-made as-made?  s" " as-made?  s\" abc\n" as-made? -> false false false }T
T{ text-new mark-out text-made as-made?  text-made last-line nip text-made nip 1- = -> true true }T
T{ s\" a\nb\n" last-line s" b" is=  s\" a\nb" last-line nip  s\" \n" last-line nip -> true 0 0 }T

\ ---- Read again: each command, and the end.
: reads ( from c-addr u -- flag to )   \ whether the command at from is this Lean text
  2>r text-made rot command-read text-command = command-text 2r> search nip nip and  read-to ;
T{ text-new s\" -- one\n" between-out  s\" def f :=\n  \"]\" -- x\n  1" 0 in-lean  s\"  -- two\n\n" between-out
   s" /-! b -/" in-words  s\" \n/- c -/ " between-out  s" end" 0 in-lean
   0 s\" def f :=\n  \"]\" -- x\n  1" reads s" /-! b -/" reads s" end" reads
   text-made rot command-read text-command = -> true true true true false }T

\ ---- Memory that runs out THROWs text-full.
lf-text-private order+
: no-room ( -- ) outcome-full ?room ;
T{ ' no-room catch text-full = -> true }T
.( tests/text/write.fs: all tests passed) cr bye
