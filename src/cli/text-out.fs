\ bin/leanforth convert FILE.lean -o FILE.lf (or elab -o FILE.lf FILE.lean): the LeanForth
\ text of a Lean file, written while the file is elaborated and checked as by elab
\ (docs/user/LF_TEXT.md, "From Lean to LeanForth"; docs/design/LEANFORTH_TEXT.md, section
\ 5). Untrusted: no verdict rests on the text, which is run like any other.
\
\ Each command that Lean's parser read is written by text/write.fs, in words if it has
\ some and else whole in Lean between lean[ and ]lean, and read back at once: the text's
\ own reader and Lean's parser must make of it the tree that Lean has of the file's own
\ command (Lean.Syntax.structEq: all but the places). What does not come back as words
\ stays in Lean; a Lean text that does not come back ends the writing, with the reason and
\ the place. FILE.lf is written only when every command was: then it holds what the Lean
\ file does, but for blanks inside a line that Lean does not see.
\
\ What is told, after all else: the file, how many commands there are and how many of them
\ stand in words, whole in Lean, or are comments. No text is status 2 at least.
\
\ State: one record in the task's context, wt.

base @ decimal
require ./statement.fs
require ../text/step-words.fs

bridge-open
import: command-begin Lean.Syntax.getPos? ( stx canonical? -- option )
import: command-end Lean.Syntax.getTailPos? ( stx canonical? -- option )
lf-text order+ lf-text-private order+
begin-structure /written
  field: wt-at           \ the Lean file is written up to here
  field: wt-ended        \ true: to its end
  field: wt-why          \ why nothing more is written, a String, or 0
  field: wt-worded       \ the commands wholly in words,
  field: wt-mixed        \ those in words with a part in Lean,
  field: wt-lean         \ those whole in Lean,
  field: wt-comments     \ and the comments on the module
  field: wt-put          \ true: FILE.lf is written
end-structure
/written context-record: wt

\ ---- Why there is no text.
: position+ ( s position -- s' )
  {: p :}  p 0 ctor-get unbox n>decimal msg+ s" :" msg+
  p 1 ctor-get unbox n>decimal msg+  p dec ;
: unwritten-at ( c-addr u from -- )   \ the reason, and the place in the Lean file
  s" at " msg-new tx tx-input @ rot position-at position+ s" : " msg+
  -rot msg+ wt wt-why ! ;
: at-command ( c-addr u -- ) wt wt-at @ unwritten-at ;

\ ---- One command.
: offset-of ( option -- offset ) option-take unbox ;
: command-from ( stx -- offset ) counted 0 command-begin offset-of ;
: command-to ( stx -- offset ) counted 0 command-end offset-of ;
: input-between ( from to -- c-addr u ) over - input-text drop rot + swap ;
\ What the text says from the place k on: Lean's tree of it, in its answer r, or 0.
: read-back ( k -- r | 0 )
  text-made rot command-read text-command <> if 0 exit then
  input-of-made dup parsed swap dec ;
: silent? ( r -- flag ) r-messages dup array-size 0= swap dec ;
: each-met? ( stx -- flag )
  dup ends-reading? if drop false exit then  tree-told unmet 0= ;
: as-read? ( stx r -- flag )
  {: stx r :}  r silent? r more-text? 0= and 0= if false exit then
  r hd each-met? if stx r hd same-tree? else false then ;
: comes-back? ( stx k -- flag )
  read-back ?dup 0= if drop false exit then  tuck as-read? swap dec ;
\ In words, if it has some and they come back. (Words begin their line, whatever blanks
\ the Lean file has before the command: the text is measured without them.)
: words-tried ( stx -- flag )
  blanks-cut text-made nip {: stx n k :}
  stx input-text command-words if stx k comes-back? else false then
  dup 0= if n k blanks-again then ;
: lean-tried ( stx c-addr u column -- flag )
  text-made nip {: k :}  in-lean  k comes-back? ;
: comment? ( stx -- flag ) s" moduleDoc" kind-is? ;
\ (The reader has just read the command back: it knows how many Lean texts are in it.)
: worded-count ( stx -- addr )
  comment? if wt wt-comments exit then  lean-parts if wt wt-mixed else wt wt-worded then ;
: counted-as ( addr -- ) 1 swap +! ;
: command-out ( stx from to -- )
  {: stx from to :}  from to input-between {: a u :}  to wt wt-at !
  stx words-tried if stx worded-count counted-as exit then
  stx a u from input-text drop column-in lean-tried if wt wt-lean counted-as exit then
  s" the command does not come back as it was" from unwritten-at ;

\ ---- The whole file, as Lean's loop goes through it.
\ Up to the first command Lean read the text itself; behind it stand comments and blanks.
: gap-out ( from -- )
  wt wt-at @ swap input-between  wt wt-at @ if between-out else header-out then ;
: end-out ( -- ) input-text nip gap-out  true wt wt-ended ! ;
\ Lean's loop asks for nothing behind #exit.
: exit-out ( stx -- )
  command-from gap-out  s\" \n\\ The Lean file ends here, by #exit:" out+
  s\"  what is behind it is left out.\n" out+  true wt wt-ended ! ;
: tree-out ( stx -- )
  dup s" eoi" kind-is? if drop end-out exit then
  dup s" exit" kind-is? if exit-out exit then
  dup command-from dup gap-out over command-to command-out ;
: writing? ( -- flag ) wt wt-why @ wt wt-ended @ or 0= ;
: ?shown-all ( -- )   \ before the first command
  wt wt-at @ if exit then
  input-text bad-place dup 0< if drop exit then
  s" a character that does not show, turns the text or is no UTF-8" rot unwritten-at ;
: command-noted ( r -- )
  ?shown-all  writing? 0= if drop exit then
  dup silent? if hd tree-out exit then
  drop  s" Lean's parser reports an error behind this place" at-command ;
: parse-written ( ictx pmctx mps log -- r )
  {: ictx context mps log :}  ictx tx tx-input !  context tx tx-context !
  ictx counted context counted mps log lean-parse {: r :}
  r context ['] command-noted asking  ictx dec context dec r ;

\ ---- The command line, and the end.
: out-usage ( c-addr u -- ) exit-malformed fail ;
: ?out-usage ( c-addr u flag -- ) if 2drop else out-usage then ;
\ A file that is there is written over only when it is what the converter wrote: not one
\ of somebody's own, nor one that was changed since. (Unless --write-over is given.)
: ours? ( c-addr u -- flag )
  ['] slurp-file catch if 2drop false exit then
  2dup as-made? -rot drop free drop ;
: may-replace? ( c-addr u -- flag )
  el el-over @ if 2drop true exit then
  2dup file-status nip if 2drop true else ours? then ;
: kept-text ( c-addr u -- s )
  msg-new s"  is kept: convert did not make it, or it was changed since" msg+
  s"  (--write-over writes over it)" msg+ ;
: ?may-replace ( c-addr u -- )
  2dup may-replace? if 2drop else kept-text string-text out-usage then ;
: creatable? ( c-addr u -- flag )
  2dup file-status nip 0= if 2drop true exit then
  2dup w/o create-file if drop 2drop false exit then  close-file drop delete-file 0= ;
: ?lf-name ( -- )
  s" -o: the name of a LeanForth text ends in .lf"  out-file s" .lf" text-ends? ?out-usage
  s" -o writes the text of a Lean file, and this is a LeanForth text"
  lf-file? 0= ?out-usage ;
: ?lf-out ( -- )
  to-lf? 0= if exit then  ?lf-name
  out-file ?may-replace
  s" -o: the file cannot be written"  out-file creatable? ?out-usage ;
: writing-readied ( -- ) to-lf? if text-new  ['] parse-written is lean-file-parse then ;
: into-file ( c-addr u -- flag )   \ into FILE.lf
  out-file w/o bin create-file if drop 2drop false exit then
  >r r@ write-file 0=  r> close-file 0= and ;
\ (Asked once more: the run took its time, and somebody may have worked on the file.)
: text-put ( -- )
  to-lf? 0= if exit then  wt wt-why @ wt wt-ended @ 0= or if exit then
  out-file may-replace? 0= if out-file kept-text wt wt-why ! exit then
  mark-out  text-made into-file if true wt wt-put ! exit then
  s" the file cannot be written" msg-new wt wt-why ! ;
: commands# ( -- n ) wt wt-worded @ wt wt-mixed @ + wt wt-lean @ + ;
: .shares ( words mixed lean -- )
  rot .decimal ."  in words, " swap .decimal ."  in words with a part in Lean, "
  .decimal ."  whole in Lean" ;
: t-written ( -- )
  ." LeanForth text written: " out-file .text ." , " commands# .decimal ."  commands: "
  wt wt-worded @ wt wt-mixed @ wt wt-lean @ .shares
  ."  between lean[ and ]lean; and " wt wt-comments @ .decimal
  ."  comments on the module" cr ;
: why-unwritten ( -- c-addr u )
  wt wt-why @ ?dup if string-text else s" the file was not read to its end" then ;
: t-unwritten ( -- )
  ." no LeanForth text was written: " why-unwritten .text cr ;
\ Its fields, but for the first two.
: j-put ( -- )
  commands# s" commands" j-n  wt wt-worded @ s" inWords" j-n
  wt wt-mixed @ s" inPart" j-n
  wt wt-lean @ s" inLean" j-n  wt wt-comments @ s" comments" j-n ;
: j-text-out ( -- )
  j-open s" text" jw jw-key jw jw-open-object
  out-file s" file" j-text  s" written" jw jw-key wt wt-put @ 0<> jw jw-bool
  wt wt-put @ if j-put else why-unwritten s" reason" j-text then
  jw jw-close-object j-close ;
: .text-end ( -- ) wt wt-put @ if t-written else t-unwritten then ;
: text-told ( n -- n' )
  to-lf? 0= of-a-list? or if exit then
  ['] j-text-out ['] .text-end reported
  wt wt-put @ if exit then  drop exit-undecided cli-code!  cli-worst @ ;
\ (On a line of its own, whatever the file's code has printed.)
: line-told ( -- ) to-lf? of-a-list? and if io-flush-all cr j-text-out then ;
' ?lf-out is ?out-file   ' writing-readied is writing-begun   ' text-put is text-out
' text-told is ?text-told   ' line-told is text-line

\ ---- The texts of a list (cli/elab-all.fs): FOLDER/A/B.lf of A/B.lean.
: lean-file? ( c-addr u -- flag ) s" .lean" text-ends? ;
: lf-below ( c-addr u folder-addr folder-u -- s )   \ of a Lean file's path
  msg-new s" /" msg+ -rot below-here 5 - msg+ s" .lf" msg+ ;
\ The folders above a file, those that are not there. (Not Gforth's mkdir-parents: it
\ deletes a file that stands where a folder is to be. Here nothing is made below one, and
\ ?creatable refuses the name.)
: folder-made ( c-addr u -- ) 511 =mkdir drop ;
: folders-made ( c-addr u -- )
  0 ?do dup i + c@ [char] / = if dup i folder-made then loop drop ;
\ What a process printed: its last line, when it is line-told's, and the text before it.
: told-cut ( c-addr u -- c-addr u' line-addr line-u )
  2dup last-line {: a u l m :}
  l m s\" {\"text\":" string-prefix? if a l a - 1- 0 max l m else a u s" " then ;
\ That line read: wt says again what it said in that process.
: said-n ( c-addr object view -- n )
  dup >r json-find if r> json-u if exit then 0 else rdrop 0 then ;
: said-true? ( c-addr object view -- flag )
  dup >r json-find if r> json-kind@ json-true = else rdrop false then ;
: reason! ( c-addr u -- ) msg-new wt wt-why held! ;
: counts-read ( object view -- )
  {: o v :}
  c" inWords" o v said-n wt wt-worded !  c" inPart" o v said-n wt wt-mixed !
  c" inLean" o v said-n wt wt-lean !
  c" comments" o v said-n wt wt-comments ! ;
: said-read ( object view -- )
  2dup counts-read {: o v :}  c" written" o v said-true? wt wt-put !
  c" reason" o v json-find if v json-text@ reason! then ;
order- order-
bridge-close
base !
