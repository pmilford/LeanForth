\ bin/leanforth convert FILE.lean -o FILE.lf (or elab -o FILE.lf FILE.lean): the LeanForth
\ text of a Lean file, written while the file is elaborated and checked as by elab
\ (docs/user/LF_TEXT.md, "From Lean to LeanForth"; docs/design/LEANFORTH_TEXT.md, section
\ 5). Untrusted: no verdict rests on the text, which is run like any other.
\
\ Each command that Lean's parser read is written by text/write.fs, in words if it has
\ some and else as Lean text between lean[ and ]lean, and read back at once: the text's
\ own reader and Lean's parser must make of it the tree that Lean has of the file's own
\ command (text/same.fs says what it passes over). What does not come back as words
\ stays in Lean; a Lean text that does not come back ends the writing, with the reason and
\ the place. FILE.lf is written only when every command was: then it holds what the Lean
\ file does, but for blanks inside a line that Lean does not see.
\
\ What is told, after all else: whether the file is translated in full, how many commands
\ there are, and how many of them are translated (all in words), mixed (words with a Lean
\ part inside: between lean[ and ]lean, or a term or step of Lean's in the [[ ]] of an
\ attribute or in a notation's pattern) or still Lean; Lean text is never called
\ translated or converted (owner, 2026-12-28). No text is status 2 at least. FILE.lf is
\ written whole beside its place and then renamed into it (lib/partial.fs), so that an old
\ text survives a full disk; a link there is refused, never followed or replaced, unless
\ it leads to a stream (a pipe,
\ /dev/null), which is written to as it is.
\
\ State: one record in the task's context, wt.

base @ decimal
require ./statement.fs
require ./elab-output.fs   \ errno+
require ../lib/folders.fs
require ../lib/partial.fs
require ../lib/process.fs
require ../text/round.fs
require ../text/met.fs

bridge-open
import: command-begin Lean.Syntax.getPos? ( stx canonical? -- option )
import: command-end Lean.Syntax.getTailPos? ( stx canonical? -- option )
lf-text order+ lf-text-private order+
begin-structure /written
  field: wt-at           \ the Lean file is written up to here
  field: wt-ended        \ true: to its end
  field: wt-why          \ why nothing more is written, a String, or 0
  field: wt-translated   \ the commands with every part in words,
  field: wt-pictured     \ those in words but for a quotation in Lean's order,
  field: wt-mixed        \ those in words with a Lean part inside,
  field: wt-lean         \ those that are still Lean, the whole command,
  field: wt-comments     \ and the comments on the module
  field: wt-alike        \ how many of them differ from Lean's in what means the same
  field: wt-faults       \ how often the writer itself failed: fault-told
  field: wt-put          \ true: FILE.lf is written
  field: wt-cut          \ true: the Lean file ends at #exit, and something is behind it
end-structure
/written context-record: wt

\ ---- Why there is no text.
: unwritten-at ( c-addr u from -- )   \ the reason, and the place in the Lean file
  s" at " msg-new swap file-place+ s" : " msg+
  -rot msg+ wt wt-why ! ;
: at-command ( c-addr u -- ) wt wt-at @ unwritten-at ;

\ ---- One command.
: offset-of ( option -- offset ) option-take unbox ;
: command-from ( stx -- offset ) counted 0 command-begin offset-of ;
: command-to ( stx -- offset ) counted 0 command-end offset-of ;
: input-between ( from to -- c-addr u ) over - swap input-text drop + swap ;
\ What the text says from the place k on: Lean's tree of it, in its answer r, or 0.
: read-back ( k -- r | 0 )
  text-made rot command-read text-command <> if 0 exit then
  input-of-made dup parsed swap dec ;
: each-met? ( stx -- flag )
  dup ends-reading? if drop false exit then  all-read? ;
\ (Lean's tree of the text goes into words again: what `elab` asks of a text, round.fs.)
: said-the-same? ( stx -- flag )   \ a fault of the second writer: no, and it is told of
  ['] held-against catch ?dup if fault-noted drop false else 0< then ;
: tree-kept? ( stx stx' -- flag )
  tuck same-tree? if said-the-same? else drop false then ;
: as-read? ( stx r -- flag )
  {: stx r :}  r read-whole? 0= if false exit then
  r hd each-met? if stx r hd tree-kept? else false then ;
: comes-back? ( stx k -- flag )
  read-back ?dup 0= if drop false exit then  tuck as-read? swap dec ;
\ In words, if it has some and they come back; and once more with the parentheses that the
\ comparison missed, until it misses no others; then with all that the file has: Lean can
\ have read another tree without them, or none.
: more-pairs-kept? ( stx -- flag )
  pairs-kept if drop true else pairs-all pairs-kept then ;
: words-from ( stx k -- flag )
  {: stx k :}  compared-none
  stx input-text command-words if stx k comes-back? else false then
  dup if exit then  stx more-pairs-kept? if drop  k text-back  stx k recurse then ;
\ (Words begin their line, whatever blanks the Lean file has before the command: the text
\ is measured without them.)
\ With quotations in words, and once more with all of them in Lean's order: what Lean
\ keeps as data must come back sign by sign.
: words-or-pictures ( stx k -- flag )
  pairs-forgotten  2dup words-from if 2drop true exit then
  over holds-quote? 0= if 2drop false exit then
  dup text-back  pairs-forgotten  ['] words-from in-pictures ;
: words-tried ( stx -- flag )
  blanks-cut text-made nip  rot over words-or-pictures
  if 2drop  other-signs? if 1 wt wt-alike +! then  true exit then
  blanks-again false ;
: lean-tried ( stx c-addr u column -- flag )
  text-made nip {: k :}  in-lean  k comes-back? ;
: comment? ( stx -- flag ) s" moduleDoc" kind-is? ;
\ What stands in the [[ ]] of an attribute, and the pattern of a notation, is in Lean's
\ order. Names, numbers, texts and the attribute's own words are arguments, as of any
\ word; a term or a step is Lean text: all that Lean's grammar has as one, but for a name
\ with a dot before it, .lemmasOnly, and _ for none.
: no-more-than-name? ( node -- flag )
  dup s" dotIdent" kind-is? swap s" hole" kind-is? or ;
\ What Lean's grammar has now, asked of a node.
: in-category? ( node c-addr u -- flag )
  {: node a u :}  asked-env a u category-kinds {: kinds :}
  node 1 ctor-get kinds kind-among?  kinds dec ;
: term-or-step? ( node -- flag )
  {: node :}  node no-more-than-name? node leaves# 0= or if false exit then
  node s" term" in-category? if true else node s" tactic" in-category? then ;
: node-found ( flag xt node -- flag' xt deeper? )   \ no further once one is found
  {: found xt node :}  found if true else node xt execute then
  xt over 0= ;
: node-inside? ( stx xt -- flag )   \ xt ( node -- flag ) is true of it or of a part
  {: stx xt :}  false xt ['] node-found stx nodes-each drop ;
\ In a command that has no words of its own: another command, an action of `do` or a step
\ of conv is a program however short, a term or a step of tactics if it is no mere name.
: short-program? ( node -- flag )
  dup s" command" in-category? if drop true exit then
  dup s" doElem" in-category? if drop true else s" conv" in-category? then ;
: program-node? ( node -- flag )
  dup short-program? if drop true exit then
  dup leaves# 2 < if drop false else term-or-step? then ;
: program-inside? ( stx -- flag )   \ below the command itself
  [: ['] program-node? node-inside? ;] any-child? ;
' program-inside? is holds-lean?
\ xt ( i*x stx -- j*x ) on each part that is in Lean's order.
: defines-sign? ( stx -- flag )
  dup s" notation" kind-is? over s" notation3" kind-is? or swap s" mixfix" kind-is? or ;
: sign-command-of ( stx -- stx' )   \ behind `open A in` and scoped[ A ]
  behind-in drop  dup s" scopedNS" kind-is? if 6 child-of then ;
: pattern-each ( i*x xt stx -- j*x )   \ as sign-pattern-out writes them
  {: xt stx :}  stx children# 2 - 4 ?do stx i child-of xt execute loop ;
: lean-ordered-each ( i*x xt stx -- j*x )
  {: xt stx :}  xt stx attributes-each  stx sign-command-of {: sign :}
  sign defines-sign? if xt sign pattern-each then
  sign general? if sign xt execute then ;
: lean-found ( flag stx -- flag' )
  over if drop else ['] term-or-step? node-inside? or then ;
: lean-argument? ( stx -- flag ) false swap ['] lean-found swap lean-ordered-each ;
\ (The reader has just read the command back: it knows how many Lean texts are in it.)
: worded-count ( stx -- addr )
  dup comment? if drop wt wt-comments exit then
  lean-argument? lean-parts or if wt wt-mixed exit then
  picture-parts if wt wt-pictured else wt wt-translated then ;
: counted-as ( addr -- ) 1 swap +! ;
: still-lean+ ( -- ) wt wt-lean counted-as ;
\ A fault of the writer itself costs this command its words, not the file its text: what
\ is written instead was read back as well. It is told of: somebody has to repair it.
: fault-text ( n from -- s )
  s" leanforth convert: " msg-new swap file-place+ s" : an internal fault (THROW " msg+
  swap n>decimal msg+  s" ) while the words of this command were written;" msg+
  s"  it may stand as Lean text" msg+ ;
: fault-told ( from -- )
  fault-taken dup 0= if 2drop exit then
  1 wt wt-faults +!  swap fault-text dup string-text stderr write-line throw  dec ;
: file-column ( offset -- n ) input-text drop column-in ;
: command-out ( stx from to -- )
  {: stx from to :}  from to input-between {: a u :}  to wt wt-at !
  stx words-tried  from fault-told  if stx worded-count counted-as exit then
  stx a u from file-column lean-tried  from fault-told  if still-lean+ exit then
  s" the command does not come back as it was" from unwritten-at ;

\ ---- The whole file, as Lean's loop goes through it.
\ Up to the first command Lean read the text itself; behind it stand comments and blanks.
: gap-out ( from -- )
  wt wt-at @ swap input-between  wt wt-at @ if between-out else header-out then ;
: end-out ( -- ) input-text nip gap-out  true wt wt-ended ! ;
\ Lean's loop asks for nothing behind #exit.
: exit-out ( stx -- )
  command-from gap-out  s\" \n\\ The Lean file ends here, by #exit:" out+
  s\"  what is behind it is left out.\n" out+  true wt wt-ended !  true wt wt-cut ! ;
: tree-command-out ( stx -- )
  dup command-from dup gap-out  over command-to command-out ;
: tree-out ( stx -- )
  dup s" eoi" kind-is? if drop end-out exit then
  dup s" exit" kind-is? if exit-out exit then
  dup tree-command-out  scope-noted ;
: writing? ( -- flag ) wt wt-why @ wt wt-ended @ or 0= ;
: ?shown-all ( -- )   \ before the first command
  wt wt-at @ if exit then  imports-noted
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
: reason! ( c-addr u -- ) msg-new wt wt-why held! ;
\ (The reason is that of the missing text too, which is told after it.)
: out-usage ( c-addr u -- ) 2dup reason! exit-malformed fail ;
: ?out-usage ( c-addr u flag -- ) if 2drop else out-usage then ;
\ A file that is there is written over only when it is what the converter wrote: not one
\ of somebody's own, nor one that was changed since. (Unless --write-over is given.)
: ours? ( c-addr u -- flag )
  ['] slurp-file catch if 2drop false exit then
  2dup as-made? -rot drop free drop ;
: text-goes? ( c-addr u -- flag ) el el-over @ if 2drop true else ours? then ;
: may-replace? ( c-addr u -- flag ) ['] text-goes? -rot may-write? ;
: kept-text ( c-addr u -- s )
  msg-new s"  is kept: convert did not make it, or it was changed since" msg+
  s"  (--write-over writes over it)" msg+ ;
: ?may-replace ( c-addr u -- )
  2dup may-replace? if 2drop else kept-text string-text out-usage then ;
\ A link is not written through (it can lead to the Lean file itself) nor replaced; one
\ that leads nowhere is one too. (One to a stream, partial.fs, is.)
: link? ( c-addr u -- flag )
  2dup stream? if 2drop false else false name-mode stat-link? then ;
: ?no-link ( c-addr u -- )
  link? 0= if exit then
  s" -o: the text's name is that of a link; convert writes neither over it nor through it"
  out-usage ;
: may-change? ( c-addr u -- flag )   \ a file that is there
  r/w open-file if drop false else close-file 0= then ;
: may-make? ( c-addr u -- flag )   \ a file beside it, in its folder
  {: | pt[ /partial ] :}  pt[ partial-init
  pt[ partial-open if false else pt[ partial-drop true then ;
\ Asked before the run: is the folder there and may a file be made in it, and may the one
\ that is there be changed? (A pipe is not opened for that: its reader would end.)
: text-writable? ( c-addr u -- flag )
  2dup stream? if 2drop true exit then
  2dup file-status nip 0= if 2dup may-change? 0= if 2drop false exit then then
  may-make? ;
: text-named? ( c-addr u -- flag )
  2dup s" .lf" text-ends? if 2drop true else stream? then ;
: ?lf-name ( -- )   \ (`convert -o /dev/stdout` has no such name)
  s" -o: the name of a LeanForth text ends in .lf"  text-file text-named? ?out-usage
  s" -o writes the text of a Lean file, and this is a LeanForth text"
  lf-file? 0= ?out-usage ;
: ?lf-out ( -- )
  to-lf? 0= if exit then  ?lf-name
  text-file 2dup ?no-link ?may-replace
  s" -o: the file cannot be written"  text-file text-writable? ?out-usage ;
: writing-readied ( -- ) to-lf? if text-new then ;
: into-file ( c-addr u -- ior )   \ into FILE.lf, all or nothing
  ['] text-goes? text-file text-written ;
: unput ( ior -- s )
  s" the file cannot be written: " msg-new swap errno+ ;
\ (Asked once more: the run took its time, and somebody may have worked on the file.)
: text-put ( -- )
  to-lf? 0= if exit then  wt wt-why @ wt wt-ended @ 0= or if exit then
  text-file may-replace? 0= if text-file kept-text wt wt-why ! exit then
  mark-out  text-made into-file ?dup if unput wt wt-why ! else true wt wt-put ! then ;
\ The shares of the commands: four fields of wt side by side, with a key and a text each.
4 constant #shares
: share ( k -- a-addr ) cells wt wt-translated + ;
texts-begin texts+ translated withPicture mixed stillLean
texts-end constant share-keys
texts-begin
s" translated" text, s" with a picture" text, s" mixed" text, s" still Lean" text,
texts-end constant share-texts
: shares-from ( k -- n ) 0 swap #shares swap ?do i share @ + loop ;
: commands# ( -- n ) 0 shares-from ;
: in-full? ( -- flag ) 1 shares-from 0= ;
\ xt ( addr -- n ) gives what such a field of wt has: here, or in all texts.
: .shares ( xt -- )
  #shares 0 do i if ." , " then
    i share over execute .decimal space  i share-texts texts-at type loop drop ;
: .names-said ( -- )   \ what three of the four names say
  ." with a picture: Forth words, but a quotation in Lean's order, `[[ ]]; "
  ." mixed: Forth words with a Lean part inside, between lean[ and ]lean or in the"
  ."  [[ ]] of an attribute or of grind_pattern, or in a notation's pattern; "
  ." still Lean: the whole command stands as Lean text" cr ;
: t-other-signs ( n -- )
  .decimal ."  of the commands in words have other signs of the same"
  ."  meaning than the Lean file: => for ↦, (x : A) for x : A,"
  ."  a new line for ; or , inferInstanceAs <| T for (T), show T from by for show T by,"
  ."  and a pattern's parentheses" cr ;
: t-faults ( n -- )
  ." internal faults of convert at its commands: " .decimal
  ." ; the error output names each place" cr ;
: t-text-notes ( -- )   \ what the counts leave open
  wt wt-faults @ ?dup if t-faults then
  wt wt-alike @ ?dup if t-other-signs then
  wt wt-cut @ if ." the Lean file ends at #exit: what is behind it is not in the text" cr
  then ;
: .how-far ( -- )
  in-full? if ." translated in full" else ." not fully translated" then ;
: .counts ( -- )
  commands# .decimal ."  commands: "
  ['] @ .shares
  ." ; and " wt wt-comments @ .decimal ."  comments on the module" cr ;
: t-text-written ( -- )
  ." LeanForth file written, " .how-far ." : " text-file .text cr
  text-file .text ." : " .counts
  in-full? of-a-list? or 0= if .names-said then  t-text-notes ;
: why-unwritten ( -- c-addr u )
  wt wt-why @ ?dup if string-text exit then
  wt wt-ended @ if s" the run ended before it" exit then
  s" the file was not read to its end" ;
: t-text-unwritten ( -- )
  ." no LeanForth file was written: " why-unwritten .text cr ;
: j-counts-of ( xt -- )   \ as .shares
  #shares 0 do i share over execute  i share-keys texts-at j-n loop drop ;
\ Its fields, but for the first two.
: j-shares ( -- )
  s" translatedInFull" jw jw-key in-full? jw jw-bool
  commands# s" commands" j-n  ['] @ j-counts-of ;
: j-put ( -- )
  j-shares
  wt wt-comments @ s" comments" j-n  wt wt-alike @ s" otherSigns" j-n
  wt wt-cut @ if s" cutAtExit" jw jw-key true jw jw-bool then ;
: j-text-out ( -- )
  j-open s" text" jw jw-key jw jw-open-object
  text-file s" file" j-text  s" written" jw jw-key wt wt-put @ 0<> jw jw-bool
  wt wt-put @ if j-put else why-unwritten s" reason" j-text then
  jw jw-close-object j-close ;
: .text-end ( -- ) wt wt-put @ if t-text-written else t-text-unwritten then ;
: text-told ( n -- n' )
  to-lf? 0= of-a-list? or if exit then
  ['] j-text-out ['] .text-end reported
  wt wt-put @ if exit then  drop exit-undecided cli-code!  cli-worst @ ;
\ (On a line of its own, whatever the file's code has printed.)
: line-told ( -- ) to-lf? of-a-list? and if io-flush-all cr j-text-out then ;
\ (Without -o Lean's own parser goes through the file as ever.)
:noname ( ictx pmctx mps log -- r ) to-lf? if parse-written else lean-parse then ;
is lean-file-parse
' ?lf-out is ?text-file   ' writing-readied is writing-begun   ' text-put is text-out
' text-told is ?text-told   ' line-told is text-line

\ ---- The texts of a list (cli/elab-all.fs): FOLDER/A/B.lf of A/B.lean.
: lean-file? ( c-addr u -- flag ) s" .lean" text-ends? ;
: lf-below ( c-addr u folder-addr folder-u -- s )   \ of a Lean file's path
  msg-new s" /" msg+ -rot below-here 5 - msg+ s" .lf" msg+ ;
\ What a process printed: its last line, when it is line-told's, and the text before it.
: told-cut ( c-addr u -- c-addr u' line-addr line-u )
  2dup last-line {: a u l m :}
  l m s\" {\"text\":" string-prefix? if a l a - 1- 0 max l m else a u s" " then ;
\ That line read: wt says again what it said in that process.
: said-n ( object view c-addr -- object view n )
  >r 2dup r> -rot json-find if over json-u if exit then then 0 ;
: said-true? ( c-addr object view -- flag )
  dup >r json-find if r> json-kind@ json-true = else rdrop false then ;
: shares-read ( object view -- )   \ (a text of a table lies there counted)
  #shares 0 do i share-keys texts-at drop 1- said-n i share ! loop 2drop ;
: counts-read ( object view -- )
  2dup shares-read  c" comments" said-n wt wt-comments !
  c" otherSigns" said-n wt wt-alike !  2drop ;
: said-read ( object view -- )
  2dup counts-read {: o v :}  c" written" o v said-true? wt wt-put !
  c" cutAtExit" o v said-true? wt wt-cut !
  c" reason" o v json-find if v json-text@ reason! then ;
order- order-
bridge-close
base !
