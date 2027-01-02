\ LeanForth texts for `elab` (docs/design/LEANFORTH_TEXT.md, section 5;
\ docs/user/LF_TEXT.md): a file whose name ends in .lf goes through Lean's own front end
\ as a Lean file does, but each of its commands is read by src/text/read.fs first.
\ Untrusted: the kernel checks what Lean makes of it, and the statement printed after each
\ verdict comes from the constant that was judged.
\
\ The hook. Lean's loop calls Lean.Parser.parseCommand for each command. text-hook ( -- ),
\ run when the seeds are bound and before they are sealed, puts parse-any in its place and
\ keeps Lean's as lean-parse; a file with another ending goes there through
\ lean-file-parse. For a .lf file Lean's text of one command is parsed by lean-parse as a
\ text of its own, by the grammar in force; its tree gets the places of the .lf file. A
\ command that has an error is told and left out, and reading goes on behind it.
\ Nothing of a text is passed over: a character that does not show, or that turns the text
\ round, refuses the file (bad-place); Lean's tree of a command must have each of its
\ words, and each of its Lean texts whole (tree-told, unmet), and written in words again
\ it must be the command that was read (comes-round): if not, it is read once more with
\ parentheses around its values, and refused if that does not help; one that ends Lean's
\ reading (#exit) is refused; and at the end each theorem and def that was read
\ must be there, else its place is told: a macro of the file can make another command
\ of it.
\ What each declaration says is told by statement.fs, from what is kept here of each:
\ text-declared ( name -- record | 0 ) and its fields.
\
\ Example:  bin/leanforth elab box.lf      \ docs/user/LF_TEXT.md
\
\ State: one record in the task's context, tx, for one text at a time (text-forgotten).

base @ decimal
require ./elab.fs
require ./lean-tables.fs
require ../lib/text-run.fs
require ../text/ask.fs
require ../text/tree.fs
require ../text/scope-tree.fs
require ../text/met.fs
require ../text/round.fs
require ../text/recorded.fs

bridge-open
import: log-add Lean.MessageLog.add ( msg log -- log' )
import: log-messages Lean.MessageLog.toArray ( log -- array )
lf-text order+ lf-text-private order+
begin-structure /tx
  field: tx-input        \ the InputContext of the .lf file (borrowed), during a command
  field: tx-context      \ the ParserModuleContext (borrowed)
  field: tx-log          \ the MessageLog (owned)
  field: tx-imports      \ the Environment before the first command (owned), or 0
  field: tx-closed       \ true: the text is refused as a whole, nothing more is read
  field: tx-ended        \ true: the reading came to the text's end
  field: tx-lean         \ how many lean[ ]lean were read
  field: tx-acts         \ what in the text can change what later words mean, an Array of
                         \ Strings: 3:0 open[
  field: tx-tables       \ Lean's tables before the last command (lean-tables.fs), or 0
  field: tx-suspect      \ where that command stands, -1 when it may change them
  field: tx-order        \ the records of the theorems and defs read, an Array
  /memo +field tx-by-name   \ the same by their full names
end-structure
/tx context-record: tx
:noname ( name -- flag ) asked-env swap notations-open? ; is scope-open?
defer lean-parse ( ictx pmctx mps log -- r )   \ Lean's, all four owned
\ That of a Lean file: cli/text-out.fs's, which also writes its LeanForth text if asked.
defer lean-file-parse ( ictx pmctx mps log -- r )

\ ---- One command.
: log-empty ( -- log ) s" Lean.MessageLog.empty" elab-constant counted ;
\ ModuleParserState: a place, not recovering from an error, no doc comment before it.
: state-at ( offset -- mps )
  box 0 1 2 ctor-n  0 swap 1 cells u8-field!  0 swap 1 cells 1+ u8-field! ;
: told ( msg -- ) tx tx-log @ log-add tx tx-log ! ;
: refusal-told ( -- ) refusal >r msg-new r> error-at told ;
: file-place+ ( s offset -- s' )   \ 3:0
  tx tx-input @ swap position-at {: p :}
  p 0 ctor-get unbox n>decimal msg+ s" :" msg+  p 1 ctor-get unbox n>decimal msg+  p dec ;
: input-of-made ( -- ictx )
  command-text msg-new dup string-text nip box {: s end :}
  s tx tx-input @ input-file counted 1 end input-context ;
: parsed ( ictx -- r )   \ of the made text: (syntax, (state, log)); ictx borrowed
  counted tx tx-context @ counted 0 state-at log-empty lean-parse ;
: r-at ( r -- offset ) tl hd hd unbox ;
: r-messages ( r -- array ) tl tl log-messages ;
: errors-told ( ictx r -- n )
  r-messages {: messages :}
  messages [: ( ictx msg -- ictx ) over swap error-placed told ;] array-each drop
  messages array-size  messages dec ;
\ Lean read one command: is anything of the text behind it?
: more-text? ( r -- flag ) r-at command-text nip < ;
: more-told ( r -- )
  s" one command at a time: this is a second one" msg-new
  swap r-at text-place error-at told ;
\ The tree of the command that was read, or 0: its errors are told.
: good? ( ictx r -- flag )
  tuck errors-told if drop false exit then
  dup more-text? if more-told false else drop true then ;
\ Lean's loop asks for no command after one of these kinds. (Nor after an `import`; but
\ one behind the header is an error of its parser's.)
: ends-reading? ( stx -- flag )
  dup s" exit" kind-is? swap s" eoi" kind-is? or ;
: unmet-token ( place -- c-addr u )
  place-local @
  if s" this is a variable here, and Lean reads a notation's sign: write it as «NAME»"
  else s" Lean did not read this word as it stands: a notation or a comment has it" then ;
: unmet-text ( place -- c-addr u )
  dup place-unsaid @ if drop
    s" the · in this is a function of the whole: write parens where it ends" exit then
  dup place-raw @ 0= if unmet-token exit then
  drop s" this Lean text is not whole by itself: more than one term, or it goes on" ;
: unmet-told ( place -- ) dup unmet-text msg-new swap place-from @ error-at told ;
\ (A kind without a declaration can be the work of a parser that the file has by hand.)
:noname ( kind -- flag )
  s" Lean.Parser.builtinSyntaxNodeKindSetRef" elab-constant st-ref-get {: kinds :}
  kinds kind-among?  kinds dec ; is built-in-kind?
\ A command that Lean reads otherwise than its words say: both, in words.
400 constant said-at-most   \ bytes of each
: form+ ( s c-addr u -- s' )
  lfa-trim 2dup said-at-most utf8-cut nip {: a u n :}
  s\" \n" msg+  a n msg+  n u < if s"  ..." msg+ then ;
: both-forms ( -- msg )
  s" Lean does not read this command as its words say it. The text:" msg-new
  command-said form+  s\" \n  Lean's reading, in words:" msg+  words-again form+ ;
\ (Place 0 is also that of a form that no word told of, while all words agree.)
: unnamed-form+ ( place msg -- place msg' )
  over if exit then
  s\" .\n  Or a form of the file or of an import is in it that no word names" msg+ ;
: misread-told ( place -- )
  both-forms  s\" \n  A notation that is open here can have taken a sign or a name, " msg+
  s" or a variable has no type. The name of a function is always read as it " msg+
  s" stands; so is a command between lean[ and ]lean" msg+
  unnamed-form+  swap place-nth place-from @ error-at told ;
: last-told ( -- )
  s" this command would end the reading: the rest of the text would not be read" msg-new
  0 place-at place-from @ error-at told ;
: strange-told ( from -- )
  s" this begins another attribute: write each one by itself, not in the [[ ]] of one"
  msg-new swap error-at told ;
defer held-against ( stx -- place | -1 )   \ (a test's parser knows no words)
' comes-round is held-against
\ Every word of the text is in the tree, and Lean's reading in words is the text again.
: all-met? ( stx -- flag )
  tree-told unmet ?dup if unmet-told false else true then ;
: same-said? ( stx -- flag )
  held-against dup 0< if drop true else misread-told false then ;
\ Each attribute is one that the reader read, and Lean goes on behind the command. What
\ is not so is told. (known?: its words and Lean's reading have been compared.)
: misread? ( stx -- flag ) dup all-met? 0= if drop true else same-said? 0= then ;
: whole? ( stx known? -- flag )
  over ends-reading? if 2drop last-told false exit then
  over strange-attribute if strange-told 2drop false exit then
  0= if dup misread? if drop false exit then then
  dup programs-noted forms-noted true ;
\ Lean's reading of the command. How tightly a sign binds was a guess of ours: where Lean
\ read it with other values, or not at all, it reads the text with parentheses around
\ them; if that is no help, the first reading is the answer, which is told or refused.
: made-read ( -- ictx r ) input-of-made dup parsed ;
: silent? ( r -- flag ) r-messages dup array-size 0= swap dec ;
: read-whole? ( r -- flag )   \ all of the text, and without an error
  {: r :}  r silent? r more-text? 0= and ;
: as-worded? ( r -- flag )
  dup read-whole? 0= if drop false exit then
  hd dup tree-told unmet if drop false else held-against 0< then ;
: tried-with ( closed? -- ictx r true | false )
  operands-closed made-read dup as-worded? if true else dec dec false then ;
: read-as-grouped ( -- ictx r known? )
  false tried-with if true exit then  true tried-with if true exit then
  false operands-closed made-read false ;
: command-tree ( -- stx | 0 )
  read-as-grouped {: ictx r known? :}
  ictx r good? if r hd known? whole? else false then
  if r hd counted tree-placed else 0 then  r dec ictx dec ;
: input-text ( -- c-addr u ) tx tx-input @ input-string string-text ;
: imports-noted ( -- )   \ before the first command; and no name is in scope
  asked-env counted tx tx-imports !  scopes-new ;
\ The first command: what is kept of the text begins, and its bytes are looked at.
: records-ready ( -- )
  mk-empty-array tx tx-order !  mk-empty-array tx tx-acts !
  1 1 tx tx-by-name memo-init ?room  records-new  imports-noted ;
\ Before a process gets another text (cli/warm-attempt.fs): what it kept of an earlier one
\ is no part of that. While the record stands, the next text counts as begun.
: text-forgotten ( -- )
  tx tx-log held-go  tx tx-imports held-go  tx tx-acts held-go  tx tx-tables held-go
  tx tx-order held-go  tx tx-by-name memo-free  tx /tx erase ;
: text-begun ( -- )
  tx tx-order @ if exit then  records-ready
  input-text bad-place dup 0< if drop exit then
  s" the file is refused: a character that does not show, turns the text or is no UTF-8"
  msg-new swap error-at told  true tx tx-closed ! ;

\ ---- What is kept of each theorem and def: its full name, its place, the names that its
\ header binds, else the first of its statement, and whether the header has words alone.
: record-name ( record -- name ) 0 ctor-get ;
: record-place ( record -- from ) 1 ctor-get unbox ;
: record-bound ( record -- names ) 2 ctor-get ;
: record-words? ( record -- flag ) 3 ctor-get unbox 0<> ;
\ (_root_.x is x, whatever namespace is open.)
: full-name ( c-addr u -- name )
  2dup s" _root_." string-prefix? if 7 /string text-name exit then
  text-name in-namespace ;
: variable+ ( names a-addr -- names' ) 2@ text-name array-push ;
: bound-names ( stx -- names )
  mk-empty-array ['] variable+ variables-each  dup array-size if nip exit then
  swap bound-first ?dup if counted array-push then ;
: record-new ( stx -- record )
  >r command-name full-name  command-place box  r> bound-names
  header-lean? 0= 1 and box  0 4 0 ctor-n ;
: text-declared ( name -- record | 0 )
  tx tx-order @ if tx tx-by-name nmap-of else drop 0 then ;
: record-kept ( record -- )
  dup counted over record-name tx tx-by-name nmap!  tx tx-order held+ ;
: twice-told ( record -- )
  s" the text declares this name a second time" msg-new
  over record-place error-at told  dec ;
: declared+ ( stx -- )
  command-name nip 0= if drop exit then
  record-new dup record-name text-declared if twice-told else record-kept then ;
\ Whether a constant has the name: a private one too, whose name shows as that.
: meant-is? ( name flag pair -- name flag' )
  dup tl scalar? if
    hd counted user-name dup >r 2 pick name-eq r> dec 0<> or
  else drop then ;
: is-there? ( name -- flag )
  asked-env counted asked-options 0 box 0 box 4 pick counted names-meant
  dup >r false swap ['] meant-is? list-each nip r> dec ;
: ?there ( record -- )
  dup record-name is-there? if drop exit then
  s" in the text, but not declared: at its end there is no constant of this name" msg-new
  swap record-place error-at told ;

\ An attribute by its name alone: attribute macro, of `@[ macro[[ ... ]] ]`.
: act-word ( from -- c-addr u )
  {: at :}  input-text at /string lfa-token-of ;
: attribute-word ( from -- c-addr u ) act-word 2dup s" [[" text-ends? if 2 - then ;
: act-told ( a-addr -- )
  2@ {: at how :}  s" " msg-new at file-place+ s"  " msg+
  how by-attribute = if s" attribute " msg+ at attribute-word else at act-word then msg+
  tx tx-acts held+ ;
\ What was read, as Lean's tree; 0 for a refusal or an error, which is told.
: command-answer ( n -- stx | 0 )
  lean-parts tx tx-lean +!
  text-command = if command-tree else refusal-told 0 then  ['] act-told acts-each ;
\ ---- A command that changed one of Lean's tables without a word that can: told at its
\ place, before the next one is read. An `end` only takes back what stood before. In
\ `open Nat in ...` the `open` is in force for that command alone, and is no such word:
\ one counts behind the last `in`, or before all that Lean read, as lean[ does.
: tree-place ( stx -- from ) ['] any-leaf first-leaf leaf-place drop ;
: behind-in ( stx -- stx' from | stx -1 )   \ the command itself, and where that `in` is
  -1 swap begin dup s" in" kind-is? while
    nip dup 1 child-of leaf-place drop swap 2 child-of
  repeat swap ;
: can-change ( from in-from flag a-addr -- from in-from flag' )
  2@ {: first in changes? at how :}
  first in  at first <  at in > or  how named-only <> and  changes? or ;
: suspect ( stx -- from | -1 )
  dup tree-place swap behind-in {: first stx in :}
  first in false ['] can-change acts-each nip nip
  stx s" end" kind-is? or if -1 exit then
  command-name nip if command-place else stx tree-place then ;
: changed-told ( c-addr u -- )
  tx tx-suspect @ dup 0< if drop 2drop exit then
  {: a u at :}  s" " msg-new at file-place+ s"  " msg+  at act-word msg+
  s" , which changed Lean's " msg+ a u msg+  tx tx-acts held+ ;
: tables-asked ( -- )
  asked-env tables-of {: now :}
  tx tx-tables @ ?dup if now table-changed if changed-told then then
  now tx tx-tables held! ;
: tree-kept ( stx -- )
  variables-noted  dup suspect tx tx-suspect !  dup scope-noted  declared+ ;
\ The next command's tree, or 0 at the end of the text; and where reading goes on.
: next-tree ( offset -- offset' stx | offset 0 )
  tx tx-closed @ if 0 exit then  tables-asked
  begin input-text 2 pick command-read dup text-ended <> while
    nip command-answer read-to swap ?dup if dup tree-kept exit then
  repeat drop 0 ;
\ ---- A name that Lean has otherwise than the words of the text do (text/recorded.fs).
: token-at+ ( s from -- s' ) act-word msg+ ;
: named+ ( s from -- s' )   \ 'x'
  swap s" '" msg+ swap  act-word 2dup name-size nip msg+  s" '" msg+ ;
: constant-msg+ ( s a-addr -- s' )
  dup seen-constant @ ?dup 0= if drop s" another one" msg+ exit then
  nip swap s" the constant " msg+ swap msg-name+ ;
: word-of+ ( s a-addr -- s' )   \ the word that binds it
  dup seen-word @ swap seen-from @ over <
  if swap s" the pattern before " msg+ swap then token-at+ ;
: bound-here ( a-addr -- s )
  s" " msg-new over word-of+  s"  gives the name " msg+  over seen-from @ named+
  s"  here, and Lean reads " msg+  swap constant-msg+ ;
: given-by+ ( s a-addr -- s' )   \ of a name that the text binds
  swap s" , which " msg+  over word-of+
  s"  gives at " msg+  swap seen-from @ file-place+ ;
: stands-otherwise ( a-addr -- s )
  s" " msg-new over seen-from @ named+  s"  is a variable by the words of the text" msg+
  over given-by ?dup if given-by+ then  s" , and Lean reads " msg+  swap constant-msg+ ;
: otherwise-told ( a-addr -- )
  dup seen-word @ 0< if dup stands-otherwise else dup bound-here then
  swap seen-from @ error-at told ;
: log-taken ( -- log ) tx tx-log cell-take ;
\ Behind the last byte Lean's parser itself says that the text has ended.
: all-there ( -- ) tx tx-closed @ 0= if tx tx-order @ ['] ?there array-each
  ['] otherwise-told others-each then ;
: ended-by-lean ( -- r )
  true tx tx-ended !  all-there
  tx tx-input @ counted tx tx-context @ counted input-text nip state-at log-taken
  lean-parse ;
: command-of-text ( mps -- r )
  text-begun  0 ctor-get unbox next-tree dup 0= if 2drop ended-by-lean exit then
  swap state-at log-taken 0 ctor-2 0 ctor-2 ;
: parse-text ( ictx pmctx mps log -- r )
  {: ictx context mps log :}
  ictx tx tx-input !  context tx tx-context !  log tx tx-log !
  mps ictx [: tx tx-context @ ['] command-of-text asking ;] placing
  ictx dec context dec mps dec ;
: lf-name? ( s -- flag ) string-text s" .lf" text-ends? ;
\ (No memory for a command is the runtime's own end for that: a resource limit.)
: ?text-full ( code -- ) dup text-full = if drop out-of-memory then throw ;
: parse-any ( ictx pmctx mps log -- r )
  3 pick input-file lf-name? 0= if lean-file-parse exit then
  ['] parse-text catch ?text-full ;

\ ---- What Lean has made of a command of the text, kept until the text's end. (Lean
\ elaborates that end too, as a command of its own: nobody read it, and nothing is kept.)
defer lean-elaborates ( stx cmds ctx ref w -- r )   \ elabCommandTopLevel
: state-kept ( ref -- ) st-ref-get dup command-kept dec ;
: elaborates ( stx cmds ctx ref w -- r )
  over dup inc >r  lean-elaborates  r>
  tx tx-order @  tx tx-ended @ 0=  and if dup state-kept then dec ;

\ ---- The hook, when the seeds are bound.
order- order-
lf-il order+ lf-il-private order+
\ (Seeds without that function hold no front end, so nothing asks for it.)
: command-hooked ( -- )
  s" Lean.Elab.Command.elabCommandTopLevel" info-find
  ?dup if ['] elaborates swap function-replaced is lean-elaborates then ;
: text-hook ( -- )
  s" Lean.Parser.parseCommand" info-find dup 0= if drop exit then
  ['] parse-any swap function-replaced
  dup ['] parse-any = abort" the hook of LeanForth texts is set twice"  is lean-parse
  command-hooked ;
:noname ( -- ) bridge-bind text-hook ; is load-bind
order- order-
bridge-close
base !
