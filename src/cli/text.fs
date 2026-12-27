\ LeanForth texts for `elab` (docs/design/LEANFORTH_TEXT.md, section 5; docs/user/LF_TEXT.md):
\ a file whose name ends in .lf goes through Lean's own front end as a Lean file does, but
\ each of its commands is read by src/text/read.fs first. Untrusted: the kernel checks what
\ Lean makes of it, and the statement printed after each verdict comes from the constant
\ that was judged.
\
\ The hook. Lean's loop calls Lean.Parser.parseCommand for each command. text-hook ( -- ),
\ run when the seeds are bound and before they are sealed, puts parse-any in its place and
\ keeps Lean's as lean-parse; a file with another ending goes straight there. For a .lf file
\ Lean's text of one command is parsed by lean-parse as a text of its own, by the grammar in
\ force; its tree gets the places of the .lf file. A command that has an error is told and
\ left out, and reading goes on behind it.
\ The statements. statements-made and .statement are elab.fs's hooks: Lean's printer runs
\ code of the file's notations, so it runs before the report begins.
\
\ Example:  bin/leanforth elab box.lf      \ docs/user/LF_TEXT.md
\
\ State: one record in the task's context, tx.

base @ decimal
require ./elab.fs
require ../lib/text-run.fs
require ../text/ask.fs
require ../text/tree.fs

bridge-open
import: input-of-text Lean.Parser.mkInputContext._redArg ( s file normalize end -- ictx )
import: log-add Lean.MessageLog.add ( msg log -- log' )
import: log-messages Lean.MessageLog.toArray ( log -- array )
import: name-joined Lean.Name.append ( n1 n2 -- n )
import: expression-shown Lean.PrettyPrinter.ppExprLegacy ( env mctx lctx opts e world -- r )
import: format-shown Std.Format.pretty ( format width indent column -- s )
lf-text order+ lf-text-private order+
begin-structure /tx
  field: tx-input        \ the InputContext of the .lf file (borrowed), during a command
  field: tx-context      \ the ParserModuleContext (borrowed)
  field: tx-log          \ the MessageLog (owned)
  field: tx-added        \ pairs (declaration, name it did not declare), an Array
  /memo +field tx-said   \ the statements, Strings by the constants' names
end-structure
/tx context-record: tx
defer lean-parse ( ictx pmctx mps log -- r )   \ Lean's, all four owned

\ ---- One command.
: pair-new ( x1 x2 -- pair ) 0 ctor-2 ;
: log-empty ( -- log ) s" Lean.MessageLog.empty" elab-constant counted ;
\ ModuleParserState: a place, not recovering from an error, no doc comment before it.
: state-at ( offset -- mps )
  box 0 1 2 ctor-n  0 swap 1 cells u8-field!  0 swap 1 cells 1+ u8-field! ;
: told ( msg -- ) tx tx-log @ log-add tx tx-log ! ;
: refusal-told ( -- ) refusal >r msg-new r> error-at told ;
: input-of-made ( -- ictx )
  command-text msg-new dup string-text nip box {: s end :}
  s tx tx-input @ input-file counted 1 end input-of-text ;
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
  s" one command at a time: this is a second one" msg-new  swap r-at text-place error-at told ;
\ The tree of the command that was read, or 0: its errors are told.
: good? ( ictx r -- flag )
  tuck errors-told if drop false exit then
  dup more-text? if more-told false else drop true then ;
: command-tree ( -- stx | 0 )
  input-of-made dup parsed {: ictx r :}
  ictx r good? if r hd counted tree-placed else 0 then  r dec ictx dec ;
: input-text ( -- c-addr u ) tx tx-input @ input-string string-text ;
: added-ready ( -- ) tx tx-added @ 0= if mk-empty-array tx tx-added ! then ;
: declared-name ( -- name )
  tx tx-context @ 2 ctor-get counted  command-name msg-new name-of-text  name-joined ;
\ The variables that Lean may add, kept with the name of the declaration.
: added+ ( a-addr -- )
  2@ msg-new declared-name swap pair-new  tx tx-added held+ ;
\ The next command's tree, or 0 at the end of the text; and where reading goes on.
: next-tree ( offset -- offset' stx | offset 0 )
  begin input-text 2 pick command-read dup text-ended <> while
    nip text-command = if command-tree else refusal-told 0 then
    read-to swap ?dup if ['] added+ strangers-each exit then
  repeat drop 0 ;
: log-taken ( -- log ) tx tx-log cell-take ;
\ Behind the last byte Lean's parser itself says that the text has ended.
: ended-by-lean ( -- r )
  tx tx-input @ counted tx tx-context @ counted input-text nip state-at log-taken
  lean-parse ;
: command-of-text ( mps -- r )
  0 ctor-get unbox next-tree dup 0= if 2drop ended-by-lean exit then
  swap state-at log-taken pair-new pair-new ;
: parse-text ( ictx pmctx mps log -- r )
  {: ictx context mps log :}
  added-ready  ictx tx tx-input !  context tx tx-context !  log tx tx-log !
  mps ictx [: tx tx-context @ ['] command-of-text asking ;] placing
  ictx dec context dec mps dec ;
: lf-name? ( s -- flag ) string-text s" .lf" text-ends? ;
\ (No memory for a command is the runtime's own end for that: a resource limit.)
: ?text-full ( code -- ) dup text-full = if drop out-of-memory then throw ;
: parse-any ( ictx pmctx mps log -- r )
  3 pick input-file lf-name? if ['] parse-text catch ?text-full else lean-parse then ;

\ ---- The statement of each constant of a .lf file.
1000000 constant no-width   \ a width that breaks no line
: lf-file? ( -- flag ) el el-file 2@ s" .lf" text-ends? ;
: shown-type ( cinfo -- r )
  >r el el-final @ counted s" Lean.instInhabitedMetavarContext" elab-constant counted
  s" Lean.LocalContext.empty" elab-constant counted options
  r> cinfo-val val-type counted io-mk-world expression-shown ;
: flat-text ( format -- s ) no-width box 0 box 0 box format-shown ;
: statement-of ( cinfo -- s )
  shown-type dup io-result-is-ok if io-result-take-value flat-text
  else dec s" (Lean's printer gives an error)" msg-new then ;
: said! ( cinfo -- )
  dup info-name made? if drop exit then
  dup statement-of swap info-name tx tx-said nmap! ;
: all-said ( -- )
  lf-file? 0= if exit then
  added-ready  1 1 tx tx-said memo-init ?room  ['] said! own-each ;
: statement ( d -- s | 0 ) lf-file? if ks-owner info-name tx tx-said nmap-of else drop 0 then ;
: theorem? ( d -- flag ) ks-owner cinfo-kind kind-thm = ;
: called-proved? ( d -- flag ) proved? trusting? cut-short? or 0= and ;
: said-as ( d -- c-addr u )
  dup theorem? 0= if drop s" type" exit then
  called-proved? if s" proved" else s" states" then ;
\ The variables that Lean added: names of the text's header that the statement binds.
: binds? ( type c-addr u -- flag )
  2>r begin peeled dup expr-kind k-pi = while
    dup binding-name 2r@ last-part? if drop 2r> 2drop true exit then binding-body
  repeat drop 2r> 2drop false ;
: added-to? ( cinfo pair -- flag )
  2dup hd swap info-name counted user-name dup >r name-eq r> dec
  if tl string-text rot cinfo-val val-type -rot binds? else 2drop false then ;
: added-one ( xt cinfo pair -- xt cinfo )
  2dup added-to? if tl string-text 3 pick execute else drop then ;
: added-each ( d xt -- )   \ xt ( c-addr u -- )
  swap ks-owner tx tx-added @ ['] added-one array-each 2drop ;
: .added ( c-addr u -- )
  ."     " .text ."  was not declared in the text: Lean added it" cr ;
: t-said ( d -- )
  dup statement dup 0= if 2drop exit then
  ."   " over said-as type ." : " string-text .text cr  ['] .added added-each ;
: j-said ( d -- )
  dup statement dup 0= if 2drop exit then
  string-text s" statement" j-text  s" addedVariables" jw jw-key jw jw-open-array
  [: jw jw-string ;] added-each jw jw-close-array ;
' all-said is statements-made   ' t-said is .statement   ' j-said is j-statement

\ ---- The hook, when the seeds are bound.
order- order-
lf-il order+ lf-il-private order+
\ (Seeds without that function hold no front end, so nothing asks for it.)
: text-hook ( -- )
  s" Lean.Parser.parseCommand" info-find dup 0= if drop exit then
  made dup info-xt @ is lean-parse  ['] parse-any swap info-xt ! ;
:noname ( -- ) bridge-bind text-hook ; is load-bind
order- order-
bridge-close
base !
