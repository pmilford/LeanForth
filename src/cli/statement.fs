\ What each declaration of a LeanForth text says, told in the report below its verdict
\ (docs/design/LEANFORTH_TEXT.md, section 4; docs/user/LF_TEXT.md). Untrusted, as all of
\ elab's front; the constant that is printed is the one that the kernel judged.
\
\ The statement is the constant's type, printed by Lean's own printer in an Environment
\ made of two parts (printing-env): what the imports gave (their notations, and all else
\ that acts on the printer), and the constants of the finished file. So no notation,
\ macro, unexpander, delaborator or option of the file acts on it. What stays unseen by
\ Lean's custom, a hidden argument such as an instance, is told by name when it is the
\ file's: the constants of the file that the type uses are listed. Nothing is left out for
\ its depth or as a proof; a line longer than text-limit is cut and says so.
\ Told too: a variable that Lean added (of the type's variables, those before the first
\ that the text binds itself), and how many Lean texts the file has.
\
\   all-said ( -- )   makes the statements, when the front end is done and before the
\       report: from the finished file's constants and what text.fs kept
\   all-handed ( -- )  the same, in a process that checks what another one declared (elab
\       --final, --all): from what that one's all-said made (bridge/units.fs). The kernel
\       did not see these texts, and the report says whose they are
\   said-of ( d -- texts | 0 )  what is said of a constant's slot: an Array of Strings
\       (borrowed), each with a letter first that tells what it is: s the statement, u a
\       constant of the file in it, a a variable that Lean added, d that the text
\       declares the constant itself
\   said-each ( i*x texts kind-addr kind-u xt -- j*x )  xt ( i*x c-addr u -- j*x ) on
\       each of such a letter, given as a text
\       (For convert, which prints none, they are only made: one that elab could not
\       show ends the run as it would end elab's.)
\   t-said, j-said ( d -- )  the lines, the JSON fields
\   t-noted, j-noted ( -- )  what the whole file says
\
\ Example:  bin/leanforth elab box.lf      \ docs/user/LF_TEXT.md
\
\ State: one record in the task's context, sy.

base @ decimal
require ./hidden.fs
require ../present/name-text.fs
require ../lib/decimal.fs

bridge-open
import: expression-shown Lean.PrettyPrinter.ppExprLegacy ( env mctx lctx opts e w -- r )
import: format-shown Std.Format.pretty ( format width indent column -- s )
import: env-of-kernel Lean.Environment.ofKernelEnv ( kenv -- env )
import: macro-scopes? Lean.Name.hasMacroScopes ( name -- u8 )
begin-structure /statements
  field: sy-env          \ the Environment that prints (owned)
  field: sy-options      \ its options (owned),
  field: sy-typed        \ those that show each number's type too,
  field: sy-full         \ and those that show every argument
  /memo +field sy-said   \ by the constants' names: said-of's Arrays
  field: sy-told         \ the same in their order, pairs (name, Array), to be handed over
end-structure
/statements context-record: sy
-4462 constant text-unread   \ THROW: a part of the text did not come to the kernel
2000 constant text-limit     \ characters of a statement in a line of the report

\ ---- The Environment that prints.
\ An Environment of either kind (taken) with x (borrowed) as its object field k: one byte
\ stands behind the objects.
: with-field ( env x k -- env' )
  {: env x k :}  env ctor-num-objs {: n :}
  n 0 ?do i k = if x else env i ctor-get then counted loop  env obj-tag n 1 ctor-n
  >r env n cells ctor-get-uint8 r> n cells u8-field!  env dec ;
0 constant field-constants      \ Lean.Kernel.Environment.constants
5 constant field-realizations   \ Lean.Environment.importRealizationCtx?
\ (Lean's check of a type can ask for equations of the imports, which are kept there.)
: printing-env ( -- env )
  tx tx-imports @ counted to-kernel-env
  el el-env @ field-constants ctor-get field-constants with-field
  env-of-kernel
  tx tx-imports @ field-realizations ctor-get field-realizations with-field ;
\ Nothing left out, whatever the command line asks.
: printing-options ( -- opts )
  options  s" pp.deepTerms=true" msg-new defined  s" pp.proofs=true" msg-new defined
  s" pp.maxSteps=1000000000" msg-new defined  s" pp.funBinderTypes=true" msg-new defined
  s" pp.coercions.types=true" msg-new defined
  s" maxRecDepth=100000" msg-new defined ;   \ of a statement 1,500 additions deep
: printer-ready ( -- )
  1 1 sy sy-said memo-init ?room
  printing-env sy sy-env !  printing-options sy sy-options !
  sy sy-options @ counted s" pp.numericTypes=true" msg-new defined sy sy-typed !
  sy sy-options @ counted s" pp.explicit=true" msg-new defined sy sy-full ! ;

\ ---- The statement of each constant of the file.
1000000 constant no-width   \ a width that breaks no line
: cinfo-type ( cinfo -- type ) cinfo-val val-type ;
\ The options that show of a type all that hidden.fs asks for.
: options-for ( e -- opts )
  sy sy-env @ hides case hides-more of sy sy-full endof  hides-types of sy sy-typed endof
    sy sy-options swap endcase @ ;
: printed ( e -- r )   \ (e taken)
  >r sy sy-env @ counted s" Lean.instInhabitedMetavarContext" elab-constant counted
  s" Lean.LocalContext.empty" elab-constant counted  r@ options-for counted
  r> io-mk-world expression-shown ;
: shown-type ( cinfo -- r ) cinfo-type unmarked-copy printed ;
: flat-text ( format -- s ) no-width box 0 box 0 box format-shown ;
\ A character that the report may not hold shows as its number (name-text.fs); the breaks
\ between Lean's lines are none.
: lines-plain? ( c-addr u -- flag )
  true -rot [: ( flag c-addr u -- flag' ) tr-rule? and ;] lines-each ;
: plain-text ( s -- s' )
  dup string-text lines-plain? if exit then
  dup string-text nt-text 0= outcome-full and ?room  msg-new swap dec ;
\ (The statement in the report is what a reader goes by: without it nothing counts.)
: unshown ( cinfo -- )
  s" Lean's printer gives an error for the statement of " msg-new
  swap info-name counted user-name spelled msg+
  s" ; nothing of the file counts" msg+  string-text exit-fault fail ;
\ (A type can be too deep for the printer; any other THROW is no error of the printer's.)
: shown-if-able ( cinfo -- r )
  {: cinfo :}  cinfo ['] shown-type catch dup 0= if drop exit then
  dup deep? 0= if throw then  2drop cinfo unshown ;
: statement-of ( cinfo -- s )
  dup shown-if-able
  dup io-result-is-ok 0= if dec unshown then
  nip io-result-take-value flat-text plain-text ;
\ The constants of the file itself that the type uses, hidden arguments too.
: own-name+ ( names name -- names' ) dup imported? if drop else counted array-push then ;
: own-used ( cinfo -- names )
  cinfo-type counted constants-used {: used :}
  mk-empty-array used ['] own-name+ array-each  used dec ;

\ ---- What is said of a constant.
: said+ ( texts c-addr u kind-addr kind-u -- texts' )
  msg-new {: a u s :}  s a u msg+ array-push ;
: said-each ( i*x texts kind-addr kind-u xt -- j*x )
  {: texts k ku xt :}  texts array-size 0 ?do
    texts i array-get-core string-text 2dup k ku string-prefix?
    if ku /string xt execute else 2drop then loop ;
: texts-of ( name -- texts | 0 )
  sy sy-said memo-live? if sy sy-said nmap-of else drop 0 then ;
: said-of ( d -- texts | 0 )
  lf-file? if ks-owner info-name texts-of else drop 0 then ;
: said-kept ( pair -- ) dup tl counted swap hd sy sy-said nmap! ;

\ ---- Nothing of the text is untold: it was read to its end, and each theorem and def
\ that was read is a constant of the file. (The reader told what it saw missing; this is
\ the lock behind it.)
: by-text ( name -- record | 0 ) counted user-name dup text-declared swap dec ;
: yes ( flag c-addr u -- true ) 2drop drop true ;
: said-declared? ( name -- flag )
  false swap texts-of ?dup if s" d" ['] yes said-each then ;
: found-own ( n cinfo -- n' ) info-name by-text if 1+ then ;
\ (A macro of the file can drop a declaration whose name an import has: the reader finds
\ that constant there.)
: its-own? ( flag record cinfo -- flag' record )
  info-name by-text over = rot or swap ;
: unmade ( record -- record | 0 ) false over ['] its-own? own-each drop if drop 0 then ;
: unmade-told ( -- )
  tx tx-order @ ['] unmade array-first ?dup 0= if text-unread throw then
  s" the text declares " msg-new swap record-name counted user-name spelled msg+
  s" , but the file made no such constant; nothing of the file counts" msg+
  string-text exit-fault fail ;
: ?all-there ( -- )
  tx tx-ended @ 0= if text-unread throw then
  0 ['] found-own own-each  tx tx-order @ array-size <> if unmade-told then ;

\ ---- The variables that Lean added: those before the first that the text binds.
: binder-name+ ( names forall -- names' ) binding-name counted array-push ;
: names-bound ( type -- names ) mk-empty-array swap ['] binder-name+ foralls-each ;
\ An arrow's variable, and one written _, have a name of Lean's own.
: unnamed? ( name -- flag ) macro-scopes? 0<> ;
: name-fits? ( own bound -- flag )
  dup s" _" last-part? if drop unnamed? else name-eq 0<> then ;
: fits-at? ( names bound i -- flag )
  {: names bound at :}  bound array-size at + names array-size > if false exit then
  true bound array-size 0 ?do
    names i at + array-get-core bound i array-get-core name-fits? and loop ;
\ Where the names stand in the type; the last such place when no Lean text of the header
\ can bind one of them again (a `variable` of the same name may stand before).
: place-in ( names bound last? -- i | -1 )
  {: names bound last? :}  -1 names array-size 0 ?do
    dup 0< last? or if names bound i fits-at? if drop i then then loop ;
\ The type's variables up to its first arrow; an instance without a name is none.
3 constant instance-binder
: arrow-binder? ( forall -- flag )
  dup binding-name unnamed? swap binding-info instance-binder <> and ;
: lead+ ( n on? forall -- n' on?' )
  over 0= if drop exit then  arrow-binder? if drop false else swap 1+ swap then ;
: lead# ( type -- n ) ['] lead+ foralls-counted ;
: added# ( names type record -- n )
  dup record-bound array-size 0= if drop nip lead# exit then
  rot swap dup record-bound swap record-words? place-in
  dup 0< if drop lead# else nip then ;
: added-one ( texts name -- texts' )
  dup unnamed? if drop else spelled s" a" said+ then ;
: added-in ( texts cinfo record -- texts' )
  >r cinfo-type dup names-bound {: names :}  names swap r> added#
  0 ?do names i array-get-core added-one loop  names dec ;
: added+ ( texts cinfo -- texts' )
  dup info-name by-text dup if added-in else 2drop then ;

\ ---- All that is said, made here or by the process that ran the file's code.
: statement+ ( texts cinfo -- texts' )
  statement-of {: s :}  s string-text s" s" said+  s dec ;
: used-one+ ( texts name -- texts' ) spelled s" u" said+ ;
: used+ ( texts cinfo -- texts' )
  own-used {: names :}  names ['] used-one+ array-each  names dec ;
: itself+ ( texts cinfo -- texts' ) info-name by-text if s" " s" d" said+ then ;
: texts-made ( cinfo -- texts )
  {: cinfo :}  mk-empty-array
  cinfo statement+  cinfo used+  cinfo added+  cinfo itself+ ;
: told+ ( name texts -- ) 0 ctor-2  sy sy-told held+ ;
: said! ( cinfo -- )
  dup info-name made? if drop exit then
  dup info-name counted swap texts-made told+ ;
\ (Said of no name: how many Lean texts the file has, and what changes words' meaning.)
: act+ ( texts s -- texts' ) counted array-push ;
: acts+ ( -- )
  0 box  mk-empty-array tx tx-lean @ u>decimal msg-new array-push
  tx tx-acts @ ?dup if ['] act+ array-each then  told+ ;
\ (The task manager runs again meanwhile: Lean's check of a type may make a promise, for
\ an equation of the imports that nothing used before.)
: tasks-ended ( xt -- ) drop [rt] finalize-task-manager ;
: each-printed ( xt -- )   \ xt ( cinfo -- ) on each constant of the file
  [rt] init-task-manager  printer-ready  own-each ;
: shown-only ( cinfo -- )
  dup info-name made? if drop else statement-of dec then ;
: ?all-shown ( -- ) ['] shown-only ['] each-printed ['] tasks-ended finally ;
: text-said ( -- )
  ?all-there  mk-empty-array sy sy-told !
  ['] said! ['] each-printed ['] tasks-ended finally
  sy sy-told @ ['] said-kept array-each
  acts+  sy sy-told cell-take texts-told ;
: all-said ( -- ) lf-file? if text-said else to-lf? if ?all-shown then then ;
\ What another process hands over is only its word: no character of it may hide the rest.
: plain-texts ( texts -- texts' )
  mk-empty-array swap [: ( a s -- a' ) counted plain-text array-push ;] array-each ;
: place+word? ( c-addr u -- flag )   \ in one line, so that it is no line of its own
  {: a u :}  a u bl byte-scan nip 0<>  a u 10 byte-scan nip 0= and ;
: act-handed ( s -- )
  dup string-text place+word? 0= if text-unread throw then
  counted plain-text tx tx-acts held+ ;
: count-handed ( s -- )
  string-text field-number 0= if text-unread throw then  tx tx-lean ! ;
: file-handed ( texts -- )
  dup array-size 0= if text-unread throw then  mk-empty-array tx tx-acts !
  dup array-size 0 ?do dup i array-get-core i if act-handed else count-handed then loop
  drop ;
\ (A second one would stand in the report as a line of its own form.)
: ?one-statement ( texts -- )
  0 swap s" s" [: ( n c-addr u -- n' ) 2drop 1+ ;] said-each
  1 <> if text-unread throw then ;
: pair-handed ( pair -- )
  dup hd scalar? if tl file-handed exit then
  dup tl ?one-statement
  dup tl plain-texts swap hd sy sy-said nmap! ;
: all-handed ( -- )
  lf-file? 0= if exit then
  1 1 sy sy-said memo-init ?room  handed-texts ['] pair-handed array-each ;

\ ---- The report.
: theorem? ( d -- flag ) ks-owner cinfo-kind kind-thm = ;
: called-proved? ( d -- flag ) proved? vouched? cut-short? 0= and and ;
: said-as ( d -- c-addr u )
  dup theorem? 0= if drop s" type" exit then
  called-proved? if s" proved" else s" states" then ;
: handed? ( -- flag ) el el-handed @ 0<> ;
: .said-as ( d -- )
  ."   " said-as type  handed? if ." , as the file's process printed it" then ." : " ;
\ The first n characters of a text.
: characters ( c-addr u n -- c-addr u' )
  {: a u n :}  a 0 n 0 ?do dup u < if 2dup + over u swap - utf8-length + then loop ;
: .limited ( c-addr u -- )
  2dup utf8-count {: a u n :}  a u text-limit characters .text cr
  n text-limit > if ."     cut: the first " text-limit .decimal ."  of " n .decimal
    ."  characters; --json has them all" cr then ;
: ?.left-out ( c-addr u -- )
  s" ⋯" search nip nip if ."     Lean's printer leaves out what stands as ⋯" cr then ;
: .own-one ( flag c-addr u -- true )
  rot if ." , " else ."     uses of this file: " then .text true ;
: .own ( texts -- ) false swap s" u" ['] .own-one said-each if cr then ;
: .statement-line ( c-addr u -- ) 2dup .limited ?.left-out ;
: .added ( c-addr u -- )
  ."     " .text ."  is not declared in this header:"
  ."  Lean or a `variable` of the file added it" cr ;
\ (An example has none; that of any other the process kept back.)
: .none-said ( d -- )
  handed? lf-file? and swap ks-owner info-name example? 0= and if
    ."   the file's process gave no statement" cr then ;
: t-said ( d -- )
  dup said-of dup 0= if drop .none-said exit then
  swap .said-as  dup s" s" ['] .statement-line said-each
  dup .own  s" a" ['] .added said-each ;
: j-string ( c-addr u -- ) jw jw-string ;
: j-texts ( texts kind-addr kind-u key-addr key-u -- )
  jw jw-key jw jw-open-array ['] j-string said-each jw jw-close-array ;
: j-said ( d -- )
  said-of dup 0= if drop exit then
  dup s" s" [: s" statement" j-text ;] said-each
  handed? if s" statementHandedOver" jw jw-key true jw jw-bool then
  dup s" u" s" ofThisFile" j-texts  s" a" s" addedVariables" j-texts ;
\ What can change the meaning of the words after it: each word once, with its number.
: acts# ( -- n ) tx tx-acts @ dup if array-size then ;   \ (0: nothing was read)
: act-text ( k -- c-addr u ) tx tx-acts @ swap array-get-core string-text ;
: act-name ( k -- c-addr u ) act-text bl byte-scan 1 /string ;
: act-place ( k -- c-addr u ) act-text 2dup bl byte-scan nip - ;
: same-act? ( k i -- k flag ) act-name {: k a u :}  k  k act-name a u compare 0= ;
: first-act? ( k -- flag ) dup acts# ['] same-act? find-index drop = ;
: .act ( k -- )
  dup if ." , " then  dup act-name .text
  acts# ['] same-act? count-index ."  (" .decimal ." )" ;
: .acts ( -- )
  ." Can change what the words after it mean: "
  acts# 0 ?do i first-act? if i .act then loop  ." ; the first at " 0 act-place .text cr ;
: t-noted ( -- ) lf-file? if acts# if .acts then then ;
: j-act ( k -- )
  jw jw-open-object  dup act-place s" at" j-text  act-name s" word" j-text
  jw jw-close-object ;
: j-acts ( -- )
  s" changesMeaning" jw jw-key jw jw-open-array  acts# 0 ?do i j-act loop
  jw jw-close-array ;
: j-noted ( -- ) lf-file? if tx tx-lean @ s" leanTexts" j-n  j-acts then ;
:noname ( name -- flag )
  lf-file? if dup by-text 0<> swap said-declared? or else drop false then ; is user-named?
' all-said is statements-made   ' all-handed is statements-handed
' t-said is .statement   ' j-said is j-statement
' t-noted is .text-notes   ' j-noted is j-text-notes
bridge-close
base !
