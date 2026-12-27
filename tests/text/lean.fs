\ Unit tests of what joins a LeanForth text to Lean, over doubles of Lean's functions:
\ src/text/ask.fs (a name's explicit arguments, how a sign binds), src/text/tree.fs (places in
\ the tree and in messages) and src/cli/text.fs (the hook, one command after the other). The
\ real functions are tests/elab/elab_text.py's. What each word leaves behind is counted.
include ../support/heap-watch.fs
include ../bridge/support.fs
include ../bridge/leaks.fs
require ../../src/load/elab.fs
lf-il order+  lf-il-private order+  lf-rt-hooks order+  lf-bridge order+  lf-bridge-private order+
lf-text order+  lf-text-private order+
wordlist dup order+ set-current   \ the test's own names first

: str= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
: s=? ( s c-addr u -- flag )   \ s taken
  {: s a u :} s string-text a u str= s dec ;
: list-of ( x1 .. xn n -- list ) 0 box swap 0 ?do list-cons loop ;
: name ( c-addr u -- n ) dotted ;

\ ---- Doubles. A FileMap is its text; line 1 and a column is a position. MessageData is a
\ String, a message log an Array.
variable meanings'   \ what resolveGlobalName gives, a List
variable constants'  \ the constants that find? knows, a List of ConstantInfos
variable kinds'      \ the syntax kinds, a List of names
variable shown'      \ what the printer gives, 0 for an error
get-current lean-code set-current
: Lean.FileMap.toPosition ( map offset -- position ) swap dec 1 box swap 0 ctor-2 ;
: Lean.FileMap.ofPosition ( map position -- offset ) nip dup 1 ctor-get swap dec ;
: Lean.stringToMessageData ( s -- data ) ;
: Lean.MessageLog.add ( msg log -- log' ) swap array-push ;
: Lean.MessageLog.toArray ( log -- array ) counted ;
: Lean.Parser.mkInputContext._redArg ( s file normalize end -- ictx )
  {: s file normalize end :} s file s counted end 0 4 0 ctor-n ;
: String.toName ( s -- name ) dup string-text dotted swap dec ;
: Lean.ResolveName.resolveGlobalName ( env opts ns opens name -- list )
  dec dec dec drop dec  meanings' @ counted ;
: Lean.Environment.find? ( env name u8 -- option )
  drop swap dec  constants' @ [: ( n c -- n c | n 0 ) 2dup info-name name-eq 0= if drop 0 then ;]
  list-first swap dec  dup if counted option-some else drop 0 box then ;
: Lean.Parser.getSyntaxNodeKinds ( env -- list ) dec kinds' @ counted ;
: Lean.Name.append ( n1 n2 -- n ) dup name-last counted swap dec name-mk-str ;   \ (n2 of one part)
: Lean.PrettyPrinter.ppExprLegacy ( env mctx lctx opts e w -- r )
  drop dec dec dec dec dec
  shown' @ ?dup if counted 0 ctor-1 else s" no" mk-string 18 ctor-1 1 ctor-1 then ;
: Std.Format.pretty ( format width indent column -- s ) 2drop drop ;
set-current
bridge-bind
: constant! ( x c-addr u -- )
  info-make {: x info :} info cell-make x info info-cell @ ! info-constant info info-kind ! ;
mk-empty-array s" Lean.MessageLog.empty" constant!
\ What the interpreter's exports ask: no `sorry`, every name but `lost` a constant of an
\ object type, whose value is in `descriptors`, pairs (name, value).
variable descriptors
:noname ( opts n default -- flag ) >r dec dec r> ; is options-get-bool
:noname ( n escape -- s ) drop name-last counted ; is image-name
:noname ( env n -- opt ) dec dec 0 box ; is decl-get-sorry-dep
: ir-of ( n -- decl ) mk-empty-array 7 box 0 box 0 box 0 5 0 ctor-n ;
:noname ( env n -- opt )
  swap dec dup name-last string-text s" term_lost_" str= if dec 0 box else ir-of option-some then ;
is ir-find-env-decl
:noname ( env n -- v )
  nip descriptors @ [: ( n pair -- n pair | n 0 ) 2dup hd name-eq 0= if drop 0 then ;] list-first
  nip tl ; is code-value

\ ---- A ParserModuleContext: environment, options, namespace N, no opened namespaces.
0 box 0 box s" N" name 0 box 0 4 0 ctor-n constant context
: asked-takes ( c-addr u -- n ) context ['] takes-of asking ;
: asked-sign ( c-addr u -- level left right true | false ) context ['] sign-of asking ;

\ ---- How many explicit arguments a type shows.
: pi ( info t b -- e ) rot >r s" x" name -rot r> expr-mk-forall ;
: nat ( -- e ) s" Nat" cst ;
: marked ( c-addr u -- e ) cst nat app nat app ;   \ optParam Nat Nat
T{ nat explicit-arguments -> 0 }T
T{ 0 nat 0 nat nat pi pi explicit-arguments -> 2 }T
T{ 1 nat 2 nat 3 nat 0 nat nat pi pi pi pi explicit-arguments -> 1 }T
T{ 0 s" optParam" marked nat pi explicit-arguments 0 s" autoParam" marked nat pi explicit-arguments -> 0 0 }T
T{ 0 s" Other" marked nat pi explicit-arguments 0 0 bv nat app nat pi explicit-arguments -> 1 1 }T
\ Under an mdata node too; a definition that hides a forall is not unfolded.
T{ 0 nat 0 box 0 nat nat pi expr-mk-mdata pi explicit-arguments -> 2 }T

\ ---- What a name means: one constant, several, a field of one, none.
: constant-new ( c-addr u type -- cinfo )
  >r name 0 box r> cval-new axiom-new dup kind-axiom cinfo-new swap dec ;
: meant ( c-addr u -- pair ) name 0 box 0 ctor-2 ;
: meant-field ( c-addr u -- pair ) name s" x" mk-string 1 list-of 0 ctor-2 ;
s" one" 0 nat nat pi constant-new  s" M.one" 0 nat nat pi constant-new
s" two" 0 nat 0 nat nat pi pi constant-new  s" none" nat constant-new  4 list-of constants' !
: with-meanings ( pairs n -- n' ) list-of meanings' ! s" n" asked-takes ;
T{ 0 with-meanings -> takes-unknown }T
T{ s" one" meant 1 with-meanings s" two" meant 1 with-meanings s" none" meant 1 with-meanings -> 1 2 0 }T
T{ s" one" meant s" M.one" meant 2 with-meanings -> 1 }T
T{ s" one" meant s" two" meant 2 with-meanings s" two" meant s" one" meant s" M.one" meant 3 with-meanings
   -> takes-two takes-two }T
T{ s" two" meant-field 1 with-meanings s" two" meant-field s" one" meant 2 with-meanings -> takes-unknown 1 }T
:noname s" n" asked-takes drop ; constant asks-once
T{ asks-once leaked-by -> 0 }T

\ ---- How a sign binds: notations by their nodes' names and descriptors.
: cat ( n -- descr ) >r s" term" name r> box 7 ctor-2 ;
: symbol ( -- descr ) s" +" mk-string 5 ctor-1 ;
: both ( p1 p2 -- descr ) s" andthen" name -rot 2 ctor-3 ;
: infix-descr ( level left p -- descr ) >r >r >r s" k" name r> box r> box r> 4 4 0 ctor-n ;
: notation ( descr c-addr u -- pair name ) name dup counted >r swap 0 ctor-2 r> ;
0 box descriptors !  0 box kinds' !
: known ( descr c-addr u -- )
  notation kinds' @ list-cons kinds' ! descriptors @ list-cons descriptors ! ;
65 65 symbol 66 cat both infix-descr s" term_+_" known
50 51 symbol symbol both 51 cat both infix-descr s" N.term_=_" known
35 36 symbol 35 cat both infix-descr s" term_|_" known
30 20 symbol 40 cat both infix-descr s" M.term_|__1" known
10 10 symbol infix-descr s" term_!_" known            \ it ends with a sign, not a value
9 9 0 box infix-descr s" term_?_" known
symbol s" term_~_" known  0 box s" term_%_" known      \ no trailing notation
0 box s" term_lost_" known                             \ one that Lean cannot evaluate
0 box s" other_+_" known  0 box s" term_+-_" known  0 box s" term_++_" known
0 box s" term_+__x" known  0 box s" term_+x" known  0 box s" term_+_x" known
kinds' @ s" term" name 3 box name-mk-num swap list-cons 0 box swap list-cons kinds' !
T{ s" +" asked-sign s" =" asked-sign -> 65 65 66 true 50 51 51 true }T
\ Two with one sign: the least level, the most of each side.
T{ s" |" asked-sign -> 30 36 40 true }T
T{ s" !" asked-sign s" ?" asked-sign s" ~" asked-sign s" %" asked-sign s" lost" asked-sign s" -" asked-sign
   -> false false false false false false }T
T{ s" →" asked-sign -> 25 0 25 true }T                \ one of the table's
:noname s" |" asked-sign 2drop 2drop s" lost" asked-sign drop ; constant signs-once
T{ signs-once leaked-by -> 0 }T
\ `asking` gives back what was asked before, after a THROW too.
: throws ( n -- ) throw ;
: asks-inside ( -- code flag ) 1 0 ['] throws ['] asking catch >r 2drop drop r> ak ak-context @ context = ;
T{ context ' asks-inside asking -> 1 true }T
T{ ak ak-context @ -> 0 }T

\ ---- Places in the tree (src/text/tree.fs). The text `a b +` makes `a + b`.
: ictx-new ( file-addr file-u c-addr u -- ictx )
  mk-string dup string-text nip box {: s end :}  mk-string >r s r> s counted end 0 4 0 ctor-n ;
s" t.lf" s" a b +" ictx-new constant lf-input
: sub ( from to -- substring ) >r >r s" made" mk-string r> box r> box 0 ctor-3 ;
: info ( from to -- info ) {: from to :} 0 from sub from box to 99 sub to box 0 4 0 ctor-n ;
: atom ( from to -- stx ) info s" t" mk-string 2 ctor-2 ;
: ident ( from to -- stx ) info 0 0 sub s" x" name 0 box 3 4 0 ctor-n ;
2 box constant no-info
: node ( stx1 .. stxn n -- stx )
  list-of mk-empty-array over [: counted array-push ;] list-each swap dec
  {: children :} no-info s" k" name children 1 ctor-3 ;
: span ( stx -- from to ) 0 ctor-get dup 1 ctor-get unbox swap 3 ctor-get unbox ;
: child ( stx i -- stx' ) swap 2 ctor-get swap array-get-core ;
: sum-piece ( -- p )
  pieces-clear  s" a b +" pieces-text!
  0 closed whole s" a" 0 1 token part+ s" +" 4 5 token part+ s" b" 2 3 token part+ ;
: in-lf ( i*x xt -- j*x ) lf-input swap placing ;
: re-placed ( stx -- stx' ) ['] tree-placed in-lf ;
: sum-tree ( -- stx ) 0 1 ident 2 3 atom 4 5 ident 2 node 2 node ;   \ (a (+ b))
sum-piece made-text 2drop
sum-tree re-placed constant sum
T{ sum span sum 0 child span sum 1 child span -> 0 5 0 1 2 5 }T
T{ sum 1 child 0 child span sum 1 child 1 child span -> 4 5 2 3 }T
\ The kind, the texts and the names stay; no blanks around a token; the text is the .lf file's.
T{ sum 1 ctor-get s" k" name name-eq sum 0 child obj-tag sum 1 child 0 child 1 ctor-get string-text s" t" str=
   -> 1 3 true }T
T{ sum 0 child 2 ctor-get s" x" name name-eq sum 0 child ctor-num-objs -> 1 4 }T
T{ sum 0 child 0 ctor-get dup 0 ctor-get dup 1 ctor-get unbox swap 2 ctor-get unbox
   rot 2 ctor-get dup 1 ctor-get unbox swap 2 ctor-get unbox -> 0 0 1 1 }T
T{ sum 0 child 0 ctor-get 0 ctor-get 0 ctor-get string-text s" a b +" str= -> true }T
\ Nothing to place: a missing node, an empty one, a leaf that no token made.
T{ 0 box re-placed 0 box = 0 node re-placed 0 ctor-get no-info = -> true true }T
T{ no-info s" t" mk-string 2 ctor-2 re-placed 0 ctor-get no-info = -> true }T
T{ 0 box 1 box 2 box 1 ctor-3 s" t" mk-string 2 ctor-2 re-placed 0 ctor-get obj-tag -> 1 }T
T{ 0 box 0 1 ident 2 node re-placed span -> 0 1 }T
\ Lean text kept as it stood: its nodes stay as Lean's; its tokens are where they were.
s" xx lean[ p q ]lean" pieces-text!
: raw-made ( -- ) pieces-clear s" p q" 9 12 lean-token made-text 2drop ;   \ LF, 9 blanks, p q, LF
raw-made
T{ 10 11 ident 12 13 ident 2 node re-placed dup 0 ctor-get no-info = swap dup 0 child span rot 1 child span
   -> true 9 10 11 12 }T
sum-piece made-text 2drop
: tree-once ( -- ) sum-tree re-placed dec ;
T{ ' tree-once leaked-by -> 0 }T
\ A deep tree (the command itself runs on a return stack of 128 MB).
: deep ( n -- stx ) 0 1 ident swap 0 ?do 1 node loop ;
T{ 100 deep re-placed span -> 0 1 }T

\ ---- Messages.
: msg-column ( msg -- n ) 1 ctor-get 1 ctor-get unbox ;
: msg-says ( msg -- c-addr u ) 4 ctor-get dup obj-tag data-compose = if 1 ctor-get then string-text ;
: wrong-at-3 ( -- msg ) s" wrong" mk-string 3 error-at ;
T{ ' wrong-at-3 in-lf dup msg-column swap dup msg-says s" wrong" str=
   swap dup 0 ctor-get string-text s" t.lf" str= swap 5 cells 1+ ctor-get-uint8 -> 3 true true 2 }T
\ A parser's message, at an offset of the made text.
s" t.lf" s" a + b" ictx-new constant made-input
: parse-message ( offset -- msg )
  [: s" expected" mk-string swap error-at ;] in-lf ;
: error-moved ( offset -- msg )
  parse-message dup made-input swap [: error-placed ;] in-lf swap dec ;
T{ 4 error-moved dup msg-column swap msg-says
   s\"  \nin the Lean text made from this place: a + b" 1 /string str= -> 2 true }T
T{ 4 error-moved 4 ctor-get 0 ctor-get string-text s" expected" str= 2 error-moved msg-column -> true 4 }T
T{ 5 error-moved msg-column -> 3 }T   \ behind the last token: its end
raw-made
T{ 12 error-moved dup msg-column swap 4 ctor-get string-text s" expected" str= -> 11 true }T
\ Of several lines the one of the place alone.
: lines-made ( -- ) pieces-clear 0 closed whole s" p" 9 10 lean-token part+ s" q" 11 12 token part+ made-text 2drop ;
lines-made
T{ 13 error-moved msg-says s\"  \nin the Lean text made from this place:  q" 1 /string str= -> true }T
sum-piece made-text 2drop
: message-once ( -- ) 4 error-moved dec ;
T{ ' message-once leaked-by -> 0 }T
T{ 5 ' throws ' in-lf catch nip nip  tr tr-input @ -> 5 0 }T

\ ---- The hook and the commands (src/cli/text.fs). Lean's parser is a double: a text that it
\ is given makes the tree of its first byte; BAD in it is an error there, HALF ends the
\ command before it; at the end of a text it says `eoi`.
0 box meanings' !   \ no name is known
variable plain   \ how often it was given a text that is not made here
: found-at ( c-addr u c-addr2 u2 -- offset true | false )   \ where the second begins in the first
  2over drop >r search if drop r> - true else 2drop r> drop false then ;
: r-new ( stx offset log -- r ) swap state-at swap pair-new pair-new ;
: said-bad ( log ictx offset -- log' )
  swap [: s" BAD" mk-string swap error-at ;] placing array-push ;
: eoi ( -- stx ) no-info s" eoi" mk-string 2 ctor-2 ;
: parser ( ictx context mps log -- r )
  {: ictx context mps log :}  mps 0 ctor-get unbox ictx input-string string-text {: at a u :}
  1 plain +!  at u = if eoi u log r-new exit then
  a u s" BAD" found-at if log ictx rot said-bad to log then
  0 1 atom  a u s" HALF" found-at 0= if u then  log r-new ;
: parser' ( ictx context mps log -- r )   \ and what it was given is let go
  {: i c m l :} i c m l parser  i dec c dec m dec ;
s" Lean.Parser.parseCommand" info-make constant hook-info
T{ hook-info info-xt @ ' parser' hook-info info-xt !  text-hook  hook-info info-xt @ ' parse-any =  nip -> true }T
: file-input ( -- file-addr file-u ) s" d.lf" ;
: command ( file-addr file-u text-addr text-u offset -- r )
  >r ictx-new context counted r> state-at mk-empty-array hook-info info-xt @ execute ;
: r-says ( r k -- c-addr u ) swap tl tl swap array-get-core msg-says ;
: r-errors ( r -- n ) tl tl array-size ;
: r-first ( r -- column ) tl tl 0 array-get-core msg-column ;
: eoi? ( r -- flag ) hd dup ctor-num-objs 2 = if 1 ctor-get string-text s" eoi" str= else drop false then ;
: outcome ( r -- eoi? errors at ) dup eoi? swap dup r-errors swap r-at ;
\ Another ending goes to Lean's parser as it stands.
T{ 0 plain ! s" d.lean" s" abc" 0 command dup hd span rot r-at plain @ -> 0 1 3 1 }T
\ One command: its tree at its place in the text, no error, and the place behind it.
T{ s" d.lf" s"  def f := 1 end f def" 0 command dup outcome 3 roll hd span -> false 0 17 1 4 }T
T{ s" d.lf" s" def f := 1 end f def g := 2 end g" 16 command dup outcome 3 roll hd span -> false 0 33 17 20 }T
\ The end of the text, with and without blanks behind the last command.
T{ s" d.lf" s" def f := 1 end f" 16 command outcome -> true 0 16 }T
T{ s" d.lf" s" def f := 1 end f  " 16 command outcome s" d.lf" s" " 0 command outcome -> true 0 18 true 0 0 }T
\ A command that is refused, one that Lean's parser refuses, two in one: told, and the next
\ command is the answer.
T{ s" d.lf" s" def f := + end f def g := 2 end g" 0 command dup outcome 3 roll r-first -> false 1 33 9 }T
T{ s" d.lf" s" def f := BAD end f def g := 2 end g" 0 command dup outcome 3 roll dup r-first swap 0 r-says
   s\"  \nin the Lean text made from this place: def f := BAD" 1 /string str= -> false 1 35 9 true }T
T{ s" d.lf" s" lean[ one HALF ]lean def g := 2 end g" 0 command dup outcome 3 roll dup r-first swap 0 r-says
   s" one command at a time: this is a second one" str= -> false 1 37 10 true }T
T{ s" d.lf" s" 1 def f := BAD end f + " 0 command outcome -> true 3 23 }T
\ A header's names that nothing declares, with the declaration's name in its namespace.
T{ tx tx-added @ array-size s" d.lf" s" def f mm := 1 end f" 0 command drop
   tx tx-added @ array-size swap - -> 1 }T
T{ tx tx-added @ dup array-size 1- array-get-core dup tl string-text s" mm" str=
   swap hd dup name-last string-text s" f" str= swap name-pre name-last string-text s" N" str= -> true true true }T
\ Memory that runs out is the runtime's end, not a fault; another THROW passes.
T{ ' ?text-full 0 swap catch -> 0 }T
T{ 7 ' ?text-full catch nip -> 7 }T
: command-once ( -- )
  s" d.lf" s" def f := BAD end f 1 def g mm := lean[ a ]lean end g" 0 command dec
  tx tx-added @ array-size drop ;
T{ added-ready ' command-once leaked-by 8 < -> true }T
.( tests/text/lean.fs: all tests passed) cr
