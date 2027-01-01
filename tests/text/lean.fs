\ Unit tests of what joins a LeanForth text to Lean, over doubles of Lean's functions:
\ src/text/ask.fs (a name's explicit arguments, how a sign binds), src/text/tree.fs (places in
\ the tree and in messages), src/cli/text.fs (the hook, one command after the other, what is
\ kept of each) and src/cli/statement.fs (the variables that Lean added; its report lines are
\ tests/cli/elab.fs's). The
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
variable modules'    \ a List of pairs: a kind's name, the number of its module
0 box modules' !
2variable olean-folder   s" Makefile" olean-folder 2!   \ the file found for any module; none: no folder has it
variable constants'  \ the constants that find? knows, a List of ConstantInfos
variable kinds'      \ the syntax kinds, a List of names
: token-of ( stx k -- from to )   \ its k-th child's place
  swap 2 ctor-get swap array-get-core 0 ctor-get dup 1 ctor-get unbox swap 3 ctor-get unbox ;
include ./same-leaf.fs
\ Lean's tables (src/cli/lean-tables.fs): an extension is its number k, a table the k-th of
\ tables'. The constants of an attribute, a scoped extension and a plain one differ in shape.
create tables' 9 cells allot
variable term-kinds'   variable step-kinds'   \ the kinds of two categories, Lists of names
0 box term-kinds' !   0 box step-kinds' !
variable action-kinds'   0 box action-kinds' !   create other$ ," level"
variable action-category   other$ action-category !   \ those of one more, by its name
: table! ( k -- ) 0 box 0 box 0 box 0 3 0 ctor-n swap cells tables' + ! ;   \ another object
: in-stack ( table -- stack ) 0 box 0 ctor-2  0 box 1 ctor-2  0 1 0 ctor-n ;
2variable open-scope   s" " open-scope 2!   \ the one namespace that is open
: tables-new ( -- ) 9 0 do i table! loop ;   tables-new
: scoped-of ( ext -- x ) 0 box swap 0 ctor-2 ;
: attribute-of ( ext -- x ) >r 0 box 0 box r> scoped-of 0 ctor-3 ;
variable space-asked   0 box space-asked !   \ the namespace in which the last name was asked for, a Name
variable spaces-open   \ how many namespaces were open for names when the last was asked for
get-current lean-code set-current
: Lean.PersistentEnvExtension.getState._redArg ( default ext env mode name -- state )
  drop drop dec nip unbox dup cells tables' + @ counted swap 7 < if in-stack then ;
: Lean.FileMap.toPosition ( map offset -- position ) swap dec 1 box swap 0 ctor-2 ;
: Lean.FileMap.ofPosition ( map position -- offset ) nip dup 1 ctor-get swap dec ;
: Lean.stringToMessageData ( s -- data ) ;
: Lean.MessageLog.add ( msg log -- log' ) swap array-push ;
: String.toName ( s -- name ) dup string-text dotted swap dec ;
: Lean.ResolveName.resolveGlobalName ( env opts ns opens name -- list )
  dec 0 over [: drop 1+ ;] list-each spaces-open !  dec
  space-asked @ dec space-asked !  drop dec  meanings' @ counted ;
: Lean.Environment.find? ( env name u8 -- option )
  drop swap dec  constants' @ [: ( n c -- n c | n 0 ) 2dup info-name name-eq 0= if drop 0 then ;]
  list-first swap dec  dup if counted option-some else drop 0 box then ;
: Lean.hasMatchPatternAttribute ( env name -- u8 )   \ one name: rfl
  swap dec  dup name-last string-text s" rfl" str= 1 and swap dec ;
: Lean.isReservedName ( env name -- u8 )   \ one name: once
  swap dec  dup name-last string-text s" once" str= 1 and swap dec ;
: Lean.NameSet.contains ( set name -- u8 )
  nip dup name-last string-text open-scope 2@ str= 1 and swap dec ;
: Lean.Parser.getCategory ( categories name -- option )   \ categories borrowed
  nip dup name-last string-text {: a u :}  a u s" term" str= if term-kinds' @ else
  a u s" tactic" str= if step-kinds' @ else  a u action-category @ count str= if action-kinds' @ else 0 box then then then
  counted swap dec
  0 box swap 0 ctor-2 option-some ;
: Lean.PersistentHashMap.contains._redArg ( beq hash map name -- u8 )
  2swap 2drop  2dup swap member? 1 and >r dec dec r> ;
: Lean.Parser.getSyntaxNodeKinds ( env -- list ) dec kinds' @ counted ;
: Lean.Parser.getTokenTable ( env -- trie ) dec s" const" mk-string ;   \ its one token
: Lean.Data.Trie.find?._redArg ( trie s -- option )   \ both borrowed
  string-text rot string-text compare if 0 box else 1 box option-some then ;
: Lean.privateToUserName ( name -- name ) ;
: Lean.Syntax.getPos? ( stx canonical -- option ) drop dup 0 token-of drop swap dec box option-some ;
: Lean.Syntax.getTailPos? ( stx canonical -- option )
  drop dup dup 2 ctor-get array-size 1- token-of nip swap dec box option-some ;
: Lean.Name.append ( n1 n2 -- n ) dup name-last counted swap dec name-mk-str ;   \ (n2 of one part)
: Lean.ResolveName.resolveNamespace ( env ns opens name -- list )   \ the name and N.name
  >r 0 over [: drop 1+ ;] list-each spaces-open !  dec swap dec r>   ( ns name )
  dup counted -rot dup name-last counted swap dec name-mk-str  2 list-of ;
: Lean.Environment.getModuleIdxFor? ( env name -- option )   \ both borrowed; a module's number is its place
  nip 0 box swap modules' @ [: ( option name pair -- option name ) 2dup hd name-eq if tl counted option-some rot drop swap else drop then ;]
  list-each drop ;
: Lean.findOLean ( name world -- result )
  drop dec  olean-folder 2@ dup if mk-string io-result-mk-ok else mk-string io-result-mk-error then ;
: Lean.Environment.header ( env -- header )   \ its modules, each with its name: Mathlib.A, A.Mathlib
  drop 0 box 0 box 0 box
  mk-empty-array  s" Mathlib.A" name 0 1 0 ctor-n 0 1 0 ctor-n array-push  s" A.Mathlib" name 0 1 0 ctor-n 0 1 0 ctor-n array-push
  0 4 0 ctor-n ;
set-current
bridge-bind
mk-empty-array s" Lean.MessageLog.empty" constant!
0 box s" Lean.Name.instBEq" constant!   0 box s" Lean.instHashableName" constant!
0 box attribute-of s" Lean.Elab.macroAttribute" constant!
1 box attribute-of s" Lean.Elab.Term.termElabAttribute" constant!
2 box attribute-of s" Lean.Elab.Command.commandElabAttribute" constant!
3 box attribute-of s" Lean.Elab.Tactic.tacticElabAttribute" constant!
4 box attribute-of s" Lean.PrettyPrinter.Delaborator.delabAttribute" constant!
5 box attribute-of s" Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute" constant!
6 box scoped-of s" Lean.Parser.parserExtension" constant!
7 box s" Lean.aliasExtension" constant!  8 box s" Lean.Meta.defaultInstanceExtension" constant!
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
T{ 0 nat 0 s" optParam" marked 0 nat nat pi pi pi explicit-arguments -> 1 }T   \ up to the one left out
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
\ Lean names f.induct before it makes it: it takes nothing until it is there, and nothing then.
T{ s" unmade" meant 1 with-meanings s" unmade" meant s" one" meant 2 with-meanings -> 0 takes-two }T
T{ s" two" meant-field 1 with-meanings s" two" meant-field s" one" meant 2 with-meanings -> takes-unknown 1 }T
s" once" 0 nat nat pi constant-new constants' @ list-cons constants' !
T{ s" once" meant 1 with-meanings s" once" meant s" one" meant 2 with-meanings -> 0 takes-two }T
T{ s" one" meant 1 with-meanings -> 1 }T
\ Whether one of them has an argument with a value of its own, (k : Nat := 5), that is left out.
s" optional" 0 nat 0 s" optParam" marked nat pi pi constant-new constants' @ list-cons constants' !
s" by-steps" 1 s" optParam" marked nat pi constant-new constants' @ list-cons constants' !
: leaving ( pairs n -- flag ) list-of meanings' ! context [: s" n" leaves-out? ;] asking ;
T{ s" optional" meant 1 leaving  s" one" meant 1 leaving  s" one" meant s" optional" meant 2 leaving -> true false true }T
T{ s" by-steps" meant 1 leaving  s" optional" meant-field 1 leaving  s" unmade" meant 1 leaving  0 leaving
   -> false false false false }T
\ A variable of that name hides them: it leaves nothing out.
: variable-leaving ( -- flag ) s" n" local+ s" n" leaves-out? ;
slabs-ready
T{ s" optional" meant 1 list-of meanings' !  context ' variable-leaving asking  rd rd-locals slab-clear  s" optional" meant 1 leaving
   -> false true }T
s" optional" meant 1 list-of meanings' !
T{ :noname context [: s" n" leaves-out? drop ;] asking ; leaked-by -> 0 }T
:noname s" n" asked-takes drop ; constant asks-once
T{ asks-once leaked-by -> 0 }T

\ ---- What Lean keeps in a pattern: constructors, and @[match_pattern]; all else is a variable.
: constructor-new ( c-addr u type -- cinfo )
  >r name 0 box r> cval-new axiom-new dup info-ctor cinfo-new swap dec ;
s" some" 0 nat nat pi constructor-new constants' @ list-cons constants' !
s" rfl" nat constant-new constants' @ list-cons constants' !
: varies ( pairs n -- flag ) list-of meanings' ! context [: s" n" pattern-variable? ;] asking ;
T{ s" some" meant 1 varies  s" rfl" meant 1 varies  s" one" meant 1 varies  0 varies  s" unmade" meant 1 varies
   -> false false true true true }T
T{ s" one" meant s" some" meant 2 varies  s" some" meant s" one" meant 2 varies  s" some" meant-field 1 varies -> false false true }T
:noname context [: s" n" pattern-variable? drop ;] asking ; constant asks-pattern
T{ asks-pattern leaked-by -> 0 }T
\ The namespace is asked for and given back.
: space-held ( -- n ) context [: 2 asked rc@ ;] asking ;
T{ space-held asks-pattern execute asks-pattern execute space-held = -> true }T
\ Of `def A.f` the constructors of A are meant; what n takes is asked as before.
: space-for ( c-addr u -- c-addr' u' )   \ of a declaration of that name
  rd rd-name 2!  asks-pattern execute  0 0 rd rd-name 2!  s" " mk-string space-asked @ msg-name+ string-text ;
T{ s" A.f" space-for s" N.A" compare  s" f" space-for s" N" compare -> 0 0 }T
T{ :noname s" A.f" rd rd-name 2!  asks-pattern execute  0 0 rd rd-name 2!  0 box space-asked @ dec space-asked ! ; leaked-by -> 0 }T
s" rfl" meant 1 list-of meanings' !
T{ asks-pattern leaked-by -> 0 }T

\ ---- How a sign binds: notations by their nodes' names and descriptors.
: cat ( n -- descr ) >r s" term" name r> box 7 ctor-2 ;
: symbol-of ( c-addr u -- descr ) mk-string 5 ctor-1 ;
: symbol ( -- descr ) s"  + " symbol-of ;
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
35 20 symbol 35 cat both infix-descr s" term_&_" known
30 36 symbol 40 cat both infix-descr s" M.term_&_" known
10 10 symbol infix-descr s" term_!_" known            \ it ends with a sign, not a value
9 9 0 box infix-descr s" term_?_" known
symbol s" term_~_" known  0 box s" term_%_" known      \ no trailing notation
0 box s" term_lost_" known                             \ one that Lean cannot evaluate
0 box s" other_+_" known  0 box s" term_+-_" known  0 box s" term_++_" known
0 box s" term_+__x" known  0 box s" term_+x" known  0 box s" term_+_x" known
kinds' @ s" term" name 3 box name-mk-num swap list-cons 0 box swap list-cons kinds' !
T{ s" +" asked-sign s" =" asked-sign -> 65 65 66 true 50 51 51 true }T
\ Two with one sign: that of an open namespace, or of none, goes before the other; of two
\ such the least level, the most of each side. One of no open namespace serves alone.
T{ s" |" asked-sign  s" M" open-scope 2!  s" |" asked-sign  s" " open-scope 2! -> 35 36 35 true 30 36 40 true }T
\ (The most of the left sides too when the first one asked has it.)
T{ s" M" open-scope 2!  s" &" asked-sign  s" " open-scope 2! -> 30 36 40 true }T
T{ s" !" asked-sign s" ?" asked-sign s" ~" asked-sign s" %" asked-sign s" lost" asked-sign s" -" asked-sign
   -> false false false false false false }T
T{ s" →" asked-sign -> 25 0 25 true }T                \ one of the table's
:noname s" |" asked-sign 2drop 2drop s" lost" asked-sign drop ; constant signs-once
T{ signs-once leaked-by -> 0 }T

\ ---- `open A in` and `open-scoped[ A ] in`: the signs of A, as each namespace that Lean
\ finds for the name, are open for the command behind it. Its names are for the first alone.
: open-for ( -- signs# names# ) context [: openings swap 2 0 do 0 over [: drop 1+ ;] list-each swap dec swap loop swap ;] asking ;
: opened? ( c-addr u -- flag ) name dup context ['] opened-before? asking swap dec ;
slabs-ready
T{ open-for s" M" opened? -> 0 0 false }T
T{ s" M" open-noted  open-for s" M" opened? s" S" opened?  s" |" asked-sign -> 2 2 true false 30 36 40 true }T
T{ s" n" asked-takes drop spaces-open @ -> 2 }T   \ a name's meaning is asked with them
slabs-ready
T{ s" M" scoped-noted  open-for s" M" opened? s" S" opened?  s" |" asked-sign -> 2 0 true false 30 36 40 true }T
T{ s" n" asked-takes drop spaces-open @ -> 0 }T
\ The next namespace is looked for in those open for names, never in those open for signs.
T{ s" S" open-noted  s" S" opened? spaces-open @ -> true 0 }T
slabs-ready
T{ s" M" open-noted s" S" scoped-noted  s" S" opened? spaces-open @  open-for -> true 2 4 2 }T
:noname open-for 2drop s" M" opened? drop s" T" opened? drop ; constant opened-once
T{ opened-once leaked-by -> 0 }T
T{ s" M" name dup counted 1 ctor-1 opens-it? nip -> false }T
T{ s" M" open-noted  s" N.M" opened?  s" M.M" opened? -> true false }T   \ within namespace N
slabs-ready
\ Which commands open one, and that each is forgotten behind its command.
: noted ( c-addr u -- signs# names# )
  0 command-read drop  0 [: og-names @ if 1+ then ;] rd rd-openings slab-each  rd rd-openings slab-count swap ;
T{ s" open M" noted  s" open[ M S ]" noted  s" open-scoped[ M S ]" noted  s" open[ M ] in open-scoped[ S ]" noted
   -> 1 1 2 2 2 0 2 1 }T
T{ s" open[ M ] only[ x ]" noted  s" open[ M ] hiding[ x ]" noted  s" namespace M" noted  s" def f := 1 end f" noted -> 0 0 0 0 0 0 0 0 }T
slabs-ready

\ ---- How another notation binds: its own level, and each operand's in order.
slabs-ready
kinds' @ descriptors @
: unary ( p -- descr ) s" group" name swap 1 ctor-2 ;
: space ( -- descr ) s" ppSpace" name 0 ctor-1 ;
: other-part ( -- descr ) s" ident" name 8 ctor-1 ;   \ another parser
: leading ( level p -- descr ) >r >r s" k" name r> box r> 3 ctor-3 ;
: asked-levels ( c-addr u -- levels.. n level true | false )
  context [: levels-of dup if >r >r levels# 0 ?do i level-at loop levels# r> r> then ;] asking ;
1000 symbol 0 cat symbol both both leading s" term‖_‖" known
75 space 76 cat unary both leading s" N.term-_" known
1022 1024 symbol infix-descr s" term_⁻¹" known
1000 0 box leading s" termℵ" known   999 symbol leading s" ω" known
9 other-part 3 cat both leading s" term◇_" known   9 3 cat other-part both leading s" term□_" known
symbol s" term△" known   0 box s" term▽" known   0 box s" term_lost_x" known
5 5 symbol 6 cat both infix-descr s" term_×_" known
T{ s" ‖_‖" asked-levels  s" -_" asked-levels  s" ⁻¹" asked-levels -> 0 1 1000 true 76 1 75 true 1024 1 1022 true }T
T{ s" ℵ" asked-levels s" ω" asked-levels -> 0 1000 true 0 999 true }T
\ None: a part that Lean reads otherwise, first or second; no notation at all; no such kind.
T{ s" ◇_" asked-levels s" □_" asked-levels s" △" asked-levels s" ▽" asked-levels s" none" asked-levels
   -> false false false false false }T
\ Of two of one kind the one that is open, though the other stands first; a private one is.
8 8 symbol leading s" S.term♯" known   9 9 symbol leading s" S.term♭" known  7 7 symbol leading s" R.term♭" known
T{ s" ♯" asked-levels  s" S" open-scope 2!  s" ♭" asked-levels  s" " open-scope 2!  s" ♭" asked-levels
   -> 0 8 true 0 9 true 0 7 true }T
5 5 symbol leading s" _private.S.term♮" known   6 6 symbol leading s" R.term♮" known
T{ s" ♮" asked-levels -> 0 5 true }T
\ One that Lean cannot evaluate. The whole name of the kind, too, and `_×_` only so.
T{ 0 box s" term_lost_" known s" term_lost_" asked-levels -> false }T
\ The signs of a notation, a hole for each operand; a sign that holds the hole's byte is none.
5 s" ℤ_[" symbol-of 0 cat s" ] " symbol-of both both leading s" termℤ_[_]" known
5 s\" a\zb" symbol-of 0 cat both leading s" terma_" known   5 0 box leading s" termnothing" known
: worded ( kind-addr kind-u -- c-addr u ) context ['] notation-word asking ;
: signs-are ( c-addr u c-addr2 u2 -- flag ) 2>r asked-levels if drop 0 ?do drop loop then  rd rd-signs slab-data 2r> str= ;
5 0 s" noWs" name 0 ctor-1 s" ⟦" symbol-of 7 cat both both infix-descr s" term__⟦_" known
: tight-part ( -- descr ) s" noWs" name 0 ctor-1 ;
5 s" ⌈" symbol-of tight-part both 0 cat tight-part s" ⌉" symbol-of tight-part s" !" symbol-of both both both both both
leading s" term⌈_⌉!" known
\ (Behind an operand the mark stays; between two signs it goes, and they are one.)
T{ s" ⌈_⌉!" s\" ⌈\x02\z\x02⌉!" signs-are -> true }T
T{ s" __⟦_" asked-levels s" __⟦_" s\" \z\x02⟦\z" signs-are -> 0 7 2 5 true true }T
T{ s" ℤ_[_]" asked-levels  s" a_" asked-levels -> 0 1 5 true false }T
T{ s" ℤ_[_]" s\" ℤ_[\z]" signs-are  s" term_×_" s\" \z+\z" signs-are  s" nothing" s" " signs-are -> true true true }T
T{ s" term_×_" asked-levels  s" ×_" asked-levels -> 5 6 2 5 true false }T
\ A sign that is a word has a capital in the kind's name: term_Mod_ and termDim.
5 5 s"  mod " symbol-of 6 cat both infix-descr s" term_Mod_" known   999 s" dim" symbol-of leading s" termDim" known
T{ s" _mod_" s\" \zmod\z" signs-are  s" dim" s" dim" signs-are  s" _Mod_" s\" \zmod\z" signs-are -> true true true }T
1024 s" const" symbol-of leading s" termConst_1" known
\ A kind that has a _ for the blank before each value, too.
1024 s" MDiff" symbol-of 1023 cat both leading s" termMDiff__" known
1024 s" XDiff" symbol-of 1023 cat both leading s" termXDiff_" known
T{ s" termXDiff_" worded s" XDiff_" str= -> true }T
\ A word that goes on where the kind has ended.
T{ s" ____" s" _____" kinds-alike?  s" ___" s" ______" kinds-alike? -> false true }T
1024 s" CMDiff" symbol-of 1023 cat 1023 cat both both leading s" termCMDiff____" known
T{ s" termMDiff__" worded s" MDiff_" str=  s" termCMDiff____" worded s" CMDiff__" str= -> true true }T
T{ s" MDiff_" s\" MDiff\z" signs-are  s" CMDiff__" s\" CMDiff\z\z" signs-are  s" CMDiff_" asked-levels  s" MDif_" asked-levels
   -> true true false false }T
T{ s" termConst_1" worded s" const" str= -> true }T
5 5 s"  nEd " symbol-of 6 cat both infix-descr s" term_NEd_" known
T{ s" _mOd_" asked-levels s" _mo_" asked-levels s" diM" asked-levels s" _ned_" asked-levels -> false false false false }T
T{ s" term_Mod_" worded s" _mod_" str=  s" termDim" worded s" dim" str=  s" term‖_‖" worded s" ‖_‖" str=
   s" termnokind_" worded s" nokind_" str= -> true true true true }T
\ One that binds a variable: its word is made of its signs, with Lean's parser of the
\ variable by its kind (tags 3, 8, 9) and a part that need not be there left out.
: bound-by ( -- descr ) s" extBinder" mk-string s" B.extBinders" name 0 box 9 ctor-3 ;
: sum-variable ( -- descr ) s" M.bigOpBinders" name 8 ctor-1 ;
: node-variable ( -- descr ) s" B.extBinders" name 0 box 0 box 3 ctor-3 ;
: maybe ( p -- descr ) s" optional" name swap 1 ctor-2 ;
: comma ( -- descr ) s" , " symbol-of ;
60 s" ⨆ " symbol-of bound-by comma 60 cat both both both leading s" M.term⨆_,_" known
60 s" ∫ " symbol-of bound-by s"  in " symbol-of 0 cat comma 61 cat s"  ∂" symbol-of 70 cat both both both both both both both
leading s" term∫_In_,_∂_" known
60 s" ∫⁻ " symbol-of bound-by s"  in " symbol-of 0 cat comma 61 cat s"  ∂" symbol-of 70 cat both both both both both both both
leading s" term∫⁻_In_,_∂_" known
67 s" ∑ " symbol-of sum-variable s"  with " symbol-of 0 cat both maybe comma 67 cat both both both both leading s" M.bigsum" known
5 s" ⨅ " symbol-of node-variable 9 cat both both leading s" term⨅_,_" known      \ no comma: it binds nothing
T{ 0 box parser-name -> 0 }T   \ a parser without parts has no name
T{ s" ⨆" asked-levels  s" ∫in_∂_" asked-levels  s" bigsum" asked-levels -> 0 60 2 60 true 0 0 61 70 4 60 true 0 67 2 67 true }T
\ Whether a word is a name's is known without a question to Lean that would lose it.
: word-kept ( kind-addr kind-u -- c-addr u )
  context [: levels-of 2drop binding-word 2dup name-like? drop ;] asking ;
T{ s" term∫_In_,_∂_" word-kept s" ∫in_∂_" str= -> true }T
T{ s" ⨆_,_" asked-levels s" ∫" asked-levels s" ∫in_" asked-levels s" ⨅" asked-levels s" ⨆x" asked-levels
   -> 0 60 2 60 true false false false false }T
T{ s" ∫in_∂_" s\" ∫\x01in\z,\z∂\z" signs-are  s" bigsum" s\" ∑\x01,\z" signs-are -> true true }T
:noname s" ∫in_∂_" asked-levels drop drop 0 ?do drop loop ; constant bound-once
T{ bound-once leaked-by bound-once leaked-by -> 0 0 }T
:noname s" ‖_‖" asked-levels 2drop 2drop s" ▽" asked-levels drop ; constant levels-once
T{ levels-once leaked-by -> 0 }T
descriptors ! kinds' !
\ A sign of Lean's grammar now: its token table says so. Outside `asking` nothing is known.
: sign-now ( c-addr u -- flag ) context ['] token-now? asking ;
T{ s" const" sign-now s" cons" sign-now s" cons" token-now? -> true false true }T
\ What is no token is no sign; nor is a variable whose name ends as a sign with a hole does.
: sign-name-now ( c-addr u -- flag ) context ['] sign-name? asking ;
: own-holed ( c-addr u -- flag ) 2dup local+ holed-sign? ;   \ of a variable of that name
: variable-holed ( c-addr u -- flag ) context ['] own-holed asking ;
T{ s" cons" sign-name-now  s" v_" variable-holed -> false false }T
\ A variable of the text hides a constructor in a pattern too.
: own-varies ( c-addr u -- flag ) 2dup local+ pattern-variable? ;
0 box meanings' !
T{ s" const" context ' pattern-variable? asking  s" cons" context ' pattern-variable? asking -> false true }T   \ a sign is no name
T{ s" some" meant 1 list-of meanings' !  s" n" context ' own-varies asking  0 box meanings' ! -> true }T
:noname s" const" sign-now s" cons" sign-now 2drop ; constant asks-signs
T{ asks-signs leaked-by -> 0 }T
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
\ (a, with the blank behind it that the made text has and the file too)
: blank-behind ( -- substring ) s" a + b" mk-string 1 box 2 box 0 ctor-3 ;
: spaced-a ( -- stx ) 0 0 sub 0 box blank-behind 1 box 0 4 0 ctor-n s" a" mk-string 2 ctor-2 ;
T{ spaced-a re-placed 0 ctor-get 2 ctor-get dup 1 ctor-get unbox swap 2 ctor-get unbox -> 1 1 }T
\ Nothing to place: a missing node, an empty one, a leaf that no token made.
T{ 0 box re-placed 0 box = 0 node re-placed 0 ctor-get no-info = -> true true }T
T{ no-info s" t" mk-string 2 ctor-2 re-placed 0 ctor-get no-info = -> true }T
T{ 0 box 1 box 2 box 1 ctor-3 s" t" mk-string 2 ctor-2 re-placed 0 ctor-get obj-tag -> 1 }T
T{ 0 box 0 1 ident 2 node re-placed span -> 0 1 }T
\ Lean text kept as it stood: its nodes stay as Lean's; its tokens are where they were.
: the-text ( -- c-addr u ) s" xx lean[ p q ]lean" ;
: raw-made ( -- ) pieces-clear the-text pieces-text! s" p q" 9 12 lean-token made-text 2drop ;   \ LF, 9 blanks, p q, LF
raw-made
T{ 10 11 ident 12 13 ident 2 node re-placed dup 0 ctor-get no-info = swap dup 0 child span rot 1 child span
   -> true 9 10 11 12 }T
\ The blanks behind a token of it stay, where they stand so in the file; a comment too. Never behind a word.
: blanks-of ( stx -- c-addr u ) 0 ctor-get 2 ctor-get substring-text ;
: in-made ( from to -- substring )   \ of the text that raw-made makes
  >r >r s\" \n         p q\n" mk-string r> box r> box 0 ctor-3 ;
: before-blanks ( from to end -- stx )   \ an atom of the made text, blanks from to to end behind it
  {: from to end :}  from from in-made from box to end in-made to box 0 4 0 ctor-n  s" t" mk-string 2 ctor-2 ;
s" t.lf" the-text ictx-new constant raw-input
: raw-placed ( stx -- stx' ) raw-input ['] tree-placed placing ;
: kept-blanks ( from to end -- c-addr u ) before-blanks raw-placed blanks-of ;
T{ 10 11 12 kept-blanks s"  " str=  10 11 11 kept-blanks nip -> true 0 }T
T{ 12 13 14 kept-blanks nip -> 0 }T   \ a new line there, a blank in the file
T{ 10 11 12 before-blanks raw-placed 0 ctor-get 2 ctor-get dup 1 ctor-get unbox swap 2 ctor-get unbox -> 10 11 }T
: blanks-once ( -- ) 10 11 12 before-blanks raw-placed dec ;
T{ ' blanks-once leaked-by -> 0 }T
sum-piece made-text 2drop
: tree-once ( -- ) sum-tree re-placed dec ;
T{ ' tree-once leaked-by -> 0 }T
\ What the tree says of the text's words and Lean texts (piece.fs's met places): each word a
\ token of the tree, each Lean text one node or token of its own.
: met ( stx -- from | -1 ) tree-told unmet dup if place-from @ else drop -1 then ;
: sum-again ( -- ) sum-piece made-text 2drop ;
sum-again T{ sum-tree met -> -1 }T
sum-again T{ 0 1 ident 2 3 atom 2 node met -> 2 }T     \ b is not in the tree
sum-again T{ 0 5 atom met -> 4 }T                       \ one token over all three words
sum-again T{ 0 box met -> 0 }T
: kind-set ( stx c-addr u -- stx ) 2>r dup 1 ctor-release dup 1 2r> name ctor-set ;
sum-again T{ sum-tree no-info s" t" mk-string 2 ctor-2 2 node met -> -1 }T   \ a token that Lean made up
raw-made T{ 10 11 ident 12 13 ident 2 node met -> -1 }T
raw-made T{ 10 13 ident met -> -1 }T
\ Where a word of the text stands for a sign, a name of Lean's does not meet it (usr of [usr]).
: signed-again ( -- )
  pieces-clear  s" a b +" pieces-text!
  0 closed whole s" a" 0 1 token part+ s" +" 4 5 lean-sign part+ s" b" 2 3 token part+ made-text 2drop ;
signed-again T{ sum-tree met -> -1 }T
\ ---- Whether Lean or a library made a kind (src/text/own-kinds.fs): of a module of Mathlib's, of
\ another, of this file; of no declaration, and one that Lean's parser has built in or made up.
\ A form of the tables has its whole name too.
: own? ( c-addr u -- flag ) name dup library-kind? swap dec ;
: own-here? ( c-addr u -- flag ) context [: own? ;] asking ;
: form? ( c-addr u -- flag ) name dup own-form? swap dec ;
: form-here? ( c-addr u -- flag ) context [: form? ;] asking ;
: moduled ( module c-addr u -- ) name swap box 0 ctor-2 modules' @ list-cons modules' ! ;
0 s" Matrix.vecNotation" moduled  1 s" Mine.setBuilder" moduled
s" Mine.fun" nat constant-new constants' @ list-cons constants' !
\ What Lean's parser has built in is in a set of its own.
s" builtIn" name 1 list-of st-mk-ref s" Lean.Parser.builtinSyntaxNodeKindSetRef" constant!
: built-in? ( c-addr u -- flag ) name dup built-in-kind? swap dec ;
T{ s" builtIn" built-in?  s" none" built-in? -> true false }T
:noname ( kind -- flag ) name-root dup s" Mine" last-part? over s" token" last-part? or
  over s" antiquotNestedExpr" last-part? or  over s" interpolatedStrLitKind" last-part? or
  swap s" patternIgnore" last-part? or 0= ; is built-in-kind?
T{ s" Matrix.vecNotation" own-here?  s" Mine.setBuilder" own-here?  s" Mine.fun" own-here? -> true false false }T
T{ s" ident" own-here?  s" null" own-here?  s" Mine.group" own-here? -> true true false }T
\ (A name that Lean's parser has too, but the file declares.)
s" declaredHere" nat constant-new constants' @ list-cons constants' !
T{ s" declaredHere" own-here? -> false }T
\ $x is as what it stands for, or any term.
T{ s" ident.antiquot" own-here?  s" term.pseudo.antiquot" own-here?  s" Mine.group.antiquot" own-here?
   s" antiquotNestedExpr" own-here? -> true true false false }T
0 s" Mine.vecNotation" moduled  0 s" vecNotation" moduled  1 s" Function.term_On_" moduled
T{ s" Matrix.vecNotation" form-here?  s" Mine.vecNotation" form-here?  s" vecNotation" form-here? -> true false false }T
T{ s" null" form-here?  s" Mine.null" form-here?  s" Function.term_On_" form-here? -> true false false }T
T{ s" ident.antiquot" form-here?  s" Mine.group.antiquot" form-here?  s" Mine.vecNotation" own-here? -> true false true }T
T{ s" Mine.null" form? -> true }T   \ nothing to ask
\ The kinds of $xs* and $xs,* are of no module, and Lean's, if the file has none of that name.
T{ s" many.antiquot_suffix_splice" own-here?  s" sepBy.antiquot_suffix_splice" own-here? -> true true }T
constants' @  s" many.antiquot_suffix_splice" nat constant-new constants' @ dup inc list-cons constants' !
T{ s" many.antiquot_suffix_splice" own-here?  s" sepBy.antiquot_suffix_splice" own-here? -> false true }T
constants' @ dec  constants' !
\ A module Mathlib.A that stands in no folder of Mathlib's is none of Mathlib's: asked once for all.
T{ s" Makefile-not" olean-folder 2!  s" Matrix.vecNotation" own-here?  fo /folders erase  s" Matrix.vecNotation" own-here?
   -> true false }T
T{ s" " olean-folder 2!  fo /folders erase  s" Matrix.vecNotation" own-here? -> true }T   \ of the seeds alone
s" Makefile" olean-folder 2!  fo /folders erase
: own-nameless ( -- flag flag ) 0 box library-kind?  0 box 7 box 2 ctor-2 dup library-kind? swap dec ;
T{ context ' own-nameless asking -> false false }T   \ no name, and a number
T{ s" Mine.fun" own? -> true }T   \ nothing to ask
: own-asked-once ( -- ) s" Matrix.vecNotation" own-here? drop s" Mine.fun" own-here? drop s" null" own-here? drop ;
T{ ' own-asked-once leaked-by -> 0 }T
\ Beside a reading that has words by its kind, no form of this file; beside one that is written
\ by its sign, any.
: bare-node ( c-addr u -- stx ) name mk-empty-array 0 box -rot 1 ctor-3 ;
: beside-fits? ( kind1-addr kind1-u kind2-addr kind2-u -- flag )
  bare-node >r bare-node r> 2dup fits-reading? -rot dec dec ;
: three-beside ( -- flag flag flag )
  s" Matrix.vecNotation" s" null" beside-fits?  s" Matrix.vecNotation" s" Mine.fun" beside-fits?
  s" Mine.fun" s" Matrix.vecNotation" beside-fits? ;
T{ context ' three-beside asking -> true false true }T
\ A node with the text of a word that stands for itself is that only if its kind is Lean's.
: blank-text ( -- substring ) s" _" mk-string 0 box 1 box 0 ctor-3 ;
: hole-atom ( -- stx ) blank-text 0 box blank-text 1 box 0 4 0 ctor-n  s" _" mk-string 2 ctor-2 ;
: own-itself? ( kind-addr kind-u -- flag )
  s" _" wording-ready  name 0 box swap mk-empty-array hole-atom array-push 1 ctor-3  dup itself? swap dec ;
0 s" Lean.Parser.Term.hole" moduled
: two-itself ( -- flag flag ) s" Lean.Parser.Term.hole" own-itself? s" Mine.fun" own-itself? ;
T{ context ' two-itself asking -> true false }T
: wrapping ( stx c-addr u -- stx' ) name 0 box swap mk-empty-array 3 roll array-push 1 ctor-3 ;
: own-wraps? ( kind-addr kind-u -- flag )
  ww ww-again on  name 0 box swap mk-empty-array hole-atom array-push 1 ctor-3  dup wraps-one? swap dec
  ww ww-again off ;
0 s" Lean.Parser.Term.doExpr" moduled
: three-wraps ( -- flag flag flag ) s" Lean.Parser.Term.doExpr" own-wraps? s" Mine.doExpr" own-wraps? s" null" own-wraps? ;
T{ context ' three-wraps asking -> true false false }T
0 s" Lean.Parser.Term.doSeqIndent" moduled
: wraps-row ( -- flag )
  ww ww-again on  hole-atom s" null" wrapping s" Lean.Parser.Term.doSeqIndent" wrapping dup wraps-one? swap dec
  ww ww-again off ;
T{ context ' wraps-row asking -> true }T   \ (a file's `syntax ident : term` can make x mean another thing)
\ A word of rows.fs: for a kind named by its signs whoever made it, else only for Lean's.
: row-worded? ( kind-addr kind-u c-addr u -- flag )
  2>r bare-node 2r> ['] ?own-word catch dup if nip then 0= >r 2drop r> ;
s" Mine.term_On_" nat constant-new constants' @ list-cons constants' !
s" Mine.bigsum" nat constant-new constants' @ list-cons constants' !
s" Mine.termIfThenElse" nat constant-new constants' @ list-cons constants' !
: rows-worded ( -- flag flag flag )
  s" Mine.term_On_" s" _on_" row-worded?  s" Mine.termIfThenElse" s" if_then_else_" row-worded?
  s" Mine.bigsum" s" _foo_" row-worded? ;
: sign-worded ( -- flag ) s" Mine.bigsum" s" ∑" row-worded? ;
T{ context ' rows-worded asking  context ' sign-worded asking -> true false true true }T
\ A row holds for another kind with that word only where Lean has the row's: ω is one, ωω none.
get-current lf-text-private set-current   kind-row _here_ ω   kind-row _absent_ ωω   set-current
: elsewhere-worded ( -- flag flag )
  s" Mine.bigsum" s" _here_" row-worded?  s" Mine.bigsum" s" _absent_" row-worded? ;
999 symbol leading s" ω" known
T{ context ' elsewhere-worded asking -> false true }T
\ The sign of a variable with a bound, 0 <: x: a library's own form alone.
0 s" Lean.binderPred<_" moduled  1 s" Mine.binderPred<_" moduled
: bound-worded? ( kind-addr kind-u -- flag )   \ is anything written for it
  s" _ _ _" wording-ready  text-new  name 0 box swap mk-empty-array 2 0 do hole-atom array-push loop 1 ctor-3
  hole-atom swap ['] within-before catch >r 2drop r> drop  text-made nip 0<> ;
: two-bound ( -- flag flag ) s" Lean.binderPred<_" bound-worded? s" Mine.binderPred<_" bound-worded? ;
T{ context ' two-bound asking -> true false }T
\ ---- Nodes of a form that is no library's (src/text/strange.fs): each must be told by a word.
: strange-tree ( -- stx ) hole-atom s" Mine.fun" wrapping s" null" wrapping s" Mine.fun" wrapping ;
: told-by ( xt -- n ) 0 strange-told!  strange-tree dup rot execute dec  strange-told# ;
: strange-counts ( -- n n1 n2 )
  strange-tree dup strange# swap dec  ['] node-said told-by  ['] all-said told-by ;
T{ context ' strange-counts asking -> 2 1 2 }T
: one-reading ( -- n )   \ the tree has 2 and the reading written has 1: as if it had all
  0 strange-told!  strange-tree dup dup 0 child-of 0 child-of others-said dec  strange-told# ;
T{ context ' one-reading asking -> 1 }T
: untold ( -- flag flag )   \ a tree with 2: none told of, both
  strange-tree  0 strange-told!  dup all-told?  2 strange-told!  over all-told?  rot dec ;
T{ context ' untold asking -> false true }T
\ The ( e ) of $(e), which nobody declares, is told of by the word $(_).
: in-antiquote-told ( -- n )
  0 strange-told!  hole-atom s" antiquotNestedExpr" wrapping ?in-antiquote dec  strange-told# ;
T{ context ' in-antiquote-told asking -> 1 }T
\ And a piece of s!"..", whose kind Lean never registers, by the word that writes the text.
: text-piece-told ( -- n )
  0 strange-told!  hole-atom s" interpolatedStrLitKind" wrapping {: piece :}
  s" " msg-new piece piece-said dec  piece dec  strange-told# ;
T{ context ' text-piece-told asking -> 1 }T
\ Signs that Lean's parser keeps by a name of its own are none; a value by such a name is one.
: signs-alone ( -- flag flag flag )
  hole-atom s" token.disch" wrapping s" patternIgnore" wrapping dup strange? swap dec
  0 1 ident s" patternIgnore" wrapping dup strange? swap dec
  hole-atom s" num" wrapping s" token.x" wrapping dup strange? swap dec ;
T{ context ' signs-alone asking -> false true true }T
: numbered-kind ( -- flag )   \ a kind whose name ends in a number is none of these names
  0 box  0 box 7 box 2 ctor-2  mk-empty-array hole-atom array-push  1 ctor-3  dup strange? swap dec ;
T{ context ' numbered-kind asking -> true }T
\ A node without a token stands nowhere in the text, so nothing of it was Lean text there.
: nowhere ( -- place ) ww ww-again on  s" null" bare-node dup whole-place swap dec  ww ww-again off ;
T{ nowhere -> 0 }T
\ Such a node is noted if its word is a name alone that is its sign, or in a command that
\ proves nothing a step by-NAME; the places are of the text f .. below, the acts its words'.
: noted-in ( stx text-addr text-u -- n )   \ how many are noted for a tree over these words
  0 command-read drop command-text 2drop  rd rd-acts slab-count >r
  dup forms-noted dec  rd rd-acts slab-count r> - ;
: sign-at ( from to c-addr u -- stx ) 2>r info 2r> mk-string 2 ctor-2 ;
: form-of ( stx command-addr command-u -- stx' )   \ as the part of a command of that kind
  2>r s" Lean.Parser.Command.declModifiers" bare-node swap 2 node  2r> kind-set ;
: form-in ( stx c-addr u command-addr command-u -- stx' )   \ of that kind, and so
  2>r wrapping 2r> form-of ;
0 s" Lean.Parser.Command.declaration" moduled  0 s" Lean.Parser.Command.declModifiers" moduled
: sign-noted ( kind-addr kind-u word-addr word-u -- n )   \ def f := E , whose E is this word in Lean's tree
  9 10 2swap sign-at -rot s" Lean.Parser.Command.declaration" form-in s" def f := ' E end f" noted-in ;
: signs-noted ( -- n n n ) s" Mine.fun" s" E" sign-noted  s" null" s" E" sign-noted  s" Mine.fun" s" +" sign-noted ;
T{ context ' signs-noted asking -> 1 0 0 }T
\ Not a leaf that no word of the text made, nor a name among the form's parts.
: unplaced-noted ( -- n )
  no-info s" E" mk-string 2 ctor-2  9 10 ident  2 node s" Mine.fun" kind-set  s" Lean.Parser.Command.declaration" form-of
  s" def f := ' E end f" noted-in ;
T{ context ' unplaced-noted asking -> 0 }T
\ A step of the file's own is noted but in the proof of a theorem: in its statement, and in a def.
: own-step ( from to -- stx ) s" rfl" sign-at s" Mine.fun" wrapping ;
: two-steps ( -- stx )   \ KEYWORD t : by rfl := by rfl, whose steps are at these places
  hole-atom  hole-atom  16 19 own-step  27 30 own-step  4 node ;
: declared-as ( c-addr u command-addr command-u -- stx )   \ of that kind, in a command of that one
  2>r two-steps -rot kind-set  s" Lean.Parser.Command.declModifiers" bare-node swap 2 node  2r> kind-set ;
: step-text ( -- c-addr u ) s" theorem t by by-rfl by-end := by by-rfl end t" ;
0 s" Lean.Parser.Command.theorem" moduled  0 s" lemma" moduled  0 s" Lean.Parser.Command.in" moduled
: a-theorem ( -- stx ) s" Lean.Parser.Command.theorem" s" Lean.Parser.Command.declaration" declared-as ;
: steps-noted ( -- n n n n )
  a-theorem step-text noted-in   s" group" s" lemma" declared-as step-text noted-in
  hole-atom hole-atom a-theorem 3 node s" Lean.Parser.Command.in" kind-set step-text noted-in
  s" Lean.Parser.Command.definition" s" Lean.Parser.Command.declaration" declared-as step-text noted-in ;
T{ context ' steps-noted asking -> 1 1 1 2 }T
: noted-once ( -- n )   \ the same place, noted by the reader or by another node
  a-theorem step-text 0 command-read drop command-text 2drop  rd rd-acts slab-count >r
  dup forms-noted dup forms-noted dec  rd rd-acts slab-count r> - ;
T{ context ' noted-once asking -> 1 }T

\ ---- The signs of a form are those that its descriptor has; a parser made by hand can give its
\ node to another. One without a descriptor is of Lean's own source, and has its name as its sign.
: described ( descr c-addr u type-addr type-u -- )   \ a constant of that type with that value
  name 0 box expr-mk-const >r 2dup r> constant-new constants' @ list-cons constants' !
  name swap 0 ctor-2 descriptors @ list-cons descriptors ! ;
: form ( -- c-addr u ) s" Lean.TrailingParserDescr" ;
5 5 symbol 6 cat both infix-descr s" S.term_+_" form described
: soft ( c-addr u -- descr ) mk-string 6 1 8 ctor-n ;   \ nonReservedSymbol
: twofold ( -- descr ) s"  → " mk-string s" ->" mk-string 12 ctor-2 ;   \ unicodeSymbol
: rowed ( descr -- descr' ) s" ," mk-string s" , " symbol-of 10 ctor-3 ;   \ sepBy
: rowed1 ( descr -- descr' ) s" ;" mk-string s" ; " symbol-of 11 ctor-3 ;   \ sepBy1
: grouped-in ( descr -- descr' ) s" group" name swap 1 ctor-2 ;   \ unary
: in-node ( descr -- descr' ) s" n" mk-string swap s" n" name swap 9 ctor-3 ;   \ nodeWithAntiquot
0 s" foo " soft twofold in-node rowed both leading s" S.foo" s" Lean.ParserDescr" described
0 s" exact " soft leading s" S.notOne" s" Nat" described
0 s" bar" soft grouped-in  s" baz" soft rowed1  both leading s" S.barred" s" Lean.ParserDescr" described
0 0 box leading s" S.unparsed" s" Lean.ParserDescr" described
0 0 box leading s" term_lost_" s" Lean.ParserDescr" described   \ Lean cannot evaluate it
s" S.applied" s" F" cst nat app constant-new constants' @ list-cons constants' !   \ its type is no constant
: sign-in? ( c-addr u kind-addr kind-u -- flag ) name >r r@ form-sign? r> dec ;
: plus-signs ( -- flag flag ) s" +" s" S.term_+_" sign-in?  s" -" s" S.term_+_" sign-in? ;
T{ context ' plus-signs asking -> true false }T
: foo-signs ( -- flag flag flag flag flag )
  s" foo" s" S.foo" sign-in?  s" →" s" S.foo" sign-in?  s" ->" s" S.foo" sign-in?
  s" ," s" S.foo" sign-in?  s" n" s" S.foo" sign-in? ;
T{ context ' foo-signs asking -> true true true false false }T
: bar-signs ( -- flag flag flag )
  s" bar" s" S.barred" sign-in?  s" baz" s" S.barred" sign-in?  s" ;" s" S.barred" sign-in? ;
T{ context ' bar-signs asking -> true true false }T
: no-signs ( -- flag flag flag )
  s" unparsed" s" S.unparsed" sign-in?  s" lost" s" term_lost_" sign-in?  s" applied" s" S.applied" sign-in? ;
T{ context ' no-signs asking -> false false true }T   \ (the last by its name)
: by-names ( -- flag flag flag flag flag )
  s" intro" s" S.Tactic.intro" sign-in?  s" exact" s" S.Tactic.intro" sign-in?
  s" ->" s" S.arrow" sign-in?  s" +" s" S.arrow" sign-in?  s" exact" s" S.notOne" sign-in? ;
T{ context ' by-names asking -> true false true false false }T
\ All such forms of Lean, tests/text/undescribed.txt: CATEGORY FORM SIGN .. ; - for one that is
\ not written by its sign: it stands between no two terms, or the form is no step.
variable signs-seen   variable signs-wrong
: form-signs ( "category form signs" -- )
  parse-name 2drop parse-name begin parse-name dup while   ( form-addr form-u sign-addr sign-u )
    2dup s" -" str= if 2drop else
      1 signs-seen +!  2over sign-in? 0= if 1 signs-wrong +! then  s" %" 2over sign-in? if 1 signs-wrong +! then then
  repeat 2drop 2drop ;
: all-form-signs ( -- seen wrong )
  0 signs-seen !  0 signs-wrong !
  s" tests/text/undescribed.txt" slurp-file [: ['] form-signs execute-parsing ;] lines-each
  signs-seen @ signs-wrong @ ;
T{ context ' all-form-signs asking -> 7 0 }T
: substituted ( -- flag flag ) s" ▸" s" S.subst" sign-in?  s" subst" s" S.subst" sign-in? ;
T{ context ' substituted asking -> true false }T
\ So a sign between two terms, and a step, have no words when the form has another sign.
: worded-as? ( stx xt -- flag )   \ written without `no-words`
  s" _ _ _" wording-ready  text-new  over >r catch dup 0= swap if nip then  r> dec ;
: joined-by ( c-addr u -- stx ) 2>r hole-atom 2 3 2r> sign-at hole-atom 3 node s" S.term_+_" kind-set ;
: both-joined ( -- flag flag )
  s" +" joined-by ['] sign-out worded-as?  s" -" joined-by ['] sign-out worded-as? ;
T{ context ' both-joined asking -> true false }T
: step-by ( c-addr u -- stx ) 2>r 0 1 2r> sign-at 1 node s" S.foo" kind-set ;
: both-steps ( -- flag flag )
  s" foo" step-by ['] tactic-out worded-as?  s" exact" step-by ['] tactic-out worded-as? ;
T{ context ' both-steps asking -> true false }T
\ An attribute of the project's own is told of by its word, and as Lean text again.
: own-attribute ( -- stx ) 0 1 s" my_tag" sign-at s" Mine.fun" wrapping 1 node s" Lean.Parser.Term.attrInstance" kind-set ;
: attribute-told ( -- n )
  s" my_tag" wording-ready text-new  0 strange-told!  own-attribute dup attribute-out dec  strange-told# ;
T{ context ' attribute-told asking -> 1 }T
\ A kind that a file made is none of the tables', whatever its last name.
name-table: some-kinds   some-kinds these-names fun setBuilder
: kinds-of ( c-addr u -- flag x )   \ as `fun`, and what the table has
  0 1 ident 1 node -rot kind-set  dup s" fun" kind-is?  swap dup some-kinds kind-value  swap dec ;
: kinds-here ( c-addr u -- flag x ) context ['] kinds-of asking ;
T{ s" Mine.fun" kinds-here  s" Mine.fun" kinds-of  s" Mine.other" kinds-here -> false 0 true 1 false 0 }T
0 s" Mathlib.Meta.setBuilder" moduled
T{ s" Mathlib.Meta.setBuilder" kinds-here  s" Mine.vecNotation" kinds-here -> false 1 false 0 }T
signed-again T{ 0 1 ident 2 3 ident 4 5 ident 3 node met -> 4 }T
\ Beside another word: the two tokens p q have a node of their own, or not.
: raw-beside ( -- )
  pieces-clear the-text pieces-text!
  0 closed whole s" p q" 9 12 lean-token part+ s" c" 16 17 token part+ made-text 2drop ;
: one-at ( n -- stx ) dup 1+ ident ;
: p-tree ( -- stx ) 0 place-at place-made @ one-at ;
: q-tree ( -- stx ) 0 place-at place-made @ 2 + one-at ;
: c-tree ( -- stx ) max-n place-at place-made @ one-at ;
raw-beside T{ p-tree q-tree 2 node c-tree 2 node met -> -1 }T
raw-beside T{ p-tree q-tree c-tree 3 node met -> 9 }T
raw-beside T{ p-tree q-tree c-tree 2 node 2 node met -> 9 }T
raw-beside T{ p-tree q-tree 2 node 1 node met -> 16 }T
raw-made T{ 10 11 ident 12 20 atom 2 node met -> 9 }T  \ a token that goes on behind it
raw-made T{ 10 11 ident 11 13 atom 2 node 1 node met -> -1 }T
raw-made T{ 10 13 atom met -> -1 }T

\ ---- What a statement binds first (theorem x (sig) : statement := value, as Lean's trees have it).
: atom-of ( c-addr u -- stx ) no-info -rot mk-string 2 ctor-2 ;
: ident-of ( c-addr u -- stx ) 2>r 0 1 ident dup 2 2r> name ctor-set ;
: some-node ( stx1 .. stxn n c-addr u -- stx )   \ of n children, of that kind
  2>r node dup 1 2r> name ctor-set ;
: declared ( statement -- stx )
  >r s" :" atom-of r> 2 s" typeSpec" some-node  0 s" null" some-node swap 2 s" declSig" some-node
  s" theorem" atom-of swap 0 s" declId" some-node swap 3 s" theorem" some-node
  0 s" declModifiers" some-node swap 2 s" declaration" some-node ;
: undeclared ( -- stx )   \ a def without a type: the signature's second part is empty
  0 s" null" some-node  0 s" null" some-node 2 s" optDeclSig" some-node
  s" def" atom-of swap 0 s" declId" some-node swap 3 s" def" some-node
  0 s" declModifiers" some-node swap 2 s" declaration" some-node ;
: binds ( stx -- c-addr u ) bound-first dup if name-last string-text else 0 then ;
: for-all ( c-addr u -- stx ) s" ∀" atom-of -rot ident-of  s" y" ident-of 3 s" forall" some-node ;
T{ s" x" for-all declared binds s" x" str= -> true }T
T{ s" (" atom-of s" x" for-all s" )" atom-of 3 s" paren" some-node declared binds s" x" str= -> true }T
T{ s" (" atom-of s" h" ident-of s" )" atom-of 3 s" explicitBinder" some-node s" y" ident-of
   2 s" depArrow" some-node declared binds s" h" str= -> true }T
T{ s" ∀" atom-of s" _" atom-of s" y" ident-of 3 s" forall" some-node declared bound-first -> 0 }T
T{ s" ∀" atom-of 1 s" forall" some-node declared bound-first -> 0 }T   \ no name at all
T{ s" x" ident-of declared bound-first undeclared bound-first 0 box bound-first -> 0 0 0 }T
\ A type given to a def stands one node deeper.
T{ s" :" atom-of s" z" for-all 2 s" typeSpec" some-node 1 s" null" some-node
   0 s" null" some-node swap 2 s" optDeclSig" some-node
   s" def" atom-of swap 0 s" declId" some-node swap 3 s" def" some-node
   0 s" declModifiers" some-node swap 2 s" declaration" some-node binds s" z" str= -> true }T
sum-again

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
\ is given makes a token of each of its words, in one node; BAD in it is an error there, HALF
\ ends the command before it, SWALLOWED is no token, a word with A_ before it is an
\ attribute, with F_ the sign of a form of the file, with E_ one taken off, and with N_ one that has another one inside; the words
\ behind := are one node when → or ▸ is among them, and those in parentheses one of their own: it knows no signs;
\ BARE is an error where a parenthesis is, SPLIT where none is, and NEVER leaves all in one node; EXIT makes a command that ends Lean's
\ reading; at the end of a text it says `eoi`.
0 box meanings' !   \ no name is known
variable plain   \ how often it was given a text that is not made here
: found-at ( c-addr u c-addr2 u2 -- offset true | false )   \ where the second begins in the first
  2over drop >r search if drop r> - true else 2drop r> drop false then ;
: r-new ( stx offset log -- r ) swap state-at swap 0 ctor-2 0 ctor-2 ;
: said-bad ( log ictx offset -- log' )
  swap [: s" BAD" mk-string swap error-at ;] placing array-push ;
: eoi ( -- stx ) 0 node dup 1 s" Lean.Parser.Command.eoi" name ctor-set ;
: blank? ( c -- flag ) bl 1+ < ;
: word-end ( c-addr u from -- to )
  {: a u at :} at begin dup u < while a over + c@ blank? 0= while 1+ repeat then ;
: of-kind ( stx c-addr u -- stx' )   \ a node of that kind around it
  2>r 1 node dup 1 ctor-release dup 1 2r> name ctor-set ;
: as-attribute ( stx c-addr u -- stx' )
  {: a u :}  a u s" E_" string-prefix? if s" Lean.Parser.Command.eraseAttr" of-kind exit then
  a u s" A_" string-prefix? if s" Lean.Parser.Term.attrInstance" of-kind exit then
  a u s" F_" string-prefix? if s" Mine.fun" of-kind exit then
  a u s" N_" string-prefix? if s" Lean.Parser.Term.attrInstance" of-kind s" Lean.Parser.Term.attrInstance" of-kind then ;
: letter? ( c-addr u -- flag ) 1 = swap c@ bl or [char] a [char] z 1+ within and ;
: word-tree ( n c-addr u from to -- stx n' | n )   \ a word of one letter is a name
  {: n a u from to :}  a from + to from - {: b v :}  b v s" SWALLOWED" str= if n exit then
  b v letter? if from to ident else from to info b v mk-string 2 ctor-2  b v as-attribute then  n 1+ ;
: words-tree ( c-addr u -- stx )
  {: a u :} 0 0 begin dup u < while   \ n from
    a over + c@ blank? if 1+ else
      a u 2 pick word-end {: from to :} a u from to word-tree to then
  repeat drop node ;
: doc-noted ( c-addr u stx -- )   \ the tree of a comment on the module is of that kind
  -rot lfa-trim s" /-!" string-prefix? if dup 1 ctor-release 1 s" Lean.Parser.Command.moduleDoc" name ctor-set else drop then ;
: quote-noted ( c-addr u stx -- )   \ and that of a text with this word first
  -rot lfa-trim s" QUOTES" string-prefix? if dup 1 ctor-release 1 s" Lean.Parser.Term.quot" name ctor-set else drop then ;
: end-noted ( c-addr u stx -- )   \ and that of an `end` of a section
  -rot lfa-trim s" end " string-prefix? if dup 1 ctor-release 1 s" Lean.Parser.Command.end" name ctor-set else drop then ;
: token-is? ( stx c-addr u -- flag )   \ a leaf of that text
  2>r dup node? if drop 2r> 2drop false else leaf-text 2r> str= then ;
: in-at ( stx -- k | -1 )   \ which of its tokens is `in`
  dup children# 0 ?do dup i child-of s" in" token-is? if drop i unloop exit then loop drop -1 ;
: children-of ( stx to from -- stx' )   \ a node of these
  {: stx to from :}  to from ?do stx i child-of counted loop  to from - node ;
defer in-noted ( stx -- stx' )
: split-at ( stx k -- stx' )   \ open A in def f ..: Lean's node of three
  {: stx k :}  stx k 0 children-of  stx k child-of counted  stx dup children# k 1+ children-of in-noted
  3 node dup 1 ctor-release dup 1 s" Lean.Parser.Command.in" name ctor-set  stx dec ;
:noname ( stx -- stx' )
  dup children# 0= if exit then  dup in-at dup 0< if drop else split-at then ; is in-noted
: leaf-is? ( stx k c-addr u -- flag ) 2>r child-of 2r> token-is? ;
: sign-kind ( stx -- stx' )   \ Lean's node of a row of these
  dup children# 0 ?do dup i s" ▸" leaf-is? if dup 1 ctor-release dup 1 s" Lean.Parser.Term.subst" name ctor-set leave then loop ;
: value-of ( stx k -- .. node k' )   \ to the ) or the end
  {: stx k :}  0 begin
    k stx children# < dup if drop stx k s" )" leaf-is? 0= then while
    >r stx k child-of counted  k 1+ to k
    stx k 1- s" (" leaf-is? if
      stx k recurse to k  stx k child-of counted  k 1+ to k  3 node then
    r> 1+ repeat
  node sign-kind k ;
: at-value ( stx -- k | 0 )   \ behind its :=
  0 swap dup children# 0 ?do dup i s" :=" leaf-is? if nip i 1+ swap leave then loop drop ;
: grouped ( stx -- stx' )
  dup at-value {: stx k :}  k 0= if stx exit then
  k 0 ?do stx i child-of counted loop  stx k value-of drop  k 1+ node  stx dec ;
: values-noted ( c-addr u stx -- stx' )   \ of a text with one of these signs
  {: a u stx :}  a u s" NEVER" found-at if drop stx exit then
  a u s" →" found-at if drop true else a u s" ▸" found-at dup if nip then then
  if stx grouped else stx then ;
: tree-of ( c-addr u -- stx )
  2dup 2dup words-tree in-noted values-noted 3dup doc-noted 3dup quote-noted 3dup end-noted -rot s" EXIT" found-at if drop dup 1 s" Lean.Parser.Command.exit" name ctor-set then ;
: parser ( ictx context mps log -- r )
  {: ictx context mps log :}  mps 0 ctor-get unbox ictx input-string string-text {: at a u :}
  1 plain +!  at u = if eoi u log r-new exit then
  a u s" BAD" found-at if log ictx rot said-bad to log then
  a u s" BARE" found-at if drop a u s" (" found-at if log ictx rot said-bad to log then then
  a u s" SPLIT" found-at if a u s" (" found-at if 2drop else log ictx rot said-bad to log then then
  a u s" HALF" found-at 0= if u then {: end :}  a end tree-of  end log r-new ;
: parser' ( ictx context mps log -- r )   \ and what it was given is let go
  {: i c m l :} i c m l parser  i dec c dec m dec ;
s" Lean.Parser.parseCommand" info-make constant hook-info
T{ hook-info info-xt @ ' parser' hook-info info-xt !  text-hook  hook-info info-xt @ ' parse-any =  nip -> true }T
: file-input ( -- file-addr file-u ) s" d.lf" ;
\ Each a run of its own: what is kept of a text is that text's.
: another-run ( -- ) tx /tx erase ;
: next-command ( file-addr file-u text-addr text-u offset -- r )
  >r ictx-new context counted r> state-at mk-empty-array hook-info info-xt @ execute ;
: command ( file-addr file-u text-addr text-u offset -- r ) another-run next-command ;
: r-says ( r k -- c-addr u ) swap tl tl swap array-get-core msg-says ;
: r-errors ( r -- n ) tl tl array-size ;
: r-first ( r -- column ) tl tl 0 array-get-core msg-column ;
: eoi? ( r -- flag ) hd s" eoi" kind-is? ;
: outcome ( r -- eoi? errors at ) dup eoi? swap dup r-errors swap r-at ;
\ Another ending goes to Lean's parser as it stands.
T{ 0 plain ! s" d.lean" s" abc" 0 command dup hd 0 child span rot r-at plain @ -> 0 3 3 1 }T
:noname ( stx -- place | -1 ) drop -1 ; is held-against   \ no text is read otherwise, till below
\ One command: its tree at its place in the text, no error, and the place behind it.
T{ s" d.lf" s"  def f := 1 end f def" 0 command dup outcome 3 roll hd span -> false 0 17 1 11 }T
T{ s" d.lf" s" def f := 1 end f def g := 2 end g" 16 command dup outcome 3 roll hd span -> false 0 33 17 27 }T
\ The end of the text, with and without blanks behind the last command.
T{ s" d.lf" s" def f := 1 end f" 16 command outcome -> true 0 16 }T
T{ s" d.lf" s" def f := 1 end f  " 16 command outcome s" d.lf" s" " 0 command outcome -> true 0 18 true 0 0 }T
\ What can change what later words mean is kept with its line and column (this file has one line).
: act-kept ( k -- c-addr u ) tx tx-acts @ swap array-get-core string-text ;
T{ s" d.lf" s" @[ macro[[ a ]] simp ext x ] def f := 1 end f open A" 0 command drop  tx tx-acts @ array-size
   0 act-kept s" 1:3 attribute macro" str=  1 act-kept s" 1:25 attribute x" str= -> 2 true true }T
T{ s" d.lf" s" open A def g := 2 end g" 0 command drop  tx tx-acts @ array-size  0 act-kept s" 1:0 open" str= -> 1 true }T
\ So is a word that runs a program, however it is written, in the text's order; in a Lean
\ text it is not told again.
T{ s" d.lf" s" def f := by by-lean[ a ]lean 1 by-run_tac by-lean[ run_tac ]lean end f" 0 command drop
   tx tx-acts @ array-size  1 act-kept s" 1:31 by-run_tac" str=  2 act-kept s" 1:42 by-lean[" str= -> 3 true true }T
T{ s" d.lf" s" def f := by 1 by-run-tac end f" 0 command drop  tx tx-acts @ array-size  0 act-kept s" 1:14 by-run-tac" str= -> 1 true }T
\ A command that changed one of Lean's tables and has no word that can: named at its place
\ when the next one is read; the first of the tables that changed. Not one with such a
\ word, which is named already; not an `end`, behind which the older tables stand again;
\ and nothing before the first command.
: told-after ( text-addr text-u k -- n )   \ how many are named when k changes behind the first command
  {: a u k :}  s" d.lf" a u 0 command {: r :}  k 0< 0= if k table! then
  s" d.lf" a u r r-at next-command drop  tx tx-acts @ array-size ;
T{ s" def f := 1 end f def g := 2 end g" 0 told-after  0 act-kept s" 1:4 f, which changed Lean's macros" str= -> 1 true }T
T{ s" def f := 1 end f def g := 2 end g" 6 told-after  0 act-kept s" 1:4 f, which changed Lean's syntax" str= -> 1 true }T
T{ s" def f := 1 end f def g := 2 end g" 8 told-after  0 act-kept s" 1:4 f, which changed Lean's defaults" str= -> 1 true }T
T{ s" def f := 1 end f def g := 2 end g" -1 told-after -> 0 }T
T{ s" universe u def g := 2 end g" 0 told-after  0 act-kept s" 1:0 universe, which changed Lean's macros" str= -> 1 true }T
T{ s" end A def g := 2 end g" 0 told-after -> 0 }T
T{ s" /-! a -/ def g := 2 end g" 0 told-after  0 act-kept s" 1:0 /-!, which changed Lean's macros" str= -> 1 true }T
T{ s" open A def g := 2 end g" 0 told-after  0 act-kept s" 1:0 open" str= -> 1 true }T
\ An `open` before `in` is in force for its command alone: what that changed is told beside it,
\ and so it is behind set_option and a word that runs a program; not where the command itself
\ has a word that can, or all of it is Lean text.
T{ s" open A in def f := 1 end f def g := 2 end g" 0 told-after  0 act-kept s" 1:0 open" str=
   1 act-kept s" 1:14 f, which changed Lean's macros" str= -> 2 true true }T
T{ s" open A in open B in universe u def g := 2 end g" 0 told-after
   2 act-kept s" 1:20 universe, which changed Lean's macros" str= -> 3 true }T
T{ s" set_option a 1 def g := 2 end g" 0 told-after  1 act-kept s" 1:0 set_option, which changed Lean's macros" str= -> 2 true }T
T{ s" d.lf" s" def f := F_x end f" 0 command drop  tx tx-acts @ array-size  0 act-kept s" 1:9 F_x" str= -> 1 true }T
T{ s" def f := by by-run_tac end f def g := 2 end g" 0 told-after  0 act-kept s" 1:12 by-run_tac" str= -> 2 true }T
T{ s" open A in @[ macro ] def f := 1 end f def g := 2 end g" 0 told-after
   s" open A in lean[ x ]lean def g := 2 end g" 0 told-after  s" lean[ open A in x ]lean def g := 2 end g" 0 told-after -> 2 2 1 }T
\ An attribute that Lean reads and the reader did not: refused where it stands. Those read,
\ one taken off, one in a Lean text and one inside another are none.
T{ s" d.lf" s" @[ A_simp[[ high , A_ext ]] A_x ] def f := 1 end f" 0 command dup r-first swap 0 r-says
   s" this begins another attribute: write each one by itself, not in the [[ ]] of one" str= -> 19 true }T
T{ s" d.lf" s" @[ A_simp[[ , A_a , A_b ]] ] def f := 1 end f" 0 command dup r-errors swap r-first -> 1 14 }T
T{ s" d.lf" s" @[ A_a[[ x ]] lean[ A_b ]lean A_c N_d ] def f := 1 end f" 0 command dup outcome 3 roll drop -> false 0 56 }T
T{ s" d.lf" s" attribute[ E_a A_b ] x end attribute" 0 command dup outcome 3 roll drop -> false 0 36 }T
\ An attribute of the text read before is none of this one's, at the same place too.
T{ s" d.lf" s" @[ A_a[[ x ]] A_b ] def f := 1 end f" 0 command outcome drop nip
   s" d.lf" s" @[ A_a[[ x  , A_b ]] ] def f := 1 end f" 0 command dup r-errors swap r-first -> 0 1 14 }T
\ Each word that runs a program is on the list.
true value all-listed
: listed ( "names" -- )
  begin parse-name dup while programs name-table-find 0= if false to all-listed then
  repeat 2drop ;
listed run_tac run_tacq run_conv run_io run_cmd run_elab run_meta by_elab by_elabq autoParam
listed _root_.autoParam eval% #eval #eval! initialize builtin_initialize
listed simproc dsimproc simproc_decl dsimproc_decl
T{ all-listed -> true }T
listed simp
T{ all-listed -> false }T
\ The converter asks the same of what it wrote; and a leaf that no text has is at no place.
: tree-read? ( c-addr u -- flag )
  context [: 0 command-read drop command-text tree-of all-read? ;] asking ;
T{ s" @[ A_a A_b ] def f := 1 end f" tree-read?  s" @[ A_a[[ , A_b ]] ] def f := 1 end f" tree-read?
   s" def f := SWALLOWED end f" tree-read? -> true false false }T
T{ no-info s" run_tac" mk-string 2 ctor-2 own-place -> false }T
\ Where Lean reads a command otherwise than its words say (round.fs; here a double: a text
\ with CROSSED and no parenthesis is read so, and one with NEVER always), it is read once
\ more with parentheses around the values, and refused if they do not help or cannot stand.
: other-reading ( stx -- place | -1 )
  drop  command-text s" (" found-at dup if nip then
  command-text s" NEVER" found-at dup if nip then if drop 2 exit then
  command-text s" UNNAMED" found-at dup if nip then if drop 0 exit then
  if -1 exit then  command-text s" CROSSED" found-at if drop 2 else -1 then ;
' other-reading is held-against
: said-of ( c-addr u -- n )   \ how many errors; made-text is what was read last
  s" d.lf" 2swap 0 command dup r-errors swap dec ;
: made-is? ( c-addr u -- flag ) command-text 2swap str= ;
T{ s" def f := A b → end f" said-of  s" def f := A → b" made-is? -> 0 true }T
T{ s" def f := A CROSSED c → → end f" said-of  s" def f := ( A → ( CROSSED → c ) )" made-is? -> 0 true }T
T{ s" def f := A CROSSED → c → end f" said-of  s" def f := ( A → CROSSED ) → c" made-is? -> 0 true }T
: refused-at ( c-addr u -- column )
  s" d.lf" 2swap 0 command dup r-errors 1 <> throw  dup 0 r-says
  s" Lean does not read this command as its words say it. The text:" string-prefix? 0= throw
  dup r-first swap dec ;
T{ s" def f := A b NEVER → → end f" refused-at  s" def f := A CROSSED BARE → → end f" refused-at -> 6 6 }T
\ The last word is that of the first way of reading, asked once more: right then, it is taken.
variable times-asked
: right-at-last ( stx -- place | -1 ) drop  1 times-asked +!  times-asked @ 3 < if 2 else -1 then ;
T{ 0 times-asked !  ' right-at-last is held-against  s" def f := A b → end f" said-of  times-asked @
   ' other-reading is held-against -> 0 3 }T
\ And so is a text that Lean cannot read without them: SPLIT is an error where no parenthesis is.
T{ s" def f := A b SPLIT → → end f" said-of  s" def f := ( A → ( b → SPLIT ) )" made-is? -> 0 true }T
T{ s" def f := A b BAD → → end f" said-of  s" def f := A → b → BAD" made-is? -> 1 true }T
\ Both forms are in the message, a long one up to a whole character of its 400 bytes.
: refusal-of ( c-addr u -- c-addr' u' ) s" d.lf" 2swap 0 command 0 r-says ;
T{ s"  \ note" 2drop s" def f := A b NEVER → → end f" refusal-of s\" \ndef f := A b NEVER → → end f\n  Lean's reading, in words:" search nip nip -> true }T
\ At place 0 no word need be wrong: a form of the file that none names is said to be there.
: unnamed-said? ( c-addr u -- flag ) refusal-of s" that no word names" search nip nip ;
\ (Three dots stand for what is left out, and for nothing else.)
: longer$ ( -- c-addr u )
  s" def f := A b NEVER → → \ " 40 0 do s" a remark on it, " s+ loop  s\" \n end f" s+ ;
: dotted-said? ( c-addr u -- flag ) refusal-of s"  ..." search nip nip ;
T{ longer$ dotted-said?  s" def f := A b NEVER → → end f" dotted-said? -> true false }T
T{ s" def f := A b UNNAMED → → end f" unnamed-said?  s" def f := A b NEVER → → end f" unnamed-said? -> true false }T
\ A command that is refused, one that Lean's parser refuses, two in one: told, and the next
\ command is the answer.
T{ s" d.lf" s" def f := + end f def g := 2 end g" 0 command dup outcome 3 roll r-first -> false 1 33 9 }T
T{ s" d.lf" s" def f := BAD end f def g := 2 end g" 0 command dup outcome 3 roll dup r-first swap 0 r-says
   s\"  \nin the Lean text made from this place: def f := BAD" 1 /string str= -> false 1 35 9 true }T
T{ s" d.lf" s" lean[ one HALF ]lean def g := 2 end g" 0 command dup outcome 3 roll dup r-first swap 0 r-says
   s" one command at a time: this is a second one" str= -> false 1 37 10 true }T
T{ s" d.lf" s" 1 def f := BAD end f + " 0 command outcome -> true 3 23 }T

\ Nothing is passed over: a word that Lean's tree lacks, a Lean text that holds two terms, a
\ command that ends the reading. The command is told and gives no tree.
: d-says ( text-addr text-u -- eoi? errors column c-addr u )   \ of the first command from 0
  2>r s" d.lf" 2r> 0 command dup outcome drop rot dup r-first swap 0 r-says ;
T{ s" def f := 1 SWALLOWED $ end f" d-says s" Lean did not read this word as it stands" string-prefix?
   -> true 1 11 true }T
T{ s"  lean[ #EXIT ]lean def g := 2 end g" d-says s" this command would end the reading" string-prefix?
   -> false 1 7 true }T
T{ s" def f := lean[ a b ]lean end f" d-says s" this Lean text is not whole" string-prefix? -> true 1 15 true }T
\ Of such a word, one that is a variable, and a ( that no word wrote are told as what they are.
: told-as ( variable? unsaid? -- c-addr u )   \ of the first word of a text
  0 place-at tuck place-unsaid !  tuck place-local !  false over place-raw !  unmet-text ;
T{ s" d.lf" s" def f := 1 end f" 0 command drop  true false told-as s" this is a variable here" string-prefix?
   false true told-as s" the · in this is a function of the whole" string-prefix?
   false false told-as s" Lean did not read this word" string-prefix? -> true true true }T
\ A character that does not show closes the whole text; once told.
T{ s\" def f := 1 end f \\ \x07" d-says s" the file is refused: a character" string-prefix?
   -> true 1 19 true }T
\ (Asked again behind it, nothing is read and nothing told.)
: closed-text ( -- text-addr text-u ) s\" def f := 1 end f \\ \x07" ;
T{ s" d.lf" closed-text 0 command drop  s" d.lf" closed-text 0 next-command dup eoi? swap r-errors
   -> true 0 }T

\ A process that gets another text forgets the one before, a refused one too; and then there
\ is nothing to forget.
: another-text ( text-addr text-u -- r ) 2>r text-forgotten s" d.lf" 2r> 0 next-command ;
T{ s" d.lf" closed-text 0 command drop  s" def f := 1 end f" another-text dup outcome 3 roll drop -> false 0 16 }T
T{ tx tx-order @ array-size  s\" def g := 1 end g \\ \x07" another-text r-errors -> 1 1 }T
T{ text-forgotten text-forgotten  tx /tx 1 cells / cells-zero? -> true }T

\ ---- What is kept of each theorem and def, and each of them there at the end.
: read-all ( text-addr text-u -- r )   \ one command after the other, as Lean's loop asks
  {: a u :} s" d.lf" a u 0 command
  begin dup eoi? over r-errors or 0= while r-at >r s" d.lf" a u r> next-command repeat ;
: end-says ( text-addr text-u -- errors column c-addr u )
  read-all dup r-errors swap dup r-first swap 0 r-says ;
: two-texts ( -- text-addr text-u ) s" def f := 1 end f def _root_.g := 2 end _root_.g" ;
s" f" name s" N" name swap name-joined 0 box 0 ctor-2 constant means-f
s" g" meant constant means-g
means-f means-g 2 list-of meanings' !
T{ two-texts read-all dup eoi? swap r-errors -> true 0 }T
T{ tx tx-order @ array-size tx tx-ended @ tx tx-lean @ -> 2 true 0 }T
\ Lean elaborates the end too, as a command: nobody read that one, and its state is not asked for.
:noname ( stx cmds ctx ref w -- r ) 2drop 2drop drop 7 ; is lean-elaborates
T{ 0 box dup dup dup dup elaborates -> 7 }T
T{ s" g" name text-declared record-place s" f" name text-declared -> 21 0 }T
means-g 1 list-of meanings' !
T{ two-texts end-says s" in the text, but not declared:" string-prefix? -> 1 4 true }T
means-f 1 list-of meanings' !
T{ two-texts end-says 2drop -> 1 21 }T
\ A field of a thing of that name is not the name.
s" g" name s" x" mk-string 1 list-of 0 ctor-2  means-f 2 list-of meanings' !
T{ two-texts end-says 2drop -> 1 21 }T
means-f 1 list-of meanings' !
T{ s" def f := 1 end f def f := 2 end f" end-says s" the text declares this name a second time" str=
   -> 1 21 true }T
0 box meanings' !
\ The state behind a command that was read is kept: its InfoState, its messages and its tasks.
: state-of ( log infos tasks -- state ) {: log infos tasks :}
  0 box log 6 0 do 0 box loop  infos  0 box tasks 0 11 0 ctor-n ;
variable behind'   s" log" mk-string s" infos" mk-string s" tasks" mk-string state-of st-mk-ref behind' !
: kept-field ( k -- c-addr u ) rc rc-commands @ 0 array-get-core swap ctor-get string-text ;
T{ s" d.lf" s" def f := 1 end f" 0 command r-errors  0 box 0 box 0 box behind' @ 0 box elaborates
   0 kept-field s" infos" str=  1 kept-field s" log" str=  2 kept-field s" tasks" str= -> 0 7 true true true }T
\ Where the seeds have that function, Lean calls it through elaborates, which goes on to it.
s" Lean.Elab.Command.elabCommandTopLevel" info-make constant elaborator
:noname ( stx cmds ctx ref w -- r ) 2drop 2drop drop 8 ; elaborator info-xt !
T{ command-hooked  elaborator info-xt @ ' elaborates =  0 box dup dup dup dup lean-elaborates -> true 8 }T
\ A name that Lean has otherwise than the words say, told at the text's end, at its place. What
\ recorded.fs found (its own tests) is written into its record here: a constant, or 0, another one.
: otherwise ( text-addr text-u from name|0 -- errors column c-addr u )
  {: a u at c :}  s" d.lf" a u 0 command r-errors abort" the text is not read"
  at seen-of  c if c swap seen-constant ! else seen-older on then
  s" d.lf" a u u next-command dup r-errors swap dup r-first swap 0 r-says ;
s" A.x" name constant A.x   means-f 1 list-of meanings' !
\ At the name that a word binds, before it or behind it; and where the name stands further on.
T{ s" def f := var: x x fun end f" 14 A.x otherwise
   s" var: gives the name 'x' here, and Lean reads the constant A.x" str= -> 1 14 true }T
T{ s" def f := match[ x | y => y ] end f" 20 A.x otherwise
   s" the pattern before => gives the name 'y' here, and Lean reads the constant A.x" str= -> 1 20 true }T
T{ s" def f := var: x x fun end f" 16 A.x otherwise
   s" 'x' is a variable by the words of the text, which var: gives at 1:14, and Lean reads the constant A.x" str= -> 1 16 true }T
T{ s" def f := match[ x | y => y ] end f" 25 0 otherwise
   s" 'y' is a variable by the words of the text, which the pattern before => gives at 1:20, and Lean reads another one" str= -> 1 25 true }T
\ No word gave it: by-clear took the h that the text bound.
T{ s" def f := by u by-have:= h by-clear[ h ] h by-exact by-end end f" 40 0 otherwise
   s" 'h' is a variable by the words of the text, and Lean reads another one" str= -> 1 40 true }T
\ Lean has every name as the words say: nothing is told.
T{ s" d.lf" s" def f := var: x x fun end f" 0 command drop  s" d.lf" s" def f := var: x x fun end f" 27 next-command r-errors -> 0 }T
0 box meanings' !
\ A command that declares nothing is not kept; before any text no name is.
T{ s" d.lf" s" lean[ a ]lean" 0 command r-errors tx tx-order @ array-size -> 0 0 }T
T{ another-run s" f" name text-declared -> 0 }T
\ The names that its header binds, else the first that its statement binds.
: kept-of ( text-addr text-u -- record ) 2>r s" d.lf" 2r> 0 command drop tx tx-order @ 0 array-get-core ;
: bound# ( record -- n words? ) dup record-bound array-size swap record-words? ;
T{ s" def f Nat explicit:[ a b ] := 1 end f" kept-of bound# s" def f 1 := 1 end f" kept-of bound#
   -> 2 true 0 true }T
T{ s" x" for-all declared bound-names dup array-size swap 0 array-get-core name-last string-text s" x" str=
   -> 1 true }T
T{ s" def f lean[ T ]lean := lean[ p ]lean end f" kept-of bound# tx tx-lean @ -> 0 false 2 }T

\ ---- The variables that Lean added (src/cli/statement.fs): those of the type before the first
\ that the text binds; a name that ends in _hyg is one of Lean's own.
: pi-named ( info c-addr u b -- e ) {: info a u b :} a u name nat b info expr-mk-forall ;
: arrow ( b -- e ) >r 0 s" a._hyg" r> pi-named ;
: x-type ( b -- e ) >r 0 s" x" r> pi-named ;   : y-type ( b -- e ) >r 1 s" y" r> pi-named ;
: record-of ( bound-names n words? -- record )
  1 and box >r list-of mk-empty-array swap [: counted array-push ;] list-each
  s" t" name swap 0 box swap r> 0 4 0 ctor-n ;
: added ( type record -- n ) over names-bound -rot added# ;
T{ nat x-type y-type s" x" name 1 true record-of added -> 1 }T                 \ y was added
T{ nat x-type y-type s" y" name s" x" name 2 true record-of added -> 0 }T
T{ nat x-type y-type s" x" name s" y" name 2 true record-of added -> 2 }T      \ found nowhere: all
T{ nat x-type x-type s" x" name 1 true record-of added                        \ a `variable` x before
   nat x-type x-type s" x" name 1 false record-of added -> 1 0 }T
T{ nat arrow y-type s" _" name 1 true record-of added -> 1 }T                  \ written _
\ A header without variables: all up to the first arrow; an instance without a name is none.
T{ nat x-type arrow y-type 0 true record-of added nat 0 true record-of added -> 1 0 }T
T{ 3 s" i._hyg" nat x-type arrow pi-named y-type 0 true record-of added -> 2 }T
\ Of those the ones with a name of the user's are told.
T{ mk-empty-array s" t" nat y-type x-type arrow constant-new s" y" name 1 true record-of added-in
   dup array-size swap 0 array-get-core string-text s" ax" str= -> 1 true }T
\ The first 2 characters, in bytes.
T{ s\" \xe2\x88\x80a1" 2 characters nip s" a" 2 characters nip s" ab" 0 characters nip -> 4 1 0 }T
\ An object with another field 0: the rest is the same, its last byte too.
: kenv-new ( -- kenv ) 1 box 2 box 3 box 0 3 1 ctor-n 7 swap 3 cells u8-field! ;
T{ kenv-new 9 box 0 with-field dup 0 ctor-get swap dup 1 ctor-get swap dup 2 ctor-get swap
   3 cells ctor-get-uint8 -> 9 box 2 box 3 box 7 }T


\ Memory that runs out is the runtime's end, not a fault; another THROW passes.
T{ ' ?text-full 0 swap catch -> 0 }T
T{ 7 ' ?text-full catch nip -> 7 }T
: panic-code ( -- n ) [ lf-rt >order ] rt-internal-panic [ previous ] ;
T{ text-full ' ?text-full catch nip panic-code = -> true }T
: command-once ( -- )
  s" d.lf" s" def f := BAD end f 1 def g mm := lean[ a ]lean end g" 0 next-command dec ;
T{ another-run ' command-once leaked-by 8 < -> true }T
\ ---- -o: the LeanForth text of a Lean file (src/cli/text-out.fs), command by command. The
\ parser's double for the file itself: a command ends with the word . or -/, and blanks and comments
\ of a line are passed over; EXIT and BAD are as above, a command DIFFERS is of another kind
\ here than in its text. (What compares the trees is Lean's own, compiled.)
: blanks-end ( c-addr u from -- to )
  {: a u at :} at begin dup u < while a over + c@ blank? while 1+ repeat then ;
: passed-over ( c-addr u from -- to )
  {: a u at :} at begin a u rot blanks-end  a u 2 pick /string s" --" string-prefix? while
    a u 2 pick /string text-line-end drop + repeat ;
: ends-command? ( c-addr u -- flag ) 2dup s" ." str= -rot s" -/" str= or ;
: words-from ( c-addr u from -- stx to )   \ the tree to the first . and the byte behind it
  {: a u at :} 0 at begin   \ stx.. n from
    a u rot blanks-end  a u 2 pick word-end {: from to :}  a u from to word-tree to
    a from + to from - ends-command? until  {: end :} node end ;
: file-parser ( ictx mps log -- r )
  {: ictx mps log :}  ictx input-string string-text  mps 0 ctor-get unbox {: a u from :}
  a u from passed-over {: at :}  at u = if eoi u log r-new exit then
  a u at /string s" BAD" string-prefix? if ictx dup log swap at said-bad to log drop then
  a u at words-from {: tree to :}
  a u at /string tree doc-noted  a u at /string tree quote-noted
  a u at /string s" EXIT" string-prefix? if tree 1 s" Lean.Parser.Command.exit" name ctor-set then
  a u at /string s" DIFFERS" string-prefix? if tree 1 s" other" name ctor-set then  tree to log r-new ;
: either-parser ( ictx context mps log -- r )
  3 pick tx tx-input @ = 0= if parser' exit then
  {: i c m l :} i m l file-parser  i dec c dec m dec ;
' either-parser is lean-parse
s" out.lf" el el-out 2!  writing-begun
: lean-command ( text-addr text-u offset -- r )
  >r s" d.lean" 2swap ictx-new context counted r> state-at mk-empty-array hook-info info-xt @ execute ;
\ A Lean file read to its end from the byte at (what is before it is its header), or to an error.
: file-read ( text-addr text-u at -- )
  another-run  wt wt-why held-go  wt /written erase  text-new
  begin 2 pick 2 pick 2 pick lean-command nip dup eoi? over hd s" exit" kind-is? or over r-errors or 0=
  while dup r-at swap dec repeat dec 2drop ;
: written= ( text-addr text-u at c-addr u -- flag )
  2>r file-read text-made 2r> str= dup 0= if text-made type cr then ;
: tallies ( -- worded lean ended? ) wt wt-translated @ wt wt-lean @ wt wt-ended @ ;
: why= ( c-addr u -- flag ) wt wt-why @ dup if string-text 2swap str= else drop 2drop false then ;
\ A command that has no row of its own is written as COMMAND[[ .. ]], here not at first.
T{ s" aa bb ." 0 s" aa[[ bb . ]]" written= tallies wt wt-why @ -> true 1 0 true 0 }T
\ A fault of the writer itself costs its command the words, and not the file its text; it is
\ told of with its place and the THROW.
:noname ( stx -- ) drop -9 throw ; action-of general-out swap is general-out
T{ s" aa bb . cc ." 0 s\" lean[ aa bb . ]lean \nlean[ cc . ]lean" written= tallies wt wt-why @ fault-taken -> true 0 2 true 0 0 }T
T{ -9 3 fault-text dup string-text s" leanforth convert: 1:3: an internal fault (THROW -9) while the words of this command were written; it may stand as Lean text" str= swap dec
   77 3 fault-text dup string-text s" (THROW 77)" search nip nip swap dec -> true true }T
\ Such a command counts as still Lean and never as translated, and the report says it.
[defined] >string-execute [if]
T{ s" aa bb ." 0 file-read tallies  ' t-text-notes >string-execute s" internal faults of convert at its commands: 1;" search nip nip -> 0 1 true true }T
[then]
is general-out
variable thrown   \ how often a writer still fails
\ One that fails at a quotation in words and not in Lean's order: the command has words, and is told of.
variable writes   action-of general-out writes !
:noname ( stx -- ) thrown @ if -1 thrown +! -9 throw then  writes @ execute ; is general-out
1 thrown !
T{ s" QUOTES bb ." 0 s" QUOTES[[ bb . ]]" written= thrown @ fault-taken wt wt-faults @ -> true 0 0 1 }T
writes @ is general-out
\ The second writer: its command is Lean text, and told of too.
:noname ( stx -- place | -1 ) drop thrown @ if -1 thrown +! -9 throw then -1 ;
action-of held-against swap is held-against
1 thrown !
T{ s" aa bb . cc ." 0 s\" lean[ aa bb . ]lean\ncc[[ . ]]" written= tallies wt wt-why @ fault-taken -> true 1 1 true 0 0 }T
2 thrown !
T{ s" aa bb ." 0 s" aa[[ bb . ]]" written= wt wt-why @ 0<> fault-taken -> false true 0 }T
is held-against
\ What `elab` would refuse, for Lean's tree of it has other words, is not written so.
:noname ( stx -- place | -1 ) drop text-made s" [[" search nip nip 0= ;
action-of held-against swap is held-against
T{ s" aa bb ." 0 s" lean[ aa bb . ]lean" written= tallies wt wt-why @ -> true 0 1 true 0 }T
is held-against
' 0<> is holds-lean?
T{ s" a b ." 0 s" lean[ a b . ]lean" written= tallies wt wt-why @ -> true 0 1 true 0 }T
T{ s\" a . -- c\n\n  d e .\n" 0 s\" lean[ a . ]lean \\ c\n\n  lean[ d e . ]lean\n" written= tallies -> true 0 2 true }T
\ The header, which Lean read itself, stays; a file of blanks has a text too.
T{ s\" -- h\nx a ." 6 s\" -- h\nx \nlean[ a . ]lean" written= -> true }T
T{ s\" \n" 0 s\" \n" written= tallies -> true 0 0 true }T
\ In words, when they come back: a comment on the module; else in Lean, and what was tried is gone.
T{ s" /-! x -/ a ." 0 s\" /-! x -/ \nlean[ a . ]lean" written= -> true }T
\ Words begin their line; the Lean text that takes their place keeps the blanks before it.
T{ s\" \n  /-! x -/ \n   /-! a ." 1 s\" \n/-! x -/ \n   lean[ /-! a . ]lean" written= -> true }T
\ What a command counts as: the reader has read it back, with a Lean text in it or without.
: tree-counts ( stx -- worded? mixed? )
  context [: dup worded-count swap dec ;] asking  dup wt wt-translated = swap wt wt-mixed = ;
: counts-as ( c-addr u -- worded? mixed? ) 0 command-read drop  s" a" tree-of tree-counts ;
T{ s" namespace A" counts-as  s\" example lean[ a ]lean := lean[ b ]lean end example" counts-as -> true false false true }T
\ A quotation in Lean's order counts by itself, one with a program in it as Lean text.
: counted-in ( c-addr u -- addr )
  0 command-read drop  s" a" tree-of context [: dup worded-count swap dec ;] asking ;
T{ s" example := `[[ a ]] end example" counted-in wt wt-pictured =  s" example := `[[ a $(f x) ]] end example" counted-in wt wt-mixed =
   s" example := `[[ a ]] lean[ b ]lean $ end example" counted-in wt wt-mixed = -> true true true }T
T{ s" /-! x -/" tree-of dup worded-count swap dec wt wt-comments = -> true }T
\ An attribute's arguments: a term or a step among them is Lean text, a name with a dot is
\ none, nor is what is no term or step; what stands outside of attributes is not asked, but
\ in a command that has no row.
s" app" name s" Lean.Parser.Term.dotIdent" name s" Lean.Parser.Term.hole" name 3 list-of term-kinds' !   s" exact" name 1 list-of step-kinds' !
: argument ( c-addr u -- stx ) 0 3 atom -rot of-kind s" null" of-kind ;
: of-kind-too ( stx c-addr u -- stx' ) 2>r dup 1 ctor-release dup 1 2r> name ctor-set ;   \ the node itself
: in-attribute ( c-addr u -- stx ) argument s" Lean.Parser.Term.attrInstance" of-kind ;
s" namespace A" 0 command-read drop
T{ s" app" in-attribute tree-counts  s" exact" in-attribute tree-counts -> false true false true }T
T{ s" Lean.Parser.Term.hole" in-attribute tree-counts -> true false }T
T{ s" Lean.Parser.Term.dotIdent" in-attribute tree-counts  s" num" in-attribute tree-counts  s" app" argument tree-counts
   -> true false true false false true }T
\ In such a command one of more than one word is a program: it stays Lean text.
: program? ( stx -- flag ) context [: dup program-inside? swap dec ;] asking ;
: programs? ( c-addr u n -- flag )   \ a part of that kind with n words
  >r 0 0 atom r@ 0 ?do 0 1 atom loop r> node 2swap of-kind-too 2 node  program? ;
T{ s" app" 1 programs? s" app" 2 programs? s" exact" 2 programs? s" num" 2 programs? s" Lean.Parser.Term.dotIdent" 2 programs? -> false true true false false }T
\ (Once one is found the parts behind it are not asked.)
variable parts-asked
: asks-part ( node -- flag ) children# 1 =  1 parts-asked +! ;   \ of the whole, no
T{ 0 parts-asked !  0 1 atom 1 node 2 3 atom 1 node 2 node dup ' asks-part node-inside? swap dec  parts-asked @ -> true 2 }T
\ An action, a step of conv or a command in it is one however short: run_cmd[[ do return ]], mutual[[ .. ]].
s" doReturn" name 1 list-of action-kinds' !
: short? ( category -- flag flag ) action-category !  s" doReturn" 1 programs?  s" num" 1 programs? ;
create doElem$ ," doElem"   create conv$ ," conv"   create command$ ," command"
T{ doElem$ short? conv$ short? command$ short? other$ short? -> true false true false true false false false }T
\ (The command itself is none of these.)
T{ command$ action-category !  0 1 atom s" doReturn" of-kind program? -> false }T
0 box action-kinds' !   other$ action-category !
T{ s" app" in-attribute s" num" in-attribute 2 node tree-counts  s" num" in-attribute s" exact" in-attribute 2 node tree-counts
   -> false true false true }T
\ (Each attribute of a declaration is asked, not only the last one.)
T{ s" app" in-attribute s" num" in-attribute 2 node s" Lean.Parser.Command.declaration" of-kind-too tree-counts -> false true }T
\ So it is in the pattern of a notation, behind `open A in` and scoped[ A ] too; not in the
\ command's other parts, nor in one that defines no sign.
: of-parts ( c-addr u part-addr part-u -- stx )   \ a command with that term as its fifth part of seven
  2swap 2>r  4 0 do s" null" argument -rot loop  argument  2 0 do s" app" argument loop  7 node 2r> of-kind-too ;
: in-scoped ( stx -- stx' ) >r 6 0 do s" null" argument loop r> 7 node s" Mathlib.Tactic.scopedNS" of-kind-too ;
: behind-open ( stx -- stx' ) >r s" null" argument 4 6 atom r> 3 node s" Lean.Parser.Command.in" of-kind-too ;
T{ s" Lean.Parser.Command.notation" s" app" of-parts tree-counts  s" Mathlib.Notation3.notation3" s" app" of-parts tree-counts  s" Lean.Parser.Command.mixfix" s" exact" of-parts tree-counts
   -> false true false true false true }T
T{ s" Lean.Parser.Command.notation" s" num" of-parts tree-counts  s" Lean.Parser.Command.section" s" app" of-parts tree-counts -> true false true false }T
T{ s" Lean.Parser.Command.notation" s" app" of-parts in-scoped tree-counts  s" Mathlib.Notation3.notation3" s" app" of-parts behind-open tree-counts
   s" Lean.Parser.Command.notation" s" num" of-parts in-scoped behind-open tree-counts -> false true false true true false }T
: attributes-counted ( -- ) s" num" in-attribute s" app" in-attribute 2 node tree-counts 2drop ;
T{ ' attributes-counted leaked-by -> 0 }T
\ The column counts characters, and a Lean text of several lines begins there.
T{ s\" x\n πa\n b . c ." 2 s\" x\n lean[\n πa\n b .\n]lean \nlean[ c . ]lean" written= -> true }T
\ #exit ends the text, with a word on it.
T{ s" a . EXIT . foo" 0 file-read text-made s\" lean[ a . ]lean \n\\ The Lean file ends here, by #exit" string-prefix?
   tallies wt wt-cut @ -> true 0 1 true true }T
\ What was read back: another tree, a message, an answer that ends the reading, text left over.
: as-read ( stx offset log -- flag ) {: stx offset log :} stx  stx counted offset log r-new  as-read? ;
: silence ( -- log ) mk-empty-array ;   : message ( -- log ) silence 0 box array-push ;
sum-again T{ sum-tree 9 silence as-read  sum-tree 9 message as-read -> true false }T
sum-again T{ sum-tree 0 silence as-read  eoi 9 silence as-read -> false false }T
\ (A word of the text that Lean's tree has nowhere, though the trees agree.)
T{ s" namespace A" 0 command-read drop command-text nip   0 9 atom 10 11 ident 2 node 11 silence as-read
   0 9 atom 1 node 11 silence as-read -> 11 true false }T
\ No text: an error of Lean's, a character that shows nothing, a tree that comes back otherwise.
: no-text ( text-addr text-u at c-addr u -- ended? flag ) 2>r file-read wt wt-ended @ 2r> why= ;
T{ s" a ." 0 file-read wt wt-cut @ -> 0 }T
T{ s\" a .\n BAD ." 0 s" at 1:3: Lean's parser reports an error behind this place" no-text -> false true }T
T{ s\" a \x07 ." 0 s" at 1:2: a character that does not show, turns the text or is no UTF-8" no-text -> false true }T
T{ s"  DIFFERS a ." 0 s" at 1:1: the command does not come back as it was" no-text tallies -> false true 0 0 false }T
T{ s" a ]lean b ." 0 s" at 1:0: the command does not come back as it was" no-text -> false true }T
\ Nothing is kept of what was read back: a file of three commands leaves what an empty one does.
: file-once ( -- ) s" a . /-! x -/ b ." 0 file-read ;   : empty-once ( -- ) s"  " 0 file-read ;
T{ ' file-once leaked-by ' empty-once leaked-by = -> true }T
\ What is told, for a file alone and for the process that keeps a list; read again. (Caught
\ with a word that Gforth 0.7.3 lacks.)
[defined] >string-execute [if]
: said-text ( -- c-addr u ) ['] j-text-out >string-execute ;
: heard ( c-addr u -- )   \ as cli/elab-all.fs reads a process's last line
  10 al al-json json-init drop  al al-json json-parse drop  c" text" 0 al al-json json-find drop
  wt wt-why held-go  wt /written erase  al al-json said-read ;
: numbers ( -- put worded lean comments ) wt wt-put @ wt wt-translated @ wt wt-lean @ wt wt-comments @ ;
s" a . b ." 0 file-read
T{ true wt wt-put ! 2 wt wt-comments ! said-text heard numbers wt wt-why @ -> true 0 2 2 0 }T
T{ ' .text-end >string-execute s\" LeanForth file written, not fully translated: out.lf\nout.lf: 2 commands: 0 translated, 0 with a picture, 0 mixed, 2 still Lean; and 2 comments on the module\nwith a picture: " string-prefix? -> true }T
\ Translated in full: no command keeps a Lean part, and none is still Lean.
: ending ( translated mixed lean -- c-addr u )
  wt wt-lean ! wt wt-mixed ! wt wt-translated !  ['] .text-end >string-execute ;
T{ 2 0 0 ending s\" LeanForth file written, translated in full: out.lf\nout.lf: 2 commands: 2 translated, 0 with a picture, 0 mixed, 0 still Lean; and 2 comments on the module\n" str=
   said-text s\" \"translatedInFull\":true,\"commands\":2,\"translated\":2,\"withPicture\":0,\"mixed\":0,\"stillLean\":0," search nip nip -> true true }T
\ A command with a quotation in Lean's order is counted by itself, and no file with one is translated in full.
T{ 1 wt wt-pictured !  2 0 0 ending s\" LeanForth file written, not fully translated: out.lf\nout.lf: 3 commands: 2 translated, 1 with a picture, 0 mixed, 0 still Lean; " string-prefix?
   said-text s\" \"translatedInFull\":false,\"commands\":3,\"translated\":2,\"withPicture\":1,\"mixed\":0,\"stillLean\":0," search nip nip  wt wt-pictured off -> true true }T
T{ 2 1 0 ending s" LeanForth file written, not fully translated: " string-prefix?
   2 0 1 ending s" LeanForth file written, not fully translated: " string-prefix?
   said-text s\" \"translatedInFull\":false," search nip nip -> true true true }T
s" BAD ." 0 file-read
T{ said-text heard numbers s" at 1:0: Lean's parser reports an error behind this place" why= -> false 0 0 0 true }T
T{ ' .text-end >string-execute s" no LeanForth file was written: at 1:0:" string-prefix? -> true }T
\ Read in what a process said: a field that is no number, one that is not there.
T{ s\" {\"text\":{\"translated\":\"a\",\"stillLean\":3}}" heard numbers wt wt-why @ -> false 0 3 0 0 }T
another-run  wt wt-why held-go
T{ ' .text-end >string-execute s\" no LeanForth file was written: the file was not read to its end\n" str= -> true }T
\ Read to its end, and the run ended before the text was put in its place.
T{ true wt wt-ended !  ' .text-end >string-execute s\" no LeanForth file was written: the run ended before it\n" str=
   false wt wt-ended ! -> true }T
[then]
\ The last line of a process: no other line, whatever a file's code prints, is taken for it.
T{ s\" x\ny\n{\"text\":1}\n" told-cut s\" {\"text\":1}" str= -rot s\" x\ny" str= -> true true }T
T{ s\" {\"text\":1}\nz\n" told-cut nip rot rot s\" {\"text\":1}\nz\n" str= -> 0 true }T
T{ s\" {\"text\":1}\n" told-cut nip nip nip s" " told-cut nip nip nip -> 10 0 }T
\ A list's texts by the files' names.
: lf-of ( c-addr u -- c-addr' u' ) s" out" lf-below string-text ;
T{ s" A/B.lean" lf-of s" out/A/B.lf" str= s" ./B.c.lean" lf-of s" out/B.c.lf" str= -> true true }T
T{ s" a.lean" lean-file? s" a.lf" lean-file? s" lean" lean-file? -> true false false }T
\ The hook is set once: a second time it would call itself.
T{ ' text-hook catch 0<> hook-info info-xt @ ' parse-any = -> true true }T
.( tests/text/lean.fs: all tests passed) cr bye
