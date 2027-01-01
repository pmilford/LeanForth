\ Unit tests of what the converter writes for the actions of a do block: action-words.fs,
\ hole-words.fs and the quotes of term-words.fs. The trees are Lean's own, written as text
\ (trees.fs). `;2` is a new line whose text begins two columns further in. That Lean reads
\ the words back as the same tree is tested by tests/elab/elab_text.py.
include ./trees.fs
decimal   \ the columns below are decimal

: with-value ( value-addr value-u -- c-addr' u' )   \ an example with this value
  0 buffer# !  s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] declValSimple[ ':= " buffer+
  buffer+  s"  suffix[ ] null[ ] ] ] ]" buffer+  buffer buffer# @ ;
create on-one-line 4000 allot   variable on-one-line#
: one+ ( c-addr u -- ) tuck on-one-line on-one-line# @ + swap move  on-one-line# +! ;
: blanks# ( c-addr u -- n ) 0 -rot bounds ?do i c@ bl <> if leave then 1+ loop ;
: line-end+ ( c-addr u -- c-addr' u' )   \ behind a line's end
  2dup blanks# dup >r /string  s" ;" one+ r> n>decimal one+ s"  " one+ ;
: on-one-line$ ( c-addr u -- c-addr' u' )
  0 on-one-line# !  begin dup while
    over c@ #lf = if 1 /string line-end+ else over 1 one+ 1 /string then repeat 2drop
  on-one-line on-one-line# @ ;
: up-to ( c-addr u end-addr end-u -- c-addr u' ) 2over 2swap search 2drop nip over - ;
create action-tree 4000 allot   variable action-tree#
: action+ ( c-addr u -- ) tuck action-tree action-tree# @ + swap move  action-tree# +! ;
: in-program ( doElem-addr doElem-u -- c-addr' u' )
  0 action-tree# !  s" do[ 'do doSeqIndent[ null[ doSeqItem[ " action+ action+
  s"  null[ ] ] ] ] ]" action+  action-tree action-tree# @ ;
: between ( doElem-addr doElem-u -- c-addr u )   \ what is written between do[ and ]do
  in-program with-value written 0= if 2drop s" no words" exit then
  s" := do[" search drop 6 /string  s\" \nend example" up-to  3 - -trailing
  on-one-line$ ;
: act ( doElem-addr doElem-u c-addr u -- flag ) 2>r between 2r> is= ;
: wordless-value ( c-addr u -- flag )   \ Lean text alone behind :=
  with-value written drop s" := lean[ " search nip nip ;

\ ---- Values, blocks, and what a library names.
T{ s" doExpr[ app[ f null[ x ] ] ]"
   s"  f x $ do-run" act
   s" doExpr[ a ] null[ ] ] doSeqItem[ doExpr[ b ]"
   s" ;2 a do-run;2 b do-run;0 " act
   s" doReturn[ 'return null[ ] ]"
   s"  do-return" act
   s" doReturn[ 'return null[ x ] ]"
   s"  x do-return" act
   s" doExpr[ app[ f null[ paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] nestedAction[ '← doExpr[ x ] ] ') ] ] ] ]"
   s"  f x ←_ parens $ do-run" act
   s" doExpr[ app[ f null[ paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] nestedAction[ '← doNested[ 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ') ] ] ] ]"
   s" ;2 f lean[ ← do a ]lean parens $ do-run;0 " act
   -> true true true true true true }T
T{ s" doElemAssumeInstancesCommute[ 'assumeInstancesCommute ]"
   s"  do-assumeInstancesCommute" act
   s" doAssert[ 'assert! x ]"
   s"  do-lean[ assert! x ]lean" act
   s" doExpr[ term_<|>_[ a '<|> do[ 'do doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ]"
   s" ;2 lean[ a <|> do b ]lean do-run;0 " act
   s" doExpr[ app[ f null[ fun[ 'fun basicFun[ null[ x ] null[ ] '=> do[ 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ] ] ]"
   s" ;2 f var: x do[;4 a do-run;4 b do-run;2 ]do fun $ do-run;0 " act
   -> true true true true }T

\ ---- let, let mut, have, and a variable that is changed.
T{ s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ x ] null[ ] null[ ] ':= num[ '1 ] ] ] ]"
   s"  1 do-let:= x" act
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ x ] null[ ] null[ typeSpec[ ': T ] ] ':= num[ '1 ] ] ] ]"
   s"  T 1 do-let: x" act
   s" doLet[ 'let null[ 'mut ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ x ] null[ ] null[ ] ':= num[ '1 ] ] ] ]"
   s"  1 do-mut:= x" act
   s" doLet[ 'let null[ 'mut ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ x ] null[ ] null[ typeSpec[ ': T ] ] ':= num[ '1 ] ] ] ]"
   s"  T 1 do-mut: x" act
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ hole[ '_ ] ] null[ ] null[ ] ':= num[ '1 ] ] ] ]"
   s"  1 do-let:= _" act
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ tuple[ hygienicLParen[ '( hygieneInfo[ ~ ] ] null[ a ', null[ hole[ '_ ] ] ] ') ] null[ ] null[ ] ':= x ] ] ]"
   s"  x do-let:= tuple[ a _ ]" act
   -> true true true true true true }T
: no-words? ( doElem-addr doElem-u -- flag ) between s"  do-lean[ let " string-prefix? ;
\ A variable with its type, behind an arrow.
T{ s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doPatDecl[ typeAscription[ '( x ': null[ T ] ') ] null[ ] '← doExpr[ f ] null[ ] ] ]"
   s"  f do-let← x of[ T ]" act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doPatDecl[ typeAscription[ '( x ': null[ ] ') ] null[ ] '← doExpr[ f ] null[ ] ] ]" no-words?
   -> true true }T
\ The parts of a structure by their names; {x, y} is a set for Lean too.
T{ s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ ] ] ', structInstField[ structInstLVal[ y null[ ] ] null[ ] ] ] ] optEllipsis[ null[ '.. ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]"
   s"  p do-let:= struct[ field x := x field y := y .. ]" act
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] hole[ '_ ] ] ] ] ', structInstField[ structInstLVal[ y null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]"
   s"  p do-let:= struct[ field x := _ field y := y ]" act
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ choice[ term{_}[ '{ null[ x ', y ] '} ] structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ ] ] ', structInstField[ structInstLVal[ y null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ] null[ ] null[ ] ':= p ] ] ]"
   s"  p do-let:= struct[ field x := x field y := y ]" act -> true true true }T
\ No words: sources, a type, variables, a type of a field, private, a field of a field, a value
\ that is no pattern, and a set.
T{ s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ null[ s ] 'with ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ': T ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ b ] null[ ] structInstFieldDef[ ':= null[ ] a ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ typeSpec[ ': T ] ] structInstFieldDef[ ':= null[ ] a ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ 'private ] a ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ '.y ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] a ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] app[ f null[ a ] ] ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letPatDecl[ term{_}[ '{ null[ x ', y ] '} ] null[ ] null[ ] ':= p ] ] ]" no-words?
   -> true true true true true true true true }T
T{ s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ g ] null[ explicitBinder[ '( null[ x ] null[ ': T ] null[ ] ') ] ] null[ typeSpec[ ': T ] ] ':= x ] ] ]"
   s"  do-def g T explicit: x T := x end g" act
   s" doHave[ 'have letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ h ] null[ ] null[ typeSpec[ ': T ] ] ':= x ] ] ]"
   s"  T x do-have: h" act
   s" doHave[ 'have letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ hygieneInfo[ ~ ] ] null[ ] null[ ] ':= x ] ] ]"
   s"  x do-have:= _" act
   s" doHave[ 'have letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ h ] null[ explicitBinder[ '( null[ x ] null[ ': T ] null[ ] ') ] ] null[ ] ':= x ] ] ]"
   s"  do-lean[ have h ( x : T ) := x ]lean" act
   s" doElemHaveI'_[ 'haveI' letDecl[ letIdDecl[ letId[ hygieneInfo[ ~ ] ] null[ ] null[ typeSpec[ ': T ] ] ':= x ] ] ]"
   s"  T x do-haveI': _" act
   s" doElemHaveI'_[ 'haveI' letDecl[ letIdDecl[ letId[ h ] null[ ] null[ ] ':= x ] ] ]"
   s"  x do-haveI':= h" act
   -> true true true true true true }T
T{ s" doElemLetI'_[ 'letI' letDecl[ letIdDecl[ letId[ h ] null[ ] null[ typeSpec[ ': T ] ] ':= x ] ] ]"
   s"  T x do-letI': h" act
   s" doReassign[ letIdDeclNoBinders[ letId[ x ] null[ ] null[ ] ':= y ] ]"
   s"  y do-to:= x" act
   s" doReassign[ letPatDecl[ tuple[ hygienicLParen[ '( hygieneInfo[ ~ ] ] null[ x ', null[ y ] ] ') ] null[ ] null[ ] ':= z ] ]"
   s"  z do-to:= tuple[ x y ]" act
   s" doReassign[ letIdDeclNoBinders[ letId[ x ] null[ ] null[ typeSpec[ ': T ] ] ':= z ] ]"
   s"  do-lean[ x : T := z ]lean" act
   s" doLetRec[ group[ 'let 'rec ] letRecDecls[ null[ letRecDecl[ null[ ] null[ ] letDecl[ letIdDecl[ letId[ g ] null[ ] null[ ] ':= num[ '1 ] ] ] suffix[ null[ ] null[ ] ] ] ] ] ]"
   s"  do-lean[ let rec g := 1 ]lean" act
   -> true true true true true }T

\ ---- What an action gives; a block has its name behind it.
T{ s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doExpr[ app[ f null[ y ] ] ] ] ]"
   s"  f y $ do-let← x" act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ typeSpec[ ': T ] ] '← doExpr[ f ] ] ]"
   s"  T f do-let←: x" act
   s" doLetArrow[ 'let null[ 'mut ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doExpr[ f ] ] ]"
   s"  f do-mut← x" act
   s" doLetArrow[ 'let null[ 'mut ] letConfig[ null[ ] ] doIdDecl[ x null[ typeSpec[ ': T ] ] '← doExpr[ f ] ] ]"
   s"  T f do-mut←: x" act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doPatDecl[ hole[ '_ ] null[ ] '← doExpr[ f ] null[ ] ] ]"
   s"  f do-let← _" act
   s" doReassignArrow[ doIdDecl[ x null[ ] '← doExpr[ f ] ] ]"
   s"  f do-to← x" act
   -> true true true true true true }T
T{ s" doReassignArrow[ doIdDecl[ x null[ typeSpec[ ': T ] ] '← doExpr[ f ] ] ]"
   s"  do-lean[ x : T ← f ]lean" act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 c if a do-run else b do-run then;2 do-result← x;0 " act
   s" doLetArrow[ 'let null[ 'mut ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 do-lean[ let mut x ← if c then a else b ]lean;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ typeSpec[ ': T ] ] '← doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 do-lean[ let x : T ← if c then a else b ]lean;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doMatch[ 'match null[ ] null[ ] null[ ] null[ matchDiscr[ null[ ] z ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ p ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ] ] ] ]"
   s" ;2 z match-with;4 | p => a do-run;2 end match;2 do-result← x;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ doCatch[ 'catch hole[ '_ ] null[ ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] null[ ] ] ] ]"
   s" ;2 try a do-run catch: _ b do-run end try;2 do-result← x;0 " act
   -> true true true true true true }T
T{ s" doReassignArrow[ doIdDecl[ x null[ ] '← doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 do-lean[ x ← if c then a else b ]lean;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doNested[ 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ]"
   s" ;2 do-block a do-run end do-block;2 do-result← x;0 " act
   s" doNested[ 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ b ]"
   s" ;2 do-block a do-run end do-block;2 b do-run;0 " act
   -> true true true }T

\ ---- A pattern that need not fit.
T{ s" doLetElse[ 'let null[ ] letConfig[ null[ ] ] app[ some null[ x ] ] ':= y '| doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ]"
   s" ;2 y do-let[ some x $ | a do-run ];2 b do-run;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doPatDecl[ app[ some null[ x ] ] null[ ] '← doExpr[ y ] null[ '| doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] ] ] ]"
   s" ;2 y do-let←[ some x $ | a do-run ];0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doPatDecl[ app[ some null[ x ] ] null[ ] '← doExpr[ y ] null[ ] ] ] null[ ] ] doSeqItem[ doExpr[ b ]"
   s" ;2 do-lean[ let some x ← y ]lean;2 b do-run;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doPatDecl[ app[ some null[ x ] ] null[ typeSpec[ ': T ] ] '← doExpr[ y ] null[ '| doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] ] ] ]"
   s" ;2 do-lean[ let some x : T ← y | a ]lean;0 " act
   s" doLetElse[ 'let null[ 'mut ] letConfig[ null[ ] ] app[ some null[ x ] ] ':= y '| doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] ]"
   s" ;2 do-lean[ let mut some x := y | a ]lean;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doPatDecl[ app[ some null[ x ] ] null[ ] '← doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] null[ '| doSeqIndent[ null[ doSeqItem[ doExpr[ d ] null[ ] ] ] ] null[ ] ] ] ]"
   s" ;2 do-lean[ let some x ← if c then a else b | d ]lean;0 " act
   -> true true true true true true }T

\ ---- if and unless.
T{ s" doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ ] ]"
   s" ;2 c if a do-run then;0 " act
   s" doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] doSeqItem[ doExpr[ b ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ d ] null[ ] ] ] ] ] ]"
   s" ;2 c if;4 a do-run;4 b do-run;2 else d do-run then;0 " act
   s" doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ]"
   s" ;2 c if a do-run else b do-run then;0 " act
   s" doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ group[ group[ 'else 'if ] doIfProp[ null[ ] d ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] null[ ] ]"
   s" ;2 c if a do-run else d else-if b do-run then;0 " act
   s" doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ group[ group[ 'else 'if ] doIfProp[ null[ ] d ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] group[ group[ 'else 'if ] doIfProp[ null[ ] e ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ g ] null[ ] ] ] ] ] ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ k ] null[ ] ] ] ] ] ]"
   s" ;2 c if;4 a do-run;2 else d else-if;4 b do-run;2 else e else-if;4 g do-run;2 else;4 k do-run;2 then;0 " act
   s" doIf[ 'if doIfProp[ null[ h ': ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ h ] null[ ] ] ] ] null[ group[ group[ 'else 'if ] doIfProp[ null[ k ': ] d ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ k ] null[ ] ] ] ] ] ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ k ] null[ ] ] ] ] ] ]"
   s" ;2 c do-if: h;4 h do-run;2 else d else-if: k;4 k do-run;2 else;4 k do-run;2 then;0 " act
   -> true true true true true true }T
T{ s" doIf[ 'if doIfProp[ null[ hole[ '_ ] ': ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ ] ]"
   s" ;2 c do-if: _ a do-run then;0 " act
   s" doIf[ 'if doIfLet[ 'let app[ some null[ x ] ] doIfLetPure[ ':= y ] ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] ] ] null[ group[ group[ 'else 'if ] doIfLet[ 'let app[ some null[ z ] ] doIfLetBind[ '← w ] ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ z ] null[ ] ] ] ] ] ] null[ ] ]"
   s" ;2 y if-let[ some x $ ];4 x do-run;2 else w else-if-let←[ some z $ ];4 z do-run;2 then;0 " act
   s" doUnless[ 'unless c 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 c unless a do-run then;0 " act
   -> true true true }T
\ A name of one branch is none in the next: one takes a value.
T{ s" doIf[ 'if doIfProp[ null[ ] c ] 'then doSeqIndent[ null[ doSeqItem[ doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ ] ':= num[ '1 ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ] null[ ] ] ] ] null[ ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ one ] null[ ] ] ] ] ] ]"
   s" ;2 c if;4 1 do-let:= one;4 one do-run;2 else ' one do-run then;0 " act
   -> true }T

\ The names of a pattern are variables of its branch, and of what stands behind do-let[ | ].
:noname ( c-addr u -- flag ) s" one" compare 0= ; is pattern-variable?
T{ s" doIf[ 'if doIfLet[ 'let one doIfLetPure[ ':= y ] ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ app[ one null[ x ] ] ] null[ ] ] ] ] null[ group[ group[ 'else 'if ] doIfLet[ 'let one doIfLetPure[ ':= y ] ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ app[ one null[ x ] ] ] null[ ] ] ] ] ] ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ app[ one null[ x ] ] ] null[ ] ] ] ] ] ]"
   s" ;2 y if-let[ one ];4 one x $ do-run;2 else y else-if-let[ one ];4 one x $ do-run;2 else;4 x one do-run;2 then;0 " act
   s" doLetElse[ 'let null[ ] letConfig[ null[ ] ] one ':= y '| doSeqIndent[ null[ doSeqItem[ doExpr[ app[ one null[ x ] ] ] null[ ] ] ] ] null[ doSeqIndent[ null[ doSeqItem[ doExpr[ app[ one null[ x ] ] ] null[ ] ] ] ] ] ]"
   s" ;2 y do-let[ one | x one do-run ];2 one x $ do-run;0 " act -> true true }T
\ In a quotation of a pattern one is the library's, and a variable again behind it.
T{ s" doMatch[ 'match null[ ] null[ ] null[ ] null[ matchDiscr[ null[ ] y ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ app[ g null[ matcher[ '~~q( app[ one null[ x ] ] ') ] one ] ] ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 y match-with;4 | g ~q( x one ) $ one $ => a do-run;2 end match;0 " act -> true }T
T{ s" do[ 'do doSeqIndent[ null[ doSeqItem[ k[ 'let one ] null[ ] ] doSeqItem[ doExpr[ app[ one null[ x ] ] ] null[ ] ] ] ] ]"
   s\" do[\n    do-lean[ let one ]lean\n    one x $ do-run\n  ]do" term
   s" do[ 'do doSeqIndent[ null[ doSeqItem[ k[ 'const one ] null[ ] ] doSeqItem[ doExpr[ app[ one null[ x ] ] ] null[ ] ] ] ] ]"
   s\" do[\n    do-lean[ const one ]lean\n    x one do-run\n  ]do" term -> true true }T
:noname ( c-addr u -- false ) 2drop false ; is pattern-variable?

\ ---- Loops.
T{ s" doWhile[ 'while doIfProp[ null[ ] c ] null[ ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doBreak[ 'break ] null[ ] ] ] ] ]"
   s" ;2 begin c while break repeat;0 " act
   s" doWhile[ 'while doIfProp[ null[ h ': ] c ] null[ ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 do-lean[ while h : c do a ]lean;0 " act
   s" doRepeat[ 'repeat null[ ] null[ ] doSeqIndent[ null[ doSeqItem[ doContinue[ 'continue ] null[ ] ] ] ] ]"
   s" ;2 begin continue again;0 " act
   s" doFor[ 'for null[ doForDecl[ null[ ] x 'in xs ] ] null[ ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] ] ] ]"
   s" ;2 xs for: x x do-run end for;0 " act
   s" doFor[ 'for null[ doForDecl[ null[ h ': ] x 'in xs ] ] null[ ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ h ] null[ ] ] ] ] ]"
   s" ;2 xs membership: h for: x h do-run end for;0 " act
   s" doFor[ 'for null[ doForDecl[ null[ ] x 'in xs ] ', doForDecl[ null[ ] tuple[ hygienicLParen[ '( hygieneInfo[ ~ ] ] null[ y ', null[ hole[ '_ ] ] ] ') ] 'in ys ] ] null[ ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] ] ] ]"
   s" ;2 xs ys for:[ x tuple[ y _ ] ] x do-run end for;0 " act
   -> true true true true true true }T
\ What Lean keeps behind the head of a loop has no words.
T{ s" doWhile[ 'while doIfProp[ null[ ] c ] null[ k[ 'invariant z ] ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 do-lean[ while c invariant z do a ]lean;0 " act
   s" doRepeat[ 'repeat null[ k[ 'invariant z ] ] null[ ] doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 do-lean[ repeat invariant z a ]lean;0 " act
   s" doFor[ 'for null[ doForDecl[ null[ ] x 'in xs ] ] null[ k[ 'invariant z ] ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 do-lean[ for x in xs invariant z do a ]lean;0 " act
   s" doWhile[ 'while doIfProp[ null[ ] c ] null[ ] null[ k[ 'invariant z ] ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 do-lean[ while c invariant z do a ]lean;0 " act
   s" doRepeat[ 'repeat null[ ] null[ k[ 'invariant z ] ] doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 do-lean[ repeat invariant z a ]lean;0 " act
   s" doFor[ 'for null[ doForDecl[ null[ ] x 'in xs ] ] null[ ] null[ k[ 'invariant z ] ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ]"
   s" ;2 do-lean[ for x in xs invariant z do a ]lean;0 " act
   -> true true true true true true }T

\ ---- try and match.
T{ s" doTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ doCatch[ 'catch e null[ ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] null[ doFinally[ 'finally doSeqIndent[ null[ doSeqItem[ doExpr[ d ] null[ ] ] ] ] ] ] ]"
   s" ;2 try a do-run catch: e b do-run finally d do-run end try;0 " act
   s" doTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ doCatch[ 'catch e null[ ': T ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] null[ ] ]"
   s" ;2 do-lean[ try a catch e : T => b ]lean;0 " act
   s" doTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ doCatchMatch[ 'catch matchAlts[ null[ matchAlt[ '| null[ null[ dotIdent[ '. x ] ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] matchAlt[ '| null[ null[ hole[ '_ ] ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ d ] null[ ] ] ] ] ] ] ] ] ] null[ ] ]"
   s" ;2 do-lean[ try a catch | . x => b | _ => d ]lean;0 " act
   s" doTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] null[ doFinally[ 'finally doSeqIndent[ null[ doSeqItem[ doExpr[ d ] null[ ] ] ] ] ] ] ]"
   s" ;2 try a do-run finally d do-run end try;0 " act
   s" doMatch[ 'match null[ ] null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ', matchDiscr[ null[ ] y ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ a ', b ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] matchAlt[ '| null[ null[ c ', hole[ '_ ] ] '| null[ hole[ '_ ] ', c ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 x y match-with;4 | a b => a do-run;4 | c _ | _ c =>;6 a do-run;6 b do-run;2 end match;0 " act
   s" doMatch[ 'match null[ ] null[ ] null[ ] null[ matchDiscr[ null[ h ': ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ a ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 x equation: h match-with;4 | a => a do-run;2 end match;0 " act
   -> true true true true true true }T
T{ s" doMatch[ 'match null[ dependentParam[ '( 'dependent ':= trueVal[ 'true ] ') ] ] null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ a ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 x match-dependent;4 | a => a do-run;2 end match;0 " act
   s" doMatch[ 'match null[ ] null[ ] null[ motive[ '( 'motive ':= T ') ] ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ a ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 do-lean[ match ( motive := T ) x with | a => a ]lean;0 " act
   -> true true }T

\ (false is Lean's default, for which there is no word.)
T{ s" doMatch[ 'match null[ dependentParam[ '( 'dependent ':= falseVal[ 'false ] ') ] ] null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ a ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ] ]"
   s" ;2 do-lean[ match ( dependent := false ) x with | a => a ]lean;0 " act -> true }T

\ ---- Texts with values, and messages.
T{ s\" doExpr[ termThrowError__[ 'throwError interpolatedStrKind[ interpolatedStrLitKind[ '\"a{ ] x interpolatedStrLitKind[ '}b\" ] ] ] ]"
   s\"  x throwError \"a{_}b\" do-run" act
   s" doExpr[ termThrowError__[ 'throwError x ] ]"
   s"  x throwError_ do-run" act
   s\" doExpr[ termThrowErrorAt____[ 'throwErrorAt r interpolatedStrKind[ interpolatedStrLitKind[ '\"a{ ] app[ f null[ x ] ] interpolatedStrLitKind[ '}\" ] ] ] ]"
   s\"  r f x $ throwErrorAt \"a{_}\" do-run" act
   s" doExpr[ termThrowErrorAt____[ 'throwErrorAt r x ] ]"
   s"  r x throwErrorAt_ do-run" act
   s\" doElemTrace[_]__[ 'trace[ a.b '] interpolatedStrKind[ interpolatedStrLitKind[ '\"a{ ] x interpolatedStrLitKind[ '}{ ] y interpolatedStrLitKind[ '}\" ] ] ]"
   s\"  x y do-trace[ a.b ] \"a{_}{_}\"" act
   s" doElemTrace[_]__[ 'trace[ a.b '] x ]"
   s"  x do-trace_[ a.b ]" act
   -> true true true true true true }T
T{ s\" doDbgTrace[ 'dbg_trace interpolatedStrKind[ interpolatedStrLitKind[ '\"a{ ] x interpolatedStrLitKind[ '}\" ] ] ]"
   s\"  x do-dbg_trace \"a{_}\"" act
   s" doDbgTrace[ 'dbg_trace x ]"
   s"  x do-dbg_trace_" act
   s\" doExpr[ app[ g null[ termS!_[ 's! interpolatedStrKind[ interpolatedStrLitKind[ '\"a{ ] x interpolatedStrLitKind[ '}\" ] ] ] ] ] ]"
   s\"  g x s!\"a{_}\" $ do-run" act
   s\" doExpr[ app[ g null[ termM!_[ 'm! interpolatedStrKind[ interpolatedStrLitKind[ '\"a\" ] ] ] ] ] ]"
   s\"  g m!\"a\" $ do-run" act
   s\" doExpr[ app[ g null[ termF!_[ 'f! interpolatedStrKind[ interpolatedStrLitKind[ '\"{ ] x interpolatedStrLitKind[ '}\" ] ] ] ] ] ]"
   s\"  g x f!\"{_}\" $ do-run" act
   s\" doExpr[ app[ g null[ paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] panic[ 'panic! str[ '\"a\" ] ] ') ] ] ] ]"
   s\"  g panic! \"a\" parens $ do-run" act
   -> true true true true true true }T
T{ s" doExpr[ app[ g null[ paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] panic[ 'panic! x ] ') ] ] ] ]"
   s"  g x panic!_ parens $ do-run" act
   -> true }T

\ ---- Values that hold programs or patterns.
T{ s" doExpr[ app[ g null[ paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_Matches_|[ x 'matches null[ a '| b ] ] ') ] ] ] ]"
   s"  g x matches[ a | b ] parens $ do-run" act
   s" doExpr[ app[ g null[ paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] termReturn[ 'return null[ x ] ] ') ] ] ] ]"
   s"  g x return_ parens $ do-run" act
   s" doExpr[ app[ g null[ paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] termReturn[ 'return null[ ] ] ') ] ] ] ]"
   s"  g lean[ return ]lean parens $ do-run" act
   s" doExpr[ app[ g null[ matcher[ '~~q( app[ f null[ antiquot[ '$ null[ ] ~x null[ ] ] ] ] ') ] ] ] ]"
   s"  g ~q( f $x $ ) $ do-run" act
   -> true true true true }T

\ ---- A name bound in a block takes no values there, and is `' one` again behind it.
T{ s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ ] ':= num[ '1 ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 1 do-let:= one;2 one do-run;0 " act
   s" doLet[ 'let null[ 'mut ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ ] ':= num[ '1 ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 1 do-mut:= one;2 one do-run;0 " act
   s" doHave[ 'have letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ typeSpec[ ': T ] ] ':= x ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 T x do-have: one;2 one do-run;0 " act
   s" doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ g ] null[ explicitBinder[ '( null[ one ] null[ ': T ] null[ ] ') ] ] null[ typeSpec[ ': T ] ] ':= one ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 do-def g T explicit: one T := one end g;2 ' one do-run;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ one null[ ] '← doExpr[ app[ f null[ y ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 f y $ do-let← one;2 one do-run;0 " act
   s" doFor[ 'for null[ doForDecl[ null[ ] one 'in xs ] ] null[ ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ one ] null[ ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 xs for: one one do-run end for;2 ' one do-run;0 " act
   -> true true true true true true }T
T{ s" doFor[ 'for null[ doForDecl[ null[ one ': ] x 'in xs ] ] null[ ] null[ ] 'do doSeqIndent[ null[ doSeqItem[ doExpr[ one ] null[ ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 xs membership: one for: x one do-run end for;2 ' one do-run;0 " act
   s" doTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ doCatch[ 'catch one null[ ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] null[ doFinally[ 'finally doSeqIndent[ null[ doSeqItem[ doExpr[ d ] null[ ] ] ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 try a do-run catch: one b do-run finally d do-run end try;2 ' one do-run;0 " act
   s" doIf[ 'if doIfProp[ null[ one ': ] c ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ one ] null[ ] ] ] ] null[ group[ group[ 'else 'if ] doIfProp[ null[ k ': ] d ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ k ] null[ ] ] ] ] ] ] null[ 'else doSeqIndent[ null[ doSeqItem[ doExpr[ k ] null[ ] ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 c do-if: one;4 one do-run;2 else d else-if: k;4 k do-run;2 else;4 k do-run;2 then;2 ' one do-run;0 " act
   s" doIf[ 'if doIfLet[ 'let app[ some null[ one ] ] doIfLetPure[ ':= y ] ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ one ] null[ ] ] ] ] null[ group[ group[ 'else 'if ] doIfLet[ 'let app[ some null[ z ] ] doIfLetBind[ '← w ] ] 'then doSeqIndent[ null[ doSeqItem[ doExpr[ z ] null[ ] ] ] ] ] ] null[ ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 y if-let[ some ' one $ ];4 ' one do-run;2 else w else-if-let←[ some z $ ];4 z do-run;2 then;2 ' one do-run;0 " act
   s" doMatch[ 'match null[ ] null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ', matchDiscr[ null[ ] y ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ one ', b ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ one ] null[ ] ] ] ] ] matchAlt[ '| null[ null[ c ', hole[ '_ ] ] '| null[ hole[ '_ ] ', c ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ one ] null[ ] ] doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 x y match-with;4 | ' one b => ' one do-run;4 | c _ | _ c =>;6 ' one do-run;6 b do-run;2 end match;2 ' one do-run;0 " act
   s" doLetArrow[ 'let null[ ] letConfig[ null[ ] ] doIdDecl[ x null[ ] '← doMatch[ 'match null[ ] null[ ] null[ ] null[ matchDiscr[ null[ ] z ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ one ] ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] ] ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 z match-with;4 | ' one => a do-run;2 end match;2 do-result← x;2 ' one do-run;0 " act
   -> true true true true true true }T
T{ s" doExpr[ app[ f null[ fun[ 'fun basicFun[ null[ one ] null[ ] '=> do[ 'do doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] doSeqItem[ doExpr[ b ] null[ ] ] ] ] ] ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 f var: one do[;4 a do-run;4 b do-run;2 ]do fun $ do-run;2 ' one do-run;0 " act
   -> true }T

\ ---- A pattern that is changed and need not fit has no words; what a block inside binds ends with it.
T{ s" doReassignArrow[ doPatDecl[ tuple[ hygienicLParen[ '( hygieneInfo[ ~ ] ] null[ x ', null[ y ] ] ') ] null[ ] '← doExpr[ y ] null[ '| doSeqIndent[ null[ doSeqItem[ doExpr[ a ] null[ ] ] ] ] null[ ] ] ] ]"
   s" ;2 do-lean[ ( x , y ) ← y | a ]lean;0 " act
   s" doUnless[ 'unless c 'do doSeqIndent[ null[ doSeqItem[ doLet[ 'let null[ ] letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ ] ':= num[ '1 ] ] ] ] null[ ] ] ] ] ] null[ ] ] doSeqItem[ doExpr[ one ]"
   s" ;2 c unless 1 do-let:= one then;2 ' one do-run;0 " act
   -> true true }T

\ A block in braces has no words, and is Lean text with all that holds it.
T{ s" do[ 'do doSeqBracketed[ '{ null[ doSeqItem[ doExpr[ a ] null[ '; ] ] doSeqItem[ doExpr[ b ] null[ ] ] ] '} ] ]" wordless-value -> true }T

\ ---- Values that choose. The names of the pattern are known up to then-else, those of catch: up to ]try.
T{ s" termIfLet[ 'if 'let app[ f null[ double ] ] ': x 'then double 'else y ]" s" x if:[ f double $ ] double y then-else" term
   s" termTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] ] ] null[ doCatch[ 'catch double null[ ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ double ] null[ ] ] ] ] ] ] null[ ] ]"
   s" try[ x do-run catch: double double do-run ]try" term
   s" unsafe[ 'unsafe app[ f null[ x ] ] ]" s" f x $ unsafe_" term -> true true true }T
\ finally, two catches, and a type behind the name have no words.
T{ s" termTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] ] ] null[ ] null[ doFinally[ 'finally doSeqIndent[ null[ doSeqItem[ doExpr[ y ] null[ ] ] ] ] ] ] ]" wordless-value
   s" termTry[ 'try doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] ] ] null[ doCatch[ 'catch e null[ ': y ] '=> doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] ] ] ] ] null[ ] ]" wordless-value -> true true }T
.( tests/text/action-words.fs: all tests passed) cr bye
