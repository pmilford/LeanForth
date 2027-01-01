\ Unit tests of what the converter writes for programs, from Lean's trees written as text
\ (trees.fs): term-words.fs (texts, characters, names as data, nat_lit, Q( ) and q( )), #[ ] of
\ words.fs, and the commands syntax, opaque, register_option and COMMAND[[ ]] of sign-words.fs.
include ./trees.fs

\ ---- Values.
T{ s\" str[ '\"a\" ]" s\" \"a\"" term  s\" str[ 'r\"a\" ]" s\" lean[ r\"a\" ]lean" term  s" char[ ''c' ]" s" 'c'" term
   s" quotedName[ name[ '`a.b ] ]" s" `a.b" term  s" doubleQuotedName[ '` '~` ~a.b ]" s" ``a.b" term
   s" quotedName[ name[ '`a+ ] ]" s" lean[ `a+ ]lean" term -> true true true true true true }T
T{ s" rawNatLit[ 'nat_lit num[ '1 ] ]" s" 1 nat_lit" term  s" app[ one null[ rawNatLit[ 'nat_lit num[ '1 ] ] ] ]" s" 1 nat_lit one" term -> true true }T
T{ s" term#[_,][ '#[ null[ ] '] ]" s" #[ ]" term  s\" term#[_,][ '#[ null[ str[ '\"a\" ] ', app[ one null[ x ] ] ] '] ]" s\" #[ \"a\" x one ]" term
   -> true true }T

\ ---- Q( ) and q( ): a variable outside is no name in them, and is one again behind them.
T{ s" termQ(__)_1[ 'Q( app[ one null[ antiquot[ '$ null[ ] ~a null[ ] ] ] ] null[ ] ') ]" s" Q( $a one )" term
   s" termQ(__)[ 'q( num[ '1 ] null[ typeSpec[ ': two ] ] ') ]" s" q( 1 ' two : )" term -> true true }T
T{ s" fun[ 'fun basicFun[ null[ one ] null[ ] '=> termQ(__)_1[ 'Q( app[ one null[ x ] ] null[ ] ') ] ] ]" s" var: one Q( x one ) fun" term
   s" fun[ 'fun basicFun[ null[ one ] null[ ] '=> app[ x null[ termQ(__)_1[ 'Q( one null[ ] ') ] one ] ] ] ]" s" var: one x Q( ' one ) $ one $ fun" term -> true true }T
\ (Also when a part of it has no words.)
T{ s" fun[ 'fun basicFun[ null[ one ] null[ ] '=> app[ x null[ termQ(__)_1[ 'Q( k[ a 'b c 'd ] null[ ] ') ] one ] ] ] ]"
   s" var: one x Q( lean[ a b c d ]lean ) $ one $ fun" term -> true }T

T{ s" termQ(__)_1[ 'q( typeAscription[ '( one ': null[ x ] ') ] null[ ] ') ]" s" q( ' one x : apart )" term -> true }T

\ ---- StateRefT; one with `$` before its last part has no word.
T{ s" stateRefT[ 'StateRefT Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] app[ one null[ x ] ] ') ] y ]" s" x one y StateRefT" term -> true }T
T{ s" app[ x null[ declName[ 'decl_name% ] ] ]" s" x decl_name% $" term
   s" app[ x null[ Term.unreachable[ 'unreachable! ] ] ]" s" x unreachable! $" term -> true true }T
T{ s" stateRefT[ 'StateRefT x macroDollarArg[ '$ y ] ]" s" lean[ StateRefT x $ y ]lean" term -> true }T

\ ---- x@p; x@h:p has no word.
T{ s" namedPattern[ one '@ null[ ] x ]" s" ' one x _@_" term
   s" namedPattern[ one '@ null[ h ': ] x ]" s" lean[ one @ h : x ]lean" term -> true true }T

\ ---- syntax: its tokens as close together as in the file.
T{ s\" syntax[ null[ docComment[ '/-- 'd-/ ] ] null[ attributes[ '@[ null[ simp ] '] ] ] attrKind[ null[ 'scoped ] ] 'syntax null[ precedence[ ': '~65 ] ] null[ namedName[ '( '~name ': foo '~) ] ] null[ ] null[ atom[ str[ '\"a\" ] ] paren[ '( atom[ str[ '~\"b\" ] ] cat[ ident null[ ] ] '~) '~? ] ] ': term ]"
   s\" /-- d-/\n@[ simp ] scoped syntax :65 (name : foo) \"a\" (\"b\" ident)? : term end syntax" becomes
   s\" syntaxAbbrev[ null[ ] null[ ] 'syntax foo ': null[ atom[ str[ '\"a\" ] ] ] ]" s\" syntax foo : \"a\" end syntax" becomes
   s\" scopedNS[ null[ ] null[ ] 'scoped '[ A '] syntax[ null[ ] null[ ] attrKind[ null[ ] ] 'syntax null[ ] null[ ] null[ ] null[ atom[ str[ '\"a\" ] ] ] ': term ] ]"
   s\" scoped[ A ] syntax \"a\" : term end syntax" becomes -> true true true }T

\ ---- opaque, register_option.
: opaque-tree ( value-addr value-u -- c-addr u )
  0 buffer# !  s" declaration[ declModifiers[ ] opaque[ 'opaque declId[ f null[ ] ] declSig[ null[ ] typeSpec[ ': x ] ] " buffer+
  buffer+ s"  ] ]" buffer+  buffer buffer# @ ;
T{ s" null[ ]" opaque-tree s\" opaque f\n  x\nend f" becomes
   s" null[ declValSimple[ ':= y suffix[ null[ ] null[ ] ] null[ ] ] ]" opaque-tree s\" opaque f\n  x\n:= y\nend f" becomes -> true true }T
T{ s" registerOption[ declModifiers[ null[ ] ] 'register_option a.b ': x ':= y ]" s\" register_option a.b\n  x := y end a.b" becomes
   s" registerOption[ declModifiers[ null[ docComment[ '/-- 'd-/ ] ] ] 'register_option a.b ': x ':= y ]" s\" /-- d-/\nregister_option a.b\n  x := y end a.b" becomes
   -> true true }T

\ ---- A command without words of its own; not one that holds a program.
: held? ( stx -- flag ) children# 4 = ;   \ a double: Lean's grammar knows it otherwise
' held? is holds-lean?
T{ s" registerHint[ 'register_hint num[ '200 ] abel[ 'abel ] ]" s" register_hint[[ 200 abel ]]" becomes
   s" declareFoo[ null[ docComment[ '/-- 'd-/ ] ] attrKind[ null[ 'local ] ] 'declare_foo '[ null[ A '~, B ] '~] ]"
   s\" /-- d-/\nlocal declare_foo[[ [ A, B] ]]" becomes
   s" k[ null[ attributes[ '@[ null[ simp ] '] ] ] 'word ]" s" @[ simp ] word[[ ]]" becomes  s" k[ a b ]" wordless -> true true true true }T
\ A command's word is one token.
: word-of ( c-addr u -- stx ) 0 file# !  2>r 0 box s" k" dotted mk-empty-array 2r> atom-of array-push 1 ctor-3 ;
T{ s" run" word-of text-new ' up-to-word-out catch nip  s" run it" word-of text-new ' up-to-word-out catch nip -> 0 no-words }T
\ What stands between the brackets: a string over lines is one token too, a name with blanks as well.
T{ s\" \"a\nb\"" ' ?argument catch nip nip  s" x.y" ' ?argument catch nip nip
   s" «a b».c" ' ?argument catch nip nip  s" a b" ' ?argument catch nip nip -> 0 0 0 no-words }T
\ Nor one with a value behind := or =>, at any depth; one in round brackets is an argument.
T{ s" k[ 'mutual null[ declaration[ 'theorem a val[ ':= b ] ] ] 'end ]" wordless
   s" k[ 'elab str[ '~foo ] tail[ '=> b ] ]" wordless
   s" k[ null[ ] 'word null[ '( ~b ':= c '~) ] ]" s" word[[ (b := c) ]]" becomes -> true true true }T
T{ s" registerHint[ 'register_hint num[ '200 ] linarith[ 'linarith ] x ]" wordless -> true }T
\ (Nor one with a part that Lean left out as no tree at all.)
T{ s" k[ 'word %missing ]" wordless  s" k[ %missing 'word ]" wordless -> true true }T
.( tests/text/program-words.fs: all tests passed) cr bye
