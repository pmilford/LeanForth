\ Unit tests of src/text/grammar-words.fs, from Lean's trees written as text (trees.fs):
\ macro, elab, their rules and simproc_decl, and what of them has no words.
include ./trees.fs

\ ---- macro and elab: the pattern as in the file, the value with the names of x:term.
T{ s\" macro[ null[ ] null[ ] attrKind[ null[ ] ] 'macro null[ ] null[ ] null[ ] null[ macroArg[ null[ ] str[ '\"a\" ] ] macroArg[ null[ x '~: ] cat[ ~term ] ] ] macroTail[ ': term '=> macroRhs[ x ] ] ]"
   s\" macro \"a\" x:term : term := x end macro" becomes
   s\" elab[ null[ ] null[ ] attrKind[ null[ ] ] 'elab null[ ] null[ ] null[ ] null[ macroArg[ null[ ] str[ '\"a\" ] ] ] elabTail[ ': term null[ '<= two ] '=> two ] ]"
   s\" elab \"a\" : term <= two := two end elab" becomes -> true true }T
T{ s\" elab[ null[ ] null[ ] attrKind[ null[ ] ] 'elab null[ ] null[ ] null[ ] null[ macroArg[ null[ ] str[ '\"a\" ] ] ] elabTail[ ': term null[ ] '=> two ] ]"
   s\" elab \"a\" : term := ' two end elab" becomes -> true }T
\ Only <= names the type that is expected: the second part of a value does not.
T{ s\" elab[ null[ ] null[ ] attrKind[ null[ ] ] 'elab null[ ] null[ ] null[ ] null[ macroArg[ null[ ] str[ '\"a\" ] ] ] elabTail[ ': term null[ ] '=> app[ x null[ one ] ] ] ]"
   s\" elab \"a\" : term := x ' one $ end elab" becomes -> true }T

\ ---- macro_rules and elab_rules.
T{ s" macro_rules[ null[ ] null[ ] attrKind[ null[ ] ] 'macro_rules null[ ] matchAlts[ null[ matchAlt[ '| null[ null[ one ] ] '=> two ] ] ] ]"
   s\" macro_rules\n  | ' one => ' two\nend macro_rules" becomes -> true }T

\ ---- simproc_decl; an arrow or a set before the name has no words.
T{ s" command_Simproc_decl_(_):=_[ null[ ] 'simproc_decl foo '( one ') ': two ]" s\" simproc_decl foo\n  ' one := ' two end foo" becomes
   s" command__Simproc__[_]_(_):=_[ null[ ] attrKind[ null[ ] ] 'simproc null[ '↓ ] null[ ] foo '( one ') ': two ]" wordless -> true true }T

\ ---- initialize, with a name and without.
T{ s" initialize[ declModifiers[ null[ ] ] initializeKeyword[ 'initialize ] null[ two typeSpec[ ': one ] '← ] doSeqIndent[ null[ doSeqItem[ doExpr[ two ] null[ ] ] ] ] ]"
   s\" initialize two\n  ' one ←\n  two do-run\nend two" becomes
   s" initialize[ declModifiers[ null[ ] ] initializeKeyword[ 'builtin_initialize ] null[ ] doSeqIndent[ null[ doSeqItem[ doExpr[ x ] null[ ] ] doSeqItem[ doExpr[ y ] null[ ] ] ] ] ]"
   s\" builtin_initialize _\n  x do-run\n  y do-run\nend builtin_initialize" becomes -> true true }T
.( tests/text/grammar-words.fs: all tests passed) cr bye
