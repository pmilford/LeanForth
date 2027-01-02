\ Unit tests of quotation-words.fs, from Lean's trees written as text (trees.fs): what the
\ converter writes for a quotation, in words or in Lean's order.
include ./trees.fs

\ ---- In words: a term, a step, two steps, and $ with a category or a row.
T{ s" quot[ '`( term_+_[ antiquot[ '$ null[ ] ~a null[ ] ] '+ one ] ') ]" s" `( $a ' one + )" term
   s" quot[ '`(tactic| tacticRfl[ 'rfl ] ') ]" s" `(tactic| by-rfl )" term
   s" quotSeq[ '`(tactic| seq1[ null[ tacticRfl[ 'rfl ] '; tacticRfl[ 'rfl ] ] ] ') ]" s\" `(tactic|\n    by-rfl\n    by-rfl\n  )" term -> true true true }T
T{ s" quot[ '`( app[ foo null[ many.antiquot_suffix_splice[ antiquot[ '$ null[ ] ~es null[ ] ] '~* ] ] ] ') ]" s" `( foo $es* $ )" term
   s" quot[ '`( antiquot[ '$ null[ ] ~a null[ '~: ~term ] ] ') ]" s" `( $a:term )" term -> true true }T
\ A variable of the program is no name in it, and is one again behind it.
T{ s" fun[ 'fun basicFun[ null[ one ] null[ ] '=> app[ x null[ quot[ '`( one ') ] one ] ] ] ]" s" var: one x `( ' one ) $ one $ fun" term -> true }T

\ ---- In Lean's order: a part without words, another category, signs that the words change.
T{ s" quot[ '`( k[ a 'b c ] ') ]" s" `[[ a b c ]]" term
   s" dynamicQuot[ '`( doElem '| k[ a 'b ] ') ]" s" `[[ doElem | a b ]]" term
   s" quot[ '`( fun[ 'fun basicFun[ null[ x ] null[ ] '↦ x ] ] ') ]" s" `[[ fun x ↦ x ]]" term
   s" quot[ '`( fun[ 'fun basicFun[ null[ x ] null[ ] '=> x ] ] ') ]" s" `( var: x x fun )" term -> true true true true }T
\ A part without words makes a picture of the innermost quotation alone; no lean[ ]lean stands in one.
T{ s" app[ x null[ quot[ '`( app[ y null[ k[ a 'b ] ] ] ') ] ] ]" s" x `[[ y a b ]] $" term
   s" app[ x null[ quot[ '`( x ') ] k[ a 'b ] ] ]" s" x `( x ) $ lean[ a b ]lean $" term -> true true }T
\ A name that a program fills in, $h or $( ), where the step has a word for a name alone.
T{ s" quot[ '`(tactic| tacticApply_At_[ 'apply x 'at antiquot[ '$h ] ] ') ]" s" `[[ tactic| apply x at $h ]]" term
   s" quot[ '`(tactic| tacticApply_At_[ 'apply x 'at one ] ') ]" s" `(tactic| x by-apply at[ one ] )" term -> true true }T
\ All of them so, once that is asked for.
T{ s" quot[ '`( x ') ]" s" `[[ x ]]" ' term in-pictures  s" quot[ '`( x ') ]" s" `( x )" term -> true true }T

\ ---- The names of one that is a pattern: those behind $, and no other.
T{ s" quot[ '`( app[ one null[ antiquot[ '$ null[ ] ~two null[ ] ] ] ] ') ]" tree-of locals# swap pattern-known  locals# over -
   s" two" variable?  s" one" variable?  3 roll names-back -> 1 true false }T
.( tests/text/quotation-words.fs: all tests passed) cr bye
