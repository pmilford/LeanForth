\ Unit tests of src/lib/module.fs: the search-order words, a module's private
\ word list, and words defined or texts evaluated in a word list other than the
\ current one (named-in and evaluate-in, moved here from src/il/decls.fs and
\ src/rt/words.fs by the re-check of slice S1, 2026-12-19): each gives back the
\ compilation word list it found (evaluate-in's THROW leaves it changed: the
\ caller's CATCH restores it).
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/module.fs

wordlist constant spare
\ The search order's depth and its first word list.
: order# ( -- n ) get-order dup >r 0 ?do drop loop r> ;
: first-wid ( -- wid ) get-order swap >r 1- 0 ?do drop loop r> ;
\ Whether a name is in the spare list, and its value run.
: in-spare? ( c-addr u -- flag ) spare search-wordlist dup if nip then 0<> ;
: run-spare ( c-addr u -- i*x ) spare search-wordlist drop execute ;
order# constant n0
\ order+ searches a word list first; order- takes it off again.
T{ spare order+ order# first-wid order- order# -> n0 1+ spare n0 }T
\ module-open compiles into the private list and searches it; module-close undoes both.
: opened ( -- current-was-spare? first-was-spare? )
  spare module-open get-current spare = first-wid spare = rot module-close ;
T{ get-current opened rot get-current = order# -> true true true n0 }T
\ named-in: a word of a given name in a given list, made by any defining word, the
\ current list kept.
T{ get-current 7 s" seven" spare ' constant named-in get-current = -> true }T
T{ s" seven" run-spare s" seven" get-current search-wordlist -> 7 0 }T
T{ s" cell-9" spare ' create named-in 9 , s" cell-9" run-spare @ -> 9 }T
T{ s" double-it" spare ' : named-in 2* ; 21 s" double-it" run-spare -> 42 }T
\ evaluate-in: the text's definitions go to the list; the current list is given back.
T{ get-current s" : three ( -- n ) 3 ;" spare evaluate-in get-current = -> true }T
T{ s" three" run-spare s" three" get-current search-wordlist -> 3 0 }T
T{ s" 5 6 +" spare evaluate-in s" four" in-spare? -> 11 false }T
\ Malformed input: an empty text evaluates to nothing; an unknown word THROWs, and the
\ caller's CATCH gives back the depth.
T{ s" " spare evaluate-in -> }T
: wrong ( -- code ) get-current >r s" no-such-word-here" spare ['] evaluate-in catch
  nip nip nip r> set-current ;
T{ wrong 0<> get-current spare = -> true false }T
cr .( src/lib/module.fs: all tests passed) cr
bye
