\ Unit tests of src/text/scopes.fs (the names that earlier commands leave in scope) and
\ src/text/scope-tree.fs (which Lean's trees say), and that reader and writer take such a
\ name for a variable. Lean is not asked; the trees are text, as in words.fs.
include ./trees.fs
include ./reading.fs
:noname ( c-addr u -- flag ) s" keep" compare 0<> ; is pattern-variable?

\ ---- The names, oldest first, each with a blank behind it.
create seen 400 allot   variable seen#
: seen+ ( c-addr u -- ) tuck seen seen# @ + swap move seen# +! ;
: names-are ( c-addr u -- flag )
  0 seen# !  [: seen+ s"  " seen+ ;] scope-names-each
  seen seen# @ 2over 2over is= dup 0= if >r 2dup cr type cr r> then >r 2drop 2drop r> ;
T{ scopes-new s" " names-are  s" x" scope-name+ s" yz" scope-name+ s" x yz " names-are -> true true }T
T{ 1 scopes+ s" α" scope-name+ s" x yz α " names-are  1 scopes- s" x yz " names-are -> true true }T
\ Two opened at once, and one of them ended.
T{ 2 scopes+ s" b" scope-name+ 1 scopes- s" x yz " names-are  s" c" scope-name+ 1 scopes- s" x yz " names-are -> true true }T
\ None is open: an end too many takes nothing. The next text begins without a name.
T{ 3 scopes- s" x yz " names-are  0 scopes+ 0 scopes- s" x yz " names-are  scopes-new s" " names-are -> true true true }T
\ Many, in blocks that move.
: many ( n -- ) 0 ?do s" abcdefgh" scope-name+ loop ;
: counted-names ( -- n ) 0 [: s" abcdefgh" is= 1 and + ;] scope-names-each ;
T{ 1 scopes+ 5000 many counted-names  1 scopes- counted-names -> 5000 0 }T

\ ---- What Lean's trees say.
: noted ( c-addr u -- ) tree-of scope-noted ;
: var-one ( -- ) s" variable[ 'variable null[ explicitBinder[ '( null[ one ] null[ ': c ] null[ ] ') ] ] ]" noted ;
T{ scopes-new var-one s" one " names-are -> true }T
\ Each kind of binder; an instance without a name, a hole, and a type give none.
T{ scopes-new
   s" variable[ 'variable null[ explicitBinder[ '( null[ x y hole[ '_ ] ] null[ ': T ] null[ ] ') ] implicitBinder[ '{ null[ a ] null[ ] '} ] strictImplicitBinder[ '⦃ null[ b ] null[ ] '⦄ ] instBinder[ '[ null[ h ': ] C '] ] instBinder[ '[ null[ ] D '] ] ] ]" noted
   s" x y a b h " names-are -> true }T
T{ scopes-new s" section[ sectionHeader[ ] 'section null[ ] ]" noted var-one s" one " names-are
   s" end[ 'end null[ ] ]" noted s" " names-are -> true true }T
\ namespace A.B opens two: `end B` leaves what stood in A alone.
T{ scopes-new s" namespace[ 'namespace A ]" noted s" x" scope-name+  s" namespace[ 'namespace B.C ]" noted var-one
   s" end[ 'end null[ C ] ]" noted s" x " names-are  s" end[ 'end null[ B ] ]" noted s" x " names-are
   s" end[ 'end null[ A ] ]" noted s" " names-are -> true true true }T
T{ scopes-new s" section[ sectionHeader[ ] 'section null[ A.B ] ]" noted var-one s" end[ 'end null[ A.B ] ]" noted s" " names-are -> true }T
T{ scopes-new 1 scopes+ s" x" scope-name+ 1 scopes+ s" end[ 'end null[ A.B ] ]" noted s" " names-are -> true }T
\ Behind `in` a variable ends with its command; any other command gives no name.
T{ scopes-new s" in[ open[ 'open openSimple[ null[ A ] ] ] 'in variable[ 'variable null[ explicitBinder[ '( null[ x ] null[ ] null[ ] ') ] ] ] ]" noted
   s" include[ 'include null[ x ] ]" noted s" " names-are -> true }T

\ ---- The reader: 5 one is no value of a variable `one`.
: theorem-of-one ( -- c-addr u ) s" theorem t  a one := 1 end t" ;
: takes-it ( -- flag ) theorem-of-one s" theorem t : one a := 1" reads ;
: left-over ( -- flag ) theorem-of-one s" this value is left over" refused-with nip ;
T{ scopes-new takes-it  1 scopes+ var-one left-over
   s" theorem t  one a $ := 1 end t" s" theorem t : one a := 1" reads
   1 scopes- takes-it -> true true true true }T
\ The command's own names come behind them, and are the only ones that it is asked for.
: own-names ( -- n ) 0 [: drop 1+ ;] variables-each ;
T{ scopes-new var-one s" theorem t  a explicit: x  a explicit: y  x := 1 end t" result nip nip own-names -> text-command 2 }T
\ A quotation is a text of its own: the variable is none in it.
T{ scopes-new var-one s" def f := q( a one ) end f" s" def f := q( one a )" reads -> true }T
\ After a refusal the next command has them again.
T{ scopes-new var-one left-over left-over -> true true }T

\ Lean text before `in` may give each of its names.
T{ scopes-new s" lean[ variable (one : c) ]lean in theorem t  a one := 1 end t" s" this value is left over" refused-with nip
   s" lean[ set_option one true ]lean in theorem t  a one := 1 end t" s" set_option one true in theorem t : one a := 1" reads -> true true }T

\ ---- A pattern: its type binds nothing, and in ~q( ) only what $ takes in is bound.
: value-behind ( -- c-addr u ) s" => a one ] end f" ;
create both-texts 400 allot
: behind-pattern ( c-addr u -- c-addr' u' )   \ def f with that pattern
  0 seen# !  s" def f := match[ y | " seen+ seen+ s"  " seen+ value-behind seen+  seen seen# @ ;
: reads-on? ( c-addr u -- flag ) scopes-new behind-pattern result nip nip text-command = ;
T{ s" y" reads-on?  s" one" reads-on?  s" y  b one :" reads-on?  s" one  b :" reads-on? -> true false true false }T
\ A name that is quoted there is a value, and binds nothing; nor does the name of an argument.
T{ s" ``one" reads-on?  s" `one" reads-on?  s" ``one named: one y $" reads-on? -> true true true }T
T{ s" ~q( $b one )" reads-on?  s" ~q( $one b + )" reads-on?  s" lean[ ~q(f $one) ]lean" reads-on? -> true false false }T

\ ---- Lean text among actions: the name behind `have` or `let`, unless a colon comes first.
: behind-act ( c-addr u -- flag )
  scopes-new 0 seen# !  s" def f := do[ do-lean[ " seen+ seen+ s"  ]lean a one do-run ]do end f" seen+
  seen seen# @ result nip nip text-command = ;
:noname ( c-addr u -- flag ) s" one" compare 0<> ; is pattern-variable?   \ as a constructor
T{ s" have one := b" behind-act  s" have := one b" behind-act  s" have : one = b := c" behind-act
   s" let mut one := b" behind-act  s" let x := one" behind-act -> false true true false true }T
\ In `let some b ← e` it takes e apart and is no name; without b, or with := , it is one.
T{ s" let one b ← x" behind-act  s" let one b := x" behind-act  s" let one ← x" behind-act
   s" let one : b ← x" behind-act -> true false false false }T
T{ s" let one b := x | y" behind-act  s" let one b := match x with | y => z" behind-act
   s" let one b := {x | y}" behind-act  s" let one b : t := x | y" behind-act -> true false false false }T

\ ---- The writer.
T{ scopes-new var-one s" app[ one null[ x ] ]" s" one x $" term  scopes-new s" app[ one null[ x ] ]" s" x one" term -> true true }T
\ Of a pattern's tree it knows the names that the reader finds: none in a type, in ~q( ) those behind $.
: known ( c-addr u -- flag )   \ whether `one` is bound, and `two` is not
  tree-of slabs-ready none-taken pattern-known  s" one" variable? s" two" variable? 0= and ;
:noname ( c-addr u -- true ) 2drop true ; is pattern-variable?
T{ s" Term.typeAscription[ '( one ': null[ two ] ') ]" known  s" matcher[ '~~q( app[ two null[ antiquot[ '$ null[ ] ~one null[ ] ] ] ] ') ]" known
   s" app[ x null[ one y ] ]" known  s" app[ x null[ two one ] ]" known -> true true true false }T
T{ s" app[ x null[ doubleQuotedName[ '` '~` ~two ] one ] ]" known
   s" app[ x null[ namedArgument[ '( two ':= one ') ] ] ]" known -> true true }T
\ The letters of what has ended go too, else the next name has them in front.
T{ scopes-new s" a" scope-name+  1 scopes+ s" bbb" scope-name+ 1 scopes-  s" c" scope-name+
   s" a c " names-are -> true }T
.( tests/text/scopes.fs: all tests passed) cr bye
