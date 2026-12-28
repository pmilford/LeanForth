\ Unit tests of src/text/words.fs (a command's tree written in words), src/text/same.fs (which
\ trees say the same) and the walks over trees of src/text/tree.fs. Lean's parser is not asked:
\ the trees are written here as text, and what notations and names take is a double's. That
\ Lean reads the words back as the same tree is tested by tests/elab/elab_text.py, and by the
\ converter itself on every command.
\ The heap and objects made are not counted here; the trees are borrowed throughout.
include ../bridge/support.fs
require ../../src/load/elab.fs
lf-il order+  lf-il-private order+  lf-rt-hooks order+  lf-bridge order+  lf-bridge-private order+
lf-text order+  lf-text-private order+
wordlist dup order+ set-current   \ the test's own names first
include ./same-leaf.fs
bridge-bind
: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;

\ ---- A tree written as text: kind[ child ... ], 'x for the atom x, and any other word an
\ identifier. #x is a comment --x on a line of its own: it stands in the file and not in the
\ tree. The file is the leaves with a blank between them; `~` before a leaf leaves the blank out.
create file 4000 allot   variable file#
: file+ ( c-addr u -- ) tuck file file# @ + swap move file# +! ;
: file$ ( -- c-addr u ) file file# @ ;
variable left   variable left#
: input! ( c-addr u -- ) left# ! left ! ;
: token$ ( -- c-addr u )   \ the next, or nothing
  left @ left# @ lfa-token-of 2dup + left @ - dup negate left# +! left +! ;
: substring ( from to -- x ) {: from to :} file$ mk-string from box to box 0 ctor-3 ;
: info-of ( from to -- info ) {: from to :} from from substring from box to to substring to box 0 4 0 ctor-n ;
: placed-text ( c-addr u -- from to )   \ into the file
  2dup s" ~" string-prefix? if 1 /string else s"  " file+ then
  file# @ >r file+ r> file# @ ;
: atom-of ( c-addr u -- stx )
  2dup placed-text info-of -rot 2dup s" ~" string-prefix? 1 and /string mk-string 2 ctor-2 ;
: ident-of ( c-addr u -- stx )
  2dup placed-text {: a u from to :}
  from to info-of  from to substring  a u s" ~" string-prefix? if a 1+ u 1- else a u then dotted
  0 box 3 4 0 ctor-n ;
: tree ( -- stx )   \ of the input's next word, or 0 at a ]
  token$ {: a u :}
  u 0= abort" the tree ends early"
  a u s" ]" is= if 0 exit then
  a u s" #" string-prefix? if s\" \n--" file+ a 1+ u 1- file+ s\" \n" file+ recurse exit then
  a u s" '" string-prefix? if a 1+ u 1- atom-of exit then
  a u s" [" text-ends? 0= if a u ident-of exit then
  a u 1- dotted mk-empty-array begin recurse dup while array-push repeat drop
  2>r 0 box 2r> 1 ctor-3 ;
: tree-of ( c-addr u -- stx ) 0 file# !  input! tree ;

\ ---- The doubles.
: takes-double ( c-addr u -- n ) {: a u :}
  a u s" one" is= if 1 exit then  a u s" two" is= if 2 exit then  a u s" none" is= if 0 exit then
  a u s" both" is= if takes-two exit then  takes-unknown ;
' takes-double is takes-of
: sign-double ( c-addr u -- level left right true | false ) {: a u :}
  a u s" +" is= if 65 65 66 true exit then  a u s" =" is= if 50 51 51 true exit then
  a u s" →" is= if 25 0 25 true exit then  a u s" ×" is= if 35 36 35 true exit then  false ;
' sign-double is sign-of
: levels-double ( c-addr u -- level true | false ) {: a u :}
  rd rd-levels slab-clear
  a u s" ‖_‖" is= a u s" term¬_" is= or a u s" ⁻¹" is= or if 0 level+ 99 true exit then
  a u s" ∅" is= a u s" one" is= or if 99 true exit then
  a u s" termIfThenElse" is= if 0 level+ 0 level+ 0 level+ 9 true exit then  false ;
' levels-double is levels-of

\ ---- What a command becomes.
: written ( c-addr u -- c-addr' u' flag )
  tree-of text-new file$ command-words >r text-made r> ;
: becomes ( tree-addr tree-u c-addr u -- flag )
  2>r written if 2dup 2r> is= dup 0= if >r type cr r> else nip nip then
  else 2drop 2r> 2drop false then ;
: wordless ( c-addr u -- flag ) written nip nip 0= ;
\ A term as the statement of an example.
create buffer 4000 allot   variable buffer#
: buffer+ ( c-addr u -- ) tuck buffer buffer# @ + swap move buffer# +! ;
: example-of ( c-addr u -- c-addr' u' )
  0 buffer# !  s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ ] null[ typeSpec[ ': " buffer+
  buffer+  s"  ] ] ] declValSimple[ ': 'x suffix[ ] null[ ] ] ] ]" buffer+  buffer buffer# @ ;
: line-of ( c-addr u k -- c-addr' u' )   \ the k-th line, without blanks around it
  0 ?do 2dup text-line-end + /string loop  2dup text-line-end drop nip lfa-trim ;
: term ( term-addr term-u c-addr u -- flag )
  2>r example-of written 0= if 2drop 2r> 2drop false exit then
  s\" \n:=" 2over 2swap search nip nip drop
  s" example" nip /string  2dup s\" \n:=" search 2drop 2 pick - nip lfa-trim
  2dup 2r> is= dup 0= if >r type cr r> else nip nip then ;

\ ---- Names: a tick where the reader would take values.
T{ s" x" s" x" term  s" none" s" none" term  s" two" s" ' two" term  s" both" s" ' both" term
   s" fun" s" ' fun" term -> true true true true true }T
T{ s" x+" s" lean[ x+ ]lean" term -> true }T
\ Arguments before the name, as many as it takes; each other one with a $.
T{ s" app[ one null[ x ] ]" s" x one" term  s" app[ two null[ x y z ] ]" s" x y two z $" term
   s" app[ two null[ x ] ]" s" ' two x $" term  s" app[ f null[ x y ] ]" s" f x $ y $" term
   s" app[ both null[ x ] ]" s" ' both x $" term -> true true true true true }T
T{ s" app[ two null[ x namedArgument[ '( n ': y ') ] ] ]" s" ' two x $ y named: n $" term -> true }T
\ Parentheses go, but around a function that has arguments.
T{ s" app[ one null[ paren[ '( app[ f null[ x ] ] ') ] ] ]" s" f x $ one" term
   s" app[ paren[ '( app[ f null[ x ] ] ') ] null[ y ] ]" s" f x $ parens y $" term
   s" app[ paren[ '( x ') ] null[ y ] ]" s" x y $" term -> true true true }T
\ A `·` that makes a function stays Lean text, a tactic's bullet of the same name does not count.
T{ s" paren[ '( term_+_[ cdot[ '· ] '+ x ] ') ]" s" lean[ ( · + x ) ]lean" term
   s" paren[ '( k[ cdot[ cdotTk[ '· ] x ] ] ') ]" s" lean[ · x ]lean" term -> true true }T

\ ---- Signs, notations, other terms.
T{ s" term_+_[ x '+ term_=_[ y '= z ] ]" s" x y z = +" term  s" term_?_[ x '? y ]" s" lean[ x ? y ]lean" term
   s" term‖_‖[ '‖ x '‖ ]" s" x ‖_‖" term  s" term¬_[ '¬ x ]" s" x ¬" term  s" term_⁻¹[ x '⁻¹ ]" s" x ⁻¹" term
   s" term∅[ '∅ ]" s" ∅" term  s" termIfThenElse[ 'if x 'then y 'else z ]" s" x y z if_then_else_" term
   -> true true true true true true true }T
T{ s" term‖_‖[ '‖ null[ x ] '‖ ]" s" lean[ ‖ x ‖ ]lean" term  s" term‖_‖[ '‖ x y '‖ ]" s" lean[ ‖ x y ‖ ]lean" term
   -> true true }T
T{ s" num[ '12 ]" s" 12" term  s" num[ '0x1 ]" s" lean[ 0x1 ]lean" term  s" hole[ '_ ]" s" _" term
   s" type[ 'Type null[ ] ]" s" Type" term  s" type[ 'Type null[ u ] ]" s" u Type" term
   s" sort[ 'Sort null[ num[ '1 ] ] ]" s" lean[ Sort 1 ]lean" term  s" termType*[ 'Type* ]" s" Type*" term
   -> true true true true true true true }T
T{ s" anonymousCtor[ '⟨ null[ x ', y ] '⟩ ]" s" << x y >>" term  s" anonymousCtor[ '⟨ null[ ] '⟩ ]" s" << >>" term
   s" term[_][ '[ null[ x ', y ', z ] '] ]" s" [ x y z ]" term
   s" choice[ term{_}[ '{ null[ x ] '} ] structInst[ x ] ]" s" set[ x ]" term
   s" choice[ k[ x ] j[ x ] ]" s" lean[ x x ]lean" term -> true true true true true }T
T{ s" typeAscription[ '( x ': null[ y ] ') ]" s" x y :" term  s" typeAscription[ '( x ': null[ ] ') ]" s" lean[ ( x : ) ]lean" term
   s" proj[ x '. fieldIdx[ '1 ] ]" s" x .1" term  s" explicit[ '@ ~f ]" s" @f" term -> true true true true }T

T{ s" explicitUniv[ one '~.{ '~u '~} ]" s" ' one.{u}" term  s" app[ explicitUniv[ one '~.{ '~u '~} ] null[ x ] ]" s" x one.{u}" term
   s" explicitUniv[ one '~.{ '~u ', 'v '~} ]" s" lean[ one.{u , v} ]lean" term -> true true true }T
T{ s" dotIdent[ '. ~refl ]" s" ' .refl" term  s" app[ dotIdent[ '. ~refl ] null[ x ] ]" s" ' .refl x $" term -> true true }T
T{ s" tuple[ '( null[ x ', null[ y ', z ] ] ') ]" s" tuple[ x y z ]" term  s" tuple[ '( null[ ] ') ]" s" tuple[ ]" term
   s" tuple[ '( null[ cdot[ '· ] ', null[ y ] ] ') ]" s" lean[ ( · , y ) ]lean" term
   s" term__[_][ x '[ y '] ]" s" x y _[_]" term -> true true true true }T
\ A sign's word stands between two terms, else it is another form's.
T{ s" k[ 'inferInstanceAs '+ x ]" s" lean[ inferInstanceAs + x ]lean" term  s" termℕ[ 'ℕ ]" s" ℕ" term
   s" paren[ '( typeAscription[ '( cdot[ '· ] ': null[ x ] ') ] ') ]" s" lean[ ( · : x ) ]lean" term -> true true true }T

\ A notation that reads as a name does, where the library has no such name that takes values.
T{ s" termnone[ 'none ]" s" none" term  s" termone[ 'one ]" s" lean[ one ]lean" term -> true true }T

\ ---- Variables: hidden library names inside, not behind.
T{ s" fun[ 'fun basicFun[ null[ one ] null[ ] '=> one ] ]" s" var: one one fun" term
   s" term_+_[ fun[ 'fun basicFun[ null[ one ] null[ ] '=> x ] ] '+ one ]" s" var: one x fun ' one +" term
   s" fun[ 'fun basicFun[ null[ x hole[ '_ ] ] null[ ] '=> x ] ]" s" var:[ x _ ] x fun" term -> true true true }T
T{ s" fun[ 'fun basicFun[ null[ x y ] null[ typeSpec[ ': A ] ] '=> x ] ]" s" A explicit:[ x y ] x fun" term
   s" fun[ 'fun basicFun[ null[ x typeAscription[ '( y ': null[ A ] ') ] ] null[ ] '=> x ] ]"
   s" var: x A explicit: y x fun fun" term
   s" fun[ 'fun basicFun[ null[ anonymousCtor[ x ] ] null[ ] '=> x ] ]" s" lean[ fun x => x ]lean" term
   s" fun[ 'fun matchAlts[ x ] ]" s" lean[ fun x ]lean" term  s" fun[ 'λ basicFun[ null[ x ] null[ ] '=> x ] ]" s" lean[ λ x => x ]lean" term
   -> true true true true true }T
T{ s" fun[ 'fun basicFun[ null[ x ] null[ ] '=> fun[ 'fun basicFun[ null[ y ] null[ ] '=> x ] ] ] ]" s" var: x var: y x fun apart fun" term
   -> true }T
T{ s" forall[ '∀ null[ implicitBinder[ '{ null[ x ] null[ ': A ] '} ] instBinder[ '[ null[ ] C '] ] instBinder[ '[ null[ i ': ] D '] ] ] null[ ] ', x ]"
   s" A implicit: x C instance: _ D instance: i x ∀ ∀ ∀" term
   s" forall[ '∀ null[ strictImplicitBinder[ '⦃ null[ x y ] null[ ] '⦄ ] ] null[ ] ', x ]" s" _ strict-implicit:[ x y ] x ∀" term
   -> true true }T
T{ s" term∃_,_[ '∃ explicitBinders[ unbracketedExplicitBinders[ null[ binderIdent[ x ] ] null[ ': A ] ] ] ', x ]" s" A explicit: x x ∃" term
   s" term∃_,_[ '∃ explicitBinders[ null[ bracketedExplicitBinders[ '( null[ binderIdent[ x ] ] ': A ') ] bracketedExplicitBinders[ '( null[ binderIdent[ y ] ] ': B ') ] ] ] ', x ]"
   s" A explicit: x B explicit: y x ∃ ∃" term  s" term∃_,_[ '∃ x ', x ]" s" lean[ ∃ x , x ]lean" term -> true true true }T
T{ s" term∀__,_[ '∀ binderIdent[ x ] binderPred∈_[ '∈ s ] ', x ]" s" s ∈: x x ∀" term
   s" term∀__,_[ '∀ binderIdent[ x ] binderPred?_[ '? s ] ', x ]" s" lean[ ∀ x ? s , x ]lean" term -> true true }T
T{ s" arrow[ x '→ y ]" s" x y →" term  s" depArrow[ explicitBinder[ '( null[ x ] null[ ': A ] null[ ] ') ] '→ x ]" s" A explicit: x x →" term
   s" depArrow[ explicitBinder[ '( null[ x ] null[ ': A ] null[ ':= y ] ') ] '→ x ]" s" lean[ ( x : A := y ) → x ]lean" term -> true true true }T
T{ s" term{_:_//_}[ '{ x null[ ] '// x '} ]" s" var: x x {_//_}" term  s" term{_:_//_}[ '{ x null[ ': A ] '// x '} ]" s" A explicit: x x {_//_}" term
   s" setBuilder[ '{ extBinder[ binderIdent[ x ] null[ ] ] '| x '} ]" s" var: x x {_|_}" term
   s" setBuilder[ '{ extBinder[ binderIdent[ x ] null[ group[ ': A ] ] ] '| x '} ]" s" A explicit: x x {_|_}" term
   s" setBuilder[ '{ extBinder[ binderIdent[ x ] null[ binderPred∈_[ '∈ s ] ] ] '| x '} ]" s" s ∈: x x {_|_}" term -> true true true true true }T

\ ---- Declarations.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ explicitBinder[ '( null[ x ] null[ ': A ] null[ ] ') ] y ] typeSpec[ ': B ] ] declValSimple[ ': t suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  A explicit: x\n  var: y\n  B\n:= ' t\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ null[ docComment[ '/-- 'd-/ ] ] null[ attributes[ '@[ null[ simp ', k[ a b ] ] '] ] ] null[ private[ 'private ] ] ] definition[ 'def declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] declValSimple[ ': x suffix[ ] null[ ] ] null[ ] ] ]"
   s\" /-- d-/\n@[ simp lean[ a b ]lean ] private def t\n:= x\nend t" becomes -> true }T
T{ s" lemma[ declModifiers[ ] group[ 'lemma declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" s\" lemma t\n  B\n:= x\nend t" becomes
   s" declaration[ declModifiers[ ] instance[ attrKind[ null[ ] ] 'instance null[ ] null[ declId[ i null[ ] ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" s\" instance i\n  B\n:= x\nend i" becomes
   s" declaration[ declModifiers[ ] instance[ attrKind[ null[ ] ] 'instance null[ ] null[ ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" s\" instance _\n  B\n:= x\nend instance" becomes
   -> true true true }T
\ What has no words: the whole command.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValEqns[ x ] ] ]" wordless
   s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ u ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" wordless
   s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ y ] null[ ] ] ] ]" wordless
   s" declaration[ declModifiers[ ] definition[ 'def declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] declValSimple[ ': x suffix[ ] null[ ] ] null[ z ] ] ]" wordless
   s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ explicitBinder[ '( null[ x ] null[ ': A ] null[ ':= y ] ') ] ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" wordless
   s" declaration[ declModifiers[ null[ ] null[ ] null[ k[ 'local ] ] ] theorem[ x ] ]" wordless
   s" declaration[ declModifiers[ ] structure[ x ] ]" wordless  s" macro[ x ]" wordless
   s" declaration[ declModifiers[ ] instance[ attrKind[ null[ 'local ] ] 'instance null[ ] null[ ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" wordless
   -> true true true true true true true true true }T

\ ---- Other commands.
T{ s" namespace[ 'namespace A.B ]" s" namespace A.B" becomes  s" section[ sectionHeader[ null[ ] ] 'section null[ ] ]" s" section _" becomes
   s" section[ sectionHeader[ null[ 'public ] ] 'section null[ s ] ]" s" public section s" becomes  s" end[ 'end null[ ] ]" s" end _" becomes
   s" end[ 'end null[ A ] ]" s" end A" becomes -> true true true true true }T
T{ s" open[ 'open openSimple[ null[ A ] ] ]" s" open A" becomes  s" open[ 'open openSimple[ null[ A B ] ] ]" s" open[ A B ]" becomes
   s" open[ 'open openScoped[ 'scoped null[ A ] ] ]" wordless  s" universe[ 'universe null[ u v ] ]" s" universe[ u v ]" becomes
   s" variable[ 'variable null[ explicitBinder[ '( null[ x ] null[ ] null[ ] ') ] ] ]" s\" variable\n  _ explicit: x\nend variable" becomes
   -> true true true true true }T

\ ---- Comments: before the line whose text they stood in or after, or in the Lean text.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] #a declSig[ null[ y ] typeSpec[ ': #b B ] ] declValSimple[ ': #c term_+_[ x '+ #d y ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  \\ a\n  var: y\n  \\ b\n  B\n\\ c\n:= x y +\n\\ d\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': k[ x #d y ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  B\n:= lean[\n                 x\n--d\n y\n  ]lean\nend t" becomes -> true }T
\ Two readings of one text, whose tokens come twice: its comment is written once.
: twice-read ( -- stx )   \ choice[ k[ x #a y ] k[ x y ] ], both at one place
  s" k[ x #a y ]" tree-of dup counted {: k k' :}
  0 box s" choice" dotted mk-empty-array k array-push k' array-push 1 ctor-3 ;
T{ twice-read file$ wording-ready comments-noted ww ww-comments slab-count -> 1 }T
T{ s" namespace[ 'namespace #a A ]" s\" namespace A\n\\ a\n" becomes -> true }T
\ A long statement goes on over several lines, none over 96 characters wide.
: many ( n -- c-addr u )   \ f applied to that many arguments
  0 buffer# !  s" namespace[ 'namespace " buffer+  0 ?do s" argument " buffer+ loop  s" ]" buffer+
  buffer buffer# @ ;
: wider ( n c-addr u -- n' ) utf8-count max ;
: line# ( n c-addr u -- n' ) 2drop 1+ ;
: over-lines ( n xt -- n' ) 0 -rot swap many tree-of text-new 0 fresh-line ['] leaf-out swap leaves-each text-made rot lines-each ;
T{ 25 ' wider over-lines 25 ' line# over-lines -> 90 3 }T

\ ---- What else has no words: a kind without a name, one whose word is another's or not known,
\ three terms side by side, a word of the text's own for a sign. A name that is such a word.
T{ s" [ x ]" s" lean[ x ]lean" term  s" termfun[ 'fun ]" s" lean[ fun ]lean" term
   s" term@@_[ '@@ x ]" s" lean[ @@ x ]lean" term  s" k[ x y z ]" s" lean[ x y z ]lean" term
   s" k[ x 'fun y ]" s" lean[ x fun y ]lean" term -> true true true true true }T
T{ s" app[ fun null[ x ] ]" s" ' fun x $" term -> true }T
\ `by` alone in its line says nothing of the lines below it.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ implicitBinder[ '{ null[ x ] null[ ': A ] '} ] ] typeSpec[ ': B ] ] declValSimple[ ': byTactic[ 'by #a x ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  A implicit: x\n  B\n:= lean[\nby\n--a\n x\n  ]lean\nend t" becomes -> true }T
T{ s" null[ ]" tree-of s" x" begins-with?  ' leaf-out 0 box leaves-each -> false }T
\ Another THROW than the writer's own goes on to the caller, out of a term and a command.
: fails ( c-addr u -- ) 77 throw ;
T{ ' fails is takes-of  s" x" example-of ' written catch nip nip  ' takes-double is takes-of -> 77 }T

\ ---- Which trees say the same.
variable tree1
: alike ( c-addr1 u1 c-addr2 u2 -- flag ) 2swap tree-of tree1 ! tree-of tree1 @ swap same-tree? ;
T{ s" k[ x 'a ]" 2dup alike  s" k[ x ]" s" j[ x ]" alike  s" k[ x ]" s" k[ y ]" alike  s" k[ 'x ]" s" k[ x ]" alike
   s" k[ x ]" s" k[ x x ]" alike  s" k[ 'a ]" s" k[ 'b ]" alike -> true false false false false false }T
T{ s" k[ paren[ '( x ') ] ]" s" k[ x ]" alike  s" k[ paren[ '( paren[ '( x ') ] ') ] ]" s" k[ x ]" alike
   s" k[ paren[ '( cdot[ '· ] ') ] ]" s" k[ cdot[ '· ] ]" alike  s" app[ paren[ '( app[ f null[ x ] ] ') ] null[ y ] ]" s" app[ f null[ x y ] ]" alike
   -> true true false false }T
T{ s" k[ '=> ]" s" k[ '↦ ]" alike  s" k[ '=> ]" s" k[ '→ ]" alike -> true false }T
: ∀1 ( -- c-addr u ) s" forall[ '∀ null[ x y ] null[ typeSpec[ ': A ] ] ', p ]" ;
T{ ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': A ] null[ ] ') ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': B ] null[ ] ') ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x z ] null[ ': A ] null[ ] ') ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': A ] null[ ] ') ] ] null[ ] ', q ]" alike
   ∀1 s" forall[ '∀ null[ implicitBinder[ '{ null[ x y ] null[ ': A ] '} ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ x y ] null[ ] ', p ]" alike -> true false false false false false }T
T{ s" basicFun[ null[ x y ] null[ typeSpec[ ': A ] ] '=> p ]" s" basicFun[ null[ typeAscription[ '( app[ x null[ y ] ] ': null[ A ] ') ] ] null[ ] '↦ p ]" alike
   s" k[ '∃ explicitBinders[ unbracketedExplicitBinders[ null[ binderIdent[ x ] ] null[ ': A ] ] ] ', p ]"
   s" k[ '∃ explicitBinders[ null[ bracketedExplicitBinders[ '( null[ binderIdent[ x ] ] ': A ') ] ] ] ', p ]" alike -> true true }T
T{ 0 box 0 box same-tree? 0 box s" x" tree-of same-tree? -> true false }T

\ ---- The variables and brackets of one command are not the next one's.
T{ s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ one ] null[ typeSpec[ ': one ] ] ] declValSimple[ ': one suffix[ ] null[ ] ] ] ]"
   s\" example\n  var: one\n  one\n:= one\nend example" becomes  s" one" s" ' one" term -> true true }T
.( tests/text/words.fs: all tests passed) cr bye
