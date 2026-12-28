\ Unit tests of src/text/words.fs (a command's tree written in words), src/text/same.fs (which
\ trees say the same) and the walks over trees of src/text/tree.fs. Lean's parser is not asked:
\ the trees are written here as text, and what notations and names take is a double's. That
\ Lean reads the words back as the same tree is tested by tests/elab/elab_text.py, and by the
\ converter itself on every command.
\ The heap and objects made are not counted here; the trees are borrowed throughout.
include ./trees.fs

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
T{ s" app[ one null[ Term.paren[ '( app[ f null[ x ] ] ') ] ] ]" s" f x $ one" term
   s" app[ Term.paren[ '( app[ f null[ x ] ] ') ] null[ y ] ]" s" f x $ parens y $" term
   s" app[ Term.paren[ '( x ') ] null[ y ] ]" s" x y $" term -> true true true }T
\ A `·` that makes a function stays Lean text, a tactic's bullet of the same name does not count.
T{ s" Term.paren[ '( term_+_[ cdot[ '· ] '+ x ] ') ]" s" · x + parens" term
   s" Term.paren[ '( k[ cdot[ cdotTk[ '· ] x ] ] ') ]" s" lean[ ( · x ) ]lean" term -> true true }T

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
   s" tuple[ '( null[ cdot[ '· ] ', null[ y ] ] ') ]" s" tuple[ · y ]" term
   s" term__[_][ x '[ y '] ]" s" x y _[_]" term -> true true true true }T
\ A sign's word stands between two terms, else it is another form's.
T{ s" k[ 'inferInstanceAs '+ x ]" s" lean[ inferInstanceAs + x ]lean" term  s" termℕ[ 'ℕ ]" s" ℕ" term
   s" Term.paren[ '( typeAscription[ '( cdot[ '· ] ': null[ x ] ') ] ') ]" s" · x :" term -> true true true }T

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

\ ---- Parentheses: those that the reader puts in itself are left out; the others stand, once
\ the comparison of the two trees has missed them (here their places in the file are given,
\ behind the 10 characters of ` example :`).
: kept-at ( n1 .. nk k -- )   \ those are what the comparison missed
  compared-none 0 ?do 10 + cp cp-missing slab-push drop loop ;
: term-with ( n1 .. nk k c-addr1 u1 c-addr2 u2 -- flag )   \ c-addr1 u1 written with them
  2>r 2>r kept-at pairs-forgotten pairs-kept drop 2r> 2r> term pairs-forgotten ;
T{ 0 s" app[ Term.paren[ '( one ') ] null[ y ] ]" s" ' one y $" term-with
   1 1 s" app[ Term.paren[ '( one ') ] null[ y ] ]" s" ' one parens y $" term-with -> true true }T
T{ 1 1 s" Term.paren[ '( Term.paren[ '( x ') ] ') ]" s" x parens" term-with
   1 3 2 s" Term.paren[ '( Term.paren[ '( x ') ] ') ]" s" x parens parens" term-with
   1 1 s" app[ Term.paren[ '( app[ f null[ x ] ] ') ] null[ y ] ]" s" f x $ parens y $" term-with -> true true true }T
\ A Lean text keeps its own, asked for or not.
T{ 0 s" Term.paren[ '( k[ x y z ] ') ]" s" lean[ ( x y z ) ]lean" term-with -> true }T
\ Whether there is a new one among them: no writing twice for the same.
T{ pairs-forgotten 0 7 2 kept-at pairs-kept pairs-kept 7 9 2 kept-at pairs-kept pairs-kept 0 kept-at pairs-kept pairs-forgotten
   -> true false true false false }T

\ ---- Which trees say the same.
variable tree1
: alike ( c-addr1 u1 c-addr2 u2 -- flag ) 2swap tree-of tree1 ! tree-of tree1 @ swap same-tree? ;
T{ s" k[ x 'a ]" 2dup alike  s" k[ x ]" s" j[ x ]" alike  s" k[ x ]" s" k[ y ]" alike  s" k[ 'x ]" s" k[ x ]" alike
   s" k[ x ]" s" k[ x x ]" alike  s" k[ 'a ]" s" k[ 'b ]" alike -> true false false false false false }T
T{ s" k[ Term.paren[ '( x ') ] ]" s" k[ x ]" alike  pairs-missing nip  s" k[ Term.paren[ '( Term.paren[ '( x ') ] ') ] ]" s" k[ x ]" alike pairs-missing nip
   s" k[ Term.paren[ '( cdot[ '· ] ') ] ]" s" k[ cdot[ '· ] ]" alike  s" app[ Term.paren[ '( app[ f null[ x ] ] ') ] null[ y ] ]" s" app[ f null[ x y ] ]" alike
   -> false 1 false 2 false false }T
\ (Where the pairs stand in the first tree's file; one that only the second has is no
\ missing one, and one that both have is the same. Another node called paren is compared.)
T{ s" k[ x y ]" s" k[ Term.paren[ '( x ') ] y ]" alike pairs-missing nip
   s" k[ Term.paren[ '( x ') ] ]" 2dup alike pairs-missing nip  s" k[ Level.paren[ '( x ') ] ]" s" k[ x ]" alike pairs-missing nip
   -> false 0 true 0 false 0 }T
: missed-at ( c-addr1 u1 c-addr2 u2 -- n1 .. nk k )
  2>r tree-of tree1 ! 2r> tree-of tree1 @ swap same-tree? drop pairs-missing dup >r cells bounds ?do i @ cell +loop r> ;
T{ s" k[ x Term.paren[ '( Term.paren[ '( x ') ] ') ] ]" s" k[ x x ]" missed-at -> 3 5 2 }T
\ What means the same is said: the arrow, `;` for a new line, a pattern's parentheses.
T{ s" k[ x ]" 2dup alike other-signs?  s" k[ rcasesPat.paren[ '( x ') ] ]" s" k[ x ]" alike other-signs?
   s" k[ rcasesPat.paren[ '( x ') ] ]" 2dup alike other-signs? -> true false true true true false }T
T{ s" k[ '; ]" s" k[ null[ ] ]" alike other-signs?  s" k[ 'a ]" s" k[ null[ ] ]" alike other-signs? -> true true false false }T
T{ s" k[ '=> ]" s" k[ '↦ ]" alike other-signs?  s" k[ '=> ]" s" k[ '→ ]" alike other-signs? -> true true false false }T
: ∀1 ( -- c-addr u ) s" forall[ '∀ null[ x y ] null[ typeSpec[ ': A ] ] ', p ]" ;
T{ ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': A ] null[ ] ') ] ] null[ ] ', p ]" alike other-signs? and
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': B ] null[ ] ') ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x z ] null[ ': A ] null[ ] ') ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': A ] null[ ] ') ] ] null[ ] ', q ]" alike
   ∀1 s" forall[ '∀ null[ implicitBinder[ '{ null[ x y ] null[ ': A ] '} ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ x y ] null[ ] ', p ]" alike -> true false false false false false }T
\ (Two groups of variables that are both of another form are not the same for that.)
T{ s" forall[ '∀ null[ x ] null[ ] ', p ]" s" forall[ '∀ null[ y ] null[ ] ', p ]" alike -> false }T
T{ s" basicFun[ null[ x y ] null[ typeSpec[ ': A ] ] '=> p ]" s" basicFun[ null[ typeAscription[ '( app[ x null[ y ] ] ': null[ A ] ') ] ] null[ ] '↦ p ]" alike
   s" k[ '∃ explicitBinders[ unbracketedExplicitBinders[ null[ binderIdent[ x ] ] null[ ': A ] ] ] ', p ]"
   s" k[ '∃ explicitBinders[ null[ bracketedExplicitBinders[ '( null[ binderIdent[ x ] ] ': A ') ] ] ] ', p ]" alike -> true true }T
T{ 0 box 0 box same-tree? 0 box s" x" tree-of same-tree? -> true false }T

\ ---- The variables and brackets of one command are not the next one's.
T{ s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ one ] null[ typeSpec[ ': one ] ] ] declValSimple[ ': one suffix[ ] null[ ] ] ] ]"
   s\" example\n  var: one\n  one\n:= one\nend example" becomes  s" one" s" ' one" term -> true true }T
.( tests/text/words.fs: all tests passed) cr bye
