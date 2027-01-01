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
\ A kind with a number: Lean's own, for a second notation, or a part of the sign.
T{ s" term_⁻¹_1[ x '⁻¹ ]" s" x _⁻¹" term -> true }T
T{ s" termx_1[ 'x_1 ]" s" x_1" term  s" termX_1[ 'x ]" s" x" term -> true true }T
\ Where the name would leave an argument out, and more is given, it has a tick.
T{ s" app[ part null[ x ] ]" s" x part" term  s" app[ part null[ x y ] ]" s" ' part x $ y $" term
   s" app[ whole null[ y ] ]" s" ' whole y $" term
   s" app[ part null[ x namedArgument[ '( n ': y ') ] ] ]" s" x part y named: n $" term -> true true true true }T
T{ s" app[ two null[ x namedArgument[ '( n ': y ') ] ] ]" s" ' two x $ y named: n $" term -> true }T
\ Parentheses go, but around a function that has arguments.
T{ s" app[ one null[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] app[ f null[ x ] ] ') ] ] ]" s" f x $ one" term
   s" app[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] app[ f null[ x ] ] ') ] null[ y ] ]" s" f x $ parens y $" term
   s" app[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] null[ y ] ]" s" x y $" term -> true true true }T
\ A `·` that makes a function stays Lean text, a tactic's bullet of the same name does not count.
T{ s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_+_[ cdot[ '· ] '+ x ] ') ]" s" · x + parens" term
   s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] k[ cdot[ cdotTk[ '· ] x ] ] ') ]" s" lean[ ( · x ) ]lean" term -> true true }T

\ ---- Signs, notations, other terms.
T{ s" term_+_[ x '+ term_=_[ y '= z ] ]" s" x y z = +" term  s" term_?_[ x '? y ]" s" lean[ x ? y ]lean" term
   s" term‖_‖[ '‖ x '‖ ]" s" x ‖_‖" term  s" term¬_[ '¬ x ]" s" x ¬" term  s" term_⁻¹[ x '⁻¹ ]" s" x ⁻¹" term
   s" term∅[ '∅ ]" s" ∅" term  s" termIfThenElse[ 'if x 'then y 'else z ]" s" x y z if_then_else_" term
   -> true true true true true true true }T
T{ s" term‖_‖[ '‖ null[ x ] '‖ ]" s" lean[ ‖ x ‖ ]lean" term  s" term‖_‖[ '‖ x y '‖ ]" s" lean[ ‖ x y ‖ ]lean" term
   -> true true }T
T{ s" num[ '12 ]" s" 12" term  s" num[ '1_0 ]" s" lean[ 1_0 ]lean" term  s" hole[ '_ ]" s" _" term
   s" type[ 'Type null[ ] ]" s" Type" term  s" type[ 'Type null[ u ] ]" s" u Type" term
   s" sort[ 'Sort null[ num[ '1 ] ] ]" s" 1 Sort" term  s" termType*[ 'Type* ]" s" Type*" term
   -> true true true true true true true }T
T{ s" anonymousCtor[ '⟨ null[ x ', y ] '⟩ ]" s" << x y >>" term  s" anonymousCtor[ '⟨ null[ ] '⟩ ]" s" << >>" term
   s" term[_][ '[ null[ x ', y ', z ] '] ]" s" [ x y z ]" term
   s" choice[ term{_}[ '{ null[ x ] '} ] structInst[ x ] ]" s" set[ x ]" term
   s" choice[ k[ x ] j[ x ] ]" s" lean[ x x ]lean" term -> true true true true true }T
T{ s" typeAscription[ '( x ': null[ y ] ') ]" s" x y :" term  s" typeAscription[ '( x ': null[ ] ') ]" s" x :)" term
   s" proj[ x '. fieldIdx[ '1 ] ]" s" x .1" term  s" explicit[ '@ ~f ]" s" @f" term -> true true true true }T
T{ s" prioLow[ 'low ]" s" low" term  s" prioDefault[ 'default ]" s" default" term -> true true }T

T{ s" explicitUniv[ one '~.{ '~u '~} ]" s" ' one.{u}" term  s" app[ explicitUniv[ one '~.{ '~u '~} ] null[ x ] ]" s" x one.{u}" term
   s" explicitUniv[ one '~.{ '~u ', 'v '~} ]" s" ' one.{u , v}" term -> true true true }T
T{ s" explicitUniv[ one '~.{ '~u #c '~} ]" s\" lean[\n           one.{u\n--c\n}\n  ]lean" term -> true }T
T{ s" dotIdent[ '. ~refl ]" s" ' .refl" term  s" app[ dotIdent[ '. ~refl ] null[ x ] ]" s" ' .refl x $" term -> true true }T
T{ s" scientific[ '2.5 ]" s" 2.5" term  s" scientific[ '1e5 ]" s" lean[ 1e5 ]lean" term -> true true }T
T{ s" type[ 'Type null[ max[ 'max null[ u addLit[ u '+ num[ '1 ] ] ] ] ] ]" s" u u 1 + max Type" term
   s" type[ 'Type null[ paren[ '( addLit[ u '+ num[ '1 ] ] ') ] ] ]" s" u 1 + parens Type" term
   s" type[ 'Type null[ max[ 'max null[ u u u ] ] ] ]" s" lean[ max u u u ]lean Type" term
   s" type[ 'Type null[ imax[ 'imax null[ u u ] ] ] ]" s" lean[ imax u u ]lean Type" term -> true true true true }T
T{ s" tuple[ '( null[ x ', null[ y ', z ] ] ') ]" s" tuple[ x y z ]" term  s" tuple[ '( null[ ] ') ]" s" tuple[ ]" term
   s" tuple[ '( null[ cdot[ '· ] ', null[ y ] ] ') ]" s" tuple[ · y ]" term
   s" term__[_][ x '[ y '] ]" s" x y _[_]" term  s" term__[_][ x null[ ] '[ y '] ]" s" x y _[_]" term
   -> true true true true true }T
T{ s" term{_}[ '{ null[ x ] '} ]" s" set[ x ]" term -> true }T
T{ s" term_⟮_,,⟯[ x '⟮ null[ x ', y ] '⟯ ]" s" x ⟮ x y ⟯" term -> true }T
T{ s" vecNotation[ '![ null[ x ', y ] '] ]" s" ![ x y ]" term
   s" vecNotation[ '! 2 '[ null[ x ] '] ]" s" lean[ ! 2 [ x ] ]lean" term -> true true }T
\ A sign with two notations: one of the readings, the one whose kind has no number.
T{ s" choice[ term_⁻¹_1[ x '⁻¹ ] term_⁻¹[ x '⁻¹ ] ]" s" x ⁻¹" term
   s" choice[ k_1[ x ] k_2[ x ] ]" s" lean[ x x ]lean" term
   s" choice[ OtherName[ '? x ] termIfThenElse[ 'if x 'then y 'else x ] ]" s" x y x if_then_else_" term
   s" choice[ termIfThenElse[ 'if x 'then y 'else x ] k[ x ] ]" s" x y x if_then_else_" term -> true true true true }T
\ A sign in a group is a sign. inferInstanceAs, with <| or without; $h of congr( ).
T{ s" term|___|[ group[ '| ] x group[ ] '| ]" s" x |_|" term
   s" inferInstanceAs[ 'inferInstanceAs '<| x ]" s" x inferInstanceAs" term
   s" inferInstanceAs[ 'inferInstanceAs x ]" s" x inferInstanceAs" term
   s" antiquot[ '$h ]" s" $h" term  s" antiquot[ '$ '( x ') ]" s" lean[ $ ( x ) ]lean" term
   s" antiquot[ '$ null[ ] other[ '( x ') ] null[ ] ]" s" lean[ $ ( x ) ]lean" term
   s" antiquot[ '$ null[ ] antiquotNestedExpr[ '( app[ one null[ x ] ] ') ] null[ ] ]" s" x one $(_)" term
   -> true true true true true true true }T
\ A sign's word stands between two terms, else it is another form's.
T{ s" k[ 'inferInstanceAs '+ x ]" s" lean[ inferInstanceAs + x ]lean" term  s" termℕ[ 'ℕ ]" s" ℕ" term
   s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] typeAscription[ '( cdot[ '· ] ': null[ x ] ') ] ') ]" s" · x :" term -> true true true }T

\ A notation that reads as a name does, where the library has no such name that takes values.
T{ s" termnone[ 'none ]" s" none" term  s" termone[ 'one ]" s" lean[ one ]lean" term -> true true }T

\ ---- Notations that bind a variable: the other operands, the variable, the body, the word.
T{ s" term⨆_,_[ '⨆ extBinders[ extBinder[ binderIdent[ y ] null[ ] ] ] ', y ]" s" var: y y ⨆" term  s" term⨆_,_[ '⨆ extBinders[ extBinder[ binderIdent[ y ] null[ group[ ': x ] ] ] ] ', y ]" s" x explicit: y y ⨆" term
   s" term⨆_,_[ '⨆ extBinders[ extBinder[ binderIdent[ y ] null[ binderPred∈_[ '∈ x ] ] ] ] ', y ]" s" x ∈: y y ⨆" term -> true true true }T
T{ s" termΘ_In_,_[ 'Θ extBinders[ extBinder[ binderIdent[ y ] null[ ] ] ] 'in x ', y ]" s" x var: y y Θin_" term -> true }T
T{ s" term∫_In_,_∂_[ '∫ extBinders[ extBinder[ binderIdent[ y ] null[ ] ] ] 'in x ', y '∂ num[ '3 ] ]" s" x 3 var: y y ∫in_∂_" term
   s" bigsum[ '∑ bigOpBinders[ bigOpBinder[ y null[ ] ] ] null[ ] ', y ]" s" var: y y ∑" term -> true true }T
\ Several variables in parentheses. Lean text: a part that need not be there, a kind that
\ nothing is known of, a word that is a name.
T{ s" term⨆_,_[ '⨆ extBinders[ extBinderCollection[ null[ extBinderParenthesized[ '( extBinder[ binderIdent[ y ] null[ ] ] ') ] ] ] ] ', y ]" s" var: y y ⨆" term
   s" term⨆_,_[ '⨆ extBinders[ extBinderCollection[ null[ extBinderParenthesized[ '( extBinder[ binderIdent[ y ] null[ group[ ': x ] ] ] ') ] extBinderParenthesized[ '( extBinder[ binderIdent[ one ] null[ ] ] ') ] ] ] ] ', y ]" s" x explicit: y var: one together y ⨆" term
   s" bigsum[ '∑ bigOpBinders[ bigOpBinder[ y null[ ] ] ] null[ with[ 'with x ] ] ', y ]" s" lean[ ∑ y with x , y ]lean" term
   s" term⨅_,_[ '⨅ extBinders[ extBinder[ binderIdent[ y ] null[ ] ] ] ', y ]" s" lean[ ⨅ y , y ]lean" term
   s" termℕ_,_[ 'ℕ extBinders[ extBinder[ binderIdent[ y ] null[ ] ] ] ', y ]" s" lean[ ℕ y , y ]lean" term -> true true true true true }T
\ A notation with such a part that binds nothing.
T{ s" term¬_[ '¬ extBinders[ extBinder[ binderIdent[ y ] null[ ] ] ] ]" s" lean[ y ]lean ¬" term -> true }T
\ The variable ends with the word: behind it y is Lean's to find.
T{ s" term_+_[ term⨆_,_[ '⨆ extBinders[ extBinder[ binderIdent[ one ] null[ ] ] ] ', one ] '+ one ]" s" var: one one ⨆ ' one +" term -> true }T

\ ---- Variables: hidden library names inside, not behind.
T{ s" fun[ 'fun basicFun[ null[ one ] null[ ] '=> one ] ]" s" var: one one fun" term
   s" term_+_[ fun[ 'fun basicFun[ null[ one ] null[ ] '=> x ] ] '+ one ]" s" var: one x fun ' one +" term
   s" fun[ 'fun basicFun[ null[ x hole[ '_ ] ] null[ ] '=> x ] ]" s" var:[ x _ ] x fun" term -> true true true }T
T{ s" fun[ 'fun basicFun[ null[ x y ] null[ typeSpec[ ': A ] ] '=> x ] ]" s" A explicit:[ x y ] x fun" term
   s" fun[ 'fun basicFun[ null[ x typeAscription[ '( y ': null[ A ] ') ] ] null[ ] '=> x ] ]"
   s" var: x A explicit: y x fun fun" term
   s" fun[ 'fun basicFun[ null[ anonymousCtor[ '⟨ null[ one ', num[ '1 ] ] '⟩ ] ] null[ ] '=> x ] ]" s" lean[ fun ⟨ one , 1 ⟩ => x ]lean" term
   s" fun[ 'fun basicFun[ null[ anonymousCtor[ '⟨ null[ one ', hole[ '_ ] ] '⟩ ] ] null[ ] '=> one ] ]" s" var: << one _ >> one fun" term
   s" fun[ 'fun basicFun[ null[ y anonymousCtor[ '⟨ null[ anonymousCtor[ '⟨ null[ x ] '⟩ ] ] '⟩ ] ] null[ ] '=> x ] ]" s" var:[ y << << x >> >> ] x fun" term
   s" fun[ 'λ basicFun[ null[ x ] null[ ] '=> x ] ]" s" lean[ λ x => x ]lean" term
   -> true true true true true true }T
T{ s" fun[ 'fun basicFun[ null[ x ] null[ ] '=> fun[ 'fun basicFun[ null[ y ] null[ ] '=> x ] ] ] ]" s" var: x var: y x fun apart fun" term
   -> true }T
T{ s" forall[ '∀ null[ implicitBinder[ '{ null[ x ] null[ ': A ] '} ] instBinder[ '[ null[ ] C '] ] instBinder[ '[ null[ i ': ] D '] ] ] null[ ] ', x ]"
   s\" A implicit: x C instance: _ D instance: i\n    x\n  ∀ ∀ ∀" term
   s" forall[ '∀ null[ strictImplicitBinder[ '⦃ null[ x y ] null[ ] '⦄ ] ] null[ ] ', x ]" s" _ strict-implicit:[ x y ] x ∀" term
   -> true true }T
T{ s" term∃_,_[ '∃ explicitBinders[ unbracketedExplicitBinders[ null[ binderIdent[ x ] ] null[ ': A ] ] ] ', x ]" s" A explicit: x x ∃" term
   s" term∃_,_[ '∃ explicitBinders[ null[ bracketedExplicitBinders[ '( null[ binderIdent[ x ] ] ': A ') ] bracketedExplicitBinders[ '( null[ binderIdent[ y ] ] ': B ') ] ] ] ', x ]"
   s" A explicit: x B explicit: y x ∃ ∃" term  s" term∃_,_[ '∃ x ', x ]" s" lean[ ∃ x , x ]lean" term -> true true true }T
T{ s" piNotation[ 'Π null[ x ] null[ ] ', x ]" s" var: x x Π" term  s" termΠ__,_[ 'Π binderIdent[ x ] binderPred∈_[ '∈ s ] ', x ]" s" s ∈: x x Π" term
   -> true true }T
T{ s" term∃!__,_[ '∃! binderIdent[ x ] binderPred∈_[ '∈ s ] ', x ]" s" s ∈: x x ∃!" term -> true }T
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
   s\" /-- d-/\n@[ simp a[[ b ]] ] private def t\n:= x\nend t" becomes -> true }T
T{ s" lemma[ declModifiers[ ] group[ 'lemma declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" s\" lemma t\n  B\n:= x\nend t" becomes
   s" declaration[ declModifiers[ ] instance[ attrKind[ null[ ] ] 'instance null[ ] null[ declId[ i null[ ] ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" s\" instance i\n  B\n:= x\nend i" becomes
   s" declaration[ declModifiers[ ] instance[ attrKind[ null[ ] ] 'instance null[ ] null[ ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" s\" instance _\n  B\n:= x\nend instance" becomes
   -> true true true }T
T{ s" declaration[ declModifiers[ ] instance[ attrKind[ null[ 'scoped ] ] 'instance null[ namedPrio[ '( 'priority ': num[ '100 ] ') ] ] null[ declId[ t null[ ] ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]"
   s\" scoped priority: 100 instance t\n  B\n:= x\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] instance[ attrKind[ null[ 'local ] ] 'instance null[ namedPrio[ '( 'priority ': k[ num[ '1 ] num[ '2 ] ] ') ] ] null[ declId[ t null[ ] ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" wordless -> true }T
\ A comment in an attribute's arguments, and a choice: one of its readings.
T{ s" declaration[ declModifiers[ null[ ] null[ attributes[ '@[ null[ attrInstance[ attrKind[ null[ ] ] k[ 'to_add x docComment[ '/-- 'c-/ ] ] ] ] '] ] ] ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]"
   s\" @[ to_add[[ x\n/-- c-/\n]] ] theorem t\n  B\n:= x\nend t" becomes -> true }T
T{ s" omit[ 'omit null[ instBinder[ '[ null[ ] A '] ] ] ]" s\" omit\n  A instance: _\nend omit" becomes
   s" omit[ 'omit null[ x y ] ]" s" omit[ x y ]" becomes  s" omit[ 'omit null[ x ] ]" s" omit[ x ]" becomes  s" omit[ 'omit null[ x instBinder[ '[ null[ ] A '] ] ] ]" s\" omit\n  var: x\n  A instance: _\nend omit" becomes -> true true true true }T
\ What has no words: the whole command.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValEqns[ matchAltsWhereDecls[ matchAlts[ null[ ] ] suffix[ y ] null[ ] ] ] ] ]" wordless
   s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ u ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" wordless
   s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ y ] null[ ] ] ] ]" wordless
   s" declaration[ declModifiers[ ] definition[ 'def declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] declValSimple[ ': x suffix[ ] null[ ] ] null[ z ] ] ]" wordless
   s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ explicitBinder[ '( null[ x ] null[ ': A ] null[ ':= y ] ') ] ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" wordless
   s" declaration[ declModifiers[ null[ ] null[ ] null[ k[ 'macro ] ] ] theorem[ x ] ]" wordless
   s" declaration[ declModifiers[ ] structure[ x ] ]" wordless  s" macro[ x ]" wordless
   s" declaration[ declModifiers[ ] instance[ attrKind[ null[ 'macro ] ] 'instance null[ ] null[ ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': x suffix[ ] null[ ] ] ] ]" wordless
   -> true true true true true true true true true }T

\ ---- Other commands.
T{ s" namespace[ 'namespace A.B ]" s" namespace A.B" becomes  s" section[ sectionHeader[ null[ ] ] 'section null[ ] ]" s" section _" becomes
   s" section[ sectionHeader[ null[ 'public ] ] 'section null[ s ] ]" s" public section s" becomes  s" end[ 'end null[ ] ]" s" end _" becomes
   s" end[ 'end null[ A ] ]" s" end A" becomes -> true true true true true }T
T{ s" open[ 'open openSimple[ null[ A ] ] ]" s" open A" becomes  s" open[ 'open openSimple[ null[ A B ] ] ]" s" open[ A B ]" becomes
   s" open[ 'open openScoped[ 'scoped null[ A ] ] ]" s" open-scoped[ A ]" becomes  s" universe[ 'universe null[ u v ] ]" s" universe[ u v ]" becomes
   s" variable[ 'variable null[ explicitBinder[ '( null[ x ] null[ ] null[ ] ') ] ] ]" s\" variable\n  _ explicit: x\nend variable" becomes
   -> true true true true true }T

T{ s" set_option[ 'set_option a.b null[ ] 'true ]" s" set_option a.b true" becomes  s" set_option[ 'set_option a.b null[ x ] 'true ]" wordless
   s" assertNotExists[ 'assert_not_exists null[ A B ] ]" s" assert_not_exists[ A B ]" becomes
   s" assertNotImported[ 'assert_not_imported null[ A ] ]" s" assert_not_imported A" becomes
   s" open[ 'open openOnly[ A '( null[ b c ] ') ] ]" s" open[ A ] only[ b c ]" becomes
   s" open[ 'open openRenaming[ A 'renaming null[ b ] ] ]" wordless -> true true true true true true }T
T{ s" alias[ declModifiers[ ] 'alias a.c ': two ]" s" alias a.c := ' two end a.c" becomes
   s" aliasLR[ declModifiers[ ] 'alias '⟨ binderIdent[ a ] ', binderIdent[ hole[ '_ ] ] '⟩ ': x ]" s" alias[ a _ ] := ' x end alias" becomes
   s" attribute[ 'attribute '[ null[ attrInstance[ attrKind[ null[ 'local ] ] simp[ 'simp ] ] ', eraseAttr[ '- ~foo ] ] '] null[ a b ] ]"
   s" attribute[ local[[ simp ]] -foo ] a b end attribute" becomes -> true true true }T
\ A command before another; one without words is Lean's text there. An attribute with a string of
\ two words is Lean's too, and one whose name is none.
\ Behind each `in` the writer knows what the reader will: which signs are open, which names.
: noted-for ( c-addr u -- signs# names# )
  written drop 2drop  0 [: og-names @ if 1+ then ;] rd rd-openings slab-each  rd rd-openings slab-count swap ;
T{ s" open[ 'open openSimple[ null[ A B ] ] ]" noted-for  s" open[ 'open openScoped[ 'scoped null[ A ] ] ]" noted-for
   s" open[ 'open openHiding[ A 'hiding null[ b ] ] ]" noted-for  s" end[ 'end null[ A ] ]" noted-for -> 2 2 1 0 0 0 0 0 }T
T{ s" in[ open[ 'open openSimple[ null[ A ] ] ] 'in end[ 'end null[ A ] ] ]" s\" open A in\nend A" becomes
   rd rd-openings slab-count
   s" in[ k[ 'omit A ] 'in end[ 'end null[ A ] ] ]" s\" lean[ omit A ]lean in\nend A" becomes
   s" in[ k[ 'omit A ] 'in k[ 'end A ] ]" wordless -> true 1 true true }T
\ The names of `variable .. in` are the second's: one takes nothing there. A string of two words is no word.
T{ s" in[ variable[ 'variable null[ explicitBinder[ '( null[ one ] null[ ] null[ ] ') ] ] ] 'in lemma[ declModifiers[ ] group[ 'lemma declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': one suffix[ ] null[ ] ] ] ] ]"
   s\" variable\n  _ explicit: one\nend variable in\nlemma t\n  B\n:= one\nend t" becomes
   s\" \"a b\"" ' ?one-token catch nip nip  s\" \"ab\"" ' ?one-token catch nip nip -> true no-words 0 }T
\ Those of another first command are its own: behind it, one is the library's.
T{ s" in[ lemma[ declModifiers[ ] group[ 'lemma declId[ s null[ ] ] declSig[ null[ explicitBinder[ '( null[ one ] null[ ': B ] null[ ] ') ] ] typeSpec[ ': B ] ] declValSimple[ ': one suffix[ ] null[ ] ] ] ] 'in lemma[ declModifiers[ ] group[ 'lemma declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': one suffix[ ] null[ ] ] ] ] ]"
   s\" lemma s\n  B explicit: one\n  B\n:= one\nend s in\nlemma t\n  B\n:= ' one\nend t" becomes -> true }T
\ The arguments of one have blanks where the file has them.
T{ s" attribute[ 'attribute '[ null[ simps[ 'simps choice[ cfg[ '+ ~r ] ] foo ] ] '] null[ a ] ]"
   s" attribute[ simps[[ +r foo ]] ] a end attribute" becomes -> true }T
T{ s" attribute[ 'attribute '[ null[ simps[ 'simps cfg[ '+ ~r ] foo ] ] '] null[ a ] ]"
   s" attribute[ simps[[ +r foo ]] ] a end attribute" becomes -> true }T
T{ s\" attribute[ 'attribute '[ null[ simps[ 'simps '\"b\" foo ] ] '] null[ a ] ]"
   s\" attribute[ simps[[ \"b\" foo ]] ] a end attribute" becomes -> true }T
T{ s" attribute[ 'attribute '[ null[ k[ '= x ] ] '] null[ a ] ]" s" attribute[ lean[ = x ]lean ] a end attribute" becomes -> true }T

\ ---- Comments: before the line whose text they stood in or after, or in the Lean text.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] #a declSig[ null[ y ] typeSpec[ ': #b B ] ] declValSimple[ ': #c term_+_[ x '+ #d y ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  \\ a\n  var: y\n  \\ b\n  B\n\\ c\n:= x y +\n\\ d\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ ] typeSpec[ ': B ] ] declValSimple[ ': k[ x #d y ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  B\n:= lean[\n                 x\n--d\n y\n  ]lean\nend t" becomes -> true }T
\ A notation that would be read as a field, .inv.
\ A word of rows.fs is that form of Lean's, not a file's with the same signs.
: own-word? ( tree-addr tree-u c-addr u -- flag )
  2>r tree-of 2r> ['] ?own-word catch dup if nip then 0= >r 2drop r> ;
T{ s" termIfThenElse[ x ]" s" if_then_else_" own-word?  s" termIf_Then_Else_[ x ]" s" if_then_else_" own-word?
   s" k[ x ]" s" _foo_" own-word? -> true false true }T
T{ text-new  s" ⁻¹" 1 known-notation?  s" .inv" 1 known-notation? -> true false }T
\ Two readings of one text, whose tokens come twice: its comment is written once.
: twice-read ( -- stx )   \ choice[ k[ x #a y ] k[ x y ] ], both at one place
  s" k[ x #a y ]" tree-of dup counted {: k k' :}
  0 box s" choice" dotted mk-empty-array k array-push k' array-push 1 ctor-3 ;
T{ twice-read file$ wording-ready comments-noted ww ww-comments slab-count -> 1 }T
T{ s" addDocString[ docComment[ '/-- 'd-/ ] 'add_decl_doc one ]" s\" /-- d-/\nadd_decl_doc one" becomes -> true }T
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
T{ 0 s" app[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] one ') ] null[ y ] ]" s" ' one y $" term-with
   1 1 s" app[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] one ') ] null[ y ] ]" s" ' one parens y $" term-with -> true true }T
T{ 1 1 s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ') ]" s" x parens" term-with
   1 3 2 s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ') ]" s" x parens parens" term-with
   1 1 s" app[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] app[ f null[ x ] ] ') ] null[ y ] ]" s" f x $ parens y $" term-with -> true true true }T
\ One whose first sign is missing is asked for by nobody.
T{ s" Term.paren[ %missing x ]" s" x" term -> true }T
\ A Lean text keeps its own, asked for or not.
T{ 0 s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] k[ x y z ] ') ]" s" lean[ ( x y z ) ]lean" term-with -> true }T
\ But for one before a field, behind which the reader puts them.
T{ s" proj[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] k[ x y z ] ') ] '. f ]" s" lean[ x y z ]lean .f" term
   s" proj[ k[ x y z ] '. f ]" s" lean[ x y z ]lean .f" term
   s" proj[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] app[ f null[ x ] ] ') ] '. f ]" s" f x $ .f" term -> true true true }T
\ Whether there is a new one among them: no writing twice for the same.
T{ pairs-forgotten 0 7 2 kept-at pairs-kept pairs-kept 7 9 2 kept-at pairs-kept pairs-kept 0 kept-at pairs-kept pairs-forgotten
   -> true false true false false }T

\ ---- Lines. A term that does not stay in its line, or ends with a row of three closing words,
\ has its parts on lines: the closing word below its opener, a sign behind its last operand or
\ below that where it took several lines, a name before its arguments.
: long$ ( -- c-addr u ) s" a_name_of_forty_characters_and_not_fewer" ;
variable bigger   2000 allot
: bigger+ ( c-addr u -- ) tuck bigger dup @ + cell+ swap move bigger +! ;
: with-long ( c-addr u -- c-addr' u' )   \ each % of the text is that long name
  0 bigger !  bounds ?do i c@ [char] % = if long$ else i 1 then bigger+ loop  bigger cell+ bigger @ ;
: lined ( c-addr1 u1 c-addr2 u2 -- flag )   \ both with the long name for %
  2>r with-long dup allocate throw swap 2dup 2>r move 2r>  2r> with-long term ;
T{ s" term_+_[ % '+ term_+_[ % '+ f_and_x_and_y ] ]" s\" %\n  % f_and_x_and_y + +" lined
   s" term_→_[ x '→ term_→_[ y '→ term_→_[ z '→ term_→_[ % '→ z ] ] ] ]" s\" x\n  y\n  z % z → → → →" lined -> true true }T
T{ s" term_→_[ forall[ '∀ null[ x ] null[ ] ', app[ % null[ % x ] ] ] '→ y ]" s\" var: x\n    % % $ x $\n  ∀\n  y →" lined
   s" forall[ '∀ null[ x ] null[ ] ', term_+_[ app[ % null[ % x ] ] '+ % ] ]" s\" var: x\n    % % $ x $\n    % +\n  ∀" lined -> true true }T
T{ s" app[ f null[ x % % y ] ]" s\" f x $ % $ % $\n    y $" lined
   s" app[ two null[ app[ f null[ % % ] ] f_and_x ] ]" s\" ' two\n    f % $ % $ $\n    f_and_x $" lined -> true true }T
T{ s" app[ f null[ namedArgument[ '( h ': % ') ] x ] ]" s\" f % named: h $ x $" lined -> true }T
T{ s" anonymousCtor[ '⟨ null[ % ', app[ % null[ % ] ] ] '⟩ ]" s\" <<\n    %\n    % % $\n  >>" lined -> true }T
\ (Nor does one of a term that became Lean text after it had named the variable.)
T{ s" term_=_[ fun[ 'fun basicFun[ null[ two explicitBinder[ '( null[ x ] null[ ': A ] null[ ':= y ] ') ] ] null[ ] '=> x ] ] '= two ]"
   s" lean[ fun two ( x : A := y ) => x ]lean ' two =" term -> true }T
\ (The variable of a term that took lines hides no library name behind it.)
T{ s" term_→_[ forall[ '∀ null[ two ] null[ ] ', term_+_[ app[ % null[ % two ] ] '+ % ] ] '→ two ]"
   s\" var: two\n    % % $ two $\n    % +\n  ∀\n  ' two →" lined -> true }T
\ A tick and its name stay together: both go to the next line.
T{ s" app[ x null[ % two ] ]" s\" x % $ ' two $" lined -> true }T
\ A row stays in the line of a short term, and a row of two in that of any.
T{ s" term_→_[ x '→ term_→_[ y '→ term_→_[ z '→ x ] ] ]" s" x y z x → → →" lined
   s" term_→_[ x '→ term_→_[ y '→ % ] ]" s" x y % → →" lined -> true true }T

\ ---- Which trees say the same.
variable tree1
: alike ( c-addr1 u1 c-addr2 u2 -- flag ) 2swap tree-of tree1 ! tree-of tree1 @ swap same-tree? ;
T{ s" k[ x 'a ]" 2dup alike  s" k[ x ]" s" j[ x ]" alike  s" k[ x ]" s" k[ y ]" alike  s" k[ 'x ]" s" k[ x ]" alike
   s" k[ x ]" s" k[ x x ]" alike  s" k[ 'a ]" s" k[ 'b ]" alike -> true false false false false false }T
T{ s" k[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ]" s" k[ x ]" alike  pairs-missing nip  s" k[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ') ] ]" s" k[ x ]" alike pairs-missing nip
   s" k[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] cdot[ '· ] ') ] ]" s" k[ cdot[ '· ] ]" alike  s" app[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] app[ f null[ x ] ] ') ] null[ y ] ]" s" app[ f null[ x y ] ]" alike
   -> false 1 false 2 false false }T
\ { a } and { a := a } say the same, and nothing that is only like them; in a quotation they
\ are two.
T{ s" k[ structInstField[ structInstLVal[ b null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] a ] ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] a ] ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] a ] ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] b ] ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ b null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] b ] ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] b ] ] ] ]" s" k[ structInstField[ structInstLVal[ b null[ ] ] null[  ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ x ] null[  ] structInstFieldDef[ ':= null[ ] a ] ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[ ': T ] structInstFieldDef[ ':= null[ ] a ] ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ b null[ ] ] null[  ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] a ] ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] b ] ] ] ]" alike
   s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" s" k[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" alike
   s" Term.quot[ structInstField[ structInstLVal[ a null[ ] ] null[  ] ] ]" s" Term.quot[ structInstField[ structInstLVal[ a null[ ] ] null[ null[  ] null[  ] structInstFieldDef[ ':= null[ ] a ] ] ] ]" alike
   -> false true true false false false false false false false true false }T
\ (Where the pairs stand in the first tree's file; one that only the second has is no
\ missing one, and one that both have is the same. Another node called paren is compared.)
T{ s" k[ x y ]" s" k[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] y ]" alike pairs-missing nip
   s" k[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ]" 2dup alike pairs-missing nip  s" k[ Other.paren[ '( x ') ] ]" s" k[ x ]" alike pairs-missing nip
   -> false 0 true 0 false 0 }T
T{ s" k[ Level.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ]" s" k[ x ]" alike pairs-missing nip -> false 1 }T
: missed-at ( c-addr1 u1 c-addr2 u2 -- n1 .. nk k )
  2>r tree-of tree1 ! 2r> tree-of tree1 @ swap same-tree? drop pairs-missing dup >r cells bounds ?do i @ cell +loop r> ;
T{ s" k[ x Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ') ] ]" s" k[ x x ]" missed-at -> 3 5 2 }T
\ (Of two pairs around one term the outer is told with the inner that is missing.)
T{ s" k[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ') ] ]" s" k[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ]" missed-at -> 1 3 2 }T
\ All pairs of a tree, wherever they stand.
: pairs-told ( c-addr u -- n1 .. nk k )
  compared-none tree-of pairs-all  pairs-missing dup >r cells bounds ?do i @ cell +loop r> ;
T{ s" k[ x j[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ] ') ] ] ]" pairs-told  s" k[ x Other.paren[ '( x ') ] ]" pairs-told -> 3 5 2 0 }T
\ A pair whose signs are missing is no place to remember.
T{ s" k[ Term.paren[ %missing x ] ]" s" k[ x ]" alike  pairs-missing nip -> true 0 }T
\ What means the same is said: the arrow, `;` for a new line, a pattern's parentheses.
T{ s" k[ x ]" 2dup alike other-signs?  s" k[ rcasesPat.paren[ '( x ') ] ]" s" k[ x ]" alike other-signs?
   s" k[ rcasesPat.paren[ '( x ') ] ]" 2dup alike other-signs? -> true false true true true false }T
T{ s" k[ '; ]" s" k[ null[ ] ]" alike other-signs?  s" k[ 'a ]" s" k[ null[ ] ]" alike other-signs? -> true true false false }T
\ An empty separator behind the last step is none; one between two, or a part that is no list, is.
T{ s" k[ null[ a null[ ] ] ]" s" k[ null[ a ] ]" alike other-signs?  s" k[ null[ a ] ]" s" k[ null[ a null[ ] ] ]" alike other-signs?
   -> true true true true }T
\ So is a comma behind the last field.
T{ s" null[ a ', ]" s" null[ a ]" alike other-signs?  s" null[ a ', b ', ]" s" null[ a ', b ]" alike  s" null[ a b ', ]" s" null[ a b ]" alike
   s" k[ a ', ]" s" k[ a ]" alike -> true true true false false }T
T{ s" null[ a null[ ] b null[ ] ]" s" null[ a null[ ] b ]" alike  s" null[ a null[ ] ]" 2dup alike other-signs? -> true true false }T
T{ s" k[ a null[ ] ]" s" k[ a ]" alike  s" null[ a null[ b ] ]" s" null[ a ]" alike  s" null[ a '; ]" s" null[ a ]" alike
   s" null[ null[ ] ]" s" null[ ]" alike  s" null[ a b null[ ] ]" s" null[ a b ]" alike -> false false false false false }T
\ What Lean keeps as data is alike only with the same signs; what stands beside it, as ever.
T{ s" binderTactic[ '; ]" s" binderTactic[ null[ ] ]" alike  s" notation[ k[ '=> ] ]" s" notation[ k[ '↦ ] ]" alike
   s" mixfix[ '=> ]" s" mixfix[ '↦ ]" alike  s" notation3[ '=> ]" s" notation3[ '↦ ]" alike -> false false false false }T
T{ s" quot[ k[ '=> ] ]" s" quot[ k[ '↦ ] ]" alike  s" quotSeq[ '; ]" s" quotSeq[ null[ ] ]" alike  s" dynamicQuot[ k[ '=> ] ]" s" dynamicQuot[ k[ '↦ ] ]" alike
   -> false false false }T
T{ s" binderTactic[ '; ]" 2dup alike other-signs?  s" k[ '=> binderTactic[ '; ] ]" s" k[ '↦ binderTactic[ '; ] ]" alike other-signs?
   s" k[ binderTactic[ '; ] '=> ]" 2dup alike other-signs? -> true false true true true false }T
T{ s" k[ '=> ]" s" k[ '↦ ]" alike other-signs?  s" k[ '=> ]" s" k[ '→ ]" alike other-signs? -> true true false false }T
: ∀1 ( -- c-addr u ) s" forall[ '∀ null[ x y ] null[ typeSpec[ ': A ] ] ', p ]" ;
\ ⨆ (x), of one variable, is ⨆ x; a second variable, or another one, is another tree.
T{ s" extBinders[ extBinderCollection[ null[ extBinderParenthesized[ '( x ') ] ] ] ]" s" extBinders[ x ]" alike other-signs?
   s" extBinders[ extBinderCollection[ null[ extBinderParenthesized[ '( x ') ] ] ] ]" s" extBinders[ y ]" alike
   s" bigOpBinders[ bigOpBinderCollection[ null[ bigOpBinderParenthesized[ '( x ') ] bigOpBinderParenthesized[ '( y ') ] ] ] ]" s" bigOpBinders[ x ]" alike
   -> true true false false }T
T{ s" inferInstanceAs[ 'i '<| x ]" s" inferInstanceAs[ 'i x ]" alike other-signs?
   s" inferInstanceAs[ 'i '<| x ]" s" inferInstanceAs[ 'i y ]" alike  s" k[ 'i '<| x ]" s" k[ 'i x ]" alike -> true true false false }T
T{ ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': A ] null[ ] ') ] ] null[ ] ', p ]" alike other-signs? and
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': B ] null[ ] ') ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x z ] null[ ': A ] null[ ] ') ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ explicitBinder[ '( null[ x y ] null[ ': A ] null[ ] ') ] ] null[ ] ', q ]" alike
   ∀1 s" forall[ '∀ null[ implicitBinder[ '{ null[ x y ] null[ ': A ] '} ] ] null[ ] ', p ]" alike
   ∀1 s" forall[ '∀ null[ x y ] null[ ] ', p ]" alike -> true false false false false false }T
T{ s" piNotation[ 'Π null[ x y ] null[ typeSpec[ ': A ] ] ', p ]" s" piNotation[ 'Π null[ explicitBinder[ '( null[ x y ] null[ ': A ] null[ ] ') ] ] null[ ] ', p ]" alike other-signs? and -> true }T
\ (Two groups of variables that are both of another form are not the same for that.)
T{ s" forall[ '∀ null[ x ] null[ ] ', p ]" s" forall[ '∀ null[ y ] null[ ] ', p ]" alike -> false }T
T{ s" basicFun[ null[ x y ] null[ typeSpec[ ': A ] ] '=> p ]" s" basicFun[ null[ typeAscription[ '( app[ x null[ y ] ] ': null[ A ] ') ] ] null[ ] '↦ p ]" alike
   s" k[ '∃ explicitBinders[ unbracketedExplicitBinders[ null[ binderIdent[ x ] ] null[ ': A ] ] ] ', p ]"
   s" k[ '∃ explicitBinders[ null[ bracketedExplicitBinders[ '( null[ binderIdent[ x ] ] ': A ') ] ] ] ', p ]" alike -> true true }T
T{ 0 box 0 box same-tree? 0 box s" x" tree-of same-tree? -> true false }T

\ ---- The variables and brackets of one command are not the next one's.
T{ s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ one ] null[ typeSpec[ ': one ] ] ] declValSimple[ ': one suffix[ ] null[ ] ] ] ]"
   s\" example\n  var: one\n  one\n:= one\nend example" becomes  s" one" s" ' one" term -> true true }T
\ ---- A whole command, there and back (src/cli/text-out.fs): the words are read, Lean's parser
\ (a double, which knows one tree for each text) reads what they made, and the trees are compared.
: example-tree ( value-addr value-u -- stx )
  0 buffer# !  s" declaration[ declModifiers[ ] example[ '~example optDeclSig[ null[ ] null[ typeSpec[ ': A ] ] ] declValSimple[ ':= " buffer+
  buffer+  s"  suffix[ ] null[ ] ] ] ]" buffer+  buffer buffer# @ tree-of ;
mk-empty-array s" Lean.MessageLog.empty" constant!
defer value-of-made ( made-addr made-u -- value-addr value-u )
: parser-double ( ictx context mps log -- r )
  {: ictx context mps log :}  ictx input-string string-text 2dup value-of-made example-tree
  -rot nip state-at log 0 ctor-2 0 ctor-2  context dec mps dec ;
' parser-double is lean-parse   0 box tx tx-context !
: there-and-back ( value-addr value-u -- words-addr words-u flag )
  example-tree  file$ mk-string dup string-text nip box
  {: s end :}  s" a.lean" mk-string s s counted end 0 4 0 ctor-n tx tx-input !
  text-new  0 wt wt-alike !  words-tried >r text-made r> ;
: brackets-seen ( c-addr u -- c-addr' u' )
  s" (" search nip nip if s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ]" else s" x" then ;
' brackets-seen is value-of-made
T{ s" x" there-and-back -rot s\" example\n  A\n:= x\nend example" is= wt wt-alike @ -> true true 0 }T
\ A pair of parentheses that the first text misses is in the second.
T{ s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] x ') ]" there-and-back -rot s\" example\n  A\n:= x parens\nend example" is= wt wt-alike @ -> true true 0 }T
\ An arrow of another look is counted; another name is no way back.
: double-arrow ( c-addr u -- c-addr' u' ) 2drop s" fun[ 'fun basicFun[ null[ x ] null[ ] '=> x ] ]" ;
' double-arrow is value-of-made
T{ s" fun[ 'fun basicFun[ null[ x ] null[ ] '↦ x ] ]" there-and-back -rot s\" example\n  A\n:= var: x x fun\nend example" is= wt wt-alike @
   s" fun[ 'fun basicFun[ null[ x ] null[ ] '=> y ] ]" there-and-back rot drop -> true true 1 0 false }T
\ ---- @fun: its own word, joined with one of its kind only.
T{ s" explicit[ '@ fun[ '~fun basicFun[ null[ x y ] null[ ] '=> x ] ] ]" s" var:[ x y ] x @fun" term
   s" explicit[ '@ fun[ '~fun basicFun[ null[ x ] null[ ] '=> explicit[ '@ fun[ '~fun basicFun[ null[ y ] null[ ] '=> x ] ] ] ] ] ]" s" var: x var: y x @fun apart @fun" term
   s" explicit[ '@ fun[ '~fun basicFun[ null[ x ] null[ ] '=> fun[ 'fun basicFun[ null[ y ] null[ ] '=> x ] ] ] ] ]" s" var: x var: y x fun @fun" term
   s" fun[ 'fun basicFun[ null[ x ] null[ ] '=> explicit[ '@ fun[ '~fun basicFun[ null[ y ] null[ ] '=> x ] ] ] ] ]" s" var: x var: y x @fun fun" term
   s" explicit[ '@ fun[ '~fun matchAlts[ y ] ] ]" s" lean[ @fun y ]lean" term -> true true true true true }T
\ (Its variables are none behind it.)
T{ s" app[ explicit[ '@ fun[ '~fun basicFun[ null[ two ] null[ ] '=> two ] ] ] null[ two ] ]" s" var: two two @fun ' two $" term -> true }T

\ ---- {(a, b) : T | p}
T{ s" macroPattSetBuilder[ '{ tuple[ '( null[ y ', null[ z ] ] ') ] ': x '| term_=_[ y '= z ] '} ]" s" x explicit: tuple[ y z ] y z = {_|_}" term
   s" macroPattSetBuilder[ '{ tuple[ '( null[ app[ f null[ y ] ] ', null[ z ] ] ') ] ': x '| y '} ]" s" lean[ { ( f y , z ) : x | y } ]lean" term
   s" macroPattSetBuilder[ '{ app[ f null[ y ] ] ': x '| y '} ]" s" lean[ { f y : x | y } ]lean" term
   s" macroPattSetBuilder[ '{ tuple[ '( null[ two ', null[ z ] ] ') ] ': two '| two '} ]" s" ' two explicit: tuple[ two z ] two {_|_}" term -> true true true true }T
.( tests/text/words.fs: all tests passed) cr bye
