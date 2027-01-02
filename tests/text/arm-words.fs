\ Unit tests of src/text/arm-words.fs: definitions by cases, fun and match with alternatives,
\ `where` and its fields, from Lean's trees written as text (trees.fs), as words.
include ./trees.fs

: b+ ( c-addr u -- ) buffer+ ;
\ A definition t : B whose value, suffix and all, is this text.
: valued ( value-addr value-u c-addr u -- flag )
  2>r  0 buffer# !
  s" declaration[ declModifiers[ ] definition[ 'def declId[ t null[ ] ] optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] " b+
  b+ s"  null[ ] ] ]" b+  buffer buffer# @ written if 2dup 2r> is= dup 0= if >r type cr r> else nip nip then
  else 2drop 2r> 2drop false then ;
: valueless ( value-addr value-u -- flag )
  0 buffer# !
  s" declaration[ declModifiers[ ] definition[ 'def declId[ t null[ ] ] optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] " b+
  b+ s"  null[ ] ] ]" b+  buffer buffer# @ wordless ;
' takes-double is takes-of

\ ---- Functions behind the value: Lean's `where` holds them all, with what documents each.
T{ s" declValSimple[ ': g suffix[ null[ ] null[ ] ] null[ whereDecls[ 'where null[ letRecDecl[ null[ ] null[ ] letDecl[ letIdDecl[ letId[ g ] null[ ] null[ ] ': x ] ] suffix[ null[ ] null[ ] ] ] ] null[ ] ] ] ]"
   s\" def t\n  B\n:= g\nwhere-def g := x end g\nend t" valued -> true }T
T{ s" declValSimple[ ': x suffix[ null[ ] null[ ] ] null[ whereDecls[ 'where null[ letRecDecl[ null[ docComment[ '/-- 'd-/ ] ] null[ attributes[ '@[ null[ simp ] '] ] ] letDecl[ letIdDecl[ letId[ g ] null[ explicitBinder[ '( null[ double ] null[ ': B ] null[ ] ') ] ] null[ typeSpec[ ': B ] ] ': double ] ] suffix[ null[ terminationBy[ 'termination_by null[ ] null[ ] double ] ] null[ ] ] ] null[ ] letRecDecl[ null[ ] null[ ] letDecl[ letIdDecl[ letId[ h ] null[ ] null[ ] ': x ] ] suffix[ null[ ] null[ ] ] ] ] null[ ] ] ] ]"
   s\" def t\n  B\n:= x\n/-- d-/\n@[ simp ]\nwhere-def g B explicit: double B := double\n    termination-by double\n  end g\nwhere-def h := x end h\nend t" valued -> true }T
\ `where .. finally` has no words.
T{ s" declValSimple[ ': x suffix[ null[ ] null[ ] ] null[ whereDecls[ 'where null[ ] null[ whereFinally[ 'finally y ] ] ] ] ]" valueless -> true }T

\ ---- By cases. A name of a pattern hides none of the library's: it has a tick then.
T{ s" declValEqns[ matchAltsWhereDecls[ matchAlts[ null[ matchAlt[ '| null[ null[ num[ '0 ] ', two ] '| null[ two ', hole[ '_ ] ] ] '=> two ] matchAlt[ '| null[ null[ y ] ] '=> two ] ] ] suffix[ ] null[ ] ] ]"
   s\" def t\n  B\n  | 0 ' two | ' two _ => ' two\n  | y => ' two\nend t" valued -> true }T
\ But where Lean makes a variable of it, it takes no values, up to the end of the alternative.
:noname ( c-addr u -- flag ) s" one" is= ; is pattern-variable?
T{ s" declValEqns[ matchAltsWhereDecls[ matchAlts[ null[ matchAlt[ '| null[ null[ one ] ] '=> app[ one null[ x ] ] ] matchAlt[ '| null[ null[ y ] ] '=> app[ one null[ x ] ] ] ] ] suffix[ ] null[ ] ] ]"
   s\" def t\n  B\n  | one => one x $\n  | y => x one\nend t" valued -> true }T
' varies-double is pattern-variable?
\ Steps begin in the line of the =>, and end below the bar.
T{ s" declValEqns[ matchAltsWhereDecls[ matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> byTactic[ 'by tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] null[ ] tacticB[ 'b ] ] ] ] ] ] ] ] suffix[ ] null[ ] ] ]"
   s\" def t\n  B\n  | x => by\n    by-a\n    by-b\n  by-end\nend t" valued -> true }T
T{ s" declValEqns[ matchAltsWhereDecls[ matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] suffix[ y ] null[ ] ] ]" valueless
   s" declValEqns[ matchAltsWhereDecls[ matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] suffix[ ] null[ whereDecls[ 'where null[ ] null[ y ] ] ] ] ]" valueless -> true true }T

\ ---- fun[ and match[: one alternative can stay in the line, two never do.
T{ s" fun[ 'fun matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] ]" s" fun[ | x => x ]" term -> true }T
T{ s" fun[ 'fun matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] matchAlt[ '| null[ null[ y ] ] '=> y ] ] ] ]"
   s\" fun[\n    | x => x\n    | y => y\n  ]" term -> true }T
T{ s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ', matchDiscr[ null[ ] y ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ x ', y ] ] '=> x ] ] ] ]"
   s" match[ x y | x y => x ]" term -> true }T
T{ s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ h ': ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] ]"
   s" match[ x equation: h | x => x ]" term
   s" match[ 'match null[ g ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] ]"
   s" lean[ match g x with | x => x ]lean" term -> true true }T

\ ---- where.
T{ s" whereStructInst[ 'where structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] y ] ] ] null[ ] structInstField[ structInstLVal[ two null[ ] ] null[ null[ two ] null[ typeSpec[ ': A ] ] structInstFieldDef[ ':= null[ ] two ] ] ] ] ] null[ ] ]"
   s\" def t\n  B\nwhere\n  field x := y\n  field two var: two A := two\nend t" valued -> true }T
T{ s" whereStructInst[ 'where structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ ] structInstFieldEqns[ null[ ] matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] ] ] ] ] ] null[ ] ]"
   s\" def t\n  B\nwhere\n  field x\n    | x => x\nend t" valued -> true }T
T{ s" whereStructInst[ 'where structInstFields[ null[ ] ] null[ ] ]" s\" def t\n  B\nwhere\nend t" valued -> true }T
\ A field's variables end with it: one of the next field is the library's again, with its one value.
T{ s" whereStructInst[ 'where structInstFields[ null[ structInstField[ structInstLVal[ f null[ ] ] null[ null[ one ] null[ ] structInstFieldDef[ ':= null[ ] one ] ] ] null[ ] structInstField[ structInstLVal[ g null[ ] ] null[ null[ y ] null[ ] structInstFieldDef[ ':= null[ ] app[ one null[ y ] ] ] ] ] ] ] null[ ] ]"
   s\" def t\n  B\nwhere\n  field f var: one := one\n  field g var: y := y one\nend t" valued -> true }T
T{ s" whereStructInst[ 'where structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ 'private ] y ] ] ] ] ] null[ ] ]"
   s\" def t\n  B\nwhere\n  field x := private y\nend t" valued -> true }T
\ A field alone. Without words: private alternatives, one of a field, one more where.
T{ s" whereStructInst[ 'where structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ ] ] ] ] null[ ] ]" s\" def t\n  B\nwhere\n  field x\nend t" valued
   s" whereStructInst[ 'where structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ null[ ] null[ ] structInstFieldEqns[ null[ 'private ] matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] ] ] ] ] ] null[ ] ]" valueless
   s" whereStructInst[ 'where structInstFields[ null[ structInstField[ structInstLVal[ x null[ '.1 ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] y ] ] ] ] ] null[ ] ]" valueless
   s" whereStructInst[ 'where structInstFields[ null[ ] ] null[ whereDecls[ x ] ] ]" valueless -> true true true true }T

\ ---- if:, let:, have:, show and struct[ (term-words.fs).
T{ s" termDepIfThenElse[ 'if binderIdent[ one ] ': p 'then one 'else x ]" s" p if: one one x then-else" term -> true }T
T{ s" let[ 'let letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ typeSpec[ ': A ] ] ': x ] ] '; one ]" s" A x let: one one in" term
   s" have[ 'have letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ ] ': x ] ] '; one ]" s" x have:= one one in" term
   s" let[ 'let letConfig[ null[ ] ] letDecl[ letPatDecl[ anonymousCtor[ '⟨ null[ x ', y ] '⟩ ] null[ ] null[ ] ': z ] ] '; y ]" s" z let:= << x y >> y in" term
   s" have[ 'have letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ hygieneInfo[ ~ ] ] null[ ] null[ ] ': x ] ] '; y ]" s" x have:= _ y in" term -> true true true true }T
\ The name `_` is not none, but '_ ; one with variables, and one with a setting, have no words.
T{ s" let[ 'let letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ hole[ '_ ] ] null[ ] null[ ] ': x ] ] '; y ]" s" x let:= '_ y in" term
   s" let[ 'let letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ f ] null[ a ] null[ ] ': x ] ] '; y ]" s" lean[ let f a : x ; y ]lean" term
   s" let[ 'let letConfig[ k ] letDecl[ letIdDecl[ letId[ f ] null[ ] null[ ] ': x ] ] '; y ]" s" lean[ let k f : x ; y ]lean" term -> true true true }T
T{ s" pipeProj[ x '|>. f null[ ] null[ ] ]" s" x |>.f" term  s" pipeProj[ x '|>. f null[ ] null[ y app[ one null[ x ] ] ] ]" s" x |>.f[ y x one ]" term
   s" pipeProj[ x '|>. f null[ '.{ ] null[ ] ]" s" lean[ x |>. f .{ ]lean" term -> true true true }T
T{ s" show[ 'show A fromTerm[ 'from x ] ]" s" x A show" term
   s" show[ 'show A byTactic'[ 'by tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ] ]" s" by by-rfl by-end A show" term
   s" show[ 'show A k[ x ] ]" s" lean[ show A x ]lean" term -> true true true }T
T{ s" structInst[ '{ null[ null[ s ', t ] 'with ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] x ] ] ] ', structInstField[ structInstLVal[ b null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ]"
   s" struct[ s t field a := x field b ]" term
   s" structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] a_name_of_forty_characters_and_not_fewer ] ] ] ', structInstField[ structInstLVal[ a_name_of_forty_characters_and_not_fewer null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ]"
   s\" struct[\n    field a := a_name_of_forty_characters_and_not_fewer\n    field a_name_of_forty_characters_and_not_fewer\n  ]" term
   s" structInst[ '{ null[ ] structInstFields[ null[ ] ] optEllipsis[ null[ '.. ] ] null[ ] '} ]" s" struct[ .. ]" term
   s" structInst[ '{ null[ ] structInstFields[ null[ ] ] optEllipsis[ null[ ] ] null[ ': A ] '} ]" s" lean[ { : A } ]lean" term -> true true true true }T
\ ---- struct[ ... .. ]
T{ s" structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ ] ] ] ] optEllipsis[ null[ '.. ] ] null[ ] '} ]" s" struct[ field a .. ]" term
   s" termIfLet[ 'if 'let structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ ] ] ] ] optEllipsis[ null[ '.. ] ] null[ ] '} ] ': x 'then a 'else y ]" s" x if:[ struct[ field a .. ] ] a y then-else" term -> true true }T
\ { x , y } in a pattern is no set, and as a value it is one.
T{ s" termIfLet[ 'if 'let choice[ term{_}[ '{ null[ x ', y ] '} ] structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ ] ] ', structInstField[ structInstLVal[ y null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ] ': x 'then a 'else y ]" s" x if:[ struct[ field x field y ] ] a y then-else" term
   s" choice[ term{_}[ '{ null[ x ', y ] '} ] structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ x null[ ] ] null[ ] ] ', structInstField[ structInstLVal[ y null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ]" s" set[ x y ]" term -> true true }T
\ one is a constant, and { one } in a pattern is that, which the words would not say.
T{ s" termIfLet[ 'if 'let structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ one null[ ] ] null[ ] ] ] ] optEllipsis[ null[ '.. ] ] null[ ] '} ] ': x 'then a 'else y ]" s" x if:[ lean[ { one .. } ]lean ] a y then-else" term -> true }T
T{ s" structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ': null[ ] x ] ] ] ', ] ] optEllipsis[ null[ '.. ] ] null[ ] '} ]"
   s" struct[ field a := x .. ]" term
   s" structInst[ '{ null[ ] structInstFields[ null[ ] ] optEllipsis[ null[ '.. ] ] null[ ': x ] '} ]" s" lean[ { .. : x } ]lean" term -> true true }T
T{ s" structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ': null[ ] a_name_of_forty_characters_and_not_fewer ] ] ] ', structInstField[ structInstLVal[ a_name_of_forty_characters_and_not_fewer null[ ] ] null[ ] ] ', ] ] optEllipsis[ null[ '.. ] ] null[ ] '} ]"
   s\" struct[\n    field a := a_name_of_forty_characters_and_not_fewer\n    field a_name_of_forty_characters_and_not_fewer\n    ..\n  ]" term -> true }T
\ Of field a := two the name is two, which is the library's again behind a pattern where it stands
\ before the := ; for these two every name of a pattern is a variable.
action-of pattern-variable? constant varies-before
:noname ( c-addr u -- flag ) 2drop true ; is pattern-variable?
T{ s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] two ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ] ] '=> two ] ] ] ]" s" match[ x | struct[ field a := two ] => two ]" term
   s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ two null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] a ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ] ] '=> two ] ] ] ]" s" match[ x | struct[ field two := a ] => ' two ]" term -> true true }T
varies-before is pattern-variable?
\ A pattern of fun may have fields with a pattern behind :=, and none with alternatives.
T{ s" fun[ 'fun basicFun[ null[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldDef[ ':= null[ ] b ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ] null[ ] '=> x ] ]" s" var: struct[ field a := b ] x fun" term
   s" fun[ 'fun basicFun[ null[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ null[ ] null[ ] structInstFieldEqns[ null[ ] matchAlts[ null[ matchAlt[ '| null[ null[ y ] ] '=> y ] ] ] ] ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ] null[ ] '=> x ] ]" s" lean[ fun { a | y => y } => x ]lean" term -> true true }T
\ Two readings of a pattern, none a structure's: the one that has words.
T{ s" termIfLet[ 'if 'let choice[ term{_}[ '{ null[ a ] '} ] k[ a ] ] ': x 'then a 'else y ]" s" x if:[ set[ a ] ] a y then-else" term -> true }T

\ ---- Structures and classes.
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ ] optDeriving[ null[ ] ] ] ]"
   s\" class t\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ extends[ 'extends null[ structParent[ null[ ] A ] ', structParent[ null[ ] B ] ] null[ ] ] ] null[ ] optDeriving[ null[ ] ] ] ]"
   s\" class t\n  extends[ A B ]\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ extends[ 'extends null[ structParent[ null[ ] A ] ] null[ typeSpec[ ': B ] ] ] ] null[ 'where null[ ] structFields[ null[  ] ] ] optDeriving[ null[ ] ] ] ]"
   s\" class t\n  extends[ A ] B\nwhere\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ ] null[ ] ] one optDeclSig[ null[ ] null[ typeSpec[ ': A ] ] ] null[ ] ] structSimpleBinder[ declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ binderDefault[ ':= x ] ] ] ] ] ] optDeriving[ null[ ] ] ] ]"
   s\" class t\nwhere\n  field one A\n  field y B := x\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ binderTactic[ ':= 'by tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] ] ] ] ] ] ] ] ] ] optDeriving[ null[ ] ] ] ]"
   s\" class t\nwhere\n  field y B := by by-a\nend t" becomes -> true }T
\ Lean keeps such steps as data, with the `;` between two of them.
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ binderTactic[ ':= 'by tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] '; tacticA[ 'a ] ] ] ] ] ] ] ] ] ] optDeriving[ null[ ] ] ] ]"
   s\" class t\nwhere\n  field y B := by by-lean[ a ; a ]lean\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ docComment[ '/-- 'd-/ ] ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ ] ] ] ] ] optDeriving[ null[ ] ] ] ]"
   s\" class t\nwhere\n  /-- d-/\n  field y B\nend t" becomes -> true }T
\ inductive, its constructors, and deriving behind any declaration.
T{ s" declaration[ declModifiers[ ] inductive[ 'inductive declId[ t null[ ] ] optDeclSig[ null[ ] null[ typeSpec[ ': A ] ] ] null[ ] null[ ctor[ null[ ] '| declModifiers[ null[ ] null[ ] ] one optDeclSig[ null[ ] null[ ] ] ] ctor[ null[ ] '| declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] ] ] null[ ] optDeriving[ null[ 'deriving null[ derivingClass[ null[ ] A ] ', derivingClass[ null[ ] B ] ] ] ] null[ ] ] ]"
   s\" inductive t\n  A\n  constructor one\n  constructor y B\nderiving[ A B ]\nend t" becomes
   s" declaration[ declModifiers[ ] inductive[ 'inductive declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ 'where ] null[ ctor[ null[ ] '| declModifiers[ null[ ] null[ ] ] one optDeclSig[ null[ ] null[ ] ] ] ] null[ ] optDeriving[ null[ ] ] null[ ] ] ]"
   s\" inductive t\nwhere\n  constructor one\nend t" becomes -> true true }T
T{ s" declaration[ declModifiers[ ] inductive[ 'inductive declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ 'where ] null[ ctor[ null[ docComment[ '/-- 'd-/ ] ] '| declModifiers[ null[ ] null[ ] ] one optDeclSig[ null[ ] null[ ] ] ] ] null[ ] optDeriving[ null[ ] ] null[ ] ] ]"
   s\" inductive t\nwhere\n  /-- d-/\n  constructor one\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ ] optDeriving[ null[ 'deriving null[ derivingClass[ null[ ] A ] ] ] ] ] ]"
   s\" class t\nderiving[ A ]\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] inductive[ 'inductive declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ': ] null[ ] null[ ] optDeriving[ null[ ] ] null[ ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] inductive[ 'inductive declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ ] null[ x ] optDeriving[ null[ ] ] null[ ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] inductive[ 'inductive declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ ctor[ null[ ] '| declModifiers[ null[ ] x ] one optDeclSig[ null[ ] null[ ] ] ] ] null[ ] optDeriving[ null[ ] ] null[ ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] inductive[ 'inductive declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ ] null[ ] optDeriving[ null[ 'deriving null[ derivingClass[ x A ] ] ] ] null[ ] ] ]" wordless -> true }T
\ A constructor's name; none with variables of its own.
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ structCtor[ declModifiers[ null[ ] null[ ] ] one null[  ] ':: ] ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ ] ] ] ] ] optDeriving[ null[ ] ] ] ]"
   s\" class t\nwhere\n  constructor one\n  field y B\nend t" becomes
   s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ structCtor[ declModifiers[ null[ ] null[ ] ] one null[ x ] ':: ] ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ ] ] ] ] ] optDeriving[ null[ ] ] ] ]" wordless -> true true }T
\ No words: a named parent, := for where, ( x : A ), an attribute, others.
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ ] optDeriving[ null[ x ] ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ extends[ 'extends null[ structParent[ null[ x ] A ] ] null[ ] ] ] null[ ] optDeriving[ null[ ] ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ ':= null[ ] structFields[ null[ ] ] ] optDeriving[ null[ ] ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ x ] structFields[ null[ ] ] ] optDeriving[ null[ ] ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structExplicitBinder[ declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ ] ] ] ] ] optDeriving[ null[ ] ] ] ]" wordless -> true }T
T{ s" declaration[ declModifiers[ ] structure[ classTk[ 'class ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': B ] ] ] null[ binderOther[ x ] ] ] ] ] ] optDeriving[ null[ ] ] ] ]" wordless -> true }T
\ ---- Fields in brackets; those behind them can name them.
T{ s" declaration[ declModifiers[ ] structure[ structureTk[ 'structure ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structExplicitBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '( null[ y ] optDeclSig[ null[ ] null[ typeSpec[ ': A ] ] ] null[  ] ') ] structExplicitBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '( null[ z w ] optDeclSig[ null[ ] null[ typeSpec[ ': A ] ] ] null[  ] ') ] structExplicitBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '( null[ v ] optDeclSig[ null[ ] null[ typeSpec[ ': A ] ] ] null[ binderDefault[ ': x ] ] ') ] structImplicitBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '{ null[ i ] declSig[ null[ ] typeSpec[ ': B ] ] '} ] structInstBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '[ null[ j ] declSig[ null[ ] typeSpec[ ': app[ C null[ x ] ] ] ] '] ] structSimpleBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] two optDeclSig[ null[ ] null[ typeSpec[ ': y ] ] ] null[ ] ] structExplicitBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '( null[ k ] optDeclSig[ null[ ] null[ typeSpec[ ': two ] ] ] null[  ] ') ] ] ] ] optDeriving[ null[ ] ] ] ]"
   s\" structure t\nwhere\n  A explicit: y\n  A explicit:[ z w ]\n  A x default: v\n  B implicit: i\n  C x $ instance: j\n  field two y\n  two explicit: k\nend t" becomes -> true }T
\ Without words: variables of its own, no type.
T{ s" declaration[ declModifiers[ ] structure[ structureTk[ 'structure ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structExplicitBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '( null[ y ] optDeclSig[ null[ explicitBinder[ '( null[ z ] null[ ': A ] null[ ] ') ] ] null[ typeSpec[ ': A ] ] ] null[  ] ') ] ] ] ] optDeriving[ null[ ] ] ] ]" wordless
   s" declaration[ declModifiers[ ] structure[ structureTk[ 'structure ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structExplicitBinder[ declModifiers[ null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] null[ ] ] '( null[ y ] optDeclSig[ null[ ] null[ ] ] null[ binderDefault[ ': x ] ] ') ] ] ] ] optDeriving[ null[ ] ] ] ]" wordless -> true true }T
order-
.( tests/text/arm-words.fs: all tests passed) cr bye
