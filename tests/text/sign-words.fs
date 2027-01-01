\ Unit tests of src/text/sign-words.fs and of the other parts of the converter that came with
\ it, from Lean's trees written as text (trees.fs): the commands that define a sign, open and
\ export of some names, how a function ends, names with universes, Lean's _ for a type, a
\ condition on a bound variable, what stands before a field; and what has no words.
include ./trees.fs

\ ---- notation, infixl, notation3: [doc] [attributes] kind word .. [items] => value.
T{ s\" notation[ null[ ] null[ ] attrKind[ null[ ] ] 'notation null[ ] null[ ] null[ ] null[ str[ '\"a\" ] identPrec[ two precedence[ '~: '~100 ] ] ] '=> app[ two null[ x ] ] ]"
   s\" notation \"a\" two:100 := two x $ end notation" becomes
   s\" notation[ null[ docComment[ '/-- 'd-/ ] ] null[ attributes[ '@[ null[ simp ] '] ] ] attrKind[ null[ 'local ] ] 'notation null[ precedence[ ': ~max ] ] null[ ] null[ ] null[ str[ '\"a\" ] ] '=> two ]"
   s\" /-- d-/\n@[ simp ] local notation :max \"a\" := ' two end notation" becomes -> true true }T
\ A part of the pattern that is not there names nothing.
T{ s\" notation[ null[ ] null[ ] attrKind[ null[ ] ] 'notation null[ ] null[ ] null[ ] null[ str[ '\"a\" ] null[ ] ] '=> two ]"
   s\" notation \"a\" := ' two end notation" becomes -> true }T
\ Tokens stand as close together as in the file, strings too.
T{ s\" notation3[ null[ ] null[ ] attrKind[ null[ ] ] 'notation3 null[ ] null[ ] null[ ] null[ ] null[ str[ '\"a\" ] k[ '~(...) ] str[ '~\"b\" ] k[ r '~: '~60 '~: '~( '~scoped f '=> 'f '~) ] ] '=> r ]"
   s\" notation3 \"a\"(...)\"b\" r:60:(scoped f => f) := r end notation3" becomes -> true }T
T{ s\" mixfix[ null[ ] null[ ] attrKind[ null[ ] ] infixl[ 'infixl ] precedence[ ': '~50 ] null[ ] null[ ] str[ '\"+\" ] '=> two ]"
   s\" infixl :50 \"+\" := ' two end infixl" becomes -> true }T
\ A value without words is Lean text, and the pattern still stands.
T{ s\" notation[ null[ ] null[ ] attrKind[ null[ ] ] 'notation null[ ] null[ ] null[ ] null[ str[ '\"a\" ] ] '=> k[ x y z ] ]"
   s\" notation \"a\" := lean[ x y z ]lean end notation" becomes -> true }T
T{ s\" scopedNS[ null[ ] null[ ] 'scoped '[ A.b '] mixfix[ null[ ] null[ ] attrKind[ null[ ] ] infixl[ 'infixl ] precedence[ ': '~50 ] null[ ] null[ ] str[ '\"+\" ] '=> x ] ]"
   s\" scoped[ A.b ] infixl :50 \"+\" := x end infixl" becomes
   s\" scopedNS[ null[ ] null[ ] 'scoped '[ A '] k[ x ] ]" wordless -> true true }T

\ ---- open hiding, export, Mathlib's two.
T{ s" open[ 'open openHiding[ A 'hiding null[ b c ] ] ]" s" open[ A ] hiding[ b c ]" becomes
   s" open[ 'open openRenaming[ A 'renaming null[ b ] ] ]" wordless
   s" export[ 'export A '( null[ b c ] ') ]" s" export[ A ] only[ b c ]" becomes -> true true true }T
T{ s" initialize_simps_projections[ 'initialize_simps_projections null[ ] simpsProj[ A null[ ] ] ]" s" initialize_simps_projections A" becomes
   s" initialize_simps_projections[ 'initialize_simps_projections null[ ] simpsProj[ A null[ '( null[ k[ a '→ b ] '~, k[ '- '~c ] ] '~) ] ] ]"
   s" initialize_simps_projections[[ A ( a → b, -c) ]]" becomes
   s" initialize_simps_projections[ 'initialize_simps_projections null[ '? ] simpsProj[ A null[ ] ] ]" wordless -> true true true }T
T{ s" adaptationNoteCmd[ '#adaptation_note null[ ] ]" s" #adaptation_note" becomes
   s" adaptationNoteCmd[ '#adaptation_note null[ docComment[ '/-- 'd-/ ] ] ]" s\" #adaptation_note\n/-- d-/\n" becomes -> true true }T

\ ---- How a function ends.
: ends-as ( suffix-addr suffix-u c-addr u -- flag )   \ def t := x and that suffix
  2>r 0 buffer# !
  s" declaration[ declModifiers[ ] definition[ 'def declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] declValSimple[ ': x suffix[ " buffer+
  buffer+  s"  ] null[ ] ] ] ]" buffer+  buffer buffer# @ written
  0= if 2drop 2r> 2drop false exit then  s\" def t\n:= x" nip /string
  2dup 2r> is= dup 0= if >r type cr r> else nip nip then ;
T{ s" null[ ] null[ ]" s\" \nend t" ends-as
   s" null[ terminationBy[ 'termination_by null[ ] null[ ] x ] ] null[ ]" s\" \ntermination-by x\nend t" ends-as
   s" null[ terminationBy[ 'termination_by null[ ] null[ null[ two hole[ '_ ] ] '=> ] two ] ] null[ ]" s\" \ntermination-by[ two _ ] two\nend t" ends-as
   s" null[ ] null[ decreasingBy[ 'decreasing_by tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] ] ] ] ] ]" s\" \ndecreasing-by\n  by-a\nend t" ends-as
   -> true true true true }T
T{ s" null[ terminationBy[ 'termination_by null[ 'structural ] null[ ] x ] ] null[ ]" s\" \ntermination-by-structural x\nend t" ends-as
   s" null[ terminationBy[ 'termination_by null[ 'structural ] null[ null[ two hole[ '_ ] ] '=> ] two ] ] null[ ]" s\" \ntermination-by-structural[ two _ ] two\nend t" ends-as -> true true }T
\ termination_by? asks Lean for the measure.
T{ s" null[ terminationBy?[ 'termination_by? ] ] null[ ]" s" " ends-as -> false }T

\ ---- Names with universes.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ '~.{ null[ '~u '~, 'v ] '~} ] ] declSig[ null[ ] typeSpec[ ': x ] ] declValSimple[ ': x suffix[ null[ ] null[ ] ] null[ ] ] ] ]"
   s\" theorem t.{u, v}\n  x\n:= x\nend t" becomes -> true }T

\ ---- Terms. Lean's _ for a type is '_ : a _ there says that there is none.
T{ s" forall[ '∀ null[ explicitBinder[ '( null[ y ] null[ ': hole[ '_ ] ] null[ ] ') ] ] null[ ] ', y ]" s" '_ explicit: y y ∀" term
   s" forall[ '∀ null[ y ] null[ typeSpec[ ': hole[ '_ ] ] ] ', y ]" s" '_ explicit: y y ∀" term
   s" forall[ '∀ null[ explicitBinder[ '( null[ y ] null[ ] null[ ] ') ] ] null[ ] ', y ]" s" _ explicit: y y ∀" term -> true true true }T
T{ s" termΣ_,_[ 'Σ explicitBinders[ unbracketedExplicitBinders[ null[ binderIdent[ y ] ] null[ ': x ] ] ] ', y ]" s" x explicit: y y Σ" term
   s" termΣ'_,_[ 'Σ' explicitBinders[ unbracketedExplicitBinders[ null[ binderIdent[ y ] ] null[ ] ] ] ', y ]" s" var: y y Σ'" term -> true true }T
T{ s" fun[ 'fun basicFun[ null[ tuple[ '( null[ y ', null[ anonymousCtor[ '⟨ null[ z ', hole[ '_ ] ] '⟩ ] ] ] ') ] ] null[ ] '=> y ] ]"
   s" var: tuple[ y << z _ >> ] y fun" term
   s" fun[ 'fun basicFun[ null[ tuple[ '( null[ y ', null[ num[ '1 ] ] ] ') ] ] null[ ] '=> y ] ]" s" lean[ fun ( y , 1 ) => y ]lean" term
   s" fun[ 'fun basicFun[ null[ tuple[ '( null[ ] ') ] ] null[ ] '=> x ] ]" s" var: tuple[ ] x fun" term
   s" fun[ 'fun basicFun[ null[ anonymousCtor[ '⟨ null[ y ', typeAscription[ '( z ': null[ x ] ') ] ] '⟩ ] ] null[ ] '=> y ] ]"
   s" var: << y z of[ x ] >> y fun" term
   s" fun[ 'fun basicFun[ null[ anonymousCtor[ '⟨ null[ y ', typeAscription[ '( num[ '1 ] ': null[ x ] ') ] ] '⟩ ] ] null[ ] '=> y ] ]"
   s" lean[ fun ⟨ y , ( 1 : x ) ⟩ => y ]lean" term
   s" nofun[ 'nofun ]" s" nofun" term -> true true true true true true }T
T{ s" bigsum[ '∑ bigOpBinders[ bigOpBinder[ y null[ group[ ': A ] ] ] ] null[ BigOpWith[ 'with null[ ] term_=_[ y '= x ] ] ] ', y ]"
   s" A explicit: y y x = with y ∑" term
   s" bigsum[ '∑ bigOpBinders[ bigOpBinder[ y null[ ] ] ] null[ BigOpWith[ 'with null[ h ': ] y ] ] ', y ]"
   s" lean[ ∑ y with h : y , y ]lean" term -> true true }T
T{ s" dsimpPercent[ 'dsimp% optConfig[ null[ ] ] null[ ] null[ ] x ]" s" x dsimp%" term
   s" dsimpPercent[ 'dsimp% optConfig[ null[ ] ] null[ 'only ] null[ ] x ]" s" lean[ dsimp% only x ]lean" term -> true true }T

\ ---- What stands before a field: a comment, attributes, a word, each a line.
T{ s" declaration[ declModifiers[ ] structure[ structureTk[ 'structure ] declId[ t null[ ] ] optDeclSig[ null[ ] null[ ] ] null[ ] null[ 'where null[ ] structFields[ null[ structSimpleBinder[ declModifiers[ null[ docComment[ '/-- 'd-/ ] ] null[ attributes[ '@[ null[ simp ] '] ] ] null[ private[ 'private ] ] null[ ] ] y optDeclSig[ null[ ] null[ typeSpec[ ': x ] ] ] null[ ] ] ] ] ] null[ ] ] ]"
   s\" structure t\nwhere\n  /-- d-/\n  @[ simp ]\n  private\n  field y x\nend t" becomes -> true }T

\ ---- show T by .. and show T from by ..: the same.
variable tree1
: alike ( c-addr1 u1 c-addr2 u2 -- flag ) 2swap tree-of tree1 ! tree-of tree1 @ swap same-tree? ;
T{ s" show[ 'show x byTactic'[ 'by s[ a ] ] ]" s" show[ 'show x fromTerm[ 'from byTactic[ 'by s[ a ] ] ] ]" alike other-signs?
   s" show[ 'show x fromTerm[ 'from byTactic[ 'by s[ a ] ] ] ]" s" show[ 'show x byTactic'[ 'by s[ a ] ] ]" alike
   s" show[ 'show x byTactic'[ 'by s[ a ] ] ]" s" show[ 'show x fromTerm[ 'from byTactic[ 'by s[ b ] ] ] ]" alike
   s" show[ 'show x byTactic'[ 'by s[ a ] ] ]" s" show[ 'show x fromTerm[ 'from k[ 'by s[ a ] ] ] ]" alike
   s" k[ byTactic'[ 'by s[ a ] ] ]" s" k[ byTactic[ 'by s[ a ] ] ]" alike other-signs? -> true true true false false false false }T
\ ---- Words that stay in Lean's order; a name and its value.
T{ s\" recommended_spelling[ null[ ] 'recommended_spelling str[ '\"le\" ] 'for str[ '\"≤\" ] 'in '[ null[ ~LE.le '~, y ] '~] ]"
   s\" recommended_spelling[[ \"le\" for \"≤\" in [LE.le, y] ]]" becomes -> true }T
T{ s" commandTo_dual_name_hint__,,[ 'to_dual_name_hint null[ group[ A B ] '~, group[ C D ] ] ]" s" to_dual_name_hint[[ A B, C D ]]" becomes
   s\" commandExtend_docs__Before__After_[ 'extend_docs A null[ 'before str[ '\"b\" ] ] null[ ] ]" s\" extend_docs[[ A before \"b\" ]]" becomes
   s\" deprecated_module[ 'deprecated_module null[ str[ '\"m\" ] ] null[ '( 'since ':= str[ '\"2026\" ] ') ] ]" s\" deprecated_module[[ \"m\" ( since := \"2026\" ) ]]" becomes
   s" grindPattern[ attrKind[ null[ ] ] 'grind_pattern null[ ] h '=> null[ app[ f null[ x ] ] '~, y ] null[ ] ]" s" grind_pattern[[ h => f x, y ]]" becomes
   s" grindPattern[ attrKind[ null[ scoped[ 'scoped ] ] ] 'grind_pattern null[ '[ k '~] ] h '=> null[ y ] null[ ] ]" s" scoped grind_pattern[[ [ k] h => y ]]" becomes
   -> true true true true true }T
T{ s\" recommended_spelling[ null[ docComment[ '/-- 'd-/ ] ] 'recommended_spelling str[ '\"le\" ] 'for str[ '\"≤\" ] 'in '[ null[ LE.le ] '~] ]"
   s\" /-- d-/\nrecommended_spelling[[ \"le\" for \"≤\" in [ LE.le] ]]" becomes -> true }T
T{ s" commandTo_dual_for_:=_[ 'to_dual_for a ': app[ f null[ x ] ] ]" s" to_dual_for a := f x $ end to_dual_for" becomes
   s" commandTo_dual_insert_cast_:=_[ 'to_dual_insert_cast a ': x ]" s" to_dual_insert_cast a := x end to_dual_insert_cast" becomes -> true true }T
.( tests/text/sign-words.fs: all tests passed) cr bye
