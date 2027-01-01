\ Unit tests of src/text/shape.fs (what two texts of a command have in common) and src/text/
\ round.fs (Lean's tree of a command written as words again and held against the text). The
\ trees are written here as text, right ones and such as Lean makes where a notation has
\ taken a sign; what names take and how signs bind is trees.fs's double. That Lean's own
\ trees fit the texts is tested by tests/elab/elab_text.py.
include ./trees.fs

\ ---- The shape of a value.
create first-shape /shape allot   first-shape /shape erase
create second-shape /shape allot   second-shape /shape erase
create text$ 1000 allot   variable text#
: text+ ( c-addr u -- ) tuck text$ text# @ + swap move text# +! ;
: definition ( c-addr u -- c-addr' u' ) 0 text# !  s" def f := " text+ text+ s"  end f" text+  text$ text# @ ;
: command-shaped ( c-addr u shape -- )
  >r 0 command-read text-command <> throw  command-text 2drop  r> shape-of ;
: shaped ( c-addr u shape -- ) >r definition r> command-shaped ;   \ that of def f := V
: apart ( v-addr v-u w-addr w-u -- place | -1 )
  second-shape shaped  first-shape shaped  first-shape second-shape first-apart ;
: alike ( v-addr v-u w-addr w-u -- flag ) apart -1 = ;
T{ s" x" s" x" alike  s" x" s" y" alike -> true false }T
\ One name behind open says the same in brackets.
T{ s" open A" first-shape command-shaped  s" open[ A ]" second-shape command-shaped  first-shape second-shape first-apart
   s" open[ B ]" second-shape command-shaped  first-shape second-shape first-apart 0< -> -1 false }T
\ Parentheses say nothing, nor does a piece around one other.
T{ s" x y + parens z =" s" x y + z =" alike  s" x parens parens" s" x" alike  s" x y + z = parens" s" x y + z =" alike -> true true true }T
\ Nor does `apart`, with which the second writer says what parentheses had said: ∀ x, (∀ y, p).
T{ s" Nat explicit: x  Nat explicit: y  x y = ∀ parens ∀" s" Nat explicit: x  Nat explicit: y  x y = ∀ apart ∀" alike
   s" Nat explicit: x  Nat explicit: y  x y = ∀ parens ∀" s" Nat explicit: x  Nat explicit: y  x y = ∀ ∀" alike -> true false }T
\ Nor around a Lean text, which is one token.
T{ s" Nat explicit: x  lean[ (∀ y, x) ]lean  ∀" s" Nat explicit: x  lean[ (∀ y, x) ]lean apart ∀" alike -> true }T
\ What the signs put together does: x + (y = z) and (x + y) = z.
T{ s" x y z = +" s" x y + z =" alike  s" x y z = +" s" x y z = parens +" alike -> false true }T
\ An application has one function, however often it is applied; its arguments stay in order.
T{ s" x y two" s" ' two x $ y $" alike  s" f x $ parens y $" s" f x $ y $" alike  s" x y two" s" y x two" alike
   s" f g x $ $" s" f g $ x $" alike  s" f g x $ $ y $" s" f g x $ y $ $" alike -> true true false false false }T
\ A list with one part is no part, and one with none is none of them.
T{ s" [ x ]" s" x" alike  s" [ x ]" s" [ x parens ]" alike  s" [ ]" s" [ x ]" alike  s" tuple[ x y ]" s" x" alike -> false true false false }T
\ A variable is no value with a type, though both are ( a : Nat ), and its → is another one.
T{ s" Nat explicit: a a →" s" a Nat : a →" alike  s" Nat explicit: a a →" s" Nat explicit: a a →" alike -> false true }T
\ A field in one word with its value is two words.
T{ s" x.1.g" s" x .1 .g" alike -> true }T
\ A Lean text is none of its own words.
T{ s" lean[ x ]lean" s" x" alike  s" lean[ x ]lean" s" lean[ x ]lean" alike  s" lean[ x ]lean" s" lean[ y ]lean" alike -> false true false }T
\ Names in a row are no group, for `var:[ x y ]` is `var: x var: y`; a function and its argument are.
T{ s" var:[ x y ] x fun" s" var: x var: y x fun fun" alike  s" ' two f x $ $" s" ' two f $ x $" alike -> true false }T
\ A sign of a text is no name with its letters: x foo_ beside x foo.
: sort-in ( v-addr v-u c-addr u -- sort )   \ of the token of that text in the shape of v
  2swap first-shape shaped
  {: a u :}  first-shape marks# 0 ?do
    first-shape i nth-mark {: m :}  first-shape m mark-text a u is=
    if m mk-sort @ unloop exit then loop  7 throw ;
: says-sign? ( v-addr v-u c-addr u -- flag ) sort-in 1 > ;
T{ s" x y +" s" +" says-sign?  s" x ⁻¹" s" ⁻¹" says-sign?  s" x ⁻¹" s" x" says-sign?  s" x one" s" one" says-sign? -> true true false false }T
\ Tokens side by side are not one token: `x y` as Lean text, and f x beside «f x».
T{ s" f x $" s" «f x»" alike -> false }T
\ Lean text that is a value is no action, nor a step, whatever tokens it has.
T{ s" do[ lean[ return x ]lean do-run y do-run ]do" s" do[ do-lean[ return x ]lean y do-run ]do" alike
   s" do[ do-lean[ return x ]lean y do-run ]do" s" do[ do-lean[ return x ]lean y do-run ]do" alike
   s" by lean[ x ]lean by-exact by-end" s" x" sort-in  s" by by-lean[ x ]lean by-end" s" x" sort-in = -> false true false }T
\ The first token that differs, by its number in the text: def f := x + y ..; at its end the last.
T{ s" x y +" s" x z +" apart  s" x y +" s" z y +" apart  s" x y + parens z =" s" x y + parens f =" apart -> 5 3 9 }T
T{ s" x" s" x y $" apart  s" f x $" s" f" apart -> 3 3 }T
\ (Where only ends of groups are left behind the place, it is the last token before them.)
T{ s" ' two x $" s" ' two x $ y $" apart -> 4 }T
\ A structure without a field is a piece without a token.
T{ s" struct[ ]" s" struct[ ]" alike  s" struct[ ]" s" x" alike -> true false }T
\ One without a token, of a text that could not be read.
T{ second-shape shape-none  s" x" first-shape shaped  first-shape second-shape first-apart  second-shape first-shape first-apart -> 0 0 }T
: shape-free ( shape -- ) dup sh-marks slab-free  sh-texts slab-free ;
first-shape shape-free  second-shape shape-free
T{ s" x" s" x" alike -> true }T   \ and made anew

\ ---- Lean's tree in words again.
: example-tree ( c-addr u -- c-addr' u' )   \ of example : T := x
  0 text# !  s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ ] null[ typeSpec[ ': " text+
  text+  s"  ] ] ] declValSimple[ ':= x suffix[ ] null[ ] ] ] ]" text+  text$ text# @ ;
: example-text ( c-addr u -- c-addr' u' ) 0 buffer# !  s" example " buffer+ buffer+  s"  := x end example" buffer+  buffer buffer# @ ;
\ (The leaves stand where the reader put them: the blanks before each are those of its text.)
: blanks-as-made ( -- )
  command-text file# @ min + command-text file# @ /string nip  begin dup if over c@ bl 1+ < else false then while
    over 1 file+  1 /string repeat 2drop ;
' blanks-as-made is gap+
: same-text? ( -- flag ) command-text lfa-trim file$ is= ;
: told-tree ( tree-addr tree-u -- stx ) example-tree tree-of
  same-text? 0= 7 and throw  dup tree-told ;
: command-round ( text-addr text-u tree-addr tree-u -- place | -1 )
  2>r 0 command-read text-command <> throw  command-text 2drop  2r> tree-of
  command-text lfa-trim file$ lfa-trim is= 0= 7 and throw  dup tree-told comes-round ;
: round ( v-addr v-u tree-addr tree-u -- place | -1 )
  2>r example-text 2r> example-tree command-round ;
\ As the words say it.
T{ s" x y + z =" s" term_=_[ term_+_[ x '+ y ] '= z ]" round -> -1 }T
T{ s" x y two" s" app[ two null[ x y ] ]" round -> -1 }T
T{ s" x y + parens z =" s" term_=_[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_+_[ x '+ y ] ') ] '= z ]" round -> -1 }T
T{ s" Nat explicit: a a →" s" depArrow[ explicitBinder[ '( null[ a ] null[ ': Nat ] null[ ] ') ] '→ a ]" round -> -1 }T
\ Otherwise: another grouping, and the words of it.
T{ s" x y + z =" s" term_+_[ x '+ term_=_[ y '= z ] ]" round  words-again s" x y z = +" search nip nip -> 2 true }T
\ (a) → a and (E : Prop) → E without a variable.
T{ s" _ explicit: a a →" s" term_→_[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] a ') ] '→ a ]" round -1 = -> false }T
T{ s" Nat explicit: a a →" s" term_→_[ typeAscription[ '( a ': null[ Nat ] ') ] '→ a ]" round -1 = -> false }T
\ The words agree, and the count of the file's own forms does not: what a word that tells
\ of too few of them (strange.fs) would do. The other fence, asked behind the comparison.
: miscounted-out ( stx -- ) 0 child-of term-out  1 strange-counted ;
term-forms ' miscounted-out has-words miscounted
T{ s" x" s" x" round  s" x" s" miscounted[ x ]" round -> -1 0 }T
\ A notation of the file that is written as Lean's parentheses are.
T{ s" x y + parens z =" s" term_=_[ term(_)[ '( term_+_[ x '+ y ] ') ] '= z ]" round
   s" x y + (_) z =" s" term_=_[ term(_)[ '( term_+_[ x '+ y ] ') ] '= z ]" round
   s" x y + (_) z =" s" term_=_[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_+_[ x '+ y ] ') ] '= z ]" round
   -1 = rot -1 = rot -> false false -1 }T
\ What is Lean text among the words is read so again, if one node of Lean's tree has all of it.
T{ s" lean[ x + y ]lean z =" s" term_=_[ term_+_[ x '+ y ] '= z ]" round
   s" lean[ x + y ]lean z =" s" term_+_[ x '+ term_=_[ y '= z ] ]" round -1 =
   s" lean[ x + y ]lean z =" s" term_=_[ k[ term_+_[ x '+ ~ ] y ] '= z ]" round -> -1 false -1 }T
\ An action that stood as Lean text stands so again, though it has words.
T{ s" do[ do-lean[ return x ]lean ]do" s" do[ 'do doSeqIndent[ null[ doSeqItem[ doReturn[ 'return null[ x ] ] null[ ] ] ] ] ]" round -> -1 }T
\ A value that stood as Lean text is one again, though it is all of the action.
T{ s" do[ lean[ f x ]lean do-run y do-run ]do" s" do[ 'do doSeqIndent[ null[ doSeqItem[ doExpr[ app[ f null[ x ] ] ] null[ ] ] doSeqItem[ doExpr[ y ] null[ ] ] ] ] ]" round -> -1 }T
\ A quotation stands in Lean's order or in words as the text has it, and is no other thing that begins as one.
T{ s" `[[ x + y ]]" s" quot[ '`( term_+_[ x '+ y ] ') ]" round  s" `( x y + )" s" quot[ '`( term_+_[ x '+ y ] ') ]" round
   s" `( x y + z = )" s" quot[ '`( term_+_[ x '+ term_=_[ y '= z ] ] ') ]" round -1 =  s" `[[ x ) + `( y ]]" s" term_+_[ quot[ '`( x ') ] '+ quot[ '`( y ') ] ]" round -1 =
   -> -1 -1 false false }T
\ In parentheses, too.
T{ s" ' two lean[ x + y ]lean parens $ z $" s" app[ two null[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_+_[ x '+ y ] ') ] z ] ]" round -> -1 }T
\ Parentheses that Lean's reading makes a function of a · by: a word of the text must have made
\ them, for f (x + y) with the sign for x in Lean text would be f of a function.
: unmet-in ( v-addr v-u tree-addr tree-u -- flag )
  2>r example-text 0 command-read drop command-text 2drop  2r> told-tree drop  unmet 0<> ;
: of-dot ( -- tree-addr tree-u )
  s" app[ one null[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_+_[ cdot[ '· ] '+ x ] ') ] ] ]" ;
T{ s" lean[ · ]lean x + one" of-dot unmet-in  s" lean[ · ]lean x + parens one" of-dot unmet-in -> true false }T
\ So is a step, a value by steps, a whole command and an attribute.
T{ s" by by-lean[ exact x ]lean by-end" s" byTactic[ 'by tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact x ] ] ] ] ]" round -> -1 }T
T{ s" example x := lean[ by exact x ]lean end example"
   s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ ] null[ typeSpec[ ': x ] ] ] declValSimple[ ':= byTactic[ 'by tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact x ] ] ] ] ] suffix[ ] null[ ] ] ] ]"
   command-round -> -1 }T
T{ s" lean[ example : x := x ]lean" s" x" example-tree command-round -> -1 }T
T{ s" @[ lean[ foo x ]lean ] example x := x end example"
   s" declaration[ declModifiers[ null[ ] null[ attributes[ '@[ null[ attrInstance[ attrKind[ null[ ] ] foo[ 'foo x ] ] ] '] ] ] ] example[ 'example optDeclSig[ null[ ] null[ typeSpec[ ': x ] ] ] declValSimple[ ':= x suffix[ ] null[ ] ] ] ]"
   command-round -> -1 }T
\ As a function, and before a field.
T{ s" lean[ two ]lean x $ y $" s" app[ two null[ x y ] ]" round  s" lean[ x + y ]lean parens .g"
   s" proj[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_+_[ x '+ y ] ') ] '~. ~g ]" round -> -1 -1 }T
T{ s" «x»" unquoted s" x" is=  s" «a».«b»" unquoted s" «a».«b»" is=  s" x" unquoted s" x" is= -> true true true }T
\ A node of Lean's around one part says nothing, a notation that a file gave a name its signs.
T{ s" x y +" s" term_+_[ doExpr[ x none[ ] ] '+ y ]" round  s" x ⁻¹" s" ⁻¹[ x '⁻¹ ]" round -> -1 -1 }T
\ Where Lean kept two readings of a value, each must be the words' one: the same groups, and
\ no form of a file beside one of Lean's own. (Both trees are made over the same text.)
: with-child ( stx i new -- stx' )   \ stx with new for its child i
  {: s n new :}  0 box  s 1 ctor-get dup inc  mk-empty-array
  s children# 0 ?do i n = if new else s i child-of then dup inc array-push loop
  1 ctor-3 ;
: said-type ( stx -- stx' ) 1 child-of 1 child-of 1 child-of 0 child-of 1 child-of ;
: with-type ( stx new -- stx' )
  {: s new :}  s 1 child-of dup 1 child-of dup 1 child-of dup 0 child-of {: e o l t :}
  s 1  e 1  o 1  l 0  t 1 new  5 0 ?do with-child loop ;
: both-read ( stx1 stx2 -- stx )   \ a choice of the two
  2dup inc inc  2>r 0 box s" choice" dotted mk-empty-array r> r> swap >r array-push r> array-push
  1 ctor-3 ;
: round2 ( v-addr v-u tree1-addr tree1-u tree2-addr tree2-u -- place | -1 )
  2rot example-text 0 command-read text-command <> throw
  example-tree tree-of >r example-tree tree-of r>   \ the second, the first
  swap over said-type over said-type both-read nip with-type
  dup tree-told comes-round ;
T{ s" x y two" s" app[ two null[ x y ] ]" s" other[ two args[ x more[ null[ ] y ] ] none[ ] ]" round2
   s" x y + z =" s" term_=_[ term_+_[ x '+ y ] '= z ]" s" term_+_[ x '+ term_=_[ y '= z ] ]" round2 -1 =
   s" x y + z =" s" term_+_[ x '+ term_=_[ y '= z ] ]" s" term_=_[ term_+_[ x '+ y ] '= z ]" round2 -1 =
   -> -1 false false }T
\ The tokens must be the same, too: xy z and x yz.
: grouped-as? ( tree1-addr tree1-u tree2-addr tree2-u -- flag )
  ['] noop is gap+  tree-of >r tree-of r> grouped-alike?  ['] blanks-as-made is gap+ ;
T{ s" k[ xy z ]" s" k[ x yz ]" grouped-as?  s" k[ x j[ yz e[ ] ] ]" s" k[ i[ x ] yz ]" grouped-as? -> false true }T
\ A pattern { a , b } that Lean read as a set's and as a structure's: the same groups, or not.
: with-pattern ( stx new -- stx' )   \ as with-type, for the pattern of a fun that is the type
  {: s new :}  s said-type dup 1 child-of dup 0 child-of {: f b n :}
  s  f 1  b 0  n 0 new with-child with-child with-child with-type ;
: said-pattern ( stx -- stx' ) said-type 1 child-of 0 child-of 0 child-of ;
: fun-tree ( pattern-addr pattern-u -- stx )
  s" fun[ 'fun basicFun[ null[ " 2swap s+ s"  ] null[ ] '=> x ] ]" s+ example-tree tree-of ;
: record$ ( -- c-addr u ) s" structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ a null[ ] ] null[ ] ] ', structInstField[ structInstLVal[ b null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ]" ;
: pattern-round ( tree-addr tree-u -- place | -1 )   \ of the other reading
  s" var: struct[ field a field b ] x fun" example-text 0 command-read text-command <> throw
  fun-tree >r record$ fun-tree
  dup said-pattern r> said-pattern swap both-read with-pattern  dup tree-told comes-round ;
T{ s" term{_}[ '{ null[ a ', b ] '} ]" pattern-round  words-again s\" example\n  var: struct[ field a field b ] x fun\n:= x\nend example" is=
   s" k[ '{ j[ a ', ] b '} ]" pattern-round  words-again s" lean[ fun { a , b } => x ]lean" search nip nip -> -1 true 2 true }T
\ A name alone in such a pattern is a variable by the words of a text, also one that the library has.
T{ s" match[ x | struct[ field one ] => one ]" s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ structInst[ '{ null[ ] structInstFields[ null[ structInstField[ structInstLVal[ one null[ ] ] null[ ] ] ] ] optEllipsis[ null[ ] ] null[ ] '} ] ] ] '=> one ] ] ] ]" round -> -1 }T
\ A node that has no words: its Lean text stands there.
T{ s" x y two" s" other[ two x y ]" round  words-again s" lean[ two x y ]lean" search nip nip -> 2 true }T
T{ s" f x $ y $" s" app[ f null[ comma[ x y ] ] ]" round -1 = -> false }T
\ A kind of command without words is written in Lean's order, which the reader refuses for this one.
: round-whole ( v-addr v-u tree-addr tree-u -- place | -1 )
  2>r example-text 0 command-read drop command-text 2drop  2r> tree-of dup tree-told comes-round ;
T{ s" x" s" unknown[ 'example ': x ':= x ]" round-whole  words-again s" example[[ : x := x ]]" is= -> 0 true }T
\ One that a row has, but not with these parts: Lean text as a whole.
T{ s" x" s" declaration[ declModifiers[ ] foo[ 'example x ] ]" round-whole  words-again s" lean[ example : x := x ]lean" is= -> 0 true }T

\ ---- What it leaves behind: the command read as before, and the first writer's text.
: before-it ( -- c-addr u ) s" example x := x end example " ;
create longer$ 1000 allot
: behind-another ( v-addr v-u -- c-addr u from )   \ the same after another command
  example-text {: a u :}  0 text# !  before-it text+ a u text+
  text$ longer$ text# @ move  longer$ text# @  before-it nip ;
: tree-behind ( v-addr v-u tree-addr tree-u -- place | -1 )
  2swap  behind-another command-read text-command <> throw  example-tree tree-of {: stx :}
  same-text? 0= 7 and throw  stx tree-told  stx comes-round ;
T{ s" x y +" s" term_+_[ x '+ y ]" tree-behind -> -1 }T
T{ text-new s" abc" header-out  s" x y + z =" s" term_+_[ x '+ term_=_[ y '= z ] ]" tree-behind
   text-made s" abc" is=  words-again s" example" string-prefix?  command-said s" example x y + z = := x end example" is=
   read-to before-it nip command-said nip + =  command-text file$ is= -> 2 true true true true true }T
\ With parentheses around the values: asked for before, and still after it.
T{ true operands-closed  s" x y + z ="
   s" Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_=_[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] term_+_[ x '+ y ] ') ] '= z ] ') ]"
   round  operands-closed?  command-text file$ is=  false operands-closed -> -1 true true }T
\ An error in the second writer or reader passes, and the first writer has its text.
: throws-on ( c-addr u -- n ) 2drop 9 throw ;
: broken-round ( -- code )
  s" x y +" example-text 0 command-read drop  s" term_+_[ x '+ y ]" told-tree {: stx :}
  ['] throws-on is takes-of  stx ['] comes-round catch nip  ['] takes-double is takes-of ;
T{ broken-round  text-made s" abc" is= -> 9 true }T
\ One of the second writer alone too: the text is not refused for it, and it is not told of twice.
: no-sign-out ( stx -- ) drop 11 throw ;
: unwritten-round ( -- code )
  s" x y +" example-text 0 command-read drop  s" term_+_[ x '+ y ]" told-tree {: stx :}
  action-of sign-out  ['] no-sign-out is sign-out  stx ['] comes-round catch nip  swap is sign-out ;
T{ unwritten-round fault-taken  text-made s" abc" is= -> 11 0 true }T
.( tests/text/round.fs: all tests passed) cr bye
