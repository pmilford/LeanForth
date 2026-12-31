\ Unit tests of src/text/piece.fs: tokens and parts in Lean's order, the parentheses Lean
\ needs and no others, Lean text kept at its column, the table of places in both directions,
\ memory that runs out, and state (one command after another).
include ../support/tester.fs
include ../support/checks.fs
hex require ../../src/text/piece.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T
T{ [defined] placed [defined] needs-parens? -> false false }T
lf-text order+
T{ [defined] placed [defined] needs-parens? -> true false }T
lf-text-private order+

: made= ( p c-addr u -- flag ) 2>r made-text 2r> compare 0= ;
: name-at ( c-addr u from -- p ) 2dup + nip over swap dup >r + r> swap token ;
\ A sign of a level between two pieces, each placed as src/text/read.fs does it.
: infix ( a b c-addr u level left right -- p )
  {: a b sa su level left right :}
  b right nothing placed {: b' :}  level right whole
  a left level placed part+  sa su 0 0 token part+  b' part+ ;
: v ( c -- p ) here c! here 1 1 allot 0 1 token ;
: plus ( a b -- p ) s" +" 65 65 66 infix ;
: times ( a b -- p ) s" *" 70 70 71 infix ;
: cons ( a b -- p ) s" ::" 67 68 67 infix ;
: arrow ( a b -- p ) s" ->" 25 0 25 infix ;
: a ( -- p ) [char] a v ;   : b ( -- p ) [char] b v ;   : c ( -- p ) [char] c v ;

\ ---- Tokens and parts.
pieces-clear  s" a b +" pieces-text!
T{ s" a" 0 1 token dup piece-text s" a" compare swap piece-place -> 0 0 1 }T
T{ s" a" 0 1 token piece-end closed = -> true }T
T{ s" word" 3 7 token s" word" made= -> true }T
T{ 0 closed whole s" " made= -> true }T
T{ 0 closed whole a part+ b part+ c part+ s" a b c" made= -> true }T
T{ 0 closed whole a +part b +part c +part s" c b a" made= -> true }T
T{ 0 closed whole b part+ a +part c part+ s" a b c" made= -> true }T
\ The place of a piece is from its leftmost to its rightmost token, whatever the order.
T{ 0 closed whole s" +" 4 5 token part+ s" a" 0 1 token part+ piece-place -> 0 5 }T
T{ 0 closed whole s" a" 0 1 token +part s" +" 4 5 token +part piece-place -> 0 5 }T

\ ---- Parentheses: the left and the right rule, and none too many.
T{ a b plus c times s" ( a + b ) * c" made= -> true }T
T{ a b c plus times s" a * ( b + c )" made= -> true }T
T{ a b times c plus s" a * b + c" made= -> true }T
T{ a b plus c plus s" a + b + c" made= -> true }T
T{ a b c plus plus s" a + ( b + c )" made= -> true }T
T{ a b c cons cons s" a :: b :: c" made= -> true }T
T{ a b cons c cons s" ( a :: b ) :: c" made= -> true }T
T{ a b arrow c arrow s" ( a -> b ) -> c" made= -> true }T
T{ a b c arrow arrow s" a -> b -> c" made= -> true }T
\ An open right end that would read on: the arrow inside is not looser than its place at the
\ left of a sign that asks nothing, and gets parentheses for the sign behind it.
T{ a b arrow 0 25 placed s" ( a -> b )" made= -> true }T
T{ a b arrow 0 26 placed s" ( a -> b )" made= -> true }T
T{ a b arrow 0 24 placed s" a -> b" made= -> true }T
T{ a b arrow 0 nothing placed s" a -> b" made= -> true }T
T{ a b arrow 26 nothing placed s" ( a -> b )" made= -> true }T
T{ a level-max level-max placed s" a" made= -> true }T
T{ a b plus 65 nothing placed piece-end 66 = -> true }T
T{ a b plus 66 nothing placed piece-end closed = -> true }T
\ Which values a sign has: a node of Lean's tree over from .. to has the sign at `at`. It
\ fits where that is all that the sign makes, in every reading; until then it does not.
: grouping ( level left right -- p )   \ a + b * c, + made first; the strengths are a guess
  {: level left right :}  pieces-clear s" a b + c *" pieces-text!
  s" a" 0 1 token  b nothing nothing placed {: a' b' :}  level right whole
  a' left level placed part+  s" +" 4 5 token made-by part+  b' part+ operands-marked {: ab :}
  70 71 whole  ab 70 70 placed part+  s" *" 8 9 token made-by part+  s" c" 6 7 token part+  operands-marked ;
: wrong-sign ( -- from | -1 ) misgrouped dup if place-from @ else drop -1 then ;
T{ 80 80 81 grouping s" a + b * c" made= -> true }T     \ a wrong guess: no parentheses
T{ wrong-sign -> 4 }T                                    \ no node has it yet
\ Lean's nodes, each with its parts and the sign at `at`.
variable outer   variable node-from   variable node-to
: node[ ( -- ) node-opened outer !  max-n node-from !  0 node-to ! ;
: part ( from to -- ) 2dup unit-told  node-to max!  node-from min! ;
: ]node-by ( at xt -- ) >r node-from @ node-to @ r> sign-told  outer @ node-closed ;
: ]node ( at -- ) ['] spans? ]node-by ;
: a+b ( -- ) node[ 0 1 part 2 3 part 4 5 part 2 ]node ;
: (a+b)*c ( -- ) node[ 0 5 part 6 7 part 8 9 part 6 ]node ;
: b*c ( -- ) node[ 4 5 part 6 7 part 8 9 part 6 ]node ;
: a+(b*c) ( -- ) node[ 0 1 part 2 3 part 4 9 part 2 ]node ;
: anew ( -- ) 80 80 81 grouping made-text 2drop ;
T{ a+b (a+b)*c  wrong-sign -> -1 }T
T{ a+(b*c)  wrong-sign -> 4 }T                           \ another reading: one is enough
T{ a+b  wrong-sign -> 4 }T                               \ and a right one after it changes nothing
T{ anew b*c a+(b*c)  wrong-sign -> 4 }T
T{ anew a+b b*c  wrong-sign -> 8 }T                     \ its end is right
T{ anew a+b node[ 0 5 part 6 7 part 6 ]node  wrong-sign -> 8 }T   \ its beginning is
T{ anew node[ 0 1 part 2 3 part 4 5 part 6 7 part 2 ]node (a+b)*c  wrong-sign -> 4 }T   \ more in it
T{ anew a+b (a+b)*c node[ 0 9 part 0 ]node  wrong-sign -> -1 }T   \ a is no sign
\ The ends are not enough: the values are parts of the node, no more and no less of each.
T{ anew a+b node[ 0 1 part 2 5 part 6 7 part 8 9 part 6 ]node  wrong-sign -> 8 }T
T{ anew a+b node[ 0 3 part 4 5 part 6 7 part 8 9 part 6 ]node  wrong-sign -> 8 }T
\ What was a part of another node is none of this one.
T{ anew a+b node[ 0 9 part 6 ]node  wrong-sign -> 8 }T
\ Two values side by side: ! of f x and 1, or of f and x 1, in one text.
: side-by-side ( -- )   \ ! f x 1
  pieces-clear s" f x 1 !" pieces-text!  70 70 whole
  0 closed whole s" f" 0 1 token part+ s" x" 2 3 token part+ {: v fx :}
  v s" !" 6 7 token made-by part+ fx part+ s" 1" 4 5 token part+ operands-marked  made-text 2drop ;
T{ side-by-side node[ 0 1 part 2 5 part 6 7 part 0 ]node  wrong-sign -> -1 }T
T{ side-by-side node[ 0 1 part 2 3 part 4 7 part 0 ]node  wrong-sign -> 6 }T
T{ side-by-side node[ 0 1 part 2 7 part 0 ]node  wrong-sign -> 6 }T
\ A variable with its condition can be several parts of the node, a value cannot.
: summed ( variable? -- )   \ ! x p , y
  pieces-clear s" x p y !" pieces-text!  70 70 whole
  s" !" 6 7 token made-by part+  0 closed whole s" x" 0 1 token part+ s" p" 2 3 token part+
  {: variable? p v :}  variable? if v variable-marked drop then
  p v part+ s" y" 4 5 token part+  made-text 2drop ;
: spread ( -- ) node[ 0 1 part 2 3 part 4 5 part 6 7 part 0 ]node ;
T{ true summed spread  wrong-sign -> -1 }T
T{ false summed spread  wrong-sign -> 6 }T
T{ true summed node[ 0 1 part 2 5 part 6 7 part 0 ]node  wrong-sign -> -1 }T
T{ true summed node[ 0 1 part 2 3 part 4 7 part 0 ]node  wrong-sign -> 6 }T   \ the condition with y
T{ true summed node[ 0 1 part 2 3 part 6 7 part 0 ]node  wrong-sign -> 6 }T   \ no part begins at it
T{ true summed node[ 0 3 part 4 5 part 6 7 part 0 ]node  wrong-sign -> 6 }T
\ ---- Nodes that are a form of Lean's own, as a pair of parentheses.
: formed ( from to -- )   \ such a node: its first token and its last are signs
  {: from to :}  from to false true form-told  from from to ['] spans? sign-told  to 1- from to ['] spans? sign-told ;
\ ---- Signs that no one wrote: x w p, where a word made the w.
: conditioned ( -- )
  pieces-clear s" x p w" pieces-text!  0 closed whole s" x" 0 1 token part+
  s" w" 4 5 lean-sign part+ s" p" 2 3 token part+  made-text 2drop ;
: another ( from to -- ) false false form-told ;   \ a node that is no form of Lean's own
: taking-on ( from to -- ) true true form-told ;   \ one of Lean's, with whatever follows
: signed-by ( form? from to -- )   \ one that has the w
  {: form? from to :}  from to false form? form-told  2 from to ['] spans? sign-told ;
T{ conditioned  wrong-sign -> -1 }T
T{ conditioned 0 5 another  wrong-sign -> 4 }T          \ x w p is a value of something else
T{ conditioned 0 3 another  wrong-sign -> 4 }T
T{ conditioned 0 1 another 2 5 another 4 5 another 5 0 another  wrong-sign -> -1 }T   \ not over it
T{ conditioned 0 5 false true form-told  wrong-sign -> -1 }T
T{ conditioned 0 5 taking-on  wrong-sign -> 4 }T
T{ conditioned 0 5 another true 2 5 signed-by  wrong-sign -> -1 }T   \ the w itself is Lean's
T{ conditioned 0 5 another true 2 5 signed-by false 2 5 signed-by  wrong-sign -> 4 }T   \ not in each reading
T{ conditioned 0 5 another false 2 5 signed-by true 2 5 signed-by  wrong-sign -> 4 }T
\ What stands before it goes back to the sign before that, or a step's first word, over all between.
: b-w-c ( xt -- )   \ s a b w c, xt ( p -- p ) on the s
  {: xt :}  pieces-clear s" s a b w c" pieces-text!  0 closed whole s" s" 0 1 token xt execute part+
  s" a" 2 3 token part+ s" b" 4 5 token part+ s" w" 6 7 lean-sign part+ s" c" 8 9 token part+  made-text 2drop ;
T{ ' as-head b-w-c 2 9 another  wrong-sign -> 6 }T
T{ ' as-head b-w-c 4 9 another  wrong-sign -> 6 }T
T{ ' as-head b-w-c 0 9 another  wrong-sign -> -1 }T
T{ ' noop b-w-c 0 9 another  wrong-sign -> 6 }T
T{ ' as-sign b-w-c 0 1 formed 0 9 another  wrong-sign -> -1 }T
\ A sign with nothing before it must be a form of Lean's own; a word of the text itself need not.
T{ ' as-sign b-w-c  wrong-sign -> 0 }T
T{ ' as-sign b-w-c 0 1 another 0 0 1 ' spans? sign-told  wrong-sign -> 0 }T
T{ ' as-sign b-w-c 0 1 formed  wrong-sign -> -1 }T
T{ :noname as-sign as-head ; b-w-c  wrong-sign -> -1 }T
\ A name that is a value: Lean's name, or a node by itself, or in a form of Lean's own, in each reading.
: named-n ( -- )   \ f n x, the n a value
  pieces-clear s" f n x" pieces-text!  0 closed whole s" f" 0 1 token part+
  s" n" 2 3 token as-name part+ s" x" 4 5 token part+  made-text 2drop ;
: in-node ( form? name? from to -- )   \ one with the n
  {: form? name? from to :}  2 3 name? token-met  from to false form? form-told  2 from to ['] argument? sign-told ;
T{ named-n  wrong-sign -> -1 }T
T{ named-n false true 0 5 in-node  wrong-sign -> -1 }T
T{ named-n false false 0 5 in-node  wrong-sign -> 2 }T
T{ named-n false false 2 3 in-node 0 5 another  wrong-sign -> -1 }T
T{ named-n true false 0 5 in-node  wrong-sign -> -1 }T
T{ named-n false true 0 5 in-node false false 0 5 in-node  wrong-sign -> 2 }T
\ The → behind a variable: only in a form of Lean's that binds one, in each reading, whatever is before it.
: closing-sign ( binds? form? -- )   \ v → b
  pieces-clear s" v b →" pieces-text!  0 closed whole s" v" 0 1 token part+
  s" →" 4 7 token as-binding part+ s" b" 2 3 token part+  made-text 2drop
  0 7 false 3 roll form-told  binds-told  2 0 7 ['] argument? sign-told ;
T{ false true closing-sign  wrong-sign -> 4 }T
T{ true true closing-sign  wrong-sign -> -1 }T
T{ true true closing-sign  false binds-told 2 0 7 ' argument? sign-told  wrong-sign -> 4 }T
T{ true true closing-sign  0 place-at sign-taken?  2 place-at sign-taken?  2 place-at open-variable? -> false false true }T
\ Which sign it is, and whether our words wrote it, for the message.
T{ conditioned 0 5 another  2 place-at dup sign-taken? swap place-token s" w" str=  0 place-at sign-taken? -> true true false }T
T{ named-n false false 0 5 in-node  2 place-at sign-taken? -> false }T
\ A line knows where its block begins; a part without a text is none.
: two-lines ( -- )
  pieces-clear s" a b" pieces-text!  lines-new s" " 0 0 token as-line part+
  s" a" 0 1 token as-line part+ s" b" 2 3 token as-line part+  made-text 2drop ;
T{ two-lines  wrong-sign -> -1 }T
T{ two-lines 4 8 another  wrong-sign -> 2 }T
T{ two-lines 4 8 false true form-told  wrong-sign -> -1 }T
\ A node of the sign alone says nothing of its values. A sign without values is a node by
\ itself; if it is in another, Lean gave it values.
T{ anew node[ 2 3 part 2 ]node a+b (a+b)*c  wrong-sign -> -1 }T
: valueless ( -- )   \ 0 1, 0 a sign
  pieces-clear s" 0 1" pieces-text!  0 closed whole  70 70 whole s" 0" 0 1 token made-by part+ part+
  s" 1" 2 3 token part+ made-text 2drop ;
T{ valueless  wrong-sign -> 0 }T
T{ valueless node[ 0 1 part 0 ]node  wrong-sign -> -1 }T
T{ valueless node[ 0 1 part 2 3 part 0 ]node  wrong-sign -> 0 }T
\ A sign that is a node by itself beside its values is told so; one without values is not.
T{ valueless 0 0 3 ' spans? lone-sign-told  wrong-sign -> 0 }T
T{ anew a+b node[ 0 5 part 6 7 part 8 9 part  6 0 9 ' spans? lone-sign-told  outer @ node-closed  wrong-sign -> -1 }T
\ One of a row need only end where its value does, if another sign stands before that.
: *-in-row ( -- ) node[ 4 5 part 6 7 part 8 9 part 6 ['] spans-rest? ]node-by ;
T{ anew a+b *-in-row  wrong-sign -> 8 }T
\ And one behind a name only where that ends: h : a = b is one node behind generalize.
: named-sign ( n -- )   \ x a * b in one node, * of a and b; n: how many parts x a are
  pieces-clear s" x a b *" pieces-text!  0 closed whole s" x" 0 1 token part+
  70 70 whole s" a" 2 3 token part+ s" *" 6 7 token made-by part+ s" b" 4 5 token part+ part+ made-text 2drop
  node[ 1 = if 0 3 part else 0 1 part 2 3 part then 4 5 part 6 7 part 4 ['] spans-end? ]node-by ;
T{ 2 named-sign  wrong-sign -> -1 }T
T{ 1 named-sign  wrong-sign -> 6 }T
: rowed ( -- p )   \ a > b > c, the second made first
  s" b" 0 1 token {: b' :}  75 75 whole  b' part+  s" >" 4 5 token made-by part+  s" c" 2 3 token part+ {: bc :}
  75 75 whole  s" a" 6 7 token part+  s" >" 8 9 token made-by part+  bc part+ operands-marked ;
T{ rowed s" a > b > c" made= -> true }T
: row[ ( -- ) node[ 0 1 part 2 3 part 4 5 part 6 7 part 8 9 part ;
: ]row ( at -- ) ['] spans-rest? ]node-by ;
T{ row[ 2 ]row row[ 6 ]row  wrong-sign -> -1 }T
T{ rowed made-text 2drop  node[ 0 1 part 2 3 part 4 5 part 2 ]row row[ 6 ]row  wrong-sign -> 8 }T
T{ rowed made-text 2drop  row[ 2 ]row  node[ 0 1 part 2 5 part 6 7 part 8 9 part 6 ]row  wrong-sign -> 4 }T
\ With parentheses around each of these values, for that text alone; not within a function
\ of a ·, which they would end.
T{ 80 80 81 grouping true operands-closed s" ( ( a + b ) * c )" made= -> true }T
T{ 2 11 formed 0 17 formed
   node[ 4 5 part 6 7 part 8 9 part 6 ]node  node[ 2 11 part 12 13 part 14 15 part 12 ]node  wrong-sign -> -1 }T
\ No blank goes before a parenthesis where none stood before the value.
: tight-value ( -- p )   \ f with a + b behind it, no blank between
  pieces-clear s" f a b +" pieces-text!  0 closed whole s" f" 0 1 token part+
  0 closed whole s" a" 2 3 token glued part+ s" +" 6 7 token made-by part+ s" b" 4 5 token part+ operands-marked  part+ ;
T{ tight-value s" fa + b" made=  tight-value true operands-closed s" f(a + b )" made= -> true true }T
\ (They are part of the value, and not of what its own sign makes.)
T{ 80 80 81 grouping true operands-closed made-text 2drop  2 11 formed 0 17 formed
   node[ 4 5 part 6 7 part 8 9 part 6 ]node  node[ 4 9 part 12 13 part 14 15 part 12 ]node  wrong-sign -> 8 }T
T{ 80 80 81 grouping true operands-closed  false operands-closed s" a + b * c" made= -> true }T
T{ 80 80 81 grouping true operands-closed made-text 2drop  80 80 81 grouping s" a + b * c" made= -> true }T
\ The parentheses stand at the ends of what they hold.
T{ 0 closed whole s" a" 7 8 token part+ level-max nothing placed made-text 2drop
   0 text-place 2 text-place 4 text-place -> 7 7 8 }T

\ Asked for by a word: parentheses that no sign needs; a piece that nothing joins; one with no
\ blank before it; one that ends where a sign as loose as its last operand would read on.
T{ a parenthesized b plus s" ( a ) + b" made= -> true }T
T{ a b plus apart dup piece-end 66 = swap first-part first-part piece-text s" a" compare 0= -> true true }T
T{ a b plus apart c times s" ( a + b ) * c" made= -> true }T
T{ 0 closed whole a part+ b glued part+ c part+ s" ab c" made= -> true }T
T{ a glued s" a" made= -> true }T
T{ a 25 open-to piece-end  a 25 open-to 30 open-to piece-end -> 25 25 }T
T{ a 25 open-to 0 26 placed s" ( a )" made= -> true }T
\ A function's last argument that reads on (v: x binds as a name and has an open end) stands
\ as it is, and gets the parentheses itself when something may follow: another argument, a
\ sign behind the application or behind a sign that ends in it. Not where the sign itself
\ would read on, or binds too loosely.
: open-end ( -- p ) level-max 0 whole b part+ ;
: applied-a ( arg -- p ) level-lead closed whole application a part+ swap part+ ;
T{ open-end applied-a dup piece-end swap level-max nothing placed s" ( a b )" made= -> 0 true }T
T{ open-end applied-a level-lead level-max placed s" a ( b )" made= -> true }T
T{ open-end applied-a level-lead 0 placed dup piece-end closed = swap last-part piece-end closed = -> true true }T
T{ c open-end applied-a plus 50 51 placed s" c + a ( b )" made= -> true }T
T{ c open-end applied-a plus 50 66 placed s" ( c + a b )" made= -> true }T
T{ c open-end plus 50 51 placed s" ( c + b )" made= -> true }T
T{ c open-end applied-a plus 66 nothing placed s" ( c + a b )" made= -> true }T
T{ open-end applied-a apart level-lead level-max placed s" a ( b )" made= -> true }T
\ Of several arguments the last alone; a closed one never.
T{ level-lead closed whole application a part+ c part+ open-end part+ 0 0 placed s" a c ( b )" made= -> true }T
T{ b applied-a 0 0 placed s" a b" made= -> true }T
\ The parts, one behind the other; what stands between the first and the last.
: listed ( -- p ) 0 closed whole a part+ b part+ c part+ ;
T{ listed first-part dup piece-text s" a" compare swap next-part dup piece-text s" b" compare
   swap next-part next-part -> 0 0 0 }T
T{ a first-part -> 0 }T
T{ 0 closed whole a part+ b part+ b part+ c part+ inside s" b b" made= -> true }T

\ ---- Lean text, kept at its column (in characters, not bytes) on lines of its own.
s\" x\n \xc3\xa9\xc3\xa9 lean[ y\n  z ]lean" pieces-text!
T{ 0 closed whole a part+ s\" y\n  z" 14 19 lean-token part+ b part+
   s\" a\n          y\n  z\n b" made= -> true }T
T{ s" y" 0 1 lean-token s\" \ny\n" made= -> true }T
\ The text of a kept token is a copy, also when the copies move to a larger place.
create passing 8 allot
: passing! ( c-addr u -- c-addr' u ) tuck passing swap move passing swap ;
: many-kept ( -- ) 3000 0 do s" more" passing! 0 4 kept-token drop loop ;
T{ s" one" passing! 0 3 kept-token s" two" passing! 4 7 kept-token many-kept  0 closed whole rot part+ swap part+ s" one two" made= -> true }T
\ (No parentheses go around it: a tree in which it is not one part is refused.)
T{ s" y" 0 1 lean-token level-max dup placed s\" \ny\n" made= -> true }T
T{ s" y" 0 1 lean-token 0 nothing placed s\" \ny\n" made= -> true }T

\ ---- Places. The made text is `x\n   ya yb\n z`: x of 0..2, Lean text of 10..15, z of 20..21.
s"           ya yb" pieces-text!
: three ( -- c-addr u ) 0 closed whole s" x" 0 2 token part+ s" ya yb" 10 15 lean-token part+
  s" z" 20 21 token part+ made-text ;
T{ three s\" x\n          ya yb\n z" compare -> 0 }T
T{ 0 place-at place-size @ 0 place-at place-raw @ 12 place-at place-raw @ -> 1 false true }T
T{ 0 text-place 12 text-place 15 text-place 16 text-place 19 text-place -> 0 10 13 14 20 }T
\ Blanks belong to the token before them; a place behind the last byte is the last one's end.
T{ 1 text-place 11 text-place 17 text-place 20 text-place 99 text-place -> 1 2 15 21 21 }T
\ The end of a token of Lean's: the word's own end, or that many bytes on in Lean text.
T{ 1 text-end 14 text-end 17 text-end 20 text-end -> 2 12 15 21 }T
variable places   : counted-place ( place -- ) place-from @ places +! ;
T{ 0 places ! ' counted-place places-each places @ -> 30 }T
T{ 7 ' drop places-each -> 7 }T

\ ---- State: a made text twice, and a new command.
T{ a b plus dup s" a + b" made= swap s" a + b" made= -> true true }T
T{ pieces-clear a s" a" made= -> true }T

\ ---- No memory: a THROW, and the next command is read again.
T{ pieces-free pieces-clear a s" a" made= -> true }T
: many ( n -- p ) 0 closed whole swap 0 ?do a part+ loop ;
T{ 5000 many made-text nip -> 9999 }T
T{ 4999 place-at place-made @ 4998 = -> true }T
\ A line that no block holds begins at the left edge. (With the column -1 of no block the
\ writing went on until no memory was left.)
T{ 0 closed whole a part+ b as-line part+ s\" a\nb" made= -> true }T
\ A deep piece: one pair of parentheses to a level.
: nested ( n -- p ) a swap 0 ?do a swap plus loop ;
T{ 200 nested made-text nip -> 1597 }T

\ ---- Short memory: every request refused once is the THROW text-full, and the same command
\ is made after it.
T{ outcome-full ' ?room catch nip  outcome-ok ?room -> text-full }T
[defined] replace-word [if]
variable granted   \ how many requests are granted before one is refused; -1: all
: ?granted ( outcome -- )
  ok? 0= if text-full throw then  granted @ dup 0= if text-full throw then
  0> if -1 granted +! then ;
' ?granted ' ?room replace-word
: one-command ( -- u ) pieces-free pieces-clear a b plus made-text nip ;
: refused? ( n -- flag )   \ with n requests granted; the THROW is text-full, or none came
  granted !  ['] one-command catch  -1 granted !
  dup 0= if nip exit then  text-full <> abort" another THROW" true ;
: until-granted ( -- n ) 0 begin dup refused? while 1+ repeat ;
\ (4 slabs, 4 pieces, 2 blanks, and the bytes and a place for each of the 3 tokens.)
T{ until-granted one-command -> 16 5 }T
[then]
pieces-free
\ ---- source.fs's words for a text's blanks and lines, which the pieces use.
T{ s\"  \t a b \n" lfa-trim s" a b" compare -> 0 }T
T{ s"  " lfa-trim nip  s" " lfa-trim nip -> 0 0 }T
: line-start-at ( n -- n' ) s\" ab\ncd\n" drop swap lfa-line-begin ;
T{ 0 line-start-at 2 line-start-at 3 line-start-at 5 line-start-at 6 line-start-at -> 0 0 3 3 6 }T

\ ---- A sign of Lean's is met by a token that is no name; a block of steps is known by its end.
: sign-placed ( -- ) pieces-clear  s" usr" 0 3 lean-sign made-text 2drop ;
T{ sign-placed 0 3 true token-met unmet 0<>   sign-placed 0 3 false token-met unmet -> true 0 }T
: block-in ( -- p ) 0 closed whole s" b" 0 1 token part+ steps-on ;
\ A rule with a mark: seen from what holds it; its own marks are taken off, and one inside is told.
: ruled ( p -- p' ) 0 closed whole s" ↑" 0 3 lean-sign part+ swap part+ rule-on ;
: b-piece ( -- p ) s" b" 0 1 token ;   : in-one ( p -- p' ) 0 closed whole swap part+ ;
T{ b-piece ruled in-one in-one ' marked? anywhere?  b-piece ' marked? anywhere? -> true false }T
T{ b-piece in-one b-piece ruled part+ ' marked? part-that marked?  b-piece in-one ' marked? part-that
   b-piece ' marked? part-that -> true 0 0 }T
\ A line of its own at any depth: then a piece is not flat.
T{ b-piece in-one flat?  b-piece as-line in-one flat?  b-piece as-line in-one in-one in-one flat? -> true false false }T
T{ b-piece has-mark?  b-piece ruled in-one has-mark?  b-piece ruled in-one marked? -> false true false }T
T{ b-piece ruled ruled dup mark-inside? swap has-mark?  b-piece ruled in-one ruled mark-inside?
   b-piece in-one mark-inside? -> false false true false }T
T{ block-in ends-in-steps?  0 closed whole block-in part+ ends-in-steps?
   block-in parenthesized ends-in-steps?  s" b" 0 1 token ends-in-steps? -> true true false false }T
.( tests/text/piece.fs: all tests passed) cr bye
