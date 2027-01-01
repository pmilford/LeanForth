\ Patterns of a LeanForth text: x, _, -, rfl, << a b >>, a | b, hx of[ x 1 = ]
\ (docs/user/LF_TEXT.md).
\ Untrusted, as read.fs, whose words these are.
\
\   one-pattern ( c-addr u -- p c-addr' u' )   the pattern that this token begins, and the
\       token behind it; the names in it can be used from there on
\   just-pattern patterns-to ( ... "patterns ]" -- p )   one, or some behind a piece
\   untyped untyped-all ( "pattern" -- )   var: x, var:[ x << a b >> ]
\
\ Example:
\   s" def f := var: << a b >> a fun end f" 0 command-read drop command-text type
\                              \ prints def f := fun ⟨ a , b ⟩ => a
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./open.fs

text-open
lf-text-private set-current
\ One value up to a word that ends it: ends? ( c-addr u -- flag ); c-addr u refuses more.
: value-read ( bracket ends? c-addr u "value end" -- p )
  rd rd-running @ {: bracket ends? a u running :}  0 0 0 bracket opened+
  begin next-token 2dup ends? execute 0= while  dup 0= if ?finished then token-run
  repeat 2drop  a u 1 ?at-most  1 ?values  newest-forgotten  running rd rd-running ! ;
\ ---- The type of a pattern, hx of[ x 1 = ]: values up to a `]` of its own.
bracket: type-signs of[ ]
: type-ends? ( c-addr u -- flag )
  s" ]" lfa-token= if newest op-style @ type-signs = else false then ;
: type-read ( "T ]" -- p )
  type-signs ['] type-ends? s" one type stands between of[ and ]" value-read ;
: typed-pattern ( p -- p' )   \ ( hx : T )
  type-read {: p T :}  s" (" stands-for wrapped p part+ T typed s" )" stands-for part+ ;

: list-end? ( c-addr u -- flag ) s" ]" lfa-token= ;
\ ---- Patterns: x, _, -, rfl, << a b >>, tuple[ a b ] of by-intro, a | b; a bar
\ binds before a blank does.
defer pattern ( c-addr u -- p )
: no-name? ( c-addr u -- flag )
  2dup s" -" lfa-token= >r 2dup s" rfl" lfa-token= >r anonymous? 2r> or or ;
: pattern-name ( c-addr u -- p )
  2dup no-name? 0= if 2dup ?name 2dup local+ then 2drop here-token ;
\ (Each of these has read the token behind it, which is the-token then.)
: single ( c-addr u -- p )   \ without a bar
  pattern begin next-token s" of[" lfa-token= while typed-pattern repeat ;
: bars ( p -- p )
  begin the-token s" |" lfa-token= while
    here-token part+ next-token single part+ 0 over piece piece-level ! repeat ;
: one-pattern ( c-addr u -- p c-addr' u' ) single wrapped bars the-token ;
: tuple-end? ( c-addr u -- flag ) 2dup s" >>" lfa-token= >r s" ⟩" lfa-token= r> or ;
: pattern-ended? ( c-addr u ends? -- c-addr u flag )
  {: ends? :}  dup 0= s" the text ends inside this pattern" ?refuse  2dup ends? execute ;
: next-part+ ( p c-addr u one more? -- p c-addr' u' )   \ a comma before all but the first
  {: a u one more? :}  more? if comma part+ then
  a u one execute {: b v :}  part+ b v ;
\ ends? ( c-addr u -- flag ) tells the word that closes it;
\ one ( c-addr u -- p c-addr' u' ) reads a part and the token behind it.
: parts-by ( p ends? one "parts end" -- p )
  false {: ends? one more? :}  next-token
  begin ends? pattern-ended? 0= while  one more? next-part+  true to more?  repeat 2drop ;
: parts-with-commas ( p ends? "patterns end" -- p ) ['] one-pattern parts-by ;
: tuple-from ( c-addr u "patterns >>" -- p )   \ Lean's opening signs
  stands-for wrapped ['] tuple-end? parts-with-commas s" ⟩" stands-for part+ ;
: tuple-pattern ( "patterns >>" -- p ) s" ⟨" tuple-from ;
: tuple-names ( "patterns ]" -- p )
  s" (" stands-for wrapped ['] list-end? parts-with-commas s" )" stands-for part+ ;
' tuple-names is pair-names
\ struct[ field a  field b := p  .. ], a structure's parts by their names:
\ { a , b := p , .. }. field a alone binds a.
: field-bound ( p c-addr u -- p ) local+  true over piece piece-local ! ;
: assigned-pattern ( p -- p' c-addr u )   \ the token := has been read
  wrapped here-token part+  next-token one-pattern {: a u :}  part+ a u ;
: field-pattern ( "NAME" -- p c-addr u )   \ behind field
  name-token here-token {: a u p :}
  next-token s" :=" lfa-token= if p assigned-pattern exit then
  p a u field-bound the-token ;
: struct-part ( c-addr u -- p c-addr' u' )
  2dup s" .." lfa-token= if 2drop here-token next-token exit then
  s" field" lfa-token= 0=
  s" 'field' and a name stand in the struct[ ] of a pattern" ?refuse
  field-pattern ;
: struct-pattern ( "fields ]" -- p )
  s" {" stands-for wrapped  ['] list-end? ['] struct-part parts-by
  s" }" stands-for part+ ;
: tuple-begins? ( c-addr u -- flag )
  2dup s" <<" lfa-token= >r s" ⟨" lfa-token= r> or ;
: bracket-pattern ( c-addr u -- xt | 0 )   \ which reads the rest of it
  2dup s" tuple[" lfa-token= if 2drop ['] tuple-names exit then
  s" struct[" lfa-token= if ['] struct-pattern else 0 then ;
: opened-pattern ( c-addr u -- p true | c-addr u false )   \ one of several parts
  2dup tuple-begins? if 2drop tuple-pattern true exit then
  2dup bracket-pattern dup if nip nip execute true then ;
: alternatives ( -- p )   \ ( p | q ) in another pattern
  here-token wrapped  next-token one-pattern s" )" lfa-token= 0=
  s" ')' stands behind these patterns" ?refuse  part+ here-token part+ ;
:noname ( c-addr u -- p )
  opened-pattern if exit then
  2dup s" @<<" lfa-token= if 2drop s" @⟨" tuple-from exit then
  s" (" lfa-token= if alternatives else the-token pattern-name then ; is pattern
: patterns-to ( p "patterns ]" -- p )
  next-token begin 2dup list-end? 0= while
    one-pattern 2>r level-max level-max placed part+ 2r> repeat 2drop ;

\ ---- Variables without a type. The parts of a pair can have the names: var: << a b >>,
\ and var: tuple[ a b ] for (a, b); those of a structure var: struct[ field a field b ].
: name-or-pattern ( c-addr u -- p )
  opened-pattern 0= if 2dup ?name local+ here-token then ;
: names-or-pattern ( p c-addr u -- p ) name-or-pattern part+ ;
: one-untyped ( p "x" -- p ) next-token names-or-pattern ;
: untyped-to ( p "names ]" -- p )
  0 {: n :}  begin next-token 2dup list-end? 0= while names-or-pattern n 1+ to n repeat
  2drop  n 0= s" a name must stand between the brackets" ?refuse ;
: untyped ( "x" -- ) ['] one-untyped bare-opened ;
: untyped-all ( "names ]" -- ) ['] untyped-to bare-opened ;
\ The name of have and let: a pair can have its place, _ stands for none, and '_ for
\ Lean's own _, which is a name that nothing can say.
: blank-name$ ( -- c-addr u ) s" '_" ;
: name-pair-or-none ( p "x" -- p )
  next-token 2dup anonymous? if 2drop exit then
  2dup blank-name$ lfa-token= if 2drop s" _" stands-for part+ else names-or-pattern then ;
text-close
base !   \ the BASE this file was loaded with
