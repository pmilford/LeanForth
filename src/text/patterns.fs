\ Patterns of a LeanForth text: x, _, -, rfl, << a b >>, a | b, hx of[ x 1 = ]
\ (docs/user/LF_TEXT.md).
\ Untrusted, as read.fs, whose words these are.
\
\   one-pattern ( c-addr u -- p )   the pattern that this token begins; the-token is the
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
\ Each of p | q | r is for a goal of its own, and has the names that it gives.
: bars# ( p -- n )
  1 swap first-part begin dup while swap 1+ swap next-part repeat drop 2/ ;
: local-text ( k -- c-addr u ) rd rd-locals slab-at 2@ unquoted ;
: named-alike? ( k j -- k flag ) over local-text rot named-at? nip nip ;
: times-named ( k from -- n )   \ the name of place k, in the list from there on
  over swap ['] named-alike? count-index
  swap locals# ['] named-alike? count-index  swap - ;
: names-of-some ( n from -- )   \ those of fewer than n
  over 1 = if 2drop exit then  locals# over ?do  2dup i swap times-named >
    if i local-text drop given-in-some then  loop 2drop ;
: one-pattern ( c-addr u -- p )
  locals# >r  single wrapped bars  dup bars# r> names-of-some ;
: this-pattern ( -- p ) the-token one-pattern ;
: tuple-end? ( c-addr u -- flag ) 2dup s" >>" lfa-token= >r s" ⟩" lfa-token= r> or ;
\ The parts of a pattern in brackets: ends? ( c-addr u -- flag ) tells the word that
\ closes it; one ( -- p ) reads the part that the last token begins, and a token more.
: ?token-there ( -- ) the-token nip 0= s" the text ends inside this pattern" ?refuse ;
: parts-end? ( ends? one p -- ends? one p flag ) ?token-there the-token 4 pick execute ;
: next-part+ ( ends? one p -- ends? one p' ) over execute part+ ;
: parts-by ( ends? one p "parts end" -- p )
  next-token 2drop  parts-end? 0= if
    next-part+  begin parts-end? 0= while comma part+ next-part+ repeat  then nip nip ;
: tuple-from ( c-addr u "patterns >>" -- p )   \ Lean's opening signs
  2>r ['] tuple-end? ['] this-pattern 2r> stands-for wrapped parts-by
  s" ⟩" stands-for part+ ;
: tuple-pattern ( "patterns >>" -- p ) s" ⟨" tuple-from ;
: bracketed-parts ( one bracket "parts ]" -- p )   \ of Lean's signs, commas between
  >r ['] list-end? swap  r@ bracket-open stands-for wrapped parts-by
  r> bracket-close stands-for part+ ;
: tuple-names ( "patterns ]" -- p ) ['] this-pattern round-signs bracketed-parts ;
' tuple-names is pair-names
\ struct[ field a  field b := p  .. ], a structure's parts by their names:
\ { a , b := p , .. }. field a alone binds a.
: lone-text ( p | 0 -- c-addr u )   \ none of a piece with parts
  dup if dup first-part if drop 0 then then  dup if piece-text else 0 then ;
: token-is? ( p | 0 c-addr u -- flag ) rot lone-text lfa-token= ;
: assigned+ ( p -- p )   \ := and the pattern behind it
  here-token part+  next-token one-pattern part+ ;
: field-pattern ( "NAME" -- p )   \ behind field; := p can follow
  name-token 2drop here-token wrapped  s" :=" ahead? if assigned+ exit then
  the-token local+  the-token drop over first-part binds-itself  next-token 2drop ;
: struct-part ( -- p )
  the-token s" .." lfa-token= if here-token next-token 2drop exit then
  the-token s" field" lfa-token= 0=
  s" 'field' and a name stand in the struct[ ] of a pattern" ?refuse
  field-pattern ;
: struct-pattern ( "fields ]" -- p ) ['] struct-part curly-signs bracketed-parts ;
: tuple-begins? ( c-addr u -- flag )
  2dup s" <<" lfa-token= >r s" ⟨" lfa-token= r> or ;
: bracket-pattern ( c-addr u -- xt | 0 )   \ which reads the rest of it
  2dup s" tuple[" lfa-token= if 2drop ['] tuple-names exit then
  s" struct[" lfa-token= if ['] struct-pattern else 0 then ;
: opened-pattern ( c-addr u -- p true | c-addr u false )   \ one of several parts
  2dup tuple-begins? if 2drop tuple-pattern true exit then
  2dup bracket-pattern dup if nip nip execute true then ;
: alternatives ( -- p )   \ ( p | q ) in another pattern
  here-token wrapped  next-token one-pattern  the-token s" )" lfa-token= 0=
  s" ')' stands behind these patterns" ?refuse  part+ here-token part+ ;
:noname ( c-addr u -- p )
  opened-pattern if exit then
  2dup s" @<<" lfa-token= if 2drop s" @⟨" tuple-from exit then
  s" (" lfa-token= if alternatives else the-token pattern-name then ; is pattern
: patterns-to ( p "patterns ]" -- p )
  next-token 2drop  begin the-token list-end? 0= while
    this-pattern level-max level-max placed part+ repeat ;

\ ---- Variables without a type. The parts of a pair can have the names: var: << a b >>,
\ and var: tuple[ a b ] for (a, b); those of a structure var: struct[ field a field b ].
: name-or-pattern ( c-addr u -- p )
  opened-pattern 0= if 2dup ?name local+ here-token then ;
\ (fun { a } => is for Lean a function of an implicit variable a, and no pattern.)
: field-alone? ( p -- flag )   \ struct[ field a ]
  first-part dup lone-text s" {" lfa-token= 0= if drop false exit then
  next-part dup lone-part 0<>  swap next-part lone-text s" }" lfa-token= and ;
: ?field-alone ( p -- )
  field-alone? s" one field alone says its pattern here: field NAME := NAME" ?refuse ;
: names-or-pattern ( p c-addr u -- p ) name-or-pattern dup ?field-alone part+ ;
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
