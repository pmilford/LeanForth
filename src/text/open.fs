\ Variables and brackets of a LeanForth text: words that stay open until another closes
\ them (docs/design/LEANFORTH_TEXT.md, sections 3 and 4; docs/user/LF_TEXT.md). Untrusted,
\ as read.fs, whose words these are.
\
\ T explicit: x opens the variable x of type T, and from there on x can be named. `fun`,
\ `∀` and `∃` close the newest one that is open, around the one value that stands behind
\ it. Those still open at a declaration's `:=` are its own. `<< a b >>` takes every value
\ written inside. Values below an open variable or bracket cannot be taken before it is
\ closed: the stack's floor is raised.
\
\   explicit implicit strict-implicit instance ( T "x" -- )  and the same words with -all
\       ( T "names ]" -- ): a variable, or some of one type
\   bounded ( s "x" -- )  a variable x in s: the word is the sign with a colon, `∈:`
\   arrow-closed comma-closed exists-closed ( v -- v )  the word itself begins the term
\   variables-taken ( -- )  all that are open are the declaration's
\   bracket: ( "name" "open" "close" -- )  signs of Lean's; bracket-opened, bracket-closed
\       ( bracket -- | v )
\
\ Example (rows.fs has the spellings):
\   s" def f := Nat explicit: x  x x +  fun  end f" 0 command-read drop command-text type
\                              \ prints def f := fun ( x : Nat ) => x + x
\
\ State: rd-opened of read.fs's record. The brackets are constant after loading.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./read.fs

text-open
lf-text-private set-current

\ A word ( .. c-addr u "x" -- ), given Lean's word: step-row typed-step have by-have:
: step-row ( "word" "lean" "spelling" -- )
  ' parse-name {: xt a u :}  :noname a u postpone sliteral xt compile, postpone ;
  spelled ;

\ ---- What is open.
: opened# ( -- n ) rd rd-opened slab-count ;
: newest ( -- a-addr ) rd rd-opened slab-last ;
\ The last of what these words take from the stack: the floor is where they leave it.
: locals# ( -- n ) rd rd-locals slab-count ;
\ What a name in the text means where a block begins is given back where it ends.
: scope-kept ( a-addr -- )
  {: o :}  rd rd-hidden @ o op-hidden !  rd rd-patterned @ o op-patterned ! ;
\ (names: how many of the last that can be named are its own.)
: opened-laid ( piece names takes style a-addr -- a-addr )
  tuck op-style !  swap rd rd-optional @ 0= and over op-takes !
  swap locals# swap - over op-locals !  tuck op-piece ! ;
: opened-where ( a-addr -- )
  rd rd-running @ over op-at !  dup scope-kept  rd rd-floor @ swap op-floor ! ;
: opened+ ( piece names takes style -- )
  rd rd-opened slab-claim-zeroed ?room  opened-laid opened-where  depth rd rd-floor ! ;
: newest-forgotten ( -- )
  newest op-floor @ rd rd-floor !  newest op-hidden @ rd rd-hidden !
  newest op-patterned @ rd rd-patterned !
  newest op-locals @ rd rd-locals slab-cut
  rd rd-opened slab-drop ;
\ Refusals that tell which word is open, and in which line of the text it stands.
: opener-of ( a-addr -- c-addr u )
  op-at @ {: at :}  rd rd-text 2@ at /string lfa-token-of ;
: line-of ( from -- n )
  1+ >r  0 rd rd-text 2@ drop r> [: 2drop 1+ ;] lines-each ;
: still-open+ ( a-addr -- )
  s" ; '" why+  dup opener-of why+  s" ' of line " why+  op-at @ line-of count+
  s"  is still open" why+ ;
: refuse-open ( c-addr u -- )
  why+  opened# if newest still-open+ then  s" " refuse ;
: ?refuse-open ( flag c-addr u -- ) {: flag a u :} flag if a u refuse-open then ;
\ (Those of a pattern or a condition hold on in the block that it opens, and end with it.)
: names-stay ( n -- ) newest op-locals +! ;   \ the newest n are not its own
\ What is opened now is a text of its own: the names before it are none in it.
: names-hidden ( -- ) locals# rd rd-hidden !  rd rd-patterned off ;

\ ---- Signs around some values: Lean's, laid down one behind the other.
\ Before the signs stands what each closing word of the text does ( i*v -- j*v ) where
\ such a bracket is the newest open thing, 0 for nothing: ] , `end NAME` and ) .
0 constant at-square   1 constant at-end   2 constant at-round   3 constant closers
: bracket: ( "name" "open" "close" -- )
  create closers 0 ?do 0 , loop  parse-name counted, parse-name counted, ;
: closes ( xt closer bracket -- )
  context-sealed? abort" open.fs: closes after context-new"  swap cells + ! ;
: bracket-open ( bracket -- c-addr u ) closers cells + count ;
: bracket-close ( bracket -- c-addr u ) closers cells + counted-next count ;
bracket: round-signs ( )
bracket: curly-signs { }
bracket: double-signs ⦃ ⦄
bracket: square-signs [ ]
bracket: joined-signs ( )   \ of variables behind one sign, each in its own

\ ---- A variable, or some of one type: a piece ( x y : T ).
: wrapped ( p -- p' ) level-max closed whole swap part+ ;
\ The names of a pattern, once it is over.
: ?pattern-local ( c-addr u -- ) 2dup pattern-name? if local+ else 2drop then ;
: pattern-names+ ( c-addr u -- )   \ (`name and ``name are values, and bind nothing)
  2dup s" `" string-prefix? if 2drop else ['] ?pattern-local names-in then ;
\ A Lean text may give names to what stands behind it, if one of these is in it. Which
\ they are only Lean can tell, so each of its names is taken for one; and the first behind
\ these is one whatever it is, unless a colon comes before it: let succ := .. hides
\ Nat.succ, have := succ n does not. In let some b ← e and let some b := e | other it is a
\ constructor, which takes e apart; let some b := e makes a function some.
name-table: naming-words   naming-words these-names let have mut rec erased
s" variable" naming-words name-entry
: gives-name? ( c-addr u -- flag ) naming-words name-table-find 0<> ;
: named-behind? ( end c-addr -- flag )   \ end: that of a naming word, or 0
  over if over - s" :" search nip nip 0= else drop then ;
: name-bound ( c-addr u naming? -- )
  >r 2dup pattern-name? r> or if name-known else 2drop then ;
: before ( c-addr u c-addr' u' -- c-addr u" flag )   \ false: that sign is not in it
  2over 2swap search >r nip - r> ;
: name-between? ( c-addr u -- flag )   \ something stands there, and no type
  2dup s" :" search nip nip if 2drop false else lfa-token-of nip 0<> then ;
: taken-by-arrow? ( c-addr u -- flag )
  s" ←" before if name-between? else 2drop false then ;
\ Behind such a word, or in braces, a | belongs to something else.
name-table: bar-words   bar-words these-names match with fun do let have if for try return
: plain-value? ( c-addr u -- flag )
  2dup s" {" search nip nip if 2drop false exit then
  false -rot [: bar-words name-table-find 0<> or ;] names-in 0= ;
: with-other? ( c-addr u -- flag )   \ b := e | other
  2dup s" :=" before drop  2dup name-between? 0= if 2drop 2drop false exit then
  nip 2 + /string  s"  | " before if plain-value? else 2drop false then ;
: takes-apart? ( text-end c-addr -- flag )   \ what stands behind let
  tuck - lfa-next-token 2drop  2dup taken-by-arrow? if 2drop true else with-other? then ;
: ?text-local ( text-end end c-addr u -- text-end end' )
  2dup gives-name? if + nip  2dup takes-apart? 0= and exit then
  3dup drop named-behind? name-bound drop 0 ;
: gives-names? ( c-addr u -- flag ) false -rot [: gives-name? or ;] names-in ;
: lean-names-bound ( c-addr u -- )   \ of a Lean text
  2dup gives-names? if 2dup + 0 2swap ['] ?text-local names-in 2drop else 2drop then ;
\ A command of Lean's where none is open, else a value.
: lean-text ( "text" c-addr u -- | v )
  lean-begun  in-header? if true rd rd-lean-header ! then
  between? if none-taken lean-to dup piece-text lean-names-bound whole-command
  else lean-to then ;
\ The names of a pattern that is a piece. A type behind a colon binds none, and in ~q( )
\ only what $ takes in is one: the others are the library's.
: behind-type ( part -- part' | 0 )   \ the next one but a colon and its type
  next-part dup 0= if exit then  dup piece-text s" :" lfa-token= 0= if exit then
  next-part dup if next-part then ;
: name-in-front ( c-addr u -- )   \ (Lean gives each, and does not record those of ~q( ))
  2dup name? if 2dup name-size nip name-known else 2drop then ;
: dollar-named ( c-addr u -- )   \ $x, $x:term, %$x, [$[$xs],*]; any name, zero too
  begin [char] $ byte-scan dup while 1 /string 2dup name-in-front repeat 2drop ;
: dollar-names ( p -- ) recursive   \ (a type binds here too: (x : $T))
  dup first-part ?dup 0= if piece-text dollar-named exit then
  nip begin dup while dup dollar-names next-part repeat drop ;
\ ~q( ), and a quotation of syntax: `( ), `(tactic| ) and `[[ ]].
: pattern-quote? ( p -- flag )
  dup first-part ?dup if nip then  piece-text
  2dup s" ~q(" lfa-token= if 2drop true exit then  s" `(" string-prefix? ;
: field-label? ( part -- flag )   \ the field's name in a := p
  next-part dup if piece-text s" :=" lfa-token= then ;
: binds-itself ( c-addr token -- ) piece piece-local ! ;   \ bound there, by itself
: leaf-bound ( p -- )   \ (a field alone is one whatever else has its name: arms.fs)
  dup piece piece-local @ if piece-text local+ else piece-text pattern-names+ then ;
defer pattern-bound ( p -- )
: parts-bound ( part -- )
  begin dup while dup field-label? 0= if dup pattern-bound then behind-type repeat drop ;
:noname ( p -- )
  dup pattern-quote? if dollar-names exit then
  dup first-part ?dup if parts-bound drop else leaf-bound then ; is pattern-bound
: name+ ( p c-addr u -- p ) local+ here-token part+ ;
: one-name ( p "name" -- p ) name-token name+ ;
: anonymous? ( c-addr u -- flag ) s" _" lfa-token= ;
: name-or-none ( p "name" -- p ) name-token 2dup anonymous? if 2drop else name+ then ;
: name-there? ( c-addr u -- c-addr u flag )   \ false at the ]
  2dup s" ]" lfa-token= if false exit then
  2dup name? 0= s" only names stand here, up to ']'" ?refuse 2dup ?all-name true ;
: names-with ( p xt "names ]" -- p )   \ xt ( p c-addr u -- p )
  >r begin next-token name-there? while r@ execute repeat 2drop rdrop ;
: names-read ( p xt "names ]" -- p )   \ one at least
  locals# >r names-with  r> locals# = s" a name must stand between the brackets" ?refuse ;
: names-to ( p "names ]" -- p ) ['] name+ names-read ;
\ Names that are there already, as open[ and hiding[ take them (variables-each has them).
: listed+ ( p c-addr u -- p ) 2drop here-token part+ the-token name-known ;
: names-only ( p "names ]" -- p ) ['] listed+ names-read ;
\ (Lean's own _ for a type, (k : _), is '_ : a value whose piece has no text itself.)
: untyped? ( T -- flag ) piece-text anonymous? ;
: hole-type ( -- v ) ?open level-max closed whole s" _" stands-for part+ ;
\ (Nothing stands for the colon: it has the place of the type.)
: typed ( p T -- p ) >r s" :" r@ piece-place drop dup token part+ r> alone part+ ;
\ The type behind n names: Lean writes no colon where there is no name.
: type+ ( p T n -- p )
  over untyped? if 2drop exit then if typed else alone part+ then ;
\ xt ( p "names" -- p ) reads the names.
: bracket-names ( T style xt -- T p )   \ (x) without a type can be the x that is there
  bound# >r  swap bracket-open stands-for wrapped swap execute
  over untyped? if r> may-be-older else rdrop then ;
: group-open ( T style xt -- p )
  locals# >r  bracket-names swap  locals# r> - type+ ;
: group ( T style xt -- p )
  {: style xt :}  style xt group-open  style bracket-close stands-for part+ ;
: variable-opened ( T style xt takes -- )
  locals# {: style xt takes before :}
  style xt group  locals# before -  dup takes *  style opened+ ;
: ?type ( T -- T ) ?open 1 ?values ;
defer pair-names ( "patterns ]" -- p )   \ patterns.fs: ( a , b )
: explicit-pair ( T "patterns ]" -- )   \ T explicit: tuple[ a b ] is ( ( a , b ) : T )
  locals# {: T before :}
  s" (" stands-for wrapped pair-names part+ T typed s" )" stands-for part+
  locals# before - 1 round-signs opened+ ;
: explicit ( T "x" -- )
  ?type  s" tuple[" ahead? if explicit-pair exit then
  round-signs ['] one-name 1 variable-opened ;
: explicit-all ( T "names ]" -- ) ?type round-signs ['] names-to 1 variable-opened ;
: implicit ( T "x" -- ) ?type curly-signs ['] one-name 0 variable-opened ;
: implicit-all ( T "names ]" -- ) ?type curly-signs ['] names-to 0 variable-opened ;
: strict-implicit ( T "x" -- ) ?type double-signs ['] one-name 0 variable-opened ;
: strict-implicit-all ( T "names ]" -- )
  ?type double-signs ['] names-to 0 variable-opened ;
: instance ( T "x" -- ) ?type square-signs ['] name-or-none 0 variable-opened ;
\ T v default: x is (x : T := v), which a call leaves out: it counts for none.
: default-opened ( T v xt -- )
  rd rd-optional on
  locals# {: v xt before :}  round-signs xt group-open
  s" :=" stands-for part+  v alone part+  round-signs bracket-close stands-for part+
  locals# before - 0 round-signs opened+ ;
: ?type+value ( T v -- T v )
  ?open  values 2 < s" default: takes a type and a value" ?refuse ;
: defaulted ( T v "x" -- ) ?type+value ['] one-name default-opened ;
: defaulted-all ( T v "names ]" -- ) ?type+value ['] names-to default-opened ;

\ ---- A variable without a type, and one in a set or below something.
: bare-opened ( xt -- )
  ?open locals# {: before :}  level-max closed whole swap execute
  locals# before -  dup 0 opened+ ;
: sign-here ( -- p )   \ the word without its colon
  the-token 1- here-place 1- token ;
: bounded ( s "x" -- )
  ?type sign-here level-max closed whole one-name  swap part+ swap alone part+
  1 0 0 opened+  newest op-within on ;

\ ---- Two behind one sign: ⨆ (i : A) (j : B).
: joinable? ( a-addr -- flag )
  dup op-piece @ 0= if drop false exit then
  op-style @ dup 0= over round-signs = or swap joined-signs = or ;
: before-newest ( -- a-addr ) opened# 2 - rd rd-opened slab-at ;
: two-open? ( -- flag )
  opened# 2 < if false else newest joinable? before-newest joinable? and then ;
: ?two-open ( -- )
  two-open? 0= s" two variables stand before this word, each explicit" ?refuse ;
: in-signs ( a-addr -- p ) dup op-piece @ swap op-style @ 0= if parenthesized then ;
: together ( -- )   \ the two newest variables become one that a sign closes
  ?open ?two-open  s" no variable takes it" 0 ?at-most
  newest in-signs newest op-takes @ {: p takes :}  rd rd-opened slab-drop
  newest in-signs level-max closed whole swap part+ p part+  newest op-piece !
  takes newest op-takes +!  joined-signs newest op-style !  newest op-within on ;
\ As it stands behind such a sign or in braces: x, x : T or x ∈ s, without parentheses.
: variable-bare ( -- p )
  newest op-piece @  newest op-style @ dup 0<> swap joined-signs <> and if inside then ;

\ ---- Closing one.
:noname ( -- p ) newest op-piece @ newest-forgotten ; is variable-taken
: variable-open? ( -- flag ) opened# if newest op-piece @ 0<> else false then ;
: ?variable-open ( -- )
  variable-open? 0= s" no variable is open here for this word to close" ?refuse ;
: ?one-value ( v -- v )
  s" one value stands behind a variable" 1 ?at-most 1 ?values ;
\ ∑ x ∈ s with p, f x: p stands behind the variable, before the word that closes it.
: narrowed ( p -- )   \ with
  ?open ?variable-open ?one-value  variable-bare {: p x :}
  level-max closed whole x part+ s" with" stands-for part+ p alone part+
  variable-marked newest op-piece !  0 newest op-style !  newest op-within on ;
\ Lean's text of `∀ x, ∀ y, p` is `∀ x y, p`, unless `apart` keeps them.
: begins-alike? ( v -- flag )
  first-part dup if piece-text the-token lfa-token= then ;
: joins? ( v -- flag ) newest op-within @ if drop false else begins-alike? then ;
: longer ( v -- v )   \ the newest variable goes before those of v
  dup first-part next-part newest op-piece @ +part drop
  dup here-token widen ;
: ?no-condition ( -- )   \ (Lean has none behind the variable of ∀, ∃ and fun)
  newest op-piece @ piece piece-variable @
  s" no condition stands behind this variable in Lean: put it into the value" ?refuse ;
: around ( v sep-addr sep-u -- v )
  2>r  ?no-condition  level-lead 0 whole here-token part+
  level-max closed whole newest op-piece @ part+ part+
  2r> stands-for part+  swap alone part+
  newest op-within @ if apart then ;
: closed-with ( v sep-addr sep-u joins? -- v )
  if 2drop longer else around then  newest-forgotten ;
: ?closing ( v -- v ) ?open ?variable-open ?one-value ;
\ (A function binds as a name does: Lean takes f fun x => e.)
: arrow-closed ( v -- v )
  ?closing dup joins? >r s" =>" r> closed-with  level-max over piece piece-level ! ;
: comma-closed ( v -- v ) ?closing dup joins? >r s" ," r> closed-with ;
\ (After ∃ all variables have parentheses, or none.)
: in-parentheses? ( p -- flag ) first-part piece-text s" (" lfa-token= ;
: as-the-others? ( v -- flag )
  first-part next-part first-part in-parentheses?
  newest op-piece @ in-parentheses? = ;
: exists-closed ( v -- v )
  ?closing dup joins? if dup as-the-others? else false then
  >r s" ," r> closed-with ;

\ { x : T | p }: the variable without its parentheses, and the value.
: in-braces ( v sep-addr sep-u -- v )
  2>r  ?closing  ?no-condition  s" {" stands-for wrapped
  variable-bare part+
  2r> stands-for part+  swap alone part+  s" }" stands-for part+  newest-forgotten ;
: set-closed ( v -- v ) s" |" in-braces ;
: subtype-closed ( v -- v ) s" //" in-braces ;

\ ---- A declaration's own.
: ?all-variables ( a-addr -- )
  dup op-piece @ if drop exit then
  s" a bracket is not closed before this word" why+  still-open+  s" " refuse ;
: opened-at ( k -- a-addr ) rd rd-opened slab-at ;
\ xt ( a-addr -- ) on all that is open from the k-th on; then no more open, their names
\ kept.
: variables-from ( k xt -- )
  over opened# < 0= if 2drop exit then
  over opened-at op-floor @ rd rd-floor !  {: k xt :}
  opened# k ?do i opened-at dup ?all-variables xt execute loop
  k rd rd-opened slab-cut ;
: taken ( a-addr -- ) dup op-piece @ command+  op-takes @ rd rd-explicit +! ;
: variables-taken ( -- ) 0 ['] taken variables-from ;
: ?none-open ( -- )
  opened# 0= if exit then  newest ?all-variables
  s" a variable is open that no word like fun or ∀ has closed" refuse-open ;

\ ---- Brackets.
: bracket-opened ( bracket -- ) ?open >r 0 0 0 r> opened+ ;
: newest-style ( -- bracket | 0 ) opened# if newest op-style @ else 0 then ;
: newest-is? ( bracket -- flag ) newest-style = ;
: ?closes ( flag -- ) 0= s" what is open here is not closed by this word" ?refuse-open ;
: ?its-own ( bracket -- ) newest-is? ?closes ;
: closer-here ( closer -- xt | 0 )
  newest-style dup if swap cells + @ else nip then ;
: closed-by ( i*v closer -- j*v ) ?open closer-here dup ?closes execute ;
: comma ( -- p ) s" ," stands-for ;
\ v1 .. vn before what p has, and commas between them: from the last to the first.
: listed ( v1 .. vn n p -- p )
  swap 0 ?do i if comma +part then swap alone +part loop ;
: enclosed ( v1 .. vn n bracket -- p )
  dup bracket-close stands-for wrapped swap >r listed
  r> bracket-open stands-for +part ;
: bracket-closed ( v1 .. vn bracket -- p )
  ?open dup ?its-own  values 1- swap enclosed  newest-forgotten ;
: tuple-closed ( v1 .. vn bracket -- v ) bracket-closed dots-closed ;

\ ---- Other words around values.
: ascribed ( e T -- v )   \ ( e : T )
  ?open 2 ?values >r s" (" stands-for wrapped swap alone part+ r> typed
  s" )" stands-for part+ dots-closed ;
: ascribed-to-none ( e -- v )   \ ( e : )
  ?type  s" (" stands-for wrapped swap alone part+
  s" :" stands-for part+  s" )" stands-for part+ dots-closed ;
: a-name ( p "name" -- p ) name-token 2drop here-token part+ ;
: named-argument ( v "x" -- v )   \ ( x := v )
  ?type s" (" stands-for wrapped a-name s" :=" stands-for part+ swap alone part+
  s" )" stands-for part+ ;
: at-the-left ( v -- p )   \ a value with a bracket of Lean's behind it
  level-max level-max placed level-max closed whole swap part+ ;
: indexed ( v i -- v )   \ v[i], where no blank may stand
  ?open 2 ?values >r at-the-left
  s" [" stands-for glued part+ r> alone part+  s" ]" stands-for part+ ;
: named-pattern ( x p -- v )   \ x@p, a pattern and a name for all of it
  ?open 2 ?values  over piece-text one-name? 0=
  s" the name of a pattern stands before the pattern" ?refuse
  >r at-the-left  s" @" stands-for glued part+  r> argument part+ ;
: kept-apart ( v -- v ) ?type apart ;
: in-parentheses ( v -- v ) ?type by-parens ;
\ Type and Sort take a universe that has a name: one that stands right before them, a name
\ of nothing else. (In Type Type → both are types, and in ℕ Type → too.) One that an
\ earlier `variable` gives is no obstacle: universe u, {u : Level}, and u Type is Type u.
: own-variable? ( c-addr u -- flag )   \ of this very command
  ['] variable?  rd rd-outer @ rd rd-hidden @ max  rd rd-hidden cell-with ;
: universe-name? ( p -- flag )
  piece-text  2dup s" _" lfa-token= if 2drop true exit then
  2dup name? 0= if 2drop false exit then  2dup spelling if 2drop false exit then
  2dup own-variable? if 2drop false exit then
  2dup takes-of takes-unknown <> if 2drop false else sign-name? 0= then ;
\ And what is made of them: 2, u v max, u 1 +.
name-table: universe-signs
s" max" universe-signs name-entry   s" +" universe-signs name-entry
s" (" universe-signs name-entry   s" )" universe-signs name-entry
: universe-leaf? ( p -- flag )
  dup piece-text {: a u :}  a u universe-signs name-table-find  a u decimal-digits? or
  if drop true else universe-name? then ;
: no-universe? ( p -- flag ) recursive   \ one of its parts is no such
  dup first-part 0= if universe-leaf? 0= exit then  ['] no-universe? part-that 0<> ;
: universe? ( p -- flag ) no-universe? 0= ;
: universe-given? ( | u -- | u flag ) values if dup universe? else false then ;
: sort-word ( | u -- v )
  ?open universe-given? 0= if here-token exit then
  level-lead closed whole here-token part+  swap level-lead nothing placed part+ ;
text-close
base !   \ the BASE this file was loaded with
