\ Alternatives and fields of a LeanForth text: fun[ and match[, definitions by cases, and
\ `where` with its fields (docs/user/LF_TEXT.md, "By cases" and "Fields"). Untrusted, as
\ read.fs, whose words these are.
\
\   arm ( | v "|" -- )   an alternative begins: patterns => value; also one of steps, and
\       behind a declaration's statement in the place of := its first equation
\   arm-assigned ( v1 .. vn -- )   the word => behind the patterns
\   fun-arms match-arms ( -- )   fun[ | p => v ], match[ x y | p q => v ]
\   arms-ended ( i*v -- v )   the word ] , where it ends alternatives
\   struct-begun struct-ended ( ... )   struct[ s field a := 1 field b .. ], and its ]
\   fields-begun ( | T -- )   where   field-begun ( "name" -- )   field NAME x T := v
\   any-assigned any-ended ( ... )   := and end, of all that can be open
\
\ Example (rows.fs has the spellings):
\   s" def f Nat Nat → | 0 => 1 | n => n end f" 0 command-read drop command-text type
\                       \ prints def f : Nat → Nat, and | 0 => 1 and | n => n below it
\
\ State: rd-opened of read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./terms.fs
require ./blocks.fs

text-open
lf-text-private set-current
bracket: equation-signs | end         \ the alternatives of a declaration, a fact, a field
bracket: fun-signs [ ]
bracket: match-signs [ ]
bracket: arm-signs => |               \ one of them
bracket: fields-signs where end
bracket: struct-signs { }
bracket: where-signs where-def end      \ the functions behind a declaration
bracket: start-signs ← end             \ the actions of initialize

\ ---- One alternative: op-head is what it has so far, op-noted that its => was read.
: head+ ( p -- ) newest op-head @ swap part+ drop ;
: arm-open? ( -- flag ) arm-signs newest-is? ;
: arm-valued? ( -- flag ) arm-open? if newest op-noted @ else false then ;
: arm-begun ( -- ) here-token wrapped arm-signs list-open  rd rd-patterned on ;
: arm-done ( | v -- )
  newest op-noted @ 0= s" '=>' and a value are missing before this word" ?refuse
  s" one value stands behind '=>'" 1 ?at-most 1 ?values
  alone head+  newest op-head @ newest-forgotten line+ ;
: patterns-taken ( v1 .. vn -- )
  values 0= s" a pattern is missing before this word" ?refuse
  values 0 closed whole listed  dup pattern-bound head+ ;
: case-opened ( -- )   \ steps behind the => of a match that is a step
  newest op-head @  locals# newest op-locals @ -  dup names-stay
  newest-forgotten  case-signs block-opened
  match-acts-signs outside? newest op-acts ! ;
: of-block? ( -- flag )   \ the alternative that is open has steps, or actions
  match-steps-signs outside? match-acts-signs outside? or ;
: arm-assigned ( v1 .. vn -- )   \ =>
  ?open arm-open? arm-valued? 0= and 0=
  s" '=>' stands behind the patterns of an alternative, | p => v" ?refuse
  patterns-taken here-token head+  rd rd-patterned off
  of-block? if case-opened else newest op-noted on then ;

\ ---- What the alternatives belong to.
: arms-opened ( head style -- ) 0 swap block-opened newest op-only on ;
: fun-arms ( -- ) ?open s" fun" stands-for level-max 0 whole swap part+ fun-signs
  arms-opened ;
: match-arms ( -- )
  ?open s" match" stands-for level-lead 0 whole swap part+ match-signs arms-opened ;
: matched ( v1 .. vn -- )   \ match x, y with
  values 0= s" a value to match is missing before '|'" ?refuse
  values 0 closed whole listed head+  s" with" stands-for head+ ;
: equations-opened ( -- ) 0 closed whole equation-signs arms-opened ;
: header-taken? ( | T -- flag )   \ true: a header was open, and has its statement now
  fact-header if fact-stated true exit then
  in-header? if statement-taken in-body rd rd-phase ! true else false then ;
: first-arm? ( -- flag ) last-step 0= ;
: ?arms-open ( i*v -- )   \ before an alternative that is none of steps
  arm-open? if arm-done exit then
  match-signs newest-is? if first-arm? if matched then exit then
  fun-signs newest-is? equation-signs newest-is? or if ?no-values exit then
  header-taken? 0= s" no alternatives are open here" ?refuse  equations-opened ;
: arm-of-steps ( i*v "|" -- j*v flag )   \ true: it began an alternative of steps
  match-steps-signs among? match-acts-signs among? or if
    case-next arm-begun true exit then
  first-signs among? if first-next true exit then
  cases-open? dup if drop alternative true then ;
: arm ( i*v "|" -- )   \ |
  ?open  arm-of-steps if exit then
  arm-open? if arm-valued? 0= if patterns-taken here-token head+ exit then then
  ?arms-open arm-begun ;
: arms-ended ( i*v -- v )   \ ]
  equation-signs outside? 0= ?closes  arm-done steps-done ;
' arms-ended at-square arm-signs closes
: ?equations-done ( | v -- | v )
  arm-open? if arm-done then  equation-signs newest-is? if steps-done then ;

\ ---- where and its fields.
: fields-begun ( | T -- )   \ where
  ?header statement-taken here-token command+ in-body rd rd-phase !
  0 closed whole fields-signs arms-opened ;
: steps-ended-here ( -- | v ) by-signs newest-is? if steps-done then ;
\ struct[ s field a := 1 field b ]: { s with a := 1 , b }.
: struct-begun ( -- ) ?open s" {" stands-for wrapped struct-signs arms-opened ;
: sources-taken ( | s1 .. sn -- )   \ what stands before the first field
  values 0= last-step 0<> or if exit then
  values 0 closed whole listed head+  s" with" stands-for head+ ;
: field+ ( p -- )   \ to the fields, each on a line; those of struct[ have commas too
  struct-signs newest-is? if last-step ?dup if comma part+ drop then then line+ ;
\ The fields of a structure being declared: name, variables, type, and := and a value or
\ none. Those behind it can name it, and it takes nothing there. (One without a type is an
\ inherited one, whose value this is: no new name.)
1 constant with-fields   2 constant with-constructors
: record? ( -- flag ) rd rd-record @ 0<> ;
: inductive? ( -- flag ) rd rd-record @ with-constructors = ;
: field-name-had ( c-addr u typed? -- )   \ for the fields behind it
  record? inductive? 0= and 0= if drop 2drop exit then
  if local+ else name-known then ;
: field-closed ( -- )
  newest op-word 2@  newest op-typed @  newest op-head @  newest-forgotten
  field+  field-name-had ;
: field-noted ( a-addr -- )
  dup op-word 2@ drop text-offset swap op-at @ bound-by ;
: field-binds ( -- )   \ in a pattern
  newest field-noted  newest op-word 2@ drop  newest op-head @ first-part binds-itself ;
: field-named ( -- )   \ field b, whose value has its name
  values 0<> s" ':=' and a value are missing before this word" ?refuse
  rd rd-patterned @ if field-binds then  field-closed ;
: field-done ( | v -- )
  newest op-noted @ 0= if field-named exit then
  s" one value stands behind a field" 1 ?at-most 1 ?values
  alone head+  field-closed ;
: field-stated ( | T k -- ) fact-stated field-closed ;
: plain-field-done ( | v -- )
  steps-ended-here ?equations-done
  record? if fact-header if field-stated exit then then
  field-signs newest-is? if field-done then ;

\ A field in brackets has the words of a variable, A explicit: x. Behind another field it
\ stands above that one's type or value, so it is seen as a field when the next begins.
\ Open, from the oldest on, in: where field f A  B explicit: x  C explicit: y
\     where    field f    [ A below ]  (x : B)    [ C below ]  (y : C)
\     f-th: the last field or where    k-th: the first that has a value below it
: first-variable ( -- k )   \ of those open on top; opened# where there is none
  opened# begin dup if dup 1- opened-at op-piece @ else false then while 1- repeat ;
: floor-over ( k -- n )   \ the stack's floor once the k-th was open
  1+ dup opened# < if opened-at op-floor @ else drop rd rd-floor @ then ;
: above-value? ( k -- flag ) dup floor-over swap opened-at op-floor @ <> ;
: fields-from ( k -- k' )   \ the first from there on that stands above a value
  begin dup opened# < if dup above-value? 0= else false then while 1+ repeat ;
: in-field? ( f -- flag ) opened-at op-style @ field-signs = ;
: field-below ( k -- k' | -1 )   \ the field, or the fields' own, that it stands in
  begin 1- dup 0< if exit then
    dup in-field? over opened-at op-style @ fields-signs = or until ;
: bracketed-from ( -- k f )   \ those from the k-th on are fields, in or behind the f-th
  first-variable dup field-below {: k f :}
  f 0< if opened# f exit then
  f 1+ k = f in-field? and if k fields-from else k then f ;
\ The names of what is open from the f-th on, up to the k-th, can be named no more.
: names-dropped ( k f -- )
  opened-at op-locals @ swap opened-at op-locals @ over - 0 ?do
    dup rd rd-locals slab-remove loop drop ;
: names-settled ( f -- ) opened# swap ?do locals# i opened-at op-locals ! loop ;
: into-group ( p a-addr -- p ) op-piece @ part+ ;
: bracketed-taken ( k f -- p )   \ a piece whose parts are these fields
  {: k f :}  f in-field? if k f names-dropped then
  0 closed whole k ['] into-group variables-from  f in-field? if f names-settled then ;
: lines+ ( p -- ) first-part begin dup while dup next-part swap line+ repeat drop ;
: ?field-done ( | v -- )
  record? inductive? 0= and 0= if plain-field-done exit then
  bracketed-from over opened# = if 2drop plain-field-done exit then
  bracketed-taken {: p :}  plain-field-done  p lines+ ;
: ?fields-open ( -- )
  fields-signs newest-is? struct-signs newest-is? or 0=
  s" a field stands behind where or in struct[" ?refuse  ?no-values ;
: steps-of-field? ( -- flag )
  by-signs newest-is? field-signs outside? and ;
: field-of-struct? ( -- flag ) field-signs newest-is? struct-signs outside? and ;
: struct-around? ( -- flag )   \ the ] here ends a struct[, or its last field and it
  struct-signs newest-is? field-of-struct? or steps-of-field? or ;
: rest-given? ( i*v -- i*v flag )   \ .. is the last value
  values if dup piece-text s" .." lfa-token= else false then ;
: rest-taken ( i*v .. -- i*v p | i*v 0 )   \ .. before the ] : the other fields are open
  struct-around? if rest-given? if exit then then 0 ;
: last-field-done ( | v -- )
  steps-of-field? if steps-done then  field-signs newest-is? if ?field-done then ;
: struct-ended ( i*v -- v )   \ ]
  rest-taken {: rest :}  last-field-done  struct-signs ?its-own
  sources-taken  rest if rest field+ then  steps-done s" }" stands-for part+ ;
' struct-ended at-square struct-signs closes
' struct-ended at-square field-signs closes
' struct-ended at-square by-signs closes   \ steps that are its last field's value
: headed-open ( p "name" -- )   \ a field or constructor: what stands before its name
  name-token {: p a u :}  p here-token part+ field-signs list-open
  a u newest op-word 2! ;
: ?field-here ( -- )
  inductive? s" an inductive type has constructors, and no fields" ?refuse
  ?open  variable-open? record? 0= and
  s" ':=' and a value are missing before this word" ?refuse ;
: field-begun ( | v "name" -- )   \ field
  ?field-here
  ?field-done  struct-signs newest-is? if sources-taken then  ?fields-open
  0 closed whole headed-open ;
\ A comment that documents the next field.
: constructors-ahead? ( -- flag ) inductive? in-header? and ;
: ?constructors-begin ( | T -- )   \ Lean needs no `where` before them
  constructors-ahead? if
    ?header statement-taken in-body rd rd-phase !
    0 closed whole fields-signs arms-opened then ;
: constructor-named ( "name" -- )   \ NAME :: of a structure, before its fields
  ?field-done ?fields-open
  name-token 2drop here-token wrapped  s" ::" stands-for part+ line+ ;
: constructor-begun ( | T "name" -- )   \ constructor
  record? 0= s" a constructor stands in an inductive type or a structure" ?refuse
  inductive? 0= if constructor-named exit then
  ?constructors-begin ?field-done ?fields-open  s" |" stands-for wrapped headed-open ;
: fields-open? ( -- flag )
  record? rd rd-phase @ in-body = and constructors-ahead? or ;
\ What stands before a field, on a line of its own: a comment, attributes, a mark.
: before-field ( | T -- ) ?constructors-begin ?field-done ?fields-open ;
: field-doc ( | T -- ) before-field comment-piece line+ ;
: field-attributes ( | T "attributes ]" -- )
  before-field  s" @[" stands-for wrapped attributes-to line+ ;
: field-marked ( | T -- ) before-field here-token line+ ;

\ field dist_self f := private e: Lean's, for a value whose names no other file sees.
: value-awaited? ( -- flag )
  values 0= field-signs newest-is? and if newest op-noted @ else false then ;
: field-private ( -- ) here-token head+ ;

\ ---- := and end.
: any-assigned ( | T -- ) fact-header if fact-assigned else assigned then ;
\ (`:= by` has no by-end: `end NAME` closes both.)
: parts-ended ( | v -- | v )   \ the last steps, equation or field, and all fields
  steps-ended-here ?equations-done
  field-signs newest-is? record? or if ?field-done then
  fields-signs newest-is? where-signs newest-is? or start-signs newest-is? or
  if ?no-values steps-done then ;
\ What stands behind the value of a declaration, or of a function behind where-def.
: ?value-over ( -- )
  between? ended-already? or in-header? or
  s" this stands behind the value of a declaration" ?refuse ;
\ def f := v where-def g x := w end g  end f: a function that v can name. Lean has one
\ `where` for all of them, with what documents each.
: where-opened ( | v -- )
  where-signs newest-is? if ?no-values exit then
  ?value-over parts-ended all-taken
  0 closed whole s" where" stands-for part+ 0 where-signs block-opened ;
\ What documents a function stands before its where-def; behind it a command would begin.
: where-def-begins? ( -- flag )   \ or attributes before it
  rest lfa-token-of 2dup s" where-def" lfa-token= if 2drop true exit then
  s" @[" lfa-token= ;
: ?where-def-ahead ( from -- )   \ from: where what stands before it begins
  where-def-begins? if drop exit then  rd rd-from ! ?closed ;
: before-where-def ( | v p from -- ) ?where-def-ahead  >r where-opened r> line+ ;
: where-doc ( | v -- ) rd rd-from @ comment-piece swap before-where-def ;
: where-attributes ( | v "attributes ]" -- )
  rd rd-from @  s" @[" stands-for wrapped attributes-to  swap before-where-def ;
: where-def ( | v "name" -- )
  where-opened  name-token 2drop  0 closed whole here-token part+ fact-signs list-open
  the-token local+  the-token newest op-word 2! ;
: in-where? ( -- flag ) fact-signs newest-is? where-signs outside? and ;
\ How Lean sees that a function ends: the value is over, and a measure or steps follow.
: value-over ( | v -- )   \ the declaration's, or that of the function behind where-def
  ?value-over  steps-ended-here ?equations-done
  in-where? 0= if parts-ended all-taken exit then
  newest op-noted @ 0= s" ':=' and a value are missing before this word" ?refuse
  s" one value stands before this word" 1 ?at-most 1 ?values alone head+ ;
: behind-value+ ( p -- ) in-where? if head+ else command+ then ;
: measure-head ( | v -- p )
  value-over level-max closed whole s" termination_by" stands-for part+ ;
: by-structure+ ( p -- p ) s" structural" stands-for part+ ;
: measured ( | v -- ) measure-head behind-value+ ;   \ termination-by
: measured-by-structure ( | v -- ) measure-head by-structure+ behind-value+ ;
\ termination-by[ x y ]: the measure is of these, which stand for the function's own.
: measured-of ( p "names ]" -- ) names-to s" =>" stands-for part+ behind-value+ ;
: measured-with ( | v "names ]" -- ) measure-head measured-of ;
: measured-with-structure ( | v "names ]" -- ) measure-head by-structure+ measured-of ;
: decreasing ( | v -- )   \ decreasing-by
  value-over  0 closed whole s" decreasing_by" stands-for part+  0 by-signs block-opened ;
: any-ended ( | v "name" -- )
  between? if block-named exit then  parts-ended
  at-end closer-here ?dup if execute else declaration-ended then ;
text-close
base !   \ the BASE this file was loaded with
