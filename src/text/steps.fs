\ The steps of a proof in a LeanForth text (docs/design/LEANFORTH_TEXT.md, section 4; docs/
\ user/LF_TEXT.md, "Steps"). Untrusted, as read.fs, whose words these are.
\
\ `by` opens a block of steps, which `by-end` closes to a value; a block behind `:=` ends
\ with its declaration. A step is a word by-NAME: Lean's tactic NAME, a - for each _ of
\ Lean's. It takes the value that stands before it, if there is one. So a tactic needs no
\ row of its own here, only a shape that differs has one (rows.fs).
\
\   step-token ( i*v c-addr u -- j*v true | c-addr u false )  by-simp, e by-exact,
\       by-simp-only[ a b ], e by-simpa-using, by-intro: x
\   patterned names-given ( "items ]" -- )  by-rintro[ x << a b >> ], by-unfold[ f g ]
\   located using-name generalized ( "text" -- )  at[ h ] and such, behind a step
\   steps-begun block-begun steps-ended ( ... )  by, by-try and such, by-end
\   cases-begun alternative ( ... )  h by-cases-with | inl a => ... by-end
\   fact ( "name" -- )  a step over several lines, written as a theorem is
\   either-assigned either-ended ( ... )  := and end, of a fact or of a declaration
\
\ Example (rows.fs has the spellings):
\   s" theorem t 0 0 = := by by-simp-only[ ' a ] by-rfl end t" 0 command-read drop
\   command-text type          \ theorem t : 0 = 0 := by, and simp only [ a ], rfl below it
\
\ State: rd-opened of read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./command.fs

text-open
lf-text-private set-current
bracket: by-signs by by-end           \ a value
bracket: block-signs by-NAME by-end   \ a step with steps in it
bracket: group-signs ( )              \ steps as one
bracket: goal-signs { }
bracket: cases-signs | by-end         \ alternatives, and the steps of one
bracket: case-signs | by-end
bracket: rule-signs [ ]               \ the list of a step, and one with a value behind it
bracket: using-signs [ ]
bracket: comma-signs [ ]              \ a step with values and commas between them
bracket: chain-signs [ ]              \ calc, a value; and a step
bracket: by-chain-signs [ ]
bracket: fact-signs := end

\ ---- Blocks: head is what stands before the steps.
: block-opened ( head names style -- )
  {: head names style :}  0 names 0 style opened+  head newest op-head !
  lines-new newest op-steps ! ;
: ?no-values ( -- ) s" this value stands before no word that takes it," 0 ?at-most ;
: line+ ( p -- ) as-line newest op-steps @ swap part+ drop ;
: last-step ( -- p | 0 ) newest op-steps @ last-part ;
: last-step+ ( p -- ) newest op-steps @ over widen  last-step swap part+ drop ;
\ A finished step; the one behind <;> joins the one before it.
: step+ ( p -- )
  newest op-noted @ if last-step+ newest op-noted off else line+ then ;
: newest-is? ( style -- flag ) opened# if newest op-style @ = else drop false then ;
: steps-open? ( -- flag )
  opened# 0= if false exit then
  newest op-steps @ 0<> newest op-style @ cases-signs <> and ;
: ?steps ( -- )
  ?open steps-open? 0= s" a step stands in a block: by ... by-end, or { ... }" ?refuse ;
: steps-done ( -- p )
  ?no-values  newest op-noted @ s" no step stands behind <;>" ?refuse
  newest op-head @ newest op-steps @ part+ newest-forgotten ;

\ ---- The name of a step.
: tactic-char? ( code -- flag )
  dup lean-id-rest? over [char] - = or over [char] ? = or swap [char] ! = or ;
: tactic-name? ( c-addr u -- flag )
  2dup name? 0= if 2drop false exit then
  begin dup while 2dup lean-char swap tactic-char? 0= if drop 2drop false exit then
    /string repeat 2drop true ;
: ?tactic-name ( c-addr u -- c-addr u )
  2dup tactic-name? 0= s" no name of a step stands behind by-" ?refuse ;
: ending-cut ( c-addr u c-addr' u' -- c-addr u" flag )   \ true: it had that ending
  {: a u e n :}  a  a u e n text-ends? if u n - true else u false then ;
\ simp-only-using: simp only, and a value behind `using`.
: named-step ( c-addr u -- p using? )
  s" -using" ending-cut >r  s" -only" ending-cut >r
  ?tactic-name here-place token with-under wrapped
  r> if s" only" stands-for part+ then r> ;
: step-name ( -- c-addr u ) the-token 3 /string ;   \ behind by-
: head-of ( c-addr u -- p ) named-step s" no value is behind this word" ?refuse ;
: using+ ( p v -- p ) s" using" stands-for rot swap part+ swap alone part+ ;

\ ---- by-NAME, and by-NAME: x.
: ?one-taken ( | v -- | v ) s" a step takes one value," 1 ?at-most ;
: plain-step ( | v c-addr u -- )
  named-step {: p using? :}  ?one-taken
  using? if 1 ?values p swap using+ step+ exit then
  values if p swap alone part+ else p then step+ ;
: named ( p "name" -- p ) name-token 2dup anonymous? 0= if 2dup local+ then
  2drop here-token part+ ;
: naming-step ( "name" c-addr u -- ) 2>r ?no-values 2r> head-of named step+ ;

\ ---- by-NAME[ a b ].
: list-open ( head style -- ) {: head style :} 0 0 0 style opened+  head newest op-head ! ;
: list-begun ( c-addr u -- )
  named-step if using-signs else rule-signs then list-open ;
: commas-begun ( -- )   \ a b, and no brackets
  ?steps ?no-values  step-name 1- head-of comma-signs list-open ;
: rules+ ( v1 .. vn n p -- p )   \ no brackets where there is only a setting
  over 0= newest op-noted @ and if nip exit then  >r rule-signs enclosed r> swap part+ ;
: list-ended ( | v v1 .. vn style -- )
  >r values newest op-head @  r@ comma-signs = if
    0 closed whole swap >r listed r> swap part+ else rules+ then
  newest-forgotten  r> using-signs = if
    values 2 <> s" one value stands before a step with using" ?refuse  swap using+ else >r ?no-values r> then step+ ;
: pairs ( v1 .. vn n -- p )   \ relation and proof, each two a line
  lines-new swap 2/ 0 ?do
    -rot  0 closed whole rot alone part+  s" :=" stands-for part+  swap alone part+
    as-line +part loop ;
: ?pairs ( n -- n )
  dup 0= over 1 and or s" a chain has a relation and its proof for each step" ?refuse ;
: chain-ended ( v1 .. vn -- p )
  values ?pairs pairs  newest op-head @ swap part+ newest-forgotten ;
: step-list-ended? ( i*v -- j*v flag )   \ true: the word ] closed something of a step
  opened# 0= if false exit then  newest op-style @ {: style :}
  style chain-signs = if chain-ended true exit then
  style by-chain-signs = if chain-ended step+ true exit then
  style rule-signs = style using-signs = or style comma-signs = or
  dup if drop style list-ended true then ;
: chain-begun ( -- )
  ?open s" calc" stands-for level-lead 0 whole swap part+ chain-signs list-open ;
: by-chain-begun ( -- )
  ?steps ?no-values  s" calc" stands-for wrapped by-chain-signs list-open ;
\ A setting: +contextual, -zeta, before the list.
: in-rules? ( -- flag ) rule-signs newest-is? using-signs newest-is? or ;
: setting? ( c-addr u -- flag )
  dup 2 < if 2drop false exit then  over c@ dup [char] + = swap [char] - = or 0= if
  2drop false exit then  1 /string one-name? in-rules? and ;
: setting+ ( c-addr u -- )
  over 1 here-place token -rot 1 /string here-place token glued
  >r newest op-head @ swap part+ r> part+ drop  newest op-noted on ;

\ ---- What a word by- does.
: last-char? ( c-addr u char -- flag ) >r + 1- c@ r> = ;
: step-word ( i*v c-addr u -- j*v )
  2>r ?steps 2r>  3 /string  dup 0= s" no name of a step stands behind by-" ?refuse
  2dup [char] [ last-char? if 1- list-begun exit then
  2dup [char] : last-char? if 1- naming-step else plain-step then ;
:noname ( i*v c-addr u -- j*v true | c-addr u false )
  2dup s" by-" string-prefix? if step-word true exit then
  2dup setting? if setting+ true else false then ; is step-token

\ ---- Items of a list.
: leftward ( v -- v )   \ <-
  ?open 1 ?values  0 closed whole s" ←" stands-for part+ swap alone part+ ;
: erased ( "name" -- v )   \ -' NAME
  ?open next-token ?tickable  0 closed whole s" -" stands-for part+ here-token part+ ;
: all-hypotheses ( -- v ) ?open s" *" stands-for ;   \ '*

\ ---- Patterns: x, _, -, rfl, << a b >>, a | b; a bar binds before a blank does.
defer pattern ( c-addr u -- p )
: no-name? ( c-addr u -- flag )
  2dup s" -" lfa-token= >r 2dup s" rfl" lfa-token= >r anonymous? 2r> or or ;
: pattern-name ( c-addr u -- p )
  2dup no-name? 0= if 2dup ?name 2dup local+ then 2drop here-token ;
: bars ( p "text" -- p c-addr u )   \ and the token behind them
  begin next-token 2dup s" |" lfa-token= while
    2drop here-token part+ next-token pattern part+ 0 over piece piece-level !
  repeat ;
: one-pattern ( c-addr u -- p c-addr' u' ) pattern wrapped bars ;
: tuple-end? ( c-addr u -- flag ) 2dup s" >>" lfa-token= >r s" ⟩" lfa-token= r> or ;
: tuple-pattern ( "patterns >>" -- p )
  s" ⟨" stands-for wrapped 0 {: p n :}  next-token
  begin 2dup tuple-end? 0= while
    n if p comma part+ to p then  one-pattern rot p swap part+ to p  n 1+ to n
  repeat 2drop  p s" ⟩" stands-for part+ ;
: tuple-begins? ( c-addr u -- flag )
  2dup s" <<" lfa-token= >r s" ⟨" lfa-token= r> or ;
:noname ( c-addr u -- p )
  2dup tuple-begins? if 2drop tuple-pattern else pattern-name then ; is pattern
: list-end? ( c-addr u -- flag ) s" ]" lfa-token= ;
: patterns-to ( p "patterns ]" -- p )
  next-token begin 2dup list-end? 0= while
    one-pattern 2>r level-max level-max placed part+ 2r> repeat 2drop ;
: patterned ( "patterns ]" -- )   \ by-rintro[
  ?steps ?no-values step-name 1- head-of patterns-to step+ ;
: just-pattern ( "pattern ]" -- p )
  next-token one-pattern list-end? 0= s" one pattern stands here, up to ']'" ?refuse ;
: ?value-taken ( v -- v ) ?steps ?one-taken 1 ?values ;
: taken-apart ( v "pattern ]" -- )   \ by-rcases[
  ?value-taken  s" rcases" stands-for wrapped swap alone part+
  s" with" stands-for part+ just-pattern part+ step+ ;
: obtained ( v "pattern ]" -- )   \ by-obtain[
  ?value-taken  s" obtain" stands-for wrapped just-pattern part+
  s" :=" stands-for part+ swap alone part+ step+ ;

\ ---- Names that are there: by-unfold[ f g ]; and what stands behind a step.
: known-names-to ( p "names ]" -- p )
  begin next-token 2dup list-end? 0= while ?name here-token part+ repeat 2drop ;
: names-given ( "names ]" -- )
  ?steps ?no-values step-name 1- head-of known-names-to step+ ;
: to-last ( -- p )   \ where using: and generalizing[ go: a step still open, or the last one
  ?open ?no-values
  cases-signs newest-is? if last-step 0= if newest op-head @ exit then then
  ?steps last-step dup 0= s" no step stands before this word" ?refuse ;
: place? ( c-addr u -- flag )
  2dup s" *" lfa-token= >r 2dup s" ⊢" lfa-token= >r s" |-" lfa-token= 2r> or or ;
: located ( "names ]" -- )   \ at[
  to-last s" at" stands-for part+
  begin next-token 2dup list-end? 0= while
    2dup place? if 2drop else ?name then here-token part+ repeat 2drop drop ;
: using-name ( "name" -- )   \ using:
  to-last s" using" stands-for part+ a-name drop ;
: generalized ( "names ]" -- )   \ generalizing[
  to-last s" generalizing" stands-for part+ known-names-to drop ;
: then-step ( -- )   \ <;>
  ?steps ?no-values  last-step 0= newest op-noted @ or
  s" no step stands before <;>" ?refuse  here-token last-step+  newest op-noted on ;

\ ---- Steps with steps in them.
: steps-begun ( -- )   \ by
  ?open level-lead 0 whole here-token part+  0 by-signs block-opened ;
: block-begun ( | v -- )   \ by-try, n by-iterate
  ?steps ?one-taken  step-name head-of values 1 > if swap alone part+ then
  0 block-signs block-opened ;
: group-begun ( -- )
  ?steps ?no-values s" (" stands-for wrapped 0 group-signs block-opened ;
: goal-begun ( -- )
  ?steps ?no-values s" ·" stands-for wrapped 0 goal-signs block-opened ;
: goal-ended ( -- )
  ?open goal-signs ?its-own steps-done step+ ;
\ The names of a case, up to =>; the first is its tag.
: case-token ( p n c-addr u -- p n' )
  2dup s" |" lfa-token= if 2drop here-token rot swap part+ swap exit then
  2dup all-explicit? 0= if 2dup ?name then
  2dup anonymous? if 2drop else local+ 1+ then  here-token rot swap part+ swap ;
: names-to-arrow ( p "names =>" -- p n )   \ n: how many can be named from here on
  0 begin next-token 2dup s" =>" lfa-token= 0= while case-token repeat
  2drop here-token rot swap part+ swap ;
: tag+ ( p "tag" -- p )
  next-token 2dup all-explicit? if 2drop else ?name then here-token part+ ;
: case-begun ( "tag names =>" -- )   \ by-case:
  ?steps ?no-values s" case" stands-for wrapped tag+ names-to-arrow
  block-signs block-opened ;
: next-begun ( "names =>" -- )   \ by-next
  ?steps ?no-values s" next" stands-for wrapped names-to-arrow block-signs block-opened ;

\ ---- Alternatives: h by-cases-with | inl a => ... | inr b => ... by-end
: cases-begun ( v -- )
  ?value-taken  step-name s" -with" ending-cut drop head-of swap alone part+
  0 cases-signs block-opened ;
: alternative-done ( -- ) steps-done line+ ;
: ?alternative-done ( -- )
  case-signs newest-is? if alternative-done then ;
: ?first-alternative ( -- )
  last-step 0= if newest op-head @ s" with" stands-for part+ drop then ;
: alternative ( "tag names =>" -- )   \ |
  ?open ?no-values  ?alternative-done  cases-signs ?its-own  ?first-alternative
  here-token wrapped tag+ names-to-arrow  case-signs block-opened ;
: cases-ended ( -- )
  ?alternative-done  last-step 0= s" no alternative stands here: | name =>" ?refuse
  steps-done step+ ;
: steps-ended ( -- | v )   \ by-end
  ?open ?no-values  opened# 0= s" no block is open here" ?refuse
  newest op-style @ {: style :}
  style by-signs = if steps-done exit then
  style block-signs = if steps-done step+ exit then
  style group-signs = if steps-done s" )" stands-for part+ step+ exit then
  style cases-signs = style case-signs = or if cases-ended exit then
  s" what is open here is not closed by this word" refuse ;

\ ---- have, let and such: T e by-have: h.
: let-named ( c-addr u "name" -- p )   \ `_` for none
  stands-for wrapped name-token 2dup anonymous? if 2drop else local+ here-token part+ then ;
: is-value ( p v -- p ) s" :=" stands-for rot swap part+ swap alone part+ ;
: typed-step ( T e c-addr u "name" -- )
  {: a u :}  ?steps s" a type and a value stand before this word," 2 ?at-most 2 ?values
  a u let-named rot typed swap is-value step+ ;
: valued-step ( e c-addr u "name" -- )
  {: a u :}  ?value-taken a u let-named swap is-value step+ ;
: this-had ( e -- ) ?value-taken s" have" stands-for wrapped swap is-value step+ ;
: by-cases-named ( p "name" -- )   \ by-cases:
  ?value-taken s" by_cases" stands-for wrapped named s" :" stands-for part+
  swap alone part+ step+ ;

\ ---- by-fact h  T := e end h
: fact ( "name" -- )
  ?steps ?no-values  s" have" stands-for wrapped name-token {: head a u :}
  a u anonymous? 0= if head here-token part+ drop then
  head fact-signs list-open  a u newest op-word 2! ;
\ The fact whose header is being read: only variables are open above it.
: fact-header ( -- k true | false )
  opened# begin dup while 1- dup opened-at dup op-piece @ 0= if
    dup op-style @ fact-signs = swap op-noted @ 0= and dup 0= if nip then exit then
    drop repeat ;
\ (Its variables go to it, and are no more open.)
: into-fact ( a-addr -- )
  op-piece @ fact-header drop opened-at op-head @ swap part+ drop ;
: fact-assigned ( | T k -- )
  1+ ['] into-fact variables-from
  s" one statement at most stands before ':='" 1 ?at-most
  newest op-head @ values 1 > if swap typed then
  here-token part+ drop  newest op-noted on ;
: ?fact-name ( c-addr u -- )
  newest op-word 2@ lfa-token= if exit then  s" this must be '" why+
  newest op-word 2@ why+ s" ', the name of the fact that is open" refuse ;
: fact-ended ( v "name" -- )
  newest op-noted @ 0= s" ':=' and a value are missing before 'end'" ?refuse
  s" one value stands before 'end'" 1 ?at-most 1 ?values
  newest op-head @ swap alone part+  name-token ?fact-name
  newest op-word 2@  newest-forgotten  2dup anonymous? if 2drop else local+ then step+ ;
: either-assigned ( | T -- ) fact-header if fact-assigned else assigned then ;
\ (`:= by` has no by-end: `end NAME` closes both.)
: either-ended ( | v "name" -- )
  between? if block-named exit then  by-signs newest-is? if steps-done then
  fact-signs newest-is? if fact-ended else declaration-ended then ;

\ ---- A step of Lean's: by-lean[ ... ]lean, and a hole with a name.
: lean-step ( p -- ) ?steps wrapped step+ ;
: named-hole ( "name" -- v )   \ ?:
  ?open s" ?" stands-for level-max closed whole swap part+
  name-token 2drop here-token glued part+ ;
text-close
base !   \ the BASE this file was loaded with
