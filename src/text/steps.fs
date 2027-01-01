\ The steps of a proof in a LeanForth text (docs/design/LEANFORTH_TEXT.md, section 4;
\ docs/user/LF_TEXT.md, "Steps"). Untrusted, as read.fs, whose words these are.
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
\   each-begun ( -- )  <;>[ step step ], one for each goal, up to its ]
\   steps-begun block-begun steps-ended ( ... )  by, by-try and such, by-end
\   cases-begun alternative ( ... )  h by-cases-with | inl a => ... by-end
\   fact ( "name" -- )  a step over several lines, written as a theorem is
\   fact-assigned fact-ended ( ... )  its := and its end
\
\ Example (rows.fs has the spellings):
\   s" theorem t 0 0 = := by by-simp-only[ ' a ] by-rfl end t" 0 command-read drop
\   command-text type          \ theorem t : 0 = 0 := by, and simp only [ a ],
\                              \ rfl below it
\
\ State: rd-opened of read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./patterns.fs
require ./command.fs
require ./shape.fs

text-open
lf-text-private set-current
bracket: by-signs by by-end           \ a value
bracket: block-signs by-NAME by-end   \ a step with steps in it
bracket: group-signs ( )              \ steps as one
bracket: goal-signs { }               \ also the two blocks of by-if
bracket: cases-signs | by-end         \ alternatives, and the steps of one
bracket: case-signs | by-end
bracket: match-steps-signs match by-end
bracket: match-acts-signs match-with match   \ actions of a program; actions.fs
bracket: first-signs first by-end
bracket: rule-signs [ ]               \ the list of a step, and one with a value behind it
bracket: using-signs [ ]
bracket: using!-signs [ ]
bracket: each-signs <;>[ ]            \ a step for each goal
bracket: quoted-steps-signs `(tactic| )
bracket: comma-signs [ ]              \ a step with values and commas between them
bracket: chain-signs [ ]              \ calc, a value; and a step
bracket: by-chain-signs [ ]
bracket: fact-signs := end
bracket: field-signs := end           \ a field behind where, shaped as a fact; arms.fs

\ ---- Blocks: head is what stands before the steps.
: block-opened ( head names style -- )
  {: head names style :}  0 names 0 style opened+  head newest op-head !
  lines-new newest op-steps ! ;
: ?no-values ( -- ) s" no word behind it takes it" 0 ?at-most ;
: line+ ( p -- ) as-line newest op-steps @ swap part+ drop ;
: last-step ( -- p | 0 ) newest op-steps @ last-part ;
: last-step+ ( p -- ) newest op-steps @ over widen  last-step swap part+ drop ;
\ A finished step; the one behind <;> joins the one before it. Those of <;>[ and of
\ `(tactic| have a ; between them in Lean.
: parted? ( -- flag ) each-signs newest-is? quoted-steps-signs newest-is? or ;
: ?parted ( -- ) parted? last-step 0<> and if s" ;" stands-for last-step+ then ;
: step+ ( p -- )
  newest op-noted @ if last-step+ newest op-noted off else ?parted line+ then ;
: acts-open? ( -- flag )
  opened# if newest op-acts @ newest op-only @ 0= and else false then ;
: steps-open? ( -- flag )
  opened# 0= acts-open? or if false exit then
  newest op-steps @ 0<> newest op-only @ 0= and ;
: ?steps ( -- )
  ?open steps-open? 0=
  s" a step stands in a block: by ... by-end, or { ... }" ?refuse-open ;
\ (Lean gives an empty block the step that stands behind it.)
: ?some-steps ( -- )
  newest op-only @ 0= last-step 0= and s" steps are missing before this word" ?refuse ;
: block-made ( -- p ) newest op-steps @  newest op-only @ 0= if steps-on then ;
: steps-done ( -- p )
  ?no-values  newest op-noted @ s" no step stands behind <;>" ?refuse
  ?some-steps  newest op-head @ block-made part+ newest-forgotten ;

\ ---- The name of a step.
: ?tactic-name ( c-addr u -- c-addr u )
  2dup tactic-name? 0= s" no name of a step stands behind by-" ?refuse ;
: ending-cut ( c-addr u c-addr' u' -- c-addr u" flag )   \ true: it had that ending
  {: a u e n :}  a  a u e n text-ends? if u n - true else u false then ;
\ simp-only-using: simp only, and a value behind `using`, or behind Mathlib's `using!`:
\ using? is the length of that word, or 0.
: using-cut ( c-addr u -- c-addr u' using? )
  s" -using!" ending-cut if 6 exit then  s" -using" ending-cut 5 and ;
: name-cut ( c-addr u -- p only? using? )
  using-cut {: using? :}  s" -only" ending-cut {: only? :}
  ?tactic-name here-place token with-under wrapped  only? using? ;
: only+ ( p only? -- p ) if s" only" stands-for part+ then ;
: named-step ( c-addr u -- p using? ) name-cut >r only+ r> ;
: step-name ( -- c-addr u ) the-token 3 /string ;   \ behind by-
: head-of ( c-addr u -- p ) named-step s" no value is behind this word" ?refuse ;
: using+ ( p v using? -- p )
  {: v u :}  s" using!" drop u stands-for part+  v alone part+ ;

\ ---- by-NAME, and by-NAME: x.
: ?one-taken ( | v -- | v ) s" a step takes one value" 1 ?at-most ;
\ Something of a step's own stands behind this value: so steps at its end, whose last one
\ would take it, get parentheses.
: with-more ( v -- p ) alone dup ends-in-steps? if parenthesized then ;
\ e n by-convert-using: convert e using n.
: step-using ( | v u p using? -- p )
  {: u p using? :}  s" a step takes one value, and one behind using" 1 ?at-most
  values if p swap with-more part+ else p then  u using? using+ ;
: plain-step ( | v | v u c-addr u -- )
  named-step {: p using? :}
  using? if 1 ?values p using? step-using step+ exit then  ?one-taken
  values if p swap alone part+ else p then step+ ;
: named ( p "name" -- p ) name-token 2dup anonymous? 0= if 2dup local+ then
  2drop here-token part+ ;
: naming-step ( "name" c-addr u -- )   \ (by-rintro: rfl gives no name)
  2dup s" rintro" lfa-token= >r  2>r ?no-values 2r> head-of
  r> if name-token pattern-name part+ else named then step+ ;

\ ---- by-NAME[ a b ].
: list-open ( head style -- ) {: head style :} 0 0 0 style opened+
  head newest op-head ! ;
: using-of ( style -- using? )
  dup using!-signs = 6 and swap using-signs = 5 and or ;
: style-for ( using? -- style )
  dup 6 = if drop using!-signs exit then  if using-signs else rule-signs then ;
\ Numbers stand behind the name in Lean: 2 by-nth-rw[ h ] is nth_rw 2 [h].
: numbers? ( n1 .. nk k -- n1 .. nk flag )
  true swap 0 ?do i 1+ pick piece-text decimal-digits? and loop ;
: numbers+ ( n1 .. nk p k -- p )   \ one at least
  {: n p k :}  k 1 > if p k 1- recurse else p then  n alone part+ ;
: numbered ( | n1 .. nk p -- p )   \ other values stay, and are refused behind the list
  {: p :}  values dup if numbers? then  if values p swap numbers+ else p then ;
\ (`only` stands behind the settings, so it waits for the end of the list.)
: list-begun ( c-addr u -- )
  name-cut style-for {: only? style :}  style using-of 0= if numbered then
  style list-open  only? newest op-only ! ;
: bracket-head ( -- p ) ?steps ?no-values step-name 1- head-of ;
: commas-begun ( -- ) bracket-head comma-signs list-open ;   \ a b, and no brackets
\ A mark belongs to a whole item of the list: in ax (↑n) it would be a sign of Lean's.
: ?unmarked ( flag -- )
  s" a mark stands behind a whole rule of the list, not inside a value" ?refuse ;
: ?marks-outside ( p -- p )   \ p: the list in its brackets
  dup ['] mark-inside? part-that ?unmarked ;
: rules+ ( v1 .. vn n p -- p )   \ no brackets where there is only a setting
  over 0= newest op-noted @ and if nip exit then
  >r rule-signs enclosed ?marks-outside r> swap part+ ;
: commas+ ( v1 .. vn n p -- p ) >r 0 closed whole listed r> swap part+ ;
: list-head ( -- p ) newest op-head @ newest op-only @ only+ ;
: list-using ( | v p using? -- p )   \ and the value before the list
  values 3 <> s" one value stands before a step with using" ?refuse  rot swap using+ ;
: setting-value+ ( | v p -- p )   \ Not by-push[ +distrib ]: push +distrib Not
  s" a step takes one value" 2 ?at-most  values 1 > if swap alone part+ then ;
: before-list ( | v p style set? -- p )   \ set?: settings stood in the list, and no rule
  {: set? :}  using-of ?dup if list-using exit then
  set? if setting-value+ else >r ?no-values r> then ;
: only-settings? ( n -- flag ) 0= newest op-noted @ and ;
: list-ended ( | v v1 .. vn style -- )
  values 1- only-settings? {: style set? :}
  values list-head  style comma-signs = if commas+ else rules+ then
  newest-forgotten  style set? before-list step+ ;
\ Relation and proof, each two a line; before them, if their number is odd, the value that
\ the chain begins with.
: pairs ( v1 .. vn n -- p )
  {: n :}  lines-new  n 2/ 0 ?do
    -rot  0 closed whole rot alone part+
    s" :=" stands-for part+  swap alone part+  as-line +part loop
  n 1 and if swap alone wrapped as-line +part then ;
: ?pairs ( n -- n )
  dup 2 < s" a chain has a relation and its proof for each step" ?refuse ;
: chain-ended ( v1 .. vn -- p )
  values ?pairs pairs  newest op-head @ swap part+ newest-forgotten ;
: step-list-ended ( i*v -- ) newest-style list-ended ;
' step-list-ended at-square rule-signs closes
' step-list-ended at-square using-signs closes
' step-list-ended at-square using!-signs closes
' step-list-ended at-square comma-signs closes
' chain-ended at-square chain-signs closes
: by-chain-ended ( v1 .. vn -- ) chain-ended step+ ;
' by-chain-ended at-square by-chain-signs closes
: chain-begun ( -- )
  ?open s" calc" stands-for level-lead 0 whole swap part+ chain-signs list-open ;
: by-chain-begun ( -- )
  ?steps ?no-values  s" calc" stands-for wrapped by-chain-signs list-open ;
\ A setting: +contextual, -zeta, before the list.
: in-rules? ( -- flag )
  opened# if newest op-style @ dup rule-signs = swap using-of or 0<> else false then ;
: signed? ( c-addr u -- flag )
  2dup s" +" string-prefix? if 2drop true else s" -" string-prefix? then ;
: begins-as-setting? ( c-addr u -- flag )   \ with a small letter: not -_, a sign
  over c@ [char] a [char] z 1+ within >r one-name? r> and ;
: setting? ( c-addr u -- flag )
  2dup signed? if 1 /string begins-as-setting? in-rules? and else 2drop false then ;
: head-longer ( p -- )   \ a setting, before the list
  newest op-head @ swap part+ drop  newest op-noted on ;
: setting+ ( c-addr u -- )
  over 1 here-place token -rot 1 /string here-place token glued
  >r head-longer r> head-longer ;

\ ---- What a word by- does.
: step-word ( i*v c-addr u -- j*v )
  2>r ?steps 2r>  3 /string  dup 0= s" no name of a step stands behind by-" ?refuse
  2dup s" [" text-ends? if 1- list-begun exit then
  2dup s" :" text-ends? if 1- naming-step else plain-step then ;
: tactic-token ( i*v c-addr u -- j*v true | c-addr u false )
  2dup s" by-" string-prefix? if step-word true exit then
  2dup setting? if setting+ true else false then ;
' tactic-token is step-token

\ ---- Items of a list.
: with-sign ( v c-addr u -- v )   \ Lean's sign before it, which counts in a list only
  {: a u :}  a u stands-for  0 closed whole swap part+ swap alone part+  rule-on ;
\ A mark on a rule, or one in its place, stands in the list of a step that has such marks;
\ elsewhere Lean would read a name or a sign of its own: usr n, the function; ↑n, a value.
: list-step ( -- c-addr u )   \ the name of the step whose list is open; none: no text
  in-rules? if newest op-head @ ['] first-part outermost piece-text else s" " then ;
: ?marks ( flag -- )
  0= s" a mark of a rule stands in the list of a step that has it" ?refuse ;
: grind-step? ( c-addr u -- flag ) s" grind" string-prefix? ;
: simp-step? ( c-addr u -- flag )   \ one that takes simp's rules
  {: a u :}  a u s" simp" search nip nip  a u s" norm-num" string-prefix? or
  a u s" push-cast" lfa-token= or  a u s" field" lfa-token= or ;
: erasing-step? ( c-addr u -- flag )
  {: a u :}  a u simp-step? a u grind-step? or
  a u s" apply-rules" lfa-token= or  a u s" solve-by-elim" lfa-token= or ;
\ One mark for a rule: Lean would read a second one as a sign of its own, ↑f. Only ↓ and
\ ↑ can stand before a ←.
: ?second ( flag -- ) s" this rule has a mark already" ?refuse ;
: ?no-mark ( v -- v ) ?open 1 ?values  dup marked? ?second ;
: ?at-most-leftward ( v -- v )
  ?open 1 ?values  dup marked? 0= if exit then
  dup first-part piece-text s" ←" lfa-token= 0= ?second ;
: leftward ( v -- v ) in-rules? ?marks  ?no-mark s" ←" with-sign ;   \ <-
: simp-early ( v -- v )   \ ↓ and ↑: when simp uses it
  list-step simp-step? ?marks  ?at-most-leftward the-token with-sign ;
: grind-marked ( v -- v )   \ [=], how grind uses it
  list-step grind-step? ?marks  ?no-mark the-token 1- 1 /string with-sign ;
: erased ( "name" -- v )   \ -' NAME
  list-step erasing-step? ?marks
  ?open next-token ?tickable
  0 closed whole s" -" stands-for part+ here-token part+  rule-on ;
: all-hypotheses ( -- v )   \ '*
  in-rules? ?marks  ?open  0 closed whole s" *" stands-for part+  rule-on ;

\ ---- Steps with patterns.
: patterned ( "patterns ]" -- )   \ by-rintro[
  ?steps ?no-values step-name 1- head-of patterns-to step+ ;
: just-pattern ( "pattern ]" -- p )
  next-token one-pattern
  the-token list-end? 0= s" one pattern stands here, up to ']'" ?refuse ;
: ?value-taken ( v -- v ) ?steps ?one-taken 1 ?values ;
\ e equation: h, what is taken apart: h says that e is the case.
: equation ( v "name" -- v )
  ?open 1 ?values  0 closed whole named  s" :" stands-for part+  swap alone part+ ;
\ p by-obtain[ x ], where p is a variable: Lean gives it no new name (rcasesCore in
\ Lean/Elab/Tactic/RCases.lean), and x is then whatever had that name before. So one
\ name alone is refused there, unless what is taken is no variable for sure: f a, h.1,
\ and with `equation: h`. (x, y) for two values gives them one name each.
: one-word? ( p -- flag )
  dup first-part over piece piece-sign @ or if drop false else piece-text one-name? then ;
: dotted? ( c-addr u -- flag ) [char] . byte-scan nip 0<> ;
: made-new? ( p -- flag )   \ h : e, and e.1, of more than one part
  first-part next-part dup s" :" token-is?
  swap dup if piece-text s" ." string-prefix? then or ;
: function-named? ( p -- flag )   \ f of f a b, or e.1 of e.1 a b
  begin dup application? while first-part repeat
  dup first-part if made-new? else one-word? then ;
: may-be-variable? ( v -- flag )
  dup application? if function-named? 0= exit then
  dup first-part if made-new? 0= exit then
  dup one-word? if piece-text dotted? 0= else drop true then ;
: unsure-value? ( part -- flag )
  dup s" ," token-is? if drop false else may-be-variable? then ;
: only-named? ( p -- flag ) recursive   \ the pattern x, or ( x : T )
  ['] lone-part outermost  dup first-part dup s" (" token-is?
  if nip next-part only-named? exit then
  drop dup one-word? swap piece-text no-name? 0= and ;
: unnamed? ( values p -- flag )   \ several values have one part of a pair each
  over lone-part ?dup if may-be-variable? swap only-named? and nip exit then
  ['] lone-part outermost ['] only-named? part-that 0<>
  swap ['] unsure-value? part-that 0<> and ;
: ?new-names ( values p -- )
  unnamed?
  s" Lean gives a variable no new name here: write by-have:= NAME, or take it apart"
  ?refuse ;
\ A step that takes h away or apart, h by-clear, h by-rcases[ p ]: behind it h is an older
\ one, if anything. So no word of the text gives that name.
: name-taken ( v -- )
  lone-text 2dup newest-named if drop name-known else 2drop then ;
: values-taken ( | v1 .. vn -- | v1 .. vn ) values 0 ?do i pick name-taken loop ;
: taken-apart ( v1 .. vn "pattern ]" -- )   \ by-rcases[ : rcases a, b with p
  ?steps 1 ?values  values-taken  with-more  values 0 closed whole listed
  s" rcases" stands-for wrapped over part+  s" with" stands-for part+
  just-pattern rot over ?new-names  part+ step+ ;
: chosen ( v "names ]" -- )   \ by-choose[ by-choose![
  ?value-taken step-name 1- head-of patterns-to swap 5 using+ step+ ;

\ ---- Names that are there: by-unfold[ f g ]; and what stands behind a step.
: known-names-to ( p "names ]" -- p )
  begin next-token 2dup list-end? 0= while ?name here-token part+ repeat 2drop ;
: names-given ( "names ]" -- )
  bracket-head known-names-to step+ ;
: names-gone ( "names ]" -- ) bracket-head names-only step+ ;
: value-gone ( | v -- ) values-taken step-name plain-step ;
\ Behind a step that ends with steps Lean gives what follows to the last of them.
: ?step-closed ( p -- )
  ends-in-steps? 0= if exit then
  s" the step before this word ends with steps, whose last one would take it:" why+
  s"  put by-parens ... by-end around that step" refuse ;
\ Where using: and generalizing[ go: a step still open (with no alternative yet, since one
\ behind another is itself what is open), or the last one.
: to-last ( -- p )
  ?open ?no-values
  cases-signs newest-is? if newest op-head @ exit then
  ?steps last-step dup 0= newest op-noted @ or s" no step stands before this word" ?refuse
  dup ?step-closed ;
: place? ( c-addr u -- flag )
  2dup s" *" lfa-token= >r 2dup s" ⊢" lfa-token= >r s" |-" lfa-token= 2r> or or ;
: located ( "names ]" -- )   \ at[
  to-last s" at" stands-for part+
  begin next-token 2dup list-end? 0= while
    2dup place? if 2drop else ?name then here-token part+ repeat 2drop drop ;
: using-name ( "name" -- )   \ using:
  to-last s" using" stands-for part+ a-name drop ;
\ by-filter-upwards[ h ] with[ x hx ]  e by-using: e can name x and hx.
: using-given ( | v -- )   \ by-using
  ?open ?one-taken 1 ?values {: v :}  to-last v 5 using+ drop ;
\ with[ ; Lean's `with ← h` has the arrow too. The step gives the names, and what stands
\ between the two can be read when it has given some: by-split-ifs at[ h ] with[ p q ].
: with-names ( "patterns ]" -- )
  to-last s" with" stands-for part+
  s" <-" ahead? if s" ←" stands-for part+ then
  bound# >r  patterns-to leftmost piece-place drop  r> given-at ;
: generalized ( "names ]" -- )   \ generalizing[
  to-last s" generalizing" stands-for part+ known-names-to drop ;
: then-step ( -- )   \ <;>
  ?steps ?no-values  last-step 0= newest op-noted @ or
  s" no step stands before <;>" ?refuse  last-step ?step-closed
  s" <;>" stands-for last-step+  newest op-noted on ;
: each-begun ( -- )   \ <;>[ a step for each goal ]
  then-step  s" [" stands-for wrapped 0 each-signs block-opened ;
: each-ended ( -- ) steps-done s" ]" stands-for part+ step+ ;
' each-ended at-square each-signs closes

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
\ c by-if: h { steps } else { steps }, where both can name h; or by-if without a name. The
\ first block has a word in op-word, h or _ : so its } waits for `else`.
: ?brace ( "{" -- ) s" {" ahead? 0= s" '{' and steps stand behind this word" ?refuse ;
: then-begun ( c p c-addr u "{" -- )   \ p: what stands before c; the name, or _ for none
  {: c p a u :}  p c alone part+  s" then" stands-for part+
  ?brace  0 goal-signs block-opened  a u newest op-word 2! ;
: if-named ( c "h" -- )   \ by-if:
  ?value-taken  s" if" stands-for wrapped named  s" :" stands-for part+
  the-token then-begun ;
: if-unnamed ( c -- ) ?value-taken  s" if" stands-for wrapped  s" _" then-begun ;
: else-begun ( "else {" -- )   \ behind the first }
  newest op-word 2@ anonymous? 1+ {: names :}  steps-done
  s" else" ahead? 0= s" 'else { ... }' stands behind these steps" ?refuse
  here-token part+  ?brace  names goal-signs block-opened ;
: goal-ended ( -- )   \ }
  ?open goal-signs ?its-own  newest op-word @ if else-begun else steps-done step+ then ;
\ What a case is called, its tag: a label, whatever hypothesis has that name too.
: tag+ ( p "tag" -- p )
  next-token 2dup all-explicit? if 2drop else ?name then label-token part+ ;
\ The names of a case, up to =>, or those of several: | inl x | inr y =>.
: case-token ( p n c-addr u -- p n' )
  2dup s" |" lfa-token= if 2drop swap here-token part+ tag+ swap exit then
  2dup all-explicit? 0= if 2dup ?name then
  2dup anonymous? if 2drop else local+ 1+ then  here-token rot swap part+ swap ;
: arrow-read? ( -- flag ) the-token s" =>" lfa-token= ;
: names-end? ( c-addr u -- flag ) s" by-end" lfa-token= arrow-read? or ;
: names-to-end ( p "names .. word" -- p n )   \ up to => or by-end; n can be named
  0 begin next-token 2dup names-end? 0= while case-token repeat 2drop ;
: arrow+ ( p n -- p' n ) swap here-token part+ swap ;
: names-to-arrow ( p "names =>" -- p n )
  names-to-end  arrow-read? 0= s" '=>' stands behind these names" ?refuse  arrow+ ;
: case-begun ( "tag names =>" -- )   \ by-case:
  ?steps ?no-values s" case" stands-for wrapped tag+ names-to-arrow
  block-signs block-opened ;
: next-begun ( "names =>" -- )   \ by-next
  ?steps ?no-values s" next" stands-for wrapped names-to-arrow block-signs block-opened ;

\ ---- Alternatives: h by-cases-with | inl a => ... | inr b => ... by-end
\ Several values are taken apart together: a b by-induction-with using: P.
: over-values ( | v1 .. vn -- p )
  ?steps 1 ?values  values-taken  with-more  values
  step-name s" -with" ending-cut drop head-of commas+ ;
: values-step ( | v1 .. vn -- ) over-values step+ ;   \ without alternatives
: cases-begun ( | v1 .. vn -- )
  over-values  0 cases-signs block-opened  newest op-only on ;
: alternative-done ( -- ) steps-done line+ ;
: ?alternative-done ( -- )
  case-signs newest-is? if alternative-done then ;
: ?first-alternative ( -- )
  last-step 0= if newest op-head @ s" with" stands-for part+ drop then ;
: cases-ended ( -- )
  ?alternative-done  last-step 0= s" no alternative stands here: | ..." ?refuse
  steps-done step+ ;
\ | a x => ?_ leaves the goal: Lean wants no steps there, but only when nothing follows.
: case-over? ( c-addr u -- flag )
  2dup s" |" lfa-token= if 2drop true else s" by-end" lfa-token= then ;
: hole-alone? ( -- flag )
  rest lfa-next-token s" ?_" lfa-token= if lfa-token-of case-over? else 2drop false then ;
: ?hole-case ( -- )
  hole-alone? 0= if exit then
  next-token 2drop  newest op-head @ here-token part+ newest-forgotten line+ ;
\ The last one can stand without => and steps: they come behind by-end, and see its names.
: cases-ended-early ( p n -- )
  drop line+  locals# newest op-locals !  cases-ended ;
: alternative ( "tag names =>" -- )   \ |
  ?open ?no-values  ?alternative-done  cases-signs ?its-own  ?first-alternative
  here-token wrapped tag+ names-to-end
  arrow-read? if arrow+ case-signs block-opened ?hole-case else cases-ended-early then ;
: cases-open? ( -- flag ) cases-signs newest-is? case-signs newest-is? or ;
: alternatives-open? ( -- flag )
  cases-open? match-steps-signs newest-is? or first-signs newest-is? or ;
: block-ended ( -- )
  block-signs newest-is? if steps-done step+ exit then
  group-signs newest-is? if steps-done s" )" stands-for part+ step+ exit then
  alternatives-open? if cases-ended exit then
  false ?closes ;
: steps-ended ( -- | v )   \ by-end
  ?open ?no-values  opened# 0= s" no block is open here" ?refuse
  by-signs newest-is? if steps-done else block-ended then ;

\ ---- have, let and such: T e by-have: h.
: let-named ( c-addr u "name" -- p ) stands-for wrapped name-pair-or-none ;
: is-value ( p v -- p )
  alone swap  s" :=" stands-for part+  swap part+ ;
: valued+ ( v p -- ) swap is-value step+ ;
: typed-step ( T e c-addr u "name" -- )
  {: a u :}  ?steps s" a type and a value stand before this word" 2 ?at-most 2 ?values
  a u let-named rot typed valued+ ;
: valued-step ( e c-addr u "name" -- )
  {: a u :}  ?value-taken a u let-named valued+ ;
\ v by-obtain[ p ], T v by-obtain[ p ]: obtain p := v, obtain p : T := v.
: obtain-pattern ( v "pattern ]" -- v p )
  dup name-taken  s" obtain" stands-for wrapped just-pattern
  2 pick alone wrapped over ?new-names  part+ ;
: obtained ( v | T v "pattern ]" -- )
  ?steps s" its type and what is taken apart stand before this word" 2 ?at-most  1 ?values
  values 1 > if obtain-pattern rot typed else obtain-pattern then valued+ ;
: this-had ( e -- ) ?value-taken s" have" stands-for wrapped valued+ ;
: by-cases-named ( p c-addr u "name" -- )   \ by-cases: and by-cases!:
  2>r ?value-taken 2r> stands-for wrapped named  s" :" stands-for part+
  swap alone part+ step+ ;

\ T e by-suffices: h is suffices h : T from e, or by ... where e is steps. by-tfae-have:
\ has its name in this way too. (Without a name Lean has no colon.)
: steps? ( v -- flag ) first-part dup if piece-text s" by" lfa-token= then ;
: colon-named ( p "x" -- p )
  next-token 2dup anonymous? if 2drop exit then  2dup ?name 2dup local+
  2drop here-token part+ s" :" stands-for part+ ;
: from+ ( p e -- p )
  {: e :}  e steps? 0= if s" from" stands-for part+ then e alone part+ ;
: colon-step ( T e c-addr u "x" -- e p )   \ the word, the name and T
  {: a u :}
  ?steps s" a statement and one value stand before this word" 2 ?at-most 2 ?values
  {: T e :}  e  a u stands-for wrapped colon-named T alone part+ ;
: sufficed ( T e "x" -- ) s" suffices" colon-step swap from+ step+ ;
: tfae-step ( T e "x" -- ) s" tfae_have" colon-step valued+ ;

\ ---- by-fact h  T := e end h
: headed-fact ( c-addr u "name" -- )   \ Lean's word for it
  2>r ?no-values 2r>  stands-for wrapped name-token {: head a u :}
  a u anonymous? 0= if head here-token part+ drop then
  head fact-signs list-open  a u newest op-word 2! ;
: fact-named ( c-addr u "name" -- ) ?steps headed-fact ;
: headed? ( style -- flag ) dup fact-signs = swap field-signs = or ;
: fact ( "name" -- ) s" have" fact-named ;
: fact-again ( "name" -- ) s" replace" fact-named ;   \ by-replace
: local-def ( "name" -- ) s" let" fact-named ;   \ by-def f x T := v end f
\ The fact or field whose header is being read: only variables are open above it.
: fact-header ( -- k true | false )
  opened# begin dup while 1- dup opened-at dup op-piece @ 0= if
    dup op-style @ headed? swap op-noted @ 0= and dup 0= if nip then exit then
    drop repeat ;
\ (Its variables go to it, and are no more open.)
: into-fact ( a-addr -- )
  op-piece @ fact-header drop opened-at op-head @ swap part+ drop ;
: fact-stated ( | T k -- )
  1+ ['] into-fact variables-from  ?one-statement
  newest op-head @  values 1 > dup newest op-typed !  if swap typed then drop
  newest op-noted on ;
: fact-assigned ( | T k -- )
  fact-stated  newest op-head @ here-token part+ drop ;
: ?fact-name ( c-addr u -- )
  newest op-word 2@ lfa-token= if exit then  s" this must be '" why+
  newest op-word 2@ why+ s" ', the name of the fact that is open" refuse ;
: fact-ended ( v "name" -- )
  newest op-noted @ 0= s" ':=' and a value are missing before 'end'" ?refuse
  s" one value stands before 'end'" 1 ?at-most 1 ?values
  newest op-head @ swap alone part+  name-token ?fact-name
  newest op-word 2@  newest-forgotten  2dup anonymous? if 2drop else local+ then step+ ;
' fact-ended at-end fact-signs closes

\ ---- A step of Lean's: by-lean[ ... ]lean, and a hole with a name.
: lean-step ( p -- ) ?steps  dup as-step wrapped step+ ;
: named-hole ( "name" -- v )   \ ?:
  ?open s" ?" stands-for level-max closed whole swap part+
  name-token 2drop here-token glued part+ ;
text-close
base !   \ the BASE this file was loaded with
