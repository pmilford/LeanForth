\ Further steps of a proof that hold others, and what stands in a step's list or behind
\ its name (docs/user/LF_TEXT.md, "Steps"). Untrusted, as read.fs, whose words these are.
\
\   match-begun ( v1 .. vn -- )   x h by-match-with | 0 _ => steps | n 1 + h => ... by-end
\   first-begun ( -- )            by-first | steps | steps by-end
\   among? ( signs -- flag )      whether | is the next alternative of these
\   conv-begun ( | v "name" -- )  by-conv by-conv-rhs p by-conv-in by-conv-at: h
\   lifted ( n T | n T h -- )     by-lift by-lift-using
\   depth-named depth-patterned ( | n -- )   1 by-ext: x, 1 by-ext[ x y ]: Lean's : 1
\   named-of-type ( | T c-addr u "name" -- )   by_contra! h, or by_contra! h : T
\   cleared-except ( "names ]" -- )   by-clear-except[ x y ]: clear * - x y
\   setting-given ( v "name" -- )   100 setting: maxSteps, in the list of a step
\   rules-given ( "rules ]" -- )   add[ safe a simp [ b c ] ], behind by-aesop; erase[
\   discharger-begun ( -- )       disch[ steps ], there too, up to its ]; or discharger[
\
\ Example (rows.fs has the spellings):
\   s" def f a := by by-first | by-rfl | by-simp by-end end f" 0 command-read drop
\   command-text type         \ prints first, and | rfl and | simp on lines below it
\
\ State: rd-opened of read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./steps.fs

text-open
lf-text-private set-current
bracket: discharger-signs disch[ ]

\ ---- Alternatives of a match and of first. The patterns of a match are values, each of
\ its cases is that of by-cases-with from its => on.
: matched-with ( p discriminants -- p' ) part+ s" with" stands-for part+ ;
: discriminants ( v1 .. vn -- p )
  values 0= s" a value to match is missing before this word" ?refuse
  values 0 closed whole listed ;
: match-head ( v1 .. vn -- p )
  discriminants s" match" stands-for wrapped swap matched-with ;
: match-begun ( v1 .. vn -- )
  ?steps match-head 0 match-steps-signs block-opened  newest op-only on ;
: first-begun ( -- )
  ?steps ?no-values  s" first" stands-for wrapped 0 first-signs block-opened
  newest op-only on ;
\ Whether the newest open thing has these signs, or is a case of what has them.
: outside? ( signs -- flag )
  opened# 2 - dup 0< if 2drop false else opened-at op-style @ = then ;
: among? ( signs -- flag )
  dup newest-is? if drop true exit then
  case-signs newest-is? if outside? else drop false then ;
: case-next ( -- ) ?open ?no-values  ?alternative-done ;
: first-next ( -- ) case-next  here-token wrapped 0 case-signs block-opened ;

\ ---- Steps on a part of a goal.
: conv-head ( | v c-addr u -- p )   \ conv, or conv in v
  s" -in" ending-cut {: a u in? :}
  in? 0= if ?no-values a u head-of exit then  ?one-taken 1 ?values
  s" in" stands-for wrapped swap alone part+  a u head-of swap part+ ;
: conv-begun ( | v "name" -- )   \ by-conv, p by-conv-in, by-conv-at: h
  ?steps  step-name s" -at:" ending-cut >r  conv-head
  r> if s" at" stands-for part+ a-name then
  s" =>" stands-for part+  0 block-signs block-opened ;

\ 2 by-on-goal and 2 4 by-slice-lhs: numbers that Lean has behind the word, and steps.
: numbered-begun ( | n1 .. nk -- )
  ?steps 1 ?values  values numbers? 0= s" numbers stand before this step" ?refuse
  step-name head-of values 1- numbers+  s" =>" stands-for part+
  0 block-signs block-opened ;

\ ---- Values with a word of Lean's between them.
: ?lifted ( n T | n T h using? -- n T | n T h )
  1 and 2 + >r  s" what is lifted, its new type and a proof stand before this word"
  r@ ?at-most  r> ?values ;
: lift-head ( n T -- p )   \ lift n to T
  >r  s" lift" stands-for wrapped swap with-more part+  s" to" stands-for part+
  r> with-more part+ ;
: lifted ( n T | n T h "name" -- )
  ?steps  step-name s" -using" text-ends? {: using? :}  using? ?lifted
  using? if -rot lift-head swap 5 using+ else lift-head then  step+ ;
: named-of-type ( | T c-addr u "name" -- )
  {: a u :}  ?steps  values if a u by-cases-named else a u naming-step then ;
: depth-behind ( | n p -- | p' )
  values 1 > if s" :" stands-for part+ swap alone part+ then ;
: ?depth ( | n -- | n ) ?steps s" one number stands before this step" 1 ?at-most ;
: depth-named ( | n "x" -- ) ?depth s" ext" stands-for wrapped named depth-behind step+ ;
: depth-alone ( | n -- ) ?depth s" ext" stands-for wrapped depth-behind step+ ;
: depth-patterned ( | n "patterns ]" -- )
  ?depth s" ext" stands-for wrapped patterns-to depth-behind step+ ;

\ by-clear-except[ x y ] is clear * - x y; by-clear-except[ ] keeps what the goal needs.
: cleared-except ( "names ]" -- )
  ?steps ?no-values  s" clear" stands-for wrapped s" *" stands-for part+
  s" -" stands-for part+  known-names-to step+ ;

\ ---- Settings of a step with a value: (maxSteps := 100), (disch := simp).
: ?in-list ( -- )
  ?open in-rules? 0= s" a setting stands in the list of a step, by-simp[ ... ]" ?refuse ;
: setting-given ( v "name" -- )
  ?in-list 1 ?values  dup has-mark? ?unmarked  named-argument head-longer ;
: word-without-bracket ( -- p )   \ disch of disch[
  the-token 1- stands-for ;
: discharger-begun ( -- )
  ?in-list  s" (" stands-for wrapped  word-without-bracket part+  s" :=" stands-for part+
  0 discharger-signs block-opened ;
: discharger-ended ( -- ) steps-done s" )" stands-for part+ head-longer ;
' discharger-ended at-square discharger-signs closes

\ by-aesop add[ safe a simp [ b c ] ] is aesop (add safe a, simp [b, c]): each rule has
\ words that say what it is, and behind them its names; some need no brackets.
name-table: rule-words
rule-words these-names safe norm unsafe apply simp unfold constructors forward destruct
rule-words these-names cases
: percentage? ( c-addr u -- flag )
  2dup s" %" text-ends? if 1- decimal-digits? else 2drop false then ;
: rule-word? ( c-addr u -- flag )
  2dup percentage? if 2drop true else rule-words name-table-find 0<> then ;
: rule-names+ ( v1 .. vn n p -- p )
  over 0= s" a rule's names stand behind what it is: add[ simp a b ]" ?refuse
  {: n p :}  n 1 > if n rule-signs enclosed then  p swap part+ ;
: rule-word+ ( v1 .. vn n p -- p )   \ behind names it begins another rule
  over if rule-names+ comma part+ else nip then  here-token part+ ;
: names-taken ( "names ]" -- v1 .. vn n )
  0 begin next-token 2dup list-end? 0= while ?name here-token swap 1+ repeat
  2drop  dup 0= s" a name must stand between the brackets" ?refuse ;
: rule-value ( c-addr u -- v )   \ a name, or some: [ a b ]
  2dup s" [" lfa-token= if 2drop names-taken rule-signs enclosed exit then
  ?name here-token ;
: rule-token ( .. n p c-addr u -- .. n' p' )
  {: n p a u :}
  a u rule-word? if n p rule-word+ 0 swap else a u rule-value  n 1+ p then ;
: rules-to ( p "rules ]" -- p )
  0 swap begin next-token 2dup list-end? 0= while rule-token repeat 2drop rule-names+ ;
\ In t <;> u the words behind it go to u: what stands behind the last <;>.
: begins-step ( p part -- p' )
  dup piece-text s" <;>" lfa-token= if nip next-part else drop then ;
: step-at-end ( p -- p' )
  dup first-part begin dup while tuck begins-step swap next-part repeat drop ;
: ?aesop ( p -- p )
  dup step-at-end ['] first-part outermost piece-text s" aesop" search nip nip 0=
  s" rules like these stand behind by-aesop" ?refuse ;
: rules-given ( "rules ]" -- )   \ add[ and erase[
  to-last ?aesop  word-without-bracket s" (" stands-for wrapped swap part+ rules-to
  s" )" stands-for part+  part+ drop ;
text-close
base !   \ the BASE this file was loaded with
