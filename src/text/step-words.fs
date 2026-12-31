\ The steps of a proof of a Lean file as words of a LeanForth text, from Lean's tree
\ (docs/design/LEANFORTH_TEXT.md, section 4; docs/user/LF_TEXT.md, "Steps"). The way back
\ is steps.fs. Untrusted, as words.fs, whose words these are.
\
\ A step whose kind of node has a shape of its own stands in the table step-forms. Any
\ other is written by its parts: its first word, then a value, a value behind `using`, a
\ list between [ ], settings, `at`: these are what a word by-NAME can say. What has other
\ parts, or a part no word can say, is one Lean text: by-lean[ ... ]lean.
\ A block stands on lines of its own, two columns further in; one short step that has no
\ steps in it stays in the line. The names that steps bring are noted as the reader does.
\
\   step-out ( stx -- )     one step          steps-lines ( items n -- )  a block's, at n
\   proof-out ( stx -- )    `by` behind `:=`  (both of words.fs's table: byTactic, calc)
\
\ Example, inside command-words:  tree step-out    \ writes  x double by-exact
\
\ State: the records of words.fs, read.fs and write.fs. Recursion as deep as the tree.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./words.fs

bridge-open
text-open
lf-text-private set-current
name-table: step-forms

\ ---- Blocks.
: seq-items ( tacticSeq -- items )   \ step, separator, step ..
  0 child-of dup s" tacticSeq1Indented" kind-is? over s" convSeq1Indented" kind-is? or
  0= ?words  0 child-of ;
: lean-step-out ( stx -- ) step-opener lean-behind ;
: step-out ( stx xt -- ) ['] lean-step-out in-words-or ;
defer step-form ( stx -- xt )
: one-step ( stx -- )
  dup step-opener lean-again if drop exit then  dup step-form step-out ;
: steps-lines ( items n -- )
  {: items n :} items children# 0 ?do
    items i child-of dup n line-for one-step 2 +loop ;
\ Whether a block stays in the line: one step without steps in it, and short.
40 constant short-step
name-table: step-blocks
step-blocks these-names tacticSeq convSeq doSeqIndent doSeqBracketed
defer holds-steps? ( stx -- flag )
:noname ( stx -- flag )
  dup step-blocks kind-value if drop true exit then
  ['] holds-steps? any-child? ;
is holds-steps?
: in-line? ( items -- flag )
  dup children# 1 <> if drop false exit then  0 child-of
  dup holds-steps? if drop false exit then  span-of swap - short-step < ;
\ The steps, up to the word that closes them; the names they bring end there.
: block-out ( tacticSeq -- )
  seq-items locals# indent {: items names n :}
  items in-line? if items 0 child-of one-step
  else items n 2 + steps-lines  n fresh-line then
  names names-back ;
: case-steps-out ( tacticSeq n -- )   \ behind the => of column n, or below it
  locals# {: seq n names :}  n wr wr-indent !  seq seq-items
  dup in-line? if 0 child-of one-step else n 2 + steps-lines then  names names-back ;
: closed-block ( tacticSeq -- ) block-out ['] steps-ended say ;
: by-out ( stx -- ) ['] steps-begun say  1 child-of closed-block ;
term-forms ' by-out has-words byTactic
:noname ( stx -- )
  ['] steps-begun say  1 child-of seq-items 2 steps-lines ; is proof-out
\ := by a; b of a variable or a field. Lean keeps the steps as data, with the `;`, and in
\ words they stand on lines; so with ↦, which the words give back as =>. Such steps stay
\ Lean text.
: +own-sign ( n leaf -- n' ) dup s" ;" atom-is? swap s" ↦" atom-is? or - ;
: own-signs? ( stx -- flag ) >r 0 ['] +own-sign r> leaves-each 0<> ;
: kept-steps-out ( binderTactic -- ) ['] steps-begun say  2 child-of lean-step-out ;
:noname ( stx -- )   \ := by simp, or another value
  dup s" binderTactic" kind-is? if
    dup own-signs? if kept-steps-out ['] steps-ended say exit then
    ['] steps-begun say  2 child-of closed-block exit then
  dup s" binderDefault" kind-is? 0= ?words  1 child-of above-out ; is default-value-out

\ ---- The parts of a step: those of a list or of a node around settings, each by itself.
: atom-child? ( stx i c-addr u -- flag )
  2>r child-of dup scalar? over node? or if 2r> 2drop drop false else 2r> atom-is? then ;
: rules? ( part -- flag )
  dup s" term[_]" kind-is? if drop false else 0 s" [" atom-child? then ;
: using? ( part -- flag ) 0 s" using" atom-child? ;
: with? ( part -- flag ) 0 s" with" atom-child? ;
: location? ( part -- flag ) s" location" kind-is? ;
: clause? ( part -- flag )   \ (add simp h), (erase simp h), of aesop
  dup 0 s" (" atom-child? 0= if drop false exit then
  dup 1 s" add" atom-child? swap 1 s" erase" atom-child? or ;
\ A part that has words of its own, whatever step it stands in.
: own-part? ( part -- flag )
  dup rules? over using? or over with? or over location? or swap clause? or ;
name-table: settings   settings these-names posConfigItem negConfigItem
settings these-names valConfigItem discharger
: setting-part? ( part -- flag ) settings kind-value 0<> ;
name-table: part-holders     \ what only holds parts
part-holders these-names null optConfig configItem simpaArgsRest
part-holders these-names group linarithArgsRest simpaUsingBangArgsRest orderArgs
: around? ( part -- flag ) part-holders kind-value 0<> ;
: one-part? ( part -- flag )
  dup own-part? swap around? 0= or ;
: parts-each ( i*x xt stx -- j*x )   \ xt ( i*x part -- j*x )
  {: xt stx :}  stx children# 0 ?do
    stx i child-of dup scalar? if drop else
      dup one-part? if xt execute else xt swap recurse then then loop ;
: found-part ( xt found part -- xt found' )
  over if drop exit then  nip 2dup swap execute 0= if drop 0 then ;
: part-seek ( stx xt -- part | 0 )
  0 rot ['] found-part swap parts-each nip ;
: term-part? ( part -- flag )
  dup operand? 0= if drop false exit then
  dup own-part? swap setting-part? or 0= ;
: only? ( part -- flag )
  dup operand? if drop false else s" only" atom-is? then ;
: ?part ( first n part -- first n' )   \ no words for one that no word can say
  dup operand? if term-part? if 1+ then exit then
  dup only? if drop exit then  2 pick <> ?words ;
: ?parts ( stx -- )   \ its first word, and one value at most
  dup ['] any-leaf first-leaf 0 rot ['] ?part swap parts-each nip 1 > ?words ;

\ ---- by-NAME.
: ending? ( c-addr u -- flag )   \ one that the reader would take for more than a name
  2dup s" _only" text-ends? >r s" _using" text-ends? r> or ;
: ?tactic ( c-addr u -- c-addr u )
  2dup tactic-name? 0= ?words  2dup [char] - byte-scan nip ?words  2dup ending? ?words ;
: by-name-out ( c-addr u -- )
  ?tactic s" by-" word-out  tuck out+
  >r text-made + r@ - r> [char] _ [char] - byte-changed ;
: leading-text ( stx -- c-addr u ) ['] any-leaf first-leaf leaf-text ;
: tactic-out ( stx -- ) leading-text by-name-out ;
: names-begun ( stx -- ) tactic-out s" [" out+ ;

\ ---- Lists of rules. A name alone has a tick, unless it is one of the proof's own.
: lone-name-out ( stx -- )
  leaf-text ?one-name 2dup variable? if word-out else ticked-out then ;
: rule-term ( stx -- ) bare dup ident? if lone-name-out else term-out then ;
: arrow-rule ( arrow term -- )
  rule-term children# if ['] leftward say then ;
: rewrite-rule ( stx -- ) two-children arrow-rule ;
: simp-rule ( stx -- )
  dup 1 child-of over 2 child-of arrow-rule
  0 child-of dup leaves# if stx-text word-out else drop then ;
: erased-rule ( stx -- )
  1 child-of bare dup ident? 0= ?words  leaf-text ?one-name
  2dup utf8-count 3 + ?fits  ['] erased say word-out ;
: star-rule ( stx -- ) drop ['] all-hypotheses say ;
defer rule-out ( stx -- )
: grind-mark-out ( null -- )   \ [=] of the = that Lean has before the term
  dup leaves# 0= if drop exit then
  s" [" word-out stx-text out+ s" ]" out+  ['] grind-marked ?said ;
: grind-rule ( stx -- )   \ f, = f, or - f
  0 child-of dup s" grindErase" kind-is? if erased-rule exit then
  dup s" grindLemma" kind-is? 0= ?words
  dup 1 child-of rule-term  0 child-of grind-mark-out ;
name-table: rule-forms
rule-forms ' rewrite-rule has-words rwRule
rule-forms ' simp-rule has-words simpLemma
rule-forms ' erased-rule has-words simpErase
rule-forms ' star-rule has-words simpStar
rule-forms ' grind-rule has-words grindParam
: given-rule ( stx -- ) 0 child-of rule-out ;
rule-forms ' given-rule has-words arg   \ of apply_rules and solve_by_elim
rule-forms ' erased-rule has-words erase
rule-forms ' star-rule has-words star
:noname ( stx -- )
  dup rule-forms kind-value
  ?dup if in-words-or-lean else rule-term then ; is rule-out
: rules-out ( part|0 -- ) ?dup if 1 child-of ['] rule-out items-each then ;

\ ---- at[ h ].
: place-out ( stx -- )
  bare dup ident? 0= if dup s" locationType" kind-is? 0= ?words then
  ['] leaf-out swap leaves-each ;
: places-out ( locationHyp -- )
  dup 0 child-of dup children# 0 ?do dup i child-of place-out loop drop
  1 child-of dup scalar? if drop else ['] leaf-out swap leaves-each then ;
: located-out ( part|0 -- )
  ?dup 0= if exit then  ['] located say  1 child-of
  dup s" locationHyp" kind-is? if places-out else drop s" *" word-out then
  ['] list-closed say ;

\ ---- A step by its parts.
\ (+contextual is written as it stands.)
: valued-setting-out ( part -- )   \ (maxSteps := 100)
  dup 3 child-of above-out  ['] setting-given say  1 child-of leading-text word-out ;
: discharger-out ( part -- )   \ (disch := simp), (discharger := simp): in a node
  dup 1 child-of leading-text s" disch" lfa-token=
  if s" disch[" else s" discharger[" then  word-out  3 child-of block-out
  ['] list-closed say ;
: setting-out ( part -- )
  dup setting-part? 0= if drop exit then
  dup s" valConfigItem" kind-is? if valued-setting-out exit then
  dup s" discharger" kind-is? if discharger-out else stx-text word-out then ;
: lists-out ( stx -- )   \ `[`, settings and rules, `]`; nothing where it has neither
  dup ['] rules? part-seek over ['] setting-part? part-seek {: stx rules setting :}
  rules setting or 0= if exit then
  s" [" out+  ['] setting-out stx parts-each  rules rules-out  ['] list-closed say ;
\ filter_upwards [h] with x hx using e: e stands last, and can name x and hx.
: with-or-using? ( part -- flag ) dup with? swap using? or ;
: using-last ( stx -- part | 0 )   \ the part `using` that Lean has behind `with`
  dup ['] with-or-using? part-seek dup if with? then
  if ['] using? part-seek else drop 0 then ;
: using-first ( stx -- part | 0 )   \ any other one
  dup using-last if drop 0 else ['] using? part-seek then ;
: value-before ( stx -- using? )   \ its value, and one behind `using`: true
  dup ['] term-part? part-seek swap using-first {: term using :}
  term if term above-out then  using if using 1 child-of above-out then  using 0<> ;
\ with[ h << a b >> ]: names or patterns; those behind them can name them.
defer pattern-out ( stx -- )
: with-out ( part|0 -- )
  ?dup 0= if exit then  ['] with-names say
  1 child-of dup list? if ['] pattern-out children-each else pattern-out then
  ['] list-closed say ;
\ add[ safe a simp [ b c ] ]: words that say what a rule is, and its names. What is no
\ name has no words.
: rule-name-out ( rule -- )
  dup children# 1 <> ?words  leading-text ?one-name word-out ;
: rule-names-out ( null -- )
  s" [" word-out  ['] rule-name-out items-each  ['] list-closed say ;
: rule-word-out ( feature -- ) stx-text 2dup rule-word? 0= ?words word-out ;
: added-rule-out ( rule -- )
  dup children# 1 = ?words  dup 0 child-of rule-word-out
  dup children# 4 = if 2 child-of rule-names-out exit then
  1 child-of dup children# 1 = if rule-name-out else recurse then ;
: clause-out ( part -- )
  dup clause? 0= if drop exit then
  dup 1 child-of leaf-text word-out s" [" out+
  2 child-of ['] added-rule-out items-each  ['] list-closed say ;
: behind-out ( stx -- )   \ at[ ], with[ ] and a value that Lean has behind them
  ['] clause-out over parts-each
  dup ['] location? part-seek located-out  dup ['] with? part-seek with-out
  using-last ?dup if 1 child-of above-out  ['] using-given say then ;
: generic-out ( stx -- )
  dup node-said  dup ?parts  dup value-before {: stx behind? :}  stx tactic-out
  stx ['] only? part-seek if s" -only" out+ then  behind? if s" -using" out+ then
  stx lists-out  stx behind-out ;
\ congr 1 with x hx, without settings and a second number; apply h x at k.
: congr-with-out ( stx -- )
  dup 1 child-of children# over 5 child-of children# or ?words
  dup 2 child-of dup children# if 0 child-of above-out else drop then
  dup tactic-out  ['] with-names say
  4 child-of ['] pattern-out children-each  ['] list-closed say ;
step-forms ' congr-with-out has-words congrConfigWith
: apply-at-out ( stx -- )
  dup 1 child-of above-out  dup tactic-out  ['] located say
  3 child-of leaf-out  ['] list-closed say ;
step-forms ' apply-at-out has-words tacticApply_At_
\ simpa [ a ] using! h: the value stands in Lean's tree behind the word, in no part.
: using!-out ( stx -- )
  dup 1 child-of leaves# over 2 child-of leaves# or ?words  3 child-of
  dup 1 child-of leaves# ?words  dup 5 child-of above-out  s" by-simpa" word-out
  dup 2 child-of leaves# if s" -only" out+ then  s" -using!" out+ lists-out ;
step-forms ' using!-out has-words simpaUsingBang
:noname ( stx -- xt )
  dup node? 0= ?words  step-forms kind-value ?dup 0= if ['] generic-out then ;
is step-form

\ ---- Steps with names behind them.
: known-name-out ( stx -- ) dup ident? 0= ?words  leaf-text ?one-name word-out ;
: names-listed ( stx -- )
  dup names-begun  dup 1 child-of ['] known-name-out children-each ['] list-closed say
  ['] location? part-seek located-out ;
: exacts-out ( stx -- )
  dup names-begun  2 child-of ['] rule-term items-each  ['] list-closed say ;
step-forms ' exacts-out has-words exacts
: use-out ( stx -- )   \ use a, b
  dup 3 child-of children# 2 < if generic-out exit then
  dup 1 child-of leaves# ?words
  dup names-begun  3 child-of ['] rule-term items-each  ['] list-closed say ;
step-forms ' use-out has-words useSyntax
step-forms ' names-listed has-words unfold
step-forms ' names-listed has-words delta
: one-or-names ( stx -- )
  dup 1 child-of children# 1 = if generic-out else names-listed then ;
step-forms ' one-or-names has-words subst
step-forms ' one-or-names has-words clear
step-forms ' one-or-names has-words revert

\ ---- Patterns.
: sole-child ( stx -- stx' ) dup children# 1 <> ?words  0 child-of ;
: pattern-bare ( stx -- stx' )   \ without what only holds one pattern
  begin unwrapped-pattern dup pattern-pair? if 1 child-of true else
    dup s" one" kind-is? if 0 child-of true else false then then while repeat ;
: new-name-out ( c-addr u -- )
  2dup no-name? 0= if ?one-name 2dup local+ then word-out ;
: fields-as ( items c-addr u -- ) word-out ['] pattern-out items-each s" >>" word-out ;
: fields-out ( items -- ) s" <<" fields-as ;
: bars? ( stx -- flag ) s" rcasesPatMed" kind-is? ;
: tight-pattern-out ( stx -- )   \ ( a | b ) where bars are inside another pattern's
  pattern-bare dup bars? if s" (" word-out pattern-out s" )" word-out
  else pattern-out then ;
: bars-out ( items -- )
  dup children# 0 ?do i if s" |" word-out then
    dup i child-of tight-pattern-out 2 +loop drop ;
name-table: pattern-forms   \ xt ( stx -- )
: of-type-out ( pattern type -- )   \ hx of[ T ]
  swap tight-pattern-out  type-in-brackets ;
\ (Any other of this kind has no type and is unwrapped.)
: typed-out ( stx -- ) two-children 1 child-of of-type-out ;
pattern-forms ' typed-out has-words rcasesPatLo
: rintro-typed-out ( stx -- )
  dup 1 child-of sole-child swap 2 child-of 1 child-of of-type-out ;
pattern-forms ' rintro-typed-out has-words binder
: intro-typed-out ( stx -- ) dup 1 child-of swap 3 child-of 0 child-of of-type-out ;
pattern-forms ' intro-typed-out has-words typeAscription
: all-parts-out ( stx -- ) 1 child-of fields-out ;   \ << a b >>
: tuple-pattern-out ( stx -- )   \ of intro, (a, b), or of rcases, ⟨a, b⟩
  dup leading-text s" (" lfa-token= if tuple-names-out else all-parts-out then ;
pattern-forms ' tuple-pattern-out has-words tuple
pattern-forms ' all-parts-out has-words anonymousCtor
: all-arguments-out ( stx -- )   \ @<< a b >> of rcases, for @⟨a, b⟩
  1 child-of dup s" tuple" kind-is? 0= ?words  1 child-of s" @<<" fields-as ;
pattern-forms ' all-arguments-out has-words explicit
: either-out ( stx -- ) 0 child-of bars-out ;   \ a | b
pattern-forms ' either-out has-words rcasesPatMed
: name-of-one-out ( stx -- ) dup leaves# 1 <> ?words  leading-text new-name-out ;
:noname ( stx -- )
  pattern-bare dup pattern-forms kind-value ?dup 0= if ['] name-of-one-out then execute ;
is pattern-out
: sole-name? ( stx -- flag )   \ one that can stand without brackets: `-` cannot
  dup leaves# 1 = if leading-text one-name? else drop false then ;
: all-patterns ( stx -- )   \ by-intro: x, by-rintro[ x << a b >> ]
  dup 1 child-of dup children# 0= if drop generic-out exit then
  dup children# 1 = if dup 0 child-of pattern-bare
    dup sole-name? if nip swap tactic-out s" :" out+ pattern-out exit then drop then
  swap names-begun  ['] pattern-out children-each  ['] list-closed say ;
: ?nothing-behind ( stx -- stx ) dup 2 child-of leaves# ?words ;
: patterns-alone ( stx -- ) ?nothing-behind all-patterns ;
step-forms ' patterns-alone has-words intro
step-forms ' patterns-alone has-words intros
step-forms ' patterns-alone has-words rintro
step-forms ' patterns-alone has-words tacticFunext___
step-forms ' patterns-alone has-words tacticExt1___
step-forms ' patterns-alone has-words introv
step-forms ' patterns-alone has-words renameI
: equation-out ( null -- )   \ of h : e, if it is there
  dup children# if ['] equation say  0 child-of leading-text new-name-out else drop then ;
: named-value-out ( stx -- )   \ e, or e equation: h
  dup 1 child-of above-out  0 child-of equation-out ;
: target-out ( targets -- ) sole-child named-value-out ;
: taken-apart-out ( stx -- )
  dup 2 child-of children# 0= if dup 1 child-of target-out tactic-out exit then
  dup 1 child-of ['] named-value-out items-each  s" by-rcases[" word-out
  2 child-of 1 child-of pattern-out  ['] list-closed say ;
step-forms ' taken-apart-out has-words rcases
: type-before ( null -- )   \ T of `: T`, if it is there
  dup children# if 1 child-of above-out else drop then ;
: obtained-out ( stx -- )
  dup 2 child-of type-before  dup 3 child-of dup children# 0= ?words
  1 child-of sole-child above-out  s" by-obtain[" word-out
  1 child-of dup children# 0= ?words 0 child-of pattern-out  ['] list-closed say ;
step-forms ' obtained-out has-words obtain
: names-chosen ( stx k -- )   \ k: the part with the names; `using` is behind it
  2dup 1+ child-of dup using? 0= ?words  1 child-of above-out
  over names-begun  child-of ['] pattern-out children-each  ['] list-closed say ;
: chosen-out ( stx -- ) 2 names-chosen ;   \ h by-choose[ x hx ]
: chosen!-out ( stx -- ) 1 names-chosen ;   \ of a kind of its own
step-forms ' chosen-out has-words choose
step-forms ' chosen!-out has-words tacticChoose!___Using_

\ ---- Alternatives.
: tag-out ( group -- )   \ inl, @inl, _
  dup leaves# 1 = if leading-text
    2dup anonymous? 0= if ?one-name then else stx-text 2dup all-explicit? 0= ?words then
  word-out ;
: case-name-out ( leaf -- ) leaf-text 2dup s" @" compare 0= ?words new-name-out ;
: names-of-case ( names -- ) ['] case-name-out swap leaves-each ;
: ?steps-behind ( null -- tacticSeq )
  dup 0 s" =>" atom-child? 0= ?words  1 child-of dup s" tacticSeq" kind-is? 0= ?words ;
: tag-and-names ( stx -- ) dup 1 child-of tag-out  2 child-of names-of-case ;
: case-begins ( tags -- )   \ | a x | b y =>
  dup children# 0 ?do ['] arm say  dup i child-of tag-and-names loop drop ;
: case-steps-or-hole ( stx -- )   \ ?_ leaves the goal
  dup 1 child-of dup s" syntheticHole" kind-is? if
    nip stx-text 2dup s" ?_" compare ?words word-out
  else drop ?steps-behind indent case-steps-out then ;
: alternative-out ( stx n -- )
  over swap line-for  locals# >r  dup 0 child-of case-begins
  s" =>" word-out  1 child-of case-steps-or-hole  r> names-back ;
\ The last one can stand without => and steps; its names stay.
: last-alternative-out ( stx n -- )
  over 1 child-of leaves# if alternative-out exit then
  over swap line-for  0 child-of case-begins ;
: alternatives-out ( inductionAlts -- )   \ and by-end
  dup 1 child-of leaves# ?words  indent {: alts n :}
  alts 2 child-of dup children# 1- 0 max 0 ?do dup i child-of n alternative-out loop
  dup children# 1- child-of n last-alternative-out
  n fresh-line  ['] steps-ended say ;
: eliminator-out ( null -- )
  dup children# 0= if drop exit then
  1 child-of bare dup ident? if ['] using-name say known-name-out exit then
  above-out  ['] using-given say ;
: generalized-out ( null -- )
  dup children# 0= if drop exit then
  ['] generalized say  1 child-of ['] known-name-out children-each
  ['] list-closed say ;
: cases-out ( stx k -- )   \ k: the part that has the alternatives
  over 1 child-of ['] named-value-out items-each  over tactic-out
  2dup child-of children# if s" -with" out+ then  over 2 child-of eliminator-out
  dup 4 = if over 3 child-of generalized-out then
  child-of dup children# if 0 child-of alternatives-out else drop then ;
: cases-step ( stx -- ) 3 cases-out ;
: induction-step ( stx -- ) 4 cases-out ;
step-forms ' cases-step has-words cases
step-forms ' induction-step has-words induction

\ ---- Steps with steps in them.
: braced-out ( tacticSeq -- ) ['] goal-begun say  block-out  ['] goal-ended say ;
: goal-out ( stx -- ) 1 child-of braced-out ;
step-forms ' goal-out has-words cdot
: branches-out ( then else -- ) swap braced-out s" else" word-out braced-out ;
: if-named-words ( stx -- )   \ if h : c then steps else steps
  {: f :}  f 3 child-of above-out  ['] if-named say
  f 1 child-of leading-text new-name-out  f 5 child-of f 7 child-of branches-out ;
: if-named-out ( stx -- ) ['] if-named-words scoped-out ;
step-forms ' if-named-out has-words tacDepIfThenElse
: if-unnamed-out ( stx -- )
  {: f :}  f 1 child-of above-out  ['] if-unnamed say
  f 3 child-of f 5 child-of branches-out ;
step-forms ' if-unnamed-out has-words tacIfThenElse
: group-out ( stx -- ) ['] group-begun say  1 child-of closed-block ;
step-forms ' group-out has-words paren
: steps-within ( stx -- ) dup tactic-out  1 child-of closed-block ;
step-forms ' steps-within has-words allGoals
step-forms ' steps-within has-words anyGoals
step-forms ' steps-within has-words tacticTry_
step-forms ' steps-within has-words tacticRepeat_
step-forms ' steps-within has-words focus
step-forms ' steps-within has-words repeat'
step-forms ' steps-within has-words failIfSuccess
step-forms ' steps-within has-words withReducible
step-forms ' steps-within has-words withReducibleAndInstances
step-forms ' steps-within has-words withUnfoldingAll
: names-and-steps ( names stx k -- )   \ k: the part with the steps
  locals# {: stx k names :}  names-of-case s" =>" word-out
  stx k child-of closed-block  names names-back ;
: case-out ( stx -- )
  dup 1 child-of sole-child  ['] case-begun say
  dup 0 child-of tag-out  1 child-of swap 3 names-and-steps ;
step-forms ' case-out has-words case
: next-out ( stx -- ) ['] next-begun say  dup 1 child-of swap 3 names-and-steps ;
step-forms ' next-out has-words tacticNext_=>_
: then-out ( stx -- )
  dup 0 child-of one-step  ['] then-step say
  2 child-of dup s" tactic_<;>_" kind-is? ?words one-step ;
step-forms ' then-out has-words tactic_<;>_
: each-out ( stx -- )   \ s <;> [t; u]
  dup 0 child-of one-step  ['] each-begun say  indent {: n :}
  3 child-of n 2 + steps-lines  n fresh-line ['] list-closed say ;
step-forms ' each-out has-words seq_focus
\ (All steps behind `classical` are its own, in Lean's tree.)
: classical-out ( stx -- )
  dup tactic-out  1 child-of seq-items indent steps-lines ;
step-forms ' classical-out has-words tacticClassical_
step-forms ' classical-out has-words classical
: rwa-at-out ( stx -- )
  dup tactic-out s" [" out+  dup 1 child-of rules-out ['] list-closed say
  ['] located say  3 child-of known-name-out  ['] list-closed say ;
step-forms ' rwa-at-out has-words rwaAt

\ ---- by_cases h : p, and chains.
: by-cases-out ( stx -- )
  dup 1 child-of dup children# 0= if drop generic-out exit then
  swap 2 child-of above-out  s" by-cases:" word-out 0 child-of leaf-text new-name-out ;
step-forms ' by-cases-out has-words tacticBy_cases_:_
: by-cases!-out ( stx -- )
  dup 1 child-of leaves# over 2 child-of children# 0= or ?words
  dup 3 child-of above-out  s" by-cases!:" word-out
  2 child-of 0 child-of leaf-text new-name-out ;
step-forms ' by-cases!-out has-words byCases!
: chain-line ( relation proof n -- )
  2 pick swap line-for  swap term-out  term-out ;
: first-line ( calcFirstStep n -- )   \ a relation and its proof, or a value alone
  {: n :}  two-children  dup children# if 1 child-of n chain-line exit then
  drop dup n line-for term-out ;
: next-line ( calcStep -- ) dup 0 child-of swap 2 child-of indent chain-line ;
: chain-lines ( calcSteps -- )   \ a value alone is no chain
  dup 0 child-of 1 child-of children# over 1 child-of children# or 0= ?words
  indent >r  dup 0 child-of r@ 2 + first-line
  1 child-of ['] next-line children-each  r> fresh-line  ['] list-closed say ;
: chain-out ( stx -- ) ['] chain-begun say  1 child-of chain-lines ;
term-forms ' chain-out has-words calc
: by-chain-out ( stx -- ) ['] by-chain-begun say  1 child-of chain-lines ;
step-forms ' by-chain-out has-words calcTactic

\ ---- have, let and such.
: let-name ( letDecl -- c-addr u )   \ _ where there is none
  0 child-of dup s" letIdDecl" kind-is? over s" letEqnsDecl" kind-is? or 0= ?words
  0 child-of 0 child-of dup ident? if leaf-text ?one-name exit then
  s" hygieneInfo" kind-is? 0= ?words s" _" ;
: let-part ( letDecl i -- stx ) swap 0 child-of swap child-of ;
: let-type ( letDecl -- T | missing )
  2 let-part dup children# if 0 child-of then 1 child-of ;
: let-value ( letDecl -- stx ) 0 child-of dup children# 1- child-of ;   \ or its cases
defer cases-below ( matchAlts n -- )   \ arm-words.fs
\ The name can be a pair: have ⟨a, b⟩ := h.
: let-pattern ( letDecl -- pattern type value )
  0 child-of dup s" letPatDecl" kind-is? 0= ?words
  dup 0 child-of dup odd-part? ?words  over 2 child-of rot 4 child-of ;
: simple-let ( letDecl -- name type value )
  dup 1 let-part children# ?words
  dup 0 child-of 0 child-of  over 2 let-part  rot let-value ;
: let-parts ( letDecl -- name type value )
  dup 0 child-of s" letIdDecl" kind-is? if simple-let else let-pattern then ;
\ (Lean's own `_` for a name, `let _ := e`, is '_ here: _ stands for none.)
: bound-name-out ( name -- )   \ a letId, or a pattern
  dup s" letId" kind-is? if 0 child-of then
  dup s" hole" kind-is? if drop blank-name$ word-out exit then
  dup s" hygieneInfo" kind-is? if drop s" _" word-out exit then  untyped-part ;
: name-had ( c-addr u -- ) 2dup anonymous? if 2drop else local+ then ;
\ T e by-have: h, e by-have:= h; xt ( c-addr u -- ) writes the word `have` as it is here.
: let-opened ( letDecl c-addr u xt -- )
  {: a u xt :}  let-parts {: name type value :}
  type children# if type 0 child-of 1 child-of above-out s" :" else s" :=" then
  value above-out  a u xt execute out+  name bound-name-out ;
: short-let ( letDecl c-addr u -- ) ['] by-name-out let-opened ;
: fact-binders ( binders -- ) ['] binder-out children-each ;
: assigned-steps ( items n -- )   \ := by and the steps
  over in-line? if
    drop ['] any-assigned say ['] steps-begun say 0 child-of one-step exit then
  dup fresh-line ['] any-assigned say ['] steps-begun say
  tuck 2 + steps-lines fresh-line ;
: value-behind ( stx -- )   \ behind := in its line
  indent dup 2 + wr wr-indent ! swap term-out  wr wr-indent ! ;
: fact-value ( stx n -- )
  over s" matchAlts" kind-is? if tuck 2 + cases-below fresh-line exit then
  over s" byTactic" kind-is? if swap 1 child-of seq-items swap assigned-steps exit then
  drop ['] any-assigned say value-behind ;
: fact-header-out ( letDecl -- )
  dup let-name word-out  dup 1 let-part fact-binders
  let-type dup scalar? if drop else above-out then ;
: fact-out ( letDecl xt -- )
  indent locals# {: d xt n names :}
  xt say  d fact-header-out  d let-value n fact-value  names names-back
  ['] any-ended say  d let-name 2dup word-out name-had ;
: fact? ( letDecl -- flag )
  dup 1 let-part children# 0<> swap let-value
  dup s" byTactic" kind-is? swap s" matchAlts" kind-is? or or ;
: have-out ( stx -- )
  dup 1 child-of leaves# ?words  2 child-of
  dup fact? if ['] fact fact-out else s" have" short-let then ;
step-forms ' have-out has-words tacticHave__
: let-out ( stx -- )   \ haveI, letI
  dup 1 child-of leaves# ?words  dup 2 child-of swap leading-text short-let ;
: let-or-def-out ( stx -- )   \ let x := v, and let f (x : T) := v
  dup 1 child-of leaves# if ?words then
  dup 2 child-of dup 1 let-part children# if nip ['] local-def fact-out
  else drop let-out then ;
step-forms ' let-or-def-out has-words tacticLet__
step-forms ' let-out has-words tacticHaveI__
step-forms ' let-out has-words tacticLetI__
: replace-out ( stx -- )
  1 child-of dup fact? if ['] fact-again fact-out else s" replace" short-let then ;
step-forms ' replace-out has-words replace

\ ---- suffices, set, tfae_have.
: from-or-by-out ( stx xt -- )   \ xt ( term -- ) writes what stands behind `from`
  over s" fromTerm" kind-is? if swap 1 child-of swap execute exit then
  drop dup s" byTactic'" kind-is? 0= ?words by-out ;
: colon-name-out ( stx -- )   \ h of `h :`, or _ for no name
  dup s" hygieneInfo" kind-is? if drop s" _" else 0 child-of leaf-text then new-name-out ;
: suffices-out ( stx -- )
  1 child-of dup 1 child-of above-out  dup 2 child-of ['] above-out from-or-by-out
  s" by-suffices:" word-out  0 child-of colon-name-out ;
step-forms ' suffices-out has-words tacticSuffices_
: arrow-only-out ( stx -- )   \ 1 → 2: the reader has no word for Lean's ←
  stx-text 2dup s" ←" compare 0= ?words word-out ;
: tfae-type-out ( tfaeType -- )
  dup 0 child-of term-out  dup 2 child-of term-out  1 child-of arrow-only-out ;
: tfae-out ( stx -- )
  1 child-of 0 child-of dup s" tfaeHaveIdDecl" kind-is? 0= ?words
  dup 0 child-of 1 child-of tfae-type-out  dup 2 child-of above-out
  s" by-tfae-have:" word-out  0 child-of 0 child-of colon-name-out ;
step-forms ' tfae-out has-words tfaeHave
: set-with-out ( null -- )   \ with h, with ← h
  dup children# 0= if drop exit then
  ['] with-names say  dup 1 child-of children# if ['] leftward say then
  2 child-of pattern-out  ['] list-closed say ;
: set-step-out ( stx -- )
  dup 1 child-of children# ?words  2 child-of
  dup 1 child-of dup type-before  over 3 child-of above-out
  children# if s" by-set:" else s" by-set:=" then word-out
  dup 0 child-of pattern-out  4 child-of set-with-out ;
step-forms ' set-step-out has-words setTactic

\ ---- ?x
: hole-out ( stx -- )
  1 child-of dup ident? if ['] named-hole say leaf-text ?one-name word-out
  else drop s" ?_" word-out then ;
term-forms ' hole-out has-words syntheticHole
text-close
bridge-close
base !   \ the BASE this file was loaded with
