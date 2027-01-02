\ The actions of a program of a Lean file as words of a LeanForth text, from Lean's tree
\ of a `do` block (docs/design/LEANFORTH_PROGRAMS.md, sections 3.1 and 3.2;
\ docs/user/LF_PROGRAMS.md). The way back is actions.fs. Untrusted, as words.fs, whose
\ words these are.
\
\ Each kind of action has a word in the table act-forms. What has none, or a part that no
\ word can say, is one Lean text: do-lean[ ... ]lean. A block stands on lines of its own,
\ two columns further in; one short action that holds no others stays in the line.
\
\   act-out ( doElem -- )    one action        acts-out ( doSeq -- )  a block's, with the
\                                              names that end with it
\
\ Example, inside command-words:  tree act-out    \ writes  x f do-run
\
\ State: the records of words.fs, read.fs and write.fs. Recursion as deep as the tree.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./arm-words.fs

bridge-open
text-open
lf-text-private set-current
name-table: act-forms

\ ---- Blocks.
: lean-act-names ( stx -- ) stx-text lean-names-bound ;
: lean-act-out ( stx -- ) dup act-opener lean-behind  lean-act-names ;
: one-word-act? ( stx -- flag )   \ one that a library defines
  dup children# 1 = if 0 child-of node? 0= else drop false then ;
: one-word-out ( stx -- )   \ do-NAME
  0 child-of leaf-text 2dup tactic-name? 0= ?words  s" do-" word-out out+ ;
: act-words-out ( doElem -- )
  dup act-forms kind-value ?dup if execute exit then
  dup one-word-act? 0= ?words one-word-out ;
: act-out ( doElem -- )
  dup act-opener lean-again if lean-act-names exit then
  ['] act-words-out ['] lean-act-out in-words-or ;
: seq-acts ( doSeq -- items )   \ ({ a; b } has no words)
  dup s" doSeqIndent" kind-is? 0= ?words  0 child-of ;
: item-out ( doSeqItem n -- ) over swap line-for  0 child-of act-out ;
: acts-lines ( items n -- )
  {: items n :} items children# 0 ?do items i child-of n item-out loop ;
: only-act ( items -- ) 0 child-of 0 child-of act-out ;
: acts-below ( doSeq -- )   \ two columns further in than the word before them
  seq-acts indent {: n :}  n 2 + acts-lines  n fresh-line ;
: acts-here ( doSeq -- )
  dup seq-acts dup in-line? if nip only-act else drop acts-below then ;
\ The names that a block brings end with it.
: acts-out ( doSeq -- ) ['] acts-here scoped-out ;
\ An action of several parts stands in one line when all of it is short.
: short? ( stx -- flag ) span-of swap - short-step < ;
: part-out ( doSeq short? -- )
  if acts-out else ['] acts-below scoped-out then ;
: acts-of-arm ( doSeq -- )   \ behind the => , and no new line behind them
  seq-acts dup in-line? if only-act else indent 2 + acts-lines then ;
: closer-named ( bracket -- ) s" end" word-out  bracket-close word-out ;
: program-out ( stx -- )
  ['] program-begun say  1 child-of acts-out  ['] program-ended say ;
term-forms ' program-out has-words do
: inner-act-out ( stx -- )   \ do-block
  ['] inner-begun say  1 child-of acts-out  inner-signs closer-named ;
act-forms ' inner-act-out has-words doNested

\ ---- Actions with a value.
: run-out ( stx -- ) 0 child-of above-out  ['] run say ;
act-forms ' run-out has-words doExpr
: value-in ( null -- ) dup children# if 0 child-of above-out else drop then ;
: return-out ( stx -- ) 1 child-of value-in  ['] returned say ;
act-forms ' return-out has-words doReturn
: plain-act-out ( stx -- ) 0 child-of leaf-out ;
act-forms ' plain-act-out has-words doBreak
act-forms ' plain-act-out has-words doContinue
: value-of-run ( doElem -- stx )   \ e of ← e
  dup s" doExpr" kind-is? 0= ?words  0 child-of ;
: nested-out ( stx -- ) 1 child-of value-of-run operand-out  ['] nested sign-say ;
term-forms ' nested-out has-words nestedAction
: value-returned-out ( stx -- )
  1 child-of dup children# 0= ?words  0 child-of operand-out
  ['] value-returned sign-say ;
term-forms ' value-returned-out has-words termReturn

\ ---- let, let mut, and a variable that is changed.
: with-parts? ( stx -- flag )   \ or a type
  record-reading  dup named-parts? if drop true else ascribed-part? then ;
: aim-out ( stx -- )   \ x, _ , << a b >>, tuple[ a b ], x of[ T ]
  dup s" letId" kind-is? if 0 child-of then
  dup s" hole" kind-is? if stx-text word-out exit then
  dup ident? if variable-out exit then
  dup odd-part? ?words  dup with-parts? 0= ?words  untyped-part ;
: base-word ( mut? -- c-addr u ) if s" do-mut" else s" do-let" then ;
: optional-type-out ( null -- flag )   \ of `: T`
  dup children# 0<> swap type-if-given-out ;
: binding-word-out ( c-addr u arrow? typed? -- )   \ do-let and := : ← or ←:
  {: arrow? typed? :}  word-out  arrow? if s" ←" out+ then
  typed? if s" :" out+ else arrow? 0= if s" :=" out+ then then ;
: bound-to ( pattern type value c-addr u -- )   \ of := ; the word without its sign
  {: p t v a u :}  t optional-type-out  v above-out  a u rot false swap binding-word-out
  p aim-out ;
: no-settings ( letConfig -- ) leaves# ?words ;
: let-act-out ( stx -- )
  dup 2 child-of no-settings  dup 1 child-of children# 0<> base-word 2>r
  3 child-of let-parts 2r> bound-to ;
: let-or-inner-def ( stx -- )   \ let f (x : T) := v is do-def
  dup 3 child-of fact? 0= if let-act-out exit then
  dup 1 child-of leaves# ?words  dup 2 child-of no-settings
  3 child-of ['] inner-def fact-out ;
act-forms ' let-or-inner-def has-words doLet
: fact-act-out ( letDecl c-addr u -- )   \ the word without its sign
  {: a u :}  dup fact? ?words  let-parts {: p t v :}
  t optional-type-out  v above-out  a u rot false swap binding-word-out
  p bound-name-out ;
: have-act-out ( stx -- )
  dup 1 child-of no-settings  2 child-of s" do-have" fact-act-out ;
act-forms ' have-act-out has-words doHave
: inlined-out ( stx -- )   \ do-haveI': and do-letI':
  dup 1 child-of  swap 0 child-of leaf-text
  s" haveI'" lfa-token= if s" do-haveI'" else s" do-letI'" then fact-act-out ;
act-forms ' inlined-out has-words doElemHaveI'_
act-forms ' inlined-out has-words doElemLetI'_
: change-out ( stx -- )
  0 child-of dup 2 child-of children# ?words
  dup 4 child-of above-out  ['] changed-to say  0 child-of aim-out ;
act-forms ' change-out has-words doReassign

\ ---- do-let[ p | s ]: what Lean's tree has behind it are the next lines here.
: rest-lines ( null -- )
  dup children# if 0 child-of seq-acts indent acts-lines else drop then ;
: unfit-out ( p s rest -- )   \ p | s ], and the actions behind it, which know p's names
  {: p s rest :}  p ['] term-out as-pattern  s" |" word-out  s acts-out
  ['] list-closed say  p pattern-known  rest rest-lines ;
: let-unfit-out ( stx -- )
  1 2 ?both-empty  dup 5 child-of above-out  s" do-let[" word-out  dup 3 child-of swap
  dup 7 child-of swap 8 child-of unfit-out ;
act-forms ' let-unfit-out has-words doLetElse
: unfit-result-out ( stx -- )   \ let p ← e | s
  dup 1 child-of children# ?words  3 child-of
  dup 1 child-of children# ?words  dup 3 child-of value-of-run above-out
  s" do-let←[" word-out  dup 0 child-of swap
  4 child-of dup 1 child-of swap 2 child-of unfit-out ;

\ ---- What an action gives: let x ← e, and x ← e. A block has its name behind it.
name-table: compounds
compounds these-names doNested doIf doMatch doTry doFor doUnless
: compound? ( doElem -- flag ) compounds kind-value 0<> ;
: no-other-way ( decl -- )   \ | s of a pattern
  dup children# 4 > if 4 child-of children# ?words else drop then ;
: result-out ( decl c-addr u -- )   \ of doIdDecl, doPatDecl
  {: d a u :}  d no-other-way  d 1 child-of optional-type-out
  d 3 child-of value-of-run above-out  a u rot true swap binding-word-out
  d 0 child-of aim-out ;
: compound-result-out ( decl -- )
  dup no-other-way  dup 1 child-of children# ?words
  dup 3 child-of dup act-forms form-in execute  line-again  ['] result-named say
  0 child-of aim-out ;
: compound-decl? ( decl -- flag ) 3 child-of compound? ;
: other-way? ( decl -- flag )
  dup children# 4 > if 4 child-of children# 0<> else drop false then ;
: variable-result-out ( decl mut? -- )
  over compound-decl? if ?words compound-result-out else base-word result-out then ;
: let-result-out ( stx -- )
  dup 2 child-of no-settings
  dup 3 child-of other-way? if unfit-result-out exit then
  dup 3 child-of swap 1 child-of children# 0<> variable-result-out ;
act-forms ' let-result-out has-words doLetArrow
: change-by-out ( stx -- )
  0 child-of dup compound-decl? over 1 child-of children# or ?words
  s" do-to" result-out ;
act-forms ' change-by-out has-words doReassignArrow

\ ---- if, unless.
: fitting-out ( doIfLet c-addr u -- )   \ e if-let[ p ]
  2>r  dup 2 child-of dup 1 child-of above-out
  s" doIfLetBind" kind-is?  2r> word-out s" -let" out+ if s" ←" out+ then
  s" [" out+  1 child-of dup ['] term-out as-pattern  pattern-known  ['] list-closed say ;
: fit-word ( further? -- c-addr u ) if s" else-if" else s" if" then ;
: choice-word-out ( name? further? -- )
  if if ['] named-further else ['] further then
  else if ['] named-choice else ['] choice then then say ;
: fits? ( cond -- flag ) s" doIfLet" kind-is? ;
: tested-out ( cond further? -- )
  over fits? if fit-word fitting-out exit then
  over s" doIfProp" kind-is? 0= ?words  {: c further? :}  c 1 child-of above-out
  c 0 child-of dup children# 0<> dup further? choice-word-out
  if 0 child-of leading-text new-name-out else drop then ;
\ (The names of a pattern end with its branch, those of a condition with `then`.)
: branch-out ( cond further? body short? -- )
  {: c further? body s? :}  locals#  c further? tested-out  body s? part-out
  c fits? if names-back else drop then ;
: further-out ( group short? -- )   \ else c else-if s
  {: g s? :}  ['] otherwise say  g 1 child-of true g 3 child-of s? branch-out ;
: last-branch ( null short? -- )
  over children# 0= if 2drop exit then
  ['] otherwise say  swap 1 child-of swap part-out ;
: if-act-words ( stx -- )
  dup dup 4 child-of children# over 5 child-of children# or 0= swap short? or {: f s? :}
  f 1 child-of false f 3 child-of s? branch-out
  f 4 child-of dup children# 0 ?do dup i child-of s? further-out loop drop
  f 5 child-of s? last-branch  ['] choice-ended say ;
: if-act-out ( stx -- ) ['] if-act-words scoped-out ;
act-forms ' if-act-out has-words doIf
: unless-out ( stx -- )
  dup 1 child-of above-out  ['] unless-begun say  3 child-of acts-out
  ['] choice-ended say ;
act-forms ' unless-out has-words doUnless

\ ---- Loops.
: list-walked ( doForDecl -- )   \ xs, or xs membership: h
  dup 3 child-of above-out  0 child-of dup children# if
    ['] member-named say  0 child-of leaf-out else drop then ;
: name-noted ( stx -- )   \ of [ x : ] and more
  0 child-of dup children# if 0 child-of leaf-text local+ else drop then ;
: walkers-out ( decls -- )   \ x, or x y ] of for:[
  dup children# 1 = if ['] loop-over say  0 child-of dup name-noted 1 child-of aim-out
  else ['] loops-over say  [: dup name-noted 1 child-of aim-out ;] items-each
    ['] list-closed say then ;
: for-words ( stx -- )
  2 3 ?both-empty  1 child-of dup ['] list-walked items-each  walkers-out ;
: for-act-words ( stx -- )
  dup for-words  5 child-of acts-out  loop-signs closer-named ;
: for-act-out ( stx -- ) ['] for-act-words scoped-out ;
act-forms ' for-act-out has-words doFor
: while-out ( stx -- )
  2 3 ?both-empty  ['] loop-begun say  dup 1 child-of dup s" doIfProp" kind-is? if
    dup 0 child-of leaves# ?words 1 child-of then above-out
  ['] while-begun say  5 child-of acts-out  ['] while-ended say ;
act-forms ' while-out has-words doWhile
: repeat-out ( stx -- )
  1 2 ?both-empty  ['] loop-begun say  3 child-of acts-out  ['] again-ended say ;
act-forms ' repeat-out has-words doRepeat

\ ---- try, match.
: catch-words ( doCatch short? -- )
  over s" doCatch" kind-is? 0= ?words  over 2 child-of children# ?words
  ['] any-catching say  over 1 child-of aim-out  swap 4 child-of swap part-out ;
: catch-out ( doCatch short? -- ) locals# >r catch-words r> names-back ;
: at-last-out ( null short? -- )
  over children# 0= if 2drop exit then
  ['] at-last say  swap 0 child-of 1 child-of swap part-out ;
: try-out ( stx -- )
  dup short? {: t s? :}  ['] try-begun say  t 1 child-of s? part-out
  t 2 child-of dup children# 0 ?do dup i child-of s? catch-out loop drop
  t 3 child-of s? at-last-out  try-signs closer-named ;
act-forms ' try-out has-words doTry
: act-arm ( matchAlt n -- )
  {: a n :}  a n line-for  a 1 child-of patterns-out  ['] arm-assigned say
  n wr wr-indent !  a 3 child-of acts-of-arm ;
: act-arm-out ( matchAlt n -- ) ['] act-arm scoped-out ;
: act-arms-out ( matchAlts n -- )
  {: n :}  0 child-of dup children# 0 ?do dup i child-of n act-arm-out loop drop ;
: match-word-out ( null -- )   \ (dependent := true), or none
  dup leaves# 0= if drop ['] match-acts-begun say exit then
  0 child-of 3 child-of stx-text s" true" compare ?words  ['] match-dependent say ;
: match-act-out ( stx -- )
  dup 2 child-of leaves# ?words  dup 3 child-of leaves# ?words
  dup 4 child-of ['] named-value-out items-each  dup 1 child-of match-word-out
  6 child-of indent tuck 2 + act-arms-out  fresh-line  match-acts-signs closer-named ;
act-forms ' match-act-out has-words doMatch

\ ---- Values: if let p := e then a else b, try s catch e => t, unsafe v.
: if-pattern-out ( stx -- )   \ e if:[ p ]
  dup 4 child-of above-out  s" if:[" word-out
  2 child-of dup ['] term-out as-pattern  pattern-known  ['] list-closed say ;
: if-fitting-words ( stx -- )   \ (the names stand to the end, as the reader has them)
  dup if-pattern-out  dup 6 child-of inner-out  8 child-of inner-out
  ['] if-ended closing-say ;
: if-fitting-out ( stx -- ) ['] if-fitting-words scoped-out ;
term-forms ' if-fitting-out has-words termIfLet
: one-catch ( null -- doCatch )
  dup children# 1 <> ?words  0 child-of
  dup s" doCatch" kind-is? 0= ?words  dup 2 child-of children# ?words ;
: caught-out ( doCatch -- )
  ['] any-catching say  dup 1 child-of aim-out  4 child-of acts-out ;
: tried-out ( stx -- )
  dup 3 child-of leaves# ?words  ['] trying-value say  dup 1 child-of acts-out
  2 child-of one-catch ['] caught-out scoped-out  ['] tried-ended say ;
term-forms ' tried-out has-words termTry
: made-unsafe-out ( stx -- ) 1 child-of operand-out  ['] made-unsafe sign-say ;
term-forms ' made-unsafe-out has-words unsafe
text-close
bridge-close
base !   \ the BASE this file was loaded with
