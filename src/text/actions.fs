\ The actions of a program in a LeanForth text: Lean's `do` blocks
\ (docs/design/LEANFORTH_PROGRAMS.md, sections 3.1, 3.2 and 6; docs/user/LF_PROGRAMS.md).
\ Untrusted, as read.fs, whose words these are.
\
\ do[ opens a block of actions, which ]do closes to a value. An action that takes a value
\ ends with a word do-NAME; one that holds actions begins with Lean's word and has a
\ closer of its own: then, end for, end try, end match, end do-block. Each action begins a
\ line, and so do the parts of one behind its first, `else`, `catch` and `finally`: Lean
\ tells by the column which `if` an `else` belongs to.
\
\   program-begun program-ended ( -- | v )   do[ and ]do
\   run  returned ( v -- )                   do-run do-return, the last also without v
\   valued-binding typed-binding ( v | T v  c-addr u "x" -- )   do-let:= x, do-let: x
\   valued-result typed-result ( the same )  do-let← x, do-let←: x
\   choice otherwise further choice-ended ( c -- | -- )   if else else-if then
\   loop-over ( xs "x" -- )                  for: x ... end for
\   result-named ( "x" -- )                  do-result← x, behind a closed block
\   nested ( e -- v )                        ←_ , run where it stands
\
\ Example (rows of this file):
\   s" def f := do[ g do-let← x  x do-return ]do end f" 0 command-read drop
\   command-text type        \ prints def f := do, and let x ← g and return x below it
\
\ State: rd-opened of read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./arms.fs

text-open
lf-text-private set-current
\ The word that closes each stands behind `end` where it is not a word of its own.
bracket: program-signs do[ ]do
bracket: inner-signs do-block do-block
bracket: choice-signs if then
bracket: otherwise-signs else then
bracket: unless-signs unless then
bracket: loop-signs for: for
bracket: begin-signs begin again
bracket: while-signs while repeat
bracket: try-signs try try
bracket: catch-signs catch: try
bracket: finally-signs finally try
bracket: unfit-signs | ]              \ what is done when a pattern does not fit

\ ---- Blocks. Of an action in several parts, op-first is its first line.
\ (`begin` and the like are names in Lean, which the text writes behind a tick.)
: name-of-word+ ( -- )
  the-token 2dup one-name? >r 2dup token-now? 0= r> and
  if s" ; the name is ' " why+ why+ else 2drop then ;
: ?acts ( -- )
  ?open acts-open? if exit then
  s" an action stands in a block: do[ ... ]do" why+  name-of-word+  s" " refuse-open ;
: ?bare-act ( -- ) ?acts ?no-values ;
: ?one-act-value ( | v -- | v ) ?acts s" an action takes one value" 1 ?at-most ;
: ?act-value ( | v -- v ) ?one-act-value 1 ?values ;
: acts-opened ( head names style -- ) block-opened newest op-acts on ;
: part-of ( head names style first -- ) >r acts-opened r> newest op-first ! ;
: compound-begun ( head names style -- ) acts-opened  newest op-head @ newest op-first ! ;
: ?some-acts ( -- )
  last-step 0= s" an action is missing before this word" ?refuse ;
: part-done ( -- first )
  ?no-values ?some-acts  newest op-first @ >r  steps-done line+  r> ;
\ (Then a word can still name what the whole of it gives.)
: compound-done ( -- ) part-done last-step newest op-compound 2! ;
: closes-own ( bracket -- ) ?open ?its-own compound-done ;
: ?closing-word ( "word" -- )   \ for of `end for`
  next-token newest-style bracket-close {: a u :}  a u lfa-token= if exit then
  s" this must be '" why+ a u why+ s" ', the block that is open" refuse ;
: named-end ( "word" -- ) ?closing-word compound-done ;
' named-end at-end inner-signs closes
' named-end at-end loop-signs closes
' named-end at-end try-signs closes
' named-end at-end catch-signs closes
' named-end at-end finally-signs closes

: program-begun ( -- )   \ do[
  ?open level-arg 0 whole s" do" +sign 0 program-signs acts-opened ;
: program-ended ( -- v )   \ ]do
  ?open program-signs ?its-own ?no-values ?some-acts steps-done ;
: inner-begun ( -- )   \ do-block
  ?bare-act s" do" stands-for wrapped 0 inner-signs compound-begun ;

\ T v before the word that gives v a name.
: ?typed-act-value ( | T v -- T v )
  ?acts  s" a type and a value stand before this word" 2 ?at-most 2 ?values ;

\ ---- Actions with a value. A value that Lean would read as an action of its own, a do or
\ an if behind ← or alone in its line, stands in parentheses; a Lean text goes by its
\ first word. (What else of it Lean reads as an action has another sort in the shape.)
name-table: act-words
act-words these-names do if let let_expr have match match_expr for unless return try
act-words these-names while repeat dbg_trace assert! debug_assert! break continue
: in-act ( v -- p )
  dup leftmost piece-text lfa-trim  over swap name-size  act-words name-table-find
  if parenthesized else alone then ;
: run ( v -- ) ?act-value in-act step+ ;   \ do-run
: lean-act ( p -- )   \ do-lean[ ... ]lean
  >r ?bare-act r>  dup as-step  dup wrapped step+  piece-text lean-names-bound ;
: plain-act ( -- ) ?bare-act the-token stands-for step+ ;   \ break, continue
\ Lean's return wants its value in its own line, a Lean text too.
: beside ( v -- v ) dup leftmost piece piece-inline on ;
: returned ( | v -- )   \ do-return
  ?one-act-value s" return" stands-for wrapped
  values 1 > if swap beside +alone then step+ ;
: nested ( e -- v )   \ ←_
  ?open 1 ?values  10 0 whole s" ←" +sign swap in-act part+ ;
: value-returned ( e -- v )   \ return_
  ?open 1 ?values  s" return" open-headed swap beside +alone ;
: action-named ( c-addr u -- )   \ do-NAME, an action of a library that is one word
  2>r ?bare-act 2r>
  2dup tactic-name? 0= s" no name of an action stands behind do-" ?refuse
  here-place token with-under step+ ;
:noname ( i*v c-addr u -- j*v true | c-addr u false )
  2dup s" do-" string-prefix? if 3 /string action-named true else tactic-token then ;
is step-token

\ ---- let, let mut, and a variable that is changed.
: let-begins ( c-addr u -- p )   \ mut stands for let mut
  2dup s" mut" lfa-token= if 2drop s" let" stands-for wrapped s" mut" +sign exit then
  stands-for wrapped ;
\ (_ is Lean's _ here; have: _ has no name in Lean.)
: aim ( "x" -- p )
  next-token 2dup anonymous? if 2drop here-token else name-or-pattern then ;
: target ( p "x" -- p )   \ behind an arrow or for: with its type, x of[ T ]
  aim  s" of[" ahead? if typed-pattern then part+ ;
\ (Lean reads let (x : T) := v as a function of x, without a name.)
: untyped-target ( p "x" -- p )
  aim part+  s" of[" ahead?
  s" the type of x stands before its value: T v do-let: x" ?refuse ;
: arrow+value ( p v -- p ) >r s" ←" +sign r> in-act part+ ;
: let-of-value ( | v c-addr u -- v p ) 2>r ?act-value 2r> let-begins ;
: valued-binding ( v c-addr u "x" -- )   \ do-let:= do-mut:=
  let-of-value untyped-target swap is-value step+ ;
: valued-result ( v c-addr u "x" -- )   \ do-let← do-mut←
  let-of-value target swap arrow+value step+ ;
: typed-target ( T v c-addr u "x" -- v p )
  2>r ?typed-act-value 2r> let-begins untyped-target rot typed ;
: typed-binding ( T v c-addr u "x" -- ) typed-target swap is-value step+ ;
: typed-result ( T v c-addr u "x" -- ) typed-target swap arrow+value step+ ;
\ x do-to:= changes the x that is there: the name is that variable's, and what stands behind
\ it is asked about as the variable of do-mut:= (recorded.fs), which Lean says too.
: local-from ( k -- from ) local-at 2@ drop text-offset ;
: home-set ( from k -- )   \ name k's variable was given at from
  local-from binding-at ?dup if binding-home ! else drop then ;
: same-variable ( j k -- )   \ name k is the variable of name j
  over local-from over home-set  swap local-at swap local-at 2 cells move ;
: changes-since ( n -- )   \ the names since there were n
  locals# over ?do  i local-text 2 pick named-below if i same-variable then  loop drop ;
: changed-target ( p "x" -- p ) locals# swap untyped-target swap changes-since ;
: changed-to ( v "x" -- )   \ do-to:=
  ?act-value level-max closed whole changed-target swap is-value step+ ;
: changed-by ( v "x" -- )   \ do-to←
  ?act-value level-max closed whole changed-target swap arrow+value step+ ;
: had ( v c-addr u "h" -- )   \ do-have:=
  2>r ?act-value 2r> let-named valued+ ;
: had-of-type ( T v c-addr u "h" -- )   \ do-have:
  2>r ?typed-act-value 2r> let-named rot typed valued+ ;
: inner-def ( "name" -- ) ?acts s" let" headed-fact ;   \ do-def f x T := v end f

\ do-result← x: the line where the block before it begins gets let x ← in front.
: last-compound ( -- first | 0 )
  newest op-compound 2@ last-step = if else drop 0 then ;
: result-named ( "x" -- )
  ?bare-act  last-compound dup 0=
  s" a block that has just been closed stands before this word" ?refuse
  s" let" let-begins target s" ←" +sign +part drop  0 0 newest op-compound 2! ;

\ ---- Patterns written as values: if-let[ x some ], do-let[ x some | s ].
bracket: fit-signs let[ ]
bracket: fit-or-signs let[ |
bracket: fits-signs matches[ ]
: pattern-open? ( -- flag )
  fit-signs newest-is? fit-or-signs newest-is? or fits-signs newest-is? or ;
: fit-ends? ( c-addr u -- flag )
  pattern-open? 0= if 2drop false exit then
  2dup s" |" lfa-token= if 2drop fit-signs newest-is? 0= exit then
  s" ]" lfa-token= fit-or-signs newest-is? 0= and ;
: pattern-read ( bracket "pattern end" -- p )
  [: ['] fit-ends? s" one pattern stands here" value-read ;]
  true rd rd-patterned cell-with ;
: fitted ( e p c-addr u bracket "pattern end" -- p' pattern )   \ p let PATTERN := e
  >r 2swap s" let" +sign r> pattern-read dup {: pattern :} part+
  2swap stands-for part+ swap in-act part+  pattern ;
\ e matches[ p | q ], whether e has one of these forms. (Nothing can name a part of it.)
: matching ( e "patterns ]" -- v )
  ?open 1 ?values  50 51 whole swap 51 50 placed part+  s" matches" +sign  0 closed whole
  begin fits-signs pattern-read 51 nothing placed part+
    the-token s" |" lfa-token= while s" |" +sign repeat  part+ ;

\ if-let[ and do-let[ have := , if-let←[ and do-let←[ have ← .
: unfit-begun ( e c-addr u "pattern |" -- )   \ do-let[ p | s ]
  2>r ?act-value level-max closed whole 2r> fit-or-signs fitted {: pattern :}
  s" |" +sign 0 unfit-signs compound-begun  pattern newest op-word ! ;
: unfit-ended ( -- )   \ s does not know the names of p, and what stands behind it does
  newest op-word @ {: pattern :}  part-done drop  pattern pattern-bound ;
' unfit-ended at-square unfit-signs closes

\ ---- if, else, else-if, unless.
: then-opened ( p names -- ) swap s" then" +sign swap choice-signs compound-begun ;
: if-head ( -- p ) s" if" stands-for wrapped ;
: choice ( c -- )   \ if
  ?act-value if-head swap +alone 0 then-opened ;
: named-condition ( c p "h" -- p' ) named s" :" +sign swap +alone ;
: named-choice ( c "h" -- )   \ do-if:
  ?act-value locals# swap if-head named-condition
  locals# rot - dup >r then-opened  r> newest op-names ! ;
: fitting-choice ( e c-addr u "pattern ]" -- )   \ if-let[
  2>r ?act-value if-head 2r> fit-signs fitted
  locals# swap pattern-bound  locals# swap - then-opened ;
: names-kept ( -- n )   \ those of the conditions; the branch's own end with it
  newest op-names @  dup names-stay ;
: otherwise ( -- )   \ else
  ?open choice-signs ?its-own  names-kept >r  part-done
  s" else" stands-for wrapped  swap r> swap otherwise-signs swap part-of
  locals# newest op-locals @ - newest op-names ! ;
: ?further ( | c -- c )   \ else-if goes on where else began
  ?act-value  otherwise-signs newest-is? last-step 0= and 0=
  s" 'else' and one condition stand before this word" ?refuse ;
: further-head ( -- p ) s" else" stands-for wrapped s" if" +sign ;
: goes-on ( p -- )
  s" then" +sign newest op-head !  choice-signs newest op-style ! ;
: further ( c -- ) ?further further-head swap +alone goes-on ;   \ else-if
: named-further ( c "h" -- )   \ else-if:
  ?further  locals# swap further-head named-condition goes-on
  locals# swap - newest op-names +! ;
: fitting-further ( e c-addr u "pattern ]" -- )   \ else-if-let[
  2>r ?further further-head 2r> fit-signs fitted  pattern-bound goes-on ;
: unless-begun ( c -- )
  ?act-value s" unless" stands-for wrapped swap +alone s" do" +sign
  0 unless-signs compound-begun ;
: then-word? ( -- flag )
  newest-style dup if bracket-close s" then" lfa-token= then ;
: choice-ended ( -- ) ?open then-word? ?closes compound-done ;   \ then

\ ---- Loops.
: member-named ( xs "h" -- xs )   \ membership: h  is h : xs until for: takes it
  ?open 1 ?values  level-max closed whole a-name s" :" +sign swap +alone
  dup piece piece-member on ;
: copied ( p -- p' ) dup piece-text rot piece-place token ;
: member+ ( p xs -- p xs' )   \ h : of for h : x in xs
  dup piece piece-member @ 0= if exit then
  dup first-part dup piece-text local+
  copied rot swap part+ s" :" +sign  swap last-part ;
: walked ( p xs "x" -- p ) member+ >r target s" in" +sign r> +alone ;
: loop-opened ( p before -- )
  >r s" do" +sign locals# r> - loop-signs compound-begun ;
: loop-over ( xs "x" -- )   \ for:
  ?act-value locals# swap s" for" stands-for wrapped swap walked swap loop-opened ;
: loops-over ( xs1 .. xsn "x1 .. xn ]" -- )   \ for:[ x y ], side by side
  ?acts 1 ?values  values locals# {: n before :}  s" for" stands-for wrapped
  n 0 ?do i if comma part+ then  n i - pick walked loop
  next-token list-end? 0= s" one name stands here for each list" ?refuse
  {: p :}  n ndrop  p before loop-opened ;
: loop-begun ( -- )   \ begin
  ?bare-act level-max closed whole 0 begin-signs compound-begun ;
: while-begun ( c -- )   \ begin c while
  ?act-value  begin-signs newest-is? last-step 0= and 0=
  s" a condition alone stands between 'begin' and this word" ?refuse
  newest op-head @ s" while" +sign swap +alone s" do" +sign drop
  while-signs newest op-style ! ;
: while-ended ( -- ) while-signs closes-own ;   \ repeat
: again-ended ( -- )   \ again
  ?open begin-signs ?its-own  newest op-head @ s" repeat" +sign drop compound-done ;

\ ---- try s catch: e t finally u end try
: catch-line ( "e" -- p ) s" catch" stands-for wrapped target s" =>" +sign ;
: names-since ( n -- n' ) locals# swap - ;
: try-begun ( -- ) ?bare-act s" try" stands-for wrapped 0 try-signs compound-begun ;
: trying? ( -- flag ) try-signs newest-is? catch-signs newest-is? or ;
: catching ( "e" -- )   \ catch:
  ?open trying? ?closes  part-done >r  locals# catch-line swap names-since catch-signs
  r> part-of ;
: at-last ( -- )   \ finally
  ?open trying? ?closes  part-done >r
  s" finally" stands-for wrapped 0 finally-signs r> part-of ;

\ ---- match x with | p => s end match
: match-acts-opened ( p -- ) 0 match-acts-signs compound-begun  newest op-only on ;
: match-acts-begun ( v1 .. vn -- ) ?acts match-head match-acts-opened ;   \ match-with
: match-dependent ( v1 .. vn -- )   \ Lean's setting for a type that depends on x
  ?acts discriminants  s" match" stands-for wrapped s" (" +sign s" dependent" +sign
  s" :=" +sign s" true" +sign s" )" +sign  swap matched-with match-acts-opened ;
: match-acts-ended ( "word" -- )
  match-acts-signs among? ?closes  ?no-values ?alternative-done named-end ;
' match-acts-ended at-end case-signs closes
' match-acts-ended at-end match-acts-signs closes

\ ---- The spellings.
' program-begun spelled do[        ' program-ended spelled ]do
' inner-begun spelled do-block
' run spelled do-run               ' returned spelled do-return
' nested spelled ←_                ' nested spelled <-_
' value-returned spelled return_
' plain-act spelled break          ' plain-act spelled continue
step-row valued-binding let do-let:=
step-row typed-binding let do-let:
step-row valued-result let do-let←
step-row valued-result let do-let<-
step-row typed-result let do-let←:
step-row typed-result let do-let<-:
step-row valued-binding mut do-mut:=
step-row typed-binding mut do-mut:
step-row valued-result mut do-mut←
step-row valued-result mut do-mut<-
step-row typed-result mut do-mut←:
step-row typed-result mut do-mut<-:
' changed-to spelled do-to:=
' changed-by spelled do-to←        ' changed-by spelled do-to<-
' result-named spelled do-result←  ' result-named spelled do-result<-
step-row had have do-have:=
step-row had-of-type have do-have:
step-row had-of-type haveI' do-haveI':
step-row had haveI' do-haveI':=
step-row had-of-type letI' do-letI':
step-row had letI' do-letI':=
' inner-def spelled do-def
step-row unfit-begun := do-let[
step-row unfit-begun ← do-let←[
step-row unfit-begun ← do-let<-[
' matching spelled matches[
' choice spelled if                ' named-choice spelled do-if:
step-row fitting-choice := if-let[
step-row fitting-choice ← if-let←[
step-row fitting-choice ← if-let<-[
' otherwise spelled else
' further spelled else-if          ' named-further spelled else-if:
step-row fitting-further := else-if-let[
step-row fitting-further ← else-if-let←[
step-row fitting-further ← else-if-let<-[
' unless-begun spelled unless      ' choice-ended spelled then
' loop-over spelled for:           ' loops-over spelled for:[
' member-named spelled membership:
' loop-begun spelled begin             ' again-ended spelled again
' while-begun spelled while        ' while-ended spelled repeat
' try-begun spelled try
' at-last spelled finally
' match-acts-begun spelled match-with
' match-dependent spelled match-dependent
text-close
base !   \ the BASE this file was loaded with
