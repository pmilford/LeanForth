\ Terms of a LeanForth text that name something for the text behind them: if:, let:,
\ have:, and show (docs/user/LF_TEXT.md, "Names inside a term"). Untrusted, as read.fs,
\ whose words these are.
\
\   if-begun ( p "h" -- )   p if: h  a b  then-else is if h : p then a else b
\   if-ended ( a b -- v )
\   let-begun valued-let-begun ( T e | e  c-addr u "x" -- )   T e let: x  body  in, and
\       e let:= x  body  in; c-addr u is Lean's word, let or have
\   let-ended ( body -- v )   the word in
\   inferred ( T -- v )   inferInstanceAs <| T
\   taken-in ( e -- v )   $(e)
\   shown ( e T -- v )   show T from e; and show T by ..., where e is steps
\
\ Example (rows.fs has the spellings):
\   s" def f := 1 let:= x x x + in end f" 0 command-read drop command-text type
\                              \ prints def f := let x := 1 ; x + x
\
\ State: rd-opened of read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./steps.fs

text-open
lf-text-private set-current
bracket: if-signs if: then-else
bracket: let-signs let: in

\ head is what stands before the open part; the names above before are known in it.
: part-opened ( head before style -- )
  locals# rot - swap {: head names style :}
  0 names 0 style opened+  head newest op-head ! ;
: open-headed ( c-addr u -- p ) stands-for level-lead 0 whole swap part+ ;
: +sign ( p c-addr u -- p ) stands-for part+ ;
: +alone ( p v -- p ) alone part+ ;

: if-begun ( p "h" -- )   \ if:
  ?type  locals# {: before :}  s" if" open-headed  named s" :" +sign  swap +alone
  before if-signs part-opened ;
\ Where the second value of if:[ begins only then-else can tell. A name of the pattern is
\ in that value the one that it is outside, as for Lean.
: same-local? ( c-addr k -- c-addr flag ) rd rd-locals slab-at 2@ drop over = ;
: of-this-word? ( c-addr -- flag )   \ a name that the word still open gives
  locals# ['] same-local? find-last-index if newest op-locals @ >= else false then ;
: named-outside ( p -- false )
  dup piece piece-local @ of-this-word?
  if dup piece-text newest op-locals @ variable-below over piece piece-local ! then
  drop false ;
: ?names-outside ( b -- b )
  newest op-fitting @ if dup ['] named-outside anywhere? drop then ;
: if-ended ( a b -- v )   \ then-else
  ?open if-signs ?its-own  s" two values stand before this word" 2 ?at-most 2 ?values
  ?names-outside
  {: a b :}  newest op-head @ newest-forgotten
  s" then" +sign a +alone s" else" +sign b +alone ;

\ let x : T := e ; body. The name can be a pair, 1 let:= << a b >>, or _ for none.
\ Behind steps a ; would begin another step (show and have are steps too): a new line,
\ which Lean takes when it begins no further left than the have. (One in the other: the
\ lines of both begin in one column.)
: on-lines ( body head -- p )
  level-lead 0 whole dup lines-on  swap as-line part+
  over lines? if over lines-off else swap as-line swap then  swap part+ ;
: ends-in-steps? ( p -- flag )
  begin dup while dup lines? if drop true exit then last-part repeat drop false ;
: ?semicolon ( p e -- p ) ends-in-steps? if else s" ;" +sign then ;
: let-begun ( T e c-addr u "x" -- )
  {: a u :}  ?open 2 ?values
  locals# {: T e before :}  a u open-headed name-pair-or-none T typed e is-value
  e ?semicolon  before let-signs part-opened ;
: valued-let-begun ( e c-addr u "x" -- )
  {: a u :}  ?type  locals# {: e before :}  a u open-headed name-pair-or-none e is-value
  e ?semicolon  before let-signs part-opened ;
: let-ended ( body -- v )   \ in
  ?open let-signs ?its-own  s" one value stands before this word" 1 ?at-most 1 ?values
  alone newest op-head @ newest-forgotten
  dup last-part ends-in-steps? if on-lines else swap part+ then ;

: shown ( e T -- v )   \ show
  ?open 2 ?values {: e T :}  s" show" open-headed T +alone  e from+ ;

: inferred ( T -- v )   \ inferInstanceAs
  ?open 1 ?values  s" inferInstanceAs" open-headed s" <|" +sign  swap +alone ;

: taken-in ( e -- v )   \ $(e), a proof that congr( ) takes in: one sign in Lean
  ?open 1 ?values  level-max closed whole  s" $(" +sign  swap +alone  s" )" +sign ;

: dsimped ( e -- v )   \ dsimp% e
  ?open 1 ?values  s" dsimp%" open-headed  swap +alone ;

\ e |>.f and e |>.f[ a b ]: Lean's own, whose left side is all that stands before it.
\ Its level is Lean's minPrec, that of <| too: h <| a |>.f takes no parentheses.
bracket: pipe-signs |>. ]
10 constant level-pipe
: pipe-head ( e c-addr u -- p )   \ the text behind |>.
  rot 0 level-pipe placed  level-pipe closed whole swap part+  s" |>." +sign  -rot
  here-place token glued part+ ;
: pipe ( e c-addr u -- | v )
  {: a u :}  ?type  a u 3 /string  2dup s" [" text-ends? 0= if pipe-head exit then
  1- pipe-head pipe-signs list-open ;
: piped ( v1 .. vn p n -- p' )   \ its arguments, the last of them on top
  0 ?do swap i if argument-before else argument then +part loop ;
: pipe-ended ( v1 .. vn -- v )   \ ]
  values 0= s" an argument is missing before this word" ?refuse
  level-pipe closed whole values 1- piped
  newest op-head @ newest-forgotten swap part+ ;
' pipe-ended at-square pipe-signs closes
: pipe-token ( i*v c-addr u -- j*v true | c-addr u false )
  2dup s" |>." string-prefix? if pipe true else false then ;
text-close
base !   \ the BASE this file was loaded with
