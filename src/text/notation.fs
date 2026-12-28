\ Notations of a LeanForth text that are no signs between two values (docs/design/
\ LEANFORTH_TEXT.md, section 4, "Signs"). Untrusted, as read.fs, whose words these are.
\
\ Such a notation is written behind its operands and named by its pattern, _ for each of
\ them: x ‖_‖ is ‖x‖, a b n _≡_[MOD_] is a ≡ b [MOD n]. A sign that follows its one
\ operand needs none: x ⁻¹; nor does one without operands: ∅. How it binds: `levels-of`.
\ Where Lean's kind has another name than the pattern, or where another word is used here,
\ a row says so: pattern-row ( "word" "pattern" "kind" -- ).
\
\   notation-value ( v1 .. vn c-addr u -- v )   for a token that read.fs does not know
\   pattern-of ( c-addr u -- pattern-addr pattern-u kind-addr kind-u )  of a word
\   word-of ( kind-addr kind-u -- c-addr u )  the word for a kind of Lean's; no text: none
\
\ Example (rows.fs has the rows):  s" term_⁻¹" word-of type     \ prints ⁻¹
\
\ State: none after loading, but for rd-levels of read.fs's record during a word.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./read.fs

text-open
lf-text-private set-current
name-table: patterns
: pattern-row ( "word" "pattern" "kind" -- )
  parse-name patterns name-entry parse-name counted, parse-name counted, ;
: row-pattern ( entry -- c-addr u ) name-entry-data count ;
: row-kind ( entry -- c-addr u ) name-entry-data counted-next count ;
lf-text set-current
: pattern-of ( c-addr u -- pattern-addr pattern-u kind-addr kind-u )
  2dup patterns name-table-find dup if nip nip dup row-pattern rot row-kind
  else drop 2dup then ;
:noname ( c-addr u -- flag ) patterns name-table-find 0<> ; is row-word?
lf-text-private set-current

\ ---- The word for a kind.
: of-kind? ( entry kind-addr kind-u -- flag ) rot row-kind compare 0= ;
: row-of ( kind-addr kind-u -- entry | 0 )
  patterns @ begin dup while
    dup 2over of-kind? if nip nip exit then @ repeat nip nip ;
: operand-char? ( char -- flag ) [char] _ = ;
: operands# ( c-addr u -- n ) 0 -rot over + swap ?do i c@ operand-char? if 1+ then loop ;
\ _⁻¹ is written ⁻¹.
: shortest ( c-addr u -- c-addr' u' )
  2dup operands# 1 = if 2dup s" _" string-prefix? if 1 /string then then ;
lf-text set-current
: word-of ( kind-addr kind-u -- c-addr u )
  2dup row-of ?dup if nip nip name-entry-name exit then
  2dup s" term" string-prefix? if 4 /string shortest else + 0 then ;
lf-text-private set-current

\ ---- The value: the pattern's signs with the operands between them, from the last on.
: levels# ( -- n ) rd rd-levels slab-count ;
: level-at ( k -- level ) rd rd-levels slab-at @ ;
\ What follows the operand k: a sign, or for the first one the notation as a whole. (That
\ one must bind as tightly as the whole: f x ^[n] is f (x ^[n]), whatever its row says.)
: operand-in ( v p level k first? -- p' )
  {: v p level k first? :}
  p  v k level-at first? if level max level else nothing then placed +part ;
\ No blank goes before the sign that ends the pattern: in ‖ x ‖ the second one would begin
\ an argument of x. more?: something stands before it.
: sign-in ( p c-addr u more? -- p' )
  >r stands-for  over first-part 0= r> and if glued then +part ;
: ends-in-operand? ( c-addr u -- flag ) + 1- c@ operand-char? ;
\ The pattern's last sign put into p; what is left of the pattern has the length u'.
: sign-part ( p k c-addr u -- p' u' )
  {: k a u :}  a u [char] _ after-last-char  u over - >r  r@ k or 0<> sign-in  r> ;
\ Its last part, a sign or the operand k, whichever it is.
: part-in ( v1 .. vk p level k c-addr u -- v1 .. p' level k' c-addr u' )
  {: level k a u :}
  a u ends-in-operand? if  level k 1- u 1 = operand-in  level k 1- a u 1- exit then
  k a u sign-part >r level k a r> ;
: last-open ( p v -- p )   \ the pattern ends with its last operand
  piece-end levels# 1- level-at min open-to ;
: put-together ( v1 .. vn level c-addr u -- p )
  {: level a u :}  level closed whole  a u ends-in-operand? if over last-open then
  level levels# a u begin dup while part-in repeat 2drop
  if 0 true operand-in else drop then ;   \ (an operand that no place stands for)
\ As many operands as places; or one that no place stands for: x ⁻¹.
: fits? ( c-addr u -- flag ) operands# levels# over = swap 0= levels# 1 = and or ;
:noname ( v1 .. vn c-addr u -- v )
  ?open  2dup pattern-of levels-of 0= if 2drop refuse-sign then
  {: a u pattern p# level :}
  pattern p# fits? 0= if a u refuse-sign then
  levels# ?values  level pattern p# put-together ; is notation-value
text-close
base !   \ the BASE this file was loaded with
