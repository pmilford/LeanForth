\ Notations of a LeanForth text that are no signs between two values (docs/design/
\ LEANFORTH_TEXT.md, section 4, "Signs"). Untrusted, as read.fs, whose words these are.
\
\ Such a notation is written behind its operands and named by its pattern, _ for each of
\ them: x ‖_‖ is ‖x‖, a b n _≡_[MOD_] is a ≡ b [MOD n]. A sign that follows its one
\ operand needs none: x ⁻¹; nor does one without operands: ∅. Its signs and how it binds
\ are Lean's (`levels-of`), so an _ in a sign is no operand: p ℤ_[_] is ℤ_[p].
\ Where Lean's kind has another name than the word, a row says so:
\ kind-row ( "word" "kind" -- ). It holds where Lean has that kind; elsewhere the word is
\ a notation of the file or of a library by its pattern: K n _⟦_⟧ is Mathlib's K⟦n⟧.
\
\   notation-value ( v1 .. vn c-addr u -- v )   for a token that read.fs does not know
\   kind-of ( c-addr u -- kind-addr kind-u )  the kind that a word is looked for by
\   word-of ( kind-addr kind-u -- c-addr u )  the word for a kind of Lean's; no text: none
\
\ Example (rows.fs has the rows):  s" term_⁻¹" word-of type     \ prints ⁻¹
\
\ State: none after loading, but for rd-levels and rd-signs of read.fs's record during a
\ word.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./binding.fs

text-open
lf-text-private set-current
name-table: kinds
: kind-row ( "word" "kind" -- ) parse-name kinds name-entry parse-name counted, ;
: row-kind ( entry -- c-addr u ) name-entry-data count ;
: here? ( kind-addr kind-u -- flag ) levels-of dup if nip then ;
: kind-by-row ( c-addr u -- kind-addr kind-u )   \ the word itself where it has no row
  2dup kinds name-table-find ?dup if nip nip row-kind then ;
lf-text set-current
: kind-of ( c-addr u -- kind-addr kind-u )
  2dup kind-by-row 2dup here? if 2nip else 2drop then ;
lf-text-private set-current
:noname ( c-addr u -- flag )
  2dup token-now? if kind-of here? else 2drop false then ;
is sign-name?
: free-name? ( c-addr u -- flag )   \ neither bound here nor known to take values
  2dup variable? if 2drop false exit then  takes-of takes-unknown = ;
: ends-in-hole? ( c-addr u -- flag )
  2dup name? if s" _" text-ends? else 2drop false then ;
:noname ( c-addr u -- flag )
  2dup ends-in-hole? 0= if 2drop false exit then
  2dup free-name? if kind-of here? else 2drop false then ;
is holed-sign?
\ A name that is a sign now: a notation of the file made it one, and is still open.
: own-sign? ( c-addr u -- flag )
  2dup noted-sign? if sign-name? else 2drop false then ;
:noname ( c-addr u -- flag )
  2dup kinds name-table-find if 2drop true else own-sign? then ; is row-word?

\ ---- The word for a kind.
: of-kind? ( entry kind-addr kind-u -- flag ) rot row-kind compare 0= ;
: row-of ( kind-addr kind-u -- entry | 0 )
  kinds @ begin dup while
    dup 2over of-kind? if nip nip exit then @ repeat nip nip ;
\ _⁻¹ is written ⁻¹.
: shortest ( c-addr u -- c-addr' u' )
  2dup s" _" string-prefix? 0= if exit then
  2dup 1 /string s" _" search nip nip 0= if 1 /string then ;
lf-text set-current
: word-of ( kind-addr kind-u -- c-addr u )
  2dup row-of ?dup if nip nip name-entry-name exit then
  2dup s" term" string-prefix? if 4 /string shortest else + 0 then ;
lf-text-private set-current

\ ---- The value: the signs with the operands between them, from the last on. Their
\ pattern is rd-signs: a hole for each operand.
: levels# ( -- n ) rd rd-levels slab-count ;
: level-at ( k -- level ) rd rd-levels slab-at @ ;
\ What follows the operand k: a sign, or for the first one the notation as a whole. (That
\ one must bind as tightly as the whole: f x ^[n] is f (x ^[n]), whatever its row says; no
\ value binds tighter than a name, though a notation can say 9000.)
\ ( n ) ! has no blank either: behind one, ! begins an argument, !x.
: factorial-tight ( p v -- p v )
  dup ['] last-part outermost piece-text s" )" lfa-token= 0= if exit then
  over first-part ?dup 0= if exit then
  dup piece-text s" !" lfa-token= if glued then drop ;
: operand-in ( v p level k first? -- p' )
  {: v p level k first? :}
  p  v k level-at first? if level max level-max min level else nothing then placed
  factorial-tight +part ;
\ No blank goes before the sign that ends the pattern: in ‖ x ‖ the second one would begin
\ an argument of x. more?: something stands before it. (But n ! has one: n! is a name.)
: ends-name? ( c-addr u -- flag )
  dup if lean-char drop tactic-char? else nip then ;
\ (And f .. with a blank is f with its arguments left out: ∫ x in a..b, f x.)
: untight ( c-addr u -- c-addr' u' flag )   \ true: no blank may stand before it
  2dup s" .." lfa-token= if true exit then
  over c@ tight = dup if >r 1 /string r> then ;
\ | of |x|: no blank stands behind it either, before what p begins with.
: tight-behind ( p c-addr u -- p c-addr u' )
  dup 0= if exit then  2dup + 1- c@ tight <> if exit then
  1-  2 pick first-part ?dup if leftmost glued drop then ;
: sign-token ( c-addr u -- p ) kept-copy here-place token-kept as-notation as-variable? ;
: sign-in ( p c-addr u more? -- p' )
  {: more? :}  untight {: joined? :}  tight-behind
  2dup ends-name? 0= {: apart? :}
  sign-token  over first-part 0= more? and apart? and joined? or
  if glued then +part ;
: ends-in-operand? ( c-addr u -- flag ) dup if + 1- c@ mark? else nip then ;
: after-last-mark ( c-addr u -- c-addr' u' )
  dup begin dup while 2 pick over + 1- c@ mark? 0= while 1- repeat then /string ;
\ The pattern's last sign put into p; what is left of the pattern has the length u'.
: sign-part ( p k c-addr u -- p' u' )
  {: k a u :}  a u after-last-mark  u over - >r  r@ k or 0<> sign-in  r> ;
\ Its last part, a sign or the operand k, whichever it is.
: part-in ( v1 .. vk p level k c-addr u -- v1 .. p' level k' c-addr u' )
  {: level k a u :}
  a u ends-in-operand? if  level k 1- u 1 = operand-in  level k 1- a u 1- exit then
  k a u sign-part >r level k a r> ;
: last-open ( p v -- p )   \ the pattern ends with its last operand
  piece-end levels# 1- level-at min open-to ;
: put-together ( v1 .. vn level c-addr u -- p )
  {: level a u :}  level closed whole  a u ends-in-operand? if over last-open then
  level levels# a u begin dup while part-in repeat 2drop 2drop  operands-marked ;
:noname ( v1 .. vn c-addr u -- v )
  ?open  2dup kind-of levels-of 0= if refuse-sign then
  {: level :} 2drop  binds? if ?closing in-lean-order else levels# ?values then
  level rd rd-signs slab-data put-together ; is notation-value
text-close
base !   \ the BASE this file was loaded with
