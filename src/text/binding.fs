\ Notations of a LeanForth text that bind a variable: ⨆ i, f i and ∫ x in s, f x ∂μ (docs/
\ design/LEANFORTH_TEXT.md, section 3; docs/user/LF_TEXT.md). Untrusted, as read.fs.
\
\ The word is Lean's sign without the variable, the comma and what stands behind it, and
\ with _ for each other operand: ⨆, ∀ᶠin_, ∫in_∂_. As ∀ it closes the newest variable that
\ is open, around the one value behind it; the other operands stand before the variable:
\   s μ  var: x  x f  ∫in_∂_      is Lean's ∫ x in s, f x ∂μ
\
\ The words here ask rd-signs and rd-levels of read.fs's record, as `levels-of` leaves
\ them: Lean's signs in a row, the byte hole for each operand, the byte slot for the
\ variable. The body is the last operand behind a comma.
\
\   binds? ( -- flag )             whether that notation binds a variable
\   binding-word ( -- c-addr u )   its word, valid until the next notation is asked for
\   body-place ( -- k )            which of its operands and variables is the body, from 0
\   in-place ( v1 .. vn body -- .. )   for a word that closes: all of them
\       in Lean's order, the variable among them
\
\ Example (tests/text/binding.fs):
\   levels-none s" ⨆" sign+ slot+ s" ," sign+ 60 level+  binding-word type   \ prints ⨆
\
\ State: rd-signs, rd-levels and rd-word of read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./open.fs

text-open
lf-text-private set-current
: signs ( -- c-addr u ) rd rd-signs slab-data ;
: marks ( c-addr u -- n ) 0 -rot bounds ?do i c@ mark? if 1+ then loop ;
\ Whether the byte at that place is a hole behind a comma.
: body-at? ( i -- flag )
  dup 0= if exit then
  signs drop + dup c@ hole = swap 1- c@ [char] , = and ;
: body-at ( -- i | -1 )
  signs nip begin 1- dup 0< 0= while dup body-at? if exit then repeat ;
: slot-at ( -- i ) signs slot byte-index ;   \ behind the last byte for none
: place-of ( i -- k ) signs drop swap marks ;
lf-text set-current
: binds? ( -- flag ) slot-at body-at < ;
: body-place ( -- k ) body-at place-of ;
lf-text-private set-current
: word+ ( c-addr u -- ) rd rd-word slab-append ?room ;
: word-part ( i -- )
  signs drop + dup c@ slot = if drop exit then
  dup c@ hole = if drop s" _" else 1 then word+ ;
\ The comma and the body behind it are left out.
: unsaid? ( i -- flag ) body-at swap - 0 2 within ;
lf-text set-current
: binding-word ( -- c-addr u )
  rd rd-word slab-clear
  signs nip 0 ?do i unsaid? 0= if i word-part then loop  rd rd-word slab-data ;
lf-text-private set-current
\ The value on the stack goes below the n values under it.
: sunk ( x1 .. xn x n -- x x1 .. xn ) dup 0 ?do dup >r roll r> loop drop ;
: after# ( k -- n ) rd rd-levels slab-count 1- swap - ;   \ how many come after the k-th
\ The variable as it stands behind such a sign: x, x : T or x ∈ s, without parentheses.
: variable-bare ( -- p )
  newest op-piece @ newest op-style @ if inside then  newest-forgotten ;
lf-text set-current
: in-place ( v1 .. vn body -- x1 .. xm )
  variable-bare {: body x :}  rd rd-levels slab-count 2 - ?values
  body body-place after# sunk  x slot-at place-of after# sunk ;
text-close
base !   \ the BASE this file was loaded with
