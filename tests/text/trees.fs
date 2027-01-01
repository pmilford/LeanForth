\ What tests/text/words.fs and step-words.fs share: Lean's trees written as text, doubles for
\ what names take and how signs bind, and what a command or a term becomes in words.
include ../bridge/support.fs
require ../../src/load/elab.fs
lf-il order+  lf-il-private order+  lf-rt-hooks order+  lf-bridge order+  lf-bridge-private order+
lf-text order+  lf-text-private order+
wordlist dup order+ set-current   \ the test's own names first
include ./same-leaf.fs
bridge-bind
: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;

\ ---- A tree written as text: kind[ child ... ], 'x for the atom x, and any other word an
\ identifier; %missing is Lean's Syntax.missing, no tree. #x is a comment --x on a line of its own: it stands in the file and not in the
\ tree. The file is the leaves with a blank between them; `~` before a leaf leaves the blank out.
create file 4000 allot   variable file#
: file+ ( c-addr u -- ) tuck file file# @ + swap move file# +! ;
: file$ ( -- c-addr u ) file file# @ ;
variable left   variable left#
: input! ( c-addr u -- ) left# ! left ! ;
: token$ ( -- c-addr u )   \ the next, or nothing
  left @ left# @ lfa-token-of 2dup + left @ - dup negate left# +! left +! ;
: substring ( from to -- x ) {: from to :} file$ mk-string from box to box 0 ctor-3 ;
: info-of ( from to -- info ) {: from to :} from from substring from box to to substring to box 0 4 0 ctor-n ;
defer gap+ ( -- )   \ what stands before a leaf
:noname ( -- ) s"  " file+ ; is gap+
: placed-text ( c-addr u -- from to )   \ into the file
  2dup s" ~" string-prefix? if 1 /string else gap+ then
  file# @ >r file+ r> file# @ ;
: atom-of ( c-addr u -- stx )
  2dup placed-text info-of -rot 2dup s" ~" string-prefix? 1 and /string mk-string 2 ctor-2 ;
: ident-of ( c-addr u -- stx )
  2dup placed-text {: a u from to :}
  from to info-of  from to substring  a u s" ~" string-prefix? if a 1+ u 1- else a u then dotted
  0 box 3 4 0 ctor-n ;
: tree ( -- stx )   \ of the input's next word, or 0 at a ]
  token$ {: a u :}
  u 0= abort" the tree ends early"
  a u s" ]" is= if 0 exit then
  a u s" %missing" is= if 0 box exit then
  a u s" #" string-prefix? if s\" \n--" file+ a 1+ u 1- file+ s\" \n" file+ recurse exit then
  a u s" '" string-prefix? if a 1+ u 1- atom-of exit then
  a u s" [" text-ends? 0= if a u ident-of exit then
  a u 1- dotted mk-empty-array begin recurse dup while array-push repeat drop
  2>r 0 box 2r> 1 ctor-3 ;
: tree-of ( c-addr u -- stx ) 0 file# !  input! tree ;

\ ---- The doubles.
: takes-double ( c-addr u -- n ) {: a u :}
  a u s" one" is= if 1 exit then  a u s" two" is= if 2 exit then  a u s" none" is= if 0 exit then
  a u s" both" is= if takes-two exit then
  a u s" part" is= if 1 exit then  a u s" whole" is= if 0 exit then  takes-unknown ;
' takes-double is takes-of
\ A name of a pattern is the library's where the double above knows it, and a variable elsewhere.
: varies-double ( c-addr u -- flag ) takes-double takes-unknown = ;
' varies-double is pattern-variable?
\ part takes one value and leaves another one out, (k : Nat := 5); whole has only such a one.
: leaves-double ( c-addr u -- flag ) 2dup s" part" is= -rot s" whole" is= or ;
' leaves-double is leaves-out?
: sign-double ( c-addr u -- level left right true | false ) {: a u :}
  a u s" +" is= if 65 65 66 true exit then  a u s" =" is= if 50 51 51 true exit then
  a u s" →" is= if 25 0 25 true exit then  a u s" ×" is= if 35 36 35 true exit then  false ;
' sign-double is sign-of
: levels-double ( c-addr u -- level true | false ) {: a u :}
  levels-none
  a u s" ‖_‖" is= a u s" term¬_" is= or if 0 level+ 99 true exit then
  a u s" ⁻¹" is= a u s" _⁻¹" is= or if 0 level+ s" ⁻¹" sign+ 99 true exit then
  a u s" ∅" is= a u s" one" is= or if 99 true exit then
  a u s" term⨆_,_" is= if s" ⨆" sign+ slot+ s" ," sign+ 60 level+ 60 true exit then
  a u s" bigsum" is= if s" ∑" sign+ slot+ s" ," sign+ 67 level+ 67 true exit then
  a u s" term∫_In_,_∂_" is= if s" ∫" sign+ slot+ s" in" sign+ 0 level+ s" ," sign+ 60 level+ s" ∂" sign+ 70 level+ 60 true exit then
  a u s" termΘ_In_,_" is= if s" Θ" sign+ slot+ s" in" sign+ 0 level+ s" ," sign+ 60 level+ 60 true exit then
  a u s" Θin_" is= if s" Θ" sign+ slot+ s" ," sign+ 60 level+ binding-word 2drop 60 true exit then   \ as ask.fs, which tries others
  a u s" termℕ_,_" is= if s" ℕ" sign+ slot+ s" ," sign+ 60 level+ 60 true exit then
  a u s" term|___|" is= if 0 level+ 1024 true exit then
  a u s" (_)" is= if s" (" sign+ 0 level+ s" )" sign+ 1024 true exit then
  a u s" termx_1" is= if s" x_1" sign+ 1024 true exit then
  a u s" termX_1" is= if s" x" sign+ 1024 true exit then
  a u s" .inv" is= if 1024 level+ s" .inv" sign+ 1024 true exit then
  a u s" termIfThenElse" is= if 0 level+ 0 level+ 0 level+ 9 true exit then  false ;
' levels-double is levels-of
' 0<> is holds-lean?   \ a command without a row stays Lean text (program-words.fs has some)

\ ---- What a command becomes.
: written ( c-addr u -- c-addr' u' flag )
  tree-of text-new file$ command-words >r text-made r> ;
: becomes ( tree-addr tree-u c-addr u -- flag )
  2>r written if 2dup 2r> is= dup 0= if >r type cr r> else nip nip then
  else 2drop 2r> 2drop false then ;
: wordless ( c-addr u -- flag ) written nip nip 0= ;
\ A term as the statement of an example.
create buffer 4000 allot   variable buffer#
: buffer+ ( c-addr u -- ) tuck buffer buffer# @ + swap move buffer# +! ;
: example-of ( c-addr u -- c-addr' u' )
  0 buffer# !  s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ ] null[ typeSpec[ ': " buffer+
  buffer+  s"  ] ] ] declValSimple[ ': 'x suffix[ ] null[ ] ] ] ]" buffer+  buffer buffer# @ ;
: line-of ( c-addr u k -- c-addr' u' )   \ the k-th line, without blanks around it
  0 ?do 2dup text-line-end + /string loop  2dup text-line-end drop nip lfa-trim ;
: term ( term-addr term-u c-addr u -- flag )
  2>r example-of written 0= if 2drop 2r> 2drop false exit then
  s\" \n:=" 2over 2swap search nip nip drop
  s" example" nip /string  2dup s\" \n:=" search 2drop 2 pick - nip lfa-trim
  2dup 2r> is= dup 0= if >r type cr r> else nip nip then ;

