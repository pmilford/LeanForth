\ What Lean's parser made of a command, held against what the reader took the text for
\ (docs/design/LEANFORTH_TEXT.md, "What can change the meaning"). Untrusted: it decides
\ what the report says and which text is refused, never what is proved.
\
\ Two things only Lean's tree shows. A comma in the arguments of an attribute begins
\ another one, simp[[ , macro x ]]: each attribute of the tree must begin where the reader
\ read one. And a word that runs a program of the file, act by-run_tac, whatever way of
\ writing led to it: the program can change what later words mean, as an attribute can.
\
\   strange-attribute ( stx -- from true | false )   the place in the text of the first
\       attribute that the reader did not read; none in a Lean text counts
\   all-read? ( stx -- flag )   that, and `unmet` of piece.fs
\   programs-noted ( stx -- )   each word that runs a program (`program` in rows.fs)
\       joins those of acts-each
\   forms-noted ( stx -- )   and so does a form of the file's own that its word does not
\       tell of: E, once notation "E" is open, and by-exact in a def or in a statement
\ All take the tree as the parser gave it, before tree-placed.
\
\ Example:  s" @[ simp[[ , ext ]] ] def f := 1 end f" 0 command-read drop
\           ... parse command-text ...  strange-attribute   \ 11 true: the place of ext
\
\ State: none after loading, but for read.fs's record. Recursion as deep as the tree.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./strange.fs
require ./command.fs

bridge-open
text-open
lf-text-private set-current
\ Where the text has the word that a leaf was made from.
: own-place ( leaf -- from true | false )
  leaf-place 0= if drop false exit then
  dup place-at place-raw @ if drop false else text-place true then ;

\ ---- The attributes, but for those inside another one: to_additive (attr := simp).
: attribute-node? ( stx -- flag )
  dup s" attrInstance" kind-is? swap s" eraseAttr" kind-is? or ;
: attribute-found ( i*x xt node -- j*x xt deeper? )
  {: xt node :}  node attribute-node? if node xt execute  xt false else xt true then ;
: attributes-each ( i*x xt stx -- j*x ) ['] attribute-found swap nodes-each drop ;
: attribute-place ( stx -- from true | false )
  ['] any-leaf first-leaf dup if own-place then ;
\ k: how many were met; strange: the first that was not read, or -1.
: attribute-met ( k strange stx -- k' strange' )
  over 0< 0= if drop exit then  attribute-place 0= if exit then
  {: k strange from :}  k attribute-from from = if k 1+ strange else k from then ;
lf-text set-current
: strange-attribute ( stx -- from true | false )
  >r 0 -1 ['] attribute-met r> attributes-each nip
  dup 0< if drop false else true then ;

\ Every word of the text is in the tree, and every attribute was read.
: all-read? ( stx -- flag )
  dup tree-told unmet if drop false exit then
  strange-attribute dup if nip then 0= ;

\ ---- Programs.
lf-text-private set-current
: program-noted ( leaf -- )
  dup leaf-text programs name-table-find 0= if drop exit then
  own-place if named-only act-at then ;
lf-text set-current
: programs-noted ( stx -- ) ['] program-noted swap leaves-each ;

\ ---- Forms of the file, or of an import of yours, that a reader could take for Lean's:
\ a name alone that is the sign of a notation, and a step by-NAME, but in the proof of a
\ theorem: elsewhere the value or the statement is what this step makes.
lf-text-private set-current
: own-word ( leaf -- c-addr u )   \ the word of the text that it was made from, or none
  dup own-place 0= if drop s" " exit then drop
  leaf-place drop place-at dup place-from @ swap place-to @ span ;
: proof-of ( stx -- stx' ) recursive   \ its := and all behind it; no object for none
  dup s" in" kind-is? if 2 child-of proof-of exit then
  dup s" lemma" kind-is? swap 1 child-of tuck s" theorem" kind-is? or
  if 3 child-of else drop 0 box then ;
: proof-place ( stx -- from )   \ where the proof begins; max-n without one
  proof-of ['] any-leaf first-leaf dup if leaf-place drop else drop max-n then ;
: hidden-sign? ( leaf -- flag )
  dup leaf-text rot own-word {: a u b v :}  a u b v compare 0= a u one-name? and ;
: tells-of-itself? ( proof leaf -- flag )
  dup hidden-sign? if 2drop false exit then
  tuck leaf-place drop > swap own-word s" by-" string-prefix? and 0= ;
: form-leaf-noted ( proof leaf -- proof )
  2dup tells-of-itself? if drop exit then
  own-place 0= if exit then  dup act-noted? if drop else named-only act-at then ;
: sign-leaf? ( stx -- flag ) dup scalar? over node? or swap ident? or 0= ;
: form-noted ( proof stx -- proof )
  dup children# 0 ?do dup i child-of
    dup sign-leaf? if rot swap form-leaf-noted swap else drop then
  loop drop ;
lf-text set-current
: forms-noted ( stx -- )
  dup proof-place swap ['] form-noted swap strange-each drop ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
