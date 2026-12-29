\ Structures and classes of a LeanForth text (docs/user/LF_TEXT.md, "Structures").
\ Untrusted, as read.fs, whose words these are.
\
\   structure Pair  Type explicit: A  A Inhabited extends[ ... ]  where
\     field first A
\     field second A := first
\   end Pair
\
\ The header is a definition's, with extends[ P Q ] behind its variables. The fields are
\ those of arms.fs, each with its type; a value behind := is what it has when none
\ is given.
\
\   structure-named ( "name" -- )   structure, class
\   inductive-named ( "name" -- )   inductive; its constructors are those of arms.fs
\   derived ( | v "names ]" -- )   deriving[ ... ], behind all but `end`
\   parents-begun ( | T -- )   parents-ended? ( i*v -- true | i*v false )   extends[ and ]
\
\ Example (rows.fs has the spellings):
\   s" class C Type explicit: a where field one a end C" 0 command-read drop
\   command-text type       \ prints class C ( a : Type ) where, and one : a below it
\
\ State: rd-record of read.fs's record: a structure is being read.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./arms.fs

text-open
lf-text-private set-current
bracket: extends-signs extends ]
: structure-named ( "name" -- ) declaration  with-fields rd rd-record ! ;
: inductive-named ( "name" -- ) declaration  with-constructors rd rd-record ! ;
: parents-begun ( | T -- )
  record? inductive? 0= and 0= s" only a structure or a class extends others" ?refuse
  ?header statement-taken  extends-signs bracket-opened ;
: parents-ended? ( i*v -- true | i*v false )
  extends-signs opened-by? 0= if false exit then
  values 0= s" what is extended is missing before this word" ?refuse
  values 0 closed whole listed  newest-forgotten
  s" extends" stands-for command+ command+  true ;
\ deriving[ Repr DecidableEq ], the last before `end`.
: names-with-commas ( "names ]" -- p )
  0 begin next-token 2dup list-end? 0= while ?name here-token swap 1+ repeat
  2drop  dup 0= s" a name must stand between the brackets" ?refuse
  0 closed whole listed ;
: derived ( | v "names ]" -- )
  between? s" 'deriving[' stands before the 'end' of a declaration" ?refuse
  ended-already? s" only 'end' stands here" ?refuse
  parts-ended  all-taken  s" deriving" stands-for command+  names-with-commas command+
  in-end rd rd-phase ! ;
text-close
base !   \ the BASE this file was loaded with
