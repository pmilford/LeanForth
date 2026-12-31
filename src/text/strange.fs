\ Nodes of Lean's tree whose form is no library's: a macro or a notation of the file, or
\ of an import of yours, made it. No row of a table is about such a form, so each word
\ that writes one as LeanForth words says that it does, and round.fs
\ compares the count with Lean's tree: a node that no word told of is a form that was
\ taken for another. Untrusted: a wrong count refuses a text, or lets one pass.
\
\   strange? ( stx -- flag )   such a node, itself; none that has signs alone in it, by a
\       name of Lean's parser for them (token.disch, patternIgnore), which nobody declares
\   strange-each ( i*x xt stx -- j*x )   xt ( i*x stx -- j*x ) on each in stx, borrowed
\   strange# ( stx -- n )      how many are in stx
\   strange-told# ( -- n )     strange-told! ( n -- )   how many the words told of
\   node-said ( stx -- )       the words tell of this node, not of those in it
\   all-said ( stx -- )        and of those in it: all of its tokens are written
\   others-said ( stx chosen -- )   one of several readings is written, for them all
\
\ Example:  0 strange-told!  stx command-words  stx strange# strange-told# =
\
\ State: one record in the task's context, sr.

base @ decimal
require ./tree.fs

bridge-open
text-open
begin-structure /told
  field: sr-told
end-structure
/told context-record: sr
: kind-of-signs? ( kind -- flag )
  dup ends-in-text? 0= if drop false exit then
  dup s" patternIgnore" name-is? swap name-pre s" token" name-is? or ;
\ token.disch[ disch ], a sign with a name in Lean's parser.
: only-signs? ( stx -- flag ) recursive
  dup 1 ctor-get kind-of-signs? 0= if drop false exit then
  [: dup node? if only-signs? 0= else ident? then ;] any-child? 0= ;
lf-text set-current
: strange? ( stx -- flag )
  dup node? 0= if drop false exit then
  dup 1 ctor-get library-kind? if drop false else only-signs? 0= then ;
: strange-each ( i*x xt stx -- j*x )
  dup node? 0= if 2drop exit then  dup strange? if 2dup 2>r swap execute 2r> then
  2 ctor-get {: xt children :}
  children array-size 0 ?do xt children i array-get-core recurse loop ;
: strange# ( stx -- n ) 0 [: drop 1+ ;] rot strange-each ;
: strange-told# ( -- n ) sr sr-told @ ;
: strange-told! ( n -- ) sr sr-told ! ;
: strange-counted ( n -- ) sr sr-told +! ;
: node-said ( stx -- ) strange? 1 and strange-counted ;
: all-said ( stx -- ) strange# strange-counted ;
: others-said ( stx chosen -- ) strange# negate swap strange# + strange-counted ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
