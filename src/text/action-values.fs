\ Values of a LeanForth program that have the parts of actions: a pattern that chooses,
\ and a try (docs/user/LF_PROGRAMS.md, "Values that choose"). Untrusted, as read.fs.
\
\   e if:[ x some ] a b then-else         if let some x := e then a else b
\   try[ g do-run catch: e h do-run ]try  try g catch e => h, a value
\   v unsafe_                             unsafe v
\
\   if-fitting ( e "pattern ]" -- )   if:[ ; its then-else is that of `if:`. The names
\       of the pattern are a's only, as in Lean: then-else gives those in b what they
\       are outside (terms.fs)
\   trying-value ( -- )   try[    any-catching ( "e" -- )   catch:
\   tried-ended ( -- v )   ]try
\   made-unsafe ( v -- v )   unsafe_
\
\ Example (rows of this file):
\   s" def f := y if:[ ' .some x $ ] x 0 then-else end f" 0 command-read drop
\   command-text type        \ prints def f := if let .some x := y then x else 0
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./actions.fs

text-open
lf-text-private set-current
bracket: tried-signs try[ ]try
bracket: caught-signs catch: ]try

: if-fitting ( e "pattern ]" -- )
  ?type  s" if" open-headed s" :=" fit-signs fitted
  locals# swap pattern-bound  if-signs part-opened  newest op-fitting on ;
' if-fitting spelled if:[

: trying-value ( -- ) ?open  s" try" open-headed 0 tried-signs acts-opened ;
: tried-done ( -- p ) ?no-values ?some-acts steps-done ;
: value-catching ( "e" -- )
  tried-done locals# swap  catch-line part+
  swap names-since caught-signs acts-opened ;
: tried-here? ( -- flag ) tried-signs newest-is? caught-signs newest-is? or ;
: any-catching ( "e" -- )   \ of try or of try[
  ?open tried-here? if value-catching else catching then ;
: tried-ended ( -- v )
  ?open caught-signs newest-is? 0= if tried-signs ?its-own
    s" 'catch: e' and an action are missing before this word" refuse then  tried-done ;
' trying-value spelled try[   ' any-catching spelled catch:   ' tried-ended spelled ]try

: made-unsafe ( v -- v ) ?open 1 ?values  s" unsafe" open-headed swap +alone ;
' made-unsafe spelled unsafe_
text-close
base !   \ the BASE this file was loaded with
