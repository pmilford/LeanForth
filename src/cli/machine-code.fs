\ Machine code for LeanForth's own words, the checker's among them, and what a run says of
\ it (docs/design/MACHINE_CODE.md, ADR 0034). Loaded by the entries elab-native.fs,
\ check-native.fs and olean-native.fs alone, never by a run with --final or with
\ --no-machine-code: there the checker runs as Forth and no generator is loaded.
\
\ A run that loads this file rests on the generator: a wrong translation of a word of the
\ checker could accept a wrong proof. What stands against that is in MACHINE_CODE.md, "How
\ a wrong generator is caught".
\
\   machine-code-made ( -- )  translates, when all is loaded. Where this Gforth is not
\       the one it was made for, or its test words answer differently, or there is no
\       room, nothing is changed, and code-mode-note (code-mode.fs) says which

require ../lib/module.fs
require ../lib/native/translate.fs
require ./code-mode.fs

native-host? [if]
wordlist constant lf-machine-code   lf-machine-code module-open
\ A word whose place in the source is not known stays threaded.
: word-class-of ( addr -- class )
  addr>view if translated-word else threaded-word then ;
: reason-of ( code -- mode )
  dup native-other = if drop other-gforth exit then
  native-differs = if code-differs else no-code-room then ;
: code-mode-set ( n -- )   \ n words have machine code, or a THROW code says why none
  dup 0< if reason-of else drop machine-code then code-mode ! ;
forth-wordlist set-current
: machine-code-made ( -- ) ['] word-class-of words-translated code-mode-set ;
module-close
[else]
: machine-code-made ( -- ) other-gforth code-mode ! ;
[then]
