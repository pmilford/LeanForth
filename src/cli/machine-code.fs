\ Machine code for LeanForth's own words but the checker's: which word may get it, and
\ what a run says of it (docs/design/MACHINE_CODE.md, ADR 0034). Untrusted. Loaded by
\ the entry elab-native.fs alone, never by a run with --final.
\
\ The checker (src/load/checker.fs and what it loads) stays threaded, whoever calls it:
\ the words of src/kernel, src/core and src/import are never translated. The library's
\ words that it loads are inner words: translated for the calls of others, while the
\ checker, and any execution token, reach the definition.
\
\   checker-loaded ( -- )  the files loaded so far are the checker's
\   machine-code-made ( -- )  translates, when all is loaded. Where this Gforth is not
\       the one it was made for, or its test words answer differently, nothing is
\       changed, and code-mode (code-mode.fs) says so
\ State: the number of the checker's last file, written while loading.

require ../lib/module.fs
require ../lib/native/translate.fs
require ./code-mode.fs

native-host? [if]
wordlist constant lf-machine-code   lf-machine-code module-open
variable checkers-last   \ files are numbered in the order they were loaded
: files-loaded ( -- n ) included-files $[]# ;
: holds? ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: checker-file? ( c-addr u -- flag )
  {: a u :}
  a u s" src/kernel/" holds?  a u s" src/core/" holds? or  a u s" src/import/" holds? or ;
: file-class ( n -- class )
  dup checkers-last @ > if drop translated-word exit then
  loadfilename#>str checker-file? if threaded-word else inner-word then ;
\ A word whose place in the source is not known stays threaded.
: word-class-of ( addr -- class )
  addr>view dup if view>filename# file-class else drop threaded-word then ;
: code-mode-set ( n -- )   \ n words have machine code
  if machine-code else no-machine-code then code-mode ! ;
forth-wordlist set-current
: checker-loaded ( -- ) files-loaded 1- checkers-last ! ;
: machine-code-made ( -- ) ['] word-class-of words-translated code-mode-set ;
module-close
[else]
: checker-loaded ( -- ) ;
: machine-code-made ( -- ) no-machine-code code-mode ! ;
[then]
