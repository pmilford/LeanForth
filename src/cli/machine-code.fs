\ Machine code for LeanForth's own words, and what a run says of it
\ (docs/design/MACHINE_CODE.md, ADR 0034). The checker's words are among them only when
\ checker-translated? (code-mode.fs) says so. Loaded by the entries elab-native.fs,
\ check-native.fs and olean-native.fs alone, never by a run with
\ --no-machine-code: there no generator is loaded.
\
\ A run whose checker is translated rests on the generator: a wrong translation of a
\ word of the checker could accept a wrong proof. What stands against that is in
\ MACHINE_CODE.md, "How a wrong generator is caught". Otherwise the checker stays
\ threaded, whoever calls it: the words of src/kernel, src/core and src/import are never
\ translated, also those of files there that src/load/checker.fs does not load (they fill
\ the records that the checker reads). The words of other folders that it loads are then
\ inner words: translated for the calls of others, while the checker, and any execution
\ token, reach the definition.
\
\   checker-loaded ( -- )  the files loaded so far are the checker's
\   machine-code-made ( -- )  translates, when all is loaded. Where this Gforth is not
\       the one it was made for, or its test words answer differently, or there is no
\       room, nothing is changed, and code-mode-note (code-mode.fs) says which
\ State: the number of the checker's last file, written while loading; the class of each
\ file, written while machine-code-made runs.

require ../lib/module.fs
require ../lib/native/translate.fs
require ./code-mode.fs

native-host? [if]
wordlist constant lf-machine-code   lf-machine-code module-open
\ What is known of the source files, which are numbered in the order they were loaded.
begin-structure /source-files
  field: checkers-last#          \ the number of the checker's last file
  /memo +field classes-kept      \ 1 + a file's class, by its number
end-structure
create source-files /source-files allot   1 1 source-files classes-kept memo-init drop
: files-loaded ( -- n ) included-files $[]# ;
: holds? ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: checker-file? ( c-addr u -- flag )
  {: a u :}
  a u s" src/kernel/" holds?  a u s" src/core/" holds? or  a u s" src/import/" holds? or ;
\ The folder of Gforth's own files, whichever version runs: /gforth/1.0.2/
: gforths-folder ( -- c-addr u ) [ s" /gforth/" version-string s+ s" /" s+ ] sliteral ;
: gforths-file? ( c-addr u -- flag )
  {: a u :}  a u s" *terminal*" compare 0=  a u gforths-folder holds? or ;
\ The class of a word of the n-th file, of that name; ours?: the checker is translated.
\ The checker's files are asked for first, wherever LeanForth lies. Gforth's own words
\ get code for the calls from ours alone, and stay threaded for the rest.
: beside-checker ( n -- class )
  source-files checkers-last# @ > if translated-word else inner-word then ;
: named-class ( n c-addr u translated? -- class )
  {: n a u ours? :}
  a u checker-file? if ours? if translated-word else threaded-word then exit then
  a u gforths-file? if inner-word exit then
  ours? if translated-word else n beside-checker then ;
\ A word whose place in the source is not known stays threaded.
: file-class ( n -- class )
  dup loadfilename#>str checker-translated? named-class ;
\ A file's class is found by searches in its path, for its first word, and kept. (All
\ files are loaded, and the checker's last one is known. What finds no room in memory is
\ searched for again.)
: class-found ( n -- class )
  dup file-class tuck 1+ swap 0 source-files classes-kept memo! drop ;
: class-of-file ( n -- class )
  dup 0 source-files classes-kept memo-or-0 dup if nip 1- else drop class-found then ;
: word-class-of ( addr -- class )
  addr>view dup if view>filename# class-of-file else drop threaded-word then ;
: reason-of ( code -- mode )
  dup native-other = if drop other-gforth exit then
  dup native-none = if drop no-words exit then
  native-differs = if code-differs else no-code-room then ;
: code-mode-set ( n -- )   \ n words have machine code, or a THROW code says why none
  dup 0 max code-words !  without-room words-without-room !
  dup 0< if reason-of else drop machine-code then code-mode ! ;
forth-wordlist set-current
: checker-loaded ( -- )   \ a class kept before would be of the files loaded until then
  source-files dup classes-kept memo-clear files-loaded 1- swap checkers-last# ! ;
: machine-code-made ( -- ) ['] word-class-of words-translated code-mode-set ;
module-close
[else]
: checker-loaded ( -- ) ;
: machine-code-made ( -- ) other-gforth code-mode ! ;
[then]
