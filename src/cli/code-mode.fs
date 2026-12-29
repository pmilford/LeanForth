\ How this process runs LeanForth's own words, and the checker's among them
\ (docs/design/MACHINE_CODE.md): the report and the name of the kept store say so.
\   checker-translated? ( -- flag )  the default, in this one word: whether a run that
\       makes machine code makes it of the checker's words too (ADR 0034, slice 3; the
\       owner's yes of 2026-12-29). False: the checker would be Forth in every run
\   code-mode ( -- a-addr )  threaded-code, unless an entry that makes machine code was
\       loaded (elab-native.fs, check-native.fs, olean-native.fs): then machine-code, or
\       why there is none: other-gforth (not the one that it is made for), code-differs
\       (its test words gave other results), no-code-room, no-words (none was translated)
\   machine-code? ( -- flag )   checker-native? ( -- flag )  the checker's words too
\   code-mode-name ( -- c-addr u )  of the words that decide: kept results of one mode
\       are not believed by a run of the other (ADR 0034, G6)
\   code-mode-note ( -- c-addr u )  why there is none, if it was asked for, or nothing
\   why-forth ( translated? -- c-addr u )  the note of check --machine-code without it
\   code-words ( -- a-addr )  how many words have machine code
\   words-without-room ( -- a-addr )  how many stayed Forth as the region was full
\ (.checker-way of checker-way.fs is the line that says so in a report.)
\ State: the mode and the two numbers, written once, before the command begins.
0 constant threaded-code   1 constant machine-code   2 constant other-gforth
3 constant code-differs    4 constant no-code-room   5 constant no-words
create code-mode   threaded-code , 0 , 0 ,
: code-words ( -- a-addr ) code-mode cell+ ;
: words-without-room ( -- a-addr ) code-words cell+ ;
: machine-code? ( -- flag ) code-mode @ machine-code = ;
: checker-translated? ( -- flag ) true ;
: checker-native? ( -- flag ) machine-code? checker-translated? and ;
: code-mode-name ( -- c-addr u )
  machine-code? if s" machine code" else s" threaded code" then ;
: why-no-code ( mode -- c-addr u )
  dup no-words = if drop s" machine code not used: no word was translated" exit then
  code-differs = if
    s" machine code not used: its test words gave other results than their definitions"
  else s" machine code not used: there was no room to make it" then ;
: why-unused ( mode -- c-addr u )
  dup other-gforth = if drop
    s" machine code not used: this Gforth is not the one it was made for"
  else why-no-code then ;
: why-forth ( translated? -- c-addr u )   \ the checker ran, though asked otherwise
  if s" machine code not used: it is for an export, on gforth-fast and x86-64"
  else s" machine code not used: the checker runs as Forth" then ;
: code-mode-note ( -- c-addr u )
  code-mode @ dup other-gforth < if drop 0 0 else why-unused then ;
