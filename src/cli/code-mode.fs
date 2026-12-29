\ How this process runs LeanForth's own words (docs/design/MACHINE_CODE.md): the report
\ and the name of the kept store say so.
\   code-mode ( -- a-addr )  threaded-code, unless the entry elab-native.fs was loaded:
\       then machine-code, or why there is none: other-gforth (not the one that it is made
\       for), code-differs (its test words gave other results), no-code-room
\   machine-code? ( -- flag )
\   code-mode-name ( -- c-addr u )  of the words that decide: kept results of one mode
\       are not believed by a run of the other (ADR 0034, G6)
\   code-mode-note ( -- c-addr u )  what the user is told, or nothing
\ State: the mode, written once, before the command begins.
0 constant threaded-code   1 constant machine-code   2 constant other-gforth
3 constant code-differs    4 constant no-code-room
variable code-mode   threaded-code code-mode !
: machine-code? ( -- flag ) code-mode @ machine-code = ;
: code-mode-name ( -- c-addr u )
  machine-code? if s" machine code" else s" threaded code" then ;
: why-no-code ( mode -- c-addr u )
  code-differs = if
    s" machine code not used: its test words gave other results than their definitions"
  else s" machine code not used: there was no room to make it" then ;
: why-unused ( mode -- c-addr u )
  dup other-gforth = if drop
    s" machine code not used: this Gforth is not the one it was made for"
  else why-no-code then ;
: code-mode-note ( -- c-addr u )
  code-mode @ dup other-gforth < if drop 0 0 else why-unused then ;
