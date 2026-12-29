\ How this process runs LeanForth's own words (docs/design/MACHINE_CODE.md): the report
\ and the name of the kept store say so.
\   code-mode ( -- a-addr )  threaded-code, unless the entry (elab-native.fs,
\       run-native.fs) has made machine code (machine-code) or found another Gforth than
\       the one that it is made for (no-machine-code)
\   code-mode-name ( -- c-addr u )  of the words that decide: kept results of one mode
\       are not believed by a run of the other (ADR 0034, G6)
\   code-mode-note ( -- c-addr u )  what the user is told, or nothing
\ State: the mode, written once, before the command begins.
0 constant threaded-code   1 constant machine-code   2 constant no-machine-code
variable code-mode   threaded-code code-mode !
: code-mode-name ( -- c-addr u )
  code-mode @ machine-code = if s" machine code" else s" threaded code" then ;
: code-mode-note ( -- c-addr u )
  code-mode @ no-machine-code = if
    s" machine code not used: this Gforth is not the one it was made for" else s" " then ;
