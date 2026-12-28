\ What the unit tests of LeanForth's commands share: the text a command makes, blanks and
\ line ends as one blank, and the refusal with its place. Doubles are the test's own.
: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
\ (A Lean text stands on lines of its own: any blanks and line ends are one blank here.)
create one-line 4000 allot   variable one-line#
: one-line+ ( char -- ) one-line one-line# @ + c! 1 one-line# +! ;
: after-blank? ( -- flag ) one-line# @ 0= if true exit then one-line one-line# @ + 1- c@ bl = ;
: squeezed ( c-addr u -- c-addr' u' )
  0 one-line# !  bounds ?do i c@ dup bl > if one-line+ else drop after-blank? 0= if bl one-line+ then then loop
  one-line one-line# @ ;
: result ( c-addr u -- c-addr' u' n )
  0 command-read dup text-command = if command-text rot else
  dup text-refused = if refusal drop rot else >r s" " r> then then ;
: reads ( c-addr u c-addr2 u2 -- flag )
  2>r result text-command = if squeezed 2dup 2r> is= dup 0= if >r cr type cr r> else nip nip then
  else cr type cr 2r> 2drop false then ;
: refused-with ( c-addr u c-addr2 u2 -- from flag )
  2>r result text-refused = refusal nip nip swap  2over 2r@ nip min 2r> is= and
  dup 0= if 2swap cr type cr else 2nip then ;
