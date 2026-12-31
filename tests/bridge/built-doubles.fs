\ Unit tests of src/bridge/built.fs with other words in place of three that it calls: what a
\ step names, what the kernel looked up, and whether a module's exported part agrees. No
\ module that one could write makes them say what is said here, as an earlier guard stops
\ it; so it is shown that they are asked, and heard. Gforth 1.0 (replace-word).
include ../support/tester.fs
[defined] replace-word [if]
include ../support/heap-watch.fs
include ../support/checks.fs
require ../support/capture.fs
require ../../src/load/olean.fs
require ../../src/cli/elab-output.fs
require ../../src/bridge/built.fs
decimal
bridge-open
include ../support/built-modules.fs

variable half   half off
: foreign ( d xt -- ) nip s" tw" name-slot swap execute ;   \ One's, which is not imported
:noname ( d xt -- ) half @ 1 = if foreign else 2drop then ; ' ks-deps replace-word
:noname ( d xt -- ) half @ 2 = if foreign else 2drop then ; ' ks-looked replace-word
: numbered-with ( n -- outcome flag )
  half !  s" Numbered" one  s" tw is of a module that this one does not import" why?  half off ;
true regions-keep
T{ build-begun s" One" one -> outcome-ok }T
T{ 1 numbered-with 2 numbered-with -> outcome-rejected true outcome-rejected true }T
T{ 0 numbered-with -> outcome-ok false }T
:noname ( number -- ) drop s" main asked" outcome-invalid refuse-text ; ' main-agrees replace-word
T{ s" Fine" one s" main asked" why? -> outcome-invalid true }T
sent-clear built-free
bridge-close
[then]
cr .( bridge/built-doubles: done) cr bye
