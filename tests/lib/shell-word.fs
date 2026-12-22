\ Unit tests of lib/shell-word.fs: a text as one word of the shell, read back by the shell.
include ../support/tester.fs
require ../../src/lib/shell-word.fs
lf-lib order+
decimal
create line /slab allot
: word$ ( c-addr u -- c-addr' u' ) line slab-free 1 1000 line slab-init drop  line shell-word drop line slab-data ;
T{ s" plain" word$ s" 'plain'" compare -> 0 }T
T{ s" " word$ s" ''" compare -> 0 }T
T{ s" it's" word$ s" 'it'\''s'" compare -> 0 }T
T{ s" $(x) `y` \ *" word$ s" '$(x) `y` \ *'" compare -> 0 }T
T{ s\" a\zb" line shell-word -> 1 }T
\ No room: said, by the first byte or a later one.
: into ( c-addr u room -- outcome )
  line slab-free 1 swap line slab-init drop line shell-word ;
T{ s" abc" 5 into s" abc" 4 into s" abc" 3 into s" " 0 into -> 0 6 6 6 }T
line slab-free
cr .( tests/lib/shell-word.fs: all tests passed) cr bye
