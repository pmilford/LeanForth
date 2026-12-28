\ Unit tests of src/lib/bytes-used.fs: nobody told at first, the word that is told, and none
\ again; and the same of a file that is about to be opened.
include ../support/tester.fs
require ../../src/lib/bytes-used.fs
lf-lib order+
decimal
variable told  2variable whose  2variable bytes
: seen ( name-addr name-u c-addr u -- ) bytes 2! whose 2! 1 told +! ;
: tell ( -- ) s" a.txt" s" hello" bytes-used ;
T{ tell told @ -> 0 }T
T{ ' seen bytes-used! tell  told @ whose 2@ s" a.txt" compare bytes 2@ s" hello" compare -> 1 0 0 }T
T{ 0 bytes-used! tell told @ -> 1 }T
T{ 5 6 7 tell -> 5 6 7 }T
: asked ( name-addr name-u -- ) whose 2! 1 told +! ;
: ask ( -- ) s" b.txt" bytes-wanted ;
T{ 0 told !  ask told @  ' asked bytes-wanted! ask told @ whose 2@ s" b.txt" compare
   tell told @  0 bytes-wanted! ask told @ -> 0 1 0 1 1 }T
cr .( tests/lib/bytes-used.fs: all tests passed) cr bye
