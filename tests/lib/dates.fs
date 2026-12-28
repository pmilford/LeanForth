\ Unit tests of src/lib/dates.fs: known days, each day of 400 years against a calendar
\ counted day by day, and the text.
include ../support/tester.fs
require ../../src/lib/dates.fs
lf-lib order+
decimal
T{ 0 day>date -> 1970 1 1 }T
T{ 20814 day>date -> 2026 12 27 }T
T{ 11016 day>date 11017 day>date -> 2000 2 29 2000 3 1 }T
T{ 47540 day>date 47541 day>date -> 2100 2 28 2100 3 1 }T
T{ 20814 day>text s" 2026-12-27" compare 20456 day>text s" 2026-01-03" compare -> 0 0 }T
\ The base of the caller's stays.
T{ 20814 hex day>text base @ decimal nip nip -> 16 }T

variable y   variable m   variable d
: leap? ( y -- flag ) dup 4 mod 0= over 100 mod 0<> and swap 400 mod 0= or ;
: month-days ( -- n )
  m @ 2 = if y @ leap? if 29 else 28 then exit then
  m @ 4 = m @ 6 = or m @ 9 = or m @ 11 = or if 30 else 31 then ;
: next-day ( -- )
  1 d +!  d @ month-days > if 1 d ! 1 m +! then  m @ 12 > if 1 m ! 1 y +! then ;
: wrong-days ( n -- wrong )
  1970 y ! 1 m ! 1 d !  0 swap 0 ?do
    i day>date d @ <> swap m @ <> or swap y @ <> or if 1+ then next-day loop ;
T{ 146098 wrong-days  y @ m @ d @ -> 0 2370 1 2 }T
T{ epoch-seconds 86400 / today - 0 1 within  epoch-seconds today 86400 * - 0 86401 within -> true true }T
T{ today 20000 > today 100000 < -> true true }T
cr .( tests/lib/dates.fs: all tests passed) cr bye
