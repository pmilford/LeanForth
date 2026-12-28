\ Days and their dates. A general tool with no Lean knowledge; untrusted.
\
\ Interface (lf-lib):
\   epoch-seconds ( -- u )  the seconds since 1970-01-01, by the system's clock (0 on a
\       host without one)
\   today ( -- day )  the days since 1970-01-01, by the system's clock in UTC
\   day>date ( day -- year month date )  of the Gregorian calendar, for a day from
\       1970-01-01 on
\   day>text ( day -- c-addr u )  as 2027-01-03; the text stays until the next number is
\       written as text
\
\ The method (H. Hinnant, "chrono-Compatible Low-Level Date Algorithms", 2013): years are
\ counted from March, so that a leap day is the last of its year; 400 years have 146,097
\ days, and the days before a month of such a year are (153 m + 2) / 5.
\
\ Example:
\   20814 day>date . . .   20814 day>text type
\   \ prints: 27 12 2026 2026-12-27
\ State: none.

base @ decimal
require ./portability.fs
require ./bounds.fs     \ wall-clock
require ./module.fs

lf-lib-private module-open
146097 constant days-in-400
719468 constant days-to-1970       \ from 0000-03-01
\ The year of the 400, of its day: a leap day more every 4 years but the 100th.
: year-of-day ( day -- year )
  dup 1460 / over 36524 / - over 146096 / +  - 365 / ;
: days-before ( year -- day ) dup 365 * over 4 / + swap 100 / - ;
: march-month ( day -- month ) 5 * 2 + 153 / ;    \ of its year; March is 0
: date-of ( day month -- date ) 153 * 2 + 5 / - 1+ ;
: month-of ( march-month -- month ) dup 10 < if 3 + else 9 - then ;
lf-lib set-current
: epoch-seconds ( -- u ) wall-clock 1000000 um/mod nip ;
: today ( -- day ) epoch-seconds 86400 / ;
: day>date ( day -- year month date )
  days-to-1970 + days-in-400 /mod {: era :}
  dup year-of-day tuck days-before -  dup march-month {: year day month :}
  era 400 * year + month 9 > if 1+ then  month month-of  day month date-of ;
lf-lib-private set-current
: 2digits ( n -- ) 0 # # 2drop ;
lf-lib set-current
: day>text ( day -- c-addr u )
  day>date {: y m d :}  base @ decimal
  <# d 2digits [char] - hold  m 2digits [char] - hold  y 0 #s #>  rot base ! ;
module-close
base !
