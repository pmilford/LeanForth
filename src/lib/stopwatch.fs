\ A stopwatch of parts: the processor and the wall time a program spends in each of its
\ named parts, where one part runs inside another. A general tool with no Lean knowledge;
\ untrusted, and never read to decide anything. Written for bin/leanforth elab --times
\ (src/bridge/times.fs).
\
\ The method. The time since the last reading is always charged to the part now running.
\ To enter a part reads the clocks, charges the part left and notes the new one; to leave
\ it does the same and goes back. So every moment belongs to exactly one part, the
\ innermost, and the parts add up to the whole, however they nest or recurse. Cost: two
\ system calls an entry and two an exit (about 1 microsecond in all); no memory but the
\ record.
\
\ Interface: /stopwatch sw-start sw-in sw-lap sw-time. Requires portability.fs,
\ bounds.fs,
\ macro.fs, texts.fs and module.fs.
\   /stopwatch ( parts -- bytes )     the record's size for parts numbered 0 .. parts-1
\   sw-start ( part sw -- )           begin in a part (the record zeroed by the caller)
\   sw-in ( i*x xt part sw -- j*x )   run xt in a part, then go on in the one before, also
\                                     when xt throws (the THROW is passed on)
\   sw-lap ( sw -- )                  charge the time up to now
\   sw-time ( part sw -- cpu wall )   microseconds charged to a part so far; processor
\                                     time is the process's own and the system's for it
\ The wall clock is the system's, read through a steady clock (bounds.fs): when it is set
\ back during a run no part's time is ever negative.
\
\ Example:
\   create sw 2 /stopwatch allot   sw 2 /stopwatch erase   0 sw sw-start
\   : inner ( -- ) 10 ms ;   ' inner 1 sw sw-in   sw sw-lap
\   1 sw sw-time nip 9999 > .   \ prints: -1
\
\ State: none of its own; helpers are private in lf-lib-private (ADR 0010). The clocks
\ are bounds.fs's, which read 0 on a host without them.

base @ decimal
require ./portability.fs
require ./bounds.fs
require ./module.fs

lf-lib-private module-open
lf-lib-private set-current
begin-structure /sw-head
  field: sw-part            \ the part now running
  2 cells +field sw-last    \ the clocks at the last reading
  /steady +field sw-steady  \ the wall clock, never going back
end-structure
lf-lib set-current
: /stopwatch ( parts -- bytes ) 2* cells /sw-head + ;
lf-lib-private set-current
: sw-clocks ( sw -- cpu wall )
  >r cpu-clock drop  wall-clock r> sw-steady steady drop ;
: sw-charge ( part sw -- a-addr ) /sw-head + swap 2* cells + ;
lf-lib set-current
: sw-time ( part sw -- cpu wall ) sw-charge cell-pair@ ;
: sw-lap ( sw -- )
  {: sw :} sw sw-clocks 2dup sw sw-last cell-pair@ {: cpu wall cpu0 wall0 :}
  sw sw-last cell-pair!
  sw sw-part @ sw sw-charge  cpu cpu0 - over +!  wall wall0 - swap cell+ +! ;
: sw-start ( part sw -- ) tuck sw-part ! dup sw-clocks rot sw-last cell-pair! ;
lf-lib-private set-current
: sw-to ( part sw -- ) dup sw-lap sw-part ! ;
lf-lib set-current
: sw-in ( i*x xt part sw -- j*x )
  dup sw-part @ over 2>r  sw-to catch  2r> sw-to throw ;
module-close
base !
