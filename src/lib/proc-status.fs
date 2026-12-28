\ Numbers the system gives a process about itself: the lines of Linux's
\ /proc/self/status, such as its memory and its threads. A general tool with no Lean
\ knowledge; untrusted.
\
\ Interface: proc-status proc-status-bytes resident-bytes peak-bytes available-bytes
\ process-age. Requires portability.fs, bytes.fs and module.fs.
\   proc-status ( key-addr key-u -- u true | false )  the number of the line that begins
\       with the key, colon included; false where the host has no such file, line or
\       number
\   proc-status-bytes ( key-addr key-u -- u true | false )  the same of a line in kB, as
\       bytes
\   resident-bytes ( -- u true | false )   the physical memory the process holds now
\   peak-bytes ( -- u true | false )       the most it ever held
\   available-bytes ( -- u true | false )  what the machine has left for programs, by the
\       system's own estimate (MemAvailable of /proc/meminfo)
\   process-age ( -- seconds true | false )  how long ago the process began, by the
\       system's clock since its start, which nobody sets; a second more at most
\
\ Example (the process's memory now, and how many threads it has):
\   s" VmRSS:" proc-status-bytes [if] 0> . [then]   s" Threads:" proc-status [if] . [then]
\   \ prints: -1 1
\
\ State: none; a line is read into PAD, so the key must not lie there. Helpers are private
\ in lf-lib-private.

base @ decimal
require ./portability.fs
require ./bytes.fs
require ./module.fs

lf-lib-private module-open
82 constant ps-line-room   \ PAD has 84 bytes at least, two of them for the line's end
: ps-blank? ( c-addr u -- flag )
  if dup 1 s"  " compare 0= swap 1 s\" \t" compare 0= or else drop false then ;
: ps-skip ( c-addr u -- c-addr' u' ) begin 2dup ps-blank? while 1 /string repeat ;
\ The number after the key: (u true) when digits follow the blanks.
: ps-number ( c-addr u -- u true | false )
  ps-skip {: a u :}  0 0 a u >number nip u = if 2drop false else drop true then ;
\ The number on a line that begins with the key.
: ps-key-number ( c-addr u key-addr key-u -- u true | false )
  {: a u k ku :}  a u ku min k ku compare if false exit then  a u ku /string ps-number ;
: ps-line-read ( fid -- u more? )   \ the line in PAD
  {: fid :}  pad ps-line-room fid read-line if 2drop 0 false then ;
: ps-key-scan ( fid key-addr key-u -- u true | false )
  {: fid k ku :}  begin fid ps-line-read while
    pad swap k ku ps-key-number if true exit then repeat drop false ;
: ps-of-file ( key-addr key-u c-addr u -- u true | false )
  r/o open-file if drop 2drop false exit then {: k ku fid :}
  fid k ku ps-key-scan  fid close-file drop ;
: ps-bytes ( u true | false -- u' true | false ) dup if swap 1024 * swap then ;
lf-lib set-current
: proc-status ( key-addr key-u -- u true | false ) s" /proc/self/status" ps-of-file ;
: proc-status-bytes ( key-addr key-u -- u true | false )
  proc-status ps-bytes ;
: resident-bytes ( -- u true | false ) s" VmRSS:" proc-status-bytes ;
: peak-bytes ( -- u true | false ) s" VmHWM:" proc-status-bytes ;
: available-bytes ( -- u true | false )
  s" MemAvailable:" s" /proc/meminfo" ps-of-file ps-bytes ;
lf-lib-private set-current
\ /proc/self/stat is one line of fields: the second, the program's name in parentheses,
\ can hold anything; the 22nd is when the process began, in hundredths of a second after
\ the system did.
100 constant ps-ticks
: ps-begun ( c-addr u -- u' true | false )   \ of that line
  [char] ) after-last-char  20 0 do bl after-char loop  bl before-char ps-number ;
: ps-first-number ( c-addr u -- u' true | false ) [char] . before-char ps-number ;
\ xt ( c-addr u -- u' true | false ) on the first bytes of a file.
: ps-text-of ( name-addr name-u xt -- u' true | false )
  >r r/o open-file if r> 2drop false exit then
  1024 allocate throw {: fid text :}
  text 1024 fid read-file if drop 0 then  fid close-file drop
  text swap r> execute  text free throw ;
lf-lib set-current
: process-age ( -- seconds true | false )
  s" /proc/uptime" ['] ps-first-number ps-text-of 0= if false exit then
  s" /proc/self/stat" ['] ps-begun ps-text-of 0= if drop false exit then
  ps-ticks / - true ;
module-close
base !
