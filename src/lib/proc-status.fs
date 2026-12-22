\ Numbers the system gives a process about itself: the lines of Linux's
\ /proc/self/status, such as its memory and its threads. A general tool with no Lean
\ knowledge; untrusted.
\
\ Interface: proc-status proc-status-bytes. Requires portability.fs and module.fs.
\   proc-status ( key-addr key-u -- u true | false )  the number of the line that begins
\       with the key, colon included; false where the host has no such file, line or number
\   proc-status-bytes ( key-addr key-u -- u true | false )  the same of a line in kB, as
\       bytes
\
\ Example (the process's memory now, and how many threads it has):
\   s" VmRSS:" proc-status-bytes [if] 0> . [then]   s" Threads:" proc-status [if] . [then]
\   \ prints on Linux: -1 1
\
\ State: one line buffer; one task reads at a time. Helpers are private in lf-lib-private.

base @ decimal
require ./portability.fs
require ./module.fs

lf-lib-private module-open
128 constant ps-line-room
create ps-line ps-line-room 2 + allot
: ps-blank? ( c-addr u -- flag )
  0= if drop false exit then 1 2dup s"  " compare 0= -rot s\" \t" compare 0= or ;
: ps-skip ( c-addr u -- c-addr' u' ) begin 2dup ps-blank? while 1 /string repeat ;
\ The number after the key: (u true) when digits follow the blanks.
: ps-number ( c-addr u -- u true | false )
  ps-skip dup >r 0 0 2swap >number nip r> = if 2drop false else drop true then ;
\ The number on a line that begins with the key.
: ps-key-number ( c-addr u key-addr key-u -- u true | false )
  2>r dup r@ < if 2drop 2r> 2drop false exit then
  over r@ 2r@ compare if 2drop 2r> 2drop false exit then
  2r> nip /string ps-number ;
: ps-line-read ( fid -- u more? )
  ps-line ps-line-room rot read-line if 2drop 0 false then ;
: ps-key-scan ( fid key-addr key-u -- u true | false )
  2>r begin dup ps-line-read while
    ps-line swap 2r@ ps-key-number if nip 2r> 2drop true exit then
  repeat 2drop 2r> 2drop false ;
lf-lib set-current
: proc-status ( key-addr key-u -- u true | false )
  s" /proc/self/status" r/o open-file if drop 2drop false exit then
  dup >r -rot ps-key-scan r> close-file drop ;
: proc-status-bytes ( key-addr key-u -- u true | false )
  proc-status dup if swap 1024 * swap then ;
module-close
base !
