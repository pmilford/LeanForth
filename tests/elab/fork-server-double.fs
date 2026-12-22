\ The double of elab-server.fs for test_fork_server.py: a line is "N TEXT", and its run prints
\ TEXT and ends at once with the status 100 + N, but never when the text is "waits".
require ./fork-server.fs
: one-run ( c-addr u -- )
  over c@ [char] 0 - 100 + >r  2 /string 2dup type cr stdout flush-file drop
  s" waits" compare 0= if begin 1000 ms again then  r> (bye) ;
' one-run serve-lines bye
