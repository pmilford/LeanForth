\ The double of elab-server.fs for test_fork_server.py: a line is "N TEXT", and its run prints
\ TEXT and ends at once with the status 100 + N, but after a minute when the text is "waits"
\ (longer than the test's limit; an end of its own, should the test be killed).
require ./fork-server.fs
: one-run ( c-addr u -- )
  over c@ [char] 0 - 100 + >r  2 /string 2dup type cr stdout flush-file drop
  s" waits" compare 0= if 60 0 do 1000 ms loop then  r> (bye) ;
' one-run serve-lines bye
