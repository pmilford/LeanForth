\ Test-only: the lowest file descriptor that is free, for showing that a word leaves none
\ open. 0 where there is no system call (Gforth 0.7.3). Needs src/lib/process.fs and lf-lib in the search order.
: free-fd ( -- fd ) process-copies? if pipe-open drop fd-close dup fd-close else 0 then ;
