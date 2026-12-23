\ What a word leaves behind, for the bridge's tests; include it after ../support/heap-watch.fs
\ (whose live-blocks it reads) and support.fs.
\
\ leaked-by ( xt -- n )  run xt ( -- ) once, then twice more: how many ALLOCATEd blocks and
\     objects each of those two left at least, 0 when one gives all back (a store of the session that
\     grows does so in one of them)
\
\ Objects up to 4,096 bytes are slots of big chunks (rt/object.fs), so a lost one does not change
\ the number of blocks. Counted are the slots in use: those ever taken from a size class less
\ those on its free list, so one taken from that list and lost counts too.
lf-rt-private order+
: free-slots ( class -- n )
  0 swap class-free begin @ dup while swap 1+ swap repeat drop ;
: class-used ( class -- n ) dup class-bump @ over class-size @ / swap free-slots - ;
: slots-used ( -- n ) 0 #classes 0 do i class-at class-used + loop ;
previous
: in-use ( -- n ) slots-used live-blocks @ + ;
: left-by ( xt -- n ) in-use negate swap execute in-use + ;
: leaked-by ( xt -- n ) dup execute  dup left-by swap left-by min ;
