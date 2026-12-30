\ nobody-writes? of src/lib/process.fs: whether a file is open for writing anywhere, asked by
\ a lease that the system gives and takes back. Run through scripts/with-scratch.sh.
include ../support/tester.fs
require ../../src/lib/process.fs
include ../support/scratch.fs
lf-lib order+ lf-lib-private order+
decimal
process-copies? 0= [if]
T{ 0 nobody-writes? -> false }T
.( src/lib/process.fs, nobody-writes?: not told on this host; all tests passed) cr bye
[then]
\ Whether anybody has a file open for writing: this process has, and then not.
: of-file ( c-addr u xt -- x )
  {: xt :} r/o open-file throw dup xt execute swap close-file throw ;
s" written" scratch-file 2constant own-file
own-file w/o create-file throw constant own-fid
T{ own-file ' nobody-writes? of-file  own-fid close-file throw  own-file ' nobody-writes? of-file
   -> false true }T
\ Whoever opens it in the instant of the question makes the system send a signal, which this
\ process outlives. (Here the lease stays, and the opening does not wait: O_NONBLOCK.)
: opened-under ( fid -- n )
  dup leased? 0= throw
  own-file s\" \z" s+ drop 2049 0 nr-open call-3  30 sleep-ms
  swap lease-set lease-none fid-control throw ;
T{ own-file ' opened-under of-file -> -11 }T
\ After the question nobody waits.
: opened-after ( fid -- flag )
  nobody-writes? 0= throw  own-file s\" \z" s+ drop 2049 0 nr-open call-3
  dup 0< if drop false else nr-close call-1 0= then ;
T{ own-file ' opened-after of-file -> true }T
.( src/lib/process.fs, nobody-writes?: all tests passed) cr bye
