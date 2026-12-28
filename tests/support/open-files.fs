\ How many descriptors this process has open (Linux, else 0; the one that this word opens
\ to look is counted each time): asked before and after, to see that nothing was left open.
require ../../src/lib/portability.fs
: open# ( -- n )
  s" /proc/self/fd" open-dir if drop 0 exit then 0 {: d n :}
  begin pad 200 d read-dir throw nip while n 1+ to n repeat  d close-dir throw n ;
