\ tests/rt/region.fs again with the files mapped at their address where they can be, not
\ read (src/rt/region-map.fs, ADR 0038): each answer the same, each malformed file refused
\ with the same text. The clock runs some seconds ahead, so that a file just made is old
\ enough, and the files that were mapped are counted. On a host that maps nothing it is
\ region.fs once more.
require ../../src/lib/dates.fs
require ../../src/lib/process.fs
variable files-mapped
lf-lib order+ lf-lib set-current
: epoch-seconds ( -- u ) epoch-seconds 10 + ;
: file-mapped ( addr u fid -- flag ) file-mapped dup if 1 files-mapped +! then ;
forth-wordlist set-current
include ./region.fs
