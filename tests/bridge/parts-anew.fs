\ A module whose first part was believed and whose next must be walked is let go and read
\ anew (src/bridge/module-parts.fs, ADR 0039 C7): its files, regions and sums are then those
\ of the second reading alone, and so is the text of which a kept proof's key is made. Run
\ through scripts/with-scratch.sh.
include ../support/tester.fs
require ../../src/lib/dates.fs
\ The clock ahead, so that files just made are old enough to be mapped.
get-current  lf-lib order+ lf-lib set-current
: epoch-seconds ( -- u ) epoch-seconds 10 + ;
set-current
include support.fs
require ../../src/bridge/kept.fs
include ../support/scratch.fs
lf-rt-private order+ lf-lib order+ lf-lib-private order+ lf-bridge-private order+
wordlist dup order+ set-current
process-copies? 0= [if]
.( tests/bridge/parts-anew.fs: nothing is mapped on this host; all tests passed) cr bye
[then]
: slurped ( c-addr u -- c-addr' u' ) s" tests/rt/fixtures/RegionFixture.olean" 2swap s+ slurp-file ;
: put-in ( c-addr u name u' -- )
  w/o create-file throw >r r@ write-file throw r> close-file throw ;
: named ( c-addr u -- name u' ) s" Anew.olean" 2swap s+ scratch-file ;
: put ( c-addr u -- ) 2dup slurped 2swap named put-in ;
: fixture-put ( -- ) s" " put  s" .server" put  s" .private" put ;
create sums /sums allot   sums /sums erase
: about ( name u -- ) sums sums-about ;
: read-of ( name u c-addr u -- ) sums sums+ ;
\ The parts that are said to be known: those read over fewer than believed others.
0 value believed   0 value anews
: ask ( deps buffer -- a-addr n true | false )
  drop array-size believed < dup if 0 0 rot then ;
: told ( deps buffer a-addr n -- ) 2drop 2drop ;
: anew ( k -- ) sums sums-cut  0 to believed  anews 1+ to anews ;
: mod ( -- mod ) s" RegionFixture" nm ;
: read-module ( n -- flag )   \ after another file of the run, whose sum is there too
  to believed  0 to anews  mp-free  true regions-map  true regions-keep
  0 0 0 mp-start  sums sums-begin throw  0 0 sums sums-program 2!
  s" x" mk-string file+  s" x" s" y" sums sums+
  ['] about bytes-wanted!  ['] read-of bytes-used!  ['] ask ['] told ['] anew known-good!
  mod s" " named mk-string mp-file  0<>
  0 0 0 known-good!  0 bytes-used!  0 bytes-wanted! ;
: regions# ( -- n ) 0 regions-read [: drop 1+ ;] list-each ;
: file-is? ( k c-addr u -- flag ) named rot file@ drop string-text compare 0= ;
: files-right? ( -- flag )
  1 s" " file-is?  2 s" .server" file-is? and  3 s" .private" file-is? and ;
\ The sums as a kept proof's key has them (kept.fs's part-sums+).
create digest sha-digest-bytes allot
: key-text ( -- c-addr u )
  1 kp kp-text units-anew  4 1 do i sums sum@ sha-digest-bytes key+ loop
  kp kp-text slab-data ;
: keyed ( -- u ) key-text digest forth-sha256  digest @ ;
: all-gone ( -- )   \ the kept ones too
  mp mp-outers cache-free  mp mp-firsts memo-free
  begin regions-read object? while region-back repeat  mp-free ;

fixture-put
T{ 0 read-module anews mp-files# regions# sums sums# files-right? sums sums-named?
   -> true 0 4 3 4 true true }T
keyed constant plain-key
\ The first believed, or the first two: the module is read twice, and all is as it was.
: again-right? ( n -- flag )
  all-gone  regions-believed# {: n was :}
  n read-module  anews 1 = and  mp-files# 4 = and  regions# 3 = and  sums sums# 4 = and
  files-right? and  sums sums-named? and  keyed plain-key = and
  regions-believed# was - n = and ;
T{ 1 again-right? 2 again-right? -> true true }T
\ None of its files is believed now, or kept from the first reading.
: any-believed? ( -- flag )
  false regions-read [: region-buffer map-believed? or ;] list-each ;
T{ any-believed? regions-same? -> false true }T
T{ s" .private" named mk-string region-kept regions-read hd = -> true }T
\ Another private part gives another key, also after two readings.
: flipped ( c-addr u name u' -- )   \ a byte of Lean's own version in the header changed
  2swap s" " s+ {: name u' a u :}  a hdr-lean-version 1+ dup c@ 1 xor swap c!
  a u name u' put-in ;
T{ s" .private" 2dup slurped 2swap named flipped  2 again-right? keyed plain-key = -> false false }T
fixture-put
\ A file less than the run had before the module is a fault, not passed over.
T{ all-gone 0 0 0 mp-start 1 ' files-cut catch nip -> slab-bad-cut }T
\ The module cannot be read the second time either: refused as ever.
T{ s" .server" named delete-file throw  1 read-module -> false }T
.( tests/bridge/parts-anew.fs: all tests passed) cr bye
