\ The files of a module read before Lean asks for them, by a job of the pool (lib/task.fs,
\ ADR 0041): region.fs's own words read, hash and walk each file, and make no Lean object;
\ the process then hands each one over when Lean asks for its path. What does not lie
\ ready, region.fs reads as ever.
\
\ Interface (lf-rt):
\   ahead-new ( hash? -- parts )  the record of a module's files, of which none is read
\       yet; hash?: with the SHA-256 of each
\   ahead-file! ( name k parts -- )  the k-th file's path, a Lean String (consumed)
\   ahead-parts ( -- n )  so many files a module can have
\   ahead-read ( k first parts -- flag )  in a job, whose listener of bytes-used.fs it
\       replaces: the k-th file read; those from first on, read before it, are the parts
\       that it may point into. false: region.fs refused it, or there was no memory, and
\       it is as if nobody had tried. Any other fault THROWs (ahead-passed)
\   ahead-root ( k parts -- o | 0 )  the root of a file that was read (borrowed)
\   ahead-ready ( parts -- n )  by the process, after the job: from now on region.fs's
\       compacted-region-read finds the files of parts that were read, n of them; parts
\       belongs to this file from here on
\   ahead-refused ( parts -- )  the record and what was read let go: of a job that threw
\   ahead-passed ( code -- )  such a refusal, or no memory: nothing; else THROWs the code.
\       What no reading foresees, a memory fault first of all, may mean that two threads
\       disturbed each other or that the heap is damaged: no verdict may follow
\   ahead-taken# ( -- n )  how many files were handed over
\   ahead-left ( -- )  whatever is ready still is let go, and nothing is found from now
\       on; ahead-ready has it run by itself when a file's imports are made, before any
\       code of the file (runtime-when-marked!)
\
\ On the trust boundary, as region.fs is: a file is handed over when
\   - its job ended without a THROW, and its walk without a refusal, over
\     the bytes that were hashed;
\   - it is asked for with the very regions of the parts that it was walked with;
\   - its hash was made, or nobody wants one (lib/bytes-used.fs), who is told of it then.
\ The disk is not looked at again.
\
\ State: one context record, rah. In a job a record of parts is the job's alone.

base @ decimal
require ./region.fs
require ../lib/bytes-used.fs
require ../lib/sha256.fs
require ../lib/span-sha256.fs

rt-open
lf-rt set-current
5 constant ahead-parts
lf-rt-private set-current
begin-structure /parts
  ahead-parts cells +field pa-names      \ Lean Strings, or 0
  ahead-parts cells +field pa-readings   \ region.fs's records, each whole, or 0
  ahead-parts cells +field pa-regions    \ afterwards: the regions made of them, or 0
  ahead-parts cells +field pa-firsts     \ the first part that each may point into
  ahead-parts sha-digest-bytes * +field pa-sums
  field: pa-hash?
  field: pa-next                         \ the records that belong to this file, a chain
end-structure
begin-structure /ah
  /memo +field ah-files                  \ a path's hash -> the record + k
  field: ah-all                          \ the newest record
  field: ah-taken
end-structure
/ah context-record: rah
/parts 8 mod [if] .( region-ahead.fs: a record's address needs 3 zeros) cr abort [then]
: pa-name ( k parts -- addr ) pa-names swap cells + ;
: pa-reading ( k parts -- addr ) pa-readings swap cells + ;
: pa-region ( k parts -- addr ) pa-regions swap cells + ;
: pa-first ( k parts -- addr ) pa-firsts swap cells + ;
: pa-sum ( k parts -- digest ) pa-sums swap sha-digest-bytes * + ;

\ ---- One file, in a job. The listener is the job's own, as its context is.
1 cells context-record: sum-place
: sum-made ( name-addr name-u c-addr u -- ) sum-place @ span-sha256 2drop ;
: reading-of ( k first parts -- rd )
  {: k first parts :}  k parts pa-name @ 0 new-reading {: rd :}
  first parts pa-reading rd rd-before !  k first - rd rd-#before !  rd ;
: sum-wanted ( k parts -- )
  tuck pa-sum sum-place !  pa-hash? @ if ['] sum-made else 0 then bytes-used! ;
lf-rt set-current
: ahead-passed ( code -- ) dup ours? over rt-internal-panic = or if drop else throw then ;
: ahead-read ( k first parts -- flag )
  {: k first parts :}  k parts sum-wanted  first k parts pa-first !
  k first parts reading-of {: rd :}  rd ['] read-parts catch 0 bytes-used!
  ?dup if nip rd discard ahead-passed false else k parts pa-reading ! true then ;
: ahead-root ( k parts -- o | 0 ) pa-reading @ dup if rd-root @ then ;

\ ---- Made ready, in the process.
: ahead-new ( hash? -- parts ) /parts zeroed tuck pa-hash? ! ;
: ahead-file! ( name k parts -- ) pa-name ! ;
lf-rt-private set-current
: reading-gone ( k parts -- ) pa-reading cell-take ?dup if discard then ;
: name-gone ( k parts -- ) pa-name held-go ;
: parts-each ( parts xt -- )   \ xt ( k parts -- )
  {: parts xt :}  ahead-parts 0 ?do i parts xt execute loop ;
: region-made ( k parts -- )
  {: k parts :}  k parts pa-reading cell-take {: rd :}
  rd region-object k parts pa-region !  rd forget ;
: found-by ( k parts -- hash ) pa-name @ string-hash ;
: file-ready ( n k parts -- n' )
  {: k parts :}  k parts pa-reading @ 0= if exit then
  k parts region-made  parts k + k parts found-by 0 rah ah-files memo! ?room  1+ ;
lf-rt set-current
: ahead-refused ( parts -- )
  dup ['] reading-gone parts-each  dup ['] name-gone parts-each  free throw ;
: ahead-taken# ( -- n ) rah ah-taken @ ;

\ ---- Asked for by Lean.
lf-rt-private set-current
: ready-for ( fname -- k parts true | false )
  {: fname :}  fname string-hash 0 rah ah-files memo-or-0 dup 0= if exit then
  dup 7 and swap -8 and {: k parts :}
  fname string-text k parts pa-name @ string-text compare if false exit then
  k parts true ;
\ Whether deps are the regions of the parts that the file was walked with.
: same-before? ( deps k parts -- flag )
  {: deps k parts :}  k parts pa-first @ {: first :}
  deps array-size k first - <> if false exit then
  true  k first - 0 ?do
    deps i array-get-core  first i + parts pa-region @ = and loop ;
: told-of ( k parts -- )
  {: k parts :}  k parts pa-name @ string-text 2dup bytes-wanted
  bytes-asked? if k parts pa-region @ region-size@ k parts pa-sum bytes-summed
  else 2drop then ;
: may-take? ( deps k parts -- flag )
  {: deps k parts :}  bytes-asked? parts pa-hash? @ 0= and if false exit then
  deps k parts same-before? ;
: handed-over ( k parts -- r )
  {: k parts :}  0 k parts found-by 0 rah ah-files memo! drop  1 rah ah-taken +!
  k parts told-of  k parts pa-region @ read-kept ;
: ahead-asked ( fname deps -- r | 0 )
  {: fname deps :}  fname ready-for 0= if 0 exit then
  {: k parts :}  deps k parts may-take? if k parts handed-over else 0 then ;
\ A region that was not handed over goes with its buffer; of the others only our count.
: taken? ( k parts -- flag )
  2dup + -rot found-by 0 rah ah-files memo-or-0 <> ;
: region-left ( k parts -- )
  2dup pa-region @ ?dup 0= if 2drop exit then
  -rot taken? if dec else compacted-region-free dec then ;
: parts-left ( parts -- ) dup ['] region-left parts-each ahead-refused ;
lf-rt set-current
: ahead-left ( -- )
  rah ah-all cell-take begin ?dup while dup pa-next @ swap parts-left repeat
  rah ah-files memo-free  0 regions-asked! ;
' ahead-left context-teardown
: ahead-ready ( parts -- n )
  1 1 rah ah-files memo-once ?room
  ['] ahead-asked regions-asked!  ['] ahead-left runtime-when-marked!
  rah ah-all @ over pa-next !  dup rah ah-all !
  0 swap ['] file-ready parts-each ;
rt-close
base !
