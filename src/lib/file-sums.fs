\ The SHA-256 of every file that a program reads, of the bytes that it uses. A general
\ tool with no Lean knowledge. On the trust boundary of a caller that takes a sum for the
\ one of the bytes that it worked with.
\
\ Three ways, and they give the same sums:
\   1. of the bytes in memory, by the system's own hash (span-sha256.fs);
\   2. without that, by the program sha256sum, asked once for many files at the end. It
\      reads each file a second time, so the system is asked about the file before the
\      caller opens it and again when that program is done: the same file, of the same
\      size, written and changed at the same times, and that time some seconds before the
\      sums were begun, as two changes in one tick of the system's clock look like one. (No
\      program can set the time of the last change, but on ext4 one can exchange blocks
\      without it: plan 9.4.9zzzu.) A file that does not pass before goes way 3; one that
\      does not pass after has no sum;
\   3. of the bytes in memory, by sha256.fs: 65 to 75 MB a second.
\
\ Interface (lf-lib):
\   /sums ( -- bytes )  the record of the words below, of zero bytes at first
\   sums-begin ( sums -- outcome )  no file yet. Then for each file, in this order
\   sums-about ( name-addr name-u sums -- )  it is about to be opened (bytes-wanted!);
\   sums+ ( name-addr name-u c-addr u sums -- )  its bytes, just read (bytes-used!); they
\       may change after this. Neither throws: what goes wrong is told by
\   sums-end ( sums -- flag )  true: every file has its sum
\   sums# ( sums -- n ), sum@ ( k sums -- digest ), sum-file ( k sums -- c-addr u )  the
\       files, in the order of sums+: the sum and the name of the k-th
\   sum-now ( sums -- digest | 0 )  after sums+: the sum of that file, 0 when it is not
\       made yet (way 2) or cannot be
\   sums-cut ( k sums -- )  the files from the k-th on are not counted: they will be read
\       again. Fewer than k is a fault (a THROW, slab.fs's)
\   sums-free ( sums -- )
\
\ Example:
\   create fs /sums allot  fs /sums erase  fs sums-begin drop
\   s" a.txt" fs sums-about  s" a.txt" s" abc" fs sums+
\   create t 64 allot  fs sums-end drop  0 fs sum@ t sha256-hex  t 8 type  fs sums-free
\   \ prints: ba7816bf
\
\ State: the caller's record. Helpers are private in lf-lib-private.

base @ decimal
require ./portability.fs
require ./outcome.fs
require ./bytes.fs
require ./dates.fs
require ./slab.fs
require ./process.fs
require ./shell-word.fs
require ./fields.fs
require ./sha256.fs
require ./span-sha256.fs
require ./module.fs

lf-lib-private module-open
0 constant sum-lost   1 constant sum-known   2 constant sum-asked   \ of the program
4096 constant path-most     \ the longest name that the system takes
begin-structure /sum
  sha-digest-bytes +field sum-digest
  field: sum-state
  field: sum-name-at  field: sum-name-u     \ its name, in sums-names
  /stat +field sum-stat     \ what the system said of it before it was opened
end-structure
lf-lib set-current
begin-structure /sums
lf-lib-private set-current
  /slab +field sums-files   \ /sum each
  /slab +field sums-names
  /slab +field sums-command
  2 cells +field sums-program   \ way 2's, or nothing: another way is taken
  field: sums-since         \ when they were begun, in seconds
  field: sums-fault         \ why a file is missing: an outcome, or 0
  field: sums-stat?         \ the system knows the file about to be opened
  /stat +field sums-stat
  path-most 1+ +field sums-path   \ its name with a zero after it
end-structure

\ ---- What the system says of a file: sums-stat, or false.
: stat-asked? ( c-addr u sums -- flag )
  {: a u sums :}  u path-most > if false exit then
  sums sums-path path-most 1+ erase  a sums sums-path u move
  sums sums-path sums sums-stat true file-stat 0= ;
2 constant clock-doubt      \ seconds
: settled? ( sums -- flag )
  dup sums-stat? @ 0= if drop false exit then
  dup sums-stat stat-mode stat-plain?  over sums-stat stat-changed drop clock-doubt +
  rot sums-since @ < and ;
: sum-program ( -- c-addr u )   \ never by PATH
  s" /usr/bin/sha256sum" 2dup file-opens? ?exit  2drop
  s" /bin/sha256sum" 2dup file-opens? ?exit  drop 0 ;
: system-sums? ( sums -- flag ) s" abc" rot sums-path system-sha256 ;

\ ---- A file more.
: sum-fault ( outcome sums -- )
  sums-fault dup @ if 2drop else ! then ;
: name-kept ( c-addr u sum sums -- outcome )
  {: a u it sums :}  sums sums-names slab-count it sum-name-at !  u it sum-name-u !
  a u sums sums-names slab-append ;
: sum-of ( c-addr u sum sums -- )
  {: a u it sums :}  sums sums-program 2@ nip if sums settled? else false then
  if sums sums-stat it sum-stat /stat move  sum-asked
  else a u it sum-digest span-sha256  sum-known then  it sum-state ! ;
: way-chosen ( sums -- )
  dup system-sums? if s" " else sum-program then rot sums-program 2! ;
lf-lib set-current
: sums-free ( sums -- )
  dup sums-files slab-free  dup sums-names slab-free  dup sums-command slab-free
  /sums erase ;
: sums-begin ( sums -- outcome )
  {: sums :}  sums sums-free  sums way-chosen
  epoch-seconds sums sums-since !
  1 sums sums-names slab-open ?dup if exit then
  1 sums sums-command slab-open ?dup if exit then  /sum sums sums-files slab-open ;
: sums-about ( name-addr name-u sums -- )
  {: sums :}  sums sums-program 2@ nip if sums stat-asked? sums sums-stat? !
  else 2drop then ;
: sums+ ( name-addr name-u c-addr u sums -- )
  {: a u sums :}  sums sums-files slab-claim-one ok-then? if
    {: it :}  it sums name-kept ?dup if sums sum-fault then  a u it sums sum-of
  else sums sum-fault 2drop then  false sums sums-stat? ! ;
: sums# ( sums -- n ) sums-files slab-count ;
: sum@ ( k sums -- digest ) sums-files slab-at sum-digest ;
lf-lib-private set-current
: sum-name ( sum sums -- c-addr u )
  over sum-name-at @ swap sums-names slab-at swap sum-name-u @ ;
lf-lib set-current
: sum-file ( k sums -- c-addr u ) {: sums :} sums sums-files slab-at sums sum-name ;
lf-lib-private set-current

\ ---- The last file; fewer files.
: last-sum ( sums -- sum ) sums-files slab-last ;
lf-lib set-current
: sum-now ( sums -- digest | 0 )
  dup sums-fault @ 0<> over sums# 0= or if drop 0 exit then
  last-sum dup sum-state @ sum-known = if sum-digest else drop 0 then ;
: sums-cut ( k sums -- ) sums-files slab-cut ;
lf-lib-private set-current

\ ---- The program asked: one command for many files.
100000 constant command-most   \ bytes: the system takes 128 KB as one text
: asked? ( k sums -- flag ) sums-files slab-at sum-state @ sum-asked = ;
: command+ ( c-addr u sums -- outcome ) sums-command slab-append ;
: file-word+ ( k sums -- outcome )
  {: sums :}  sums sums-files slab-at sums sum-name sums sums-command shell-word
  ?dup if exit then  s"  " sums command+ ;
: command-begun ( sums -- outcome )
  {: sums :}  sums sums-command slab-clear
  sums sums-program 2@ sums command+ ?dup if exit then  s"  -- " sums command+ ;
\ The files from k on that one command takes, those not asked for passed over.
: batched ( k sums -- k' outcome )
  {: k sums :}  sums command-begun begin
    dup ok?  k sums sums# < and  sums sums-command slab-count command-most < and
  while k sums asked? if drop k sums file-word+ then  k 1+ to k repeat
  k swap ;
: pipe-from ( c-addr u -- fid ior ) r/o open-pipe ;
: answer ( sums -- c-addr u )   \ a new text; an empty one when nothing can be asked
  sums-command slab-data pipe-from if drop 0 allocate throw 0 exit then
  {: fid :}  fid slurp-fid  fid close-pipe 2drop ;
\ (A name that sha256sum writes otherwise, or a file it could not read, has no line.)
: sum-line? ( c-addr u sum sums -- flag )
  {: a u it sums :}  u 66 < if false exit then
  a 66 + u 66 - it sums sum-name compare if false exit then
  a it sum-digest sha-digest-bytes hex>bytes ;
: still-same? ( sum sums -- flag )
  {: it sums :}  it sums sum-name sums stat-asked?
  if sums sums-stat it sum-stat stat-unchanged? else false then ;
: line-taken ( c-addr u k sums -- c-addr' u' )
  {: k sums :}  k sums sums-files slab-at {: it :}
  2dup 10 before-char it sums sum-line? if 10 after-char it sums still-same?
  else false then  if sum-known else sum-lost then it sum-state ! ;
: lines-taken ( c-addr u k k' sums -- )
  {: sums :}  swap ?do i sums asked? if i sums line-taken then loop 2drop ;
: program-asked ( sums -- )
  {: sums :}  0 begin dup sums sums# < while
    dup sums batched if 2drop outcome-full sums sum-fault exit then
    {: k k' :}  sums s" 2>/dev/null </dev/null" rot command+ drop
    sums answer over >r k k' sums lines-taken r> free throw  k' repeat drop ;
: known? ( sums k -- sums flag ) over sums-files slab-at sum-state @ sum-known = ;
lf-lib set-current
: sums-end ( sums -- flag )
  dup sums-program 2@ nip if dup program-asked then
  dup sums-fault @ 0=  over sums# 0 ?do over i known? nip and loop nip ;
module-close
base !
