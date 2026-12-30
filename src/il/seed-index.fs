\ The index beside the seeds (docs/adr/0036-seed-index.md): where each function's text is
\ in the seed files, so that a run reads of a function only when it needs it, and the
\ other records of the seeds, which every run reads. A run takes one index only, the one
\ whose SHA-256 LeanForth itself has (load-indexed.fs): no other can change what Lean's
\ code does. index-make.fs writes it; load-indexed.fs loads by it and only reads it.
\
\ The file: a sectioned file (lib/sections.fs), the version of this form in its field 0:
\   section 0   a /seed-mark for each seed: its size in bytes and the SHA-256 of them
\   section 1   an /index-row for each F record: the hash of its name (murmur64a, seed 0),
\               the hash of its lines (seed-read.fs's seed-hash@) and its place; in the
\               order of the names' hashes, as unsigned numbers, each once
\   section 2.. for each seed its records but for F, L and Q, as a seed's text: its first
\               line, the records in its order but the N records after all others, in the
\               order of their declarations; an end line that counts no F
\ A place: the record's offset in the seed, times 8; 4 more for a closed term (an L record
\ names it); and the seed's number. Cells are as the machine has them: on one with another
\ order of bytes or size of cells the marks fit no seed, and the index is not used.
\
\ seed-files ( -- texts ) the names of the seeds and, as number seeds#, of the index.
\ Words, on a /seed-index record of the caller's:
\   index-open ( c-addr u ix -- why | 0 )  the file read into memory, each section checked
\       by its SHA-256; 0, or why it cannot be used, nothing held then
\   index-why ( why -- c-addr u )  that in words, after "the seeds are read whole: "
\   index-size? ( ud k ix -- flag )  whether seed k (from 0) had that size;
\   index-sum? ( digest k ix -- flag )  and whether its bytes had this SHA-256
\   index-row ( c-addr u ix -- row | 0 )  the row of a name's hash
\   index-others ( k ix -- a-addr u )  the other records of seed k, given to the caller
\       with their block
\   index-header ( ix -- c-addr u )  bytes that name the SHA-256 of every section
\   index-free ( ix -- )
\ Example: how many functions an index has.
\   create ix /seed-index allot
\   s" seeds.index" ix index-open 0= [if] ix index-rows# . [then]
\ State: the caller's record.

base @ decimal
require ../lib/module.fs
require ../lib/bounds.fs
require ../lib/find.fs
require ../lib/hash64.fs
require ../lib/outcome.fs
require ../lib/process.fs
require ../lib/sections.fs
require ../lib/span-sha256.fs
require ../lib/texts.fs
require ./il.fs

lf-il-private module-open
lf-il set-current
3 constant seeds#
\ In the folder of the seeds: theirs, in the order in which they are loaded, and its own.
texts-begin texts+ /init.seed /std.seed /lean.seed /seeds.index
texts-end constant seed-files
begin-structure /seed-mark
  2 cells +field mark-size  sha-digest-bytes +field mark-sum
end-structure
begin-structure /index-row
  field: row-name  field: row-text  field: row-place
end-structure
: >place ( offset closed? k -- x ) swap 4 and or swap 3 lshift or ;
: place-seed ( x -- k ) 3 and ;
: place-closed? ( x -- flag ) 4 and 0<> ;
: place-offset ( x -- ud ) 3 rshift 0 ;
: name-key ( c-addr u -- h ) 0 murmur64a ;

lf-il-private set-current
1 constant index-version
seeds# 2 + constant index-parts
: part-unit ( i -- n )
  case 0 of /seed-mark endof 1 of /index-row endof 1 swap endcase ;
begin-structure /seed-index-record
  /sections +field ix-file
  index-parts cells +field ix-parts   \ each an ALLOCATEd block, or 0
  field: ix-rows#
  field: ix-key                       \ of the name looked for
end-structure
: ix-part ( i ix -- a-addr ) ix-parts swap cells + ;
: part-size ( i ix -- u ) ix-file sections-info nip nip nip ;

lf-il set-current
/seed-index-record constant /seed-index
1 constant why-missing  2 constant why-damaged  3 constant why-other-form
4 constant why-other-seeds  5 constant why-no-room
6 constant why-unknown
lf-il-private set-current
texts-begin
  s" there is no index beside them" text,
  s" the index beside them is damaged" text,
  s" the index beside them is of a form that this LeanForth does not read" text,
  s" the index beside them was made of other seeds" text,
  s" there is no room for the index beside them" text,
  s" the index beside them is not the one that this LeanForth knows" text,
texts-end constant index-whys
\ (Unsupported: another version of the container, or the other order of bytes.)
: outcome-why ( outcome -- why | 0 ) case
    outcome-ok of 0 endof  outcome-full of why-no-room endof
    outcome-unsupported of why-other-form endof  why-damaged swap endcase ;
: file-opened ( c-addr u ix -- why | 0 )
  ix-file {: a u sf :}  a u file-opens? 0= if why-missing exit then
  sf sections-init  ['] span-sha256 sf sections-hasher!
  a u sf sections-open outcome-why ;
: part-right? ( ix i -- ix flag )
  2dup swap ix-file sections-info 2drop rot tuck part-unit = -rot 1+ = and ;
: form-right? ( ix -- flag )
  dup ix-file sections-count index-parts <> if drop false exit then
  0 over ix-file sections-field@ drop index-version <> if drop false exit then
  index-parts ['] part-right? count-index index-parts = ;
: part-read ( i ix -- why | 0 )
  {: i ix :}  i ix part-size {: u :}
  u 1 max allocate if drop why-no-room exit then  dup i ix ix-part !
  u i ix ix-file sections-read outcome-why ;
: parts-read ( ix -- why | 0 )
  index-parts 0 do i over part-read ?dup if nip unloop exit then loop drop 0 ;
: marks-right? ( ix -- flag ) 0 swap part-size /seed-mark seeds# * = ;
: rows-counted ( ix -- ) 1 over part-size /index-row / swap ix-rows# ! ;
: index-read ( c-addr u ix -- why | 0 )
  dup >r file-opened r> swap ?dup if nip exit then
  dup form-right? 0= if drop why-other-form exit then
  dup marks-right? 0= if drop why-other-form exit then
  dup rows-counted parts-read ;
: file-shut ( ix -- ) ix-file sections-close drop ;
: ix-row ( n ix -- row ) 1 swap ix-part @ swap /index-row * + ;
\ Whether the n-th row is at the name looked for or after it.
: row-from? ( ix n -- ix flag )
  over ix-row row-name @ over ix-key @ u< 0= ;
: index-mark ( k ix -- mark ) 0 swap ix-part @ swap /seed-mark * + ;

lf-il set-current
: index-free ( ix -- )
  index-parts 0 do i over ix-part heap-release loop drop ;
: index-why ( why -- c-addr u ) 1- index-whys texts-at ;
: index-open ( c-addr u ix -- why | 0 )
  dup /seed-index erase  dup >r index-read  r@ file-shut
  dup if r@ index-free then r> drop ;
: index-header ( ix -- c-addr u ) ix-file sections-header ;
: index-rows# ( ix -- n ) ix-rows# @ ;
: index-size? ( ud k ix -- flag ) index-mark mark-size 2@ d= ;
: index-sum? ( digest k ix -- flag )
  index-mark mark-sum sha-digest-bytes tuck compare 0= ;
: index-row ( c-addr u ix -- row | 0 )
  {: ix :}  name-key ix ix-key !
  ix dup index-rows# ['] row-from? find-sorted {: n :}
  n ix index-rows# = if 0 exit then
  n ix ix-row dup row-name @ ix ix-key @ <> if drop 0 then ;
: index-others ( k ix -- a-addr u ) swap 2 + swap 2dup part-size >r ix-part cell-take r> ;
module-close
base !
