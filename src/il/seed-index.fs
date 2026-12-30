\ The index beside the seeds (docs/adr/0036-seed-index.md): where each function's text is
\ in the seed files, so that a run reads of a function only when it needs it, and the
\ other records of the seeds, which every run reads. A run takes one index only, the one
\ whose header has the SHA-256 that LeanForth itself has, index-pinned: no other can
\ change what Lean's code does. index-make.fs writes it; load-indexed.fs loads by it and
\ only reads it.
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
\ seed-texts ( -- texts ) the names of the seeds and, as number seeds#, of the index.
\ Words, on a /seed-index record of the caller's:
\   index-open ( c-addr u digest ix -- why | 0 )  the file read into memory: first its
\       header, which must have the SHA-256 digest and fixes the sizes of all sections,
\       then each section, checked by its SHA-256; 0, or why it cannot be used, nothing
\       held then
\   index-why ( why -- c-addr u )  that in words, after "the seeds are read whole: "
\   index-size? ( ud k ix -- flag )  whether seed k (from 0) had that size;
\   index-sum? ( digest k ix -- flag )  and whether its bytes had this SHA-256
\   index-row ( c-addr u ix -- row | 0 )  the row of a name's hash, which another name can
\       have too
\   index-others ( k ix -- a-addr u )  the other records of seed k, given to the caller
\       with their block
\   index-free ( ix -- )
\   header-digest ( sf digest -- )  the SHA-256 of a sectioned file's header, which has
\       that of every section
\   index-pinned ( -- digest )  that of the one index that LeanForth knows
\ Example: how many functions an index has.
\   create ix /seed-index allot
\   s" seeds.index" index-pinned ix index-open 0= [if] ix index-rows# . [then]
\ State: the caller's record. (index-pinned is written once, while this file loads.)

base @ decimal
require ../lib/module.fs
require ../lib/bounds.fs
require ../lib/bits.fs
require ../lib/fields.fs
require ../lib/find.fs
require ../lib/hash64.fs
require ../lib/outcome.fs
require ../lib/partial.fs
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
texts-end constant seed-texts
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

\ The index of pinned Lean's three seeds (docs/development/SEED.md): the SHA-256 of its
\ header. scripts/make-seeds.sh --index makes that index again, byte for byte.
align here sha-digest-bytes allot constant index-pinned
s" 04a191f5bef66cff9c9985c3ed06b0e8fb7994c8871fd3f87c0ee0a13946b54d"
sha-digest-bytes 2* = 0= throw  index-pinned sha-digest-bytes hex>bytes 0= throw
: header-digest ( sf digest -- ) >r sections-header r> span-sha256 ;

lf-il-private set-current
1 constant index-version
seeds# 2 + constant index-parts
: part-unit ( i -- n )
  case 0 of /seed-mark endof 1 of /index-row endof 1 swap endcase ;
begin-structure /seed-index-record
  /sections +field ix-file
  index-parts cells +field ix-parts   \ each an ALLOCATEd block, or 0
  field: ix-rows#
  sha-digest-bytes +field ix-digest   \ of the header that was read
end-structure
: ix-part ( i ix -- a-addr ) ix-parts swap cells + ;
: part-size ( i ix -- u ) ix-file sections-info nip nip nip ;

lf-il set-current
/seed-index-record constant /seed-index
1 constant why-missing  2 constant why-damaged  3 constant why-other-form
4 constant why-other-seeds  5 constant why-no-room
6 constant why-unknown  7 constant why-no-file
lf-il-private set-current
texts-begin
  s" there is no index beside them; scripts/make-seeds.sh --index DIR makes it" text,
  s" the index beside them is damaged" text,
  s" the index beside them is of a form that this LeanForth does not read" text,
  s" they are not the ones this index was made from, which are those of pinned Lean" text,
  s" there is no room for the index beside them" text,
  s" the index beside them is not the one that this LeanForth knows" text,
  s" what has the name of the index beside them is not a file" text,
texts-end constant index-whys
\ (Unsupported: another version of the container, or the other order of bytes.)
: outcome-why ( outcome -- why | 0 ) case
    outcome-ok of 0 endof  outcome-full of why-no-room endof
    outcome-unsupported of why-other-form endof  why-damaged swap endcase ;
: header-right? ( digest ix -- flag )
  dup ix-file over ix-digest header-digest
  ix-digest sha-digest-bytes tuck compare 0= ;
: opened-right ( digest c-addr u ix -- why | 0 )
  {: d a u ix :}  a u ix ix-file sections-open outcome-why ?dup if exit then
  d ix header-right? if 0 else why-unknown then ;
\ (A pipe that nobody writes to would never open.)
: file-opened ( c-addr u digest ix -- why | 0 )
  {: a u d ix :}  a u stream? if why-no-file exit then
  a u file-opens? 0= if why-missing exit then
  ix ix-file sections-init  ['] span-sha256 ix ix-file sections-hasher!
  d a u ix opened-right ;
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
: index-read ( c-addr u digest ix -- why | 0 )
  dup >r file-opened r> swap ?dup if nip exit then
  dup form-right? 0= if drop why-other-form exit then
  dup marks-right? 0= if drop why-other-form exit then
  dup rows-counted parts-read ;
: file-shut ( ix -- ) ix-file sections-close drop ;
: ix-row ( n ix -- row ) 1 swap ix-part @ swap /index-row * + ;
\ Whether the n-th row is before a name's hash.
: row-below? ( h ix n -- h ix flag ) over ix-row row-name @ 2 pick u< ;
: index-mark ( k ix -- mark ) 0 swap ix-part @ swap /seed-mark * + ;

lf-il set-current
: index-free ( ix -- )
  index-parts 0 do i over ix-part heap-release loop drop ;
: index-why ( why -- c-addr u ) 1- index-whys texts-at ;
: index-open ( c-addr u digest ix -- why | 0 )
  dup /seed-index erase  dup >r index-read  r@ file-shut
  dup if r@ index-free then r> drop ;
: index-rows# ( ix -- n ) ix-rows# @ ;
: index-size? ( ud k ix -- flag ) index-mark mark-size 2@ d= ;
: index-sum? ( digest k ix -- flag )
  index-mark mark-sum sha-digest-bytes tuck compare 0= ;
: index-row ( c-addr u ix -- row | 0 )
  {: ix :}  name-key  ix 0 over index-rows# ['] row-below? lower-bound nip {: h n :}
  n ix index-rows# = if 0 exit then
  n ix ix-row dup row-name @ h <> if drop 0 then ;
: index-others ( k ix -- a-addr u ) swap 2 + swap 2dup part-size >r ix-part cell-take r> ;
module-close
base !
