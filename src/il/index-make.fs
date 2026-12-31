\ The maker of the index beside the seeds (docs/adr/0036-seed-index.md; the file's form:
\ seed-index.fs). A tool of whoever makes the seeds, run once for each set of them by
\ scripts/make-seeds.sh or by bin/leanforth seeds (cli/seeds.fs). It reads the seeds with
\ the reader of every run (seed-read.fs), so a row's hash and place are what that run will
\ ask for.
\
\ index-make ( xt c-addr u -- outcome ) reads the seeds whose names xt ( k -- c-addr u )
\ gives and writes the file c-addr u, whole or not at all: ok; invalid for a seed that the
\ reader refuses, two names of one hash (a name twice is one case), or an N record of no
\ constant or function with a body before it in its seed, or of one that has an N record;
\ full without room. The seeds are only read.
\ index-folder ( c-addr u -- outcome ) does it for the three seeds in that folder, and
\ made-digest ( -- digest ) is the SHA-256 of the header of the index just written.
\ Example: scripts/make-seeds.sh --index DIR, which runs
\   gforth -m 64M src/il/index-make.fs -e 'next-arg index-command (bye)' DIR
\ State: the context's one record, mk, for the one index that a process makes.

base @ decimal
require ../lib/module.fs
require ../lib/bounds.fs
require ../lib/memo.fs
require ../lib/outcome.fs
require ../lib/slab.fs
require ../lib/sort.fs
require ../lib/span-sha256.fs
require ./seed-index.fs
require ../lib/bytes.fs
require ../lib/context.fs
require ./seed-read.fs

lf-il-private module-open
\ An N record kept until the end of its seed: its declaration's place, its own line's.
begin-structure /late-line  field: line-decl  field: line-at  end-structure
begin-structure /maker
  2 cells +field mk-folder                \ index-command's; maker-begun empties the rest
  /sections +field mk-file
  /seed-mark seeds# * +field mk-marks
  /slab +field mk-rows
  /memo +field mk-names                  \ by a name's hash: its /named
  /slab seeds# * +field mk-others
  /slab +field mk-lines                  \ of the N records
  /sorter +field mk-sorter
  /seed +field mk-seed
  field: mk-arena  field: mk-k           \ the seed being read, its number
  sha-digest-bytes +field mk-digest      \ of the written index's header
  2 cells +field mk-text                 \ and its text, as the file has it
end-structure
/maker context-record: mk
\ What is known of a name: closed? (an L record), the place of its F record plus 1, or 0,
\ and whether an N record names it.
begin-structure /named  field: is-closed  field: is-at  field: is-begun  end-structure
20000000 constant arena-room
: ?room ( outcome -- ) ok? 0= if outcome-full seed-fail then ;
: ?read ( outcome -- ) dup ok? if drop else seed-fail then ;
: others ( -- slab ) mk mk-others mk mk-k @ /slab * + ;
: named-at ( c-addr u -- a-addr ) name-key 0 mk mk-names memo-claim ?room ;

\ ---- One record.
: raw-line ( offset -- c-addr u )   \ with its line feed
  mk mk-text 2@ rot /string 10 before-char 1+ ;
: line-kept ( offset -- ) raw-line others slab-append ?room ;
: record-at ( -- offset ) mk mk-seed seed-offset drop ;
: named-field ( -- c-addr u ) mk mk-seed seed-rest field-next field-decode ?read 2nip ;
: m-closed ( -- ) true named-field named-at is-closed ! ;
: own-name ( -- c-addr u ) mk mk-seed seed-decl @ decl-name @ cell-count ;
: row-new ( -- row ) 1 mk mk-rows slab-claim ?room mk mk-rows slab-at ;
: m-function ( -- )
  own-name named-at {: n :}  n is-at @ ?bad  record-at 1+ n is-at !
  row-new {: row :}  own-name name-key row row-name !
  mk mk-seed seed-hash@ row row-text !
  record-at n is-closed @ mk mk-k @ >place row row-place ! ;
: started ( -- c-addr u )   \ the declaration that the N record names
  mk mk-seed seed-rest field-next 2drop field-next field-decode ?read 2nip ;
: m-start ( -- )
  started named-at {: n :}  n is-at @ 0= n is-begun @ or ?bad  true n is-begun !
  1 mk mk-lines slab-claim ?room mk mk-lines slab-at {: line :}
  n is-at @ line line-decl !  record-at line line-at ! ;
: one-record ( tag -- ) case
    [char] F of m-function endof  [char] L of m-closed endof  [char] Q of endof
    [char] N of m-start endof  record-at line-kept  endcase ;

\ ---- One seed.
: seed-text ( c-addr u -- ) slurp-file mk mk-text 2! ;
: marked ( -- )
  mk mk-marks mk mk-k @ /seed-mark * + {: mark :}
  mk mk-text 2@ dup 0 mark mark-size 2!  mark mark-sum span-sha256 ;
: seed-begun ( -- )
  mk mk-text 2@ mk mk-arena @ mk mk-seed seed-open-copy ?read
  true mk mk-seed seed-skim! ;
: starts-sorted ( -- )
  /late-line ['] sort-unsigned mk mk-sorter sorter-init ?room
  ['] @ mk mk-sorter sorter-key!   \ (line-decl)
  mk mk-lines slab-data mk mk-sorter sort-records ?room ;
: starts-kept ( -- )
  starts-sorted  [: line-at @ line-kept ;] mk mk-lines slab-each  mk mk-lines slab-clear ;
: end-kept ( -- )
  mk mk-seed seed-totals nip  s" end " others slab-append ?room
  swap 0 <# #s #> others slab-append ?room  s"  0 " others slab-append ?room
  0 <# #s #> others slab-append ?room  s\" \n" others slab-append ?room ;
: records-read ( -- )
  begin mk mk-seed seed-record ?read ?dup while one-record repeat ;
: seed-taken ( c-addr u k -- )
  mk mk-k !  1 others slab-open ?room  seed-text marked  seed-begun  0 line-kept
  records-read  starts-kept end-kept
  mk mk-seed seed-close  mk mk-text 2@ drop free throw ;

\ ---- The rows in order, each hash once, and the file.
: rows-sorted ( -- )
  /index-row ['] sort-unsigned mk mk-sorter sorter-init ?room
  ['] @ mk mk-sorter sorter-key!   \ (row-name)
  mk mk-rows slab-data mk mk-sorter sort-records ?room ;
: part+ ( addr unit n i -- ) 1+ mk mk-file sections-add ?read ;
: others+ ( k -- ) mk mk-others over /slab * + slab-data 1 swap 3 roll 2 + part+ ;
: file-begun ( -- )
  mk mk-file sections-init  ['] span-sha256 mk mk-file sections-hasher!
  index-version 0 mk mk-file sections-field! ?read ;
: written ( c-addr u -- outcome )
  file-begun  mk mk-marks /seed-mark seeds# 0 part+
  mk mk-rows slab-data /index-row swap 1 part+  seeds# 0 do i others+ loop
  mk mk-file sections-write ;
: maker-begun ( -- )
  mk mk-file /maker 2 cells - erase
  /index-row mk mk-rows slab-open ?room  /late-line mk mk-lines slab-open ?room
  1 /named 1 cells / mk mk-names memo-init ?room
  arena-room il-arena-new ?room mk mk-arena ! ;
: index-written ( xt c-addr u -- outcome )
  {: xt a u :}  maker-begun  seeds# 0 do i xt execute i seed-taken loop
  rows-sorted a u written ;
: maker-caught ( code -- outcome )   \ (-59: ALLOCATE's, passed to THROW)
  dup -59 = if drop outcome-full else seed-caught then ;
lf-il set-current
: index-make ( xt c-addr u -- outcome )
  ['] index-written catch dup if nip nip nip maker-caught else drop then ;

\ ---- The command.
lf-il-private set-current
: in-folder ( c-addr u -- c-addr' u' )
  {: a u :}  mk mk-folder 2@ {: f n :}  n u + allocate throw {: b :}
  f b n move  a b n + u move  b n u + ;
: seed-in ( k -- c-addr u ) seed-texts texts-at in-folder ;
lf-il set-current
: index-folder ( c-addr u -- outcome )
  mk mk-folder 2!  ['] seed-in seeds# seed-in index-make ;
: made-digest ( -- digest ) mk mk-file mk mk-digest header-digest  mk mk-digest ;
lf-il-private set-current
: known-made? ( -- flag ) made-digest index-pinned sha-digest= ;
: .digest ( digest -- ) pad sha256-hex  pad sha-digest-bytes 2* type ;
: unknown-text ( -- )
  ." this is not the index that LeanForth knows, so no run uses it: other seeds than" cr
  ." pinned Lean's, or a new version (docs/development/SEED.md); its header's SHA-256:" cr
  mk mk-digest .digest cr ;
: seed-sum ( k -- digest ) /seed-mark * mk mk-marks + mark-sum ;
: .strange-seed ( k -- )   \ nothing of a known one
  dup seed-sum over seed-pinned? if drop exit then
  dup seed-texts texts-at 1 /string type ."  is not the known one; its SHA-256: "
  seed-sum .digest cr ;
: made-text ( -- )
  ." seeds.index: " mk mk-rows slab-count . ." functions and constants" cr
  known-made? 0= if unknown-text then  seeds# 0 do i .strange-seed loop ;
lf-il set-current
: index-command ( c-addr u -- status )   \ the index of the seeds in that folder, told
  dup 0= if 2drop ." usage: scripts/make-seeds.sh --index DIR" cr 4 exit then
  index-folder
  dup if ." seeds.index not made: " outcome-text type cr 1 else drop made-text 0 then ;
module-close
base !
