\ The folder that a run writes its files to, one after another while the code of other
\ Lean files runs (`build`, and `elab --all` or `convert --all` with -o): closed to that
\ code. A file accepted and written before could be replaced by it, and the report would
\ vouch for what is not there any more. The folder is known by its identity (device and
\ inode), never by a text: P/../P/out leads to P/out.
\
\ Words (lf-bridge-private):
\   folder-held ( c-addr u -- flag )  that folder is closed from now on, beside any that
\       is already (a list can have one for module files and one for texts); false: there
\       is none, or the system cannot be asked (Gforth 0.7.3): it is not closed then
\   any-shut? ( -- flag )  there is one   shuts# ( -- n )  how many
\   shut-name ( k -- c-addr u )  the k-th, as it was given
\   in-shut? ( c-addr u -- flag )  the name is, or goes by, such a folder: itself and all
\       below it, there or not. Also true when there is no memory to find out
\   writes-shut? ( c-addr u -- flag )  for rt/io.fs's io-closed!: that; or the name is of
\       a folder or a link by which one comes to it: with another in its place other
\       files would lie under these names; or it is a kept proof's (kept-closed.fs)
\   folder-same? ( c-addr u -- flag )  the name leads to such a folder now
\   shut-stands? ( -- flag )  the name that each had at first still leads to it
\
\ What is not stopped: another program; a file's machine code of its own; a second name
\ of a file (hard link) from before the run. So a run that vouches for the files at its
\ end reads them again (cli/build.fs).
\ Example (cli/build.fs):
\   s" out" folder-held drop  s" x/../out/A.olean" in-shut? .   \ prints: -1
\ State: one context record, sf.

base @ decimal
require ../lib/process.fs
require ../lib/slab.fs
require ../lib/ways.fs
require ./kept-closed.fs

bridge-open
lf-bridge-private set-current
begin-structure /shut
  field: sh-name            \ as it was given, a String
  /stat +field sh-stat
end-structure
begin-structure /sf
  /slab +field sf-shuts     \ /shut each
end-structure
/sf context-record: sf
: shut-go ( shut -- ) sh-name held-go ;
: sf-free ( -- ) ['] shut-go sf sf-shuts slab-free-each ;
' sf-free context-teardown
: shut ( k -- a-addr ) sf sf-shuts slab-at ;
: shuts# ( -- n ) sf sf-shuts slab-count ;
: shut-name ( k -- c-addr u ) shut sh-name @ string-text ;
: any-shut? ( -- flag ) shuts# 0<> ;
: stat-shut? ( st k -- st flag ) shut sh-stat over stat-same? ;
: folder-same? ( c-addr u -- flag )
  {: | st[ /stat ] :}  any-shut? 0= if 2drop false exit then
  st[ true name-stat if false exit then  st[ shuts# ['] stat-shut? any? nip ;
: shut+ ( s st -- )
  {: s st :}  sf sf-shuts slab-live? 0= if /shut sf sf-shuts slab-open ?room then
  sf sf-shuts slab-claim-one ?room  s over sh-name !  st swap sh-stat /stat move ;
: folder-held ( c-addr u -- flag )
  {: a u | st[ /stat ] :}  a u st[ true name-stat if false exit then
  st[ stat-mode stat-folder? dup if a u msg-new st[ shut+ then ;
: moved? ( k -- flag )
  {: k | st[ /stat ] :}  k shut-name st[ true name-stat
  if true else st[ k shut sh-stat stat-same? 0= then ;
: shut-stands? ( -- flag ) any-shut? if shuts# ['] moved? any? 0= else false then ;
: in-shut? ( c-addr u -- flag )
  any-shut? if plain-name ['] folder-same? way-any? else 2drop false then ;
: on-way-to? ( c-addr u k -- c-addr u flag ) shut-name on-way? ;
: to-shut? ( c-addr u -- flag )   \ (kept-closed.fs's leads-there?)
  any-shut? if plain-name shuts# ['] on-way-to? any? nip nip else 2drop false then ;
: writes-shut? ( c-addr u -- flag )
  2dup kept-closed? if 2drop true exit then
  2dup in-shut? if 2drop true else to-shut? then ;
bridge-close
base !
