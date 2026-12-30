\ The folder that a run writes its files to, one after another while the code of other
\ Lean files runs (`build`, and `elab --all` or `convert --all` with -o): closed to that
\ code. A file accepted and written before could be replaced by it, and the report would
\ vouch for what is not there any more. The folder is known by its identity (device and
\ inode), never by a text: P/../P/out leads to P/out.
\
\ Words (lf-bridge-private):
\   folder-held ( c-addr u -- flag )  that folder is the one from now on; false: there is
\       none, or the system cannot be asked (Gforth 0.7.3): nothing is closed then
\   any-shut? ( -- flag )  there is one
\   in-shut? ( c-addr u -- flag )  the name is, or goes by, that folder: itself and all
\       below it, there or not. Also true when there is no memory to find out
\   writes-shut? ( c-addr u -- flag )  for rt/io.fs's io-closed!: that; or the name is of
\       a folder or a link by which one comes to it: with another in its place other
\       files would lie under these names; or it is a kept proof's (kept-closed.fs)
\   folder-same? ( c-addr u -- flag )  the name leads to that folder now
\   shut-stands? ( -- flag )  the name that it had at first still does
\
\ What is not stopped: another program; a file's machine code of its own; a second name
\ of a file (hard link) from before the run. So a run that vouches for the files at its
\ end reads them again (cli/build.fs).
\ Example (cli/build.fs):
\   s" out" folder-held drop  s" x/../out/A.olean" in-shut? .   \ prints: -1
\ State: one context record, sf.

base @ decimal
require ../lib/process.fs
require ../lib/ways.fs
require ./kept-closed.fs

bridge-open
lf-bridge-private set-current
begin-structure /sf
  field: sf-name            \ as it was given, a String, or 0
  /stat +field sf-stat
end-structure
/sf context-record: sf
: sf-free ( -- ) sf sf-name held-go ;
' sf-free context-teardown
: shut-name ( -- c-addr u ) sf sf-name @ string-text ;
: any-shut? ( -- flag ) sf sf-name @ 0<> ;
: folder-same? ( c-addr u -- flag )
  {: | st[ /stat ] :}  any-shut? 0= if 2drop false exit then
  st[ true name-stat if false else st[ sf sf-stat stat-same? then ;
: folder-held ( c-addr u -- flag )
  sf-free  2dup sf sf-stat true name-stat if 2drop false exit then
  sf sf-stat stat-mode stat-folder? dup if -rot msg-new sf sf-name ! else nip nip then ;
: shut-stands? ( -- flag ) any-shut? if shut-name folder-same? else false then ;
: in-shut? ( c-addr u -- flag )
  any-shut? if plain-name ['] folder-same? way-any? else 2drop false then ;
: to-shut? ( c-addr u -- flag )   \ (kept-closed.fs's leads-there?)
  any-shut? if plain-name shut-name on-way? nip nip else 2drop false then ;
: writes-shut? ( c-addr u -- flag )
  2dup kept-closed? if 2drop true exit then
  2dup in-shut? if 2drop true else to-shut? then ;
bridge-close
base !
