\ Kept proofs in a run of elab (ADR 0029): whose rows may be believed, where the file that
\ keeps them lies, and when it is read and written. Only the process that runs no code of
\ a Lean file does either; it reads the file before such code starts.
\
\ Whose rows: one SHA-256 over all that LeanForth is made of, each of its source files
\ that Gforth has loaded and its start scripts (rested-on.fs), the seeds, and Gforth's
\ program and image. A file of another LeanForth is not used. When a source file was
\ changed after this process began, or one of these cannot be read, no rows are read or
\ written: what was hashed need not be what is running.
\
\ Where: the file that LEANFORTH_KEPT names, else leanforth/kept-HASH.bin in
\ XDG_CACHE_HOME or ~/.cache, HASH the first 12 digits of that number. The code of a file
\ cannot write there (kept-closed.fs).
\
\ Words (lf-bridge-private, for cli/elab-all.fs and elab-kept.fs), in this order:
\   keeping-begun ( -- )  before the seeds are loaded
\   keeping-ready ( -- )  after; kept-placed ( -- )  then kept-path is known
\   modules-begun ( believe? -- )  reads the file, before any code of a Lean file runs;
\       then the modules of the run are read. True: what it calls good is not looked at
\       (parts-known.fs)
\   modules-ended ( -- flag )  they are read. False: that list was wrong. The file is out
\       of its place then, and no verdict may follow; doubted-text ( -- s )  says so
\   rows-ready ( -- )  the rows of what it read put, when the modules are in their index
\   keeping-ended ( -- )  the rows of this run written; a run that goes on does it when
\   saving-due? ( -- flag )  the last time is a minute ago
\   keeping? ( -- flag )  proofs can be kept in this run
\   unwritten-why ( -- c-addr u )  why the rows were not written, or an empty text
\   unread-why ( -- c-addr u )  why no proof of an earlier run is used, or an empty text:
\       also when this run's own rows are (kept-why is empty then: a list of files)
\   kept-path ( -- c-addr u )  the file
\ State: one context record, kr, and those of rested-on.fs, kept.fs and kept-store.fs.

base @ decimal
require ../lib/bytes-used.fs
require ../lib/dates.fs
require ../lib/file-sums.fs
require ../lib/proc-status.fs
require ../lib/process.fs
require ../bridge/kept-store.fs
require ../rt/region-map.fs
require ./kept-closed.fs
require ./parts-known.fs
require ./rested-on.fs

bridge-open
lf-bridge-private set-current
begin-structure /kr
  sha-digest-bytes +field kr-own
  field: kr-known           \ true: that is whose rows they are
  2 cells +field kr-why     \ else why not
  /sums +field kr-sums      \ of the module files
  field: kr-path            \ a String, or 0
  2 cells +field kr-not-kept
  2 cells +field kr-unread  \ why no proof of an earlier run is used, or an empty text
  field: kr-saved           \ when they were written last, by steady-us
end-structure
/kr context-record: kr
: kr-free ( -- ) kr kr-sums sums-free  kr kr-path held-go  kr /kr erase ;
' kr-free context-teardown
: keeping? ( -- flag ) kr kr-known @ ;
: unwritten-why ( -- c-addr u ) kr kr-not-kept 2@ ;
: unread-why ( -- c-addr u ) kr kr-unread 2@ ;
: kept-path ( -- c-addr u ) kr kr-path @ ?dup if string-text else s" " then ;
: rows-unread ( c-addr u -- ) 2dup kr kr-unread 2!  kept-off ;
\ This run neither reads nor writes rows.
: keeping-off ( c-addr u -- )
  false kr kr-known !  2dup kr kr-not-kept 2!  rows-unread ;

: saved-now ( -- ) steady-us kr kr-saved ! ;

\ ---- Whose rows.
2 constant start-doubt        \ seconds
\ The second in which this process began, by the clock of the files' times, or false.
: process-second ( -- sec true | false )
  process-age dup if drop epoch-seconds swap - start-doubt - true then ;
: changed-after? ( sec c-addr u -- sec flag )   \ also one that the system does not know
  {: | st[ /stat ] :}  st[ true name-stat
  if true else dup st[ stat-changed drop > 0= then ;
: source-late? ( sec -- flag )
  false swap [: ( flag sec c-addr u -- flag' sec )
    2dup below-own? if changed-after? rot or swap else 2drop then ;] loaded-each drop ;
\ When it is not known when the process began, the source counts as changed.
: source-unsure? ( sec true | false -- flag ) if source-late? else true then ;
: gforth+ ( program? -- flag )   \ false: it cannot be read
  gforth-file 2dup s" unknown" compare 0<> -rot hash+ ;
: own-made ( -- flag )
  code-mode-name hash+  true gforth+ false gforth+ and  rs rs-fault @ 0= and
  rs rs-hashes slab-data kr kr-own span-sha256 ;
: keeping-begun ( -- ) rested-begin rested-own ;
: late-text ( -- c-addr u ) s" LeanForth's own source was changed while it was starting" ;
: own-ready ( -- )
  own-made 0= if s" LeanForth's own files cannot all be read" keeping-off then ;
: keeping-ready ( -- )
  rested-end  true kr kr-known !
  process-second source-unsure? if late-text keeping-off else own-ready then ;

\ ---- Where.
12 constant name-digits
: own-hex ( -- c-addr u ) kr kr-own rs rs-hex sha256-hex  rs rs-hex name-digits ;
: made-path ( -- s | 0 )
  kept-named dup if msg-new exit then 2drop
  kept-folder dup if s" /kept-" msg+ own-hex msg+ s" .bin" msg+ then ;
: path-found ( -- )
  made-path dup kr kr-path !
  0= if s" there is no HOME folder to keep them in" keeping-off then ;

\ ---- The module files, hashed as they are read, and the rows for them.
: module-about ( name-addr name-u -- ) kr kr-sums sums-about ;
: module-read ( name-addr name-u c-addr u -- ) kr kr-sums sums+ ;
: kept-placed ( -- ) keeping? if path-found then ;
: modules-begun ( believe? -- )
  keeping? 0= if drop exit then  kept-path kr kr-own kept-fetch
  kr kr-sums sums-begin ok? 0= if drop s" no memory" keeping-off exit then
  kr kr-sums parts-on  ['] module-about bytes-wanted!  ['] module-read bytes-used! ;
: ?sums-whole ( flag -- )
  0= if s" a module file was refused, or changed while it was read" keeping-off then ;
\ The file with a wrong list is kept for whoever wants to look, under another name.
: doubted-name ( -- c-addr u ) kept-path s" .doubted" s+ ;
: put-aside ( -- ior ) kept-path doubted-name rename-file ;
: where-now+ ( s -- s' )
  put-aside if s" Delete " msg+ kept-path msg+ else
  s" The list is now " msg+ doubted-name msg+ then ;
: doubted-text ( -- s )
  s" the list of module files found good was wrong about " msg-new
  parts-doubted string-text msg+  s" : nothing counts. " msg+
  where-now+  s" ; run again, and please report it" msg+ ;
: modules-ended ( -- flag )
  parts-off  0 bytes-used!  0 bytes-wanted!  keeping? 0= if exit then
  saved-now  kr kr-sums sums-end ?sums-whole ;
: rows-taken-in ( -- )
  today kept-day!  kept-taken dup if rows-unread exit then 2drop
  kept-any? if kept-on then ;
: rows-ready ( -- )
  keeping? if kr kr-sums kept-keys ?sums-whole then  kr kr-sums sums-free
  keeping? if rows-taken-in else kept-dropped then ;
\ (No row may rest on a module file that changed while it was mapped: ADR 0038.)
: ?files-as-read ( -- )
  regions-same? 0= if s" a module file changed while it was in use" keeping-off then ;
: keeping-ended ( -- )
  keeping? if ?files-as-read then  keeping? 0= if exit then
  kept-path kr kr-own parts-good kept-write kr kr-not-kept 2!  saved-now ;
60000000 constant save-every  \ microseconds
: saving-due? ( -- flag )
  keeping? if steady-us kr kr-saved @ - save-every < 0= else false then ;
bridge-close
base !
