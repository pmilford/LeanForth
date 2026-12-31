\ The module files behind a file's imports, read, hashed and walked by the workers of the
\ job pool (lib/task.fs) before any code of the file or of an import runs (ADR 0041).
\ Lean's own loop asks for each file afterwards and gets what lies ready
\ (rt/region-ahead.fs); whatever does not, it reads itself, and it alone reports.
\
\ Interface (lf-bridge):
\   load-ahead ( imports module? n -- )  what Lean will ask for of a file with these
\       imports (a Lean Array of Import, borrowed) and with or without a `module` header,
\       by n workers; 0: nothing is read ahead. On return no worker runs any more
\   need-mark ( import module? -- char )  what a file with or without a `module` header
\       needs of the module that it imports so, for a line of lines-ahead: that character,
\       then the module's dotted name
\   line-name ( c-addr u -- c-addr' u' )  the dotted name in such a line
\   lines-ahead ( c-addr u n -- )  load-ahead of such lines, of one file or many
\   loaded# ( -- n )  files that were made ready so far; loaded-used# ( -- n ) those of
\       them that Lean, or bridge/module-parts.fs, asked for
\   loaders-most ( -- n )  as many workers as make sense here: the machine's processors
\       (as `check --jobs` counts them); 0 where there are no threads, where Ctrl-C cannot
\       be held (process.fs), with only one processor, or when a hash is wanted and the
\       system makes none (sha256.fs would take minutes)
\
\ One job is one module with all its files, as a part may point into the earlier parts of
\ its own module only (Lean's readModuleDataPartsOfMod). Which modules, and which files of
\ each, is Lean's importModulesCore: need-of says it for one import. Asking for too much
\ costs time, for too little too, and changes nothing else. A file that is refused, or for
\ which there is no memory, is passed over in silence; any other fault in a job, such as a
\ memory fault, ends the load by its THROW.
\
\ Requires a runtime with Lean's code loaded (findOLean gives the paths), and that no
\ other thread runs. State: one context record, la, live during a call but for its count;
\ each job has a context of its own.

base @ decimal
require ../lib/slab.fs
require ../lib/bytes-used.fs
require ../lib/c-heap.fs
require ../lib/process.fs   \ uninterrupted
require ../lib/span-sha256.fs
require ../lib/task.fs
require ../rt/region-ahead.fs
require ./module-parts.fs
require ./recheck.fs

bridge-open
lf-bridge-private set-current
\ ---- What is needed of a module, bits as in Lean's ImportedModule; and private-level:
\ met from a file without a `module` header, for which every import is `import all`.
1 constant need-all  2 constant need-exported  4 constant need-data  8 constant need-ir
16 constant private-level
: of-need? ( need bits -- flag ) and 0<> ;
: needs-all? ( import need -- flag )
  dup private-level of-need? if 2drop true exit then
  need-all of-need? swap 0 import-mark? and ;
: exported? ( import -- flag ) 1 import-mark? ;
: meta? ( import -- flag ) 2 import-mark? ;
: needs-data? ( import need -- flag )
  dup need-data of-need? 0= if 2drop false exit then
  need-all of-need? swap exported? or ;
: needs-ir? ( import need data? -- flag ) rot meta? and swap need-ir of-need? or ;
\ What a module that is needed so needs of one that it imports: 0, nothing.
: need-of ( import need -- need' )   \ (an Import is a name and three flags)
  {: i need :}  i 0 1 3 shaped? 0= if 0 exit then
  i need needs-data? {: data :}  data need-data and  i need needs-all? need-all and or
  i exported? need-exported and need and or  i need data needs-ir? need-ir and or
  dup if need private-level and or then ;
: file-need ( module? -- need )
  if need-exported else private-level then need-all need-data or or ;

\ ---- The modules met, and the jobs.
begin-structure /met
  field: met-path           \ its .olean, a Lean String, or 0
  field: met-need           \ what is known to be needed of it
  field: met-asked          \ and which of need-data and files-ir was given to a job
  field: met-imports        \ its imports, when they are read: a Lean Array, or 0
end-structure
begin-structure /load
  field: load-met           \ the module's number
  field: load-asked         \ need-data, need-ir or both
  field: load-parts         \ rt/region-ahead.fs's record
end-structure
begin-structure /worker
  field: wk-context  /load +field wk-load
end-structure
3 constant loads-each       \ a worker has so many at once: none waits for this process
begin-structure /la
  /memo +field la-names     \ module name -> its number + 1
  /slab +field la-mets      \ /met each
  /slab +field la-loads     \ those that no worker has yet
  /slab +field la-again     \ modules whose imports are to be looked at: numbers
  /slab +field la-workers   \ /worker each
  /slab +field la-jobs      \ the same's jobs, a cell each, for job-wait-any
  field: la-files
  field: la-usual           \ task-workers as it was, while the pool is this file's
end-structure
/la context-record: la
: module@ ( k -- met ) la la-mets slab-at ;
: worker ( k -- worker ) la la-workers slab-at ;

\ ---- In a job: the files of one module. Its record is the job's own.
/load context-record: load-own
: the-parts ( -- parts ) load-own load-parts @ ;
: data-read ( -- )
  0 0 the-parts ahead-read 0= if exit then
  0 the-parts ahead-root dup md-shaped? if module? else drop false then 0= if exit then
  1 0 the-parts ahead-read if 2 0 the-parts ahead-read drop then ;
: ir-read ( -- ) 3 3 the-parts ahead-read if 4 3 the-parts ahead-read drop then ;
: load-run ( -- )
  load-own load-asked @ need-data of-need? if data-read then
  load-own load-asked @ need-ir of-need? if ir-read then ;

\ ---- What is still to be read.
texts-begin
texts+ .olean .olean.server .olean.private .ir.sig .ir
texts-end constant part-endings
: stem ( path -- c-addr u ) string-text s" .olean" nip - 0 max ;
: parts-named ( path -- parts )
  bytes-asked? ahead-new {: path parts :}
  ahead-parts 0 do
    path stem msg-new i part-endings texts-at msg+  i parts ahead-file! loop  parts ;
: load+ ( k asked -- )
  la la-loads slab-claim-one ?room {: it :}  it load-asked !  it load-met ! ;
: asked-of ( need -- asked )
  dup need-data and  swap need-all need-ir or of-need? need-ir and or ;
: ?load+ ( k -- )
  dup module@ {: k m :}  m met-path @ 0= if exit then
  m met-need @ asked-of  m met-asked @ invert and ?dup 0= if exit then
  dup m met-asked +!  k swap load+ ;
: again+ ( k -- ) la la-again slab-push ?room ;
: path-of ( name -- s | 0 )
  counted 0 box module-file dup io-result-is-ok
  if io-result-take-value else dec 0 then ;
: module-met ( name -- k )
  dup path-of {: name path :}  la la-mets slab-claim-one ?room
  dup /met erase  path swap met-path !
  la la-mets slab-count dup name la la-names nmap-number!  1- ;
: module# ( name -- k ) dup la la-names nmap-number ?dup if nip 1- else module-met then ;
: name-met ( need name -- )
  over 0= if 2drop exit then  module# dup module@ {: need k m :}
  m met-need @ need or  dup m met-need @ = if drop exit then  m met-need !
  k ?load+  m met-imports @ if k again+ then ;
: import-met ( need import -- need )
  2dup swap need-of  swap import-of ?dup if name-met else drop then ;
: imports-met ( imports need -- )
  swap dup array-shaped? if ['] import-met array-each else drop then drop ;
: looked-again ( -- )
  begin la la-again slab-count while
    la la-again slab-pop module@ dup met-imports @ swap met-need @ imports-met repeat ;

\ ---- The workers' loads: begun, ended, let go.
: job-place ( j -- addr ) la la-jobs slab-at ;
: load-taken ( worker -- )   \ the newest one still to do
  wk-load {: it :}  la la-loads slab-last it /load move  la la-loads slab-drop
  it load-met @ module@ met-path @ parts-named it load-parts ! ;
: load-begun ( j -- )
  dup worker {: j w :}  w load-taken  w wk-context @ {: own :}
  w wk-load load-own own context-in /load move
  own ['] load-run job-submit if drop w wk-load load-parts @ ahead-refused exit then
  j job-place ! ;
: loads-filled ( -- )
  la la-workers slab-count 0 ?do
    la la-loads slab-count 0= ?leave  i job-place @ 0= if i load-begun then loop ;
\ (As ImportedModule.mainModule?: the .olean's, or, where only the .ir was read, its own.)
: main-root ( parts -- o | 0 )
  {: parts :}  0 parts ahead-root ?dup 0= if 4 parts ahead-root then ;
: root-imports ( parts -- a | 0 )
  main-root dup if dup md-shaped? if md-imports else drop 0 then then ;
: imports-known ( k parts -- )
  root-imports ?dup if over module@ met-imports !  again+ else drop then ;
: load-over ( j -- )
  dup worker wk-load {: j it :}  it load-parts @  j job-place cell-take job-wait
  ?dup if swap ahead-refused ahead-passed exit then
  it load-met @ over imports-known  ahead-ready la la-files +! ;
: load-round ( -- over? )
  looked-again loads-filled  0 job-place la la-workers slab-count job-wait-any
  dup 0< if drop true else load-over false then ;

\ ---- Begun and ended. (A worker's stacks need not be as large as the program's.)
: worker+ ( -- flag )   \ false: no memory for one more
  0 la la-jobs slab-push ?room  0 la la-workers slab-claim-one ?room wk-context !
  context-new if drop la la-workers slab-drop false exit then
  la la-workers slab-last wk-context !  true ;
: slabs-open ( -- )
  1 1 la la-names memo-once ?room  /met la la-mets slab-open ?room
  /load la la-loads slab-open ?room  1 cells la la-again slab-open ?room
  /worker la la-workers slab-open ?room  1 cells la la-jobs slab-open ?room ;
\ (Not for a file whose imports need nothing.)
: workers-begin ( n -- )
  la la-loads slab-count 0= if drop exit then
  task-workers la la-usual !  pool-workers!  true stacks-least!  c-heap-shared drop
  pool-start if exit then
  workers-running loads-each * 0 ?do worker+ 0= ?leave loop ;
\ The pool stopped, and its settings as they were for whoever starts it next.
: workers-end ( -- )
  pool-stop  false stacks-least!  la la-usual cell-take
  ?dup if pool-workers! c-heap-small-steps then ;
: load-dropped ( j -- )
  dup job-place @ 0= if drop exit then
  dup job-place cell-take job-wait drop  worker wk-load load-parts @ ahead-refused ;
: met-gone ( met -- ) met-path held-go ;
: worker-gone ( j -- )
  dup load-dropped  worker wk-context @ ?dup if context-free throw then ;
: load-end ( -- )
  la la-workers slab-count 0 ?do i worker-gone loop  workers-end
  la la-names nmap-free  ['] met-gone la la-mets slab-free-each
  la la-loads slab-free  la la-again slab-free
  la la-workers slab-free  la la-jobs slab-free ;

\ (sha256.fs would hash 7 GB at 70 MB a second.)
: hashes-quick? ( -- flag ) bytes-asked? if system-sha256? else true then ;
: threads-safe? ( -- flag ) task-host task-threads = process-copies? and ;
lf-bridge set-current
: loaded# ( -- n ) la la-files @ ;
: loaded-used# ( -- n ) ahead-taken# ;
: loaders-most ( -- n )
  threads-safe?  task-cores 1 > and if hashes-quick? else false then
  if task-cores else 0 then ;
lf-bridge-private set-current
\ xt ( i*x -- ) meets the first modules, n workers do the rest. Each step is done whole:
\ Ctrl-C in its middle would lose a job or a path. It is heard after each. Whatever stops
\ this, no worker is left behind.
: load-begin ( i*x n xt -- ) swap >r slabs-open execute r> workers-begin ;
: load-all ( i*x n xt -- )
  ['] load-begin uninterrupted  begin ['] load-round uninterrupted until ;
: loading ( i*x n xt -- ) ['] load-all catch ['] load-end uninterrupted throw ;
: workers-of ( n -- n' ) loaders-most min ;
: line-met ( c-addr u -- )
  over c@ bl - {: need :}  1 /string dotted dup need swap name-met dec ;
lf-bridge set-current
: load-ahead ( imports module? n -- )
  workers-of ?dup 0= if 2drop exit then
  swap file-need swap ['] imports-met loading ;
: need-mark ( import module? -- char ) file-need need-of bl + ;
: line-name ( c-addr u -- c-addr' u' ) 1 /string ;
: lines-ahead ( c-addr u n -- )
  workers-of ?dup if [: ['] line-met lines-each ;] loading else 2drop then ;
bridge-close
base !
