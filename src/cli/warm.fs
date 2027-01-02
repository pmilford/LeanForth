\ bin/leanforth warm START.lean (docs/user/WARM.md; ADR 0035): one attempt after the other
\ over the imports of START.lean, which are loaded once. A request comes in as a line, an
\ answer goes out as a line of JSON (schemas/warm-0.1.schema.json).
\
\ Three kinds of processes. This one is clean: it runs no code of an attempt nor of an
\ import, speaks with whoever asks, and holds the module files, the seeds and the kept
\ proofs. The waiting process (warm-attempt.fs) has made the imports and runs each attempt
\ in a copy of itself. What that hands over is checked in a copy of this process, by
\ elab-all.fs's second half of a check: status and report are those of elab --kept.
\ An attempt that goes on from an earlier one runs beside what that one's code left. So it
\ gives quick answers alone: an error, at once. When it met none, the answer is that of a
\ run of the same text from the start file, begun beside it (--jobs 2 or more) or then:
\ `accepted`, with the status 0, is never said of another (answer-code).
\ The two ways to the asker are open in this process alone: every copy closes them
\ (lib/copies.fs), so no code of an attempt can write an answer or ask in its place.
\
\ Entry: warm-run ( -- n ), the exit status of bin/leanforth warm: 0 when the input ended
\ or `end` was asked for, else why it ended (elab's codes), 130 after Ctrl-C.
\ State: one context record, wm, and elab-all.fs's, whose item 0 is the start file and
\ whose item 1 the attempt.

base @ decimal
require ../lib/fd-lines.fs
require ./elab-kept.fs
require ./warm-attempt.fs
require ./warm-request.fs

bridge-open
lf-bridge-private set-current
1 22 lshift constant line-most     \ bytes of a request
begin-structure /wm
  field: wm-out             \ the way to the asker
  /fd-lines +field wm-lines
  /slab +field wm-files     \ a /stat for each module file, as it was when it was read
  field: wm-changed         \ true: one of them is another now
  field: wm-attempts        \ how many were tried
  field: wm-failed          \ true: the start file's own answer was given
  field: wm-told            \ the item that an answer is of: 1, or 0 for the start file
  sha-digest-bytes +field wm-sum   64 +field wm-hex
  /slab +field wm-bases   \ the ids, Strings, of the attempts that can be gone on from:
                          \ each from the one before it, the first from the start file
  0 +field wm-attempt     \ from here to the end: of one attempt, cleared before each
  field: wm-elaborate   field: wm-check   \ milliseconds
  field: wm-steps         \ how many of them the run goes on from that is the answer
  field: wm-went          \ and the attempt's first run
  field: wm-after         \ the id of the attempt that it went on from, a String, or 0
  field: wm-goable        \ true: later attempts can go on from this one
  field: wm-again         \ true: the answer is of the second run, alone
  field: wm-differs       \ true: Lean reports errors in that one and did not in the first
  field: wm-beside        \ true: that one was begun beside the first
  field: wm-first   field: wm-first-spent   \ milliseconds, microseconds of the first
  field: wm-earlier       \ milliseconds of the attempt before the item's own begin
  field: wm-judged        \ true: a clean process has checked what the attempt declares
  field: wm-unproved   field: wm-checked   field: wm-kept    \ of the report
  field: wm-declared      \ the declarations and examples that the kernel accepted
  2 cells +field wm-from   2 cells +field wm-to
end-structure
/wm context-record: wm
: bases-cut ( n -- )   \ all but the first n are gone
  begin dup wm wm-bases slab-count < while
    wm wm-bases slab-pop dec repeat drop ;
: wm-free ( -- )
  0 bases-cut  wm wm-bases slab-free  wm wm-after held-go
  wm wm-lines fd-lines-end  wm wm-files slab-free  wm /wm erase ;
' wm-free context-teardown

\ ---- The two ways.
\ They get other numbers; under theirs is an empty input and standard error, where what
\ this process prints by mistake is no answer.
: ways-apart ( -- )
  pipe-open 0= throw {: r w :}
  0 r fd-onto 0= throw  1 w fd-onto 0= throw  w wm wm-out !
  input-none 0= throw  2 1 fd-onto 0= throw
  r line-most wm wm-lines fd-lines-begin ;
\ A text out, and a line feed; false: nobody reads any more.
: line-out ( c-addr u -- flag )
  wm wm-out @ fd-write-all  s\" \n" wm wm-out @ fd-write-all and ;

\ ---- An answer.
: warm-begun ( status-addr status-u -- )
  bytes-new ['] byte+ jl jw-start jl jw-open-object
  s" leanforth-warm" s" format" jl-text  s" 0.1" s" version" jl-text
  seeds-word s" seeds" jl-text
  rq rq-id @ ?dup if string-text s" id" jl-text then  s" status" jl-text ;
: warm-ended ( -- flag )   \ false: nobody reads, or it is no JSON text
  jl jw-close-object jl jw-end ok? if bytes$ line-out else false then ;
: told-short ( reason-addr reason-u code status-addr status-u -- flag )
  warm-begun s" code" jl-n s" reason" jl-text warm-ended ;
: line-refused ( reason-addr reason-u -- flag )
  exit-malformed s" line-refused" told-short ;

\ The file that the answer is of: the attempt, or the start file when that fails.
: this ( -- item ) wm wm-told @ item ;

\ ---- The report of its check, read for what the answer says of it.
: report-of ( -- index true | false )   \ of the array in the record
  this it-record @ string-of seen-json json-parse ok?
  if c" report" 0 seen-json json-find else false then ;
: last-line ( index -- index' ) 0 ['] nip rot seen-json json-each ;   \ (there is one)
: said-u ( key line -- u )
  seen-json json-find if seen-json json-u 0= if 0 then else 0 then ;
: said-text ( key line a-addr -- )
  >r seen-json json-find if seen-json json-string-of 0= if 0 0 then else 0 0 then r> 2! ;
: declared-read ( line -- )
  {: line :}  c" accepted" line said-u  c" acceptedWithSeeds" line said-u +
  wm wm-declared ! ;
: report-read ( index -- )
  last-line {: line :}  c" stopped" line seen-json json-has? 0= wm wm-judged !
  c" notProved" line said-u wm wm-unproved !  line declared-read
  c" importedKept" line said-u wm wm-kept !  c" keptFrom" line wm wm-from said-text
  c" importedChecked" line said-u wm wm-checked !  c" keptTo" line wm wm-to said-text ;

\ ---- The words for what elab's status says, and one more: an attempt with status 0 of
\ which something is not proved (it rests on `sorry` or an axiom) is never "accepted".
texts-begin
texts+ accepted rejected undecided limit malformed fault not-proved
texts-end constant warm-words
\ All of it accepted and proved, but Lean's code was not the known one (ADR 0040): words
\ of their own, as the statement may be another one than the text's.
: taken-status? ( status -- flag ) dup 0= swap exit-not-proved = or ;
: seeds-yes? ( status -- flag )
  taken-status? seeds-strange? and  wm wm-unproved @ 0= and ;
: strange-word ( -- c-addr u )
  el el-seeds-are @ seeds-own = if s" accepted-own-seeds"
  else s" accepted-other-seeds" then ;
: warm-word ( code -- c-addr u )
  dup seeds-yes? if drop strange-word exit then
  dup 0= wm wm-unproved @ 0<> and if drop exit-not-proved then
  dup exit-not-proved > if drop exit-fault then  warm-words texts-at ;
\ (A start file that comes to its end here has failed, whatever its status.)
: this-word ( code -- c-addr u )
  wm wm-told @ if warm-word else drop s" start-failed" then ;

\ ---- What Lean said and what the attempt printed: its own word, from the process that
\ ran it. A line of Lean's --json is a message, any other text is what was printed.
: lean-message? ( c-addr u -- flag )
  dup 0= if 2drop false exit then  seen-json json-parse ok? 0= if false exit then
  c" severity" seen-json member-text dup if nip nip then
  c" data" seen-json member-text dup if nip nip then and ;
: j-place ( -- )
  c" pos" 0 seen-json json-find 0= if exit then {: pos :}
  c" line" pos said-u s" line" jl-n  c" column" pos said-u s" column" jl-n ;
: j-message ( c-addr u -- )
  lean-message? 0= if exit then  jl jw-open-object
  c" severity" seen-json member-text drop s" severity" jl-text  j-place
  c" data" seen-json member-text drop s" text" jl-text  jl jw-close-object ;
: printed+ ( slab c-addr u -- slab )
  2dup msg-new >r  lean-message? 0= if   \ (a text that is parsed can be changed)
    r@ string-text 2 pick slab-line+ ?room then  r> dec ;

\ Each line of a copy, as reading JSON changes it.
: printed-lines ( i*x xt -- j*x )
  this it-printed @ string-of msg-new {: s :}
  s string-text rot lines-each  s dec ;
: said-by-attempt ( -- )
  s" messages" jl jw-key jl jw-open-array  ['] j-message printed-lines  jl jw-close-array
  1 wa wa-text units-anew  wa wa-text ['] printed+ printed-lines slab-data
  dup if s" printed" jl-text else 2drop then ;

\ ---- What the answer rests on.
: own-way ( -- c-addr u )
  s" checked in this attempt by a process that ran none of its code" ;
: imported-told ( -- )
  wm wm-checked @ s" importedChecked" jl-n  wm wm-kept @ s" importedKept" jl-n
  0 s" importedTrusted" jl-n
  wm wm-from 2@ dup if s" keptFrom" jl-text else 2drop then
  wm wm-to 2@ dup if s" keptTo" jl-text else 2drop then ;
: rests-on ( -- )
  s" restsOn" jl jw-key jl jw-open-object
  own-way s" declarations" jl-text  this handed-way s" listOfDeclarations" jl-text
  imported-told
  wm wm-files slab-count s" moduleFiles" jl-n  jl jw-close-object ;

\ ---- What an attempt goes on from.
8 constant bases-most      \ then the next one begins at the start file again
: base-of ( s -- n )   \ how many steps down the chain the attempt of that id is, or 0
  wm wm-bases slab-count 0 ?do
    dup i wm wm-bases slab-at @ string-eq if drop i 1+ unloop exit then loop drop 0 ;
\ (A LeanForth text begins at the start file: Lean goes on with what the same bytes came
\ to, and behind a Lean text they were read as Lean.)
: lean-asked? ( -- flag ) 1 item it-file @ lf-name? 0= ;
: steps-asked ( -- n )
  rq rq-after @ lean-asked? and
  dup if base-of dup bases-most = if drop 0 then then ;
: base-noted ( -- )   \ after an attempt that was asked to be kept
  wm wm-went @ bases-cut  ap ap-kept @ 0<> dup wm wm-goable !
  if rq rq-id @ counted wm wm-bases slab-push ?room then ;
: differs-text ( -- c-addr u )
  s" going on from the earlier attempt Lean found no error, in the text alone it does" ;
: keep-told ( -- )
  rq rq-keep @ if s" kept" jl jw-key  wm wm-goable @ jl jw-bool then ;
: differs-told ( -- ) wm wm-differs @ if differs-text s" note" jl-text then ;
\ (Its time is that of the whole text: who asked for less has to see why.)
: lf-text-alone ( -- c-addr u )
  s" a LeanForth text goes on from no earlier attempt: all of it was run" ;
: not-after-told ( -- )
  rq rq-after @ 0<>  lean-asked? 0= and if lf-text-alone s" notAfter" jl-text then ;
: after-told ( -- )
  wm wm-after @ ?dup if string-text s" after" jl-text then
  not-after-told ;
: went-on ( -- )
  after-told  keep-told
  wm wm-steps @ if s" after" else s" alone" then s" judged" jl-text
  differs-told ;

\ ---- The answer to an attempt that was judged, or stopped.
: nothing-text ( -- c-addr u )
  s" the kernel accepted no declaration or example of this text: nothing is proved" ;
\ (A text without any is accepted, as by Lean: who tries a proof has to see that.)
: declared-told ( -- )
  wm wm-judged @ 0= if exit then  wm wm-declared @ dup s" declarations" jl-n
  0= this it-status @ taken-status? and if nothing-text s" note" jl-text then ;
: text-sum ( -- c-addr u )
  rq rq-text @ string-text wm wm-sum span-sha256  wm wm-sum wm wm-hex sha256-hex
  wm wm-hex 64 ;
: attempt-ms ( -- n ) this it-begun 2@ ms-since wm wm-earlier @ + ;
: told-times ( -- )
  s" ms" jl jw-key jl jw-open-object  wm wm-elaborate @ s" elaborate" jl-n
  wm wm-check @ s" check" jl-n  wm wm-again @ if wm wm-first @ s" after" jl-n then
  this it-spent @ wm wm-first-spent @ + 1000 / s" cpu" jl-n
  attempt-ms s" all" jl-n  jl jw-close-object ;
\ No attempt that went on from another is accepted: nothing says that its text alone is.
\ (With status 6 too: seeds that nobody named.)
: quick-yes? ( status -- flag ) taken-status?  wm wm-steps @ 0<> and ;
: answer-code ( status -- code ) dup quick-yes? if drop exit-undecided then ;
: answer-word ( status -- c-addr u )
  dup this-word  rot quick-yes? wm wm-unproved @ 0= and
  if 2drop s" accepted-after" then ;
\ (A run that stopped has a report too: its last line says why.)
: answer-head ( -- )
  this it-status @ dup answer-word warm-begun  answer-code s" code" jl-n
  this it-file @ string-text s" file" jl-text
  wm wm-told @ if text-sum s" textSha256" jl-text went-on declared-told then ;
: answer-parts ( report -- )
  {: report :}  report report-read  answer-head  wm wm-judged @ if rests-on then
  s" report" jl jw-key report seen-json jl jw-copy ;
: answer-told ( -- flag )
  report-of 0= if s" there is no report" exit-fault s" fault" told-short exit then
  answer-parts said-by-attempt told-times  warm-ended ;
: told-stop ( c-addr u code -- flag )   \ no process answered for it
  >r msg-new r> this lost  answer-told ;

\ ---- The module files: is each one still the file that was read?
: file-seen ( slab s n -- slab )
  drop string-text 2 pick slab-claim-one ?room {: st :}
  st /stat erase  st true name-stat drop ;
: files-seen ( slab -- ) /stat over slab-open ?room  ['] file-seen mp-each-file drop ;
: file-same ( k s n -- k' )
  drop {: k s | st[ /stat ] :}  st[ /stat erase
  s string-text st[ true name-stat  st[ k wm wm-files slab-at stat-unchanged? 0= or
  if true wm wm-changed ! then  k 1+ ;
: ?files-same ( -- flag )
  wm wm-changed @ 0= if 0 ['] file-same mp-each-file drop then  wm wm-changed @ 0= ;

\ ---- An attempt. Its first half is run by the waiting process, its second by
\ elab-all.fs in a copy of this one, which had none of the attempt's code.
4000 constant helper-grace     \ milliseconds beside its limit, for the answer's way:
1500 constant step-grace       \ and more for each process that passes it on
5000 constant end-ms            \ for a waiting process that closed its way
600 constant start-seconds     \ the most that the imports may take
: item-anew ( -- item )
  1 item dup item-free dup /item erase
  rq rq-file @ ?dup 0= if 0 item it-file @ then counted over it-file !
  rq rq-text @ counted over it-text !  it-done over it-state !  dup begun ;
: ms-of-item ( -- n ) 1 item it-begun 2@ ms-since ;
: printed-all ( -- )
  ap-before msg-new ap-printed msg+ {: s :}  s string-text 1 item printed-kept  s dec ;
\ How long the waiting processes may take: the attempt's time and a grace, from its begin.
: ms-granted ( -- ms )
  rq rq-seconds @ 1000 * helper-grace +  wm wm-steps @ step-grace * + ;
: ms-asked ( -- ms ) ms-granted ms-of-item - 0 max ;
\ What is left of the attempt's time, a second at least.
: check-limits ( -- )
  rq rq-megabytes @ 20 lshift
  rq rq-seconds @ ms-of-item 1000 / - 1 max dup al al-copies copies-limits! ;
: units-in ( -- )
  1 item {: it :}  printed-all  ap ap-spent @ it it-spent !
  ap ap-own @ it it-own !  true it it-planned !
  1 it it-units slab-open ?room  ap-units it it-units slab-append ?room
  it-declared it it-state ! ;
: check-made ( -- )
  check-limits units-in all-copied  ms-of-item wm wm-elaborate @ - wm wm-check ! ;
\ (Two proofs of one theorem over different axioms: elab asks a process of its own.)
: apart-told ( -- flag )
  s" two of its modules may prove one theorem over different axioms: use leanforth elab"
  exit-undecided told-stop ;
: checked-told ( -- flag )
  check-made  1 item it-alone @ if apart-told else answer-told then ;
: attempt-stopped ( -- flag )
  printed-all  ap ap-spent @ 1 item it-spent !
  ap-units ap ap-status @ 1- told-stop ;
: header-told ( -- flag )
  s" the header is not that of the start file: another `leanforth warm` is needed for it"
  exit-malformed s" other-imports" told-short ;
: heard-told ( -- flag )
  ap ap-status @ if attempt-stopped exit then
  ap-units other-header compare 0= if header-told else checked-told then ;

\ ---- The waiting process: made, waited for, and made again when it is lost.
: waiting? ( ms -- flag )
  attempt-heard if s" waiting" compare 0= else false then ;
: start-begun ( -- ) 0 attempts-begun drop ;   \ (what became of it, start-waits? says)
: start-waits? ( -- flag ) start-seconds 1000 * waiting? ;
: helper-lost ( -- flag )   \ (and nobody goes on from this one)
  false wm wm-goable !
  s" the process that holds the imports was lost: it is made again" exit-limit told-stop
  0 bases-cut  start-begun start-waits? 0= if
    s" the imports could not be loaded again" exit-fault fail then ;
\ alone: 0, alone-beside or alone-asked.
: question! ( alone -- )
  wa wa-alone !  wm wm-attempts @ wa wa-number !
  rq rq-seconds @ wa wa-seconds !  rq rq-megabytes @ wa wa-megabytes !
  wm wm-steps @ wa wa-steps !  rq rq-keep @ wm wm-again @ 0= and wa wa-keep !
  1 item it-file @ string-text wa wa-file 2!  rq rq-text @ string-text wa wa-body 2! ;
: heard-once? ( alone -- flag )
  question!  ms-asked attempt-asked ok? 0= if false exit then
  ms-asked attempt-heard if heard-parts else false then ;
\ The waiting processes that attempts could go on from are gone, and the answer says so.
: no-bases ( -- ) 0 wm wm-steps !  false wm wm-goable !  0 bases-cut ;
\ A text that what earlier attempts needed stood in the way of (cli/warm-learn.fs) is run
\ again, alone, by a waiting process that learned nothing, with all of its time: the clock
\ of the attempt starts when the imports are there again.
: heard-anew? ( -- flag )
  never-taught  no-bases  attempts-end start-begun  start-waits?
  ms-of-item wm wm-earlier +!  item-anew drop  if 0 heard-once? else false then ;
: heard? ( alone -- flag )
  heard-once? dup if
    misled-text no-units? never-taught? 0= and if drop heard-anew? then then ;
: no-base? ( -- flag ) no-base no-units? ;
\ An attempt that goes on from another, and is to be answered by a run of its own.
: went-quickly? ( -- flag ) wm wm-steps @ 0<>  rq rq-quick @ 0= and ;
: beside? ( -- flag ) went-quickly? helped? and ;
\ (The attempt to go on from can be gone: then this one begins at the start file.)
: tried? ( -- flag )
  steps-asked wm wm-steps !  beside? wm wm-beside !
  wm wm-beside @ if alone-beside else 0 then heard? dup 0= if exit then
  no-base? if drop 0 wm wm-steps !  0 bases-cut  0 heard? then ;
: run-timed ( -- ) ms-of-item wm wm-elaborate ! ;
: lean-failed? ( -- flag ) ap ap-status @ 0=  ap-units units-failed? and ;
\ An error, a stop and another header are answers; no error is none yet.
: goes-again? ( -- flag ) went-quickly? no-error-met? and ;
\ The answer of the run beside, or, where there is none, of one begun now, with all of
\ its time.
: beside-heard? ( -- flag )
  wm wm-beside @ if alone-asked heard? else false then dup if no-base? 0= and then ;
: alone-heard? ( -- flag )
  beside-heard? if true exit then
  wm wm-first @ wm wm-earlier !  item-anew drop  0 heard? ;
: tried-alone ( -- flag )
  ms-of-item wm wm-first !  ap ap-spent @ wm wm-first-spent !
  true wm wm-again !  0 wm wm-steps !
  alone-heard? run-timed 0= if helper-lost exit then
  lean-failed? wm wm-differs !  heard-told ;
\ (A String of the answer's own: the chain can be gone before it is told.)
: after-noted ( -- )
  wm wm-went @ ?dup if 1- wm wm-bases slab-at @ counted wm wm-after held! then ;
: tried-anew ( -- )
  item-anew drop  wm wm-after held-go  wm wm-attempt  wm /wm +  over - erase ;
: first-tried ( -- flag ) tried? run-timed  wm wm-steps @ wm wm-went !  after-noted ;
: attempt-tried ( -- flag )   \ false: nobody reads the answers
  tried-anew  first-tried 0= if helper-lost exit then  rq rq-keep @ if base-noted then
  goes-again? if tried-alone else heard-told then ;

\ ---- The start.
: warm-refused ( flag c-addr u -- )
  rot 0= if 2drop exit then
  s" warm is not given with " msg-new -rot msg+ string-text exit-malformed fail ;
: of-a-list-only? ( -- flag )
  el el-all @ al al-spare @ or al al-separate @ or al al-compare @ or
  al al-results 2@ nip or 0<> ;
: ?warm-options ( -- )
  of-a-list-only? s" the options of a list of files" warm-refused
  final-run? s" --final" warm-refused  el el-trust @ s" --trust-imports" warm-refused
  el el-no-kept @ s" --no-kept" warm-refused  times? s" --times" warm-refused
  compare? s" --compare" warm-refused  output? to-lf? or s" -o" warm-refused ;
60 constant seconds-given   4096 constant megabytes-given
: most-given ( -- )
  seconds-given al al-seconds cell-first!  megabytes-given al al-megabytes cell-first! ;
\ (Lean keeps then what it needs to go on inside a proof, as its server has it. Read
\ when the imports are made, for all attempts.)
: whole-snapshots ( -- ) s" internal.cmdlineSnapshots=false" define+ ;
: warm-options ( -- )
  true el el-warm !  s" LEANFORTH_SEEDS" getenv el el-seeds 2!
  cli-start command-line  whole-snapshots  packed? if usage then  ?warm-options
  true dup el el-json ! el el-kept !  most-given
  al al-seconds @ al al-megabytes @ requests-begin ;
\ The start file is item 0, the attempts are item 1, one after the other.
: start-listed ( -- )
  /item al al-items slab-open ?room  el el-file 2@ item+  true el el-all ! ;
: warm-copies ( -- )
  one-at-a-time  s" this system makes no copies of a process: warm cannot be used here"
  ?copies-there
  1 cells wm wm-bases slab-open ?room
  al al-run @ attempts-ready ok? 0= if s" no memory" exit-limit fail then ;
: copies-as-asked ( -- )
  limits al al-copies copies-limits!  ['] set-up al al-copies copies-setup! ;
\ In the order of elab-all.fs's in-this-run: all that is read of the disk is in memory
\ before a file's code runs.
: disk-read ( -- )
  keeping-begun  ['] seeds-loaded part-seeds during  keeping-ready  search-path
  texts-read  copies-as-asked  0 item it-record @ if exit then
  0 ['] planned copy-made planning-ended  wm wm-files files-seen
  s" " item+ it-done 0 item it-state ! ;
\ What the start file itself reports: its header is wrong, or an import is.
: start-checked ( c-addr u -- flag )   \ what its first half handed over
  0 item {: it :}  1 it it-units slab-open ?room  it it-units slab-append ?room
  true it it-planned !  it-declared it it-state !  all-copied answer-told ;
: start-heard ( c-addr u -- flag )
  2dup module-start compare 0= if 2drop
    s" a start file with a `module` header is not supported yet" exit-undecided told-stop
  else start-checked then ;
: start-ended ( -- flag )
  end-ms attempts-ended ?dup if
    dup copy-printed this printed-kept  copy-message if start-heard exit then then
  s" the imports could not be loaded" exit-fault told-stop ;
: start-told ( -- )   \ the run ends with the start file's status
  0 wm wm-told !  true wm wm-failed !
  0 item it-record @ if answer-told else start-ended then drop
  s" the start file cannot be used: its answer says why" msg-new why!
  0 item it-status @ dup 0= if drop exit-fault then elab-stop ;

\ ---- The answers, until no more is asked.
: told-state ( status-addr status-u -- flag )
  warm-begun  0 item it-file @ string-text s" start" jl-text
  wm wm-attempts @ s" attempts" jl-n  wm wm-files slab-count s" moduleFiles" jl-n
  al al-seconds @ s" secondsMost" jl-n  al al-megabytes @ s" memoryMBMost" jl-n
  warm-ended ;
: imports-moved ( -- )
  s" a module file that this run has read is another now: start `leanforth warm` again"
  exit-limit s" imports-changed" told-short drop
  s" a module file was changed" exit-limit fail ;
: try-asked ( -- flag )
  ?files-same 0= if imports-moved then  1 wm wm-attempts +!  1 wm wm-told !
  attempt-tried  ?rows-saved ;
: end-asked ( -- flag ) s" ending" told-state drop false ;
: status-asked ( -- flag ) s" ready" told-state ;
: op-done ( op -- flag )
  dup op-try = if drop try-asked exit then
  op-status = if status-asked else end-asked then ;
: line-asked ( c-addr u -- flag )   \ false: no more is to be answered
  wm wm-lines fd-line-cut? if
    2drop rq rq-id held-go s" the line is too long" line-refused exit then
  request-read dup if line-refused exit then  2drop
  rq rq-op @ op-done ;
: warm-served ( -- )
  begin wm wm-lines fd-line while line-asked 0= if exit then repeat ;
\ (What the checks need is made while the imports load.)
: warm-started ( -- )   \ comes back when attempts can be made
  start-listed warm-copies disk-read
  0 item it-record @ if start-told then
  start-begun  modules-indexed rows-ready  start-waits? 0= if start-told then ;
: (warm) ( -- )
  json-tools-made run-numbered ways-apart  warm-options warm-started
  s" ready" told-state if warm-served then  attempts-end  keeping-ended ;
\ Why the run ended by itself: an answer line, and for a reader standard error.
: stop-told ( n -- )
  {: n :}  wm wm-out @ 0= if exit then  rq rq-id held-go
  wm wm-failed @ 0= if stop-text n s" stopped" told-short drop then
  s" leanforth warm: " stderr write-file drop  stop-text stderr write-line drop ;
: warm-ended-with ( code -- n )
  dup 0= if exit then dup user-interrupt = if drop 130 exit then
  status-of-stop dup stop-told ;
lf-bridge set-current
: warm-run ( -- n ) ['] (warm) catch warm-ended-with ;
bridge-close
base !
