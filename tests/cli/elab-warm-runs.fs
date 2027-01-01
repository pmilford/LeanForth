\ Whole runs of bin/leanforth warm (src/cli/warm.fs, warm-attempt.fs) with the double of
\ Lean's front end: the clean process, the one that waits and the copies of both. The real
\ ones are tests/elab/elab_warm.py's. Included in elab.fs after elab-runs.fs, whose words
\ are used; every run is in a copy of this process and ends by itself.

\ ---- The doubles of two functions of Lean that the command replaces. The one for a text
\ (Lean.Language.Lean.process) makes the imports, unless it gets what an earlier text came
\ to: then it runs the text's commands. Each is run by the other
\ (elabCommandTopLevel), a word here; what a text came to holds them, as Lean's does.
variable header-fails   header-fails off
defer import-world   ' noop is import-world   \ the imports of the start file
defer by-text ( -- )
defer command-body ( -- )
variable commands'   \ the commands of the text, an Array of objects
variable env-first   \ the Environment of the imports
: one-boxed ( -- obj ) 0 box 0 ctor-1 ;
: result-task ( x -- task ) >r 0 box 0 box 0 box r> task-pure 0 4 0 ctor-n ;
: command-snap ( next stx -- snap ) counted {: n s :}  0 box s 0 box 0 box n 0 5 0 ctor-n ;
: commands-snap ( -- snap )   \ of the first, with those after it
  0  commands' @ array-size 0 ?do
    dup if result-task option-some else drop 0 box then
    commands' @ dup array-size 1- i - array-uget-borrowed command-snap loop ;
: text-snap ( -- snap )   \ where Lean/Language/Lean/Types.lean has them
  0 box commands-snap result-task 0 ctor-2 option-some {: h :}
  0 box 0 box h 0 ctor-3 result-task {: p :}
  0 box 0 box 0 box 0 box  0 box p 0 ctor-2 option-some  0 5 0 ctor-n ;
: no-commands ( -- ) mk-empty-array commands' ! ;
get-order lf-il order+
: command-double ( stx cmds ctx ref w -- r ) 2drop 2drop drop command-body one-boxed ;
get-order lf-il-private order+
s" Lean.Elab.Command.elabCommandTopLevel" info-make constant command-info
' command-double command-info info-xt !  info-function command-info info-kind !
: command-run ( stx -- ) 0 box 0 box 0 box 0 box command-info info-xt @ execute drop ;
: command ( xt -- )   \ one more of the text
  is command-body  one-boxed dup commands' held+  command-run ;
\ One that runs another, as `#guard_msgs in` does; and one whose Syntax Lean did not keep.
: inner-command ( xt -- ) is command-body  one-boxed command-run ;
: bare-command ( xt -- ) is command-body  0 box commands' held+  one-boxed command-run ;
: header-run ( -- )
  no-commands ['] noop command  import-world text-imported  env @ env-first !
  header-fails @ if failed then ;
: process-double ( setup old ctx w -- snap )
  drop drop nip scalar? if header-run else by-text then  text-snap ;
s" Lean.Language.Lean.process" info-make constant process-info
' process-double process-info info-xt !  info-function process-info info-kind !
set-order
set-order
: processed-by ( -- )   \ as the front end calls it: the word that is there now
  el el-warm @ if 0 box 0 box 0 box 0 box process-info info-xt @ execute drop then ;
' processed-by is processed
:noname ( -- option ) header-fails @ if 0 box else one-boxed then ; is final-command

\ ---- A run: the requests are its whole input.
: in-text? ( c-addr u -- flag ) el el-text @ dup if string-text 2swap holds else drop 2drop false then ;
: says-all ( -- )   \ messages as Lean's --json prints them, and other text
  .\" {\"severity\":\"error\",\"data\":\"no\",\"pos\":{\"line\":3,\"column\":4}}\n"
  .\" {\"severity\":\"warning\",\"data\":\"hm\"}\n{\"severity\":1}\n7\nplain\n" ;
\ A proof of A -> A for an A of some 2^16 nodes, each half of which is one object.
: large ( -- e ) prop 0 bv all  15 0 do dup dup inc all loop ;
: large-one ( -- ) large {: a :}  a inc a inc a inc
  s" big" a a all  a 0 bv lam  thm add 0 ends  a dec ;
\ Commands of a text that others go on from, and of one that goes on: MORE is GOOD with one
\ more at its end, LESS has none of what was there before.
: one-example ( -- ) env @ dup inc s" _example" type0 prop 1 def add env ! ;
: more-one ( -- ) s" more" type0 prop 1 def add one-example 0 ends ;
: count-chars ( c-addr u xt -- n )
  {: xt :}  0 rot rot bounds ?do i c@ xt execute if 1+ then loop ;
: less-one ( -- ) s" less" type0 prop 1 def add 0 ends ;
: guarded-one ( -- ) ['] one-example inner-command  0 ends ;
: refused-one ( -- ) s" bad" prop prop thm add good ;
: lacks-one ( -- ) s" u" gap+ good ;
: children-told ( -- )   \ how many copies the process has that made this one
  s" /proc/" 0 110 call-1 u>decimal s+ 2dup s" /task/" s+ 0 110 call-1 u>decimal s+ s" /children" s+ 2nip
  r/o open-file throw {: f :}  pad 200 f read-file throw  f close-file throw
  pad swap [: ( char -- flag ) bl = ;] count-chars ." copies: " . cr ;
\ Another context's kernel session stops this one's, which takes nothing more.
: session-stopped ( -- )
  context-new throw context-use  s" less" type0 prop 1 def add  context-main context-use ;
: broken-one ( -- ) less-one  session-stopped ;
\ What an attempt's code leaves in its process, and texts whose meaning hangs on it.
variable texts-run   texts-run off   \ by this process and those it is a copy of
variable left-behind   left-behind off
: marks ( -- ) s" x" s" elab-warm-attempt" scratch-file written ;
: mark$ ( alone? -- c-addr u )
  if s" elab-warm-alone" else s" elab-warm-quick" then scratch-file ;
: alone? ( -- flag ) left-behind @ 0= ;
: marked? ( alone? -- flag )   \ by the other run, within 20 seconds
  mark$ {: a u :}  400 0 do a u file-status nip 0= if unloop true exit then 50 sleep-ms loop
  false ;
\ Two runs of a text that pass only while both are there: each waits for the other.
: meets ( -- )
  s" x" alone? mark$ written  alone? 0= marked? if good else errors-only then ;
\ The one alone prints more than a pipe holds before the other goes on.
: floods ( -- ) 7000 0 do ." xxxxxxxxxx" loop ;
\ One whose run alone passes the first time only.
: ran-before? ( -- flag ) true mark$ file-status nip 0= ;
: passes-once ( -- )
  alone? 0= if good exit then
  ran-before? if errors-only else s" x" true mark$ written good then ;
: hangs-on-it ( -- ) left-behind @ if good else errors-only then ;
\ A function that is compiled at its first use; and one that only an attempt can compile.
get-order lf-il order+
s" Test.slow" info-make constant slow-info
s" Test.unfit" info-make constant unfit-info
: slow-made ( info -- ) body-met ;
: unfit-made ( info -- ) wl wl-noting @ 0= if -1 throw then  body-met ;
: uses-info ( info -- ) dup info-maker @ if ." made now" else ." made before" then cr  made drop ;
: compiles-late ( -- )
  ['] slow-made slow-info info-maker !  ['] unfit-made unfit-info info-maker ! ;
set-order
: uses ( -- ) s" UNFIT" in-text? if unfit-info else slow-info then uses-info ;
: names-forged ( slab -- )   \ in place of an attempt's own lines
  s\" \nf Test.gone\nf \nx\n\nc No.such.name\nc t\nc kept\nc .\nf Test.slow\nlearned 61" rot slab-append drop ;
\ What the session of the waiting process has: whether there is a slot of `kept`, how many
\ slots, and the names that ks-over!'s mine noted; its own is entered for that.
\ (The double of the imports is no Environment of Lean's, so file-kenv has another; while
\ the waiting process learns, and only then, it is given the double.)
variable imports-gone   imports-gone off
: learned-kenv ( -- kenv|0 )
  wl wl-text slab-count if imports-gone @ if 0 else env-first @ then exit then
  runtime-first-marked dup if counted to-kernel-env dup dec then ;
: kept-slot? ( -- flag )
  kss-open? 0= if false exit then
  env-first @ ks-enter drop  s" kept" nm dup ks-library-of 0<> swap dec  ks-leave ;
variable closure-steps   closure-steps off   \ made of a closure, by the process that waits
: state-told ( -- )
  ." steps: " closure-steps ?
  ." kept there: " kept-slot? . ." slots: " ks-slots# .
  ." strangers: " ks ks-bare memo-count . ." noted: " meant memo-count . cr ;
\ The text's code makes an Environment without the imports, and in it a `kept` of its own.
: other-env-made ( -- )
  env @ counted {: was :}  0 box env !  s" kept" type0 prop 1 def add  was env !
  ." refused: " ks-others-met# wl wl-others @ - . cr ;
: way-forged ( slab -- ) dup slab-clear misled-text learned+ drop ;
: ways-forging ( -- ) ['] way-forged ['] learned-told replace-word ;
: names-forging ( -- ) ['] names-forged ['] learned-told replace-word ;
: text-does ( -- )   \ what the code of an attempt does, by its text
  s" LESS" in-text? if less-one exit then
  s" REFUSED" in-text? if refused-one exit then
  s" LACKS" in-text? if lacks-one exit then
  s" ASKS" in-text? if kernel-told@ 1 or kernel-told! good exit then
  s" OPENS" in-text? if io-refused-mask@ 1 or io-refused-mask! good exit then
  s" WRONG" in-text? if errors-only exit then
  s" LEAVES" in-text? if left-behind on then
  s" GUARDED" in-text? if guarded-one exit then
  s" BREAKS" in-text? if broken-one exit then
  s" NOTHING" in-text? if 0 ends exit then
  s" WORKS" in-text? if works then
  s" HANGS" in-text? if hangs-on-it exit then
  s" ENDS" in-text? if ends-itself exit then
  s" LOOPS" in-text? if loops exit then
  s" LARGE" in-text? if large-one exit then
  s" FORTHS" in-text? if 2 bodies-refused +! then
  s" AXIOM" in-text? if by-axiom exit then
  s" STATE" in-text? if state-told then
  s" RECORD" in-text? if ." record: " tx tx-order @ 0<> . cr then
  s" KEPT" in-text? if s" t" PP s" kept" cst thm add  1 ends-with exit then
  s" SAYS" in-text? if says-all then
  s" USES" in-text? if uses then
  s" FORGES" in-text? if names-forging then
  s" CLAIMS" in-text? if ways-forging good exit then
  s" APART" in-text? if other-env-made s" t" PP s" kept" cst thm add  1 ends-with exit then
  s" TAKES" in-text? if 300000000 allocate if ." took none" else ." took it" then drop cr then
  s" WAITS" in-text? if 1100 sleep-ms then  s" WAITS-ON" in-text? if 1100 sleep-ms then
  s" MARKS" in-text? if marks then
  s" COUNTS" in-text? if children-told then
  s" STRAY" in-text? if one-example  0 task-mark ! one-example  0 ends exit then
  s" REFUSES" in-text? if [: 2drop drop outcome-full ;] ['] copy-start replace-word then
  s" FELLS" in-text? if left-behind @ if 0 110 call-1 9 62 call-2 drop loops then then
  s" FLOODS" in-text? if alone? if floods then meets exit then
  s" TWICE" in-text? if passes-once exit then
  s" MEETS" in-text? if meets exit then
  s" SPINS" in-text? if alone? if loops then good exit then
  s" SECOND" in-text? if texts-run @ 2 = if marks then then
  s" LATE" in-text? if left-behind @ if errors-only else 600 sleep-ms marks good then exit then
  s" STRIKES" in-text? if left-behind @ 0= if 0 110 call-1 9 62 call-2 drop loops then then
  s" KILLS" in-text? if 0 110 call-1 9 62 call-2 drop loops then   \ (the process that waits)
  ." said by the attempt" cr  good ;
: from-first ( xt -- ) no-commands  env-first @ counted env !  command ;
:noname ( -- )
  1 texts-run +!  s" TELLS" in-text? if ." texts: " texts-run ? cr then
  s" MORE" in-text? if ['] more-one command exit then
  s" BARE" in-text? if no-commands ['] guarded-one bare-command exit then
  ['] text-does from-first ; is by-text

: warm-of{ ( c-addr u -- )
  begun{ false el el-no-kept !  ['] noop is file  ['] noop is import-world  parsed-imports off  arg+ ;
: warm{ ( -- ) s" start.lean" warm-of{ ;
: own{ ( -- ) s" --own-seeds" arg+ s" tests/cli/elab-seeds" arg+ ;
: warm-in ( from to -- )
  dup 1 fd-onto drop fd-close  dup 0 fd-onto drop fd-close
  before-run  warm-run process-end ;
: .told ( -- ) printed printed# @ type cr ;
: asked$ ( c-addr u -- n )   \ its status; the answers in printed
  stdout flush-file drop  pipe-open drop pipe-open drop {: a u q-r q-w a-r a-w :}
  pipe-ends-told  process-fork ?dup 0= if q-w fd-close a-r fd-close q-r a-w warm-in then
  q-r fd-close a-w fd-close  a u q-w fd-write-all drop q-w fd-close
  a-r all-heard process-ended status-code drop  s" LFDEBUG" getenv nip if .told .s cr then ;
: told# ( c-addr u -- n )   \ how many times
  0 {: a u n :}  printed printed# @ begin a u search while
    n 1+ to n  u /string repeat 2drop n ;
s" LEANFORTH_KEPT" store$ 1 setenv drop   s" LEAN_PATH" s" tests/bridge/fixtures" 1 setenv drop
' settled is before-run
\ One after the other, by one waiting process: each has the header's result, and is judged
\ for itself.
T{ warm{ s\" {\"id\":\"a\",\"text\":\"GOOD\"}\n{\"id\":\"b\",\"text\":\"WRONG\"}\n{\"id\":\"c\",\"text\":\"AXIOM\"}\n{\"id\":\"d\",\"text\":\"ENDS\"}\n{\"id\":\"e\",\"text\":\"LOOPS\",\"seconds\":1}\n{\"id\":\"f\",\"text\":\"GOOD\"}\n"
   asked$ -> 0 }T
T{ s\" \"version\":\"0.1\",\"seeds\":\"known\",\"status\":\"ready\",\"start\":\"start.lean\",\"attempts\":0," told?
   s\" \"id\":\"a\",\"status\":\"accepted\",\"code\":0," told?  s\" \"id\":\"b\",\"status\":\"rejected\",\"code\":1," told?
   s\" \"id\":\"c\",\"status\":\"not-proved\",\"code\":0," told?
   s\" \"id\":\"d\",\"status\":\"undecided\",\"code\":2," told?  s\" \"id\":\"e\",\"status\":\"limit\",\"code\":3," told?
   s\" \"id\":\"f\",\"status\":\"accepted\",\"code\":0," told? -> true true true true true true true }T
T{ s\" \"printed\":\"said by the attempt\\n\"" told# -> 2 }T
\ (What no clean process has judged rests on nothing.)
T{ s\" \"restsOn\":" told# -> 4 }T
\ What the kernel judged is in the answer: the statement of each, its sum, the sum of a
\ definition's value, and the constants of the file in it.
mk-empty-array s" imp" nm array-push s" q" nm array-push used-names' !
T{ warm{ s\" {\"text\":\"GOOD\"}\n" asked$  s\" \"checked\":{\"statementSha256\":\"" told#
   s\" \"ofThisFile\":[\"q\"]" told#  s\" \"valueSha256\":\"" told#  s\" \"statement\":\"Type\"" told#
   -> 0 3 3 3 3 }T
mk-empty-array used-names' !
\ Lean's functions that ran as Forth are counted for each attempt: its own, those of the
\ header, which the waiting process made once, and those of the texts that it went on from.
: header-refuses ( -- ) [: 3 bodies-refused +! ;] is import-world ;
: refused-told ( n -- n' )  s\" \"machineCodeRefused\":" rot u>decimal s+ s" ," s+ told# ;
code-mode @ constant mode-before  machine-code code-mode !
T{ warm{ header-refuses
   s\" {\"text\":\"GOOD\"}\n{\"text\":\"FORTHS GOOD\"}\n" asked$  3 refused-told  5 refused-told
   -> 0 1 1 }T
T{ warm{ header-refuses
   s\" {\"id\":\"g\",\"text\":\"FORTHS GOOD\",\"keep\":true}\n{\"text\":\"FORTHS GOOD\",\"after\":\"g\",\"keep\":false,\"quick\":true}\n{\"text\":\"FORTHS GOOD\",\"after\":\"g\",\"keep\":false}\n" asked$
   5 refused-told  7 refused-told  s\" \"status\":\"accepted-after\"" told# -> 0 2 1 1 }T
mode-before code-mode !
\ One that is too long to print has its sum all the same.
T{ warm{ s\" {\"text\":\"LARGE\"}\n" asked$  s\" \"declaration\":\"big\",\"verdict\":\"accepted\"" told?
   s\" \"checked\":{\"statementSha256\":\"" told#  s\" \"statement\":\"" told?  -> 0 true 1 false }T
T{ warm{ s" --strict-axioms" arg+ s\" {\"text\":\"AXIOM\"}\n" asked$
   s\" \"status\":\"not-proved\",\"code\":6," told? -> 0 true }T
\ (A stopped one's processor time is told too.)
T{ warm{ s\" {\"text\":\"LOOPS\",\"seconds\":1}\n" asked$  s\" \"cpu\":" told-number 0 > -> 0 true }T
\ The limits of an attempt are the system's for its process: 300 MB are there under 1000,
\ and not under 100; and what ends a loop is its time, not that its answer is late.
T{ warm{ s\" {\"text\":\"TAKES\",\"memoryMB\":1000}\n{\"text\":\"TAKES\",\"memoryMB\":100}\n" asked$
   s" took it" told#  s" took none" told# -> 0 1 1 }T
T{ warm{ s\" {\"text\":\"LOOPS\",\"seconds\":1}\n" asked$
   s\" \"status\":\"limit\",\"code\":3," told?  s" was lost: it is made again" told? -> 0 true false }T
\ Those of its check: the same memory, and what the attempt left of its time.
: check-limits$ ( -- s )
  s\" {\"report\":[{\"memory\":" msg-new  al al-copies cs-memory @ u>decimal msg+
  s\" ,\"processor\":" msg+  al al-copies cs-cpu @ u>decimal msg+
  s\" ,\"clock\":" msg+  al al-copies cs-wall @ u>decimal msg+  s" }]}" msg+ ;
: limits-reported ( -- )
  settled [: check-limits$ 1 item it-record held! ;] ['] all-copied replace-word ;
' limits-reported is before-run
T{ warm{ s\" {\"text\":\"WAITS\",\"seconds\":10,\"memoryMB\":100}\n" asked$
   s\" \"memory\":104857600," told?  s\" \"processor\":" told-number 1 10 within
   s\" \"clock\":" told-number 1 10 within -> 0 true true true }T
' settled is before-run
\ ---- Going on from an earlier attempt. Of what the text before it had, the file has what
\ the new one still has: its declarations by the final environment, its examples by
\ their command.
: declares? ( c-addr u -- n )   \ how many answers tell of it
  s\" \"declaration\":\"" 2swap s+ s\" \"" s+ told# ;
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"m\",\"text\":\"GOOD MORE\",\"after\":\"g\",\"quick\":true}\n" asked$
   s\" \"id\":\"g\",\"status\":\"accepted\",\"code\":0," told?  s\" \"id\":\"m\",\"status\":\"accepted-after\",\"code\":2," told?
   s" p" declares?  s" more" declares?  s" example" declares? -> 0 true true 2 1 3 }T
T{ s\" ,\"kept\":true," told#  s\" ,\"after\":\"g\",\"kept\":true," told#
   s\" \"printed\":\"said by the attempt\\n\"" told# -> 2 1 1 }T
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"l\",\"text\":\"LESS\",\"after\":\"g\",\"keep\":false,\"quick\":true}\n" asked$
   s\" \"id\":\"l\",\"status\":\"accepted-after\"" told?  s" p" declares?  s" less" declares?  s" example" declares?
   s\" ,\"after\":\"g\"," told?  s\" ,\"kept\":true," told# -> 0 true 1 1 1 true 1 }T
\ An example that a command within a command added is that one's: told with its text, and
\ not with the next. One of a command that nobody knows is told, and that text is not kept.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GUARDED\",\"keep\":true}\n" asked$  s" example" declares?  s\" ,\"kept\":true" told? -> 0 1 true }T
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GUARDED\",\"keep\":true}\n{\"text\":\"LESS\",\"after\":\"g\",\"quick\":true,\"keep\":false}\n" asked$
   s" example" declares?  s" less" declares? -> 0 1 1 }T
T{ warm{ s\" {\"id\":\"g\",\"text\":\"BARE\",\"keep\":true}\n" asked$  s" example" declares?  s\" ,\"kept\":false" told? -> 0 1 true }T
\ An accepted text that declares nothing says so; no other does.
T{ warm{ s\" {\"text\":\"NOTHING\"}\n" asked$  s\" \"status\":\"accepted\",\"code\":0" told?  s\" ,\"declarations\":0,\"note\":\"the kernel accepted no" told? -> 0 true true }T
T{ warm{ s\" {\"text\":\"LESS\"}\n" asked$  s\" ,\"declarations\":1," told?  s\" \"note\"" told? -> 0 true false }T
\ Each goes on from the one that it names, not from the first of the chain.
T{ warm{ s\" {\"id\":\"a\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"b\",\"text\":\"LESS\",\"after\":\"a\"}\n{\"id\":\"c\",\"text\":\"LESS\",\"after\":\"b\"}\n{\"id\":\"d\",\"text\":\"TELLS LESS\",\"after\":\"c\",\"quick\":true}\n" asked$
   s" texts: 4 " told# -> 0 1 }T
\ A kept attempt has no more time than it asked for, and its own work is counted.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"WAITS\",\"seconds\":1,\"keep\":true}\n" asked$
   s\" \"status\":\"limit\",\"code\":3," told?  s\" ,\"kept\":false" told? -> 0 true true }T
T{ warm{ s\" {\"id\":\"g\",\"text\":\"WORKS\",\"keep\":true}\n" asked$  s\" \"cpu\":" told-number 199 > -> 0 true }T
T{ steady-us 7500000 - wa wa-since !  10 wa wa-seconds !  seconds-left  2 wa wa-seconds !  ms-left -> 3 0 }T
\ One whose kernel session has stopped is a fault and not gone on from; there is time for each step.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"BREAKS\",\"keep\":true}\n" asked$  s" the kernel's session stopped" told?  s\" ,\"kept\":false" told? -> 0 true true }T
T{ 9 rq rq-seconds !  0 wm wm-steps !  ms-granted  2 wm wm-steps !  ms-granted  0 wm wm-steps ! -> 13000 16000 }T
\ `accepted` is said of a text by itself alone: it is run once more, when the quick run met
\ no error. An error is told at once.
: judged# ( -- alone after ) s\" \"judged\":\"alone\"" told#  s\" \"judged\":\"after\"" told# ;
: after-g ( c-addr u -- n )   \ texts, each to go on from one that leaves something behind
  s\" {\"id\":\"g\",\"text\":\"LEAVES\",\"keep\":true}\n{\"id\":\"h\",\"after\":\"g\",\"text\":\"" 2swap s+
  s\" }\n" s+ asked$ ;
: h-number ( c-addr u -- n )   \ of the second answer
  printed printed# @ s\" \"id\":\"h\"" search 0= throw number-in ;
T{ warm{ s\" MORE\"" after-g  s\" \"id\":\"h\",\"status\":\"accepted\",\"code\":0," told?
   s\" ,\"after\":\"g\",\"kept\":true,\"judged\":\"alone\",\"declarations\":2," told?  s" more" declares?  judged#
   s\" ,\"after\":" told# -> 0 true true 1 2 0 2 }T
T{ warm{ s\" WRONG\"" after-g  s\" \"id\":\"h\",\"status\":\"rejected\",\"code\":1," told?  judged#
   s\" ,\"after\":" told# -> 0 true 1 1 1 }T
\ Lean finds no error only for what the earlier attempt left: the answer is that of the text.
T{ warm{ s\" HANGS\"" after-g  s\" \"id\":\"h\",\"status\":\"rejected\",\"code\":1," told?  judged#
   differs-text told#  s\" \"verdict\":\"accepted\"" told# -> 0 true 2 0 1 3 }T
T{ warm{ s\" HANGS\",\"quick\":true" after-g  s\" \"id\":\"h\",\"status\":\"accepted-after\",\"code\":2," told?  judged#
   differs-text told# -> 0 true 1 1 0 }T
\ What is not proved is not called accepted either, and has no status 0.
T{ warm{ s\" AXIOM\",\"quick\":true" after-g  s\" \"id\":\"h\",\"status\":\"not-proved\",\"code\":2," told?  judged#
   -> 0 true 1 1 }T
\ `quick` says nothing of an attempt that goes on from none.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"quick\":true}\n" asked$  s\" \"status\":\"accepted\",\"code\":0," told?  judged#
   -> 0 true 1 0 }T
\ The run alone has the whole time again, and takes no one's place.
\ (It waits 2.2 s in each of the two, of 4 s by the clock: room for a busy machine.)
T{ warm{ s\" WAITS WAITS-ON\",\"seconds\":4" after-g  s\" \"id\":\"h\",\"status\":\"accepted\"" told?
   s\" \"all\":" h-number 4400 >  s\" \"elaborate\":" h-number 4100 < -> 0 true true true }T
T{ warm{ s\" WORKS\"" after-g  s\" \"cpu\":" h-number 380 > -> 0 true }T
\ The process that it goes on from is lost: then the text is run from the start file.
T{ warm{ s\" FELLS\"" after-g  s\" \"id\":\"h\",\"status\":\"accepted\",\"code\":0," told?  judged#
   s\" ,\"after\":" told# -> 0 true 2 0 0 }T
\ The first waiting process is lost during the run alone: a limit, and that attempt is not kept.
T{ warm{ s\" STRIKES\"" after-g  s\" \"id\":\"h\",\"status\":\"limit\",\"code\":3," told?
   s\" ,\"after\":\"g\",\"kept\":false" told? -> 0 true true }T
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"h\",\"text\":\"LESS\",\"after\":\"g\"}\n{\"id\":\"i\",\"text\":\"MORE\",\"after\":\"h\",\"quick\":true}\n" asked$
   s\" ,\"after\":\"h\",\"kept\":true,\"judged\":\"after\"" told?  s" p" declares? -> 0 true 1 }T
\ With --jobs 2 the run alone is begun beside the quick one: the same answers,
: two{ ( -- ) warm{ s" --jobs" arg+ s" 2" arg+ ;
T{ two{ s\" MORE\"" after-g  s\" \"id\":\"h\",\"status\":\"accepted\",\"code\":0," told?
   s\" ,\"after\":\"g\",\"kept\":true,\"judged\":\"alone\",\"declarations\":2," told?  judged# -> 0 true true 2 0 }T
T{ two{ s\" HANGS\"" after-g  s\" \"id\":\"h\",\"status\":\"rejected\",\"code\":1," told?  judged#
   differs-text told# -> 0 true 2 0 1 }T
T{ two{ s\" WRONG\"" after-g  s\" \"id\":\"h\",\"status\":\"rejected\",\"code\":1," told?  judged# -> 0 true 1 1 }T
T{ two{ s\" FELLS\"" after-g  s\" \"id\":\"h\",\"status\":\"accepted\",\"code\":0," told?  judged#
   s\" ,\"after\":" told# -> 0 true 2 0 0 }T
T{ two{ s\" STRIKES\"" after-g  s\" \"id\":\"h\",\"status\":\"limit\",\"code\":3," told?
   s\" ,\"after\":\"g\",\"kept\":false" told? -> 0 true true }T
\ ... both there at one time, and with the processor time of both. (By files that each
\ waits for, so that no busy machine changes the outcome.)
: unmarked ( -- ) true mark$ delete-file drop  false mark$ delete-file drop ;
: h-first-ms ( -- n )   \ of the quick run, told after the check's
  printed printed# @ s\" \"id\":\"h\"" search 0= throw  s\" \"check\":" search 0= throw
  s\" \"after\":" 2swap number-in ;
unmarked
T{ two{ s\" MEETS\"" after-g  s\" \"id\":\"h\",\"status\":\"accepted\"" told?  judged#
   h-first-ms 0> -> 0 true 2 0 true }T
\ The run beside is the one that answers: the text is not run alone once more.
unmarked
T{ two{ s\" TWICE\"" after-g  s\" \"id\":\"h\",\"status\":\"accepted\"" told?  judged# -> 0 true 2 0 }T
\ What the run beside prints is read while the quick one is waited for.
unmarked
T{ two{ s\" FLOODS\"" after-g  s\" \"id\":\"h\",\"status\":\"accepted\"" told?  judged#
   s" xxxxxxxxxxxx" told? -> 0 true 2 0 true }T
unmarked
\ It has limits of its own: it is ended by them, not with the process that waits.
T{ two{ s\" SPINS\",\"seconds\":2" after-g  s\" \"id\":\"h\",\"status\":\"limit\",\"code\":3," told?
   judged#  s" was lost: it is made again" told# -> 0 true 2 0 0 }T
\ Its answer is that of its own attempt: another's is none, and the text is run then.
: one-other ( item slab -- ) 2drop ;
: begins-other ( -- )
  [: wa wa-number @ 1+ ['] one-other wa wa-copies copy-start drop ;]
  ['] alone-begun replace-word ;
T{ two{ ' begins-other is import-world  s\" MORE\"" after-g
   s\" \"id\":\"h\",\"status\":\"accepted\",\"code\":0," told?  judged# -> 0 true 2 0 }T
\ Two attempts have two numbers: one after the other marks each of the two files.
: marks-number ( -- )
  [: s" x" wa wa-number @ 1 and mark$ written  wa wa-copies copies-heard 10 ;]
  ['] beside-read replace-word ;
unmarked
T{ two{ ' marks-number is import-world
   s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"h\",\"text\":\"MORE\",\"after\":\"g\"}\n{\"id\":\"i\",\"text\":\"MORE\",\"after\":\"g\"}\n" asked$
   true mark$ file-status nip  false mark$ file-status nip -> 0 0 0 }T
unmarked
T{ two{ s\" WORKS\"" after-g  s\" \"cpu\":" h-number 380 > -> 0 true }T
\ The time of a quick run belongs to its own attempt, not to the next one too.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"i\",\"text\":\"WAITS\",\"after\":\"g\"}\n{\"id\":\"h\",\"text\":\"GOOD\"}\n" asked$
   s\" \"all\":" h-number  s\" \"elaborate\":" h-number -  s\" \"check\":" h-number -  1100 < -> 0 true }T
\ One that another took the place of is gone: from the start file then, and told so.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"m\",\"text\":\"MORE\",\"after\":\"g\",\"quick\":true}\n{\"id\":\"l\",\"text\":\"LESS\",\"after\":\"g\",\"quick\":true}\n{\"id\":\"n\",\"text\":\"MORE\",\"after\":\"m\",\"quick\":true}\n{\"id\":\"o\",\"text\":\"MORE\",\"after\":\"l\",\"quick\":true}\n" asked$
   s\" \"status\":\"accepted\"" told#  s\" \"status\":\"accepted-after\"" told#  s\" \"after\":\"g\"" told#  s\" \"after\":\"m\"" told?  s\" \"after\":\"l\"" told?
   s" p" declares?  s" more" declares? -> 0 3 2 2 false false 2 3 }T
\ Errors of Lean's do no harm to the next one. A refusal, something not supported, or no
\ end of the text: nobody goes on from that.
T{ warm{ s\" {\"id\":\"w\",\"text\":\"WRONG\",\"keep\":true}\n{\"id\":\"m\",\"text\":\"MORE\",\"after\":\"w\"}\n" asked$
   s\" \"id\":\"w\",\"status\":\"rejected\"" told?  s\" \"id\":\"m\",\"status\":\"accepted\"" told?  s\" \"after\":\"w\"" told?
   -> 0 true true true }T
: gone-on? ( c-addr u -- n1 n2 flag )   \ after a text of that name, with keep; how often kept
  s\" {\"id\":\"b\",\"keep\":true,\"seconds\":2,\"text\":\"" 2swap s+
  s\" \"}\n{\"id\":\"m\",\"text\":\"MORE\",\"after\":\"b\"}\n" s+ asked$
  s\" ,\"kept\":true," told#  s\" \"after\":\"b\"" told? ;
T{ warm{ s" REFUSED" gone-on?  s\" \"wrongAttempts\":1," told? -> 0 1 false true }T
\ ... and its process is ended.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"text\":\"COUNTS\"}\n{\"id\":\"r\",\"text\":\"REFUSED\",\"keep\":true}\n{\"text\":\"COUNTS\"}\n" asked$
   s" copies: 2 " told#  s" copies: 1 " told# -> 0 1 1 }T
T{ warm{ s" LACKS" gone-on?  s\" \"id\":\"b\",\"status\":\"undecided\"" told? -> 0 1 false true }T
T{ warm{ s" ASKS" gone-on?  warm{ s" OPENS" gone-on? -> 0 1 false 0 1 false }T
T{ warm{ s" ENDS" gone-on?  s\" \"id\":\"b\",\"status\":\"undecided\",\"code\":2," told? -> 0 1 false true }T
\ (WORKS spends 200 ms of its own before; how much of its time a loop gets is the machine's.)
T{ warm{ s" WORKS LOOPS" gone-on?  s\" \"id\":\"b\",\"status\":\"limit\",\"code\":3," told?  s\" \"cpu\":" told-number 199 >
   -> 0 1 false true true }T
T{ warm{ s\" import X\\nGOOD" gone-on?  s\" \"id\":\"b\",\"status\":\"other-imports\"" told? -> 0 1 false true }T
\ One that was stopped while it went on harms not the one it went on from.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"a\",\"text\":\"LOOPS\",\"after\":\"g\",\"seconds\":1}\n{\"id\":\"b\",\"text\":\"ENDS\",\"after\":\"g\"}\n{\"id\":\"m\",\"text\":\"MORE\",\"after\":\"g\"}\n" asked$
   s\" \"after\":\"g\"" told#  s\" \"id\":\"a\",\"status\":\"limit\"" told?  s\" \"id\":\"m\",\"status\":\"accepted\"" told?
   judged# -> 0 3 true true 3 1 }T
\ The start file can be a LeanForth text, and what its reader kept of it is not there for an
\ attempt: not for one that ends, nor for one that others can go on from.
: text-began ( -- ) mk-empty-array tx tx-order ! ;
T{ warm{ ' text-began is import-world
   s\" {\"text\":\"RECORD GOOD\"}\n{\"id\":\"g\",\"text\":\"RECORD GOOD\",\"keep\":true}\n" asked$
   s" record: 0 " told#  s" record: -1 " told# -> 0 2 0 }T
\ Nobody goes on from a LeanForth text, and one goes on from nothing, a Lean text least of
\ all. (What they are worth is tests/elab/elab_warm.py's: no reader has read them here, so
\ that the report has nothing to print of them.)
T{ s" start.lf" warm-of{
   s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"h\",\"text\":\"TELLS LESS\",\"after\":\"g\",\"quick\":true}\n" asked$
   s\" ,\"kept\":false" told#  s\" \"after\":" told?  s" texts: 1 " told#
   s\" \"notAfter\":\"a LeanForth text goes on from no" told# -> 0 2 false 1 1 }T
: try.lf ( -- c-addr u ) s" elab-warm-try.lf" scratch-file ;
: lf-after-lean ( -- c-addr u )
  s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"after\":\"g\",\"keep\":false,\"quick\":true,\"file\":\"" try.lf s+ s\" \"}\n" s+ ;
s" TELLS LESS" try.lf written
T{ warm{ lf-after-lean asked$  s\" \"after\":" told?  s" texts: 1 " told#  s\" \"notAfter\":" told#
   -> 0 false 1 1 }T
try.lf delete-file throw
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"text\":\"LESS\",\"after\":\"g\",\"keep\":false}\n" asked$  s\" \"notAfter\":" told? -> 0 false }T
\ More than there may be: the next one begins at the start file.
: chain$ ( n -- c-addr u )
  s\" {\"id\":\"0\",\"text\":\"GOOD\",\"keep\":true}\n" rot 1 do
    s\" {\"text\":\"LESS\",\"id\":\"" s+ i u>decimal s+ s\" \",\"after\":\"" s+ i 1- u>decimal s+ s\" \"}\n" s+ loop ;
T{ warm{ bases-most 3 + chain$ asked$  s\" \"status\":\"accepted\"" told#  s\" ,\"after\":\"" told#
   s\" ,\"kept\":true," told# -> 0 bases-most 3 +  bases-most 1+  bases-most 3 + }T
\ Its limits are those of any attempt.
T{ warm{ s\" {\"id\":\"a\",\"text\":\"TAKES\",\"memoryMB\":1000,\"keep\":true}\n{\"id\":\"b\",\"text\":\"TAKES\",\"memoryMB\":100,\"keep\":true}\n" asked$
   s" took it" told#  s" took none" told# -> 0 1 1 }T
\ The process that is gone on from ended: from the start file.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"h\",\"text\":\"LESS\",\"keep\":true,\"after\":\"g\"}\n{\"id\":\"k\",\"text\":\"KILLS\",\"after\":\"h\"}\n{\"id\":\"m\",\"text\":\"MORE\",\"after\":\"g\"}\n" asked$
   s\" \"id\":\"k\",\"status\":\"limit\"" told?  s\" \"id\":\"m\",\"status\":\"accepted\"" told? -> 0 true true }T
\ What the attempt said: Lean's messages, and other text.
T{ warm{ s\" {\"text\":\"SAYS\"}\n" asked$
   s\" \"messages\":[{\"severity\":\"error\",\"line\":3,\"column\":4,\"text\":\"no\"},{\"severity\":\"warning\",\"text\":\"hm\"}],\"printed\":\"{\\\"severity\\\":1}\\n7\\nplain\\nsaid by the attempt\\n\"" told?
   -> 0 true }T
\ Requests that are none, its state, and its end; a name of a file.
s" elab-warm-attempt" scratch-file 2constant attempt$
s" WRONG" attempt$ written
T{ warm{ s\" {\"id\":\"a\",\"op\":\"status\"}\n{\"id\":\"b\"}\n[\n" attempt$ s+ s\" \n{\"id\":\"c\",\"op\":\"end\"}\n{\"text\":\"GOOD\"}\n" s+
   asked$ -> 0 }T
T{ s\" \"id\":\"a\",\"status\":\"ready\"" told?  s\" \"id\":\"b\",\"status\":\"line-refused\",\"code\":4,\"reason\":\"" told?
   s\" \"status\":\"line-refused\"" told#  s\" \"status\":\"rejected\",\"code\":1,\"file\":\"" told?
   s\" \"id\":\"c\",\"status\":\"ending\"" told?  s\" \"attempts\":1," told?  s\" \"status\":\"accepted\"" told?
   -> true true 2 true true true false }T
attempt$ delete-file throw
\ A line that is too long, and the next one.
: long-line ( -- c-addr u )
  line-most 100 + dup allocate throw swap 2dup [char] x fill  s\" \n{\"text\":\"GOOD\"}\n" s+ ;
T{ warm{ long-line asked$  s" the line is too long" told#  s\" \"status\":\"accepted\"" told# -> 0 1 1 }T
\ Another header: Lean would import again.
T{ warm{ s\" {\"text\":\"import X\\nGOOD\"}\n{\"text\":\"GOOD\"}\n" asked$
   s\" \"status\":\"other-imports\",\"code\":4," told#  s\" \"status\":\"accepted\"" told# -> 0 1 1 }T
\ The waiting process lost: made again.
T{ warm{ s\" {\"id\":\"a\",\"text\":\"KILLS\"}\n{\"id\":\"b\",\"text\":\"GOOD\"}\n" asked$
   s\" \"id\":\"a\",\"status\":\"limit\",\"code\":3," told?  s" was lost: it is made again" told?
   s\" \"id\":\"b\",\"status\":\"accepted\"" told? -> 0 true true true }T
\ Proofs of imports: checked by the first attempt, believed by the next, written at the end.
: over-module ( -- ) kept-imports parsed-imports !  ['] over-kept is import-world ;
store$ delete-file drop
T{ warm{ over-module s\" {\"id\":\"a\",\"text\":\"KEPT\"}\n{\"id\":\"b\",\"text\":\"KEPT\"}\n" asked$
   s\" \"importedChecked\":1,\"importedKept\":0,\"importedTrusted\":0," told#
   s\" \"importedChecked\":0,\"importedKept\":1,\"importedTrusted\":0,\"keptFrom\":\"" told#
   s\" \"status\":\"accepted\"" told#  stored? -> 0 1 1 2 true }T
\ (Not by one with own seeds of other bytes, as in elab-runs.fs.)
: own-kept$ ( c-addr u -- n1 n2 )   \ its status, and how many proofs it believed
  2>r warm{ 2r> own-seeds,  over-module s\" {\"text\":\"KEPT\"}\n" asked$
  s\" \"importedChecked\":0,\"importedKept\":1,\"importedTrusted\":0,\"keptFrom\":\"" told# ;
T{ own-1$ own-kept$  own-1$ own-kept$  own-2$ own-kept$ -> 0 0 0 1 0 0 }T
\ ---- What an attempt needs for the first time is made for the next ones
\ (cli/warm-learn.fs): a function compiled, a constant of the imports in the kernel's session.
: late-bodies ( -- ) ['] compiles-late is import-world ;
: made# ( -- now before ) s" made now" told#  s" made before" told# ;
T{ warm{ late-bodies s\" {\"text\":\"USES\"}\n{\"text\":\"USES\"}\n{\"text\":\"GOOD\"}\n" asked$  made#
   s\" \"status\":\"accepted\"" told# -> 0 1 1 3 }T
: over-real ( -- ) over-kept  ['] learned-kenv ['] file-kenv replace-word ;
: real-module ( -- ) over-module  ['] over-real is import-world ;
T{ warm{ real-module s\" {\"text\":\"STATE KEPT\"}\n{\"text\":\"STATE KEPT\"}\n{\"text\":\"STATE KEPT\"}\n" asked$
   s" kept there: 0 slots: 0 strangers: 0 noted: 0 " told#  s" kept there: -1 slots: 2 strangers: 0 noted: 0 " told#
   s\" \"status\":\"accepted\"" told# -> 0 1 2 3 }T
\ Names that are not among the imports leave nothing, whoever says them.
T{ warm{ real-module s\" {\"text\":\"FORGES\"}\n{\"text\":\"STATE KEPT\"}\n" asked$
   s" kept there: -1 slots: 2 strangers: 0 noted: 0 " told# -> 0 1 }T
\ The time is over in the middle of a closure, after two of its steps: it is left there, and
\ the process goes on. No room for more: none is taken.
: long-closure ( names -- ) drop  5 0 do 1 closure-steps +!  ?enough loop ;
: two-made? ( -- flag ) closure-steps @ 1 > ;
: hurried ( -- )
  over-real  ['] two-made? ['] late? replace-word
  ['] long-closure ['] ks-need-names replace-word ;
: never-more ( -- false ) false ;
: roomless ( -- ) over-real  ['] never-more ['] more-slots? replace-word ;
T{ warm{ real-module ' hurried is import-world  s\" {\"text\":\"KEPT\"}\n{\"text\":\"STATE KEPT\"}\n" asked$
   s" steps: 2 " told#  s\" \"status\":\"accepted\"" told# -> 0 1 2 }T
T{ warm{ real-module ' roomless is import-world  s\" {\"text\":\"KEPT\"}\n{\"text\":\"STATE KEPT\"}\n" asked$
   s" kept there: 0" told#  s\" \"status\":\"accepted\"" told# -> 0 1 2 }T
\ A text that makes an Environment of its own, with another `kept`: the same answer alone
\ and after one that taught the first process its name: a new process that has none runs it
\ again, with all of its time though the imports take longer, and learns no constant; so it
\ is made anew once, however often such texts come. An attempt can say so itself.
: imports-loaded ( -- c-addr u ) s" elab-warm-loads" scratch-file ;
: load-noted ( -- )
  imports-loaded 2dup r/w open-file if drop r/w create-file throw else nip nip then {: f :}
  f file-size throw f reposition-file throw  s" x" f write-file throw  f close-file throw ;
: loads# ( -- n )
  imports-loaded r/o open-file throw dup file-size throw drop swap close-file throw
  imports-loaded delete-file throw ;
: counted-module ( -- ) over-module  [: load-noted over-real ;] is import-world ;
: slow-module ( -- ) over-module  [: load-noted 7000 sleep-ms over-real ;] is import-world ;
T{ warm{ counted-module s\" {\"text\":\"APART\"}\n" asked$
   s" refused: 0" told#  s\" \"status\":\"accepted\"" told#  loads# -> 0 1 1 1 }T
T{ warm{ counted-module
   s\" {\"text\":\"KEPT\"}\n{\"text\":\"APART\"}\n{\"text\":\"APART\"}\n{\"text\":\"STATE KEPT\"}\n" asked$
   s" refused: 0" told#  s" refused: 1" told#  s\" \"status\":\"accepted\"" told#
   s" kept there: 0" told#  loads# -> 0 2 0 4 1 2 }T
T{ warm{ slow-module s\" {\"text\":\"KEPT\"}\n{\"text\":\"APART\",\"seconds\":1}\n" asked$
   s\" \"status\":\"accepted\"" told#  loads# -> 0 2 2 }T
\ One that is kept too, and the next goes on from it.
T{ warm{ counted-module
   s\" {\"text\":\"KEPT\"}\n{\"id\":\"g\",\"text\":\"APART\",\"keep\":true}\n{\"text\":\"KEPT\",\"after\":\"g\",\"keep\":false}\n" asked$
   s\" \"status\":\"accepted\"" told#  s\" \"after\":\"g\"" told#  loads# -> 0 3 1 2 }T
\ The run alone of one that goes on from another is the one that is misled: its answer names
\ no process that is gone.
T{ warm{ counted-module
   s\" {\"id\":\"g\",\"text\":\"NOTHING\",\"keep\":true}\n{\"text\":\"KEPT\"}\n{\"id\":\"h\",\"text\":\"APART\",\"after\":\"g\",\"keep\":true}\n" asked$
   s\" \"status\":\"accepted\"" told#  s\" \"after\":\"g\"" told#  s\" \"kept\":false" told#  loads# -> 0 2 1 1 2 }T
\ And when the imports cannot be loaded again: `warm` ends and says so.
: loaded-once ( -- )
  imports-loaded file-status nip 0= if 3 process-end then  load-noted over-real ;
T{ warm{ over-module  ' loaded-once is import-world  s\" {\"text\":\"KEPT\"}\n{\"text\":\"APART\"}\n" asked$
   s" the imports could not be loaded again" told?  s\" \"status\":\"accepted\"" told#  loads# -> 5 true 1 1 }T
T{ warm{ counted-module s\" {\"text\":\"CLAIMS\"}\n{\"text\":\"CLAIMS\"}\n{\"text\":\"KEPT\"}\n" asked$
   s\" \"status\":\"fault\"" told#  s\" \"status\":\"accepted\"" told#  loads# -> 0 2 1 2 }T
\ One that others go on from teaches nobody, and neither does one that goes on from it;
T{ warm{ late-bodies s\" {\"id\":\"g\",\"text\":\"USES\",\"keep\":true}\n{\"text\":\"USES\"}\n{\"text\":\"USES\"}\n" asked$  made# -> 0 2 1 }T
T{ warm{ late-bodies s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"text\":\"USES\",\"after\":\"g\",\"quick\":true,\"keep\":false}\n{\"text\":\"USES\",\"after\":\"g\",\"quick\":true,\"keep\":false}\n" asked$
   made# -> 0 2 0 }T
\ the run alone beside it does.
T{ two{ late-bodies s\" USES\"" after-g  made#  two{ late-bodies s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"h\",\"text\":\"USES\",\"after\":\"g\"}\n{\"text\":\"USES\"}\n" asked$
   made# -> 0 1 0 0 1 1 }T
\ An attempt can say what it likes: names that are none do nothing, the others what a text
\ that uses them does; the answers are the same.
T{ warm{ late-bodies s\" {\"text\":\"FORGES\"}\n{\"text\":\"USES\"}\n" asked$  made#  s\" \"status\":\"accepted\"" told# -> 0 0 1 2 }T
\ What cannot be made ready ends the process that waits: the next attempt has a limit as
\ its answer, told as such, and the one after it a new process.
T{ warm{ late-bodies s\" {\"text\":\"USES UNFIT\"}\n{\"id\":\"b\",\"text\":\"GOOD\"}\n{\"text\":\"GOOD\"}\n" asked$  s\" \"status\":\"accepted\"" told#
   s" was lost: it is made again" told#  s\" \"id\":\"b\",\"status\":\"limit\",\"code\":3," told? -> 0 2 1 true }T
\ So does one that leaves the kernel's session half done.
: session-broken ( c-addr u -- ) 2drop  true kss kss-broken ! ;
: breaks-session ( -- ) over-real  ['] session-broken ['] learn-constant replace-word ;
T{ warm{ real-module ' breaks-session is import-world  s\" {\"text\":\"KEPT\"}\n{\"id\":\"b\",\"text\":\"GOOD\"}\n" asked$
   s\" \"id\":\"b\",\"status\":\"limit\",\"code\":3," told?  s\" \"status\":\"accepted\"" told# -> 0 true 1 }T
\ Nothing is learned, and the answers are the same, when the file has no imports, or its
\ kernel does not take one. A session that a function's compiling has broken ends the process.
: without-imports ( -- ) over-real  imports-gone on ;
: one-refused ( names -- )
  drop  s" not this one" msg-new outcome-unsupported cl-refuse  1 closure-steps +! ;
: refuses-one-constant ( -- )
  over-real  ['] one-refused ['] ks-need-names replace-word ;
: breaks-early ( -- ) over-real  ['] session-broken ['] learn-body replace-word ;
T{ warm{ real-module ' without-imports is import-world
   s\" {\"text\":\"KEPT\"}\n{\"text\":\"STATE KEPT\"}\n" asked$
   s" kept there: 0" told#  s\" \"status\":\"accepted\"" told# -> 0 1 2 }T
T{ warm{ real-module ' refuses-one-constant is import-world
   s\" {\"text\":\"KEPT\"}\n{\"text\":\"STATE KEPT\"}\n" asked$
   s" steps: 1 kept there: 0" told#  s\" \"status\":\"accepted\"" told# -> 0 1 2 }T
T{ warm{ real-module ' breaks-early is import-world
   s\" {\"text\":\"KEPT\"}\n{\"text\":\"FORGES\"}\n{\"id\":\"b\",\"text\":\"KEPT\"}\n" asked$
   s\" \"id\":\"b\",\"status\":\"limit\",\"code\":3," told? -> 0 true }T
\ The lines on their way: cut off when the last one says how long they are, else not.
: cut-as? ( c-addr u c-addr' u' -- flag n )   \ the rest is that text; bytes kept
  2>r learned-cut 2r> compare 0=  wl wl-text slab-count ;
T{ s\" u 1\n\nf A.b\nc C\nlearned 11" s\" u 1\n" cut-as? -> true 11 }T
T{ s\" \nlearned 1" s" " cut-as?  s" " s" " cut-as?  s\" u 1\n" s\" u 1\n" cut-as? -> true 1 true 0 true 0 }T
T{ s\" u\nlearned 3" 2dup cut-as?  s\" u\nlearned -1" 2dup cut-as?  s\" u\nlearned 99999999999999999999" 2dup cut-as?
   s\" u\nlearned" 2dup cut-as?  s\" u\nlearned 2\n" 2dup cut-as? -> true 0 true 0 true 0 true 0 true 0 }T
T{ s\" u\nlearned 2" s" " cut-as? -> true 2 }T
\ Each name once, in its kind; one that its dotted text does not give again is left out.
create told-slab /slab allot
: constant$ ( name -- c-addr u ) 1 told-slab units-anew  told-slab swap constant+ drop  told-slab slab-data ;
T{ s" A" nm s" b" mk-string name-mk-str constant$ s\" c A.b\n" compare  s" A.b" nm constant$ nip -> 0 0 }T
T{ s" A" nm 3 box name-mk-num constant$ nip -> 0 }T
T{ 0 box constant$ nip -> 0 }T
variable lines-met
: line-met-too ( c-addr u -- ) nip lines-met +! ;
: later ( -- us ) steady-us 60000000 + ;
: lines-of ( xt until -- n )   \ the bytes of the names of that kind, met until then
  wl wl-until !  0 lines-met !  learned-each  lines-met @ ;
: f-met ( c-addr u -- ) s" f " behind if line-met-too then ;
: c-met ( c-addr u -- ) s" c " behind if line-met-too then ;
: x-met ( c-addr u -- ) s" x " behind if line-met-too then ;
T{ s\" \nf A.b\nc C\nf D\nlearned 15" learned-cut 2drop
   ' f-met later lines-of  ' c-met later lines-of  ' x-met later lines-of  ' f-met steady-us 1- lines-of -> 4 1 0 0 }T
told-slab slab-free
\ No more than there may be.
get-order lf-il order+
: noted# ( n -- n' ) learning-begun  0 ?do slow-info body-met loop  wl wl-bodies slab-count  false wl wl-noting ! ;
set-order
T{ learn-most 2 + noted#  3 noted# -> learn-most 3 }T
\ Nor more constants, looked for from where the session was before the attempt.
variable slots-seen
: slot-seen ( slab d -- slab ) drop  1 slots-seen +! ;
: slots-seen# ( from -- n )   \ in a process of its own, as it changes a word
  ['] slot-seen ['] slot+ replace-word  [: learn-most 10 + ;] ['] ks-slots# replace-word
  wl wl-from !  0 slots-seen !  told-slab slots+ drop  slots-seen @ ;
: slots-told ( from -- n )
  process-fork dup 0= if drop slots-seen# learn-most = 1 and process-end then
  nip process-ended status-code drop ;
: slots-few ( -- n )
  process-fork dup 0= if drop learn-most 7 + slots-seen# process-end then
  process-ended status-code drop ;
T{ 0 slots-told  slots-few -> 1 3 }T
\ Two proofs of one theorem over different axioms: elab asks another process, warm says so.
: two-seen ( -- ) settled two-proofs-seen ;
' two-seen is before-run
T{ warm{ over-module s\" {\"text\":\"KEPT\"}\n" asked$
   s\" \"status\":\"undecided\",\"code\":2," told?  s" use leanforth elab" told?  s\" \"status\":\"accepted\"" told?
   -> 0 true true false }T
\ A module file that is another one now: no answer more.
: files-change ( -- ) settled [: 2drop false ;] ['] stat-unchanged? replace-word ;
' files-change is before-run
T{ warm{ over-module s\" {\"text\":\"KEPT\"}\n{\"text\":\"GOOD\"}\n" asked$
   s\" \"status\":\"imports-changed\",\"code\":3," told#  s\" \"status\":\"stopped\"" told#  s\" \"status\":\"accepted\"" told?
   -> 3 1 1 false }T
' settled is before-run

\ ---- The start.
: one$ ( -- n ) s\" {\"text\":\"GOOD\"}\n" asked$ ;
: start-failed? ( -- flag ) s\" \"status\":\"start-failed\"" told#  1 =  s\" \"ready\"" told? 0= and ;
T{ s" gone.lean" warm-of{ one$ start-failed? -> 4 true }T
header-fails on
T{ warm{ one$ start-failed? -> 1 true }T
header-fails off   header on
T{ warm{ one$ start-failed?  s" a start file with a `module` header is not supported yet" told? -> 2 true true }T
header off
\ An import that ends the process, or throws.
: refused-import ( -- ) settled  [: 3 process-end ;] is text-imported ;
' refused-import is before-run
T{ warm{ one$ start-failed?  s" the imports could not be loaded" told? -> 5 true true }T
' settled is before-run
\ Its options.
: refuses ( c-addr u -- n flag )
  s" warm is not given with " 2swap s+ {: a u :}  one$  a u told? ;
T{ warm{ s" --final" arg+ s" --final" refuses   warm{ s" --trust-imports" arg+ s" --trust-imports" refuses
   warm{ s" --no-kept" arg+ s" --no-kept" refuses   warm{ s" --times" arg+ s" --times" refuses
   warm{ s" --compare" arg+ list$ arg+ s" --compare" refuses   warm{ s" -o" arg+ list$ arg+ s" -o" refuses
   warm{ s" --separate" arg+ s" the options of a list" refuses
   -> 4 true 4 true 4 true 4 true 4 true 4 true 4 true }T
T{ warm{ s" --max-seconds" arg+ s" 7" arg+ s" --max-memory" arg+ s" 2000" arg+ one$
   s\" \"secondsMost\":7,\"memoryMBMost\":2000}" told?  s\" \"status\":\"accepted\"" told? -> 0 true true }T
\ No copies of a process here; and no memory for the ways.
: no-copies-here ( -- ) settled [: false ;] ['] copies? replace-word ;
' no-copies-here is before-run
T{ warm{ one$  s" this system makes no copies of a process" told? -> 2 true }T
T{ warm{ s" --packed" arg+ s" x" arg+ one$  s" usage: warm" told? -> 4 true }T
: no-memory-here ( -- ) settled [: drop outcome-exhausted ;] ['] attempts-ready replace-word ;
' no-memory-here is before-run
T{ warm{ one$  s\" \"status\":\"stopped\",\"code\":3,\"reason\":\"no memory\"" told? -> 3 true }T
\ (Of the memory for the next waiting process too: a limit, no fault.)
: no-block-here ( -- ) settled [: 2drop outcome-full ;] ['] block-zeroed replace-word ;
' no-block-here is before-run
T{ warm{ one$  s\" \"status\":\"stopped\",\"code\":3,\"reason\":\"no memory\"" told? -> 3 true }T
\ Nothing is said to the asker before there is a way to it.
: no-tools ( -- ) settled [: -59 throw ;] ['] json-tools-made replace-word ;
' no-tools is before-run
T{ warm{ one$  printed# @ -> 5 0 }T
\ A check whose report is none, or says nothing, is never one that accepts.
: reports ( c-addr u -- ) msg-new 1 item it-record ! ;
: no-report ( -- ) settled [: s" [" reports ;] ['] all-copied replace-word ;
' no-report is before-run
T{ warm{ one$  s\" \"status\":\"fault\",\"code\":5,\"reason\":\"there is no report\"" told?  s" accepted" told?
   -> 0 true false }T
: bare-report ( -- )
  settled [: s\" {\"report\":[{\"notProved\":\"x\",\"keptTo\":1}]}" reports  exit-undecided 1 item it-status ! ;] ['] all-copied replace-word ;
' bare-report is before-run
T{ warm{ one$  s\" \"status\":\"undecided\"" told?  s" accepted" told? -> 0 true false }T
\ (A status that elab does not have, and an answer that is no JSON text.)
T{ 9 warm-word s" fault" compare -> 0 }T
T{ s" " lean-message? -> false }T
T{ bytes-new ' byte+ jl jw-start warm-ended -> false }T
\ The waiting process gone before it is asked, and one that cannot be made again.
: helper-gone ( -- ) settled [: attempts-end true ;] ['] ?files-same replace-word ;
' helper-gone is before-run
T{ warm{ one$  s" was lost: it is made again" told#  s\" \"status\":\"limit\",\"code\":3," told? -> 0 1 true }T
\ The run beside is ended when Lean reports an error in the other: it comes not so far that
\ it marks a file. (Before each attempt there is more time than that needs.)
: takes-its-time ( -- ) settled [: 900 sleep-ms true ;] ['] ?files-same replace-word ;
' takes-its-time is before-run
attempt$ delete-file drop
: attempt-marked? ( -- flag ) attempt$ file-status nip 0= ;
T{ two{ s\" {\"id\":\"g\",\"text\":\"LEAVES\",\"keep\":true}\n{\"id\":\"h\",\"text\":\"LATE\",\"after\":\"g\"}\n{\"text\":\"GOOD\"}\n" asked$
   s\" \"judged\":\"after\"" told#  attempt-marked? -> 0 1 false }T
' settled is before-run
\ No process of the chain but the first runs it beside: the third text marks a file where
\ it would be the second one run.
T{ two{ s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"h\",\"text\":\"LESS\",\"after\":\"g\"}\n{\"id\":\"i\",\"text\":\"SECOND WAITS\",\"after\":\"h\"}\n" asked$
   s\" \"judged\":\"alone\"" told#  attempt-marked? -> 0 3 false }T
\ One that could not be begun, or was not there when it was asked for: it is run then.
: begins-none ( -- ) [: ;] ['] alone-begun replace-word ;
T{ two{ ' begins-none is import-world  s\" MORE\"" after-g
   s\" \"id\":\"h\",\"status\":\"accepted\",\"code\":0," told?  judged# -> 0 true 2 0 }T
: once-only ( -- ) attempt$ file-status nip 0= if 3 process-end then ;
: made-once ( -- ) attempt$ delete-file drop  settled ;
' made-once is before-run
T{ warm{ ' once-only is import-world  s\" {\"text\":\"KILLS MARKS\"}\n{\"text\":\"GOOD\"}\n" asked$
   s\" \"status\":\"stopped\",\"code\":5,\"reason\":\"the imports could not be loaded again\"" told?
   s\" \"status\":\"accepted\"" told? -> 5 true false }T
attempt$ delete-file throw   ' settled is before-run
\ In the process that waits: no memory for copies, a copy refused, and no question more.
: refuses-copies ( -- ) [: 2drop 2drop outcome-exhausted ;] ['] copies-init replace-word ;
T{ warm{ ' refuses-copies is import-world  one$  start-failed? -> 5 true }T
\ (That process hears as many questions here as it is given, and then ends by itself.)
variable hears#
: hears-some ( helper -- c-addr u true | false )
  hears# @ 0= if drop false exit then  -1 hears# +!
  dup hp-anew  begin dup hp-whole? 0= while dup hp-read drop repeat swap hp-heard ;
: hears ( n -- ) hears# !  ['] hears-some ['] helper-question replace-word ;
: refuses-one ( -- ) 2 hears  [: 2drop drop outcome-full ;] ['] copy-start replace-word ;
T{ warm{ ' refuses-one is import-world  s\" {\"id\":\"a\",\"text\":\"GOOD\"}\n{\"id\":\"b\",\"text\":\"GOOD\"}\n" asked$
   s\" \"id\":\"a\",\"status\":\"limit\",\"code\":3," told?  s" the system refused to make a copy of the process" told?
   s" was lost: it is made again" told? -> 0 true true true }T
\ One that is kept: refused before it is made, and when it makes a copy to hand over. (A
\ process that is stopped is waited for here, so that its counts are written.)
: refuses-base ( -- ) [: 2drop drop outcome-full ;] ['] helper-start replace-word ;
: ends-by-itself ( copies -- )
  begin dup copies-now ?dup if copy-done then  dup copies-running while 5 sleep-ms repeat drop ;
: lets-end ( -- ) settled  ['] ends-by-itself ['] copies-stop replace-word ;
' lets-end is before-run
: not-kept? ( c-addr u -- n flag1 flag2 )   \ a text's word, asked with keep
  s\" {\"id\":\"g\",\"keep\":true,\"seconds\":1,\"text\":\"" 2swap s+ s\" \"}\n" s+ asked$
  s\" \"id\":\"g\",\"status\":\"limit\",\"code\":3," told?  s\" ,\"kept\":false" told? ;
T{ warm{ ' refuses-base is import-world  s" GOOD" not-kept?
   s" the system refused to make a copy of the process" told? -> 0 true true true }T
T{ warm{ s" REFUSES" not-kept?
   s" the system refused to make a copy of the process" told? -> 0 true true true }T
T{ warm{ s" WAITS" not-kept? -> 0 true true }T
\ An example that no command is known for is told, beside one that has its command.
T{ warm{ s\" {\"id\":\"g\",\"text\":\"STRAY\",\"keep\":true}\n" asked$  s" example" declares? -> 0 2 }T
' settled is before-run
: hears-one ( -- ) 1 hears ;
T{ warm{ ' hears-one is import-world  one$  s" was lost: it is made again" told? -> 0 true }T
: hears-none ( -- ) 0 hears ;
T{ warm{ ' hears-none is import-world  one$  start-failed? -> 5 true }T
: starts-none ( -- ) settled [: 2drop drop outcome-full ;] ['] helper-start replace-word ;
' starts-none is before-run
T{ warm{ one$  start-failed? -> 5 true }T
\ A start file that ends without a status is a fault too. (The word replaced stays so: only a
\ start that fails asks for it, and none does below.)
[: false ;] ' start-ended replace-word
T{ warm{ one$ -> 5 }T
\ Seeds that lack Lean's own function.
: lacks-process ( -- )
  settled [: 2dup s" Lean.Language.Lean.process" compare 0= if 2drop 0 exit then
    lean-decls search-wordlist if >body else 0 then ;] ['] info-find replace-word ;
' lacks-process is before-run
T{ warm{ one$  s" the seeds lack Lean's front end" told? -> 4 true }T
' settled is before-run
\ A header that Lean's parser refuses is the attempt's own fault.
T{ warm{ s\" {\"id\":\"a\",\"text\":\"import? HEADLESS\"}\n{\"id\":\"b\",\"text\":\"GOOD\"}\n" asked$
   s\" \"id\":\"a\",\"status\":\"accepted\"" told?  s\" \"id\":\"a\",\"status\":\"other-imports\"" told?
   s\" \"id\":\"b\",\"status\":\"accepted\"" told? -> 0 false false true }T
\ An answer of the waiting process that is none; and the records let go.
T{ s\" 0 \n0 0 0 0 9 \nabc" heard-parts  s\" 99 \n0 0 0 0 1 \nabc" heard-parts
   s\" 3 \nxyz0 x 7 1 2 \nabc" heard-parts -> false false true }T
T{ ap ap-spent @  ap ap-own @  ap ap-kept @  ap-before s" xyz" compare
   ap-printed s" ab" compare  ap-units s" c" compare -> 0 7 1 0 0 0 }T
T{ 1 9 wa wa-copies copies-init ok?  dup wa wa-serves !  9 attempts-ready ok?  wa-free
   wa wa-serves @  chain-next -> true true false 0 }T
\ Ctrl-C between two attempts: 130, and no answer that looks like one.
: breaks-off ( -- ) settled [: -28 throw ;] ['] try-asked replace-word ;
' breaks-off is before-run
T{ warm{ one$  s\" \"status\":" told# -> 130 1 }T
' settled is before-run
\ Nobody reads the answers: it ends.
: unread$ ( c-addr u -- n )
  stdout flush-file drop  pipe-open drop pipe-open drop {: a u q-r q-w a-r a-w :}
  pipe-ends-told  process-fork ?dup 0= if q-w fd-close a-r fd-close q-r a-w warm-in then
  q-r fd-close a-w fd-close a-r fd-close  a u q-w fd-write-all drop
  process-ended status-code drop  q-w fd-close ;
T{ warm{ s\" {\"text\":\"GOOD\"}\n" unread$ -> 0 }T
\ With seeds that LeanForth does not know every answer says so (ADR 0040).
: seeds-asked$ ( -- n f1 f2 )
  warm{ s\" {\"id\":\"a\",\"text\":\"GOOD\"}\n" asked$
  s\" \"seeds\":\"other\",\"status\":\"ready\"" told?  s\" \"seeds\":\"other\",\"id\":\"a\",\"status\":" told? ;
T{ seeds-asked$  2 ' seeds-asked$ strangely -> 0 false false 0 true true }T
\ Its words: never `accepted`, whoever named them; what is not proved or wrong has its own.
: words-asked$ ( -- n u1 u2 u3 u4 )   \ after warm{ and more options
  s\" {\"id\":\"g\",\"text\":\"GOOD\",\"keep\":true}\n{\"id\":\"q\",\"text\":\"GOOD MORE\",\"after\":\"g\",\"quick\":true}\n{\"id\":\"x\",\"text\":\"AXIOM\"}\n{\"id\":\"w\",\"text\":\"WRONG\"}\n"
  asked$  s\" \"status\":\"accepted\"" told#  s\" \"status\":\"accepted-after\"" told#
  s\" \"status\":\"not-proved\"" told#  s\" \"status\":\"rejected\"" told# ;
: g-is? ( c-addr u -- flag ) s\" \"id\":\"g\",\"status\":\"" 2swap s+ told? ;
: other-asked$ ( -- n u1 u2 u3 u4 f ) warm{ words-asked$  s\" accepted-other-seeds\",\"code\":6," g-is? ;
: own-asked$ ( -- n u1 u2 u3 u4 f ) warm{ own{ words-asked$  s\" accepted-own-seeds\",\"code\":0," g-is? ;
T{ warm{ words-asked$ -> 0 1 1 1 1 }T
T{ 2 ' other-asked$ strangely -> 0 0 1 1 1 true }T
T{ 2 ' own-asked$ strangely -> 0 0 1 1 1 true }T
\ How many declarations were accepted is said as ever.
: count-asked$ ( -- n f ) warm{ s\" {\"id\":\"g\",\"text\":\"GOOD\"}\n" asked$  s\" ,\"declarations\":0" told? ;
T{ 2 ' count-asked$ strangely -> 0 false }T
\ A text that declares nothing gets its note with either code.
: empty-asked$ ( -- n f ) warm{ s\" {\"id\":\"g\",\"text\":\"NOTHING\"}\n" asked$  s" nothing is proved" told? ;
T{ empty-asked$  2 ' empty-asked$ strangely -> 0 true 0 true }T
' noop is before-run   ' noop is processed   ' noop is import-world   store$ delete-file drop
s" LEANFORTH_KEPT" unsetenv drop   s" LEAN_PATH" unsetenv drop
