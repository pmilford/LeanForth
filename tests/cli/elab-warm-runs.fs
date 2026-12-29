\ Whole runs of bin/leanforth warm (src/cli/warm.fs, warm-attempt.fs) with the double of
\ Lean's front end: the clean process, the one that waits and the copies of both. The real
\ ones are tests/elab/elab_warm.py's. Included in elab.fs after elab-runs.fs, whose words
\ are used; every run is in a copy of this process and ends by itself.

\ ---- The double of Lean's own function for a text (Lean.Language.Lean.process), which the
\ command replaces: it makes the imports, unless it gets what an earlier text came to.
variable old-given   \ true: the last call got one
variable header-fails   header-fails off
defer import-world   ' noop is import-world   \ the imports of the start file
get-order lf-il order+
: one-boxed ( -- obj ) 0 box 0 ctor-1 ;
: process-double ( setup old ctx w -- snap )
  drop drop  dup scalar? 0= dup old-given ! 0= if import-world text-imported then  2drop  one-boxed ;
get-order lf-il-private order+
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
: by-text ( -- )   \ what the code of an attempt does, by its text
  s" WRONG" in-text? if errors-only exit then
  s" ENDS" in-text? if ends-itself exit then
  s" LOOPS" in-text? if loops exit then
  s" LARGE" in-text? if large-one exit then
  s" REFUSES" in-text? if 2 bodies-refused +! then
  s" AXIOM" in-text? if by-axiom exit then
  s" KEPT" in-text? if s" t" PP s" kept" cst thm add  1 ends-with exit then
  s" SAYS" in-text? if says-all then
  s" TAKES" in-text? if 300000000 allocate if ." took none" else ." took it" then drop cr then
  s" WAITS" in-text? if 1100 sleep-ms then
  s" MARKS" in-text? if s" x" s" elab-warm-attempt" scratch-file written then
  s" KILLS" in-text? if 0 110 call-1 9 62 call-2 drop loops then   \ (the process that waits)
  old-given @ 0= if s" no header came" cr type cr then
  ." said by the attempt" cr  good ;

: warm-of{ ( c-addr u -- )
  begun{ false el el-no-kept !  ['] by-text is file  ['] noop is import-world  parsed-imports off  arg+ ;
: warm{ ( -- ) s" start.lean" warm-of{ ;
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
T{ s\" \"version\":\"0.1\",\"status\":\"ready\",\"start\":\"start.lean\",\"attempts\":0," told?
   s\" \"id\":\"a\",\"status\":\"accepted\",\"code\":0," told?  s\" \"id\":\"b\",\"status\":\"rejected\",\"code\":1," told?
   s\" \"id\":\"c\",\"status\":\"not-proved\",\"code\":0," told?
   s\" \"id\":\"d\",\"status\":\"undecided\",\"code\":2," told?  s\" \"id\":\"e\",\"status\":\"limit\",\"code\":3," told?
   s\" \"id\":\"f\",\"status\":\"accepted\",\"code\":0," told? -> true true true true true true true }T
T{ s" no header came" told?  s\" \"printed\":\"said by the attempt\\n\"" told# -> false 2 }T
\ (What no clean process has judged rests on nothing.)
T{ s\" \"restsOn\":" told# -> 4 }T
\ What the kernel judged is in the answer: the statement of each, its sum, the sum of a
\ definition's value, and the constants of the file in it.
mk-empty-array s" imp" nm array-push s" q" nm array-push used-names' !
T{ warm{ s\" {\"text\":\"GOOD\"}\n" asked$  s\" \"checked\":{\"statementSha256\":\"" told#
   s\" \"ofThisFile\":[\"q\"]" told#  s\" \"valueSha256\":\"" told#  s\" \"statement\":\"Type\"" told#
   -> 0 3 3 3 3 }T
mk-empty-array used-names' !
\ Lean's functions that ran as Forth are counted for each attempt: its own, and those of
\ the header, which the waiting process made once.
: header-refuses ( -- ) [: 3 bodies-refused +! ;] is import-world ;
code-mode @ constant mode-before  machine-code code-mode !
T{ warm{ header-refuses
   s\" {\"text\":\"GOOD\"}\n{\"text\":\"REFUSES\"}\n" asked$
   s\" \"machineCodeRefused\":3," told#  s\" \"machineCodeRefused\":5," told# -> 0 1 1 }T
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
T{ warm{ one$ start-failed? -> 5 true }T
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
T{ bytes-new ' byte+ jl jw-start warm-ended -> false }T
\ The waiting process gone before it is asked, and one that cannot be made again.
: helper-gone ( -- ) settled [: attempts-helper helper-stop true ;] ['] ?files-same replace-word ;
' helper-gone is before-run
T{ warm{ one$  s" was lost: it is made again" told#  s\" \"status\":\"limit\",\"code\":3," told? -> 0 1 true }T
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
: hears-one ( -- ) 1 hears ;
T{ warm{ ' hears-one is import-world  one$  s" was lost: it is made again" told? -> 0 true }T
: hears-none ( -- ) 0 hears ;
T{ warm{ ' hears-none is import-world  one$  start-failed? -> 5 true }T
: starts-none ( -- ) settled [: 2drop drop outcome-full ;] ['] helper-start replace-word ;
' starts-none is before-run
T{ warm{ one$  start-failed? -> 5 true }T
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
T{ s\" 0 0 0 9\nabc" heard-parts  s\" 0 x 7 2\nabc" heard-parts  ap ap-spent @  ap ap-own @
   ap-printed s" ab" compare  ap-units s" c" compare -> false true 0 7 0 0 }T
T{ 1 9 wa wa-copies copies-init ok?  dup wa wa-serves !  9 attempts-ready ok?  wa-free
   wa wa-serves @  wa wa-asks @ -> true true false false }T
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
' noop is before-run   ' noop is processed   ' noop is import-world   store$ delete-file drop
s" LEANFORTH_KEPT" unsetenv drop   s" LEAN_PATH" unsetenv drop
