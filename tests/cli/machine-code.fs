\ Tests of src/cli/machine-code.fs and src/load/elab-native.fs: LeanForth's own words get
\ machine code, the checker's among them only if checker-translated? says so, and what the
\ run says of it: the tests hold for either (test_checker_launcher.py runs the other). All
\ of LeanForth's elab is loaded, as bin/leanforth elab loads it. On gforth-fast 1.0 the
\ words are translated; on another Gforth nothing is changed, and code-mode says so.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/native/noted.fs
require ../../src/lib/native/translate.fs
\ The generator's tables are kept, to be looked at here.
native-host? [if]
: kept ( -- ) ;
lf-native order+  ' kept ' given-back replace-word  previous
[then]
require ../../src/load/elab-native.fs
native-host? 0= [if]
  T{ code-mode @ code-mode-note nip 0= -> other-gforth false }T
  .( cli/machine-code.fs: no assembler on this Gforth) cr bye
[then]
lf-native order+  lf-machine-code order+

\ ---- The class of a word: ours have ways in, the checker's only when it is translated;
\ Gforth's own have code for the calls from ours alone.
: now-class ( xt -- class ) >body word-class-of ;
: file-of ( xt -- n ) >body addr>view view>filename# ;
: checkers ( class -- class' )   \ the class that a word has, if the checker is translated
  checker-translated? if drop translated-word then ;
T{ s" /x/src/kernel/check.fs" checker-file?  s" /x/src/core/lf.fs" checker-file?
   s" ../src/import/a.fs" checker-file? -> true true true }T
T{ s" /x/src/lib/slab.fs" checker-file?  s" src/bridge/add-decl.fs" checker-file?
   s" src/kernels/a.fs" checker-file? -> false false false }T
\ A file of a folder below that of this Gforth's own files, whichever version runs.
: in-gforths ( c-addr u -- c-addr2 u2 ) 2>r  s" /x/gforth/" version-string s+ 2r> s+ ;
T{ s" *terminal*" gforths-file?  s" /see.fs" in-gforths gforths-file?
   s" /a/src/lib/slab.fs" gforths-file?  s" /x/gforth/0.9.9/see.fs" gforths-file?
   -> true true false false }T
T{ ' lf-check-verdict. now-class  ' lf-term-capacity! now-class  ' slab-push now-class
   -> threaded-word checkers threaded-word checkers inner-word checkers }T
: class-if ( xt translated? -- class )
  {: ours? :}  file-of dup loadfilename#>str ours? named-class ;
T{ ' lf-check-verdict. false class-if  ' slab-push false class-if
   ' elab-run false class-if -> threaded-word inner-word translated-word }T
T{ ' lf-check-verdict. true class-if  ' slab-push true class-if
   ' elab-run true class-if -> translated-word translated-word translated-word }T
T{ ' elab-run now-class  ' convert-run now-class -> translated-word translated-word }T
\ (LeanForth in a folder of the name that Gforth's own have: the checker's files first.)
T{ 0 s" /lf/src/kernel/check.fs" in-gforths false named-class
   0 s" /lf/src/core/lf.fs" in-gforths true named-class
   0 s" /see.fs" in-gforths false named-class  0 s" /see.fs" in-gforths true named-class
   -> threaded-word translated-word inner-word inner-word }T
T{ 0 word-class-of  ' type now-class  ' see now-class
   -> threaded-word inner-word inner-word }T

\ A file's class is found once and kept: each word has the class of its own file.
: of-its-file? ( word -- flag )
  word-xt @ dup now-class swap file-of file-class = ;
: classes-found ( -- n ) source-files classes-kept memo-count ;
: not-of-its-file? ( word -- flag ) of-its-file? 0= ;
: ones-not-so ( -- n )
  0 words-found slab-count 0 ?do i found not-of-its-file? - loop ;
T{ words-found slab-count 10000 > native-engine? =  ones-not-so
   classes-found dup 100 > native-engine? = swap files-loaded <= -> true 0 true true }T

\ checker-loaded forgets the classes found before it: they are of the files loaded until then.
: last-again ( n -- ) source-files checkers-last# ! ;
T{ source-files checkers-last# @  ' see now-class drop
   classes-found 0> checker-loaded classes-found  rot last-again -> true 0 }T

\ How many words that is, for the reports; and none found the region full.
T{ code-words @ 5000 > words-without-room @ without-room -> native-engine? 0 0 }T

\ ---- What the run says of itself when words were translated, and when none was.
: mode-after ( n -- mode )
  code-mode @ >r  code-mode-set code-mode @  r> code-mode ! ;
T{ 9 mode-after native-other mode-after -> machine-code other-gforth }T
T{ native-differs mode-after native-full mode-after native-none mode-after
   -> code-differs no-code-room no-words }T
: note-of ( mode -- c-addr u ) code-mode @ >r  code-mode ! code-mode-note  r> code-mode ! ;
T{ code-differs note-of s" machine code not used: its test words gave other results than their definitions" compare
   no-code-room note-of s" machine code not used: there was no room to make it" compare
   no-words note-of s" machine code not used: no word was translated" compare
   threaded-code note-of nip -> 0 0 0 0 }T

native-engine? 0= [if]
  T{ code-mode @ code-mode-name s" threaded code" compare -> other-gforth 0 }T
  T{ code-mode-note s" machine code not used: this Gforth is not the one it was made for" compare -> 0 }T
  T{ ' elab-run native-word? -> false }T
  .( cli/machine-code.fs: another engine, nothing changed; all tests passed) cr bye
[then]
T{ code-mode @ code-mode-note nip code-mode-name s" machine code" compare -> machine-code 0 0 }T
: way-of ( mode -- c-addr u )
  code-mode @ >r  code-mode !  ['] .checker-way >string-execute  r> code-mode ! ;
T{ machine-code way-of s" the checker ran as Forth" compare 0= -> checker-translated? 0= }T
T{ machine-code way-of
   s" the checker ran as machine code; to check all of it as Forth: --no-machine-code"
   compare 0= -> checker-native? }T
T{ threaded-code way-of s" the checker ran as Forth" compare
   code-differs way-of s" the checker ran as Forth" compare -> 0 0 }T

\ ---- Every word: what is translated has code, but for few and known words.
: has-way? ( word -- flag )   \ whether its first cell leads to a way in
  word-xt @ >body @ ways cell+ @ ways @ within ;
: its-file ( word -- c-addr u ) word-xt @ >body addr>view view>filename# loadfilename#>str ;
: of-the-checker? ( word -- flag ) its-file checker-file? ;
: counted-if ( xt -- n )   \ xt ( word -- flag )
  0 {: xt n :}  words-found slab-count 0 ?do i found xt execute if n 1+ to n then loop n ;
: classed ( class xt -- n )   \ xt ( word -- flag )
  0 {: class xt n :}  words-found slab-count 0 ?do
    i found dup word-class @ class = if xt execute if n 1+ to n then else drop then loop n ;
: caller-user? ( word -- flag ) word-code @ native-caller = ;
: uncoded? ( word -- flag ) coded? 0= ;
: checkers-coded? ( word -- flag )
  dup of-the-checker? if dup coded? swap has-way? or else drop false then ;
: checkers-uncoded? ( word -- flag ) dup of-the-checker? swap uncoded? and ;
: either ( n1 n2 -- n ) checker-translated? if drop else nip then ;
T{ ' of-the-checker? counted-if 7000 150 either > -> true }T
T{ threaded-word ' coded? classed  threaded-word ' has-way? classed -> 0 0 }T
T{ inner-word ' coded? classed 0 500 either >  inner-word ' has-way? classed -> true 0 }T
T{ translated-word ' coded? classed  translated-word ' has-way? classed = -> true }T
T{ translated-word ' coded? classed 14000 8000 either > -> true }T
T{ translated-word ' uncoded? classed 175 < -> true }T   \ (166 on 2026-12-31: floating point, processes, a file lock, files mapped)
T{ code-used code-size 2/ < -> true }T   \ all found room

\ ---- The checker translated: 11 words of its folders have no code: three, of the staged
\ import and of a snapshot's tier, use their caller's return address, one of the manifest
\ what is not translated, and seven call those. None decides whether a term is well typed.
checker-translated? [if]
T{ ' checkers-uncoded? counted-if -> 11 }T
T{ translated-word ' caller-user? classed  threaded-word ' caller-user? classed -> 3 0 }T
.( cli/machine-code.fs: all tests passed, the checker translated) cr bye
[then]

\ ---- The checker as Forth: no word of its folders has machine code, whoever loaded it.
T{ ' checkers-coded? counted-if -> 0 }T
T{ translated-word ' caller-user? classed  inner-word ' caller-user? classed -> 0 0 }T

\ ---- What a threaded word reaches, by calls and by the tokens and deferred words in its
\ body, is unchanged too: a library file that only a late file of src/import loads would
\ be a translated one, and the checker would run its machine code.
create seen /memo allot   1 1 seen memo-init ok-or-full
create to-see /slab allot   1 cells 1000000 to-see slab-init ok-or-full
: way? ( xt -- flag ) >body @ ways cell+ @ ways @ within ;
: met ( xt -- )
  dup 0 seen memo-or-0 if drop exit then
  1 over 0 seen memo! ok-or-full  to-see slab-push ok-or-full ;
: met-if ( x -- ) dup colon-xt? if met else drop then ;
: operand-met ( x -- )   \ a token, or the address of a cell with one
  dup met-if  dup 7 and 0= over in-dictionary? and if @ met-if else drop then ;
: steps-met ( -- ) steps slab-count 0 ?do i step step-operand @ operand-met loop ;
: body-met ( xt -- ) 0 ['] body-read catch if 2drop else steps-met then ;
: ways-reached ( -- n )   \ from what is to be seen, all seen in the end
  0 0 begin dup to-see slab-count < while
    dup to-see slab-at @ dup way? if drop swap 1+ swap else body-met then 1+ repeat drop ;
: threaded-met ( word -- flag ) word-xt @ met false ;
T{ threaded-word ' threaded-met classed  to-see slab-count 150 >  ways-reached -> 0 true 0 }T
T{ to-see slab-count 3000 >  ' elab-run met ways-reached 0> -> true true }T
.( cli/machine-code.fs: all tests passed, the checker as Forth) cr bye
