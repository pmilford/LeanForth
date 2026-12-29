\ Tests of src/cli/machine-code.fs and src/load/elab-native.fs: which of LeanForth's own
\ words get machine code, by the file that they stand in, and what the run says of it. All
\ of LeanForth's elab is loaded, as bin/leanforth elab loads it. On gforth-fast 1.0 the
\ words are translated; on another Gforth nothing is changed, and code-mode says so.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/lib/native/noted.fs
require ../../src/lib/native/translate.fs
\ The generator's tables are kept, for the walk at the end of this file.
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

\ ---- The class of a word, by its file: the kernel, the data model and the import are the
\ checker's; a library file that they load is an inner one; what is loaded later is not.
T{ s" /x/src/kernel/check.fs" checker-file?  s" src/core/terms.fs" checker-file?
   s" ../src/import/a.fs" checker-file? -> true true true }T
T{ s" /x/src/lib/slab.fs" checker-file?  s" src/bridge/add-decl.fs" checker-file?
   s" src/kernels/a.fs" checker-file? -> false false false }T
: now-class ( xt -- class ) >body word-class-of ;
T{ ' lf-check-verdict. now-class  ' lf-term-capacity! now-class  ' slab-push now-class -> threaded-word threaded-word inner-word }T
T{ ' elab-run now-class  ' convert-run now-class -> translated-word translated-word }T
T{ ' slab-push >body cell+ word-class-of  0 word-class-of -> inner-word threaded-word }T

\ ---- What the run says of itself when words were translated, and when none was.
: mode-after ( n -- mode )
  code-mode @ >r  code-mode-set code-mode @  r> code-mode ! ;
T{ 9 mode-after native-other mode-after -> machine-code other-gforth }T
T{ native-differs mode-after native-full mode-after -> code-differs no-code-room }T
: note-of ( mode -- c-addr u ) code-mode @ >r  code-mode ! code-mode-note  r> code-mode ! ;
T{ code-differs note-of s" machine code not used: its test words gave other results than their definitions" compare
   no-code-room note-of s" machine code not used: there was no room to make it" compare
   threaded-code note-of nip -> 0 0 0 }T

native-engine? 0= [if]
  T{ code-mode @ code-mode-name s" threaded code" compare -> other-gforth 0 }T
  T{ code-mode-note s" machine code not used: this Gforth is not the one it was made for" compare -> 0 }T
  T{ ' elab-run native-word? -> false }T
  .( cli/machine-code.fs: another engine, nothing changed; all tests passed) cr bye
[then]
T{ code-mode @ code-mode-note nip code-mode-name s" machine code" compare -> machine-code 0 0 }T

\ ---- No word of the checker's folders has machine code, whoever loaded its file.
: has-way? ( word -- flag )   \ whether its first cell leads to a way in
  word-xt @ >body @ ways cell+ @ ways @ within ;
: its-file ( word -- c-addr u ) word-xt @ >body addr>view view>filename# loadfilename#>str ;
: of-the-checker? ( word -- flag ) its-file checker-file? ;
: counted-if ( xt -- n )   \ xt ( word -- flag )
  0 {: xt n :}  words-found slab-count 0 ?do i found xt execute if n 1+ to n then loop n ;
: checkers-coded? ( word -- flag )
  dup of-the-checker? if dup coded? swap has-way? or else drop false then ;
T{ ' of-the-checker? counted-if 150 >  ' checkers-coded? counted-if -> true 0 }T

\ ---- Every word: none of the checker's has code; an inner one has, and only the calls of
\ others reach it; most of ours have, and those without are few and known by reason.
: classed ( class xt -- n )   \ xt ( word -- flag )
  0 {: class xt n :}  words-found slab-count 0 ?do
    i found dup word-class @ class = if xt execute if n 1+ to n then else drop then loop n ;
: caller-user? ( word -- flag ) word-code @ native-caller = ;
: uncoded? ( word -- flag ) coded? 0= ;
T{ threaded-word ' coded? classed  threaded-word ' has-way? classed -> 0 0 }T
T{ inner-word ' has-way? classed  inner-word ' coded? classed 500 > -> 0 true }T
T{ translated-word ' coded? classed  translated-word ' has-way? classed = -> true }T
T{ translated-word ' coded? classed 8000 > -> true }T
T{ translated-word ' uncoded? classed 130 < -> true }T   \ (118 in December 2026: floating point)
T{ translated-word ' caller-user? classed  inner-word ' caller-user? classed
   threaded-word ' caller-user? classed -> 0 0 0 }T
T{ code-used code-size 2/ < -> true }T   \ all found room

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
.( cli/machine-code.fs: all tests passed) cr bye
