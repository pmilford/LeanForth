\ Tests of src/cli/machine-code.fs and src/load/elab-native.fs: LeanForth's own words get
\ machine code, the checker's among them, and what the run says of it. All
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

\ ---- The class of a word: ours have ways in, the checker's too; Gforth's own have code
\ for the calls from ours alone.
: now-class ( xt -- class ) >body word-class-of ;
T{ ' lf-check-verdict. now-class  ' slab-push now-class  ' elab-run now-class
   -> translated-word translated-word translated-word }T
T{ 0 word-class-of  ' type now-class  ' see now-class
   -> threaded-word inner-word inner-word }T
T{ s" *terminal*" file-class  s" /a/share/gforth/1.0.0/see.fs" file-class
   s" /a/src/lib/slab.fs" file-class -> inner-word inner-word translated-word }T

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
T{ checker-way s" the checker ran as machine code (--no-machine-code: as Forth)" compare -> 0 }T
: way-of ( mode -- c-addr u ) code-mode @ >r  code-mode ! checker-way  r> code-mode ! ;
T{ threaded-code way-of s" the checker ran as Forth" compare
   code-differs way-of s" the checker ran as Forth" compare -> 0 0 }T

\ ---- Every word: nearly all have code. Of the checker's folders 11 have none: three,
\ of the staged import and of a snapshot's tier, use their caller's return address, one of
\ the manifest what is not translated, and seven call those. None decides whether a term
\ is well typed.
: has-way? ( word -- flag )   \ whether its first cell leads to a way in
  word-xt @ >body @ ways cell+ @ ways @ within ;
: its-file ( word -- c-addr u ) word-xt @ >body addr>view view>filename# loadfilename#>str ;
: holds? ( c-addr1 u1 c-addr2 u2 -- flag ) search nip nip ;
: of-the-checker? ( word -- flag )   \ the kernel, the data model, the import
  its-file 2dup s" src/kernel/" holds? -rot 2dup s" src/core/" holds? -rot
  s" src/import/" holds? or or ;
: counted-if ( xt -- n )   \ xt ( word -- flag )
  0 {: xt n :}  words-found slab-count 0 ?do i found xt execute if n 1+ to n then loop n ;
: classed ( class xt -- n )   \ xt ( word -- flag )
  0 {: class xt n :}  words-found slab-count 0 ?do
    i found dup word-class @ class = if xt execute if n 1+ to n then else drop then loop n ;
: caller-user? ( word -- flag ) word-code @ native-caller = ;
: uncoded? ( word -- flag ) coded? 0= ;
: checkers-uncoded? ( word -- flag ) dup of-the-checker? swap uncoded? and ;
T{ ' of-the-checker? counted-if 7000 >  ' checkers-uncoded? counted-if -> true 11 }T
T{ threaded-word ' coded? classed  threaded-word ' has-way? classed -> 0 0 }T
T{ inner-word ' coded? classed 0>  inner-word ' has-way? classed -> true 0 }T
T{ translated-word ' coded? classed  translated-word ' has-way? classed = -> true }T
T{ translated-word ' coded? classed 14000 > -> true }T
T{ translated-word ' uncoded? classed 150 < -> true }T   \ (138 in December 2026: floating point, processes)
T{ translated-word ' caller-user? classed  threaded-word ' caller-user? classed -> 3 0 }T
T{ code-used code-size 2/ < -> true }T   \ all found room
.( cli/machine-code.fs: all tests passed) cr bye
