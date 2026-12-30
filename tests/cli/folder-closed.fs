\ Unit tests of cli/folder-closed.fs: the folder that a run writes to, asked by every kind of
\ name in a scratch folder: by its own, relative and roundabout ones with .. from above it,
\ by links and by the number of an open file; the folders and links on the way to it; what
\ lies beside it; and the folder moved away with another in its place.
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/load/elab.fs
decimal
lf-rt order+ lf-lib order+ lf-lib-private order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
s" folder-closed" scratch-file 2constant top
: in-top ( c-addr u -- c-addr' u' ) top 2swap s+ ;
: shell ( c-addr u -- ) s" cd '" top s+ s" ' && " s+ 2swap s+ system $? 0<> abort" shell" ;
s" mkdir '" top s+ s" '" s+ system
s" mkdir -p a/b/out/In a/b/outer free kept && ln -s a/b short && echo x > a/b/out/X.olean" shell
\ (Gforth 0.7.3 has no setenv, and no kept proofs, as it makes no copies of a process.)
[defined] setenv [if]
s" XDG_CACHE_HOME" s" /kept" in-top 1 setenv drop
s" HOME" s" /kept" in-top 1 setenv drop
[then]

\ ---- With no folder held nothing is closed but the kept proofs.
T{ s" /a/b/out/X.olean" in-top writes-shut?  s" /a/b/out" in-top in-shut?  shut-stands?
   -> false false false }T
[defined] setenv [if]
T{ s" /kept/leanforth/x" in-top writes-shut? -> true }T
[then]
T{ s" /a/b/out" in-top folder-same?  closed-what s" a change to the kept proofs" compare -> false 0 }T
T{ s" /none" in-top folder-held  s" /a/b/out/X.olean" in-top folder-held  any-shut? -> false false false }T
process-copies? [if]
T{ s" /short/out" in-top folder-held  any-shut?  shut-stands? -> true true true }T
T{ closed-what s" a change to the kept proofs or in the folder that this run writes to" compare -> 0 }T

: count-not ( c-addr u xt flag -- n )   \ of names with a blank after each: how many say otherwise
  {: xt f :}  0 -rot begin dup while
    2dup bl before-char in-top xt execute f <> if 2dup bl before-char type space rot 1+ -rot then
    bl after-char repeat 2drop ;
\ ---- In it: there or not, by .. inside it and from above it, by a link, /. and //.
T{ s" /a/b/out /a/b/out/ /a/b/out/X.olean /a/b/out/New.olean /a/b/out/In/x /a/b/out/none/x /short/out/x /a/b/../b/out/x /a/b/out/../out/x /free/../a/b/out/X.olean /a/./b//out/x " ' in-shut? true count-not -> 0 }T
T{ s" /a/b /a/b/outer /a/b/outer/x /a/x /free/x /short /short/x /a/b/outX " ' in-shut? false count-not -> 0 }T
\ ---- The way to it can be neither moved nor replaced; what lies beside it can.
T{ s" /a /a/b /short /a/b/out /a/../a/b /free/../short /a/b/out/x /kept/leanforth/x " ' writes-shut? true count-not -> 0 }T
T{ s" /free /free/x /a/x /a/b/outer /a/b/outer/x /kept/x " ' writes-shut? false count-not -> 0 }T
T{ s" " writes-shut?  s" " in-shut? -> false false }T
\ By a link made later, one to a file in it, and by the number of an open file.
s" ln -s ../a/b/out free/to-out && ln -s ../a/b/out/X.olean free/to-x" shell
T{ s" /free/to-out/New.olean /free/to-x /free/to-out " ' writes-shut? true count-not -> 0 }T
: by-number ( c-addr u -- flag )
  in-top r/o open-file throw {: fid :}
  s" /proc/self/fd/" fid fileno 0 <# #s #> s+ writes-shut?  fid close-file throw ;
T{ s" /a/b/out/X.olean" by-number  s" /proc/self/root" s" /a/b/out/new" in-top s+ writes-shut? -> true true }T
\ Relative names, from the folder in which the tests run.
: up-to-root ( -- c-addr u )
  pad 1000 get-dir 0 -rot bounds ?do i c@ [char] / = - loop  s" ." rot 0 ?do s" /.." s+ loop ;
T{ up-to-root s" /a/b/out/x" in-top s+ writes-shut?  up-to-root s" /free/x" in-top s+ writes-shut? -> true false }T
\ ---- Lean's own words for files are told that they may not.
' writes-shut? io-closed!
: refused? ( r -- flag ) dup io-result-is-ok if drop false else io-result-get-error ptr-tag 13 = then ;
: named ( c-addr u -- s ) in-top mk-string ;
T{ s" /free/../a/b/out/X.olean" named io-remove-file refused?
   s" /a/b" named s" /a/c" named io-rename refused?
   s" /free/x" named 1 io-prim-handle-mk refused?
   s" /free/x" named s" /a/../a/b/out/X.olean" named io-rename refused? -> true true false true }T
T{ s" /a/b/out/X.olean" in-top file-status nip  s" /a/b" in-top file-status nip -> 0 0 }T

\ ---- Moved away, and another in its place: the name is another folder's now, and the one
\ that was held is known where it lies.
s" mv a/b/out a/b/gone && mkdir a/b/out" shell
T{ shut-stands?  s" /a/b/out" in-top folder-same?  s" /a/b/gone" in-top folder-same?  s" /a/b/gone/x" in-top in-shut?
   -> false false true true }T
s" rmdir a/b/out" shell
T{ shut-stands? -> false }T
s" mv a/b/gone a/b/out" shell
T{ shut-stands? -> true }T
\ A second one is closed beside it, by itself and by the way to it; each has to stand.
s" mkdir -p c/texts" shell
T{ s" /c/texts" in-top folder-held  s" /c/texts/x /a/b/out/x /a/b/out/In/x " ' in-shut? true count-not
   s" /c /c/texts /a /a/b /a/b/out " ' writes-shut? true count-not  s" /free /c/x /a/x " ' writes-shut? false count-not
   shuts# shut-stands? -> true 0 0 0 2 true }T
s" mv c/texts c/gone" shell
T{ shut-stands?  s" /c/gone/x" in-top in-shut? -> false true }T
s" mv c/gone c/texts" shell
T{ shut-stands?  sf-free  s" /a/b/out/x" in-top in-shut?  any-shut? -> true false false }T
\ A file's own process is told it by --closed; a folder that is not there stops it.
T{ s" /a/b/out" in-top closed-arg  s" /a/b/out/x" in-top writes-shut?  s" /free/x" in-top writes-shut?
   s" /none" in-top ' closed-arg catch status-of-throw nip nip -> true false exit-malformed }T
\ `elab --all` and `convert --all` hold the folder that -o names, module files' or texts'.
: held-by ( field -- flag )   \ a context with /free there
  context-new throw {: f own :}  own context-use  s" /free" in-top al f + 2!  ?folder-held
  s" /free/x" in-top writes-shut?  context-main context-use  own context-free throw ;
T{ 0 al-output held-by  0 al-texts held-by  0 al-list held-by -> true true false }T
\ Both at once, of one list, and both are told to the processes that it starts.
: both-held ( -- texts? files? told? )
  context-new throw {: own :}  own context-use
  s" /free" in-top al al-texts 2!  s" /c" in-top al al-output 2!  ?folder-held
  s" /free/x" in-top writes-shut?  s" /c/x" in-top writes-shut?
  bytes-new options+ bytes$ s"  --closed '" s" /c" in-top s+ s" ' --closed '" s+ s" /free" in-top s+ s" ' " s+
  s"  " 2swap s+ 2swap search nip nip  context-main context-use  own context-free throw ;
T{ both-held -> true true true }T
[then]
s" rm -r '" top s+ s" '" s+ system
cr .( src/cli/folder-closed.fs: all tests passed) cr
bye
