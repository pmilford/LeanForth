\ Unit tests of cli/kept-closed.fs: what the code of a file may not write, rename or remove,
\ asked by name and tried with the runtime's own words, over a private store in a scratch
\ folder: by its name, relative and roundabout paths, links of both kinds, the number of an
\ open file, the folders and links on the way to it, and names that are not there yet. What
\ lies beside the store stays open. (No store of the user's is named: HOME, XDG_CACHE_HOME
\ and LEANFORTH_KEPT are set to that folder first.)
include ../support/tester.fs
include ../support/scratch.fs
[undefined] setenv [if] require unix/libc.fs [then]
require ../../src/load/elab.fs
decimal
lf-rt order+ lf-lib order+ lf-lib-private order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
s" kept-closed" scratch-file 2constant top
: in-top ( c-addr u -- c-addr' u' ) top 2swap s+ ;
: shell ( c-addr u -- ) s" cd '" top s+ s" ' && " s+ 2swap s+ system $? 0<> abort" shell" ;
s" mkdir '" top s+ s" '" s+ system
s" mkdir -p home/.cache/leanforth home/.cache/other cache/leanforth/in own/sub free" shell
s" XDG_CACHE_HOME" s" /cache" in-top 1 setenv drop
s" HOME" s" /home" in-top 1 setenv drop
s" LEANFORTH_KEPT" s" /own/k.bin" in-top 1 setenv drop

: put ( c-addr u name-addr name-u -- )   \ a text in a file below TOP
  in-top w/o bin create-file throw >r r@ write-file throw r> close-file throw ;
\ The beginning of a store, all that tells one.
create head 40 allot   head 40 erase
s" SECTFILE" head swap move   kept-mark head 28 + u32-le!
: a-store ( name-addr name-u -- ) 2>r head 40 2r> put ;
s" /own/k.bin" a-store   s" /cache/leanforth/kept-1.bin" a-store   s" /home/.cache/leanforth/kept-1.bin" a-store
s" mine" s" /free/x.txt" put   s" mine" s" /own/k.bin.txt" put   s" mine" s" /own/kk.bin" put   s" " s" /free/none.txt" put

: shut? ( c-addr u -- flag ) in-top kept-closed? ;
: all-shut ( c-addr u -- n )   \ of names with a blank after each, how many are not
  0 -rot begin dup while
    2dup bl before-char shut? 0= if 2dup bl before-char type space rot 1+ -rot then
    bl after-char repeat 2drop ;
: all-open ( c-addr u -- n )
  0 -rot begin dup while
    2dup bl before-char shut? if 2dup bl before-char type space rot 1+ -rot then
    bl after-char repeat 2drop ;

\ ---- The files themselves, their unfinished ones, there or not; all that lies in the folder.
T{ s" /own/k.bin /own/k.bin.partial /own/k.bin.7.partial /own/./k.bin /own/sub/../k.bin /free/../own//k.bin " all-shut -> 0 }T
T{ s" /cache/leanforth/kept-1.bin /cache/leanforth/kept-2.bin /cache/leanforth/x /cache/leanforth/in/x /cache/leanforth/kept-2.bin.partial " all-shut
   s" /home/.cache/leanforth/kept-1.bin /home/.cache/leanforth/x " all-shut -> 0 0 }T
\ What only looks like them, or lies beside them.
T{ s" /own/k.bin.txt /own/kk.bin /own/k.bi /own/new /own/sub /own/sub/k.bin /free/x.txt /free/none.txt /free/k.bin /free " all-open
   s" /home/.cache/other/x /home/.cache/new /home/y /cache/z /none/k.bin " all-open -> 0 0 }T
\ (No system renames its root.)
T{ s" " kept-closed?  s" /" kept-closed? -> false false }T
\ A 0 inside a name ends it for the system, and a / at its end says nothing.
T{ s\" /own/k.bin\zmore" shut?  s\" /own/k.bin.txt\z" shut?  s" /own/k.bin/" shut?  s" /own//" shut? -> true false true true }T
\ (One that is not there yet is known by its name alone.)
T{ s\" /own/k.bin.8.partial\zmore" shut?  s\" /own/new\z.partial" shut? -> true false }T

\ ---- Relative names, from the folder in which the tests run.
: up-to-root ( -- c-addr u )   \ ../../.. as deep as the working folder is
  pad 1000 get-dir 0 -rot bounds ?do i c@ [char] / = - loop  s" ." rot 0 ?do s" /.." s+ loop ;
T{ up-to-root s" /own/k.bin" in-top s+ kept-closed?  up-to-root s" /free/x.txt" in-top s+ kept-closed? -> true false }T

process-copies? [if]
\ ---- Links. A symbolic one to the file, its folder, a folder above; to what is not there
\ yet; one that leads to a link; a hard one; a copy of the store.
s" cd free && ln -s ../own/k.bin to-file && ln -s ../own to-folder && ln -s ../cache to-cache && ln -s ../own/k.bin.3.partial to-new && ln -s to-file twice && ln ../own/k.bin hard && cp ../own/k.bin copied && ln -s x.txt to-x" shell
T{ s" /free/to-file /free/twice /free/to-new /free/hard /free/copied /free/to-folder/k.bin /free/to-cache/leanforth/new " all-shut -> 0 }T
T{ s" /free/to-x /free/to-folder/other.txt /free/to-cache/other " all-open -> 0 }T
\ By the number of an open file, and by /proc's name of the root.
: by-number ( c-addr u -- flag )
  in-top r/o open-file throw {: fid :}
  s" /proc/self/fd/" fid fileno 0 <# #s #> s+ kept-closed?  fid close-file throw ;
T{ s" /own/k.bin" by-number  s" /cache/leanforth/kept-1.bin" by-number  s" /free/x.txt" by-number -> true true false }T
T{ s" /proc/self/root" s" /own/k.bin" in-top s+ kept-closed?
   s" /proc/self/root" s" /free/x.txt" in-top s+ kept-closed? -> true false }T

\ ---- The way there: each folder above, a link on it, and what the link passes.
T{ s" /own /cache/leanforth /cache /home/.cache/leanforth /home/.cache /home " all-shut  top kept-closed? -> 0 true }T
T{ s" /proc/self/root" s" /own" in-top s+ kept-closed? -> true }T
s" mkdir -p real/far && mv cache real/far/cache && ln -s real/far far && ln -s far/cache cache" shell
T{ s" /cache /far /far/cache /real /real/far /real/far/cache /real/far/cache/leanforth /real/far/cache/leanforth/new /cache/leanforth/kept-1.bin " all-shut
   s" /real/other /real/far/other /free/x.txt " all-open -> 0 0 }T
\ Folders that are not there yet: another could be renamed to be them.
s" XDG_CACHE_HOME" s" /not/yet" in-top 1 setenv drop
T{ s" /not /not/yet /not/yet/leanforth " all-shut  s" /not/other " all-open -> 0 0 }T
s" LEANFORTH_KEPT" s" /later/k.bin" in-top 1 setenv drop
T{ s" /later /later/k.bin " all-shut  s" /later/other " all-open -> 0 0 }T
s" LEANFORTH_KEPT" s" /own/k.bin" in-top 1 setenv drop
s" XDG_CACHE_HOME" s" /cache" in-top 1 setenv drop

\ ---- With the runtime's words, as Lean's code has them: nothing is changed.
' kept-closed? io-closed!
: str ( c-addr u -- s ) in-top mk-string ;
: denied? ( r -- flag )
  dup io-result-is-ok if drop false exit then  io-result-get-error dup ptr-tag 13 =
  swap 1 ctor-get string-text s" permission denied" compare 0= and ;
: opens-none? ( c-addr u -- flag )
  true 5 1 do 2 pick 2 pick str i io-prim-handle-mk denied? and loop nip nip ;
: untouched? ( -- flag ) s" test $(stat -c %s own/k.bin) = 40 -a $(stat -c %s cache/leanforth/kept-1.bin) = 40" shell true ;
T{ s" /own/k.bin" opens-none?  s" /free/to-file" opens-none?  s" /free/hard" opens-none?  s" /own/k.bin.partial" opens-none?
   s" /cache/leanforth/kept-9.bin" opens-none?  untouched? -> true true true true true true }T
T{ s" /own/k.bin" str io-remove-file denied?  s" /own/k.bin" str s" /free/y" str io-rename denied?
   s" /free/x.txt" str s" /own/k.bin" str io-rename denied?  untouched? -> true true true true }T
\ (A folder put around it, or taken away: each of these the system itself would do.)
T{ s" /own" str s" /free/own" str io-rename denied?  s" /real" str s" /free/real" str io-rename denied?
   s" /cache" str io-remove-file denied?  s" /far" str s" /free/far" str io-rename denied?
   s" /free" str s" /home/.cache/leanforth" str io-rename denied?  untouched? -> true true true true true true }T
T{ io-closed-tried? -> true }T   io-refused-clear
T{ s" /free/x.txt" str s" /free/z.txt" str io-rename io-result-is-ok  s" /free/z.txt" str io-remove-file io-result-is-ok
   s" /own/new.txt" str 1 io-prim-handle-mk io-result-is-ok  s" /own/k.bin" str 0 io-prim-handle-mk io-result-is-ok
   io-closed-tried? -> true true true true false }T
\ A module file saved over it, which Lean's writer would first make beside it.
: user-error ( s -- e ) 18 ctor-1 ;
lf-rt-hooks order+  ' user-error is mk-io-user-error
: saved ( c-addr u -- r ) str s" M" dotted 0 box mk-empty-array 0 box 0 compacted-region-save ;
T{ s" /own/k.bin" saved io-result-is-ok  io-closed-tried?  io-refused-clear  s" /free/m.olean" saved io-result-is-ok  io-closed-tried?  untouched?
   -> false true true false true }T
0 io-closed!
[then]

\ ---- With no name set: nothing to keep closed, but a store is one wherever it lies.
s" LEANFORTH_KEPT" unsetenv drop  s" XDG_CACHE_HOME" unsetenv drop  s" HOME" unsetenv drop
T{ kept-folder  s" /home/.cache/leanforth/new" shut?  s" /own/k.bin" shut?  s" /own/new" shut? -> 0 false true false }T
s" HOME" s" /home" in-top 1 setenv drop
T{ kept-folder dup string-text s" /home/.cache/leanforth" in-top compare swap dec -> 0 }T
\ On Gforth 0.7.3 two files are one when their names are, and nothing else is known: done so
\ here. (`tests/hosts-excluded.txt`: this file does not run there, the guard is there.)
s" LEANFORTH_KEPT" s" /own/k.bin" in-top 1 setenv drop
' str= ' same-file? replace-word
T{ s" /home/.cache/leanforth/kept-1.bin /home/.cache/leanforth/new /home/.cache/leanforth/in/x /own/k.bin /own/k.bin.partial " all-shut
   s" /home/.cache/new /own/new " all-open -> 0 0 }T
s" rm -r '" top s+ s" '" s+ system
cr .( tests/cli/kept-closed.fs: all tests passed) cr bye
