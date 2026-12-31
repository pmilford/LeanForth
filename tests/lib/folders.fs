\ Unit tests of src/lib/folders.fs: the folders above a file, made or there already; a file
\ or a refusal in the way; another process that makes one meanwhile; what is no folder.
\ Scratch folder: tests/support/scratch.fs.
include ../support/tester.fs
include ../support/scratch.fs
\ Another process is quicker: the folder is there when it is to be made.
variable quicker   quicker off
: =mkdir ( c-addr u wmode -- ior )
  quicker @ if >r 2dup r@ =mkdir drop r> then =mkdir ;
require ../../src/lib/folders.fs
lf-lib order+

s" lf-folders" scratch-file 2constant top
: in-top ( c-addr u -- c-addr' u' ) top 2swap s+ ;
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;
: quoted ( c-addr u -- c-addr' u' ) s" '" 2swap s+ s" '" s+ ;
: file-at ( c-addr u -- ) in-top w/o create-file throw >r s" mine" r@ write-file throw r> close-file throw ;
: there? ( c-addr u -- flag ) in-top folder? ;

T{ s" /a/b/c.txt" in-top folders-made  s" /a/b" there?  s" /a/b/c.txt" there? -> 0 true false }T
\ Again; one more below; a point twice, a // and a closing /.
T{ s" /a/b/c.txt" in-top folders-made  s" /a/b/d/x" in-top folders-made  s" /a/b/d" there? -> 0 0 true }T
T{ s" /./e//f/" in-top folders-made  s" /e/f" there? -> 0 true }T
\ No folder on the way: nothing to make; the root's own file; an empty name.
T{ s" x.txt" folders-made  s" /x.txt" folders-made  s" " folders-made -> 0 0 0 }T
\ A file in the way stays, as the last folder and as one above it, and nothing is made.
s" /plain" file-at
T{ s" /plain/x" in-top folders-made 0<>  s" /plain/more/x" in-top folders-made 0<>  s" /plain" there?
   s" /plain" in-top r/o open-file nip -> true true false 0 }T
\ The first refusal is the answer.
T{ s" /proc/none/deep/x" folders-made  s" /proc/none/x" folders-made = -> true }T
\ One folder, made now by this process: an error when it is there, as when none is above it.
T{ s" /one" in-top folder-new  s" /one" there?  s" /one" in-top folder-new 0<>
   s" /two/x" in-top folder-new 0<>  s" /two" there? -> 0 true true true false }T
\ Made by another process between two looks; a link to a folder.
T{ quicker on  s" /q/r/x" in-top folders-made  quicker off  s" /q/r" there? -> 0 true }T
s" ln -s a " s" /link" in-top quoted s+ shell
T{ s" /link/new/x" in-top folders-made  s" /a/new" there? -> 0 true }T
T{ s" /none" there?  s" " folder?  s" /" folder? -> false false true }T

\ ---- The names in a folder.
s" mkdir " s" /list" in-top quoted s+ s"  && cd " s+ s" /list" in-top quoted s+ s"  && touch .x y zz" s+ shell
: counted-name ( n c-addr u -- n' flag ) nip + false ;
: names-size ( c-addr u -- n ) 0 -rot ['] counted-name -rot in-top folder-any? if -1 then ;
: is-y? ( c-addr u -- flag ) s" y" compare 0= ;
: thrown ( c-addr u -- n ) 2drop 77 throw ;
T{ s" /list" names-size -> 5 }T
T{ ' is-y? s" /list" in-top folder-any?  ' is-y? s" /a" in-top folder-any? -> true false }T
: any-throws ( xt c-addr u -- n ) in-top ['] folder-any? catch >r 2drop drop r> ;
T{ ' thrown s" /list" any-throws  ' is-y? s" /none" any-throws 0<> -> 77 true }T
\ The folder is closed again, however the search ends.
[defined] fds-open [if]
: fds# ( -- n ) fds-open dup >r 0 ?do drop loop r> ;
: some-looks ( -- )
  3 0 do  s" /list" names-size drop  ['] is-y? s" /list" in-top folder-any? drop
    ['] thrown s" /list" any-throws drop  loop ;
T{ fds# some-looks fds# - -> 0 }T
[then]

\ ---- A file's folder; one place under two names; a name that goes up from no folder.
: folder= ( c-addr u c-addr2 u2 -- flag ) 2swap folder-of compare 0= ;
T{ s" a/b.c" s" a/" folder=  s" b" s" ." folder=  s" /b" s" /" folder=  s" a/b/" s" a/b/" folder=
   -> true true true true }T
: same-in-top? ( c-addr u c-addr2 u2 -- flag ) in-top 2swap in-top same-place? ;
T{ s" x/y" s" x/y" same-place?  s" x" s" y" same-place?  s" /a/x" s" /b/x" same-in-top?
   -> true false false }T
[defined] name-stat 0= [if] [else]
\ (Without the system's answer, Gforth 0.7.3, the text alone tells.)
: tells? ( -- flag ) s" /a" s" /../" top [char] / after-last-char s+ s" /a" s+ same-in-top? ;
tells? [if]
T{ s" /a/none" s" /link/none" same-in-top?  s" /a/none" s" /a/./b/../none" same-in-top?
   s" /a/none" s" /a/other" same-in-top?  s" /a/none" s" /a/b/none" same-in-top?
   s" /no/x" s" /./no/x" same-in-top? -> true true false false false }T
[then] [then]
: from-none? ( c-addr u -- flag ) in-top up-from-none? ;
T{ s" /no/../x" from-none?  s" /a/no/../../x" from-none?  s" /no/x" from-none?
   s" /a/../x" from-none?  s" /no/..x/y" from-none?  s" x" up-from-none?  s" no/../x" up-from-none?
   -> true true false false false false true }T
s" rm -r " top quoted s+ shell
bye
