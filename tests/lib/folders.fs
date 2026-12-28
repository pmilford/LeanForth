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
\ Made by another process between two looks; a link to a folder.
T{ quicker on  s" /q/r/x" in-top folders-made  quicker off  s" /q/r" there? -> 0 true }T
s" ln -s a " s" /link" in-top quoted s+ shell
T{ s" /link/new/x" in-top folders-made  s" /a/new" there? -> 0 true }T
T{ s" /none" there?  s" " folder?  s" /" folder? -> false false true }T
s" rm -r " top quoted s+ shell
bye
