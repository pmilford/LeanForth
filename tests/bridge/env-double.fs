\ Lean's Kernel.Environment replaced by a double for the add path's unit tests
\ (add-decl.fs, inductive.fs): a Lean List of ConstantInfos, newest first, bound to the
\ bridge's imports by their Lean names (the real one is tests/kernel-calls'), and the
\ words that add to it and read an answer. Include after support.fs.

\ ---- The Environment double: find? scans the List, add conses.
: cinfo-nm ( cinfo -- n ) 0 ctor-get 0 ctor-get 0 ctor-get ;
: scan-env ( env n -- cinfo | 0 )
  swap begin dup scalar? 0= while 2dup hd cinfo-nm name-eq if nip hd exit then tl repeat
  2drop 0 ;
: find-double ( env n -- opt )
  2dup scan-env dup if dup inc option-some else drop 0 box then >r dec dec r> ;
get-current lean-code set-current
: Lean.Kernel.Environment.find? ( env n -- opt ) find-double ;
: _private.Lean.Environment.0.Lean.Kernel.Environment.add ( env c -- env' ) swap list-cons ;
: Lean.Environment.toKernelEnv ( env -- kenv ) ;
\ (A token here is a boxed Bool; the IO world is the compiled word's last argument.)
: IO.CancelToken.isSet ( tk w -- u8 ) drop unbox ;
: _private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd ( env k d -- env' )
  dec swap dec ;
set-current
bridge-bind

\ ---- An add, and its answer: the new environment, the exception (its tag, its text).
: add ( kenv decl -- r ) >r 0 0 r> 0 box add-decl ;
: took ( r -- kenv ) dup obj-tag 1 <> abort" the add was refused" 0 ctor-get ;
: exc# ( r -- tag ) dup obj-tag 0= if 0 ctor-get obj-tag else drop -1 then ;
: says? ( r c-addr u -- flag ) rot 0 ctor-get 0 ctor-get string-text 2swap search nip nip ;
: ref ( x -- x ) dup inc ;
