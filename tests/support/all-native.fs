\ For gforth-native.sh: every word of src/ that a unit test loads gets machine code, the
\ checker's too, after one line of the test (native_line.py). This is a test of the
\ generator, not how elab runs (src/cli/machine-code.fs). The file $LF_NATIVE_MADE gets a
\ line then: without it gforth-native.sh fails.
\   native-at ( test u file u2 n -- )  the test, the translator's file as the test would
\       name it, the line
\ State: these three and the search order that the translator is loaded with, set once.
require ../../src/lib/native/noted.fs
0 value native-after   2variable the-test   2variable translator
create first-order 17 cells allot   \ (Gforth has room for 16)
: order-kept ( -- ) get-order  dup 1+ 0 ?do first-order i cells + ! loop ;
: order-first ( -- ) 0 first-order @ do first-order i cells + @ -1 +loop set-order ;
: native-at ( test u file u2 n -- )
  to native-after  save-mem translator 2!  save-mem the-test 2!  order-kept ;
: here? ( -- flag )
  sourceline# native-after =  sourcefilename the-test 2@ compare 0= and ;
: holds? ( c-addr u c-addr2 u2 -- flag ) search nip nip ;
: src-class ( addr -- class )
  addr>view view>filename# loadfilename#>str
  2dup s" src/" holds? -rot s" src/lib/native/" holds? 0= and 2 and ;
\ Lean's functions too, where the test loaded what compiles them (src/il/emit.fs): its
\ compiler of machine code stands at the end of src/il/, beside the translator's folder.
: emitter? ( -- flag ) s" lf-il-private" find-name dup if
    name>interpret execute s" compile-threaded" rot search-wordlist dup if nip then then 0<> ;
: lean-native ( -- )
  emitter? 0= if exit then
  translator 2@ s" lib/native/translate.fs" nip - s" il/native/compile.fs" s+ required
  s" lf-il order+ lean-functions-native order-" evaluate ;
: made-said ( -- )
  s" LF_NATIVE_MADE" getenv w/o create-file throw >r
  s" machine code" r@ write-line throw  r> close-file throw ;
\ The blocks that the generator keeps are not the test's (heap-watch.fs counts them all).
: blocks-counted ( -- a-addr | 0 )
  s" live-blocks" find-name dup if name>interpret execute then ;
: uncounted ( xt -- )   \ xt ( -- )
  blocks-counted dup if dup @ else 0 then {: count n :}
  execute  count if n count ! then ;
\ The translator is loaded only now: what it requires may be what the test prepares.
: all-native ( -- )
  0 to native-after  get-order get-current 2>r  order-first definitions
  translator 2@ required
  ['] src-class s" words-translated" evaluate
  0< abort" all-native.fs: no word got machine code"  lean-native  made-said
  2r> set-current set-order ;
warnings @  warnings off
: require ( "file" -- )
  here? >r  require  r> if ['] all-native uncounted then ;
: include ( "file" -- )
  here? >r  include  r> if ['] all-native uncounted then ;
warnings !
