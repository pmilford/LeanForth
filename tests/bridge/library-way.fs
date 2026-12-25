\ The second check of recheck.fs's tests done as elab --all does it: over a session that
\ checked the constants of the file's imports before, for any file; and when that check
\ does not accept everything, once more without it, as if there had been none. Included by
\ handed-way.fs for units-library.fs.
\ A world without Eq has it in one module more, the last, called Base, so that the session
\ can begin. more-modules: what other files of the run import, known before that; and
\ more-plans: what was checked for them first.
require ../../src/bridge/library-plan.fs
defer more-modules ( -- )   ' noop is more-modules
defer more-plans ( -- )     ' noop is more-plans
variable based   \ true: this world has Base
: world-has? ( c-addr u -- flag ) nm env @ swap scan-env 0<> ;
: consts-of ( list -- a ) mk-empty-array swap [: ( a cinfo -- a' ) counted array-push ;] list-each ;
: base-known ( -- )
  s" Eq" world-has? 0= dup based ! 0= if exit then
  s" Base" nm  mk-empty-array none quotient consts-of 0 md-of  mp-known ;
: world-imports ( -- a )
  world-kenv @ rv rv-kenv !  mk-empty-array modules
  [: ( a module -- a' ) module-name counted import-of array-push ;] array-each
  0 rv rv-kenv !  based @ if s" Base" nm import-of array-push then ;
\ A module over those imports that uses every constant they reach.
: used-by-all ( e md -- e' )
  dup md-shaped? 0= if drop exit then md-names
  [: ( e name -- e' ) counted 0 box expr-mk-const expr-mk-app ;] array-each ;
: all-used ( imports -- e )
  mp-view 0= if prop exit then
  prop mp-modules 0 ?do i mp-sees? if i md@ used-by-all then loop ;
: planned ( imports -- )   \ what a file with these imports needs, checked
  dup all-used swap {: e i :}  s" user" e 0 ax ci 1 exprs {: cs :}
  i cs 0 md-of 0 library-plan drop ;
\ (mp-modules is the number of the world's own.)
variable extra#
: mp-modules ( -- n ) mp-modules mp-many? if extra# @ - then ;
: library-made ( -- )
  library-close mp-closure  ['] file-of ['] 2drop ['] 2drop mp-start
  world-parts cl-again  mp-modules more-modules base-known mp-modules swap - extra# !
  mp-index-all  more-plans  world-imports planned ;
: as-view ( -- ) world-imports mp-imports-only ;
defer text-again ( -- )
: out-again ( -- ) out$ copied units-read 0= abort" no text" ;
' out-again is text-again
\ How many checks there were, how often the first answer was good, and how often it went on in
\ the library's session.
variable runs   variable stood   variable went-on
: all-accepted? ( outcome -- flag ) ok? refusals 0= and ;
: over-library ( -- outcome )
  units-let-go recheck-free refusals-free  library-made text-again  ['] as-view true units-check ;
: alone ( -- outcome )
  units-let-go recheck-free library-close refusals-free  text-again  ['] world-parts true units-check ;
: note-doubt ( outcome -- outcome )
  [defined] tell-doubts [if]
    dup all-accepted? 0= if
      cr runs @ . dup . recheck-why ?dup if string-text type then
      refusals if 0 refusal@ refusal-text @ string-text type then then
  [then] ;
: checked ( -- outcome )
  1 runs +!  over-library note-doubt dup all-accepted?
  if 1 stood +!  ks-before# kss-base# > if 1 went-on +! then else drop alone then ;
