\ The second check of recheck.fs's tests done as elab --all does it: over a session that
\ checked the constants of the file's imports before, for any file; and when that check
\ does not accept everything, once more without it, as if there had been none. Included by
\ handed-way.fs for units-library.fs.
require ../../src/bridge/library-plan.fs
: world-imports ( -- a )
  world-kenv @ rv rv-kenv !  mk-empty-array modules
  [: ( a module -- a' ) module-name counted import-of array-push ;] array-each
  0 rv rv-kenv ! ;
\ A module over those imports that uses every constant of theirs.
: used-by-all ( e md -- e' )
  dup md-shaped? 0= if drop exit then md-names
  [: ( e name -- e' ) counted 0 box expr-mk-const expr-mk-app ;] array-each ;
: all-used ( -- e ) prop mp-modules 0 ?do i md@ used-by-all loop ;
: user-module ( -- md )
  all-used {: e :}  s" user" e 0 ax ci 1 exprs  world-imports swap 0 md-of ;
variable user   \ (it lives as long as the index)
: library-made ( -- )
  library-close mp-closure  ['] file-of ['] 2drop ['] 2drop mp-start
  world-parts cl-again  mp-index-all  user-module user !  user @ 0 library-plan drop ;
: as-view ( -- ) world-imports mp-imports-only ;
: text-taken ( -- ) out$ copied units-read 0= abort" no text" ;
variable stood   variable runs   \ how often the first answer was good, and how many there were
: all-accepted? ( outcome -- flag ) ok? refusals 0= and ;
: over-library ( -- outcome )
  units-let-go recheck-free refusals-free  library-made text-taken  ['] as-view true units-check ;
: alone ( -- outcome )
  units-let-go recheck-free library-close refusals-free  text-taken  ['] world-parts true units-check ;
: note-doubt ( outcome -- outcome )
  [defined] tell-doubts [if]
    dup all-accepted? 0= if
      cr runs @ . dup . recheck-why ?dup if string-text type then
      refusals if 0 refusal@ refusal-text @ string-text type then then
  [then] ;
: checked ( -- outcome )
  1 runs +!  over-library note-doubt dup all-accepted? if 1 stood +! else drop alone then ;
