\ The modules of tests/bridge/fixtures/built (made by tests/bridge/built-modules.lean), given
\ to the judge of modules (src/bridge/built.fs) as a file's process sends them. Test-only;
\ for tests/bridge/built.fs and built-doubles.fs, inside bridge-open.
\   build-begun ( -- )  the session, with the module Base accepted in it
\   one five ( c-addr u -- outcome )  that module over Base judged, of one part or five
\   why? ( c-addr u -- flag )  the reason has these words

\ ---- A module as a file's process sends it: NAME's files in fixtures/built.
create sent /made allot  sent /made erase
: at-made ( k -- a-addr ) 2* cells sent made-bytes + ;
: fixture ( c-addr u -- s ) s" tests/bridge/fixtures/built/" msg-new -rot msg+ s" .olean" msg+ ;
: part-file ( k -- c-addr u ) sent made-files @ swap array-uget-borrowed string-text ;
: sent-clear ( -- )
  most-parts 0 do i at-made cell+ @ ?dup if free throw then loop
  sent made-name held-go sent made-imports held-go sent made-files held-go  sent /made erase ;
: part-slurped ( k -- ) dup part-file slurp-file rot at-made 2! ;
\ The header: `module` or not, and the imports as text, `Base One`.
: import-one ( name -- import ) 0 1 3 alloc-ctor 0 field! dup cell 1+ 1 ctor-set-uint8 ;
: imports-of ( c-addr u -- imports )
  mk-empty-array begin 2 pick 2 pick nip while
    >r 2dup bl before-char dotted import-one r> swap array-push >r bl after-char r> repeat
  nip nip ;
: from-file ( header-addr header-u parts name-addr name-u -- made )
  sent-clear  2dup dotted sent made-name !  fixture {: f :}
  f string-text output!  output-names counted sent made-files !  0 0 output!  f dec
  dup sent made-parts !  dup 5 = sent made-module? !
  0 ?do i part-slurped loop  imports-of sent made-imports !  sent ;
: judged ( imports parts name -- outcome ) from-file built-judged ;
: one ( c-addr u -- outcome ) 2>r s" Base" 1 2r> judged ;
: five ( c-addr u -- outcome ) 2>r s" Base" 5 2r> judged ;
: why? ( c-addr u -- flag )
  built-why ?dup if string-text 2swap search nip nip else 2drop false then ;
: kept? ( -- flag ) built-given ;
: build-begun ( -- ) built-begin ok? 0= abort" no session"  s" " 1 s" Base" judged ok? 0= abort" Base"
  kept? 0= abort" Base kept" ;
: name-slot ( c-addr u -- d ) dotted dup ks-slot-of swap dec ;

