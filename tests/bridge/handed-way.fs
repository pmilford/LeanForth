\ The second check of recheck.fs's tests done as another process would: what the file
\ declares written as text after pass 1, all of pass 1 let go, the text read back, and the
\ check over it (bridge/units.fs, units-check.fs). Included by recheck.fs for units.fs.
\ The text, and its copy, as reading changes the bytes.
/slab context-record: out
: out$ ( -- c-addr u ) out slab-data ;
: out-new ( -- ) out slab-free 1 1 28 lshift out slab-init throw ;
create copy 1000000 allot
: copied ( c-addr u -- c-addr' u ) tuck copy swap move copy swap ;
variable world-kenv
\ The modules in Lean's order, a `module`'s main part known beside its private one
\ (recheck.fs's pair, which the file's own process has no need to tell).
: world-module ( r k -- r' ) {: k :}
  modules k array-uget-borrowed dup has-data? 0= if drop 0 0 mp-known exit then
  module-name over root-at {: mod main :}
  module-datas k array-uget-borrowed last-part main swap
  dup if main main 2 pick outers! then nip  mod swap mp-known ;
: world-parts ( -- )
  world-kenv @ rv rv-kenv !  0 modules array-size 0 ?do i world-module loop drop
  0 rv rv-kenv !  mp-rest ;
\ (A refusal that nothing cleared is of no matter to the reading of the public part.)
: handed ( env kenv -- flag )
  dup world-kenv !  s" refused before" msg-new invalid  out-new public' @ out units-write ;
: checked ( -- outcome )
  recheck-free refusals-free  out$ copied units-read 0= abort" no text"
  ['] world-parts true units-check ;
variable handed?   \ the last world's public part could be read
: second-check ( env kenv -- outcome )
  handed dup handed? ! if checked else outcome-invalid then ;
\ (Which of the imports' constants the file could not see is not counted this way.)
: hidden# ( n -- n ) ;
: settled ( -- flag ) handed? @ dup if units-settle then ;
\ (Of a constant that Lean code put into the file only the name is handed over, so an equal
\ theorem of an import's name is taken for another. Such a file is never accepted.)
true constant equal-put-differs?
