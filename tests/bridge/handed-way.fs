\ The second check of recheck.fs's tests done as another process would: what the file
\ declares written as text after pass 1, all of pass 1 let go, the text read back, and the
\ check over it (bridge/units.fs, units-check.fs). Included by recheck.fs for units.fs.
\ The text, and its copy, as reading changes the bytes.
/slab context-record: out
: out$ ( -- c-addr u ) out slab-data ;
: out-new ( -- ) out slab-free 1 1 28 lshift out slab-init throw ;
create copy 1000000 allot
: copied ( c-addr u -- c-addr' u ) tuck copy swap move copy swap ;
include world-parts.fs
\ (Of an Environment as as-env makes it; what Lean's writer has of the header is the kernel's.)
get-current lean-code set-current
: Lean.Environment.header ( env -- header ) dup 0 ctor-get 0 ctor-get kenv-header dup inc swap dec ;
set-current
bridge-bind
\ (A refusal that nothing cleared is of no matter to the reading of the public part.)
: handed ( env kenv -- flag )
  dup world-kenv !  swap as-env swap  s" refused before" msg-new invalid  out-new public' @ out units-write ;
[defined] by-library [if]   \ units-library.fs
  include library-way.fs
[else]
: checked ( -- outcome )
  recheck-free refusals-free  out$ copied units-read 0= abort" no text"
  ['] world-parts true units-check ;
[then]
variable handed?   \ the last world's public part could be read
: second-check ( env kenv -- outcome )
  handed dup handed? ! if checked else ks-close outcome-invalid then ;
\ (Which of the imports' constants the file could not see is not counted this way.)
: hidden# ( n -- n ) ;
: settled ( -- flag ) handed? @ dup if units-settle then ;
\ (Of a constant that Lean code put into the file only the name is handed over, so an equal
\ theorem of an import's name is taken for another. Such a file is never accepted.)
true constant equal-put-differs?
