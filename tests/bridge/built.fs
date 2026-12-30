\ Unit tests of the judge of modules made in the run (src/bridge/built.fs), and of the way in
\ from memory (src/rt/region.fs's region-from and regions-kept-all) under it. The modules
\ are files that tests/bridge/built-modules.lean made, most of which no elaborator of a right
\ file would send; here their bytes are given as a file's process sends them, never their
\ place on the disk. Asked of each: accepted or not, why, and that a module that is refused
\ leaves nothing behind. The command, on Lean's own sources, is tests/elab/elab_build.py's.
\ Gforth 1.0.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/checks.fs
require ../support/capture.fs
require ../../src/load/olean.fs
require ../../src/cli/elab-output.fs
require ../../src/bridge/built.fs
decimal
bridge-open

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

\ ---- Right modules.
true regions-keep
T{ build-begun s" p" name-slot 0< -> false }T
T{ s" One" one kept? s" h" name-slot 0< -> outcome-ok true false }T
T{ s" Parted" five kept? -> outcome-ok true }T
\ Its parts are under their names now, all five, from memory (the same region each time).
: region-of ( k -- region | 0 ) part-file mk-string dup region-kept swap dec ;
: all-kept? ( n -- flag ) true swap 0 ?do i region-of 0<> and loop ;
T{ 5 all-kept?  0 region-of 0 region# = -> true true }T
\ A theorem tw of another statement is refused, and is in nobody's way after that.
T{ s" Clash" one s" two constants named 'tw', in One and Clash" why? -> outcome-unsupported true }T
\ Another proof of tw, by an axiom of its own, is right, and is told beside the first: of
\ Other's constants, p2 and tw, the second's slot is not the name's.
variable told-axioms
: tell-tw ( n name d -- n' ) swap ks-slot-of over <> if drop 100 + else drop 1+ then ;
T{ s" Other" one built-seconds# built-relaxed# 0 ' tell-tw built-each kept?
   -> outcome-ok 1 0 101 true }T

\ ---- Theorems that another module has: one alike is that one, any other is checked.
T{ s" Wrong" one s" tw: its proof in the module Wrong is not accepted: rejected" why?
   s" tw" name-slot 0< 1 all-kept? -> outcome-rejected true false false }T
\ Of two that are refused the first is told.
T{ s" TwoBad" one s" tw: its proof in the module TwoBad is not accepted" why? -> outcome-rejected true }T
T{ s" Base One" 1 s" Over" judged s" tw: its proof in the module Over is not accepted" why?
   -> outcome-rejected true }T

\ ---- A name is looked up in what the module imports, whatever the session has.
T{ s" Stray" one s" unknown constant 'tw'" why? s" u" name-slot -> outcome-invalid true -1 }T
T{ s" Alike" one s" tw is of a module that this one does not import" why?
   -> outcome-rejected true }T
T{ s" Base Alike" 1 s" Loop" judged s" it imports a module that this build has not accepted" why?
   -> outcome-invalid true }T
\ (With One among its imports it is as right as One.)
T{ s" Base One" 1 s" Stray" judged -> outcome-invalid }T   \ (its header says Base alone)

\ ---- A module that is refused leaves nothing: another can have its names.
T{ s" Bad" one s" x: rejected" why? s" x" name-slot s" y" name-slot s" z" name-slot
   -> outcome-rejected true -1 -1 -1 }T
\ (z was accepted; its slot serves no module any more.)
T{ ks-slots# 1- dup ks-accepted? swap ks-library? -> false false }T
T{ s" Fine" one s" x" name-slot 0< kept? -> outcome-ok false true }T
\ Every slot that its steps rest on is of a module that it reaches: asked again when the view
\ has already answered for each name (here the view is emptied in between).
T{ mj mj-from @ ks-slots# <  view-emptied all-reached ?noted
   s" of a module that this one does not import" why? -> true true }T
\ One name for two things: not in one build, though neither module reaches the other.
T{ s" N1" one kept? s" N2" one s" two constants named 'n', in N1 and N2" why?
   -> outcome-ok true outcome-unsupported true }T
T{ s" Two" one s" it has two constants 'tw'" why? -> outcome-invalid true }T
\ What is unsafe passes Lean's relaxed check, and is counted by itself.
T{ s" Marked" one built-relaxed# s" marked" name-slot ks-accepted? s" free" name-slot ks-accepted?
   -> outcome-ok 1 false true }T
T{ s" Loose" one s" 'trick' is unsafe or partial, and a safe constant uses it" why?
   s" trick" name-slot -> outcome-invalid true -1 }T

\ ---- The module is the file's: as many parts as the header asks for, each with its
\ imports in their order and its `module`; no constant but in the first three.
: foreign? ( outcome -- flag )
  outcome-invalid = s" does not have the imports of the file's header, or has constants" why? and ;
T{ s" IrConst" five foreign? s" IrName" five foreign? s" SigConst" five foreign? s" IrImports" five foreign?
   s" OneImport" five foreign? s" NoFlag" five foreign?
   -> true true true true true true }T
\ (A number stands where an array belongs.)
T{ s" NoImports" one foreign? s" SigShape" five foreign? -> true true }T
T{ s" " 1 s" One" judged foreign?  s" Base Base" 1 s" One" judged foreign?
   s" Fine" 1 s" One" judged foreign?  s" Base" 1 s" Parted" judged foreign?
   -> true true true true }T
: marked ( k -- ) sent made-imports @ 0 array-uget-borrowed cell rot + 1 ctor-set-uint8 ;
: marked-one ( k -- outcome )   \ its header says `import all`, or `meta import`
  >r s" Base" 1 s" One" from-file r> marked built-judged ;
T{ 0 marked-one foreign? 2 marked-one foreign? -> true true }T
: fewer ( n -- outcome )
  s" Base" 5 s" Parted" from-file made-parts !  sent built-judged ;
T{ 3 fewer s" its parts are not those that Lean writes" why? 0 fewer
   -> outcome-invalid true outcome-invalid }T
\ What the first part shows is what the third holds.
T{ s" Shown" five s" the exported and the private part of 'claim' (module Shown) differ" why?
   -> outcome-invalid true }T
T{ s" Served" five s" part of 'claim' (module Served) differ" why? -> outcome-invalid true }T

\ ---- Bytes that are no module file, or say what is not so.
\ (An index goes by a name's stored hash: with another one the name is not found.)
: byte-off ( c-addr u -- )   \ in part 0, where those bytes are
  0 at-made 2@ 2swap search 0= abort" no such bytes" drop dup c@ 1 xor swap c! ;
variable hash-cell
: hash-off ( name-addr name-u file-addr file-u -- outcome )
  2>r s" Base" 1 2r> from-file drop
  dotted dup name-hash hash-cell ! dec  hash-cell 8 byte-off  sent built-judged ;
: other-hash? ( outcome -- flag )
  outcome-invalid = s" a name in it has another hash than Lean gives it" why? and ;
T{ s" z" s" Fine" hash-off other-hash? s" pre" s" Numbered" hash-off other-hash? -> true true }T
T{ s" Numbered" one s" OddName" one other-hash? -> outcome-ok true }T
\ (The prefix alone has a wrong one, from which that of the whole was then made rightly.)
: whole-hash ( prefix -- u ) counted s" tw" mk-string name-mk-str dup name-hash swap dec ;
: prefix-off ( -- outcome )
  s" Base" 1 s" Prefixed" from-file drop  s" pre" dotted {: pre :}
  pre whole-hash hash-cell !  hash-cell 8 0 at-made 2@ 2swap search 0= abort" no hash" drop {: at :}
  pre name-hash hash-cell !  hash-cell 8 byte-off
  pre cell 2* + dup c@ 1 xor swap c!  pre whole-hash at !  pre dec  sent built-judged ;
T{ s" Prefixed" one prefix-off other-hash? -> outcome-ok true }T
: cut-to ( u -- outcome )
  >r s" Base" 1 s" Fine" from-file drop  r> 0 at-made !  sent built-judged ;
T{ 0 cut-to ok? 8 cut-to ok? 60 cut-to ok? 600 cut-to ok? -> false false false false }T
: no-such-tag ( -- outcome )
  s" Base" 1 s" Fine" from-file drop  s" olean" byte-off  sent built-judged ;
T{ no-such-tag s" Fine.olean', invalid header" why? -> outcome-invalid true }T
\ (Of five parts the first: those after it are not read.)
: first-of-five ( -- outcome )
  s" Base" 5 s" Parted" from-file drop  s" olean" byte-off  sent built-judged ;
T{ first-of-five s" Parted.olean', invalid header" why? -> outcome-invalid true }T

\ ---- Nothing overlooked: a constant without a slot, or slots that cannot be read, end it.
: ended-by ( xt -- ) mj mj-why held-go  outcome-ok mj mj-outcome !  execute ?noted ;
T{ s" Stray" one drop  ' all-judged ended-by s" the constant 'u' has no verdict" why?
   mj mj-outcome @ -> true outcome-invalid }T
T{ 0 in-reach? -> true }T   \ (the session's own base is everybody's)

\ ---- After all that the session is as good as before; and a name that has a region is
\ not given out again.
T{ built-broken? s" One" one kept? 1 all-kept? -> false outcome-ok false true }T
\ A check that threw ends all of it.
: broken ( -- ) true kss kss-broken ! ;
T{ broken s" Other" one ok? built-broken? -> false true }T
T{ built-begin ok? -> false }T   \ (nor does another build begin in it)
\ A session over any other base than its own is none for a build.
: over-other ( -- outcome ) kss kss-base-count dup @ >r  5 over !  built-begin  r> rot ! ;
T{ false kss kss-broken !  over-other -> outcome-invalid }T
T{ ks-close ' all-judged ended-by s" the kernel's slots cannot be read" why? -> true }T
sent-clear built-free
T{ built-free -> }T   \ (twice is once)
bridge-close
cr .( bridge/built: done) cr bye
