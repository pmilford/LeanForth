\ The files of elab.fs's tests checked in two halves, as elab --all checks a file (cli/elab.fs,
\ elab-first-half and elab-second-half): the first hands over what the file declares, and
\ after everything of it is let go the second checks that. Status and report must be those
\ of the plain check, line by line. Included at the end of elab.fs.
include ../bridge/world-parts.fs
create told /slab allot  told /slab erase   \ what the first half hands over
: told-new ( -- ) told slab-free 1 1 28 lshift told slab-init throw ;
1000000 allocate throw constant told-copy   \ (reading changes the bytes)
: told$ ( -- c-addr u ) told slab-data tuck told-copy swap move told-copy swap ;
\ (Nothing of the first half is left but the text.)
: second-begins ( -- )
  unpin  ks-close recheck-free units-check-free units-let-go refusals-free compare-free
  io-refused-clear  el /el erase cli-start  seeds-known seeds-noted  s" f.lean" el el-file 2!  strict? @ cli-strict-axioms! ;
: no-modules ( -- ) mk-empty-array mp-imports ;
: json-on ( -- ) true el el-json ! ;
defer half-imports ( -- )  ' no-modules is half-imports
: second-half ( -- n ) told$ ['] half-imports elab-second-half ;
\ (The second half reads the modules that the text names, whatever the file's code changed.)
: text-kenv ( -- kenv | 0 )
  file-kenv dup if dup kenv-header if exit then then drop  el el-env @ ;
: first-half ( xt -- )
  fresh json-on told-new  [: told elab-first-half ;] >string-execute 2drop
  text-kenv dup if counted then world-kenv ! ;
: by-halves ( xt -- n c-addr u ) first-half second-begins json-on ['] second-half >string-execute ;
: by-one ( xt -- n c-addr u ) fresh json-on ['] ran >string-execute ;

\ How many imported constants were not reached is not handed over: both texts without it.
: up-to ( c-addr u pat-addr pat-u -- c-addr u' ) 2>r 2dup 2r> search if nip - else 2drop then ;
: past ( c-addr u pat-addr pat-u -- c-addr' u' ) search 0= if drop 0 then ;
: declared$ ( c-addr u -- c-addr u' ) s\" ,\"importedNotChecked\":" up-to s\" ,\"importedChecked\":" up-to ;
: ended$ ( c-addr u -- c-addr' u' ) s\" ,\"status\":" past ;
: same-text? ( c-addr u c-addr2 u2 -- flag ) {: a u b v :}
  a u declared$ b v declared$ compare 0=  a u ended$ b v ended$ compare 0= and ;
: halves-differ ( xt n c-addr u n2 c-addr2 u2 -- )
  {: xt n a u m b v :} cr xt id. n . a u type cr m . b v type ;
: same? ( xt -- flag ) {: xt :}
  xt by-one {: n a u :}  xt by-halves {: m b v :}
  n m =  a u b v same-text? and dup 0= if xt n a u m b v halves-differ then ;
: all-same? ( xt1 .. xtn n -- flag ) true swap 0 ?do swap same? and loop ;
T{ ' wrong ' wrong-only ' dropped ' unasked ' unasked-wrong ' helper 6 all-same? -> true }T
T{ ' again ' again-unasked ' again-else ' again-by-lean ' examples-wrong ' wrong-example 6 all-same? -> true }T
T{ ' errors-only ' unsupported ' two ' relaxed-two ' relaxed-partial ' relaxed-helper 6 all-same? -> true }T
T{ ' relaxed-used ' by-axiom ' by-example ' by-private ' by-helper ' private-good 6 all-same? -> true }T
T{ ' forger ' smuggled ' good ' made ' by-two ' empty 6 all-same? -> true }T
T{ ' other-claim ' same-claim ' no-claim ' deeper ' other-statement 5 all-same? -> true }T
T{ ' example-alone ' example-other ' example-kept ' unsafe-other ' other-number 5 all-same? -> true }T
\ (Half a block, which only Lean code of a test's kind can leave: refused by either way, each
\ for a reason of its own.)
: neither-accepts? ( xt -- flag ) dup by-one 2drop swap by-halves 2drop 0<> swap 0<> and ;
T{ ' over-block neither-accepts? ' other-ctor neither-accepts? -> true true }T
T{ ' replaced-ends ' replaced-fails ' gap-ends ' example-ends ' again-good-ends ' group-ends ' groups
   ' ctors-refused ' own-axiom 9 all-same? -> true }T
T{ ' catches ' uncaught-refusal ' wrong-hidden 3 all-same? -> true }T
\ What the kernel answered to the file's code, or could not, is told by the second half too.
T{ ' asks-fun ' asks-prop ' asks-lost ' asks-gap 4 all-same? -> true }T
strict? off
T{ ' by-axiom ' by-helper ' good 3 all-same? -> true }T
strict? on
\ The public part of a `module` file, and a constant beside an import of its name: what the
\ first half found of them is told by the second.
1 header !
T{ ' two-faced ' hidden ' retyped ' unsafely ' loose-safe ' loose-unsafe ' stood-in 7 all-same? -> true }T
T{ ' more ' only-stray ' empty 3 all-same? -> true }T
T{ ' part-malformed by-halves s\" \"verdict\":\"accepted" holds -> 5 false }T
0 header !
T{ ' shadows by-halves s\" \"declaration\":\"imp\",\"verdict\":\"not supported yet by LeanForth\",\"reason\":\"the finished file has another constant of this name" holds
   -> 2 true }T

\ Imports: the second half reads their modules again. One that the finished file has
\ otherwise is told by the first half, also when the file names it through another import
\ alone (units.fs's line v): the same refusals, in the same words.
' world-parts is half-imports
T{ ' below-changed ' under-other-name ' below ' uses-both 4 all-same? -> true }T
\ The first half gives no verdict, so it takes every import unchecked (ADR 0029 K6a), also of
\ a file with no header; the plain check takes none so.
variable assumed
: below-noted ( -- ) below ks-assumed# assumed ! ;
T{ ' below-noted by-halves 2drop assumed @ 0>  ' below-noted by-one 2drop assumed @ -> 0 true 0 0 }T
T{ ' replaced-import ' of-no-module ' literal ' literal-changed 4 all-same? -> true }T
0 forged !
\ A file with the header: the second half is told so by the text of the file. (d : Prop := A
\ for the file, := hidA in the module; t : A := hidT, whose type d is, does not name it, and
\ the map of the imports is the file's own, so nothing of d is handed over.)
: file-now ( -- ) 0 box env @ ref 1 environment file! ;
: other-d ( -- )
  world{ true exported-view!  s" d" prop A 1 def ci {: d :}
  s" P" nm ax-A ci d s" hidT" s" d" cst 0 ax ci 3 md-part
  ax-A ci s" d" prop s" hidA" cst 1 def ci s" hidT" s" d" cst 0 ax ci s" hidA" prop 0 ax ci 4 md-part module+
  file-now  by-hidT  1 ends-with ;
1 header !
T{ ' other-d s\" \"reason\":\"it uses the imported 'hidT': the exported and the private part of 'd' (module P) differ" by-json
   -> 4 true }T
T{ ' good-module ' false-module ' other-d 3 all-same? -> true }T
T{ ' other-d first-half told slab-data s\" \nv " holds -> false }T   \ (the first half says nothing of d)
0 header !  0 file!
' no-modules is half-imports

\ A run that stopped: its status, why, and what was refused, but nothing accepted (that was
\ checked by the process that ran the file's code, whose word for it is not taken).
: stops-same? ( xt -- flag ) {: xt :}
  xt by-one {: n a u :}  xt by-halves {: m b v :}  n m =
  a u s\" \"stopped\":\"" past s\" \",\"leanErrors" up-to  b v s\" \"stopped\":\"" past s\" \",\"leanErrors" up-to
  compare 0= and  b v s\" \"verdict\":\"accepted" holds 0= and ;
T{ ' ends-itself stops-same? ' ends-late stops-same? ' interprets-late stops-same? ' raises stops-same?
   -> true true true true }T
T{ ' faults-late stops-same? ' needs-word stops-same? ' deadlocks-late stops-same? -> true true true }T
\ Another task was to run while the kernel was at work for the file's code, which the first half
\ alone can know; and more tasks wait than there are stacks for.
T{ ' disturbed-now stops-same? ' disturbed-ends stops-same? ' disturbed-fails stops-same? -> true true true }T
T{ ' disturbed-stops stops-same? ' disturbed-exits stops-same? ' crowds stops-same? unpin -> true true true }T
\ A file whose code changed the imports of its text: the first half says so on its last line (ADR
\ 0024 R10), and the second accepts nothing; what the kernel rejected is told and gives the status.
T{ ' plain-text stops-same? ' plain-regions stops-same? ' plain-written stops-same? -> true true true }T
T{ ' no-regions stops-same? ' no-datas stops-same? -> true true }T
\ (With a module, whose data no region holds any more: the first half finds that first.)
: module-unread ( -- )
  id-proof with-it full-view' text-imported by-it regions' emptied 1 ends-with ;
T{ ' module-unread stops-same? ' module-unread by-halves 2drop -> true 2 }T
T{ ' plain-kernel stops-same? ' plain-wrong stops-same? ' other-failed same? -> true true true }T
1 header !  ' world-parts is half-imports
T{ ' other-text stops-same? ' other-written stops-same? ' hidden-wrong stops-same? -> true true true }T
T{ ' unread-regions stops-same? ' unread-datas stops-same? -> true true }T
T{ ' other-text by-halves 2drop ' hidden-wrong by-halves 2drop -> 2 1 }T
0 header !  ' no-modules is half-imports
T{ ' twice by-halves 2drop ' stage1 by-halves 2drop -> 5 5 }T
\ A session that broke, and modules that do not pair with what Lean read of them, are why, too.
T{ ' broken-refused stops-same? ' broken-stops stops-same? ' unpaired stops-same? -> true true true }T
1 header !
\ (The first half that cannot ask which imports are others says why, as the second check does.)
T{ ' unpaired-module stops-same? -> true }T
0 header !
\ No text of a whole file: nothing is accepted, whatever it says before the cut.
: cut-text ( cut -- n c-addr u )
  ['] good first-half second-begins json-on  told$ rot - ['] no-modules ['] elab-second-half >string-execute ;
T{ 1 cut-text s" did not say all that it declares" holds  2 cut-text s\" \"verdict\":\"accepted" holds
   -> 5 true 5 false }T
\ The functions that ran as Forth are counted in either half, also when the first one
\ stopped; what was counted before the two began, once.
: good-refusing ( -- ) 2 bodies-refused +! good ;
: ends-refusing ( -- ) 3 bodies-refused +! module-unread ;
: refused-by ( xt -- n c-addr u )   \ 10 before the copies, 5 more in the second half
  10 bodies-refused !  first-half second-begins json-on  15 bodies-refused !
  ['] second-half >string-execute ;
code-mode @ constant mode-was  machine-code code-mode !
T{ ' good-refusing refused-by s\" \"machineCodeRefused\":17," holds -> 0 true }T
T{ ' ends-refusing refused-by s\" \"machineCodeRefused\":18," holds -> 2 true }T
\ (A first half that goes on within another, as warm's attempts do after the header: what
\ was counted since the outer one began is handed over too.)
: goes-on-refusing ( -- )
  ['] good-refusing fresh json-on told-new  4 bodies-refused !  told elab-first-goes-on ;
T{ ' goes-on-refusing >string-execute 2drop  told$ units-read handed-bodies -> true 6 }T
mode-was code-mode !  0 bodies-refused !
\ How many constants the file ended with is counted: one more, and nothing is reported.
: miscounted ( -- n c-addr u )
  ['] good first-half second-begins json-on  told$ 2dup s\" \nc 2\n" search 0= abort" no count"
  drop 3 + [char] 4 swap c!  ['] no-modules ['] elab-second-half >string-execute ;
T{ miscounted s" is not one this command can check" holds  miscounted s\" \"verdict\":\"accepted" holds
   -> 5 true 5 false }T
\ A second half that cannot read the file's modules has no verdicts.
: bad-modules ( -- ) mk-empty-array 0 box array-push mp-imports ;
T{ ' good first-half second-begins json-on told$ ' bad-modules ' elab-second-half >string-execute
   s\" \"declaration\"" holds swap 0<> -> false true }T
\ --packed: the mark, the report, and the mark again with the status and a few words; also
\ of a run that stopped before the file was begun.
: packed-by ( xt -- n c-addr u )
  fresh s" MARK 7" el el-mark 2!  [: ['] elab-file reported-run ;] >string-execute ;
T{ ' good packed-by s\" \nMARK 7\n{\"declaration\":\"p\"," holds -> 0 true }T
T{ ' good packed-by s\" }\nMARK 7 0 accepted: 3 declarations; refused: 0\n" holds -> 0 true }T
T{ ' errors-only packed-by s\" \nMARK 7 1 Lean reported errors; no declaration counts as accepted\n" holds -> 1 true }T
T{ ' ends-late packed-by s\" \nMARK 7 2 stopped: the file ended the process itself\n" holds -> 2 true }T
: run-file ( -- n ) ['] elab-file reported-run ;
T{ ' good fresh s" gone.lean" el el-file 2! s" MARK 7" el el-mark 2!
   ' run-file >string-execute s\" \nMARK 7\n{\"format\":" holds -> 4 true }T
