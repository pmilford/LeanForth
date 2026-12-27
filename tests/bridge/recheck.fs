\ Unit tests of the second check of a file with a `module` header (src/bridge/recheck.fs, slice
\ K3) and of module-parts.fs's words that only it calls (mp-known, mp-find-in, mp-home). Small
\ worlds of modules are built here, each with a main and a private part; pass 1 is the real add
\ path over the doubles of env-double.fs, on what the main parts show; recheck then gives its
\ verdicts over the private parts. Asked of each world: every outcome of a declaration
\ (accepted, rejected, not supported, malformed), why, and that nothing is accepted over what
\ the file saw instead of what the module holds. The real files are tests/elab/elab_modules.py's.
include recheck-cases.fs
require ../../src/bridge/replaced.fs

\ ---- Of one theorem in two modules the later is found, or with mp-first-kept the first.
real-hidT constant one-thm   real-hidT constant again-thm
: twice-in ( first? -- cinfo )
  mp-closure  [: drop 0 ;] ['] 2drop ['] 2drop mp-start  if mp-first-kept then
  P one-thm ref 1 md-part mp-known  s" P2" nm again-thm ref 1 md-part mp-known
  mp-index  s" hidT" nm mp-find 0= abort" not found" ;
T{ false twice-in again-thm =  true twice-in one-thm =  mp-twins -> true true 1 }T
mp-free

\ ---- What only this way has.
\ An object that no module has under its name, as Lean code can put one there, equal to what
\ two modules show: the constant is that of the module named, the first, also when a module
\ that Lean left out (Plain, for hidD) was read before. (From another process it is refused.)
: B' ( -- e ) s" B'" cst ;
: tw-shown ( -- cinfo ) s" tw" B' 0 ax ci ;
: tw-in ( c-addr u -- )   \ the module of that name, whose tw is by an axiom named so
  {: a u :}  a u nm  tw-shown 1 md-part
  a u B' 0 ax ci  s" tw" B' a u cst thm ci  2 md-part module+ ;
: tw-of-none ( -- )
  left-out  s" Q0" nm s" B'" prop 0 ax ci 1 md-part dup inc dup module+
  s" Q1" tw-in s" Q2" tw-in  tw-shown sees  s" t" B' s" tw" cst thm adds ;
tw-of-none
T{ ends s" e" verdict s" t" verdict  s" Q1" nm ks-library-of 0<>  s" Q2" nm ks-library-of 0<>
   mp-modules -> outcome-ok 0 0 true false 5 }T
\ ---- What makes the index throws half way, as when a stack is full (here an address that is none):
\ no half of one is taken for the whole. The parts of the file's modules are made anew when asked for
\ again; when the modules that Lean left out were being read, every name is refused from then on.
: throws? ( xt -- flag ) catch 0<> ;
: no-header ( -- kenv )   \ (never let go)
  0 box 0 box 0 box 0 box 0 box 8 0 6 0 alloc-ctor 5 field! 4 field! 3 field! 2 field! 1 field! 0 field! ;
no-header constant headless
: parts-broken ( -- threw? made? )
  recheck-free  headless file!  ['] parts-ready throws?  rv rv-hidden @ 0<>  0 file! ;
T{ parts-broken  final @ file! parts-ready  rv rv-hidden @ 0<> mp-modules 0> 0 file!
   -> true false true true }T
\ Two modules, and Lean's code replaced an import of the second. The file's end asks for the index too:
\ told ( -- n flag ) is how many replaced imports it tells, and whether it could look at all of them.
: two-modules ( -- )
  world{  P-hidT+  Q a-info ref 1 md-part  a-info ref s" hidB" A 0 ax ci 2 md-part module+
  s" hidB" prop 0 ax ci env @ list-cons env ! ;
: finished ( -- ) mp-closure  kenv' final !  final @ file! ;
: told ( -- n flag )
  final @ dup recheck-units  0 [: ( n name state -- n' ) 2drop 1+ ;] replaced-each  0 file! ;
\ The second does not pair with its regions, the last of which is lost: none is taken for all, whether
\ a declaration asked before or not.
: unpaired-told ( asked? -- modules n flag )
  two-modules  regions' @ array-pop regions' !  finished
  if parts-ready then mp-modules  told  cl-again ;
T{ true unpaired-told  false unpaired-told -> 0 0 false  0 0 false }T
\ Thrown at each request of memory in turn: the index has both modules or none, and the import is told.
[defined] replace-word [if]
include ../support/short-room.fs
: stopped-at ( n -- threw? ) requests !  ['] parts-ready throws?  0 requests ! ;
: holds? ( n paired -- flag ) rv rv-paired @ = swap mp-modules = and ;
: tells-one? ( n -- threw? right? )   \ the n-th request thrown
  two-modules finished  stopped-at  dup if 0 false else 2 true then holds?
  told swap 1 = and and ;
: all-tell-one ( -- n flag )   \ n: the first request that is not made; the flag: right each time
  1 true begin over tells-one? rot and swap while swap 1+ swap repeat ;
T{ all-tell-one swap 10 > -> true true }T
[then]
: rest-broken ( -- threw? outcome )
  left-out ends drop  false rv rv-rest !  mp mp-datas @  8 mp mp-datas !
  ['] rest-read throws? swap mp mp-datas !  s" A" nm sole? drop cl-outcome ;
T{ rest-broken  rv rv-unread @ 0<> -> true outcome-unsupported true }T
cl-again

\ ---- The session stopped by another context's while the units are checked: no verdict of any.
: other-session ( -- )
  context-new throw {: c :} c context-use  0 box fine 0 0 rot 0 box add-decl drop
  context-main context-use c context-free drop ;
: stopped-check ( -- broken? refusals verdict )
  real-hidT as-hidT  s" t" by-hidT adds  kenv' final !
  pass-free env-source rv rv-source !  final @ rv rv-kenv !  final @ rv rv-env !  mk-empty-array rv rv-hidden !
  started drop imports-checked  other-session units-checked
  ks-broken? refusals s" t" nm refused-as ;
T{ stopped-check -> true 0 0 }T

\ ---- Names of examples: by the last part, never the anonymous one or a number.
T{ 0 box example? s" _example" nm 1 nm# example? s" N" nm s" _example" nm. example?
   -> false false true }T
\ ---- elab --times: each check's imported constants and own declarations in parts of their
\ own, the verdicts as without; with the clocks off nothing is charged.
: charged? ( part -- flag ) times-part nip 0> ;
: charged ( -- 4 5 6 7 ) 8 4 do i charged? loop ;
: checked-twice ( -- code ) real-hidT as-hidT s" t" by-hidT adds times-second ends drop s" t" verdict ;
T{ times? checked-twice charged -> false 0 false false false false }T
T{ times-on real-hidT as-hidT s" t" by-hidT adds charged -> true true false false }T
T{ times-on checked-twice charged -> 0 true true true true }T
\ An import that a declaration needs in a session already open.
T{ real-hidT as-hidT fine adds  times-on  s" t" by-hidT adds charged -> true true false false }T
false tm tm-on !  0 tm tm-check !

\ ---- The heap: all that a check holds is let go; and each allocation refused in turn, where
\ a refusal is never a verdict of the kernel's: accepted, not checked, nothing said, or the
\ runtime's panic, but not rejected.
: held-by ( xt -- n )   \ xt ( -- ): the blocks it leaves, the session closed after it
  real-hidT as-hidT  s" t" by-hidT adds  kenv' final !
  live-blocks @ >r execute recheck-free ks-close live-blocks @ r> - ;
: checked-again ( -- ) final @ dup recheck drop ;
T{ ' noop held-by drop  ' noop held-by  ' checked-again held-by - -> 0 }T
: swept ( -- code )
  real-hidT as-hidT  s" t" by-hidT adds  ends drop  s" t" verdict ;
T{ ' swept ' not-rejected? rt-internal-panic heap-throw-sweep nip -> 0 }T
\ An Environment without a header has no numbers of its constants' modules.
T{ 0 box numbers-of -> 0 }T
world{ ." bridge/recheck: done" cr bye
