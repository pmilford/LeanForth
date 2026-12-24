\ Unit tests of the second check of a file with a `module` header (src/bridge/recheck.fs, slice
\ K3) and of module-parts.fs's words that only it calls (mp-known, mp-find-in, mp-home). Small
\ worlds of modules are built here, each with a main and a private part; pass 1 is the real add
\ path over the doubles of env-double.fs, on what the main parts show; recheck then gives its
\ verdicts over the private parts. Asked of each world: every outcome of a declaration
\ (accepted, rejected, not supported, malformed), why, and that nothing is accepted over what
\ the file saw instead of what the module holds. The real files are tests/elab/elab_modules.py's.
include recheck-cases.fs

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
\ ---- The session stopped by another context's while the units are checked: no verdict of any.
: other-session ( -- )
  context-new throw {: c :} c context-use  0 box fine 0 0 rot 0 box add-decl drop
  context-main context-use c context-free drop ;
: stopped-check ( -- broken? refusals verdict )
  real-hidT as-hidT  s" t" by-hidT adds  kenv' final !
  pass-free env-source rv rv-source !  final @ rv rv-kenv !  final @ rv rv-env !  mk-empty-array rv rv-hidden !
  started drop imports-checked drop  other-session units-checked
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
