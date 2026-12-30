\ The imports that the environment of a finished file has otherwise than its modules, for
\ a process that will check the file's declarations over the modules alone
\ (bridge/units.fs hands them over, units-check.fs refuses what rests on them; ADR 0025).
\ Lean code of a file can put another constant under an import's name. When a declaration
\ names that import, what it meant is handed over with it; when it is reached through
\ another import only, nothing else would tell. The question is the one `elab FILE` asks,
\ so that both ways give one answer:
\   - of a file without a `module` header, settled.fs's of every import that the first
\     check reached: is it, in the finished file, what the kernel was given, and is that
\     what its module holds;
\   - of a file with one, recheck.fs's of every import that the finished file sees: does
\     it agree with the private part of its module. All of them are asked, as the first
\     check does not reach what the second will; but only when the file's code made
\     another map of the imports or of their modules' numbers (const2ModIdx), or gave an
\     import's name to a constant of the file. Else none can differ: Lean's maps are then
\     the very objects that it made of the modules. What the map of numbers says is asked
\     about, never relied on: the constants are taken from the modules themselves.
\ Untrusted: it runs beside the file's code.
\
\ Words (lf-bridge):
\   replaced-each ( i*x xt -- j*x flag )  after recheck-units and public-judged
\       (settled.fs):
\       xt ( i*x name state -- j*x ) on each such import, its name borrowed, with
\       settled.fs's state-changed, state-dropped or state-foreign, or state-apart in a
\       file with a header. False: the final environment's modules cannot be read, and
\       recheck-why says why
\
\ Example (bridge/units.fs):  ['] replaced-line replaced-each
\
\ State: none; settled.fs's, recheck.fs's and module-parts.fs's are read.

base @ decimal
require ./add-decl.fs
require ./recheck.fs
require ./settled.fs

bridge-open
lf-bridge set-current
#states constant state-apart
lf-bridge-private set-current
\ ---- A file without the header: the first check's slots.
: name-told ( i*x xt name state -- j*x xt ) {: xt name state :}
  name state xt execute  name dec  xt ;
: slot-replaced ( i*x xt d -- j*x xt )
  dup ks-library? 0= if drop exit then
  dup own-state ?dup if swap slot-lean-name swap name-told else drop then ;
: slots-replaced ( i*x xt -- j*x ) ks-slots# 0 ?do i slot-replaced loop drop ;

\ ---- A file with one: the constants of its modules.
: import-name? ( flag cinfo -- flag' ) info-name env-home 0< 0= or ;
\ The map from a constant's name to its module's number (Kernel.Environment.const2ModIdx),
\ and the two that getModuleIdxFor? asks: of the private and the public view, the two
\ fields of an Environment's base.
: numbers-of ( kenv -- map | 0 ) dup kenv-header if 2 ctor-get else drop 0 then ;
: number-maps ( env -- map1 map2 )
  0 ctor-get dup 0 ctor-get numbers-of swap 1 ctor-get numbers-of ;
: maps-touched? ( -- flag )
  runtime-first-marked ?dup 0= if true exit then
  number-maps  rv rv-env @ number-maps  d= 0=
  file-kenv imports-of  rv rv-kenv @ imports-of <>  or ;
: imports-touched? ( -- flag )
  maps-touched?
  ['] import-name? rv rv-kenv @ own-constants-each ;
\ An import that the finished file sees and does not name the module m of. The other
\ module it names is asked in its turn, when that has the name; when it does not, or when
\ no module is named, the answer is the one of `elab FILE` (recheck.fs's part-lacks,
\ settled.fs's shadowed?). A constant that the file declared under the name of an import
\ it cannot see is told with its unit.
: homeless-state ( name seen -- state | 0 )
  dup number-of 0< 0= if 2drop 0 exit then
  other-there? if state-changed else 0 then ;
: elsewhere-state ( name seen number -- state | 0 )
  dup 0< if drop homeless-state exit then
  nip mp-find-in if drop 0 else state-apart then ;
: import-state ( name seen real m -- state | 0 )
  {: n seen real m :}  n env-home {: k :}
  k m <> if n seen k elsewhere-state exit then
  seen real agrees? if 0 else state-apart then ;
\ (An index that the first check made stays: the session holds constants of files behind
\ it.)
: constant-replaced ( i*x xt m cinfo name k -- j*x xt m )
  drop {: xt m c n :}
  n env-seen ?dup if n swap c m import-state ?dup if n swap xt execute then then  xt m ;
: module-replaced ( i*x xt m -- j*x xt )
  dup md@ dup scalar? if 2drop else ['] constant-replaced md-each drop then ;
: modules-replaced ( i*x xt -- j*x flag )
  imports-touched? 0= if drop true exit then
  closure-ready  mp-modules 0= if index-filled then
  mp-modules 0 ?do cl-ok? if i module-replaced then loop drop
  cl-ok? dup 0= if stopped-why then ;
lf-bridge set-current
: replaced-each ( i*x xt -- j*x flag )
  exported-view @ if modules-replaced else slots-replaced true then ;
bridge-close
base !
