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
\     another map of the imports, or gave an import's name to a constant of the file. Else
\     none can differ: Lean's map is then the very object that it made of the modules.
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
: slots-replaced ( i*x xt -- j*x ) slots# 0 ?do i slot-replaced loop drop ;

\ ---- A file with one: the constants of its modules.
: import-name? ( flag cinfo -- flag' ) info-name env-home 0< 0= or ;
: imports-touched? ( -- flag )
  file-kenv dup if imports-of then  rv rv-kenv @ imports-of <>
  ['] import-name? rv rv-kenv @ own-constants-each ;
\ (Of two modules with the name, the one that Lean's environment names is asked. An index
\ that the first check made stays: the session holds constants of files behind it.)
: constant-replaced ( i*x xt m cinfo name k -- j*x xt m )
  drop {: xt m c n :}
  n env-seen ?dup if c agrees? 0= if n env-home m = if
    n state-apart xt execute then then then  xt m ;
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
