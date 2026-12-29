\ Whether the constants that another process handed over (units.fs) are those Lean stored
\ for the file's module: compare.fs's question, asked where the file's constants are the
\ lines of an export and no objects (ADR 0025, D15). Untrusted, and no verdict. The
\ module's constants of a unit's names are written as lines into the stage that holds the
\ unit (staged.fs), and two of one name compare by the stage's numbers. So what the lines
\ do not hold is not compared: metadata, and whether a `let` was written `have`.
\
\ Words (lf-bridge), after units-check (its units and names):
\   units-compare ( imports md -- flag )  the finished file's constants, and its imports
\       as compare.fs's compare-with has them, beside a module's data;
\       true: compared, with the results in compare.fs's words. False: compare-why
\   units-compare-with ( imports mod s -- flag )  the same beside a module's file, as
\       compare.fs's compare-with, its other parts asked too
\ A constant of a name that Lean code put into the file (handed-unowned) has only its name
\ here: different from Lean's of that name.
\
\ State: compare.fs's, staged.fs's and units-check.fs's.

base @ decimal
require ./compare.fs
require ./staged.fs
require ./units-check.fs

bridge-open
lf-bridge-private set-current
: leans ( name -- cinfo | 0 ) cp cp-lean nmap@ 0= if 0 then ;
: leans-of ( d -- cinfo | 0 ) staged-name dup leans swap dec ;
\ The module's constants of the names of the stage's first own#, an Array.
: leans-beside ( own# -- cinfos )
  mk-empty-array swap 0 ?do
    i staged-block? 0= if i leans-of ?dup if counted array-push then then loop ;
\ How constant d compares with the one of its name after the first own#.
: how-beside ( d own# -- how ) {: d own# :}
  staged# own# ?do i staged-block? 0= if d i staged-same-name? if
    d i staged-how unloop exit then then loop cmp-different ;
\ (As compare.fs counts: apart when neither of the two is safe.)
: loose-beside? ( d -- flag )
  dup staged-safe? if drop false exit then leans-of dup if left-out? else drop true then ;
: how-of ( d own# read? -- how ) {: d own# read? :}
  d leans-of 0= if cmp-here exit then
  read? if d own# how-beside else cmp-different then ;
: constants-compared ( own# read? -- ) {: own# read? :}
  own# 0 ?do i staged-block? 0= if
    i staged-name dup i loose-beside? i own# read? how-of tally-name+ dec then loop ;
: unit-restaged ( k -- ) staged-new unit-staged ?room ;
\ (Lines that the stage refuses leave it empty: then nothing of the unit equals Lean's.)
: unit-compared ( k -- )
  dup unit-restaged staged# {: k own# :}
  own# leans-beside dup staged-cinfos swap dec ok? dup 0= if k unit-restaged then
  k handed@ handed-state @ state-same = and own# swap constants-compared ;
: unowned-compared ( name -- )
  dup leans if cmp-different else cmp-here then false swap tally-name+ ;
: only-lean ( cinfo -- )
  dup info-name dup uc uc-final number-in 0< swap unowned? 0= and
  if cmp-lean tally+ else drop then ;
lf-bridge set-current
: units-compare ( imports md -- flag )
  {: imports md :} tallies-new  imports md module-taken? 0= if false exit then
  handed# 0 ?do i handed@ handed-final @ if i unit-compared then loop  staged-free
  handed-unowned ['] unowned-compared array-each
  md md-constants ['] only-lean array-each  true ;
: units-agree ( imports mod md -- flag )
  {: mod md :} md units-compare  mod md outers-like? and ;
: units-compare-with ( imports mod s -- flag )
  cl-again  over swap mp-file dup if units-agree else nip nip then ;
bridge-close
base !
