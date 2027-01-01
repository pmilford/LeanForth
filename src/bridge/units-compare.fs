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
\   lined-renamed? ( place cinfo -- flag )  after them, until units-let-go: whether the
\       constant at that place of the lines is the module's cinfo but for names that
\       go together (staged.fs's staged-renamed?). staged-free after the last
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
\ (compare.fs's lone-new: the place of declaration d of unit k, or 0 for none.)
20 constant line-bits
: line-place ( k d -- u )   \ 0, so never renamed, for a d that has no room
  dup line-bits rshift if 2drop 0 else swap 1+ line-bits lshift or then ;
: placed-at ( u -- k d ) dup line-bits rshift 1- swap 1 line-bits lshift 1- and ;
: line-lone+ ( u d -- )
  swap box swap dup staged-name swap staged-safe? 0= lone-new false lone+ ;
: name-tallied ( how loose? name -- ) dup number-kept  -rot swap tally-name+ ;
: line-tallied ( d how -- )
  swap dup loose-beside? swap staged-name ['] name-tallied ['] dec finally ;
: alone-tallied ( d -- )   \ only the file has it; its place, where it was read
  cp cp-read @ if cp cp-unit @ over line-place else 0 then swap line-lone+ ;
: constant-compared ( d -- )
  dup cp cp-own# @ cp cp-read @ how-of
  dup cmp-here = if drop alone-tallied else line-tallied then ;
: constants-compared ( -- )   \ of cp-unit
  cp cp-own# @ 0 ?do i staged-block? 0= if i constant-compared then loop ;
: unit-restaged ( k -- ) staged-new unit-staged ?room ;
\ (Lines that the stage refuses leave it empty: then nothing of the unit equals Lean's.)
: beside-staged? ( cinfos -- flag )   \ taken; the stage takes no text without a line
  {: a :}  a array-size if a staged-cinfos ok? else true then  a dec ;
: unit-beside ( k -- ) dup cp cp-unit !  unit-restaged  staged# cp cp-own# ! ;
: lines-read? ( -- flag )
  cp cp-own# @ leans-beside beside-staged?
  dup 0= if cp cp-unit @ unit-restaged then
  cp cp-unit @ handed@ handed-state @ state-same = and ;
: unit-compared ( k -- ) unit-beside  lines-read? cp cp-read !  constants-compared ;
: unowned-compared ( name -- )
  dup leans if false cmp-different tally-name+ exit then
  counted 0 box swap false lone-new false lone+ ;
: only-lean ( cinfo -- )
  dup info-name dup uc uc-final number-in 0< swap unowned? 0= and
  if true cinfo-lone+ else drop then ;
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
: lined-renamed? ( place cinfo -- flag )
  over 0= if drop exit then
  swap placed-at swap unit-restaged  staged# rot lean-staged
  ok? if staged-renamed? else 2drop false then ;
bridge-close
base !
