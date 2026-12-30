\ The second check in a process of its own (ADR 0025, D3 to D6, D14): the declarations
\ that another process handed over (bridge/units.fs) checked by this one's kernel over the
\ real constants of the file's imports. On the trust boundary, as recheck.fs is, whose
\ check this is with another source of units: which constant a name means is decided here.
\
\ What the other process says is believed in nothing that could make a declaration
\ accepted:
\   - a unit is its export lines: the names it declares and uses are read from them, by
\     bridge/staged.fs, and the kernel reads the same lines;
\   - a name it uses is the file's own when a unit that it names has it; else the other
\     process must have said which object it meant, and that object must be one that a
\     module among the imports of the source's header has under that name, the real one or
\     what its exported part shows of it (recheck.fs then asks that the two agree);
\   - an import that the other process says its file's environment has otherwise is no
\     constant: what rests on it is refused, however it is reached (replaced.fs);
\   - no unit declares a name that any of those modules has, seen by the file or not, but
\     for an equal theorem (recheck.fs's twins);
\   - the finished file has one constant a name: two final units may not share one, and a
\     unit that is not final stands for a constant of the finished file only when the
\     final unit of its name is equal.
\ Whether the lines are the file's declarations it cannot know: units-compare.fs asks
\ Lean's built module.
\
\ Words (lf-bridge), after units-read:
\   units-check ( xt exported? -- outcome )  recheck.fs's recheck for the units read; xt
\       ( -- ) reads the file's imports (mp-imports) by the header of the source that this
\       process has; exported?: it has the word `module`. Not ok:
\       recheck-why; else each verdict as after recheck
\   unit-final? ( cinfo -- flag )  a constant of the finished file; units-final# ( -- n )
\       how many the units declare; units-own? ( name -- flag )  whether that is one
\   units-settle ( -- )  settled.fs's answers for the open session
\   units-check-free ( -- )
\ In a copy of a process that has one index of many modules (module-view.fs) the imports
\ are a view of it, and when that process has a session too, the check goes on in it: the
\ constants that it checked are not checked again (ADR 0025, B-e). A slot of it is used
\ only when its object is the very one that this check would have given the kernel for its
\ name; else, and when anything there is in doubt, units-check is not ok.
\ Proofs that an earlier run checked (kept.fs) are used, when kept-on? is true, only for a
\ file whose view leaves no doubt which constant each name means (rows-fit?); else every
\ proof is checked, and kept-why says why. A slot of the library's session that was given
\ by its statement is used only while its theorem has a row for this file.
\ A ConstantInfo here only stands for one that a unit declares: its name, its kind, and
\ whether its type is a `sorry` (stand-in).
\
\ State: one context record, uc, and units.fs's and recheck.fs's.
base @ decimal
require ../lib/slab.fs
require ./staged.fs
require ./units.fs
require ./module-view.fs
require ./kept.fs
require ./kept-doubles.fs
require ./taken.fs

bridge-open
lf-bridge-private set-current
meant-foreign 1+ constant meant-unmatched   \ an address that no such module has
begin-structure /read-unit
  field: read-names         \ the names it uses that a constant's use can be, an Array
  field: read-records       \ its declaration lines
end-structure
begin-structure /uc
  field: uc-modules         \ units-check's xt
  field: uc-exported        \ and its flag
  /memo +field uc-homes     \ a module's name -> its number (number-in)
  /memo +field uc-rows      \ a name used -> a pair of the module's number, boxed, and the
                            \ object meant; or, boxed, why there is none
  /memo +field uc-shown     \ a name that no unit uses -> the same of what the file sees
                            \ under it, or box 0
  /memo +field uc-final     \ the name of a constant of the finished file -> its unit's
  /slab +field uc-units     \ by unit: /read-unit
  field: uc-one             \ the unit whose lines are being read
end-structure
/uc context-record: uc
: read-unit ( k -- a-addr ) uc uc-units slab-at ;
\ (They hold objects of the modules read, so they go as soon as the check is over.)
: rows-free ( -- ) uc uc-rows nmap-free  uc uc-shown nmap-free ;
lf-bridge set-current
: units-check-free ( -- )
  uc uc-homes nmap-free  rows-free  uc uc-final nmap-free
  [: read-names held-go ;] uc uc-units slab-free-each  uc /uc erase ;
' units-check-free context-teardown
lf-bridge-private set-current

\ ---- What each name meant, checked.
: homes-made ( -- )
  mp-modules 0 ?do i mp-sees? if i i mp-name@ uc uc-homes number-put! then loop ;
: home-of ( mod -- number | -1 ) uc uc-homes number-in ;
\ (Of two equal theorems Lean shows the one and may name the module of the other.)
: object-of ( x name number -- cinfo | 0 ) {: x n m :}
  x n m holder dup 0< if drop 0 else x n rot object-in then ;
: import-row ( number object -- row ) dup inc swap box swap 0 ctor-2 ;
: row-of ( x name mod -- row ) {: x n mod :}
  x meant-unmatched < if x box exit then
  mod home-of {: m :}  m 0< if meant-unmatched box exit then
  x n m object-of dup if m swap import-row else drop meant-unmatched box then ;
: row+ ( triple -- ) {: t :}
  t 2 ctor-get unbox  t 0 ctor-get  t 1 ctor-get row-of  t 0 ctor-get uc uc-rows nmap! ;
: rows-made ( -- ) handed-meant ['] row+ array-each ;
: row ( name -- row | 0 ) uc uc-rows nmap@ 0= if 0 then ;
: import-row? ( row|0 -- flag ) dup 0<> swap scalar? 0= and ;

\ ---- A unit read: its lines into the stage of staged.fs, and what it declares and uses.
: read-now ( -- handed ) uc uc-one @ handed@ ;
: read-lines ( -- outcome ) read-now ['] staged-line handed-lines ;
: unit-staged ( k -- outcome ) uc uc-one ! ['] read-lines staged-put ;
: unread-unit ( outcome -- )
  s" a declaration that the file's process handed over cannot be read" msg-new
  swap cl-refuse ;
\ A ConstantInfo that stands for declaration d.
: sorry-type ( -- e )
  s" sorryAx" dotted 0 box expr-mk-const  0 box expr-mk-sort expr-mk-app
  s" Bool.true" dotted 0 box expr-mk-const expr-mk-app ;
: stand-for ( d -- cinfo )
  dup staged-name 0 box rot dup {: d :}
  staged-sorry? if sorry-type else 0 box expr-mk-sort then
  cval-new  d staged-kind {: k :}  k kind-axiom = if axiom-new else 0 ctor-1 then
  dup k cinfo-new swap dec ;
: stands-in ( d -- )
  dup staged-block? if drop exit then
  stand-for dup newest unit-cinfos held+ homed ;
\ A name used through a literal counts only when the other process said what it meant (as
\ closure.fs's known+: a file without a Nat may have a number); so does the Eq that a
\ constant of the quotient rests on.
: literal+ ( a c-addr u -- a' )
  dotted dup row if array-push else dec then ;
\ (staged-kind gives a block's own line the quotient's kind.)
: quot-staged? ( -- flag ) 0 staged-kind kind-quot = 0 staged-block? 0= and ;
: names-used ( -- a )
  mk-empty-array [: ( a name -- a' ) counted array-push ;] staged-uses
  staged-nat? if s" Nat" literal+ then
  staged-text? if s" Char.ofNat" literal+ s" String.ofList" literal+ then
  quot-staged? if s" Eq" literal+ then ;
: read-unit+ ( -- )
  uc uc-units slab-claim-one ?room
  names-used over read-names !  staged-lines swap read-records ! ;
\ (The stage refuses lines that declare nothing, so a unit has a constant.)
: unit-filled ( k -- )
  staged-new dup unit-staged dup ok? 0= if unread-unit drop exit then drop
  handed@ dup handed-mutual @ unit-new  handed-uses @ counted newest unit-uses !
  true newest unit-wanted !
  staged# 0 ?do i stands-in loop  read-unit+ ;

\ ---- One constant a name in the finished file.
: handed-of ( cinfo -- handed ) number-of handed@ ;
: two-final ( name -- )
  s" the finished file has two declarations of one name, '" msg-new swap msg-name+
  s" '" msg+ invalid ;
: final+ ( k name -- )
  dup uc uc-final number-in 0< if uc uc-final number-put! else nip two-final then ;
: finals+ ( k -- )
  dup handed@ handed-final @ 0= if drop exit then
  dup unit@ unit-cinfos @
  [: ( k cinfo -- k ) over swap info-name final+ ;] array-each drop ;
\ Two units side by side in the stage: each constant of the first is near-equal to one of
\ its name in the second.
: same-beside? ( d own# -- flag ) {: d own# :}
  staged# own# ?do i staged-block? 0= if d i staged-same-name? if
    d i staged-how cmp-proof < unloop exit then then loop false ;
: equal-units? ( k1 k2 -- flag )
  staged-new  swap unit-staged ok? 0= if drop false exit then
  staged# swap unit-staged ok? 0= if drop false exit then {: own# :}
  own# 0 ?do i staged-block? 0= if
    i own# same-beside? 0= if false unloop exit then then loop true ;
: final-of ( k -- k2 | -1 )
  unit@ unit-cinfos @ 0 array-uget-borrowed info-name uc uc-final number-in ;
: claim-is ( k state -- ) swap handed@ handed-state ! ;
\ A unit that is not final but claims to stand for a constant of the finished file.
: stand-in-asked ( k -- )
  dup final-of dup 0< if drop state-dropped claim-is exit then
  over swap equal-units? if drop else state-changed claim-is then ;
\ What a unit claims to be in the finished file, asked: a final one can only be the same.
: claim-asked ( k -- )
  dup handed@ dup handed-state @ state-same = swap handed-final @ {: k same? final? :}
  same? if final? 0= if k stand-in-asked then
  else final? if k state-changed claim-is then then ;
: units-filled ( -- )
  /read-unit uc uc-units slab-open ?room  units-new
  handed# 0 ?do cl-ok? if i unit-filled then loop  cl-ok? 0= if exit then
  handed# 0 ?do i finals+ loop
  handed# 0 ?do i claim-asked loop ;

\ ---- The source (recheck.fs).
\ Every module any import reaches is read before the units, so none is left out.
: handed-units ( -- outcome )
  mp-closure  true rv rv-rest !
  ['] file-of ['] 2drop ['] clash! mp-view-again  uc uc-modules @ execute
  cl-ok? if mp-index then  cl-ok? if homes-made rows-made units-filled then  cl-outcome ;
\ A name that no unit uses, but a constant they use does: a `module` file sees its
\ module's exported part of it, which must be the real one (ADR 0024 R6). Asked of
\ every module read, also of one that the file imports only privately, through another.
: shown-of ( name number -- cinfo | 0 )   \ (in a view they agree: module-view.fs)
  mp-many? if swap real-in nip else mp-main shown-in then ;
: exported-row ( name -- row )
  {: n :}  n mp-home {: m :}
  uc uc-exported @ 0= m 0< or if 0 box exit then
  n m shown-of ?dup if m swap import-row else 0 box then ;
: shown-row ( name -- row )
  dup uc uc-shown nmap@ if nip exit then
  dup exported-row tuck swap uc uc-shown nmap! ;
: seen-row ( name -- row ) dup row dup import-row? if nip else drop shown-row then ;
: handed-seen ( name -- cinfo | 0 )
  seen-row dup import-row? if 1 ctor-get else drop 0 then ;
: handed-home ( name -- number | -1 )
  seen-row dup import-row? if 0 ctor-get unbox else drop -1 then ;
\ An import that the finished file has otherwise is refused as an import, in the words of
\ `elab FILE` (handed-real). (What was wrong with it in a file with the header when a
\ declaration named it comes first: another object, or no import then.)
: refused-first? ( row -- flag )
  dup meant-foreign box = swap meant-smuggled box = or  uc uc-exported @ and ;
: refused-later? ( name row -- flag )
  refused-first? 0= swap handed-replaced 0<> and ;
: handed-mine? ( name -- flag )
  dup own-unit ?dup if own-passed exit then
  dup row 2dup refused-later? over import-row? or if 2drop false exit then case
    meant-smuggled box of smuggled endof  meant-foreign box of foreign-meant endof
    meant-unmatched box of foreign-meant endof  swap changed-meant endcase true ;
: home-name ( name -- mod ) mp-home dup 0< if drop 0 box else mp-name@ then ;
: replaced-text ( name state -- s ) case
    state-dropped of dropped-text endof  state-foreign of foreign-text endof
    drop changed-text 0 endcase ;
: replaced-refused ( name state -- 0 )
  dup state-apart = if drop dup home-name parts-differ exit then
  replaced-text outcome-unsupported cl-refuse 0 ;
: handed-real ( name -- cinfo | 0 )
  dup handed-replaced ?dup if replaced-refused else real then ;
: handed-needs ( -- ) rv rv-now @ read-unit read-names @ ks-need-names ;
: lean-staged ( cinfo -- outcome )
  mk-empty-array swap counted array-push dup staged-cinfos swap dec ;
\ An import of the same name: an equal theorem is one constant with it.
: theorem-beside? ( cinfo lean -- flag ) {: c lean :}
  staged-new  c number-of unit-staged ok? 0= if false exit then  staged# {: own# :}
  lean lean-staged ok? 0= if false exit then
  own# 0 ?do i staged-block? 0= if i own# staged-same-name? if
    i own# staged-theorem? unloop exit then then loop false ;
: handed-twin ( cinfo -- u )
  dup info-name mp-find 0= if drop 0 exit then
  2dup theorems? if theorem-beside? else 2drop false then
  if twin-stands else twin-other then ;
: now-lines ( -- outcome ) rv rv-now @ handed@ ['] step-line handed-lines ;
: handed-run ( -- outcome )
  now unit-cinfos @ default-fuel now unit-mutual @
  ['] now-lines rv rv-now @ read-unit read-records @ ks-run-lines ;
\ ---- A session made before, for many files, that this check goes on in.
: over-library? ( -- flag ) mp-many? kss-open? and ;
\ ---- The rows of proofs checked before: not for a file whose imports have two constants
\ of one name, or that gives a name of a module's constant to one of its own, or whose
\ code changed what an import is; nor when it uses a theorem of two proofs of which one is
\ not accepted: the kernel asked in full could take that one (kept-doubles.fs).
: twin-any? ( -- flag )
  units# [: ( k -- flag ) unit@ unit-twin @ 0<> ;] any? ;
: clash-any? ( -- flag ) rv rv-clashes memo-count 0<> ;
: rows-unfit ( -- c-addr u )   \ why, or an empty text
  clash-any? if s" its imports have two constants of one name" exit then
  twin-any? if s" it declares a name that a module it reaches has too" exit then
  handed-replaced? handed-unowned array-size 0<> or if
    s" its code changed constants without the kernel" exit then  s" " ;
: ?rows-fit ( -- )
  kept-on? 0= if exit then  rows-unfit dup if kept-off else 2drop then ;
\ (Before the session for the units, since this can need some of its own.)
\ (An unsafe or partial import may be named here: this asks what is reached, and each unit
\ is checked in its own mode later.)
: names-needed ( -- )
  true cl-asking!  units# 0 ?do i read-unit read-names @ cl-names loop ;
: ?doubles ( -- )
  kept-on? 0= if exit then
  ['] names-needed doubles-settled 0= if
    s" a theorem that it uses has two proofs, and one was not accepted" kept-off then
  mp-closure over-source ;

\ Slot d was made from what this file's imports have for its name. (That it is the slot
\ noted for the name is asked besides: one name has one slot here, so it is always so.)
: still-kept? ( cinfo|0 d -- flag )
  ks-stated? 0= if drop true exit then  dup if kept-proof? then ;
: one-with-real? ( cinfo d n -- flag )   \ cinfo, slot d's, is what the file has
  ['] handed-real cl-quietly {: c d real :}
  c real one-declared?  real d still-kept? and ;
: slot-real? ( d -- flag )
  dup slot-lean-name {: d n :}
  n ks-step-before if d step-of = swap d n one-with-real? and else false then  n dec ;
: base-other ( -- outcome )
  s" the file's imports have another Eq or quotient than this run's library" msg-new
  outcome-unsupported tuck cl-refuse ;
\ What the units need is asked for twice: first which steps they take, and then, over
\ the set of these, the rest is checked.
: steps-taken ( -- outcome )
  false ['] take? ks-closure  library-needs  taken-listed  ks-set-ready
  true ['] take? ks-closure ;
: library-entered ( -- outcome )
  ks-go-on  0 ks-enter dup ok? 0= if exit then drop
  twins-found ?rows-fit  ['] slot-real? taking
  base-may? if steps-taken else base-other then ;
: session-entered ( -- outcome )
  0 ks-enter dup ok? if twins-found ?rows-fit then ;
: handed-opened ( -- outcome )
  ?doubles  ['] kept-proof? ks-stated!
  over-library? if library-entered else session-entered then ;
create handed-source   \ in /source's order
  ' handed-units , ' handed-real , ' handed-seen , ' handed-home ,
  ' handed-mine? , ' handed-needs , ' handed-twin , ' handed-run , ' handed-opened ,
  ' mp-main ,
\ How a slot's constant stands in the finished file. (An import's is another when the file
\ gives its name to a constant of its own: a unit's, or one that no slot holds.)
: unowned? ( name -- flag ) handed-unowned named-in? ;
: put-in? ( name -- flag ) dup unowned? swap handed-beside? 0= and ;
: unit-hides? ( name -- flag )
  uc uc-final number-in dup 0< if drop false else unit@ unit-twin @ twin-other = then ;
: import-hidden? ( d -- flag )
  slot-lean-name dup put-in? over unit-hides? or swap dec ;
: handed-slot-state ( d -- state )
  dup ks-library? if import-hidden? if state-changed else state-same then exit then
  ks-owner dup handed-of handed-state @ ?dup if nip exit then
  info-name misshown? if state-misshown else state-same then ;
\ A name that the file's process says the public part of its module misshows: none of the
\ file's own constants unless a final unit or handed-unowned has it.
: misshown-told! ( pair -- )
  dup hd swap tl unbox 0<>  over dup uc uc-final number-in 0< swap unowned? 0= and
  misshown! ;
lf-bridge set-current
: units-check ( xt exported? -- outcome )
  units-check-free  uc uc-exported !  uc uc-modules !
  0 0 handed-source recheck-over  rows-free staged-free ;
: units-final# ( -- n ) uc uc-final memo-count ;
: units-own? ( name -- flag ) uc uc-final number-in 0< 0= ;
: unit-final? ( cinfo -- flag ) handed-of handed-final @ ;
: units-settle ( -- )
  0 settle-begun  handed-misshown ['] misshown-told! array-each
  ['] handed-slot-state settle-by ;
bridge-close
base !
