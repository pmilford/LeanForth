\ Whether the constants a file made are those Lean stored for its module (--compare of
\ docs/user/ELAB.md): the constants of the file's final environment beside those of a
\ module file, its private part where it has one, by name. Untrusted, and no verdict: it
\ says that two sets of constants are equal, never that one is right. What a later module
\ that imports the file would find is then what LeanForth made.
\
\ Two constants of one name are equal when they are of one kind, both unsafe, both partial
\ or neither, have the same universe parameters, and types and values equal by Lean's ==
\ (expr-eqv: binder names and binder kinds are not compared). Two theorems whose proofs
\ alone differ are counted apart. A definition's reducibility hints, the "all" lists, the
\ numbers of an inductive type and a recursor's rules are not compared; an inductive
\ type's constructors and recursors are constants of their own. An expression with a free
\ variable or a Syntax in its metadata is never found equal.
\
\ Words (lf-bridge):
\   compare-with ( cinfos mod s -- flag )  the Lean Array cinfos (borrowed) beside the
\       module whose main part is the file s (a new String, consumed); mod, a name for the
\       messages; true: compared. False: compare-why ( -- s ) says why the file could not
\       be read (borrowed)
\   compare-data ( cinfos md -- flag )  the same beside a module's data
\   Results: how a constant compares is cmp-equal, cmp-proof (one statement, another
\   proof), cmp-different, cmp-here (Lean has none of the name) or cmp-lean (the file has
\   none), 0 .. #cmp-1; apart for unsafe and partial constants (loose? true):
\   compared ( how loose? -- n names )  how many, and the first names-most of their names
\       (a Lean Array, borrowed)
\   compared-same? ( -- flag )  every one, the unsafe and partial too, is cmp-equal
\   compare-free ( -- )
\
\ State: one context record, cp; the module's regions are module-parts.fs's, and stay
\ until mp-free, before which compare-free must let go of what lies in them. One
\ comparison at a time in a context. A refusal is bridge/closure.fs's;
\ a session (or cl-start) must have begun a closure before compare-with follows one.

base @ decimal
require ../lib/find.fs
require ./module-parts.fs

bridge-open
lf-bridge set-current
0 constant cmp-equal   1 constant cmp-proof   2 constant cmp-different
3 constant cmp-here   4 constant cmp-lean   5 constant #cmp
5 constant names-most
lf-bridge-private set-current
begin-structure /tally    \ of one way to compare
  field: tally-n  field: tally-names   \ read together by compared
end-structure
begin-structure /cp
  #cmp 2* /tally * +field cp-tallies
  /memo +field cp-own       \ the file's constants, by name
  /memo +field cp-lean      \ the module file's
end-structure
/cp context-record: cp
lf-bridge set-current
: compare-free ( -- )
  #cmp 2* 0 ?do i /tally * cp cp-tallies + tally-names held-go loop
  cp cp-own nmap-free  cp cp-lean nmap-free  cp /cp erase ;
' compare-free context-teardown
: compare-why ( -- s ) cl-reason ;
lf-bridge-private set-current
: tally ( how loose? -- a-addr ) if #cmp + then /tally * cp cp-tallies + ;
: tallies-new ( -- )
  compare-free #cmp 2* 0 ?do mk-empty-array i /tally * cp cp-tallies + tally-names ! loop
  1 1 cp cp-own memo-init ?room  1 1 cp cp-lean memo-init ?room ;
: tally+ ( cinfo how -- )
  over left-out? tally {: c t :}
  1 t tally-n +!  t tally-n @ names-most > if exit then
  c info-name counted t tally-names held+ ;

\ ---- Two constants of one name.
: class ( cinfo -- u ) dup cinfo-unsafe? 2 and swap cinfo-partial? 1 and or ;
: alike? ( c1 c2 -- flag )   \ of one kind and class, the same statement
  2dup ['] cinfo-kind 2each <> if 2drop false exit then
  2dup ['] class 2each <> if 2drop false exit then ['] cinfo-val 2each same-type? ;
: value-of ( cinfo -- e | 0 ) dup cinfo-val swap cinfo-kind val-value ;
: same-value? ( c1 c2 -- flag )   \ of one kind
  ['] value-of 2each dup if same-expr? else 2drop true then ;
: how ( c1 c2 -- how )
  2dup alike? 0= if 2drop cmp-different exit then
  2dup same-value? if 2drop cmp-equal exit then
  theorems? if cmp-proof else cmp-different then ;
\ (One of the two unsafe or partial, the other not: counted with those that are neither.)
: pair+ ( own lean -- ) 2dup how >r  dup left-out? if drop else nip then r> tally+ ;
: own-one ( cinfo -- )
  dup info-name cp cp-lean nmap@ if pair+ else cmp-here tally+ then ;
: lean-one ( cinfo -- )
  dup info-name cp cp-own nmap@ if 2drop else cmp-lean tally+ then ;

\ ---- The two sets.
: by-name! ( cinfo memo -- ) >r dup counted swap info-name r> nmap! ;
: own-known ( cinfo -- ) cp cp-own by-name! ;
: lean-known ( cinfo -- )
  dup cinfo-shaped? if dup info-name name-shaped? else false then
  if cp cp-lean by-name! else drop s" constant" bad-shape then ;
: readable? ( md -- flag )
  dup data? if md-constants ['] lean-known ok-each cl-ok?
  else drop s" module data" bad-shape false then ;
lf-bridge set-current
: compare-data ( cinfos md -- flag )
  {: own md :} tallies-new  md readable? 0= if false exit then
  own ['] own-known array-each
  own ['] own-one array-each  md md-constants ['] lean-one array-each  true ;
: compare-with ( cinfos mod s -- flag )
  cl-again  mp-file dup if compare-data else nip then ;
: compared ( how loose? -- n names ) tally cell-pair@ ;
: compared-same? ( -- flag )
  true #cmp 1 ?do i false compared drop 0= and  i true compared drop 0= and loop ;
bridge-close
base !
