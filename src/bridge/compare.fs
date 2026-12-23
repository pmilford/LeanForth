\ Whether the constants a file made are those Lean stored for its module (--compare of
\ docs/user/ELAB.md): the constants of the file's final environment beside those of a
\ module file, its private part where it has one, by name. Untrusted, and no verdict: it
\ says that two sets of constants are equal, never that one is right. Constants only: a
\ module file also stores the entries of environment extensions (instances, simp lemmas,
\ notations, attributes), which a later module reads too and which are not compared.
\
\ Two constants of one name are equal when all that a ConstantInfo holds is: the kind,
\ universe parameters, type, value, "all" list, numbers, constructors, a recursor's rules
\ and every flag, expressions as Lean's Expr.equal has it, names and kinds of binders
\ compared, and a definition's reducibility hints. Two that differ in binders or hints
\ alone, the expressions equal by Lean's ==, are counted apart, and so are two theorems of
\ one statement whose proofs differ. A Syntax in an expression's metadata is compared by
\ Lean's ==, which leaves out where it stood in the source text. An expression with a free
\ variable or a metavariable, which no module file holds, is never found equal.
\
\ Words (lf-bridge):
\   compare-with ( cinfos mod s -- flag )  the Lean Array cinfos (borrowed) beside the
\       module whose main part is the file s (a new String, consumed); mod, a name for the
\       messages; true: compared. False: compare-why ( -- s ) says why the file could not
\       be read (borrowed)
\   compare-data ( cinfos md -- flag )  the same beside a module's data
\   Results: how a constant compares is cmp-equal, cmp-near (equal but for binders or
\   hints), cmp-proof (one statement, another proof), cmp-different, cmp-here (Lean has
\   none of the name) or cmp-lean (the file has none), 0 .. #cmp-1; apart for unsafe and
\   partial constants (loose? true):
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
0 constant cmp-equal   1 constant cmp-near   2 constant cmp-proof
3 constant cmp-different   4 constant cmp-here   5 constant cmp-lean   6 constant #cmp
5 constant names-most
lf-bridge-private set-current
begin-structure /tally    \ of one way to compare
  field: tally-n  field: tally-names   \ read together by compared
end-structure
begin-structure /cp
  #cmp 2* /tally * +field cp-tallies
  /memo +field cp-own       \ the file's constants, by name
  /memo +field cp-lean      \ the module file's
  field: cp-same            \ how two expressions compare: expr-equal or expr-eqv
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
: same-e? ( e1 e2 -- flag ) cp cp-same @ same-by? ;
: exactly? ( -- flag ) cp cp-same @ ['] expr-equal = ;
: same-nat? ( x1 x2 -- flag )
  2dup ['] nat-shaped? 2each and if nat-eq 0<> else 2drop false then ;
: equal-name? ( x1 x2 -- flag )
  2dup ['] name-shaped? 2each and if name-eq 0<> else 2drop false then ;
: hints= ( hints1 hints2 -- flag ) hints-code rot hints-code d= ;
: same-hints? ( hints1 hints2 -- flag )
  2dup ['] hints-shaped? 2each and 0= if 2drop false exit then
  exactly? if hints= else 2drop true then ;
: same-rule? ( rule1 rule2 -- flag )
  2dup ['] rule-shaped? 2each and 0= if 2drop false exit then
  2dup ['] rule-ctor 2each equal-name? 0= if 2drop false exit then
  2dup ['] rule-fields# 2each same-nat? 0= if 2drop false exit then
  ['] rule-rhs 2each same-e? ;
: same-rules? ( list1 list2 -- flag )
  2dup ['] list-shaped? 2each and if ['] same-rule? lists= else 2drop false then ;
\ How each kind's Val compares after its head, a field a column (0: it has no more).
6 constant #val-fields
create val-fields
  0 , 0 , 0 , 0 , 0 , 0 ,                                               \ axiom
  ' same-e? , ' same-hints? , ' name-lists= , 0 , 0 , 0 ,               \ definition
  ' same-e? , ' name-lists= , 0 , 0 , 0 , 0 ,                           \ theorem
  ' same-e? , ' name-lists= , 0 , 0 , 0 , 0 ,                           \ opaque
  0 , 0 , 0 , 0 , 0 , 0 ,                                               \ quotient
  ' same-nat? , ' same-nat? , ' name-lists= , ' name-lists= , ' same-nat? , 0 ,   \ type
  ' equal-name? , ' same-nat? , ' same-nat? , ' same-nat? , 0 , 0 ,      \ constructor
  ' name-lists= , ' same-nat? , ' same-nat? , ' same-nat? , ' same-nat? ,
    ' same-rules? ,                                                     \ recursor
: val-field ( kind i -- xt | 0 ) swap #val-fields * + cells val-fields + @ ;
: field-same? ( val1 val2 xt|0 i -- flag )
  1+ {: v w xt f :} xt 0= if true exit then v f ctor-get w f ctor-get xt execute ;
: fields-same? ( val1 val2 kind -- flag ) {: v w k :}
  #val-fields 0 do
    v w k i val-field i field-same? 0= if false unloop exit then
  loop true ;
: flags-same? ( val1 val2 kind -- flag ) {: v w k :}
  true k val-bytes 0 ?do v k i val-byte w k i val-byte = and loop ;
: heads-same? ( val1 val2 -- flag )   \ universe parameters and types
  2dup ['] val-params 2each name-lists= 0= if 2drop false exit then
  ['] val-type 2each same-e? ;
: vals-same? ( val1 val2 kind -- flag )
  3dup flags-same? 0= if 3drop false exit then
  >r 2dup heads-same? if r> fields-same? else r> 3drop false then ;
: same? ( c1 c2 xt -- flag )   \ expressions compared by xt
  cp cp-same !  2dup ['] cinfo-kind 2each <> if 2drop false exit then
  dup cinfo-kind >r ['] cinfo-val 2each r> vals-same? ;
\ One constant, whether in one object or two (binder names apart).
: one-constant? ( c1 c2 -- flag )
  2dup = if 2drop true exit then ['] expr-eqv same? ;
: other-proof? ( c1 c2 -- flag )   \ asked of two whose proofs differ
  ['] expr-equal cp cp-same !
  2dup same-theorem? if ['] cinfo-val 2each heads-same? else 2drop false then ;
: how ( c1 c2 -- how )
  2dup ['] expr-equal same? if 2drop cmp-equal exit then
  2dup ['] expr-eqv same? if 2drop cmp-near exit then
  other-proof? if cmp-proof else cmp-different then ;
\ (One of the two unsafe or partial, the other not: counted with those that are neither.)
: pair+ ( own lean -- ) 2dup how >r  dup left-out? if drop else nip then r> tally+ ;
: own-one ( cinfo -- )
  dup info-name cp cp-lean nmap@ if pair+ else cmp-here tally+ then ;
: lean-one ( cinfo -- )
  dup info-name cp cp-own nmap@ if 2drop else cmp-lean tally+ then ;

\ ---- The two sets.
: by-name! ( cinfo memo -- ) >r dup counted swap info-name r> nmap! ;
: own-known ( cinfo -- ) cp cp-own by-name! ;
: twice ( name -- )
  s" the module file has two constants '" msg-new swap msg-name+ s" '" msg+ invalid ;
: lean-known ( cinfo name k -- )
  drop 2dup well-named? 0= if 2drop exit then
  dup cp cp-lean nmap@ if drop twice drop else drop cp cp-lean by-name! then ;
: readable? ( md -- flag ) ['] lean-known md-each cl-ok? ;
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
