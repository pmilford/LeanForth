\ Whether the constants a file made are those Lean stored for its module (--compare of
\ docs/user/ELAB.md): the constants of the file's final environment beside those of a
\ module file, its private part where it has one, by name. Untrusted, and no verdict: it
\ says that two sets of constants are equal, never that one is right. Constants only: a
\ module file also stores the list of its imports and the entries of environment
\ extensions (instances, simp lemmas, notations, attributes), which a later module reads
\ too and which are not compared.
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
\   compare-with ( cinfos imports mod s -- flag )  the Lean Array cinfos (borrowed) of a
\       file with these imports (a Lean Array of Import, borrowed, as Lean reads them from
\       the header) beside the module whose main part is the file s (a new String,
\       consumed); mod, a name for the messages; true: compared. False: compare-why
\       ( -- s ) says why the file could not be read, or that its other parts do not agree
\       with the private one (borrowed)
\   compare-data ( cinfos imports md -- flag )  the same beside a module's data
\   compared-imports ( leans? -- texts )  the imports that only the file has, or only the
\       module: an Array of Strings, written as Lean shows an Import (borrowed). The order
\       is no difference; `public`, `meta`, `all` are, and Init, which a `prelude` lacks
\   imports-same? ( -- flag )  there are none
\   imports-relisted? ( -- flag )  there are none, but the lists are not one: another
\       order, or an import listed twice
\   Results: how a constant compares is cmp-equal, cmp-near (equal but for binders or
\   hints), cmp-proof (one statement, another proof), cmp-different, cmp-here (Lean has
\   none of the name), cmp-lean (the file has none), cmp-renumbered (equal but for the
\   numbers in names that Lean made up, level.fs's like-name?) or cmp-noted (a theorem
\   whose proof is equal but for the noted places of recursive calls, eq.fs's
\   expr-noted, and such numbers) or cmp-quoted (equal but for such numbers, some of them
\   in a name that Lean's helper of a sign holds as data, quoted.fs) or
\   cmp-placed (equal but for the place of a panic, placed.fs, and such numbers in the
\   names of bound variables, and in a proof the noted places), 0 .. #cmp-1; these two
\   only when the file and the module import Init; or cmp-renamed, of paired.fs, which a
\   caller asks for (Lean's, but for the number in its own made-up name); apart for
\   unsafe and partial constants
\   (loose? true):
\   compared ( how loose? -- n names )  how many, and the first names-most of their names
\       (a Lean Array, borrowed)
\   compared# ( how -- n )  all that compare so, the unsafe and partial too
\   compared-same? ( -- flag )  every one, the unsafe and partial too, is cmp-equal, and
\       the imports are the same: over others a name can mean another thing
\   compared-alike? ( -- flag )  so, but each is cmp-equal, cmp-renumbered, cmp-noted,
\       cmp-quoted, cmp-placed or cmp-renamed, and what `initialize` leaves is the same: a
\       LeanForth text has all of Lean's (owner, 2026-12-29 and 2026-12-31)
\   compared-inits ( -- how )  what @[init] and `initialize` leave: inits-one, inits-other
\       or inits-unread, where one of the two lists could not be had. paired.fs asks it,
\       of a text; else it is inits-one
\   compare-free ( -- )
\ and what a part of a module says of a constant beside the constant itself (ADR 0024's R6
\ and R9; on the trust boundary):
\   hidden-as? ( shown real -- flag )  shown is the axiom in place of a hidden proof or
\       body real: of equal type and universe parameters, and unsafe just when real is
\       unsafe or partial
\   shown-as? ( shown real|0 -- flag )  that, or one constant with it; false for 0
\   agrees? ( seen real -- flag )  what a file saw of a constant can stand for real: that
\       object, the axiom that hides it, or a theorem of the same statement
\   unlike-each ( x md find xt -- x )  on each constant of a part's data md that is not
\       shown-as? what find ( x name -- x real|0 ) gives for its name: xt ( x name
\       real|0 -- x ); md of another shape is refused (closure.fs's cl-ok? tells)
\   unlike-refused ( mod name real|0 -- mod )  such an xt: the module mod is malformed
\   tier-name ( id tier -- name )  a name of a tier (core/compact-names.fs) as a new Lean
\       Name, for the messages of a session (session.fs) and of a stage (staged.fs)
\   module-agrees ( number -- )  the public and the server part of a module of the index
\       (module-parts.fs), as they were read here, import what its private part does and
\       show each constant as what that has; else the module is malformed
\
\ State: one context record, cp; the module's regions are module-parts.fs's, and stay
\ until mp-free, before which compare-free must let go of what lies in them. One
\ comparison at a time in a context. A refusal is bridge/closure.fs's;
\ a session (or cl-start) must have begun a closure before compare-with follows one.

base @ decimal
require ../core/compact-names.fs
require ../lib/find.fs
require ./module-parts.fs
require ./quoted.fs
require ./placed.fs
require ./renamed.fs
require ./inits.fs

bridge-open
lf-bridge set-current
\ (The order counts: every class from cmp-renumbered on is Lean's for a LeanForth text, by
\ compared-alike?. One that is not has to stand before it.)
0 constant cmp-equal   1 constant cmp-near   2 constant cmp-proof
3 constant cmp-different   4 constant cmp-here   5 constant cmp-lean
6 constant cmp-renumbered   7 constant cmp-noted   8 constant cmp-quoted
9 constant cmp-placed   10 constant cmp-renamed   11 constant #cmp
5 constant names-most
0 constant inits-one   1 constant inits-other   2 constant inits-unread
lf-bridge-private set-current
begin-structure /tally    \ of one way to compare
  field: tally-n  field: tally-names   \ read together by compared
end-structure
begin-structure /cp
  #cmp 2* /tally * +field cp-tallies
  /memo +field cp-own       \ the file's constants, by name
  /memo +field cp-lean      \ the module file's
  field: cp-find  field: cp-told   \ unlike-each's hooks
  field: cp-same            \ how two expressions compare: expr-equal or expr-eqv
  field: cp-names           \ how two names of constants compare, or 0: name-eq
  2 cells +field cp-alone   \ those only the file has, and only the module: two Arrays of
                            \ lone-new's (paired.fs asks)
  field: cp-inits           \ what the module's constants of `init` are filled by
  field: cp-inits-how       \ compared-inits
  field: cp-init            \ true: file and module import Init (leans-own?)
  2 cells +field cp-imports \ compared-imports's two Arrays
  field: cp-relisted        \ true: the two lists are not one, import by import
  field: cp-unit            \ units-compare.fs's: the unit that is compared, how many
  field: cp-own#            \ constants the stage has of it, and whether its lines were
  field: cp-read            \ read beside Lean's
end-structure
/cp context-record: cp
: nth-tally ( n -- a-addr ) /tally * cp cp-tallies + ;
: tallied-each ( xt -- )   \ xt ( a-addr -- ) on each tally's names
  #cmp 2* 0 ?do i nth-tally tally-names over execute loop drop ;
: tallied-free ( -- )
  ['] held-go tallied-each  cp cp-imports 2 cells bounds held-all-go
  cp cp-alone 2 cells bounds held-all-go  cp cp-inits held-go ;
lf-bridge set-current
: compare-free ( -- )
  tallied-free  renaming-free  cp cp-own nmap-free  cp cp-lean nmap-free  cp /cp erase ;
' compare-free context-teardown
: compare-why ( -- s ) cl-reason ;
lf-bridge-private set-current
: tally ( how loose? -- a-addr ) if #cmp + then nth-tally ;
: tallied-new ( -- )
  [: mk-empty-array swap ! ;] tallied-each  cp cp-imports 2 cells bounds held-all-new
  cp cp-alone 2 cells bounds held-all-new ;
: tallies-new ( -- )
  compare-free tallied-new renaming-new
  1 1 cp cp-own memo-init ?room  1 1 cp cp-lean memo-init ?room ;
: tally-name+ ( name loose? how -- )
  swap tally {: name t :}
  1 t tally-n +!  t tally-n @ names-most > if exit then
  name counted t tally-names held+ ;
: tally-emptied ( how loose? -- )
  tally dup tally-names held-go  mk-empty-array over tally-names !  0 swap tally-n ! ;
: tally+ ( cinfo how -- )
  {: cinfo how :}  cinfo info-name  cinfo left-out?  how tally-name+ ;

\ ---- Two constants of one name.
: same-e? ( e1 e2 -- flag ) cp cp-same @ same-by? ;
: exactly? ( -- flag ) cp cp-same @ ['] expr-eqv <> ;
: same-nat? ( x1 x2 -- flag )
  2dup ['] nat-shaped? 2each and if nat-eq 0<> else 2drop false then ;
: names-by ( -- xt ) cp cp-names @ ?dup 0= if ['] name-eq then ;
: equal-name? ( x1 x2 -- flag )
  2dup ['] name-shaped? 2each and if names-by execute 0<> else 2drop false then ;
: equal-names? ( list1 list2 -- flag )
  2dup ['] names? 2each and if names-by lists= else 2drop false then ;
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
  ' same-e? , ' same-hints? , ' equal-names? , 0 , 0 , 0 ,              \ definition
  ' same-e? , ' equal-names? , 0 , 0 , 0 , 0 ,                          \ theorem
  ' same-e? , ' equal-names? , 0 , 0 , 0 , 0 ,                          \ opaque
  0 , 0 , 0 , 0 , 0 , 0 ,                                               \ quotient
  ' same-nat? , ' same-nat? , ' equal-names? , ' equal-names? , ' same-nat? , 0 , \ type
  ' equal-name? , ' same-nat? , ' same-nat? , ' same-nat? , 0 , 0 ,      \ constructor
  ' equal-names? , ' same-nat? , ' same-nat? , ' same-nat? , ' same-nat? ,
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
\ Two objects of one declaration: the same, or theorems equal in all, the proof too (Lean
\ makes `f.eq_1` in each module that needs it). Then the kernel's check of one is that of
\ the other, over the same slots: who asks must ask the same of all that it used.
: one-declared? ( cinfo real|0 -- flag )
  dup 0= if nip exit then  2dup = if 2drop true exit then
  2dup theorems? if one-constant? else 2drop false then ;
: axiom? ( cinfo -- flag ) cinfo-kind kind-axiom = ;
\ (The type is mostly one object, in two parts of a module: not walked then.)
: same-statement? ( shown real -- flag )
  ['] cinfo-val 2each 2dup ['] val-type 2each =
  if ['] val-params 2each name-lists= else same-type? then ;
: hidden-as? ( shown real -- flag )
  over axiom? 0= if 2drop false exit then
  2dup left-out? swap cinfo-unsafe? <> if 2drop false else same-statement? then ;
\ What the file saw of it is the real one: the same object, a hidden body, or of the same
\ type a theorem's twin.
: agrees? ( seen real -- flag )
  2dup = if 2drop true exit then  2dup hidden-as? if 2drop true exit then
  2dup theorems? if ['] cinfo-val 2each same-type? else 2drop false then ;
: shown-as? ( shown real|0 -- flag )
  dup 0= if nip exit then
  2dup one-constant? if 2drop true else hidden-as? then ;
: unlike-one ( x cinfo name k -- x )
  drop {: c n :}  c n well-named? 0= if exit then
  n cp cp-find @ execute  c over shown-as? if drop else n swap cp cp-told @ execute then ;
: unlike-each ( x md find xt -- x ) cp cp-told ! cp cp-find ! ['] unlike-one md-each ;
: unlike-refused ( mod name real|0 -- mod )
  if over parts-differ else over part-lacks then drop ;
\ What the outer parts of a module (their data as read here) say, beside its private part.
: real-in ( number name -- number cinfo | number 0 ) over mp-find-in 0= if 0 then ;
: unlike-in ( number name real|0 -- number )
  {: n real :} dup mp-name@ n real unlike-refused drop ;
: other-imports ( number -- )
  s" the parts of the module " msg-new swap in-module
  s"  import different modules" msg+ malformed-parts drop ;
: outer-agrees ( number outer -- number )
  over md@ over ['] md-imports 2each <> if drop dup other-imports exit then
  ['] real-in ['] unlike-in unlike-each ;
lf-bridge set-current
: module-agrees ( number -- ) dup md@ ['] outer-agrees outer-each drop ;
lf-bridge-private set-current
: other-proof? ( c1 c2 -- flag )   \ asked of two whose proofs differ
  ['] expr-equal cp cp-same !
  2dup same-theorem? if ['] cinfo-val 2each heads-same? else 2drop false then ;
\ (Its statement holds no such place; the proof of f.eq_def by termination_by does.)
: theorems-as? ( c1 c2 statement-xt proof-xt -- flag )
  {: st pr :}  2dup theorems? 0= if 2drop false exit then  st cp cp-same !
  2dup ['] cinfo-val 2each heads-same? if pr same? else 2drop false then ;
: but-notes? ( c1 c2 -- flag ) ['] expr-renumbered ['] expr-noted theorems-as? ;
: sign-helper? ( cinfo -- flag )   \ what quoted.fs is for: a definition, a Lean.Macro
  dup cinfo-kind kind-defn <> if drop false exit then
  dup info-name sign-name? swap cinfo-val val-type s" Lean.Macro" const-of? and ;
\ The two classes that go by names of Lean's own functions and types hold only where those
\ are Lean's: a file that imports Init cannot declare them again, nor see others of the
\ name; one that does not (a `prelude`) can. So both must, the file and the module.
: init-import? ( import -- flag )
  import-of dup if s" Init" name-is? then ;
: imports-init? ( imports -- flag ) ['] init-import? array-first 0<> ;
: leans-own? ( -- flag ) cp cp-init @ ;
: but-quoted? ( c1 c2 -- flag )
  leans-own? 0= if 2drop false exit then
  2dup ['] sign-helper? 2each and if ['] expr-quoted same? else 2drop false then ;
: but-places? ( c1 c2 -- flag )
  leans-own? 0= if 2drop false exit then
  2dup ['] expr-placed same? if 2drop true exit then
  ['] expr-placed ['] expr-placed-noted theorems-as? ;
: made-up-how ( c1 c2 -- how | 0 )   \ but for what Lean's elaborator counts or notes
  2dup ['] expr-renumbered same? if 2drop cmp-renumbered exit then
  2dup but-notes? if 2drop cmp-noted exit then
  2dup but-places? if 2drop cmp-placed exit then
  but-quoted? cmp-quoted and ;
: unequal-how ( c1 c2 -- how )
  2dup made-up-how ?dup if nip nip exit then
  2dup ['] expr-eqv same? if 2drop cmp-near exit then
  other-proof? if cmp-proof else cmp-different then ;
: how ( c1 c2 -- how )
  2dup ['] expr-equal same? if 2drop cmp-equal else unequal-how then ;
\ (One of the two unsafe or partial, the other not: counted with those that are neither.)
: pair+ ( own lean -- ) 2dup how >r  dup left-out? if drop else nip then r> tally+ ;
\ (A number in a name that both have goes with itself: with no other, in a renaming.)
: number-kept ( name -- ) command-number ?dup if dup goes+ drop then ;
\ A constant that only one of the two has: its name, whether it is unsafe or partial, and
\ what it is: a ConstantInfo, or boxed, where the constant stands among the lines that
\ another process handed over (units-compare.fs), 0 for one that is compared with none.
: lone-new ( x name loose? -- lone ) box 0 3 0 ctor-n ;
: lone-what ( lone -- x ) 0 ctor-get ;
: lone-name ( lone -- name ) 1 ctor-get ;
: lone-loose? ( lone -- flag ) 2 ctor-get unbox 0<> ;
: lone-told ( lone -- name loose? ) dup lone-name swap lone-loose? ;
: lone-tally ( lone how -- ) swap lone-told rot tally-name+ ;
: lone+ ( lone leans? -- )   \ taken
  2dup cp cp-alone swap 1 and cells + held+
  if cmp-lean else cmp-here then lone-tally ;
: cinfo-lone ( cinfo -- lone )
  counted dup info-name counted over left-out? lone-new ;
: cinfo-lone+ ( cinfo leans? -- ) swap cinfo-lone swap lone+ ;
: own-one ( cinfo -- )
  dup info-name cp cp-lean nmap@
  if over info-name number-kept pair+ else false cinfo-lone+ then ;
: lean-one ( cinfo -- )
  dup info-name cp cp-own nmap@ if 2drop else true cinfo-lone+ then ;

\ ---- The two sets.
: by-name! ( cinfo memo -- ) >r dup counted swap info-name r> nmap! ;
: own-known ( cinfo -- ) cp cp-own by-name! ;
: named-twice ( name -- )
  s" the module file has two constants '" msg-new swap msg-name+ s" '" msg+ invalid ;
: lean-known ( cinfo name k -- )
  drop 2dup well-named? 0= if 2drop exit then
  dup cp cp-lean nmap@ if drop named-twice drop else drop cp cp-lean by-name! then ;
\ The imports. (The file's are Lean's own reading of the header, the module's any object.)
: import-marks ( import -- u ) 0 3 0 do 2* over i import-mark? - loop nip ;
: shaped-import? ( x -- flag ) dup import-of 0<> swap 0 1 3 shaped? and ;
: imports-shaped? ( x -- flag )
  dup array-shaped? if ['] shaped-import? array-every? else drop false then ;
: marks-alike? ( import1 import2 -- flag ) ['] import-marks 2each = ;
: same-import? ( import1 import2 -- flag )
  2dup marks-alike? if ['] import-of 2each name= else 2drop false then ;
: import-spelled ( import -- s ) {: im :}  s" " msg-new
  im 1 import-mark? if s" public " msg+ then
  im 2 import-mark? if s" meta " msg+ then
  s" import " msg+  im 0 import-mark? if s" all " msg+ then  im import-of msg-name+ ;
: import-in? ( import imports -- flag )
  [: over same-import? ;] array-first nip 0<> ;
: beyond+ ( imports texts import -- imports texts' )
  {: im :}  over im swap import-in? 0= if im import-spelled array-push then ;
: imports-beyond ( imports1 imports2 -- texts )   \ those of 1 that 2 lacks
  swap mk-empty-array swap ['] beyond+ array-each nip ;
: in-one-order? ( imports1 imports2 -- flag ) ['] same-import? arrays-alike? ;
: imports-taken ( imports leans -- )
  2dup ['] imports-init? 2each and cp cp-init !
  2dup in-one-order? dup 0= cp cp-relisted ! if 2drop exit then
  2dup imports-beyond cp cp-imports held!  swap imports-beyond cp cp-imports cell+ held! ;
\ What the module file has: its constants by name, its imports beside the file's.
: module-taken? ( imports md -- flag )
  dup ['] lean-known md-each  cl-ok? 0= if 2drop false exit then
  dup init-entries cp cp-inits held!
  md-imports dup imports-shaped? if imports-taken true exit then
  2drop s" malformed imports of the module file" msg-new invalid false ;
: lean-of ( x name -- x cinfo | x 0 ) cp cp-lean nmap-of ;
: outer-like ( mod outer -- mod ) ['] lean-of ['] unlike-refused unlike-each ;
\ The module file is Lean's of one build: its other parts agree with the private one.
: outers-like? ( mod md -- flag ) ['] outer-like outer-each drop cl-ok? ;
lf-bridge set-current
: compare-data ( cinfos imports md -- flag )
  {: own imports md :} tallies-new  imports md module-taken? 0= if false exit then
  own ['] own-known array-each
  own ['] own-one array-each  md md-constants ['] lean-one array-each  true ;
: compare-with ( cinfos imports mod s -- flag )
  cl-again  over swap mp-file {: mod md :}  md 0= if 2drop false exit then
  md compare-data  mod md outers-like? and ;
: compared ( how loose? -- n names ) tally cell-pair@ ;
: compared# ( how -- n ) dup false compared drop swap true compared drop + ;
: none-below? ( how -- flag ) 0 swap 1 ?do i compared# + loop 0= ;   \ but cmp-equal
: compared-imports ( leans? -- texts ) 1 and cells cp cp-imports + @ ;
: imports-same? ( -- flag )
  false compared-imports array-size true compared-imports array-size or 0= ;
: imports-relisted? ( -- flag ) imports-same? cp cp-relisted @ and ;
: compared-same? ( -- flag ) #cmp none-below? imports-same? and ;
\ The kinds that the class of renamed constants takes: no type or what comes with one.
: renamable-kind? ( kind -- flag ) kind-opaque 1+ u< ;
: compared-inits ( -- how ) cp cp-inits-how @ ;
: compared-alike? ( -- flag )   \ (the classes from cmp-renumbered on count as Lean's)
  imports-same? cmp-renumbered none-below? and  compared-inits inits-one = and ;

\ ---- A name of a tier as Lean's.
lf-bridge-private set-current
: text-part ( id tier prefix -- name )
  {: id tier prefix :}  prefix  id tier name-tag@ tag-name-num =
  if id tier name-number@ cell-to-nat name-mk-num
  else id tier name-text@ mk-string name-mk-str then ;
lf-bridge set-current
: tier-name ( id tier -- name ) recursive
  over 0= if 2drop 0 box exit then
  2dup name-prefix@ over tier-name text-part ;
bridge-close
base !
