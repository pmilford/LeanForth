\ Whether what the kernel checked is what a finished file says (docs/development/
\ BRIDGE.md, "The constants of the finished file"). Lean code of a file can add a
\ constant, have a theorem checked over it, take the Environment back, add another
\ constant of the name and put the theorem there again without the kernel. The kernel
\ accepted that theorem, over a constant the finished file does not have; its text now
\ says something else. So a slot stands for a declaration of the finished file only
\ when every constant it rests on, all the way down, is what the final Environment has
\ under that name. On the trust boundary.
\
\ A slot's own constant is, in the final Environment, one of:
\   - the same: the very object, or an equal one (kind, parameters, type, value and flags,
\     but for the names of binders: compare.fs's one-constant?). The constants an equal
\     one names are asked about by their own slots;
\   - changed: another constant has the name;
\   - dropped: nothing has it;
\   - foreign: an import that the file has as it was checked, but not its module
\     (recheck.fs's module-holds?).
\ An imported constant is compared alike with the one its library slot was made of
\ (session.fs's ks-library-of): a name has one library slot, and the finished file can
\ have another object of it, when Lean code of the file made an environment. In a file
\ with a `module` header the imports' slots are the real constants behind what the file
\ sees, and recheck.fs compared those that it sees: they count as the same. One that the
\ file does not see is changed when the finished file gives its name to another constant
\ (an equal theorem is the same, as in recheck.fs).
\ What the finished file says to the modules that import it is the public part of its
\ module file, which Lean's writer (mkModuleData) takes from another map than the
\ kernel's: Lean code of the file can put another constant there under the name (ADR 0024
\ R9). A constant that the public part does not show as what it is (compare.fs's
\ shown-as?) is misshown.
\ A slot rests on a changed one when it or a slot it uses does, named in it or looked up
\ by the kernel on its own account (what a string literal is made of); a block's members,
\ and a mutual declaration's, count as one.
\
\ Words (lf-bridge):
\   settle ( kenv rule public|0 -- flag )  asks every slot of the open session about
\       the final Kernel.Environment kenv (borrowed); rule ( d -- state ) is what is asked
\       of an import's slot: imports-real after recheck.fs, whose state it then reads;
\       imports-whole in a file without the header; believed.fs has a third; public: the
\       ModuleData of its public part (borrowed), 0 for a file without one. False: it
\       cannot be read
\   settle-by ( xt -- )  the same after settle-begun, xt ( d -- state ) saying of each
\       slot with a constant how that one stands in the finished file: state-same,
\       state-changed, state-dropped, state-misshown or state-foreign
\   settle-begun ( kenv|0 -- )  nothing asked yet; misshown! ( name lacking? stray? -- )
\       then says of a name that the public part misshows it, that the finished file lacks
\       it altogether, that it is no constant of the file's own
\   public-judged ( kenv public|0 -- flag )  settle-begun, and misshown! of each name that
\       public misshows; false: it cannot be read
\   changed-under ( d -- d2 | -1 )  a slot whose constant changed, that d rests on or is
\   foreign-under ( d -- d2 | -1 )  the same for an import that its module holds otherwise
\   dropped-under ( d -- d2 | -1 )  the same for one that nothing has the name of
\   misshown-under ( d -- d2 | -1 )  the same for one that the public part misshows
\   misshown? ( name -- flag )  the public part misshows the constant of that name
\   misshown-each ( xt -- )  xt ( name lacking? -- ) on each misshown name
\   strays-each ( xt -- )  xt ( name -- ) on each misshown name that is no constant of the
\       file's own; stray-lacking? ( name -- flag ) of a misshown name: the finished file
\       lacks it altogether
\   slot-lean-name ( d -- name )  a slot's name, a new Lean Name
\   own-constants-each ( i*x xt kenv -- j*x )  xt ( i*x cinfo -- j*x ) on each constant
\       of a Kernel.Environment that is not an import's; own-constants? ( kenv -- flag )
\       false: it cannot tell them
\   settled-free ( -- )
\
\ Example (cli/elab.fs):
\   final-kenv ['] imports-whole 0 settle drop   d changed-under 0< if ... then
\
\ State: one context record, st; its answers hold until a slot is added.

base @ decimal
require ../lib/slab.fs
require ./session.fs
require ./compare.fs
require ./recheck.fs

bridge-open
lf-bridge-private set-current
lf-bridge set-current
0 constant state-same   1 constant state-changed   2 constant state-dropped
3 constant state-misshown   4 constant state-foreign   5 constant #states
lf-bridge-private set-current
begin-structure /st
  field: st-kenv            \ the final Kernel.Environment (borrowed, until settled-free)
  field: st-rule            \ what is asked of an import's slot, ( d -- state )
  field: st-xt              \ the xt of settle-by or misshown-each, while it runs
  #states 1- /slab * +field st-founds   \ for each state but state-same, by a step's
                            \ first slot: 1 + the slot found in that state, or 0
  /memo +field st-names     \ the misshown names, each with other-shown or lacking-shown
  field: st-strays          \ those that are no constant of the file's own, an Array
end-structure
/st context-record: st
: founds ( state -- slab ) 1- /slab * st st-founds + ;

\ ---- The file's own constants. Lean's are an SMap: map1 of the imports, map2 (a
\ PersistentHashMap, whose one field is its root) of the file; still in stage 1, all of
\ them are in map1, which nothing here can tell apart.
\ A node: an array of entries (tag 0), each a key and value (tag 0), a node (tag 1) or
\ empty (a scalar), or the keys and the values of one hash (tag 1).
defer node-each ( i*x xt node -- j*x xt )   \ xt ( i*x cinfo -- j*x )
: entry-given ( i*x xt cinfo -- j*x xt ) over >r swap execute r> ;
: entry-each ( i*x xt entry -- j*x xt )
  dup scalar? if drop exit then
  dup obj-tag if 0 ctor-get node-each else 1 ctor-get entry-given then ;
:noname ( i*x xt node -- j*x xt )
  dup obj-tag if 1 ctor-get ['] entry-given
  else 0 ctor-get ['] entry-each then array-each ;
is node-each
lf-bridge set-current
\ What the finished file says to an importer, by the names that it misshows: what each
\ stands for in st-names.
1 constant other-shown   2 constant lacking-shown
: settled-free ( -- )
  #states 1 ?do i founds slab-free loop  st st-names nmap-free  st st-strays held-go
  st /st erase ;
: own-constants? ( kenv -- flag ) 0 ctor-get 2 cells ctor-get-uint8 0= ;
: own-constants-each ( i*x xt kenv -- j*x ) 0 ctor-get 1 ctor-get node-each drop ;
' settled-free context-teardown

\ ---- A slot's name as a Lean Name.
lf-bridge-private set-current
: last-of ( name id -- name' )
  dup lf-name-tier name-tag@ 2 =
  if lf-name-tier name-number@ cell-to-nat name-mk-num
  else lf-name-tier-text mk-string name-mk-str then ;
: lean-name ( id -- name ) recursive
  dup 0= if drop 0 box exit then dup lf-name-tier-prefix lean-name swap last-of ;
lf-bridge set-current
: slot-lean-name ( d -- name ) lf-input-name lean-name ;
lf-bridge-private set-current

\ ---- One slot's constant.
: in-final ( name -- cinfo | 0 )   \ name consumed
  st st-kenv @ counted swap environment-find option-held ;
\ (By the slot's name, never by the one inside what the file has there: a map can hold
\ another import's constant under this name.)
: slot-constant ( d -- cinfo | 0 )
  dup ks-library? if slot-lean-name dup ks-library-of swap dec else ks-owner then ;
: same-in? ( d final -- flag )
  swap slot-constant ?dup if one-constant? else drop false then ;
\ The cell of slot d's step, and the slot found there; the first one found stays.
: step-cell ( d slab -- a-addr ) swap lf-env-first-of swap slab-at ;
: found-under ( d slab -- d2 | -1 ) step-cell @ 1- ;
: found! ( d2 d slab -- ) step-cell swap 1+ swap cell-first! ;
: passed-on ( d d2 slab -- ) {: d d2 slab :}
  d2 slab found-under dup 0< if drop else d slab found! then ;
\ An import whose object Lean code replaced before it was used, and left so: the file
\ agrees with itself, but whoever imports it gets the module's constant.
: foreign? ( d -- flag )
  dup ks-library? 0= if drop false exit then
  slot-lean-name {: n :}  n n ks-library-of module-holds? 0=  n dec ;
lf-bridge set-current
: misshown? ( name -- flag ) st st-names nmap@ dup if nip then ;
lf-bridge-private set-current
: slot-misshown? ( d -- flag ) slot-lean-name dup misshown? swap dec ;
: own-state ( d -- state )
  dup slot-lean-name in-final ?dup 0= if drop state-dropped exit then
  over swap same-in? 0= if drop state-changed exit then
  dup slot-misshown? if drop state-misshown exit then
  foreign? if state-foreign else state-same then ;
\ In a `module` file: an import the file cannot see, whose name it gives to another.
: other-there? ( name final -- flag )
  swap mp-find if same-theorem? 0= else drop true then ;
: file's-own ( name -- cinfo | 0 ) dup home 0< if counted in-final else drop 0 then ;
: shadowed? ( d -- flag )
  slot-lean-name {: n :}  n file's-own dup if n swap other-there? then  n dec ;
lf-bridge set-current
: imports-whole ( d -- state ) own-state ;
: imports-real ( d -- state ) shadowed? if state-changed else state-same then ;
lf-bridge-private set-current
: slot-state ( d -- state )
  dup ks-library? if st st-rule @ execute else own-state then ;
: settled! ( d state -- ) ?dup if founds over swap found! else drop then ;
: accepted-slot? ( d -- flag ) dup ks-library? swap ks-owner 0<> or ;

\ ---- The public part beside the finished file's constants.
: final-beside ( x name -- x cinfo|0 ) counted in-final ;
lf-bridge set-current
: settle-begun ( kenv|0 -- ) settled-free mk-empty-array st st-strays !  st st-kenv ! ;
: misshown! ( name lacking? stray? -- )
  {: n lacking? stray? :}
  lacking? if lacking-shown else other-shown then box  n st st-names nmap!
  stray? if n counted st st-strays held+ then ;
lf-bridge-private set-current
: misshown+ ( x name real|0 -- x ) 0= over file's-own 0= misshown! ;
\ (A refusal of the public part is a closure's. A session has begun one.)
: closure-ready ( -- ) kss-open? if cl-again else mp-closure then ;
: public-read ( md -- flag )
  closure-ready  0 swap ['] final-beside ['] misshown+ unlike-each drop  cl-ok? ;

\ ---- What it rests on: a slot uses only slots of earlier steps and of its own.
: from-use ( d d2 -- d ) #states 1 ?do 2dup i founds passed-on loop drop ;
: settle-one ( d -- )
  dup accepted-slot? 0= if drop exit then
  dup dup st st-xt @ execute settled!
  dup ['] from-use ks-deps  dup ['] from-use ks-looked  drop ;
\ (Without an open session no slot is anyone's.)
: slots# ( -- n ) kss-open? if lf-input-count else 0 then ;
: st-slab ( slab -- ) slots# swap cells-zeroed ;
lf-bridge set-current
: settle-by ( xt -- )
  st st-xt !  #states 1 ?do i founds st-slab loop
  slots# if ['] settle-one ks-slots-each then ;
: public-judged ( kenv public|0 -- flag )
  swap settle-begun ?dup if public-read else true then ;
: settle ( kenv rule public|0 -- flag )
  swap >r public-judged r> st st-rule !
  dup if ['] slot-state settle-by then ;
: changed-under ( d -- d2 | -1 ) state-changed founds found-under ;
: foreign-under ( d -- d2 | -1 ) state-foreign founds found-under ;
: dropped-under ( d -- d2 | -1 ) state-dropped founds found-under ;
: misshown-under ( d -- d2 | -1 ) state-misshown founds found-under ;
: strays-each ( xt -- ) st st-strays swap held-each ;
: stray-lacking? ( name -- flag ) st st-names nmap@ drop unbox lacking-shown = ;
lf-bridge-private set-current
: misshown-told ( pair -- )
  dup hd swap tl unbox lacking-shown =  st st-xt @ execute ;
lf-bridge set-current
: misshown-each ( xt -- )
  st st-xt !  [: @ ['] misshown-told list-each ;] st st-names memo-each ;
bridge-close
base !
