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
\ A slot rests on a changed one when it or a slot it uses does, named in it or looked up
\ by the kernel on its own account (what a string literal is made of); a block's members,
\ and a mutual declaration's, count as one.
\
\ Words (lf-bridge):
\   settle ( kenv imports? -- )  asks every slot of the open session about the final
\       Kernel.Environment kenv (borrowed); imports? true: the imports' slots
\       too (false after recheck.fs, whose state it then reads)
\   changed-under ( d -- d2 | -1 )  a slot whose constant changed, that d rests on or is
\   foreign-under ( d -- d2 | -1 )  the same for an import that its module holds otherwise
\   dropped-under ( d -- d2 | -1 )  the same for one that nothing has the name of
\   slot-lean-name ( d -- name )  a slot's name, a new Lean Name
\   settled-free ( -- )
\
\ Example (cli/elab.fs):  final-kenv true settle   d changed-under 0< if ... then
\
\ State: one context record, st; its answers hold until a slot is added.

base @ decimal
require ../lib/slab.fs
require ./session.fs
require ./compare.fs
require ./recheck.fs

bridge-open
lf-bridge-private set-current
begin-structure /st
  field: st-kenv            \ the final Kernel.Environment (borrowed), while settle runs
  field: st-imports         \ true: the imports' slots are asked too
  /slab +field st-changed   \ by a step's first slot: 1 + the slot found changed, or 0
  /slab +field st-foreign   \ the same for an import that its module does not hold so
  /slab +field st-dropped   \ and for one dropped
end-structure
/st context-record: st
lf-bridge set-current
: settled-free ( -- )
  st st-changed slab-free  st st-foreign slab-free  st st-dropped slab-free
  st /st erase ;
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
: own-asked ( d -- )
  dup dup slot-lean-name in-final ?dup 0= if st st-dropped found! exit then
  over swap same-in? 0= if st st-changed found! exit then
  over foreign? if st st-foreign found! else 2drop then ;
: asked? ( d -- flag ) ks-library? 0= st st-imports @ or ;
\ In a `module` file: an import the file cannot see, whose name it gives to another.
: other-there? ( name final -- flag )
  swap mp-find if same-theorem? 0= else drop true then ;
: file's-own ( name -- cinfo | 0 ) dup home 0< if counted in-final else drop 0 then ;
: shadowed? ( d -- flag )
  slot-lean-name {: n :}  n file's-own dup if n swap other-there? then  n dec ;
: slot-asked ( d -- ) dup asked? if own-asked exit then
  dup shadowed? if dup st st-changed found! else drop then ;
: accepted-slot? ( d -- flag ) dup ks-library? swap ks-owner 0<> or ;

\ ---- What it rests on: a slot uses only slots of earlier steps and of its own.
: from-use ( d d2 -- d )
  2dup st st-changed passed-on  2dup st st-foreign passed-on
  2dup st st-dropped passed-on  drop ;
: settle-one ( d -- )
  dup accepted-slot? 0= if drop exit then
  dup slot-asked  dup ['] from-use ks-deps  dup ['] from-use ks-looked  drop ;
: st-slab ( slab -- ) lf-input-count swap cells-zeroed ;
lf-bridge set-current
: settle ( kenv imports? -- )
  settled-free st st-imports ! st st-kenv !
  st st-changed st-slab  st st-foreign st-slab  st st-dropped st-slab
  lf-input-count 0 ?do i settle-one loop ;
: changed-under ( d -- d2 | -1 ) st st-changed found-under ;
: foreign-under ( d -- d2 | -1 ) st st-foreign found-under ;
: dropped-under ( d -- d2 | -1 ) st st-dropped found-under ;
bridge-close
base !
