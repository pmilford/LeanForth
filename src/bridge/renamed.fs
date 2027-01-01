\ One renaming for a whole file: the numbers in names that Lean makes up for the
\ constants of a command. `initialize small : T ← a` defines, beside small, the constant
\ initFn._@.M.N._hygCtx._hyg.2, where N is made from the characters of the command. The
\ same command in a LeanForth text has other characters, so another N. Here stands which
\ N goes with which; each with one, both ways. Untrusted.
\
\ Words (lf-bridge), names and numbers borrowed:
\   command-number ( name -- nat | 0 )  the number N of the command that made the name
\       up, the last one in it; 0 for a name without one, or with a part behind it
\   renaming-new ( -- )  no number goes with another
\   renaming-free ( -- )
\   goes+ ( nat1 nat2 -- flag )  nat1 goes with nat2 from now on; false, and nothing
\       changed, where one of them goes with another already
\   renaming# ( -- n )   renaming-cut ( n -- )  how many go; only the first n of them
\   loosely ( i*x xt -- j*x )  run xt, where a number that goes with none can stand for
\       any other such: only to see which commands could be one
\   name-renamed? ( name1 name2 -- flag )  they are one, but for numbers that go
\       together: a number that goes with none is itself
\   variable-renamed? ( name1 name2 -- flag )  the same of the names of two bound
\       variables. Lean makes up more numbers for those inside one command: two that meet
\       here first go together from then on, each with one, in names of variables alone,
\       until renaming-free. A name that is data or a constant's never asks for them
\   expr-renamed ( a b -- u8 )  as eq.fs's expr-equal, but for such names everywhere
\
\ State: one record in the context.

base @ decimal
require ../lib/slab.fs
require ../lib/find.fs
require ../lib/bounds.fs
require ./quoted.fs

bridge-open
lf-bridge-private set-current
begin-structure /rn
  /slab +field rn-pairs     \ nat1 nat2, two cells a unit
  /slab +field rn-met       \ the same, of those met in names of variables
  field: rn-variable        \ true: a variable's name is asked for
  field: rn-loose
end-structure
/rn context-record: renames
begin-structure /goes   \ as 2! lays them
  field: goes-to  field: goes-from
end-structure
lf-bridge set-current
: renaming-free ( -- )
  renames rn-pairs slab-free  renames rn-met slab-free  renames /rn erase ;
' renaming-free context-teardown
: renaming-new ( -- )
  renaming-free  /goes renames rn-pairs slab-open ?room
  /goes renames rn-met slab-open ?room ;
: renaming# ( -- n ) renames rn-pairs slab-count ;
: renaming-cut ( n -- ) renames rn-pairs slab-cut ;
: loosely ( i*x xt -- j*x ) true renames rn-loose cell-with ;
lf-bridge-private set-current
: same-number? ( nat1 nat2 -- flag ) nat-eq 0<> ;
: beside-pair ( nat1 nat2 a-addr -- flag2 flag1 )   \ whether each is its side's
  tuck goes-to @ same-number?  -rot goes-from @ same-number? ;
: one-of-pair? ( nat1 nat2 a-addr -- flag ) beside-pair or ;
: goes-here? ( nat1 nat2 slab k -- nat1 nat2 slab flag )   \ the k-th pair has one of them
  over slab-at  2over rot one-of-pair? ;
: pair-of ( nat1 nat2 slab -- a-addr | 0 )
  dup >r  dup slab-count ['] goes-here? find-index
  if nip nip r> slab-at else 2drop rdrop 0 then ;
: this-pair? ( nat1 nat2 a-addr -- flag ) beside-pair and ;
: together+ ( nat1 nat2 slab -- flag )   \ they go together there, from now on
  3dup pair-of ?dup if nip this-pair? else slab-2push ?room true then ;
\ (A number that is an object of its own can lie in a name that is let go of: not kept.)
: both-met? ( nat1 nat2 -- flag )
  2dup ['] scalar? 2each and if renames rn-met together+ else same-number? then ;
: goes-with? ( nat1 nat2 -- flag )
  2dup renames rn-pairs pair-of ?dup if this-pair? exit then
  renames rn-loose @ if 2drop true exit then
  renames rn-variable @ if both-met? else same-number? then ;
lf-bridge set-current
: goes+ ( nat1 nat2 -- flag ) renames rn-pairs together+ ;
lf-bridge-private set-current
: number-behind? ( name -- flag )   \ N._hygCtx: its last text says that a number is N
  dup numbered? if drop false exit then
  dup s" _hygCtx" last-text? if name-pre numbered? else drop false then ;
: last-number ( name -- nat | 0 )   \ the last N of it
  begin dup scalar? 0= while
    dup number-behind? if name-pre name-last exit then  name-pre repeat drop 0 ;
lf-bridge set-current
: command-number ( name -- nat | 0 ) dup made-up? if last-number else drop 0 then ;
lf-bridge-private set-current
: last-parts ( name1 name2 -- x1 x2 strings? )
  2dup ['] name-str? 2each and >r  ['] name-last 2each r> ;
: last-goes? ( name1 name2 hash? -- flag )   \ the last parts of both; hash?: they are N
  >r last-parts if rdrop string-eq 0<> exit then
  r> if goes-with? else same-number? then ;
: last-renamed? ( name1 name2 hash? -- flag )
  >r 2dup one-sort? if r> last-goes? else rdrop 2drop false then ;
: either-anonymous? ( name1 name2 -- flag ) scalar? swap scalar? or ;
: fronts ( name1 name2 -- name1' name2' ) swap name-pre swap name-pre ;
: parts-renamed? ( name1 name2 hash? -- flag ) recursive
  >r 2dup either-anonymous? if rdrop = exit then
  2dup r> last-renamed? 0= if 2drop false exit then
  over number-behind? >r fronts r> parts-renamed? ;
lf-bridge set-current
: name-renamed? ( name1 name2 -- flag ) false parts-renamed? ;
: variable-renamed? ( name1 name2 -- flag )
  ['] name-renamed? true renames rn-variable cell-with ;
: expr-renamed ( a b -- u8 ) ['] name-renamed? ['] variable-renamed? expr-named-by ;
bridge-close
base !
