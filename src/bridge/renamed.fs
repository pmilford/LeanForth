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
  field: rn-loose
end-structure
/rn context-record: renames
begin-structure /goes   \ as 2! lays them
  field: goes-to  field: goes-from
end-structure
lf-bridge set-current
: renaming-free ( -- ) renames rn-pairs slab-free  false renames rn-loose ! ;
' renaming-free context-teardown
: renaming-new ( -- ) renaming-free  /goes renames rn-pairs slab-open ?room ;
: renaming# ( -- n ) renames rn-pairs slab-count ;
: renaming-cut ( n -- ) renames rn-pairs slab-cut ;
: loosely ( i*x xt -- j*x ) true renames rn-loose cell-with ;
lf-bridge-private set-current
: same-number? ( nat1 nat2 -- flag ) nat-eq 0<> ;
: goes-here? ( nat1 nat2 k -- nat1 nat2 flag )   \ the k-th pair has one of them
  renames rn-pairs slab-at {: n m p :}
  n m  n p goes-from @ same-number?  m p goes-to @ same-number? or ;
: pair-of ( nat1 nat2 -- a-addr | 0 )
  renaming# ['] goes-here? find-index if nip renames rn-pairs slab-at else drop 0 then ;
: this-pair? ( nat1 nat2 a-addr -- flag )
  {: p :}  p goes-to @ same-number? swap p goes-from @ same-number? and ;
: goes-with? ( nat1 nat2 -- flag )
  2dup pair-of ?dup if this-pair? exit then
  renames rn-loose @ if 2drop true else same-number? then ;
lf-bridge set-current
: goes+ ( nat1 nat2 -- flag )
  2dup pair-of ?dup if this-pair? exit then  renames rn-pairs slab-2push ?room true ;
lf-bridge-private set-current
: name-before ( name -- name' ) 0 ctor-get ;
: number-behind? ( name -- flag )   \ N._hygCtx: its last text says that a number is N
  dup numbered? if drop false exit then
  dup s" _hygCtx" last-text? if name-before numbered? else drop false then ;
: last-number ( name -- nat | 0 )   \ the last N of it
  begin dup scalar? 0= while
    dup number-behind? if name-before name-last exit then  name-before repeat drop 0 ;
lf-bridge set-current
: command-number ( name -- nat | 0 ) dup made-up? if last-number else drop 0 then ;
lf-bridge-private set-current
: last-goes? ( name1 name2 hash? -- flag )   \ the last parts of both; hash?: they are N
  {: hash? :}  2dup ['] name-str? 2each and >r  ['] name-last 2each
  r> if string-eq 0<> exit then  hash? if goes-with? else same-number? then ;
: parts-renamed? ( name1 name2 hash? -- flag ) recursive
  {: a b hash? :}  a scalar? b scalar? or if a b = exit then
  a b one-sort? 0= if false exit then  a b hash? last-goes? 0= if false exit then
  a b ['] name-before 2each  a number-behind? parts-renamed? ;
lf-bridge set-current
: name-renamed? ( name1 name2 -- flag ) false parts-renamed? ;
: expr-renamed ( a b -- u8 ) ['] name-renamed? expr-named-by ;
bridge-close
base !
