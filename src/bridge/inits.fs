\ What `initialize` leaves in a module beside its constants: which program fills which
\ constant. Lean keeps it as the entries of two attributes, init and builtin_init, in
\ the order of the file (Lean/Compiler/InitAttr.lean). `initialize f : T ← a` gives the
\ pair f and the program's name; `initialize a` the program's name and none. Untrusted.
\
\ Words (lf-bridge):
\   init-entries ( md -- entries | 0 )  of a module's data (borrowed): an Array (owned)
\       of two Arrays of pairs of names, for init and for builtin_init; an attribute that
\       md does not have is an empty one. 0 where md is not of the shape of Lean's writer
\       An entry is what is filled, and by which program: expr.fs's pair-parts
\   inits-any? ( i*x entries xt -- i*x flag )  xt ( i*x entry -- i*x flag ) is true of one
\   inits-count-if ( i*x entries xt -- i*x n )  of how many it is
\
\ State: none.

base @ decimal
require ./closure.fs
require ./module-parts.fs

bridge-open
lf-bridge-private set-current
: md-entries ( md -- a ) 4 ctor-get ;
: two-fields? ( x -- flag ) 0 2 0 shaped? ;
: all-so? ( x xt -- flag )   \ an Array, xt ( elem -- flag ) true of all of it
  over array-shaped? if array-every? else 2drop false then ;
: named-pair? ( x -- flag )
  dup two-fields? if pair-parts ['] name-shaped? 2each and else drop false then ;
: named-pairs? ( x -- flag ) ['] named-pair? all-so? ;
: extension? ( x -- flag )   \ (name, Array)
  dup two-fields? 0= if drop false exit then
  pair-parts array-shaped? swap name-shaped? and ;
: extension-named ( c-addr u x -- c-addr u entries | c-addr u 0 )
  pair-parts {: a u name entries :}  a u  name a u name-is? entries and ;
: extension-entries ( a c-addr u -- entries )   \ owned
  rot ['] extension-named array-first nip nip ?dup if counted else mk-empty-array then ;
: both-inits ( a -- entries )
  dup s" Lean.regularInitAttr" extension-entries array-of-one
  swap s" Lean.builtinInitAttr" extension-entries array-push ;
lf-bridge set-current
: init-entries ( md -- entries | 0 )
  md-entries dup ['] extension? all-so? 0= if drop 0 exit then
  both-inits dup ['] named-pairs? array-every? 0= if dec 0 then ;
: inits-any? ( i*x entries xt -- i*x flag ) {: entries xt :}
  entries 0 array-uget-borrowed xt array-first ?dup 0=
  if entries 1 array-uget-borrowed xt array-first then 0<> ;
: inits-count-if ( i*x entries xt -- i*x n ) {: entries xt :}
  entries 0 array-uget-borrowed xt array-count-if >r
  entries 1 array-uget-borrowed xt array-count-if r> + ;
bridge-close
base !
