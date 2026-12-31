\ What `initialize` leaves in a module beside its constants: which program fills which
\ constant. Lean keeps it as the entries of two attributes, init and builtin_init, in
\ the order of the file (Lean/Compiler/InitAttr.lean). `initialize f : T ← a` gives the
\ pair f and the program's name; `initialize a` the program's name and none. Untrusted.
\
\ Words (lf-bridge):
\   init-entries ( md -- entries | 0 )  of a module's data (borrowed): an Array (owned)
\       of two Arrays of pairs of names, for init and for builtin_init; an attribute that
\       md does not have is an empty one. 0 where md is not of the shape of Lean's writer
\   init-names ( entry -- name1 name2 )  what is filled, and by which program (borrowed)
\   inits-each ( i*x entries xt -- j*x )  xt ( i*x entry -- j*x )
\
\ State: none.

base @ decimal
require ./closure.fs
require ./module-parts.fs

bridge-open
lf-bridge set-current
: init-names ( entry -- name1 name2 ) pair-parts ;
lf-bridge-private set-current
: md-entries ( md -- a ) 4 ctor-get ;
: two-fields? ( x -- flag ) 0 2 0 shaped? ;
: no-named-pair? ( x -- flag )
  dup two-fields? if pair-parts ['] name-shaped? 2each and 0= else drop true then ;
: no-extension? ( x -- flag )   \ (name, Array)
  dup two-fields? 0= if drop true exit then
  pair-parts array-shaped? swap name-shaped? and 0= ;
: none-so? ( x xt -- flag )   \ an Array, xt ( elem -- flag ) true of none of it
  over array-shaped? if array-first 0= else 2drop false then ;
: extension-named ( c-addr u x -- c-addr u entries | c-addr u 0 )
  pair-parts {: a u name entries :}  a u  name a u name-is? entries and ;
: extension-entries ( a c-addr u -- entries )   \ owned
  rot ['] extension-named array-first nip nip ?dup if counted else mk-empty-array then ;
lf-bridge set-current
: init-entries ( md -- entries | 0 )
  md-entries {: a :}  a ['] no-extension? none-so? 0= if 0 exit then
  mk-empty-array  a s" Lean.regularInitAttr" extension-entries array-push
  a s" Lean.builtinInitAttr" extension-entries array-push
  dup [: ['] no-named-pair? none-so? 0= ;] array-first if dec 0 then ;
: inits-each ( i*x entries xt -- j*x )
  {: entries xt :}  2 0 do entries i array-uget-borrowed xt array-each loop ;
bridge-close
base !
