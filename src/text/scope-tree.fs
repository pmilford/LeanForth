\ What a command leaves in scope for those behind it, found in Lean's tree of it, so that
\ it is the same whether the command stands in words or as Lean text. Untrusted.
\
\   variables-told ( xt stx -- )   xt ( c-addr u -- ) on each name of a `variable`
\   scope-noted ( stx -- )         a command that was read: kept in scopes.fs, if it is a
\       variable, section, namespace or end. (Behind `open A in` a variable ends with the
\       command, and is none here.)
\
\ Example: stx scope-noted   \ of `variable (x : Nat)`: x is a variable from here on
\
\ State: scopes.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./scopes.fs
require ./tree.fs

bridge-open
text-open
lf-text-private set-current
\ (A binder's names are its second part: (x y : T), {x}, ⦃x⦄, [h : C] and [C], with none.)
: ident-told ( xt leaf -- xt ) dup ident? if leaf-text 2 pick execute else drop then ;
: binder-told ( xt binder -- xt ) 1 child-of ['] ident-told swap leaves-each ;
: parts-of-name ( name -- n )
  0 swap begin dup scalar? 0= while name-pre swap 1+ swap repeat drop ;
: scopes-of ( stx -- n )   \ how many a section, a namespace or an end is
  ['] ident? first-leaf dup if 2 ctor-get parts-of-name else drop 1 then ;
: opens-scope? ( stx -- flag ) dup s" section" kind-is? swap s" namespace" kind-is? or ;

lf-text set-current
: variables-told ( xt stx -- ) 1 child-of ['] binder-told children-each drop ;
: scope-noted ( stx -- )
  dup s" variable" kind-is? if ['] scope-name+ swap variables-told exit then
  dup opens-scope? if scopes-of scopes+ exit then
  dup s" end" kind-is? if scopes-of scopes- else drop then ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
