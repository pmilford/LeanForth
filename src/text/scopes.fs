\ The names that the commands before this one leave in scope: those of `variable`, up to
\ the end of the section or namespace that it stands in. Untrusted, as read.fs, which
\ takes them for variables of each command: 5 dbl is refused where a variable is called
\ dbl, since Lean's dbl is that one there, whatever else the library calls so.
\
\   scopes-new ( -- )            at the beginning of a text: no name, nothing open
\   scopes+ ( n -- )             section, namespace A.B: n more are open
\   scopes- ( n -- )             end A.B: n of them end, and with each its names
\   scope-name+ ( c-addr u -- )  a name, copied
\   scope-names-each ( i*x xt -- j*x )   xt ( i*x c-addr u -- j*x ) on each, the oldest
\       first. The text is valid until the next scope-name+
\
\ Example:  scopes-new  1 scopes+  s" x" scope-name+  1 scopes-
\           ' type scope-names-each      \ prints nothing
\
\ State: one record in the task's context, sc, for one text in a run. Memory that runs out
\ THROWs text-full. Who fills it from Lean's trees: scope-tree.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./piece.fs

text-open
lf-text-private set-current
begin-structure /scopes
  /slab +field sc-letters   \ the names, one behind the other
  /slab +field sc-names     \ of each its end there
  /slab +field sc-open      \ of each open section: how many names stood before it
end-structure
/scopes context-record: sc
: names-before ( n -- offset )   \ where the text of the n-th begins
  dup if 1- sc sc-names slab-at @ then ;
: scope-name ( n -- c-addr u )
  dup 1+ names-before swap names-before {: to from :}
  from sc sc-letters slab-at  to from - ;
: scope-ended ( -- )   \ the newest
  sc sc-open slab-pop dup names-before sc sc-letters slab-cut  sc sc-names slab-cut ;

lf-text set-current
: scopes-new ( -- )
  1 chars sc sc-letters slab-ready
  cell sc sc-names slab-ready  cell sc sc-open slab-ready
  sc sc-letters sc sc-names sc sc-open 3 slabs-clear ;
: scopes+ ( n -- ) 0 ?do sc sc-names slab-count sc sc-open slab-push ?room loop ;
\ (An `end` too many is an error of Lean's, and told by it.)
: scopes- ( n -- ) sc sc-open slab-count min 0 ?do scope-ended loop ;
: scope-name+ ( c-addr u -- )
  sc sc-letters slab-append ?room  sc sc-letters slab-count sc sc-names slab-push ?room ;
: scope-names-each ( i*x xt -- j*x )
  {: xt :} sc sc-names slab-count 0 ?do i scope-name xt execute loop ;
text-close
base !   \ the BASE this file was loaded with
