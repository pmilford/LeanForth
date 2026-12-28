\ The commands of a LeanForth text (docs/design/LEANFORTH_TEXT.md, section 4; docs/user/
\ LF_TEXT.md). Untrusted, as read.fs, whose words these are.
\
\ A declaration is NAME, its variables, its statement, `:=`, its value, `end NAME`. What
\ Lean writes before the first word, a comment, `@[ simp ]`, `protected`, stands there.
\ A command that is one line of Lean has no closer: `namespace Nat`, `open[ A B ]`.
\
\   declaration ( "name" -- )  theorem, def and their like; instance-named: `_` is no name
\   unnamed ( -- )  example: its `end` repeats the word; variables, for `variable`
\   assigned ( | T -- )  the word :=   declaration-ended ( | v "name" -- )  the word end
\   block-named ( "name" -- )  namespace, section and such; `_` is no name
\   names-command names-all ( "names" -- )  open A, open[ A B ]
\   marked ( -- )  a word before a declaration   attributes ( "attributes ]" -- )
\
\ Example (rows.fs has the spellings):
\   s" @[ simp ] theorem t  0 0 =  :=  rfl  end t" 0 command-read drop command-text type
\                              \ prints @[ simp ] theorem t : 0 = 0 := rfl
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./open.fs

text-open
lf-text-private set-current

\ ---- What stands before a declaration.
: marked ( -- ) ?closed here-token before+ ;
\ A Lean text, up to its closer; in rows.fs, with the spelling.
defer lean-part ( "text" -- p )
defer lean-opener? ( c-addr u -- flag )
: attribute-here ( c-addr u -- p )
  2dup lean-opener? if 2drop lean-part else ?all-name here-token then ;
: attribute+ ( c-addr u p n -- p )   \ n: how many there are before it
  if comma part+ then -rot attribute-here part+ ;
: next-attribute ( "attribute" -- c-addr u flag )   \ false: the list ends
  next-token dup 0= s" no ] ends this list" ?refuse  2dup s" ]" lfa-token= 0= ;
: attributes ( "attributes ]" -- )
  ?closed  s" @[" stands-for wrapped 0 {: p n :}
  begin next-attribute while  p n attribute+ to p  n 1+ to n  repeat
  2drop p here-token part+ before+ ;

\ ---- Declarations.
: heading ( -- )   \ the word itself begins a command
  ?closed none-taken command-new here-token command+ ;
: own-name! ( c-addr u -- ) rd rd-name 2! ;
: declaring ( c-addr u -- )
  own-name! rd rd-declares on  here-token command+  in-header rd rd-phase ! ;
: declaration ( "name" -- ) heading name-token declaring ;
: unnamed ( -- ) heading the-token own-name! in-header rd rd-phase ! ;
: instance-named ( "name" -- )
  unnamed name-token 2dup anonymous? if 2drop else declaring then ;
: variables ( -- ) unnamed in-variables rd rd-phase ! ;
: ?header ( -- )
  ?open in-header? 0= s" ':=' stands once, behind a declaration's statement" ?refuse ;
\ One value or none is on the stack, else the first is one too many: its place is told.
: ?one-statement ( | T -- | T )
  s" one statement at most stands before this word" 1 ?at-most ;
: statement-taken ( | T -- )
  variables-taken ?one-statement  values if rd rd-command @ swap typed drop then ;
: assigned ( | T -- )   \ :=
  ?header statement-taken here-token command+ in-body rd rd-phase ! ;
: ?in-body ( -- )
  in-header? s" ':=' and a value are missing before 'end'" ?refuse ;
: ?own-end ( c-addr u -- )
  own-name? if exit then  s" this must be '" why+ rd rd-name 2@ why+
  s" ', the name of the command that is open" refuse ;
: value-taken ( v -- )
  ?none-open  s" one value stands before 'end'" 1 ?at-most 1 ?values alone command+ ;
: ?no-value ( -- ) s" only variables stand before 'end variable'" 0 ?at-most ;

\ ---- Commands of one line.
: name-or-none+ ( "name" -- )
  name-token anonymous? 0= if here-token command+ then ;
: block-named ( "name" -- ) heading name-or-none+ command-done ;
: names-heading ( c-addr u -- ) ?closed none-taken command-new stands-for command+ ;
: names-command ( "name" -- ) heading name-token 2drop here-token command+ command-done ;
: names-all ( "names ]" -- )   \ the word is Lean's with a bracket behind it
  the-token 1- names-heading  level-max closed whole names-to command+ command-done ;

: declaration-ended ( | v "name" -- )
  true rd rd-closing !  ?in-body
  rd rd-phase @ in-variables = if variables-taken ?no-value else value-taken then
  name-token ?own-end command-done ;
text-close
base !   \ the BASE this file was loaded with
