\ Commands of a LeanForth text that say what a piece of syntax means
\ (docs/design/LEANFORTH_TEXTS_9.md, section 2; docs/user/LF_PROGRAMS.md, "Commands").
\ Untrusted, as read.fs, whose words these are.
\
\   macro "abel!" : tactic := `[[ tactic| abel ! ]] end macro
\   elab "try_it" t:term : tactic := do[ .. ]do end elab
\   macro_rules | `( $x + $y ) => .. | .. end macro_rules
\   initialize counter  Nat IO.Ref  ←  0 IO.mkRef do-run end counter
\   simproc_decl norm_det  _ Matrix.det := .. end norm_det
\
\   macro-begun ( "pattern :=" -- )   macro, elab: Lean's pattern token for token, as that
\       of `notation`; x:term makes x a variable of the value, and so does `<= t`
\   rules-begun ( "tokens |" -- )   macro_rules, elab_rules: what stands before the first
\       | is Lean's too; then alternatives, as of a definition by cases
\   simproc-named ( "name" -- )   simproc_decl, dsimproc_decl, simproc, dsimproc: the one
\       value before := is the pattern, for which Lean has parentheses
\   start-named ( "name" -- )   initialize, builtin_initialize: actions that run when the
\       file is loaded; start-assigned ( | T -- )   ← , behind the type of what they give
\
\ Example (rows of this file):
\   s\" macro \"one\" : term := `( 1 ) end macro" 0 command-read drop
\   command-text type        \ prints macro "one" : term => `( 1 )
\
\ State: read.fs's record.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./signs.fs
require ./quotations.fs
require ./arms.fs
require ./actions.fs

text-open
lf-text-private set-current
\ The type that is expected has a name behind <= .
: expected-named ( p -- )
  first-part begin dup while
    dup piece-text s" <=" lfa-token=
    if dup next-part ?dup if piece-text name-local then then  next-part repeat drop ;
: macro-begun ( "pattern :=" -- )
  pattern-opened dup ['] ?argument-name operands-bound  value-awaited
  rd rd-command @ first-part next-part expected-named ;
' macro-begun spelled macro
' macro-begun spelled elab

: rules-begun ( "tokens |" -- )
  act+ heading the-token own-name!  s" |" pattern-to  dup expected-named command+
  in-body rd rd-phase !  equations-opened arm-begun ;
' rules-begun spelled macro_rules
' rules-begun spelled elab_rules

: simproc-named ( "name" -- ) declaration  of-pattern rd rd-form ! ;
' simproc-named spelled simproc_decl
' simproc-named spelled dsimproc_decl
' simproc-named spelled simproc
' simproc-named spelled dsimproc

\ ---- initialize f T ← acts end f, and initialize _ acts end initialize.
: start-acts ( -- )
  in-body rd rd-phase !  0 closed whole 0 start-signs acts-opened ;
: start-named ( "name" -- )
  act+ unnamed of-actions rd rd-form !
  declared-name 2dup anonymous? if 2drop start-acts else declaring then ;
' start-named spelled initialize
' start-named spelled builtin_initialize
: start-assigned ( | T -- )   \ ←
  in-header? rd rd-form @ of-actions = and 0=
  s" '←' stands behind the type of initialize" ?refuse
  1 ?values ?header statement-taken here-token command+ start-acts ;
' start-assigned spelled ←
text-close
base !   \ the BASE this file was loaded with
