\ Which variable Lean had where: whether the one that a name stands for was there before
\ the word of the text that gave this name (recorded.fs asks). Untrusted, as recorded.fs.
\
\ Each variable of Lean's has an id (FVarId), and no two have the same one. Its info trees
\ (Lean/Elab/InfoTree/Types.lean) have the id at each name, and a local context at each
\ term and step: for a term the one it was read in, for a step those of the goals before
\ it. So the question has an answer for one goal at a time, where a step is run for
\ several, and for a variable that no word of the text gave.
\
\   older-new ( -- )   at the beginning of a command: nothing known.
\   older-free ( -- )  at its end
\   variable-met ( terminfo fvar from -- )   Lean has it at the name at that byte
\   context-met ( info from -- )   a term's or step's info that begins at that byte
\       (all infos borrowed: whoever calls keeps Lean's trees until older-free)
\   met-each ( i*x xt -- j*x )   xt ( i*x a-addr -- j*x ) on each variable and place
\       once: met-from @ is the place
\   met-at? ( a-addr from -- flag )   the same variable is at that place too
\   there-before? ( a-addr from -- flag )   it was there, by the name that it has where it
\       was met, in the last context that begins no later than the word at that byte
\   renewal-met ( aliasinfo -- )   Lean made a variable anew under another id, where the
\       value that its type depends on was taken apart (FVarAliasInfo, same file). Of two
\       for one id the first counts: it is that of the variable's making. A later one says
\       that `cases` on x = y joined it with another variable.
\   earlier-id? ( a-addr -- flag )   from now on met-at? and there-before? ask for the id
\       that the variable had before; false: it is no renewed one
\   renewals# ( -- n )   no variable has had more ids than one more than these. Ask no more
\       often: `cases` and code of the file's own can write a ring of ids.
\
\ Example:  older-new  .. info 5 context-met  .. terminfo fvar 23 variable-met
\           0 [: 9 there-before? or ;] met-each    \ true: older than the word at 9
\
\ Cost: a walk over the contexts for each there-before?, a find for each earlier-id?.
\ State: one record, od, for one command at a time.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/memo.fs
require ../bridge/names.fs
require ../bridge/expr.fs
require ../bridge/lctx.fs
require ./piece.fs

bridge-open
import: goal-of Lean.MetavarContext.findDecl? ( mctx mvar-id -- option )
text-open
lf-text set-current
begin-structure /met
  field: met-id          \ the variable: its id, always the same object for one (borrowed)
  field: met-as          \ the id that is asked for: this one, or one that it had before.
                         \ earlier-id? moves it, so each record can be judged once only
  field: met-from        \ where the name stands
  field: met-info        \ Lean's TermInfo there
end-structure
lf-text-private set-current
begin-structure /older
  /memo +field od-met        \ id, place -> /met
  /memo +field od-ids        \ an id -> itself: one object for all that are equal
  /memo +field od-renewed    \ the id of a renewed variable -> the one that it had
  /slab +field od-contexts   \ /context, as Lean went through them
end-structure
begin-structure /context
  field: context-from    \ where it begins
  field: context-info    \ the Info of a term or step
end-structure
/older context-record: od
lf-text set-current
: older-free ( -- )
  od od-met memo-free  od od-ids nmap-free  od od-renewed nmap-free
  od od-contexts slab-free ;
' older-free context-teardown
: older-new ( -- )
  older-free  2 /met cell / od od-met memo-init ?room
  /context od od-contexts slab-open ?room ;
: context-met ( info from -- ) od od-contexts slab-2push ?room ;

lf-text-private set-current
: one-id ( id -- id' )
  dup od od-ids nmap@ if nip exit then  dup counted over od od-ids nmap! ;
: term-lctx ( terminfo -- lctx ) 1 ctor-get ;
: step-mctx ( tacticinfo -- mctx ) 1 ctor-get ;   \ before the step
: step-goals ( tacticinfo -- goals ) 2 ctor-get ;
: decl-name ( localdecl -- name ) 2 ctor-get ;
: decl-lctx ( metavardecl -- lctx ) 1 ctor-get ;
lf-text set-current
: met-each ( i*x xt -- j*x ) od od-met memo-each ;
: met-at? ( a-addr from -- flag ) swap met-as @ swap od od-met memo-at 0<> ;
: variable-met ( terminfo fvar from -- )
  swap fvar-name one-id swap  2dup od od-met memo-claim ?room
  tuck met-from !  2dup met-as !  tuck met-id !  met-info ! ;
: renewals# ( -- n ) od od-renewed memo-count ;
: renewal-met ( aliasinfo -- )
  dup 1 ctor-get od od-renewed nmap-has? if drop exit then
  dup 2 ctor-get one-id counted  swap 1 ctor-get od od-renewed nmap! ;
: earlier-id? ( a-addr -- flag )
  dup met-as @ od od-renewed nmap-of  dup if swap met-as ! true else nip then ;

lf-text-private set-current
\ The name of the variable in that context, a Name (borrowed), or 0: it is not there.
: name-there ( id lctx -- name | 0 )
  counted swap counted local-decl-find option-held  dup if decl-name then ;
: met-name ( a-addr -- name | 0 ) dup met-id @ swap met-info @ term-lctx name-there ;
: in-lctx? ( lctx a-addr -- lctx a-addr flag )
  2dup met-as @ swap name-there dup 0= if exit then
  over met-name  dup if name-eq 0<> else nip then ;
: goal-lctx ( mctx goal -- lctx | 0 )
  counted swap counted swap goal-of option-held  dup if decl-lctx then ;
: in-goal? ( a-addr mctx goal -- a-addr mctx flag )
  over swap goal-lctx dup if 2 pick in-lctx? nip nip then ;
: in-goals? ( a-addr goals mctx -- flag )
  swap ['] in-goal? list-first nip nip ;
: in-context? ( a-addr info -- flag )
  dup 0 ctor-get swap obj-tag if term-lctx swap in-lctx? nip nip exit then
  dup step-goals swap step-mctx in-goals? ;
\ The last place of a context up to from, -1 where none is.
: nearer ( from place a-addr -- from place' )
  context-from @ >r  over r@ < if rdrop else r> max then ;
: nearest ( from -- place ) -1 ['] nearer od od-contexts slab-each nip ;
: context-has? ( a-addr place context -- a-addr place flag )
  2dup context-from @ = if 2 pick swap context-info @ in-context? else drop false then ;
: held-too ( a-addr place flag context -- a-addr place flag' )
  over if drop else nip context-has? then ;
lf-text set-current
: there-before? ( a-addr from -- flag )
  nearest false ['] held-too od od-contexts slab-each nip nip ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
