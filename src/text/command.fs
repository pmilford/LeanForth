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
\ ---- Which attributes change what words mean: all that rows.fs does not call quiet.
name-table: quiet-attributes
name-table: quiet-options
: quiet ( "names" -- ) quiet-attributes these-names ;
: quiet-option ( "names" -- ) quiet-options these-names ;
: quiet? ( c-addr u -- flag ) quiet-attributes name-table-find 0<> ;
\ Which of Lean's tokens run a program of the file (met.fs looks for them).
name-table: programs
: program ( "names" -- ) programs these-names ;
: opens-list? ( c-addr u -- flag )
  {: a u :}  a u s" (" string-prefix?  a u s" [" string-prefix? or ;
: ends-list? ( c-addr u -- flag )
  {: a u :}  a u s" )" text-ends?  a u s" ]" text-ends? or  a u s" ," text-ends? or ;
: bare-option ( c-addr u -- c-addr' u' )   \ without its brackets and commas
  begin 2dup opens-list? while 1 /string repeat begin 2dup ends-list? while 1- repeat ;
: quiet-option? ( c-addr u -- flag )
  bare-option {: a u :}  u 0=  a u decimal-digits? or  a u quiet? or
  a u quiet-options name-table-find 0<> or ;
\ The arguments can give attributes themselves, between `attr` and the last bracket.
: to-last-bracket ( c-addr u -- c-addr u' )
  {: u :}  u [char] ) before-last-char dup 0= if drop u then ;
: quiet-arguments? ( c-addr u -- flag )
  s" attr" search 0= if 2drop true exit then  4 /string to-last-bracket
  begin lfa-next-token dup while quiet-option? 0= if 2drop false exit then repeat
  2drop 2drop true ;

\ ---- A string: one token, whatever stands in it.
\ c-addr' is where the quote stands that closes the one at the beginning of c-addr u;
\ false: none does. (A text can go on over lines, as Lean's.)
: past-escape ( c-addr u -- c-addr' u' )   \ \" ends no string
  2dup s" \" string-prefix? if 2 else 1 then over min /string ;
: string-ends? ( c-addr u -- flag )
  dup 0= if 2drop true else s\" \"" string-prefix? then ;
: string-end ( c-addr u -- c-addr' flag )
  1 /string  begin 2dup string-ends? 0= while past-escape repeat
  2dup s\" \"" string-prefix? nip ;
: string-token ( c-addr u -- c-addr u' )   \ all of a string that begins there
  drop dup rd rd-text 2@ + over - string-end
  0= s" no quote ends this text" ?refuse
  1+ over -  2dup token!  2dup ['] ?shown lines-each ;
: string-token? ( c-addr u -- flag ) s\" \"" string-prefix? ;

\ simp[[ high ]], to_additive[[ ( attr := simp ) ]]: each token that the attribute's own
\ parser reads, in Lean's order. A comment can stand there, /-- ... -/.
: an-argument ( c-addr u -- p from | p -1 )   \ from: where it begins, of a comment
  here-place drop {: from :}
  2dup string-token? if string-token 2drop here-token -1 exit then
  s" /--" lfa-token= if comment-piece from else here-token -1 then ;
\ to: where the arguments end that can hold attributes: before a comment at their end.
: arguments-to ( p "tokens ]]" -- p to )
  wrapped -1 {: p last :}
  begin next-token dup 0= s" no ]] ends this list" ?refuse
    2dup s" ]]" lfa-token= 0= while an-argument to last p swap part+ to p repeat
  2drop p  last 0< if here-place drop else last then ;
: with-arguments ( c-addr u "tokens ]]" -- p to ) here-place 2 - token arguments-to ;
: argued ( c-addr u "tokens ]]" -- p )
  here-place {: a u from to :}  a u with-arguments
  to swap span quiet-arguments?  a u quiet? and 0= if from by-attribute act-at then ;
: ?loud ( c-addr u -- )   \ the last token's attribute
  quiet? 0= if rd rd-from @ by-attribute act-at then ;
: taken-off ( c-addr u -- p )   \ -simp
  over 1 here-place token wrapped -rot 1 /string here-place token glued part+ ;
: less-one? ( c-addr u -- flag )
  2dup s" -" string-prefix? if 1 /string one-name? else 2drop false then ;
: attribute-here ( c-addr u -- p )
  2dup lean-opener? if 2drop lean-part exit then  attribute-read
  2dup s" [[" text-ends? if 2 - 2dup tactic-name? if argued exit then then
  2dup less-one? if 2dup 1 /string ?loud taken-off exit then
  2dup ?all-name ?loud here-token ;
: attribute+ ( c-addr u p n -- p )   \ n: how many there are before it
  if comma part+ then -rot attribute-here part+ ;
: next-attribute ( "attribute" -- c-addr u flag )   \ false: the list ends
  next-token dup 0= s" no ] ends this list" ?refuse  2dup s" ]" lfa-token= 0= ;
: attributes-to ( p "attributes ]" -- p )
  0 {: p n :}
  begin next-attribute while  p n attribute+ to p  n 1+ to n  repeat
  2drop p here-token part+ ;
: attributes ( "attributes ]" -- )   \ @[
  ?closed  s" @[" stands-for wrapped attributes-to before+ ;

\ ---- Declarations.
: heading ( -- )   \ the word itself begins a command
  ?closed none-taken command-new here-token command+ ;
: own-name! ( c-addr u -- ) rd rd-name 2! ;
: declaring ( c-addr u -- )
  own-name! rd rd-declares on  here-token command+  in-header rd rd-phase ! ;
: declaration ( "name" -- ) heading declared-name declaring ;
: opaque-named ( "name" -- ) declaration rd rd-valueless on ;
: unnamed ( -- ) heading the-token own-name! in-header rd rd-phase ! ;
: instance-name ( "name" -- )
  declared-name 2dup anonymous? if 2drop else declaring then ;
: instance-named ( "name" -- ) unnamed instance-name ;
\ priority: 100 instance foo is instance (priority := 100) foo; low and high are names.
: priority-piece ( "priority" -- p )
  ?closed s" (" stands-for wrapped  s" priority" stands-for part+  s" :=" stands-for part+
  next-token 2dup decimal-digits? 0= if ?name else 2drop then
  here-token part+  s" )" stands-for part+ ;
: priority-given ( "priority" "instance" "name" -- )
  priority-piece  s" instance" ahead? 0=
  s" the word 'instance' stands behind a priority" ?refuse
  unnamed command+ instance-name ;
: variables ( -- ) unnamed in-variables rd rd-phase ! ;
: ?header ( -- )
  ?open in-header? 0= s" ':=' stands once, behind a declaration's statement" ?refuse ;
\ One value or none is on the stack, else the first is one too many: its place is told.
: ?one-statement ( | T -- | T )
  s" one statement at most stands before this word" 1 ?at-most ;
: bracketed+ ( p v -- p )   \ ( v )
  swap s" (" stands-for part+ swap alone part+ s" )" stands-for part+ ;
: statement+ ( p T -- )
  rd rd-form @ of-pattern = if bracketed+ else typed then drop ;
: statement-taken ( | T -- )
  variables-taken ?one-statement  values if rd rd-command @ swap statement+ then ;
: ?value-here ( -- )
  rd rd-record @ s" the fields of a structure stand behind where" ?refuse
  rd rd-form @ of-actions = s" '←' and actions stand behind this type" ?refuse ;
: assigned ( | T -- )   \ :=
  ?value-here ?header statement-taken here-token command+ in-body rd rd-phase ! ;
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
: namespace-named ( "name" -- ) act+ block-named ;
: names-heading ( c-addr u -- )
  ?closed none-taken command-new stands-for command+ ;
: names-command ( "name" -- )   \ headed as open[ is: for the comparison both are one form
  the-token names-heading  name-token 2drop here-token command+ command-done ;
: opened-one ( "name" -- ) act+ names-command  the-token open-noted ;
\ open[ A ] only[ b c ]: these names of A.
: some-of ( "names ]" -- )
  s" (" stands-for wrapped names-to s" )" stands-for part+ command+ ;
\ open[ A ] hiding[ b c ]: all but these.
: all-but ( "names ]" -- )
  s" hiding" stands-for command+ level-max closed whole names-to command+ ;
: bracketed-heading ( "names ]" -- )   \ the word is Lean's with a bracket behind it
  the-token 1- names-heading  level-max closed whole names-to command+ ;
: names-all ( "names ]" -- ) bracketed-heading command-done ;
\ (What open[ ] and open-scoped[ ] have between their brackets was read as names. Behind
\ only[ ] and hiding[ ] Lean opens no signs for the command behind `in`.)
: opened-all ( "names ]" -- )   \ open[ and export[
  act+ bracketed-heading
  s" only[" ahead? if some-of else
  s" hiding[" ahead? if all-but else [: 2@ open-noted ;] variables-each then then
  command-done ;
: scoped-all ( "names ]" -- )   \ open-scoped[
  act+
  s" open" names-heading  s" scoped" stands-for level-max closed whole swap part+
  names-to command+  [: 2@ scoped-noted ;] variables-each  command-done ;
: option-set ( "name" "value" -- )   \ set_option
  heading here-place drop named-only act-at  name-token 2drop here-token command+
  next-token nip 0= s" a value stands behind the option's name" ?refuse
  here-token command+ command-done ;
\ attribute[ simp ] a b end attribute
: attribute-given ( "attributes ]" "names" -- )
  the-token 1- 2dup names-heading own-name!
  s" [" stands-for wrapped attributes-to command+
  begin next-token 2dup s" end" lfa-token= 0= while ?name here-token command+ repeat
  2drop  name-token ?own-end command-done ;
\ alias[ a _ ] := ' h end alias: names for both directions.
: next-alias ( c-addr u p flag -- p' true )   \ flag: one stands before it
  2>r ?name 2r> if comma part+ then here-token part+ true ;
: alias-names ( "names ]" -- p )   \ ⟨a, b⟩
  s" ⟨" stands-for wrapped false
  begin next-token 2dup s" ]" lfa-token= 0= while
    2swap next-alias repeat
  2drop drop s" ⟩" stands-for part+ ;
: aliases ( "names ]" -- )
  the-token 1- 2dup names-heading own-name!  in-header rd rd-phase !
  alias-names command+ ;

\ (A structure can end without fields, opaque without a value: the header is all.)
: header-ends? ( -- flag )
  rd rd-record @ 0<> rd rd-valueless @ or in-header? and ;
: name-ended ( "name" -- ) name-token ?own-end command-done ;
: all-taken ( | v -- )   \ the last value, or what else stands before `end`
  header-ends? if ?header statement-taken exit then  ?in-body
  rd rd-phase @ in-variables = if variables-taken ?no-value else value-taken then ;
: ended-already? ( -- flag ) rd rd-phase @ in-end = ;
: declaration-ended ( | v "name" -- )
  true rd rd-closing !
  ended-already? if s" only 'end' stands here" 0 ?at-most else all-taken then
  name-ended ;
text-close
base !   \ the BASE this file was loaded with
