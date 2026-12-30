\ The statement of each accepted declaration as the kernel judged it, in the report of
\ bin/leanforth warm (docs/user/WARM.md): member `checked` of the declaration's line. So
\ who asks can see that an attempt proved something else under the name that was expected.
\ Written by the process that checked and ran none of the attempt's code, from the terms
\ in the kernel's own store.
\
\   statement        the type, printed by Lean's own printer for terms without notations
\                    (bridge/print.fs), for people. The kernel has no names of variables,
\                    so they are x, x_1 .. Left out when it is longer than shown-most
\   statementSha256  what to compare: bridge/term-sum.fs's sum of it
\   valueSha256      the same of the value of a definition
\   ofThisFile       the constants in the statement that the file declares itself: what
\                    they mean is the attempt's word
\
\ State: none.

base @ decimal
require ./statement.fs
require ./hidden.fs           \ constants-used
require ../bridge/print.fs    \ expr-dbg-to-string
require ../bridge/read-back.fs
require ../bridge/term-sum.fs
require ../bridge/units-check.fs
require ../lib/sha256.fs

bridge-open
20000 constant shown-most   \ of term-size
: j-sum ( key-addr key-u -- )
  {: | hex[ 64 chars ] :}  term-digest hex[ sha256-hex  hex[ 64 2swap j-text ;
: j-shown ( e -- )
  expr-dbg-to-string dup string-text s" statement" j-text  dec ;
: j-type ( e -- )
  dup term-sum ?room s" statementSha256" j-sum
  term-size shown-most > if drop else j-shown then ;
: j-own ( e -- )
  s" ofThisFile" jw jw-key jw jw-open-array  counted constants-used
  dup [: ( name -- ) dup units-own? if shown jw jw-string else drop then ;] array-each
  dec  jw jw-close-array ;
: j-statement-of ( decl -- )
  lf-idecl-type @ read-closed  dup j-type  dup j-own  dec ;
: definition? ( d -- flag ) ks-owner cinfo-kind kind-defn = ;
: j-value ( decl -- )
  lf-idecl-value @ read-closed  dup term-sum ?room  dec  s" valueSha256" j-sum ;
: j-judged ( d -- )
  s" checked" jw jw-key jw jw-open-object
  dup lf-input-decl j-statement-of
  dup definition? if lf-input-decl j-value else drop then  jw jw-close-object ;
:noname ( d -- ) dup j-said  el el-warm @ if j-judged else drop then ; is j-statement
bridge-close
base !
