\ The Lean runtime's word lists, its checking switch and its table of inline forms
\ (docs/design/TRANSLATION_ROUTE.md, sections 3 and 4; docs/development/RUNTIME.md).
\ Untrusted, like all of src/rt: a fault here makes a computation wrong, never a proof
\ accepted.
\
\ Word lists. lf-rt holds the runtime word set, the boundary that emitted code calls
\ (Lean's C name without lean_, with - for _: lean_nat_add is nat-add); lf-rt-private its
\ helpers; lf-rt-inline, for each word of the inline table, an immediate word of the same
\ name that compiles the word's body in place. Emitted code that wants the inline forms
\ puts lf-rt-inline before lf-rt in the search order; the same text is then compiled, so
\ the two forms agree by construction, and tests/rt/inline.fs runs each against its
\ reference on random values.
\
\ The checking variant. Defining lf-rt-check (any word) before the runtime loads makes
\ rt-checking true: then the words marked ?ck NAME compile the check NAME (tags, counts,
\ bounds; freed objects poisoned and never reused, src/rt/object.fs); otherwise ?ck
\ compiles nothing, so the checks cost nothing. The names and stack effects are the same
\ in both variants.
\
\ Inline table. macro: NAME ( in -- out ) BODY ;macro defines NAME in the current word
\ list as : NAME BODY ; (the reference definition) and, in lf-rt-inline, an immediate NAME
\ that EVALUATEs BODY. The stack comment is required; its counts of inputs and outputs are
\ kept for the tests. BODY may run over several lines and may hold \ comments (to the
\ line's end), but not ( comments; it must use only public words (lf-rt and Forth's),
\ since it is compiled wherever an inline form is used. Every entry is kept in a list
\ (rt-macros, macro-next) for the tests.
\
\ State: the three word lists and the list of macros, made while loading, read-only after.
\ Requires module.fs, texts.fs (parse-name-across) and bounds.fs (bytes,). Example: a
\ word, its inline form, and the two used in one definition.
\   macro: twice ( n -- 2n ) 2* ;macro
\   : quad ( n -- 4n ) twice [ lf-rt-inline order+ ] twice [ order- ] ;
\   5 quad .  \ prints: 20

base @ decimal
require ../lib/module.fs
require ../lib/texts.fs
require ../lib/bounds.fs

[undefined] lf-rt [if]
wordlist constant lf-rt
wordlist constant lf-rt-private
wordlist constant lf-rt-inline
lf-rt order+
[then]

lf-rt-private module-open

begin-structure /macro
  field: macro-link      \ the entry made before, 0 for the first
  field: macro-ins       \ inputs of the stack comment
  field: macro-outs      \ outputs of the stack comment
  field: macro-text      \ ": NAME BODY ;" laid down in the dictionary
  field: macro-length    \ the text's length in characters
  field: macro-name#     \ NAME's length
end-structure
variable macros          \ the newest entry of the inline table

\ The words of a stack comment up to ")", counted before and after "--".
: comment-word ( ins outs after? addr u -- ins outs after? )
  s" --" compare 0= if drop true exit then
  if 1+ else swap 1+ swap then false ;
: stack-counts ( "comment" -- ins outs )
  parse-name s" (" compare abort" macro: needs a stack comment"
  0 0 false begin parse-name-across dup 0= abort" ) missing"
  2dup s" )" compare while comment-word repeat 2drop drop ;
\ Lay down the body's words, each after one space, up to ;macro; a \ skips its line.
: body-word? ( addr u -- flag )
  2dup s" \" compare 0= if 2drop source nip >in ! true exit then
  2dup s" ;macro" compare 0= if 2drop false exit then
  s"  " bytes, bytes, true ;
: body, ( "body ;macro" -- )
  begin parse-name-across dup 0= abort" ;macro missing" body-word? 0= until ;
: name, ( addr u -- ) s" : " bytes, bytes, ;
\ The text's start and length once its end is laid down.
: text-end ( start -- start u ) s"  ;" bytes, here over - ;
\ The body within an entry's text: after ": NAME", before " ;".
: macro-body ( entry -- addr u )
  dup macro-text @ over macro-name# @ 2 + chars + swap
  dup macro-length @ swap macro-name# @ - 4 - ;
: macro-record ( ins outs start u name# -- entry )
  align here /macro allot >r r@ macro-name# ! r@ macro-length ! r@ macro-text !
  r@ macro-outs ! r@ macro-ins ! macros @ r@ macro-link ! r> dup macros ! ;
: inline-form, ( addr u "name" -- )
  create , , immediate does> dup cell+ @ swap @ evaluate ;

lf-rt set-current
\ Whether the checking variant is loaded (true when lf-rt-check was defined before
\ loading).
[defined] lf-rt-check constant rt-checking
\ Compile the check NAME in the checking variant; skip NAME otherwise.
: ?ck ( "name" -- ) parse-name rt-checking if evaluate else 2drop then ; immediate
\ An entry of the inline table and its parts, for the tests.
: rt-macros ( -- entry|0 ) macros @ ;
: macro-next ( entry -- entry'|0 ) macro-link @ ;
: macro-name ( entry -- addr u ) dup macro-text @ 2 chars + swap macro-name# @ ;
lf-rt-private set-current
\ The inline form of an entry, in lf-rt-inline, made by EVALUATE so that it gets NAME.
: inline-entry ( entry -- )
  get-current >r lf-rt-inline set-current dup macro-body rot macro-name
  here >r s" inline-form, " bytes, bytes, r> here over -
  lf-rt-private order+ evaluate order- r> set-current ;
lf-rt set-current
: macro-arity ( entry -- ins outs ) dup macro-ins @ swap macro-outs @ ;
\ Define NAME and its inline form from one text (header).
: macro: ( "name" "comment" "body" -- )
  parse-name 2>r stack-counts align here 2r@ name, body, text-end
  2r> nip macro-record dup macro-text @ over macro-length @ evaluate inline-entry ;
lf-rt-private set-current

module-close
base !
