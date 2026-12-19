\ The Lean runtime's word lists, its checking switch and its table of inline forms
\ (docs/design/TRANSLATION_ROUTE.md, sections 3 and 4; docs/development/RUNTIME.md).
\ Untrusted, like all of src/rt: a fault here makes a computation wrong, never a proof
\ accepted.
\
\ Word lists. lf-rt holds the runtime word set, the boundary that emitted code calls
\ (Lean's C name without lean_, with - for _: lean_nat_add is nat-add); lf-rt-private its
\ helpers; lf-rt-inline, for each word of the inline table, an immediate word of the same
\ name that compiles the word's body in place. No runtime word list is left in the search
\ order (the runtime's names, floor, fabs, append, ..., would hide Forth's and the
\ library's in files loaded later): src/rt's files open with rt-open, and emitted code and
\ tests put lf-rt in the search order themselves (lf-rt order+), with lf-rt-inline before
\ it for the inline forms; the same text is then compiled, so the two forms agree by
\ construction, and tests/rt/inline.fs runs each against its reference on random values.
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
\ A runtime file opens with rt-open and closes with rt-close: lf-rt and lf-rt-private are
\ searched while it loads, and nothing of the runtime once it has loaded.
: rt-open ( -- previous ) lf-rt order+ lf-rt-private module-open ;
: rt-close ( previous -- ) module-close order- ;
[then]

rt-open

begin-structure /macro   \ laid down from the first field to the last, by macro-record
  field: macro-end       \ the end of its text
  field: macro-outs      \ outputs of the stack comment
  field: macro-ins       \ inputs of the stack comment
  field: macro-name#     \ NAME's length
  field: macro-text      \ ": NAME BODY ;" laid down in the dictionary
  field: macro-link      \ the entry made before, 0 for the first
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
\ The length of an entry's text.
: macro-length ( entry -- u ) dup macro-end @ swap macro-text @ - ;
\ The body within an entry's text: after ": NAME", before " ;".
: macro-body ( entry -- addr u )
  dup macro-text @ over macro-name# @ 2 + chars + swap
  dup macro-length swap macro-name# @ - 4 - ;
: macro-record ( start name# ins outs -- entry )
  here align here >r , , , , , macros @ , r> dup macros ! ;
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
: inline-text ( name-addr name-u -- addr u )
  here s" inline-form, " bytes, -rot bytes, here over - ;
: inline-entry ( entry -- )
  get-current lf-rt-inline set-current swap dup macro-body rot macro-name inline-text
  lf-rt-private order+ evaluate order- set-current ;
lf-rt set-current
: macro-arity ( entry -- ins outs ) dup macro-ins @ swap macro-outs @ ;
\ Define NAME and its inline form from one text (header).
: macro: ( "name" "comment" "body" -- )
  align here parse-name tuck name, stack-counts body, s"  ;" bytes, macro-record
  dup macro-text @ over macro-length evaluate inline-entry ;
lf-rt-private set-current

\ ---- Generated entries: one template text, many words (fixed widths, floats, arities).
lf-rt set-current
-4306 constant rt-gen-long   \ an expanded template longer than its buffer
lf-rt-private set-current
512 constant #gen
create gen-text #gen chars allot   \ the expanded text, made and evaluated while loading
2variable gen-a                   \ what ~ stands for
2variable gen-b                   \ what ^ stands for
\ Where u characters go after the first n, refused when they do not fit.
: gen-at ( n u -- addr ) over + #gen u> rt-gen-long and throw gen-text + ;
: gen+ ( n addr u -- n' ) rot 2dup + >r over gen-at swap move r> ;
: gen-char+ ( n c -- n' ) over 1 gen-at c! 1+ ;
: subst ( n c -- n' )
  dup [char] ~ = if drop gen-a 2@ gen+ exit then
  dup [char] ^ = if drop gen-b 2@ gen+ exit then gen-char+ ;
: expand ( n addr u -- n' ) bounds ?do i c@ subst loop ;
lf-rt set-current
\ Set what ~ and ^ stand for in the next templates (the texts must stay while loading).
: gen-names ( a u b u -- ) gen-b 2! gen-a 2! ;
\ The template's text, ~ and ^ replaced, evaluated.
: gen ( addr u -- ) 0 -rot expand gen-text swap evaluate ;
\ The template "NAME ( in -- out ) BODY", ~ and ^ replaced, as an entry of the inline
\ table.
: gen-macro ( addr u -- )
  0 s" macro: " gen+ -rot expand s"  ;macro" gen+ gen-text swap evaluate ;
lf-rt-private set-current
: gen-one ( x addr u -- false ) gen-macro drop false ;
lf-rt set-current
\ Every template of a table of texts.fs (texts-begin ... texts-end) as gen-macro's entry.
: gen-table ( table -- ) 0 ['] gen-one rot texts-find drop ;
lf-rt-private set-current

rt-close
base !
