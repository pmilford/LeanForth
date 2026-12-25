\ The Lean runtime's word lists, its checking switch and its table of inline forms
\ (docs/design/TRANSLATION_ROUTE.md, sections 3 and 4; docs/development/RUNTIME.md).
\ Untrusted, like all of src/rt: a fault here makes a computation wrong, never a proof
\ accepted.
\
\ Word lists. lf-rt holds the runtime word set, the boundary that emitted code calls
\ (Lean's C name without lean_, with - for _: lean_nat_add is nat-add); lf-rt-private its
\ helpers; lf-rt-inline, for each word of the inline table, an immediate word of the same
\ name that compiles the word's body in place; lf-rt-forms the forms switched before
\ loading (below). No runtime word list is left in the search
\ order (the runtime's names, floor, fabs, append, ..., would hide Forth's and the
\ library's in files loaded later): src/rt's files open with rt-open, and emitted code and
\ tests put lf-rt in the search order themselves (lf-rt order+). Nothing in src searches
\ lf-rt-inline but the bodies of entries: compiled Lean code gets a body in place from
\ COMPILE, ("In place" below, Gforth 1.0). Both forms come from one text, resolved in one
\ search order, and tests/rt/inline.fs runs each against its reference on edge and random
\ values.
\
\ The checking variant. Defining lf-rt-check (any word) before the runtime loads makes
\ rt-checking true: then the words marked ?ck NAME compile the check NAME (tags, counts,
\ bounds; freed objects poisoned and never reused, src/rt/object.fs); otherwise ?ck
\ compiles nothing, so the checks cost nothing. The names and stack effects are the same
\ in both variants.
\
\ Inline table. macro: NAME ( in -- out ) BODY ;macro defines NAME in the current word
\ list as : NAME BODY ; (the reference definition) and, in lf-rt-inline, an immediate NAME
\ that compiles BODY in place: BODY's words are resolved when macro: runs, in the search
\ order the reference is compiled in with lf-rt-inline first (so an entry's body holds
\ the inline forms of the entries it uses), by Gforth's ]] ... [[ (postpone mode); a use
\ compiles the same code whatever the search order where it is used. ?ck NAME in a body
\ is resolved then too. The stack comment is required; its counts of inputs and outputs
\ are kept for the tests. BODY may run over several lines and may hold \ comments (to the
\ line's end), but not ( comments or parsing words. Every entry is kept in a list
\ (rt-macros, macro-next) for the tests. An inline use costs dictionary space as its code
\ does (docs/development/RUNTIME.md: emitted code starts Gforth with a larger
\ dictionary, gforth -m).
\
\ In place. On Gforth 1.0 the reference itself is compiled in place too: its optimizer
\ (opt:) compiles BODY wherever COMPILE, or the text interpreter meets NAME, so the
\ runtime's own words, the kernel bridge and emitted code (src/il/emit.fs) hold the body
\ and not a call, while ' NAME stays the xt of an ordinary word; the form in lf-rt-inline
\ is then a POSTPONE of NAME. On Gforth 0.7.3 all of these call NAME, and only
\ lf-rt-inline compiles in place. What is worth it: a body of up to about six cells, or
\ one that the literal before it folds into (3 ctor-get is lit+ 32 @, fewer cells than the
\ call); a longer one costs each body compiled more than it saves (measured 2026-12-22,
\ RUNTIME.md): it is a word that calls nothing on its usual path (inc, dec, obj-tag).
\ A body in place must not touch what belongs to the word around it: EXIT, the return
\ stack, a loop's index and locals are refused (rt-macro-unsafe).
\
\ Forms, the replaceable boundary. Each entry has one of three forms, chosen before the
\ runtime loads and fixed when its macro: runs: inline (the default: the two definitions
\ above), reference (rt-form-reference NAME: its inline form compiles a call of the
\ reference) and code (xt rt-form-code NAME: NAME is an alias of xt, a Gforth code word or
\ any word of the entry's stack effect, and its inline form compiles a call of it). Every
\ caller compiled afterwards, the runtime's own and emitted code, gets the form, so a
\ replacement loads before the runtime's files (a switch after the entry exists throws
\ rt-form-late); macro-form gives an entry's form (tests/rt/forms.fs).
\
\ Hooks. export-hook NAME makes NAME a DEFER in lf-rt-hooks: the runtime calls it where
\ Lean's C++ calls a function that Lean's own code exports under that C name
\ (lean_stream_of_handle), and a seed's export sets it.
\
\ State: the five word lists and the list of macros, made while loading, read-only after
\ (a hook is set while a seed loads, before the program is sealed).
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
wordlist constant lf-rt-forms
\ The runtime's stand-ins for Lean functions that the C++ runtime calls by their C name
\ but Lean's code defines (io.cpp's extern "C" declarations of an [export]): each a DEFER,
\ set to the export when a seed binds it (decls.fs's rt-bind, review tr-p3b M2).
wordlist constant lf-rt-hooks
\ A runtime file opens with rt-open and closes with rt-close: lf-rt, lf-rt-hooks and
\ lf-rt-private are searched while it loads, and nothing of the runtime once it has
\ loaded.
: rt-open ( -- previous ) lf-rt-hooks order+ lf-rt order+ lf-rt-private module-open ;
: rt-close ( previous -- ) module-close order- order- ;
[then]

rt-open

\ Define NAME, a stand-in for an export of that runtime name, as a DEFER in lf-rt-hooks.
: export-hook ( "name" -- ) get-current lf-rt-hooks set-current defer set-current ;
lf-rt set-current
\ Whether the checking variant is loaded (true when lf-rt-check was defined before
\ loading).
[defined] lf-rt-check constant rt-checking
\ Compile the check NAME in the checking variant; skip NAME otherwise.
: ?ck ( "name" -- ) parse-name rt-checking if evaluate else 2drop then ; immediate
\ The forms of an entry (header) and the refusal of a switch made too late.
0 constant form-inline   1 constant form-reference   2 constant form-code
-4307 constant rt-form-late
-4309 constant rt-macro-unsafe   \ a body that would act on the word it is compiled into
lf-rt-private set-current

begin-structure /macro   \ laid down from the first field to the last, by macro-record
  field: macro-end       \ the end of its text
  field: macro-outs      \ outputs of the stack comment
  field: macro-ins       \ inputs of the stack comment
  field: macro-name#     \ NAME's length
  field: macro-text      \ ": NAME BODY ;" laid down in the dictionary
  field: macro-link      \ the entry made before, 0 for the first
  field: entry-form      \ form-inline, form-reference or form-code (set after)
end-structure
variable macros          \ the newest entry of the inline table

\ The words of a stack comment up to ")", counted before and after "--".
: comment-word ( ins outs after? addr u -- ins outs after? )
  s" --" compare 0= if drop true exit then
  if 1+ true else swap 1+ swap false then ;
: stack-counts ( "comment" -- ins outs )
  parse-name s" (" compare abort" macro: needs a stack comment"
  0 0 false begin parse-name-across dup 0= abort" ) missing"
  2dup s" )" compare while comment-word repeat 2drop drop ;
\ Lay down the body's words, each after one space, up to ;macro; a \ skips its line;
\ ?ck NAME is NAME in the checking variant, else nothing.
: word, ( addr u -- ) s"  " bytes, bytes, ;
\ The words that end the word around a body or use its return stack, loop or locals: the
\ names of a word list, so that they are found as the host finds any name (EXIT or exit).
wordlist constant unsafe-words
: noop-name ( "name" -- ) ['] noop alias ;
: unsafe: ( "name1 .. namen" -- )
  begin parse-name dup while unsafe-words ['] noop-name named-in repeat 2drop ;
s" unsafe: exit ?exit ; recurse >r r> r@ rdrop 2>r 2r> 2r@ 2rdrop n>r nr>" evaluate
s" unsafe: i i' j k unloop leave ?leave {: { >l lp@ lp!" evaluate
: unsafe? ( addr u -- flag ) unsafe-words search-wordlist dup if nip then 0<> ;
: body-check ( "name" -- ) parse-name-across rt-checking if word, else 2drop then ;
: body-word? ( addr u -- flag )
  2dup s" \" compare 0= if 2drop source nip >in ! true exit then
  2dup s" ?ck" compare 0= if 2drop body-check true exit then
  2dup s" ;macro" compare 0= if 2drop false exit then
  2dup unsafe? rt-macro-unsafe and throw word, true ;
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
  here align here >r , , , , , macros @ , form-inline , r> dup macros ! ;

lf-rt set-current
\ An entry of the inline table and its parts, for the tests.
: rt-macros ( -- entry|0 ) macros @ ;
: macro-next ( entry -- entry'|0 ) macro-link @ ;
: macro-name ( entry -- addr u ) dup macro-text @ 2 chars + swap macro-name# @ ;
lf-rt-private set-current
\ The form switched for NAME before loading: inline (xt 0), reference (0) or code (xt).
: form-of ( addr u -- xt form )
  lf-rt-forms search-wordlist 0= if 0 form-inline exit then
  execute ?dup if form-code exit then 0 form-reference ;
\ NAME's reference in the current word list: its text, or an alias of its code word.
: alias-text ( name-addr name-u -- addr u )
  here s" alias " bytes, -rot bytes, here over - ;
: reference, ( xt entry -- )
  dup entry-form @ form-code = if macro-name alias-text evaluate exit then
  nip dup macro-text @ swap macro-length evaluate ;
\ NAME's inline form in lf-rt-inline, defined now: its body; or its reference, which is a
\ call, or on Gforth 1.0 the body in place.
: inline-text ( body-addr body-u name-addr name-u -- addr u ) here {: start :}
  s" : " bytes, bytes, s"  ]] " bytes, bytes, s"  [[ ; immediate" bytes,
  start here over - ;
: inline-body ( entry -- addr u )
  [undefined] opt: [if] dup entry-form @ form-inline = if macro-body exit then [then]
  macro-name ;
\ The reference just defined, compiled in place from now on (Gforth 1.0, header).
[defined] opt: [if]
: in-place-text ( body-addr body-u -- addr u ) here {: start :}
  s" opt: drop ]] " bytes, bytes, s"  [[ ;" bytes, start here over - ;
: in-place ( entry -- ) dup entry-form @ form-inline = if
  macro-body in-place-text evaluate else drop then ;
[else]
: in-place ( entry -- ) drop ;
[then]
: inline-entry ( entry -- ) dup inline-body rot macro-name inline-text
  lf-rt-inline order+ lf-rt-inline evaluate-in order- ;
lf-rt set-current
: macro-arity ( entry -- ins outs ) macro-outs cell-pair@ swap ;
: macro-form ( entry -- form ) entry-form @ ;
\ Define NAME and its inline form from one text, in NAME's form (header).
: macro: ( "name" "comment" "body" -- )
  align here parse-name tuck name, stack-counts body, s"  ;" bytes, macro-record
  dup macro-name form-of 2 pick entry-form ! over reference, dup in-place inline-entry ;
\ Switch NAME's form before the runtime loads (header): to its reference, or to xt.
: rt-form ( x "name" -- )
  parse-name 2dup lf-rt search-wordlist if drop rt-form-late throw then
  lf-rt-forms ['] constant named-in ;
: rt-form-reference ( "name" -- ) 0 rt-form ;
: rt-form-code ( xt "name" -- ) rt-form ;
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
