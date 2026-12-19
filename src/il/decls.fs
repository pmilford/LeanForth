\ The table of compiled Lean declarations and the runtime word set as the
\ emitter sees them (docs/design/TRANSLATION_ROUTE.md, section 4).
\ Untrusted.
\
\ Three word lists, all case-sensitive (Lean's names are):
\ - lean-code: a Lean function compiled to a Forth word of its own name
\   ( arg1 .. argn -- result ), or a constant's cell ( -- a-addr ), so
\   that Gforth's backtraces and SEE show Lean's names;
\ - lean-decls: one /lean-info record per declaration, by name: what kind
\   it is, the xt a call compiles, its arity, a constant's cell and
\   initialiser, its init facts and its signature for run;
\ - lf-rt: the runtime word set, P1's src/rt/ (made empty here when no
\   runtime is loaded yet); lf-rt-missing: a counted not-yet word for each
\   runtime word the emitter asked for and lf-rt lacks, which THROWs
\   rt-missing-throw naming the word when it runs.
\
\ info-find ( c-addr u -- info | 0 ) the record of a name; info-make
\ ( c-addr u -- info ) finds it or makes an empty one (kind info-none).
\ rt-need ( c-addr u -- ) makes the not-yet word of a name lf-rt lacks;
\ it creates a word, so it runs only between definitions, never while a
\ body is compiled. rt-xt ( c-addr u -- xt imm? ) the runtime word of a
\ name, or its not-yet word (a use counted), or a THROW of
\ rt-unknown-throw when rt-need never named it: imm? is true for an
\ immediate (inline) word, which a caller executes instead of
\ compiling. rt-callable ( c-addr u -- xt ) an xt that runs it, for
\ callers outside compiled code; `rt: NAME RUNTIME` defines NAME as a
\ word that runs it (load.fs, run.fs). rt-name ( c-addr u buf -- buf u' )
\ the runtime word's name for a C function name, by the naming rule of
\ the design: `lean_` dropped, each `_` a `-` (lean_nat_add: nat-add),
\ made in the caller's buffer of 255 bytes. rt-missing ( -- names uses ) the
\ count of distinct missing words and of compiled uses of them;
\ rt-missing-each ( xt -- ) runs xt ( c-addr u uses -- ) on each.
\
\ Example: a missing runtime word is made once and counted per use.
\   create buf 255 allot
\   s" lean_no_such" buf rt-name 2dup rt-need rt-xt 2drop  s" no-such" rt-xt 2drop
\   rt-missing . .   \ prints: 2 1  (when no other word is missing)
\
\ State: the word lists and their records (a not-yet word counts its own
\ uses), which grow as declarations are compiled; one task loads at a time.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ./il.fs

[undefined] lf-rt [if] table constant lf-rt [then]
lf-il-private module-open
lf-il set-current
table constant lean-code
table constant lean-decls
table constant lf-rt-missing
\ Kinds of a declaration.
0 constant info-none      \ named, not compiled yet (a forward use or an init fact)
1 constant info-function
2 constant info-constant
3 constant info-extern
4 constant info-failed    \ its body did not compile; a call THROWs
begin-structure /lean-info
  field: info-kind
  field: info-xt       \ what a call compiles: the code, a forward word, the runtime word
  field: info-imm      \ extern: the runtime word is immediate
  field: info-arity
  field: info-cell     \ constant: its value cell
  field: info-thunk    \ constant: the word that computes it
  field: info-initfn   \ the info of its init function (an N fact), or 0
  field: info-io       \ an IO Unit init declaration (N fact without a function)
  field: info-sig      \ the signature for run (counted text), or 0
  field: info-obj      \ its result is an object (a constant's value is marked persistent)
  field: info-skip     \ extern: bit i set when parameter i is erased (not passed, as in C)
  field: info-name     \ its name (counted text in the dictionary)
end-structure
-4310 constant rt-missing-throw
-4311 constant decl-failed-throw
-4312 constant rt-unknown-throw   \ a runtime word nobody passed to rt-need: an emitter error
lf-il-private set-current
\ Define a word of name c-addr u in wid with xt ( -- ) of a defining word.
: named-in ( c-addr u wid xt -- ) get-current >r swap set-current >r nextname r> execute
  r> set-current ;
: info-body ( xt -- info ) >body ;
lf-il set-current
\ The record of a declaration's name; found or made.
: info-find ( c-addr u -- info | 0 ) lean-decls search-wordlist if info-body else 0 then ;
: info-make ( c-addr u -- info )
  2dup info-find ?dup if nip nip exit then
  2dup lean-decls ['] create named-in here /lean-info allot dup /lean-info erase
  >r here r@ info-name ! dup , here swap dup allot move align r> ;
\ A record's name.
: info-name@ ( info -- c-addr u ) info-name @ dup cell+ swap @ ;

\ ---- the runtime word set
lf-il-private set-current
: rt-byte ( c -- c' ) dup [char] _ = if drop [char] - then ;
: lean-prefixed? ( c-addr u -- flag ) 5 min s" lean_" compare 0= ;
\ For rt-missing-each: one not-yet word's name and uses given to xt.
: each-missing ( xt nt -- xt true ) name>interpret >body dup cell+ count rot @ 3 pick execute true ;
lf-il set-current
\ The runtime word's name of a C function's name, made in buf (255 bytes).
: rt-name ( c-addr u buf -- buf u' )
  >r 2dup lean-prefixed? if 5 /string then 255 min tuck r@ swap move r> swap
  2dup bounds ?do i c@ rt-byte i c! loop ;
lf-il-private set-current
\ A not-yet word: its use count, then its name.
\ On standard error, so that a run's output stays its result.
: not-yet ( body -- )
  s" runtime word not yet written: " stderr write-file drop cell+ count stderr write-line drop
  rt-missing-throw throw ;
: missing-make ( c-addr u -- xt )
  2dup lf-rt-missing ['] create named-in 0 , dup c, here swap dup allot move align
  latestxt does> not-yet ;
\ The not-yet word of a name, one more use counted.
: missing-xt ( c-addr u -- xt )
  lf-rt-missing search-wordlist 0= if rt-unknown-throw throw then 1 over >body +! ;
: sum-missing ( names uses nt -- names' uses' true ) name>interpret >body @ + swap 1+ swap true ;
lf-il set-current
\ Make the not-yet word of a runtime word's name when lf-rt lacks it.
: rt-need ( c-addr u -- )
  2dup lf-rt search-wordlist if drop 2drop exit then
  2dup lf-rt-missing search-wordlist if drop 2drop exit then missing-make drop ;
\ The runtime word of a name, or its not-yet word with a use counted.
: rt-xt ( c-addr u -- xt imm? )
  2dup lf-rt search-wordlist ?dup if 2swap 2drop 1 = exit then missing-xt false ;
\ An xt that runs the runtime word of a name: the word itself, or for an
\ immediate (inline) one a nameless word that it compiled. It may make
\ words, so it runs only between definitions.
: rt-callable ( c-addr u -- xt ) 2dup rt-need rt-xt if >r :noname r> execute postpone ; then ;
\ Define NAME as a word that runs the runtime word RUNTIME (inlined when it
\ is immediate), for Forth code that calls the runtime (load.fs, run.fs).
: rt: ( "name" "runtime" -- )
  >in @ parse-name 2drop parse-name rt-need >in ! : parse-name rt-xt if execute else compile, then
  postpone ; ;
\ The missing runtime words: how many, and their compiled uses; each one.
: rt-missing ( -- names uses ) 0 0 ['] sum-missing lf-rt-missing traverse-wordlist ;
: rt-missing-each ( xt -- ) ['] each-missing lf-rt-missing traverse-wordlist drop ;
module-close
base !   \ the BASE this file was loaded with
