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
\   runtime is loaded yet), and lf-rt-hooks, the runtime's stand-ins (DEFERs)
\   for the Lean functions that the C++ runtime calls by an exported C name;
\   lf-rt-missing: a counted not-yet word for each runtime word the emitter
\   asked for and lf-rt lacks, which THROWs rt-missing-throw naming the word
\   when it runs.
\
\ info-find ( c-addr u -- info | 0 ) the record of a name; info-make
\ ( c-addr u -- info ) finds it or makes an empty one (kind info-none).
\ rt-need ( c-addr u -- ) makes the not-yet word of a name lf-rt lacks;
\ it creates a word, so it runs only between definitions, never while a
\ body is compiled. rt-xt ( c-addr u -- xt imm? ) the runtime word of a
\ name, or its not-yet word (a use counted), or a THROW of
\ rt-unknown-throw when rt-need never named it: imm? is true for an
\ immediate word (lf-rt has none now), which a caller executes instead of
\ compiling. rt-callable ( c-addr u -- xt ) an xt that runs it, for
\ callers outside compiled code. Forth code that calls the runtime
\ (load.fs, run.fs) names the words it uses with `rt-needs NAME...`
\ (between definitions) and calls each as `[rt] NAME` inside a definition,
\ which compiles it, or runs an immediate one in place. rt-name ( c-addr u buf -- buf u' )
\ the runtime word's name for a C function name, by the naming rule of
\ the design: `lean_` dropped, each `_` a `-` (lean_nat_add: nat-add),
\ made in the caller's buffer of 255 bytes (false for a longer one).
\ rt-bind ( xt c-addr u -- n ) makes a Lean function exported under a C name
\ (the seed's X record) the runtime word of that name, by Lean's rule that the
\ export defines the C name (review tr-p3b M2): a hook of the name is set to xt
\ (DEFER!), else its not-yet word runs xt from then on and no longer counts as
\ missing (bind-bound); a word of lf-rt's own of that name is a second
\ definition, which stays and is reported (bind-shadowed, for the caller's
\ count and list); a sealed program binds nothing (bind-sealed).
\ rt-missing ( -- names uses ) the count of distinct missing words and of
\ compiled uses of them; rt-missing-each ( xt -- ) runs xt ( uses c-addr u
\ -- ) on each; rt-last-missing ( -- c-addr u ) the name of the not-yet word
\ that ran last in this task, for a caller's message on rt-missing-throw ("" when
\ none ran). lean-code-seal ( -- ) seals the compiled program
\ (lean-code-sealed? ( -- flag )): emit.fs compiles nothing more.
\ init-symbol-add ( c-addr u n -- flag ) keeps c-addr u as the C symbol of a module
\ initialiser, n init-held when the image holds it (the seed's I record), init-cut when
\ its seed cut it (a P record, dump_ir --reached): false, nothing kept, when the image
\ knows the symbol already or is sealed; init-symbol? ( c-addr u -- n ) n or 0 for one
\ it does not know (lean_run_mod_init_core's lookup, src/rt/interp.fs's image-init?).
\
\ Example: a missing runtime word is made once and counted per use.
\   create buf 255 allot
\   s" lean_no_such" buf rt-name drop 2dup rt-need rt-xt 2drop  s" no-such" rt-xt 2drop
\   rt-missing . .   \ prints: 2 1  (when no other word is missing)
\
\ State: the word lists and their records (a not-yet word counts its own
\ uses), which grow as declarations are compiled; one task loads at a time,
\ before the seal, and no declaration is added after it: emit.fs's emit-decl and
\ emit-forward, load.fs's load-seed and load-init and rt-bind refuse then. A body declared
\ before it is still compiled at its first use, by the one task that runs (stubs.fs). The
\ not-yet word that ran last is a member of the task's context (lib/context.fs).

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/bounds.fs
require ../lib/bytes.fs
require ../lib/context.fs
require ./il.fs

[undefined] lf-rt [if] table constant lf-rt [then]
[undefined] lf-rt-hooks [if] table constant lf-rt-hooks [then]
lf-il-private module-open
lf-il set-current
table constant lean-code
table constant lean-decls
table constant lf-rt-missing
table constant lean-inits   \ the C symbols of the image's module initialisers
\ Kinds of a declaration.
0 constant info-none      \ named, not compiled yet (a forward use or an init fact)
1 constant info-function
2 constant info-constant
3 constant info-extern
4 constant info-failed    \ its body did not compile; a call THROWs
\ No declaration has the name (program.fs): a call runs info-thunk ( info -- ): a THROW.
5 constant info-missing
begin-structure /lean-info
  field: info-kind
  field: info-xt       \ what a call compiles: the code, a forward word, the runtime word
  field: info-imm      \ extern: the runtime word is immediate
  field: info-arity
  field: info-cell     \ constant: its value cell
  field: info-thunk    \ constant: the word that computes it
  field: info-initfn   \ the info of its init function (an N fact), or 0
  field: info-io       \ an IO Unit init declaration (N fact without a function)
  field: info-sig      \ the signature for run (cell-counted text), or 0
  field: info-obj      \ its result is an object (a constant's value is marked persistent)
  field: info-lazy     \ constant: 0, or how its first read computes it (emit.fs's lazy-)
  field: info-skip     \ extern: bit i set when parameter i is erased or void (not in C)
  field: info-voids    \ function: its trailing void parameters (not in its C call),
                       \ -1 when a void one comes before another (never bound)
  field: info-name     \ its name (cell-counted text in the dictionary)
  field: info-declared \ its F or E record was read (a second is refused)
  \ Of a run's program (program.fs; 0 in the image): its Lean.IR.Decl object, and the
  \ environment it was found in, counted, until it is compiled.
  field: info-decl  field: info-env
  field: info-own      \ made while interpreter.prefer_native was false (its callees too)
  field: info-maker    \ of a body not compiled yet: the word that does it (stubs.fs)
  \ Of a seed's body (load.fs): the source it is read from again, and its F record's
  \ offset there, a double, and hash.
  field: info-source  2 cells +field info-at  field: info-hash
end-structure
-4410 constant rt-missing-throw
-4411 constant decl-failed-throw
\ A runtime word nobody passed to rt-need: an emitter error.
-4412 constant rt-unknown-throw
-4413 constant ir-refused-throw   \ a declaration's IR is malformed or has no words
lf-il-private set-current
: info-body ( xt -- info ) >body ;
\ A runtime word of a name: lf-rt's own, else a hook.
: rt-search ( c-addr u -- xt n | 0 )
  2dup lf-rt search-wordlist ?dup if 2swap 2drop exit then lf-rt-hooks search-wordlist ;
lf-il set-current
\ The compiled program is the process's image, as Lean's native code is
\ (docs/design/TRANSLATION_ROUTE.md, amendment of 2026-12-19): loaded before
\ any run, then sealed: no declaration is added afterwards (emit.fs refuses it).
\ What is still written then, by the one task that runs compiled code: a body compiled
\ at its first use (stubs.fs), a closed term's value (emit.fs), and the record of a name
\ that the seeds' index has (ADR 0036), made when it is first asked for.
lf-il-private set-current
begin-structure /image
  field: image-sealed
  field: image-index   \ the seeds' index (seed-index.fs) that info-find asks, or 0
end-structure
create image /image allot  image /image erase
lf-il set-current
: lean-code-seal ( -- ) true image image-sealed ! ;
: lean-code-sealed? ( -- flag ) image image-sealed @ ;
\ The record of a declaration's name; found or made, or made from the seeds' index
\ (load-indexed.fs's word). info-lay: a new empty record in no table, for a run's program.
defer index-asked ( c-addr u index -- info | 0 )
: info-find ( c-addr u -- info | 0 )
  2dup lean-decls search-wordlist if info-body nip nip exit then
  image image-index @ ?dup if index-asked else 2drop 0 then ;
: info-lay ( c-addr u -- info ) align here /lean-info allot dup /lean-info erase
  here over info-name ! -rot cell-counted, ;
: info-new ( c-addr u -- info ) 2dup lean-decls ['] create named-in info-lay ;
: info-make ( c-addr u -- info ) 2dup info-find ?dup if nip nip exit then info-new ;
\ A record's name.
: info-name@ ( info -- c-addr u ) info-name @ cell-count ;
1 constant init-held  -1 constant init-cut
: init-symbol? ( c-addr u -- n ) lean-inits search-wordlist if execute else 0 then ;
: init-symbol-add ( c-addr u n -- flag ) {: c u n :} c u init-symbol? lean-code-sealed? or
  if false exit then n c u lean-inits ['] constant named-in true ;

\ ---- the runtime word set
lf-il-private set-current
: rt-byte ( c -- c' ) dup [char] _ = if drop [char] - then ;
: lean-prefixed? ( c-addr u -- flag ) 5 min s" lean_" compare 0= ;
\ A not-yet word's body when it is still missing (no export bound to it).
: unbound ( nt -- body flag ) name>interpret >body dup cell+ @ 0= ;
\ A not-yet word's name and uses; for rt-missing-each, given to xt.
: missing@ ( body -- uses c-addr u ) dup @ swap 2 cells + count ;
: each-missing ( xt nt -- xt true )
  unbound if over >r missing@ r> execute else drop then true ;
\ C's name without lean_; each _ a -, in place.
: unprefixed ( c-addr u -- c-addr' u' ) 2dup lean-prefixed? if 5 /string then ;
: dashes ( c-addr u -- ) bounds ?do i c@ rt-byte i c! loop ;
lf-il set-current
\ The runtime word's name of a C function's name, made in buf (255 bytes);
\ false for a name longer than that (never cut short: two names would meet).
: rt-name ( c-addr u buf -- buf u' true | false )
  >r unprefixed dup 255 u> if r> drop 2drop false exit then
  tuck r@ swap move r> swap 2dup dashes true ;
lf-il-private set-current
\ The body of the not-yet word that ran last in this task, or 0.
1 cells context-record: missing-last
\ A not-yet word: its use count, the xt of a Lean function exported under
\ its C name (0 until rt-bind gives one), then its name. Its message goes to
\ standard error, so that a run's output stays its result.
: not-yet ( body -- ) dup missing-last !
  2 cells + count s" runtime word not yet written: " err-labelled rt-missing-throw throw ;
: bound-or-not-yet ( body -- ) dup cell+ @ ?dup if nip execute exit then not-yet ;
: missing-make ( c-addr u -- xt )
  2dup lf-rt-missing ['] create named-in 0 , 0 , counted, align latestxt
  does> bound-or-not-yet ;
\ The not-yet word of a name, one more use counted.
: missing-xt ( c-addr u -- xt )
  lf-rt-missing search-wordlist 0= if rt-unknown-throw throw then 1 over >body +! ;
: sum-missing ( names uses nt -- names' uses' true )
  unbound if @ + swap 1+ swap else drop then true ;
lf-il set-current
\ Make the not-yet word of a runtime word's name when lf-rt lacks it.
: rt-need ( c-addr u -- )
  2dup rt-search if drop 2drop exit then
  2dup lf-rt-missing search-wordlist if drop 2drop exit then missing-make drop ;
\ The runtime word of a name, or its not-yet word with a use counted.
: rt-xt ( c-addr u -- xt imm? )
  2dup rt-search ?dup if 2swap 2drop 1 = exit then missing-xt false ;
\ An xt that runs the runtime word of a name: the word itself, or for an
\ immediate one a nameless word that it compiled. It may make
\ words, so it runs only between definitions.
: rt-callable ( c-addr u -- xt )
  2dup rt-need rt-xt if >r :noname r> execute postpone ; then ;
\ The runtime words named on the rest of the line made ready for [rt].
: rt-needs ( "name"... -- ) begin parse-name dup while rt-need repeat 2drop ;
\ Compile a call of the runtime word NAME, or run it when immediate.
: [rt] ( "name" -- ) parse-name rt-xt if execute else compile, then ; immediate
\ What rt-bind did.
1 constant bind-bound   0 constant bind-sealed   -1 constant bind-shadowed
lf-il-private set-current
\ The not-yet word of a name, made when no body has named it yet, set to run xt.
: missing-set ( xt c-addr u -- )
  2dup rt-need lf-rt-missing search-wordlist drop >body cell+ ! ;
lf-il set-current
\ A Lean function's xt as the runtime word of a C name it is exported under
\ ([export], the seed's X record): a hook set, else the not-yet word set; lf-rt's own
\ word stays, reported; a sealed program binds nothing.
: rt-bind ( xt c-addr u -- n ) lean-code-sealed? if 2drop drop bind-sealed exit then
  2dup lf-rt-hooks search-wordlist if nip nip defer! bind-bound exit then
  2dup lf-rt search-wordlist if drop 2drop drop bind-shadowed exit then
  missing-set bind-bound ;
\ The missing runtime words: how many, and their compiled uses; each one.
: rt-missing ( -- names uses ) 0 0 ['] sum-missing lf-rt-missing traverse-wordlist ;
: rt-missing-each ( xt -- ) ['] each-missing lf-rt-missing traverse-wordlist drop ;
: rt-last-missing ( -- c-addr u ) missing-last @ ?dup if 2 cells + count else 0 0 then ;
module-close
base !   \ the BASE this file was loaded with
