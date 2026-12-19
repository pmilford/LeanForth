\ The program image's answers to the runtime's interpreter exports (src/rt/interp.fs):
\ what Lean's executable answers from its symbol table, this answers from the
\ declarations the seeds compiled (decls.fs's lean-decls). Untrusted.
\
\ name-string ( n escape -- s ) the text of the Lean name n (borrowed) as the image's
\ own Lean.Name.toString makes it (escape 1: «» where Lean's toString puts them, the
\ form of the seed's names; escape 0: plain, as Lean's C++ prints a name); a THROW
\ of rt-no-interpreter, with a message, when the image has no compiled
\ Lean.Name.toString (no Init). compiled-constant ( n -- v true | false ) the value of
\ the constant named n (a closed term computed first, emit.fs's constant-value), unboxed
\ as its cell holds it; false when the image compiled no constant of that name.
\ compiled-function ( n -- xt true | false ) the code of n._boxed when the image
\ compiled it, else of n (as Lean's lookup_symbol prefers the boxed symbol), for a
\ closure (pap's form); false when it compiled neither as a function.
\ src/load/run.fs sets the hooks to them, with decls.fs's init-symbol?.
\
\ State: none (the image's tables, read-only once sealed). Example (tests/il/il.fs has
\ the tests, on a stand-in toString), with Init's seed loaded: the Name Nat.add is
\ compiled.
\   0 s" Nat" mk-string name-mk-str s" add" mk-string name-mk-str
\   dup compiled-function nip .  0 name-string string-text type   \ prints: -1 Nat.add

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/bounds.fs
require ./il.fs
require ./decls.fs
require ./emit.fs

lf-il-private module-open
rt-needs inc dec mk-string string-append string-text rt-no-interpreter
\ The xt of a declaration compiled as a function (info-function), when one is.
: function-xt ( c-addr u -- xt true | false ) info-find dup 0= if exit then
  dup info-kind @ info-function = if info-xt @ true exit then drop false ;
: need-function ( c-addr u -- xt ) 2dup function-xt if nip nip exit then
  s" leanforth: the image has no compiled " err-labelled [rt] rt-no-interpreter throw ;
\ A constant's value, when info is a constant's.
: constant-of ( info|0 -- v true | false ) dup 0= if exit then
  dup info-kind @ info-constant = if constant-value true exit then drop false ;
\ c-addr u with "._boxed" (Lean's mkBoxedName) at its end, tried first, then without.
: boxed-first ( c-addr u -- xt true | false )
  2dup function-xt if nip nip true exit then 7 - function-xt ;
lf-il set-current
: name-string ( n escape -- s )
  over [rt] inc s" Lean.Name.toString" need-function execute ;
lf-il-private set-current
\ The text of n's boxed name, made by the Lean strings it is kept in.
: boxed-name ( n -- s ) 1 name-string s" ._boxed" [rt] mk-string
  tuck [rt] string-append swap [rt] dec ;
\ xt ( c-addr u -- x... ) run on the text of the Lean string s, then s given back.
: with-text ( s xt -- x... ) swap dup >r [rt] string-text rot execute r> [rt] dec ;
: constant-text ( c-addr u -- v true | false ) info-find constant-of ;
lf-il set-current
: compiled-constant ( n -- v true | false ) 1 name-string ['] constant-text with-text ;
: compiled-function ( n -- xt true | false ) boxed-name ['] boxed-first with-text ;
module-close
base !   \ the BASE this file was loaded with
