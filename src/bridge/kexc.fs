\ Lean 4.35.0's Kernel.Exception (Lean/Environment.lean) and Except as
\ objects, the results the kernel bridge's add path gives Lean's code
\ (bridge/add-decl.fs, kernel-debug.fs), at the seeds' layouts; and the
\ text of an `other` exception, built as the C++ kernel's messages are.
\ Untrusted: an exception only refuses. LeanForth-specific: Lean's objects.
\
\ Except: rt/ctor.fs's except-ok ( x -- r ) Except.ok x (tag 1) and except-error
\ ( x -- r ) Except.error x (tag 0); each consumes x.
\ Kernel.Exception, each constructor consuming its fields:
\   kexc-unknown ( env name -- x )          unknownConstant 0
\   kexc-declared ( env name -- x )         alreadyDeclared 1
\   kexc-mismatch ( env decl type -- x )    declTypeMismatch 2
\   kexc-mvars ( env name e -- x )          declHasMVars 3
\   kexc-fvars ( env name e -- x )          declHasFVars 4
\   kexc-not-prop ( env name type -- x )    thmTypeIsNotProp 11
\   kexc-other ( s -- x )                   other 12, a String
\   kexc-timeout ( -- x ) kexc-memory ( -- x ) kexc-deep ( -- x )
\   kexc-interrupted ( -- x )               deterministicTimeout 13,
\                                           excessiveMemory 14,
\                                           deepRecursion 15, interrupted 16
\                                           (boxes: no fields)
\ The other constructors (funExpected 5 .. invalidProj 10) carry a local
\ context and terms of the kernel's own run, which LeanForth's kernel does
\ not give back; the add path reports those refusals as `other`
\ (docs/development/BRIDGE.md, "Adding declarations").
\ Messages, as a Lean String built piece by piece: msg-new ( c-addr u -- s ),
\ msg+ ( s c-addr u -- s' ), msg-name+ ( s name -- s' ) the name as C++'s
\ operator<< on a name writes it (kernel/../util/name.cpp: its parts joined
\ by ".", numbers in decimal, no escaping but «» for an empty part;
\ "[anonymous]" for the anonymous name), msg-parts+ ( s name c-addr u -- s' )
\ the parts as they are, an empty one too, joined by the text c-addr u (a
\ module's file path joins them by "/"), msg-u+ ( s u -- s' ) and msg-nat+
\ ( s nat -- s' ) a number, a Lean Nat, in decimal; s consumed, the others borrowed.
\ kexc-text ( c-addr u -- x ) is kexc-other of a fixed text.
\
\ Example: Lean's "(kernel) unknown constant 'n'" is made by Lean's own
\ printer from  env name kexc-unknown except-error.
\
\ State: none. Requires src/rt.

base @ decimal
require ./decl.fs

bridge-open
lf-bridge set-current
: kexc-unknown ( env name -- x ) 0 ctor-2 ;
: kexc-declared ( env name -- x ) 1 ctor-2 ;
: kexc-mismatch ( env decl type -- x ) 2 ctor-3 ;
: kexc-mvars ( env name e -- x ) 3 ctor-3 ;
: kexc-fvars ( env name e -- x ) 4 ctor-3 ;
: kexc-not-prop ( env name type -- x ) 11 ctor-3 ;
: kexc-other ( s -- x ) 12 ctor-1 ;
: kexc-timeout ( -- x ) 13 box ;
: kexc-memory ( -- x ) 14 box ;
: kexc-deep ( -- x ) 15 box ;
: kexc-interrupted ( -- x ) 16 box ;

\ ---- Message texts.
: msg-new ( c-addr u -- s ) mk-string ;
: msg+ ( s c-addr u -- s' ) mk-string tuck string-append swap dec ;
: msg-nat+ ( s nat -- s' ) nat>decimal msg+ ;
: msg-u+ ( s u -- s' ) box msg-nat+ ;
lf-bridge-private set-current
: name-part+ ( s name -- s' )
  dup name-last swap name-str? if string-text msg+ else msg-nat+ then ;
: empty-part? ( name -- flag )
  dup name-str? if name-last string-text nip 0= else drop false then ;
: shown-part+ ( s name -- s' )
  dup empty-part? if drop s" «»" msg+ else name-part+ then ;
\ The parts of a name, each added by xt ( s name -- s' ), the text c-addr u between them.
: parts+ ( s name c-addr u xt -- s' ) {: sep u xt :}
  dup >r name-pre dup scalar? if drop else sep u xt recurse sep u msg+ then
  r> xt execute ;
: joined+ ( s name c-addr u xt -- s' )
  3 pick scalar? if 2drop 2drop s" [anonymous]" msg+ else parts+ then ;
lf-bridge set-current
: msg-parts+ ( s name c-addr u -- s' ) ['] name-part+ joined+ ;
: msg-name+ ( s name -- s' ) s" ." ['] shown-part+ joined+ ;
: kexc-text ( c-addr u -- x ) msg-new kexc-other ;
bridge-close
base !
