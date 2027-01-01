\ The command line's exit codes and verdict counts (plan task 3.4.2), shared
\ by its text and JSON reports (cli/leanforth.fs, cli/check-json.fs). Exit
\ codes: 0 all accepted (or the command done), 1 something rejected, 2
\ unsupported or unknown, 3 a resource limit (out of fuel or room), 4
\ malformed input (also a malformed command line, or a file that cannot be
\ opened or created), 5 an internal fault, 6 every declaration accepted,
\ but some NOT PROVED: they depend on an axiom, under --strict-axioms
\ (cli-strict-axioms!), or for an older LeanForth text when they are its
\ own (cli/leanforth-text.fs, cli-text-judged), 7 everything accepted, but the file's
\ constants are not all those of the module file they were compared with
\ (elab --compare). By default a NOT PROVED
\ declaration keeps Lean's code, 0 when everything is accepted, and is
\ only counted and marked (owner, 2026-11-04, "0 like Lean, flag for 6";
\ docs/project/OWNER_DECISIONS.md). When codes differ, the most severe
\ wins, in the order 5, 4, 1, 3, 2, 6, 7, 0 (docs/user/COMMAND_LINE.md): any
\ rejected, undecided, resource or malformed code takes precedence over 6 and 7.
\ The counts are the declarations by verdict, in the order reports show
\ them (verdict-order): the seven outcomes (ADR 0008), not-checked (a run
\ that stopped before them), skipped (unsafe or partial declarations,
\ which Lean's replay skips: rejected in their slots, which nothing can
\ use, and Lean's code 0; plan task 5.2.7) and, apart, not-proved: accepted declarations
\ that depend on an axiom outside the allowlist (core/axiom-allowlist.fs;
\ an axiom gets Lean's verdict, plan task 5.3.1); and the axioms the
\ accepted ones use, joined (cli-axioms-used), which the summary names.
\ Every report reads a declaration through the same words: decl-accepted?
\ (the kernel's test), decl-outcome and decl-axioms, so the text, the
\ JSON, the step log and the outline agree; an accepted declaration whose
\ axioms cannot be read is an internal fault (axioms-unread), never a
\ report.
\ LeanForth-specific; untrusted (it reports, it decides no verdict).
\ State: one record in the checker context, cli-tally-state (the code so
\ far, the counts, the axioms used and whether NOT PROVED gives code 6).

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/exit-code.fs   \ exit-accepted to exit-fault, outcome>code
require ../core/axiom-allowlist.fs
require ../kernel/environment.fs

6 constant exit-not-proved   \ accepted, but some NOT PROVED, as above
7 constant exit-not-leans    \ accepted, but other constants than Lean's (--compare)
\ Severity, by code 0 to 7: 0 < 7 < 6 < 2 < 3 < 1 < 4 < 5; the table must
\ end at HERE, otherwise the load stops. The more severe of two codes.
create cli-severity  0 , 5 , 3 , 4 , 6 , 7 , 2 , 1 ,
here cli-severity - exit-not-leans 1+ cells <>
[if] .( tally.fs: one rank per exit code) cr abort [then]
: exit-code? ( n -- flag ) exit-not-leans 1+ u< ;   \ one of those above
: code-severity ( code -- n ) cells cli-severity + @ ;
: worse-code ( code1 code2 -- code )
  2dup code-severity swap code-severity > if nip else drop then ;

\ The verdicts reports count, in their order: accepted (ok), relaxed,
\ skipped, rejected, unknown, unsupported, invalid, exhausted, full, not checked.
7 constant not-checked     \ the count after the outcomes': declarations not reached
8 constant skipped         \ then: declarations Lean's replay skips
9 constant relaxed         \ then: those that passed Lean's relaxed check (ADR 0023)
create verdict-order
  outcome-ok , relaxed , skipped , outcome-rejected , outcome-unknown ,
  outcome-unsupported ,
  outcome-invalid , outcome-exhausted , outcome-full , not-checked ,
here verdict-order - 1 cells / constant verdict-kinds
verdict-kinds relaxed 1+ <>
[if] .( tally.fs: one entry per verdict) cr abort [then]
: verdict-kind ( k -- verdict ) cells verdict-order + @ ;
\ The one test of "accepted" every report uses (the text, the JSON, the
\ step log, the outline; reviews N1 and PB2, 2026-11-18): the kernel's
\ own, lf-slot-accepted? (final and ok), on a slot this context's
\ snapshot may read; no effect (lf-env-accepted would note a refusal).
: decl-accepted? ( d -- flag ) lf-env-readable if lf-slot-accepted? else false then ;
\ Declaration d's outcome, read once: lf-env-outcome reads only a final
\ slot (lf-env-readable), so it is ok exactly when decl-accepted? holds,
\ and an ok outcome on a slot that is not final reads invalid (review N1).
: decl-outcome ( d -- outcome ) lf-env-outcome ;
\ The axiom set of declaration d: its slot's when d is accepted, 0 when
\ a sound environment says that it is not. An accepted declaration's set
\ is always readable: lf-env-axioms reads it under decl-accepted?'s own
\ test (environment.fs lf-env-accepted@). One that is not is an internal fault, thrown
\ (axioms-unread; exit 5 through the command line's THROW handler), so no
\ report ever shows axioms that are not known (review F2: no report
\ schema has a value for them). So is a slot of an environment that this
\ context cannot read (none, or it or the input broken): 0 would say "rests
\ on no axiom", and then "proved", of a slot nobody read (review 2026-12-28).
-4135 constant axioms-unread   \ THROW code: an accepted declaration's axioms unread
: slots-unread? ( -- flag ) lf-env-ours if drop false else true then ;
: decl-unread ( d -- 0 ) decl-accepted? slots-unread? or if axioms-unread throw then 0 ;
: decl-axioms ( d -- bits ) dup lf-env-axioms ok? if nip else drop decl-unread then ;
\ Declaration d's verdict, read from its slot (kernel/environment.fs):
\ relaxed or skipped, else its outcome.
: verdict-of ( d -- verdict )
  dup lf-env-relaxed if drop relaxed exit then
  dup lf-env-skipped? if drop skipped else decl-outcome then ;
\ A verdict as reports name it: accepted for ok, not-checked, relaxed
\ (checked in Lean's relaxed mode; it proves nothing), skipped, or
\ the outcome's name.
: verdict-name ( verdict -- c-addr u )
  case outcome-ok of s" accepted" endof not-checked of s" not-checked" endof
    skipped of s" skipped" endof relaxed of s" relaxed" endof
    dup outcome-text rot endcase ;
\ A verdict's exit code: a skipped or relaxed declaration keeps Lean's 0.
: verdict>code ( verdict -- code )
  dup skipped = over relaxed = or if drop exit-accepted else outcome>code then ;

begin-structure /cli-tally
  field: tallied-worst                         \ the exit code so far
  verdict-kinds cells +field tallied-counts       \ declarations by verdict
  field: tallied-not-proved                    \ accepted, with an axiom
  field: tallied-strict                        \ true: NOT PROVED gives code 6
  field: tallied-axioms                        \ the accepted ones' axiom sets, joined
  field: tallied-named                         \ those of the axioms named for one, joined
end-structure
/cli-tally context-record: cli-tally-state
: cli-worst ( -- addr ) cli-tally-state tallied-worst ;
: cli-count-of ( k -- addr ) cells cli-tally-state tallied-counts + ;
: cli-not-proved ( -- addr ) cli-tally-state tallied-not-proved ;
: cli-axioms-used ( -- addr ) cli-tally-state tallied-axioms ;
\ A command's start: nothing counted, nothing failed, NOT PROVED with
\ Lean's code.
: cli-start ( -- ) cli-tally-state /cli-tally erase exit-accepted cli-worst ! ;
\ --strict-axioms, set after cli-start: whether NOT PROVED gives code 6.
: cli-strict-axioms! ( flag -- ) cli-tally-state tallied-strict ! ;
: cli-strict-axioms? ( -- flag ) cli-tally-state tallied-strict @ ;
: cli-code! ( code -- ) cli-worst @ worse-code cli-worst ! ;
\ No room is a resource limit; anything else is a fault.
: full-or-fault ( outcome -- code ) outcome-full = if exit-limit else exit-fault then ;
\ Whether the axioms named for accepted declaration d, by each ( d xt -- outcome ), as
\ lf-env-axiom-deps gives them to xt ( d' -- ), are those that its check recorded: ok
\ when their sets, joined, are d's; full when there is no room to list them; else
\ invalid. (Two unlisted axioms have one bit: one missing beside another is not seen.)
\ `elab` asks it too, with a list of its own. The sets are
\ read, not worked out again from the statements: a session of elab's may hold a
\ name twice, and a lookup then finds neither.
: axiom-named+ ( d -- ) decl-axioms cli-tally-state tallied-named lf-or! ;
: decl-axioms-agree ( d each -- outcome )
  0 cli-tally-state tallied-named !
  over swap ['] axiom-named+ swap execute ok-then? 0= if exit then
  decl-axioms cli-tally-state tallied-named @ = flag>outcome ;
\ The axioms that accepted declaration d rests on, each given to xt ( d' -- ).
\ None is given when there is no room for the list, or when it is not what d's
\ check recorded (decl-axioms-agree): the report then has the code of a
\ resource limit, or of a fault.
: cli-each-axiom ( d xt -- outcome )
  over ['] lf-env-axiom-deps decl-axioms-agree ok-then2? if lf-env-axiom-deps then
  dup ok? 0= if dup full-or-fault cli-code! then ;
\ Count a verdict (an outcome, or skipped), and its code.
: cli-tally ( verdict -- ) dup verdict>code cli-code! cli-count-of 1 swap +! ;
\ Whether a verdict with the axiom set bits is NOT PROVED: accepted, and
\ depending on an axiom outside the allowlist (core/axiom-allowlist.fs:
\ propext, Classical.choice and Quot.sound with Lean's statements count as
\ proved; the owner's rule).
: not-proved? ( outcome bits -- flag ) lf-allowlist-bits invert and 0<> swap ok? and ;
\ Count a NOT PROVED declaration apart; under --strict-axioms, with code 6.
\ An accepted declaration's axiom set joins the axioms used.
: cli-not-proved-code ( -- ) cli-strict-axioms? if exit-not-proved cli-code! then ;
: cli-axioms-or ( bits -- ) cli-axioms-used @ or cli-axioms-used ! ;
: cli-axioms-join ( outcome bits -- outcome bits ) over ok? if dup cli-axioms-or then ;
: cli-tally-proved ( outcome bits -- )
  cli-axioms-join
  not-proved? if 1 cli-not-proved +! cli-not-proved-code then ;
\ The same of declaration d, as its published slot has it.
: decl-not-proved? ( d -- flag ) dup decl-outcome swap decl-axioms not-proved? ;
\ NOT PROVED keeps Lean's exit status unless --strict-axioms asks for 6.
: cli-not-proved-note ( -- )
  ." note: NOT PROVED declarations keep Lean's exit status; --strict-axioms"
  cr ." note: makes it 6" cr ;
: cli-not-proved-noted ( -- )
  cli-not-proved @ cli-strict-axioms? 0= and if cli-not-proved-note then ;

base !   \ the BASE this file was loaded with
