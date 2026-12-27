\ check-mutual (ADR 0023; plan 8.2.1h): Lean's relaxed check of `unsafe`
\ and `partial` declarations, those LeanForth's own writers gave a group
\ record (core/input.fs), all members of a group in one check. It is
\ lf-check-group, which check-declaration.fs calls for them in place of a
\ declaration's own steps, and it runs those very steps:
\   a mutual group (add_mutual, environment.cpp 225-269), in Lean's order:
\     phase 1, own names hidden, for each member the group's rules (marked
\     unsafe or partial, the first's safety, the first's universe
\     parameters, a new name), then steps 1-6 (audit, name, parameters,
\     type); phase 2, own names shown and unfolding, for each member steps
\     7-8 (value, comparison), in a fresh set of caches;
\   an unsafe definition given alone (add_definition, 163-179): the same two
\     phases, without the group's rules;
\   a partial definition, opaque declaration or axiom given alone: a
\     declaration's own steps, own name never shown (181-190, 211-223,
\     152-158).
\ The check's mode, which decides the constants it may name, is the
\ environment's (lf-decl-mode), set when the check began. It ends ok when
\ every step did; the publisher alone turns that into a relaxed mark, for
\ the whole group (env-publish.fs), so what is checked here is never
\ accepted: `unsafe u : False := u` passes. A record that is no group --
\ a header that does not begin at the declaration checked or reaches past
\ the input, a member of another header, a theorem or quotient record, a
\ safe declaration given alone -- is invalid.
\
\ The group shares one budget: each member goes on with the fuel the one
\ before it left. A check that unfolds for ever ends with it.
\
\ [kernel] code: not through the review gate (AGENTS.md).
\ State: none of its own; the member checked and the names shown are in the
\ check's candidate (lf-env-member!, lf-env-shown!), which every begin,
\ view and replay clears.

require ../lib/lib.fs
require ../core/diagnostics.fs
require ../core/input.fs
require ./environment.fs
require ./env-publish.fs
require ./caches.fs
require ./mixed-infer.fs
require ./check-declaration.fs

\ The record of the group: its members are the input's next declarations,
\ all with the first's header.
: lf-mut-header ( -- header ) 0 lf-span-decl lf-idecl-group ;
: lf-mut# ( -- n ) lf-mut-header lf-grp-members lf-more-field ;
: lf-mut-mutual? ( -- flag ) lf-mut-header lf-grp-mutual lf-more-field 0<> ;
: lf-mut-here? ( k -- flag )
  lf-span-decl lf-idecl-block @ 0 lf-span-decl lf-idecl-block @ = ;
: lf-mut-spans? ( -- flag )
  lf-mut-header lf-hdr-first lf-more-field lf-env-limit =
  lf-mut# 1 lf-input-count lf-env-limit - between? and ;
: lf-mut-kind? ( k -- flag ) lf-span-decl lf-mut-mutual? lf-group-kind? ;
: lf-mut-lone? ( -- flag )
  lf-mut# 1 = 0 lf-span-decl lf-idecl-safety @ lf-safety-safe <> and ;
: lf-mut-sound? ( -- flag )
  lf-mut-spans? 0= if false exit then
  lf-mut# ['] lf-mut-here? all? lf-mut# ['] lf-mut-kind? all? and
  lf-mut-mutual? lf-mut-lone? or and ;
: lf-mut-unsound ( -- outcome )
  lf-env-limit lf-mut# lf-check-site lf-diag-bad-argument lf-diag-note outcome-invalid ;

\ add_mutual's rules (231-250) of member k, the one checked, in its order:
\ the diagnostic of the first it breaks, or 0.
: lf-mut-marked? ( -- flag ) 0 lf-span-decl lf-idecl-safety @ lf-safety-safe <> ;
: lf-mut-broken ( k -- code | 0 )
  lf-mut-marked? 0= if drop lf-diag-group-safe exit then
  dup lf-grp-safety? 0= if drop lf-diag-group-mixed exit then
  dup lf-grp-params? 0= if drop lf-diag-group-params exit then
  lf-grp-new? if 0 else lf-diag-group-twice then ;
: lf-mut-refused ( code -- outcome )
  >r lf-env-member 0 lf-check-site r> lf-diag-note outcome-rejected ;
: lf-mut-ruled ( k -- outcome )
  lf-mut-broken ?dup if lf-mut-refused else outcome-ok then ;

\ Member k becomes the declaration the steps read, with empty caches. The
\ first value must not find a header's entries, made where the names were
\ hidden: lf-mut-restart empties them too, so this is a second line there.
\ Between two values it only forgets, where Lean's one checker of a phase
\ (236, 260) remembers: misses, in checks that never accept.
: lf-mut-member ( k -- )
  lf-caches-clear dup lf-env-member! lf-span-decl lf-check-state lf-chk-decl ! ;
6 constant lf-mut-value-step   \ the steps before it: the header's
: lf-mut-header-step ( k -- outcome ) lf-check-steps swap lf-check-do ;
: lf-mut-value-steps ( k -- outcome )
  lf-mut-value-step + lf-check-steps swap lf-check-do ;
\ After a header: its scratch discarded (back to the input marks), a new
\ job with the fuel left, as Lean makes a new checker for the bodies.
: lf-mut-restart ( -- outcome )
  lf-minfer-fuel @ lf-input-rollback ok-then? if lf-minfer-start-env outcome-ok then ;
\ Phase 1 of member k; the fuel inference left goes to the next member's
\ audit, and to the first value (step 7 takes it from inference).
: lf-mut-head ( k -- outcome )
  dup lf-mut-member lf-mut-mutual? if lf-mut-ruled else drop outcome-ok then
  dup ok? 0= if exit then drop
  lf-mut-value-step ['] lf-mut-header-step ok-each
  dup ok? if lf-minfer-fuel @ lf-check-left ! drop lf-mut-restart then ;
: lf-mut-body ( k -- outcome )
  lf-mut-member lf-check-steps# lf-mut-value-step - ['] lf-mut-value-steps ok-each ;
: lf-mut-phases ( -- outcome )
  lf-mut# ['] lf-mut-head ok-each dup ok? 0= if exit then drop
  lf-mut# lf-env-shown! lf-mut# ['] lf-mut-body ok-each ;
: lf-mut-two-phase? ( -- flag )
  lf-mut-mutual? 0 lf-span-decl dup lf-idecl-kind @ lf-kind-definition =
  swap lf-idecl-safety @ lf-safety-unsafe = and or ;
: lf-mut-check ( -- outcome )
  lf-mut-sound? 0= if lf-mut-unsound exit then
  lf-mut# lf-env-span!
  lf-mut-two-phase? 0= if lf-check-steps-run exit then
  lf-mut-phases dup ok? if lf-step-done lf-check-step! then ;
' lf-mut-check is lf-check-group
