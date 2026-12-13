\ The equation data of format 4.2 (simp family, data piece D; the owner's
\ decision of 2026-12-03, docs/project/OWNER_DECISIONS.md "simp family:
\ equation data, format 4.2 and `by-unfold`"; docs/programming/
\ ELABORATION_DATA.md, "Format 4.2: the equation data"): kinds added to
\ front/elab-data.fs's reader with elab-add-kind-at 2, written by
\ scripts/export_simp.lean --format=4.2 and finished by
\ scripts/export_simp.py. Lean makes a definition's equation theorems and
\ a matcher's equations on demand, in the file that first needs them; the
\ data says which they are, for the library's export (scripts/
\ export-eqns.sh) that holds them, each checked there by the kernel.
\ Untrusted and fail-closed like the rest of the data: a refused record
\ refuses the whole file (elab-error gives its line and code), and every
\ theorem named here is only used inside a proof the kernel checks.
\
\ recursive: name, a definition recExt tags (Meta/RecExt.lean:32).
\ eqns: name, a definition; eqns, its theorems name.eq_1, .eq_2, ... in
\   order (getEqnsFor?, Meta/Eqns.lean:255; the names of mkEqLikeNameFor,
\   :79, for a body a file outside the module system sees); on_demand,
\   whether Lean realizes them in the user's file (realizeConst, which
\   bumps the helper counter: Meta/Basic.lean:2734-2746) rather than
\   finding them in the library (alreadyGenerated?, Meta/Eqns.lean:225);
\   unfold, its name.eq_def as getUnfoldEqnFor? with nonRec false gives
\   it (:312-332: the library's own, recursive definition or not, else a
\   recursive definition's realized one) or null; unfold_on_demand (false
\   without one). Names that are not these, or neither equations nor
\   eq_def nor the moves, are error 37. simp's toUnfoldThms of a definition
\   it unfolds (SimpTheorems.lean:609) are its eqns record's theorems.
\   Optional (2026-12-04), all four or none (none: not known): eqns_moves,
\   the constants getEqnsFor? realizes at the caller's level in a fresh
\   environment, in order (each moves the helper counter unless on the
\   branch: realizeConst, Meta/Basic.lean:2728-2748; mkEqns' eq_def,
\   splitters and eq_N, Elab/PreDefinition/Eqns.lean:285-308), and
\   eqns_brings, the others that came with them (realized in the nested
\   realizations' own state: on the branch, no move); unfold_moves and
\   unfold_brings the same for getUnfoldEqnFor?. A record of no equations
\   (getEqnsFor? some #[]) only with them.
\ eqns_left_out: name, a definition or matcher of the library whose
\   equations or templates the export lacks, or whose realization threw
\   in pinned Lean: they answer unsupported.
\ match_eqns: matcher, a definition with a matcher record; eqns, its
\   equations' templates and splitter, the splitter (a definition), as
\   pinned Lean realized them under the private prefix of module
\   LeanForthEqns (module, the one-part name ["LeanForthEqns"]):
\   _private.LeanForthEqns.0.<matcher>.eq_k and .splitter (Match.
\   getEquationsFor, Meta/Match/MatchEqs.lean:143-151, mkPrivateName). A
\   file's own copies are named under its module's prefix instead: a .lf
\   file's module is the name Lean gives the same path as a .lean file run
\   from the current folder (moduleNameOfFileName, Lean/Shell.lean:542-551:
\   tests/x.lf is tests.x, a file outside it _stdin); the Init harness's
\   is the theorem's own Init module (tests/front/simp-init.lean,
\   setMainModule). Templates: their statements and proofs are re-made in
\   the user's file and checked there (simp family slice 2). Names of
\   another form are error 37.
\ ext: name (a declaration: Init's propext is one), priority, keys (one
\   term), rank: an @[ext]
\   lemma (extExtension, Meta/Tactic/Ext.lean:39). Data only: written now
\   so that this one format change serves the next batch too (the owner's
\   decision above); its first caller is that batch's ext.
\ backward_defeq: name, a theorem Lean tags backward_defeq
\   (DefEqAttrib.lean:86), the equation theorems' as Lean infers them.
\ A declaration given twice as one kind, or both left out and with an
\ eqns or match_eqns record, is error 53; members, names and
\ numbers are checked as elab-data.fs checks them (errors 10-14, 19, 22).
\
\ Questions, each unsupported (never "none") for data older than 4.2:
\ lf-recursive? ( d -- flag outcome ); lf-backward-defeq? ( d -- flag
\ outcome ); lf-eqns-for ( d -- a n outcome ): definition d's equation
\ theorems, n cells from a (n = 0: none; unsupported when left out);
\ lf-eqns-on-demand? ( d -- flag ); lf-unfold-eqn-for ( d -- thm flag
\ outcome ) (thm meaningful when flag); lf-unfold-on-demand? ( d -- flag );
\ lf-match-eqns-for ( m -- r flag outcome ), lf-match-eqns@ ( r -- a n ),
\ lf-match-splitter ( r -- d ); lf-ext@ ( x -- d priority ), lf-ext-keys
\ ( x -- k n ), lf-ext-rank ( x -- rank ); lf-eqns-count, lf-match-count,
\ lf-ext-count ( -- n ); lf-eqns-known? ( d -- flag ): whether d's record
\ names its moves; lf-eqns-moves, lf-eqns-brings, lf-unfold-moves,
\ lf-unfold-brings ( d -- a n ): their declarations, n cells from a (none
\ when not known or no record). Unchecked: x below lf-ext-count, r a record.
\
\ Example (tests/front/eqn-data.fs; the test export's Nat.add):
\   s" tests/front/eqns-slice.elab.ndjson" lib digest elab-read .   \ 0
\   s" add" nat lf-eqns-for . nip .                \ 0 2: Nat.add.eq_1, eq_2
\
\ State: the context slabs of the records (eqd-eqns, eqd-matches,
\ eqd-exts, eqd-units) and of their theorems (eqd-thms), and roles 3-8
\ of front/simp-data.fs's context memo sd-index (a declaration's record
\ by kind); emptied by every reset of the data (the kinds' clears and
\ simp-data.fs's). Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ./elab-data.fs
require ./simp-data.fs
require ./simp-set-data.fs

\ Roles in sd-index (key: the declaration, the role).
3 constant eqd-rec-role   4 constant eqd-eqns-role   5 constant eqd-match-role
6 constant eqd-back-role   7 constant eqd-ext-role   8 constant eqd-left-role
\ An eqns record's moves (2026-12-04): eqd-move-keys's four lists, each a
\ span (first n) of eqd-thms.
4 constant eqd-moves#
eqd-moves# 2* cells constant /eqd-spans

begin-structure /eqd   \ an eqns or a match_eqns record
  field: eqd-decl                \ the definition, or the matcher
  field: eqd-first   field: eqd-n   \ its theorems: eqd-thms first .. first+n-1
  field: eqd-demand              \ eqns: Lean realizes them in the user's file
  field: eqd-unfold              \ eqns: its eq_def or -1; match_eqns: its splitter
  field: eqd-unfold-demand       \ eqns: Lean realizes eq_def in the user's file
  field: eqd-base                \ the name its theorems are children of
  field: eqd-known               \ eqns: its moves were written (2026-12-04)
  /eqd-spans +field eqd-spans    \ eqns: getEqnsFor?'s moves and what came
                                 \   with them, getUnfoldEqnFor?'s the same
end-structure
\ The record at addr's span k, k below eqd-moves# (eqd-move-keys's order).
: eqd-span ( addr k -- span ) 2* cells swap eqd-spans + ;
begin-structure /eqx   \ an ext record
  /elab-value +field eqx-value
  field: eqx-prio   field: eqx-decl   \ one pair: 2@ gives decl prio
end-structure
/eqd context-slab: eqd-eqns
/eqd context-slab: eqd-matches
/eqx context-slab: eqd-exts
1 cells context-slab: eqd-units   \ the one-name kinds' units (unused)
1 cells context-slab: eqd-thms    \ the theorems of eqns and match_eqns records
: eqd-eqn ( i -- addr ) eqd-eqns slab-at ;
: eqd-match ( i -- addr ) eqd-matches slab-at ;
: eqx ( x -- addr ) eqd-exts slab-at ;

\ ---- Shared steps.
: eqd-has? ( d role -- flag ) sd-index memo-at 0<> ;
: eqd-listed? ( d -- flag )
  dup eqd-eqns-role eqd-has? if drop true else eqd-match-role eqd-has? then ;
\ d filed under role already, or both left out and given equations or
\ templates (review simp-family-1-d L4).
: eqd-taken? ( d role -- flag )
  2dup eqd-has? if 2drop true exit then
  dup eqd-left-role = if drop eqd-listed? exit then
  eqd-eqns-role eqd-match-role 1+ within if eqd-left-role eqd-has? else drop false then ;
\ x filed under declaration d and role, once and never beside a clashing
\ record (error 53).
: eqd-index ( x d role -- outcome )
  2dup eqd-taken? if 2drop drop elab-e-eqn-twice elab-refuse exit then
  sd-index memo! elab-roomed ;
\ Record i of slab (an /eqd record) filed under its declaration and role.
: eqd-index-at ( i slab role -- outcome ) >r over swap slab-at eqd-decl @ r> eqd-index ;
\ A one-name kind's name, read by xt ( index -- d outcome ), filed.
: eqd-name-filed ( value xt role -- outcome )
  >r swap c" name" elab-member swap execute ok-then?
  if 0 swap r> eqd-index else r> drop then ;
\ A list of theorems, member eqns, into the record at addr.
: eqd-thm ( item -- outcome ) sd-theorem ok-then? if eqd-thms slab-push elab-roomed then ;
: eqd-count! ( addr -- ) eqd-thms slab-count over eqd-first @ - swap eqd-n ! ;
: eqd-list ( value addr -- outcome )
  eqd-thms slab-count over eqd-first !
  swap c" eqns" elab-member ['] eqd-thm elab-array-items swap eqd-count! ;
: eqd-thm@ ( addr k -- d ) swap eqd-first @ + eqd-thms slab-at @ ;
: eqd-thms@ ( addr -- a n ) dup eqd-first @ eqd-thms slab-at swap eqd-n @ ;

\ ---- Names: theorem k (from 0) is base.eq_(k+1).
: eqd-name ( d -- name ) elab-decl-name ;
: eqd-text ( name -- c-addr u ) elab-tier name-text@ ;
: eqd-parent ( name -- name' ) elab-tier name-prefix@ ;
\ The text eq_k.
: eqd-eq-text? ( c-addr u k -- flag )
  >r dup 3 > if over 3 s" eq_" compare 0= if
      3 /string r> u>decimal compare 0= exit then then
  2drop r> drop false ;
\ Name n is base's child eq_k, or base's child with text c-addr u.
: eqd-eq-named? ( n base k -- flag )
  >r over eqd-parent = if eqd-text r> eqd-eq-text? else drop r> drop false then ;
: eqd-named? ( n base c-addr u -- flag )
  2>r over eqd-parent = if eqd-text 2r> compare 0= else drop 2r> 2drop false then ;
: eqd-bad-nth? ( addr k -- addr flag )
  over swap 2dup eqd-thm@ eqd-name -rot swap eqd-base @ swap 1+ eqd-eq-named? 0= ;
: eqd-thms-fit? ( addr -- flag )
  dup eqd-n @ ['] eqd-bad-nth? any? nip 0= ;

\ ---- recursive, eqns_left_out, backward_defeq: one name each.
: eqr-name ( value i -- outcome ) drop ['] elab-a-def eqd-rec-role eqd-name-filed ;
: eql-name ( value i -- outcome ) drop ['] elab-decl eqd-left-role eqd-name-filed ;
: eqb-name ( value i -- outcome ) drop ['] sd-theorem eqd-back-role eqd-name-filed ;
: eqd-units-clear ( -- ) eqd-units slab-clear ;
here 0 , ' eqd-units ,  ' sdc-ready , ' eqr-name , 0 , constant eqr-form
eqr-form elab-keys-here  s" name" counted, 0 0 counted,
eqr-form ' eqd-units-clear s" recursive" 2 elab-add-kind-at constant eqn-recursive-kind

\ ---- eqns.
: eqe-name ( value i -- outcome )
  eqd-eqn eqd-decl swap c" name" elab-member elab-a-def sd-at! ;
: eqe-list ( value i -- outcome ) eqd-eqn eqd-list ;
: eqe-demand ( value i -- outcome ) eqd-eqn eqd-demand c" on_demand" ss-bool-at ;
: eqd-maybe-thm ( index -- d outcome )
  dup elab-null? if drop -1 outcome-ok else sd-theorem then ;
: eqe-unfold ( value i -- outcome )
  eqd-eqn eqd-unfold swap c" unfold" elab-member eqd-maybe-thm sd-at! ;
: eqe-unfold-demand ( value i -- outcome )
  eqd-eqn eqd-unfold-demand c" unfold_on_demand" ss-bool-at ;
\ eq_def base's child, or none and not on demand.
: eqd-unfold-fit? ( addr -- flag )
  dup eqd-unfold @ dup 0< if drop eqd-unfold-demand @ 0= exit then
  eqd-name swap eqd-base @ s" eq_def" eqd-named? ;
\ Theorems, an eq_def, or the moves of a call that gives no equations.
: eqd-some? ( addr -- flag )
  dup eqd-n @ 0<> over eqd-unfold @ 0< 0= or swap eqd-known @ or ;
: eqe-fit ( value i -- outcome )
  nip eqd-eqn dup eqd-decl @ eqd-name over eqd-base !
  dup eqd-thms-fit? over eqd-unfold-fit? and swap eqd-some? and sd-fit ;
: eqe-index ( value i -- outcome ) nip eqd-eqns eqd-eqns-role eqd-index-at ;
: eqe-clear ( -- ) eqd-eqns eqd-thms 2 slabs-clear ;

\ ---- eqns's moves (2026-12-04): four lists of declarations, all four or
\ none (none: not known), each a span of eqd-thms in the record.
here
  s" eqns_moves" counted, s" eqns_brings" counted, s" unfold_moves" counted,
  s" unfold_brings" counted, 0 0 counted,
constant eqd-move-keys
: eqd-held# ( value -- n ) eqd-move-keys elab-held# ;   \ how many of the four
: eqd-move-key ( k -- key ) eqd-move-keys swap counted-nth ;
: eqd-decl-item ( item -- outcome )
  elab-decl ok-then? if eqd-thms slab-push elab-roomed then ;
: eqd-span! ( index span -- outcome )
  dup eqd-thms elab-span-open >r ['] eqd-decl-item elab-array-items
  r> eqd-thms elab-span-close ;
\ Span k of the record at addr from value's member key k.
: eqd-span-read ( value addr k -- value addr outcome )
  2dup-under tuck eqd-span >r eqd-move-key elab-member r> eqd-span! ;
: eqd-spans! ( value addr -- outcome ) eqd-moves# ['] eqd-span-read ok-each nip nip ;
: eqd-unknown ( addr -- outcome )   \ not known: four empty spans
  false over eqd-known ! eqd-spans /eqd-spans erase outcome-ok ;
\ Some of the four but not all: the first one missing is malformed.
: eqe-moves ( value i -- outcome )
  eqd-eqn over eqd-held# 0= if nip eqd-unknown exit then
  true over eqd-known ! eqd-spans! ;
here 0 , ' eqd-eqns ,
  ' sdc-ready , ' eqe-name , ' eqe-list , ' eqe-demand , ' eqe-unfold ,
  ' eqe-unfold-demand , ' eqe-moves ,
  ' eqe-fit , ' eqe-index , 0 , constant eqe-form
eqe-form elab-keys-here
  s" eqns" counted, s" name" counted, s" on_demand" counted, s" unfold" counted,
  s" unfold_on_demand" counted, s" ?" counted, s" eqns_moves" counted,
  s" eqns_brings" counted, s" unfold_moves" counted, s" unfold_brings" counted,
  0 0 counted,
eqe-form ' eqe-clear s" eqns" 2 elab-add-kind-at constant eqn-eqns-kind

here 0 , ' eqd-units ,  ' sdc-ready , ' eql-name , 0 , constant eql-form
eql-form elab-keys-here  s" name" counted, 0 0 counted,
eql-form ' eqd-units-clear s" eqns_left_out" 2 elab-add-kind-at constant eqn-left-kind

\ ---- match_eqns: templates under LeanForthEqns's private prefix.
: eqd-matcher ( index -- d outcome )
  elab-a-def dup ok? 0= if exit then drop
  dup elab-matcher-of if drop outcome-ok else elab-e-wrong-kind elab-refuse then ;
: eqm-matcher ( value i -- outcome )
  eqd-match eqd-decl swap c" matcher" elab-member eqd-matcher sd-at! ;
: eqm-list ( value i -- outcome ) eqd-match eqd-list ;
: eqm-splitter ( value i -- outcome )
  eqd-match eqd-unfold swap c" splitter" elab-member elab-a-def sd-at! ;
: eqd-module-part ( item -- outcome )
  s" LeanForthEqns" elab-text= if outcome-ok else elab-malformed then ;
: eqm-module ( value i -- outcome )
  drop c" module" elab-member dup ss-one?
  if ['] eqd-module-part elab-array-items else drop elab-malformed then ;
\ The splitter base.splitter, base's last part the matcher's, and its
\ equations base.eq_k (none for 77 of Init's 2,625 matchers, as
\ Match.getEquationsFor gives them, MatchEqs.lean:143-151).
: eqd-splitter-base ( addr -- ) dup eqd-unfold @ eqd-name eqd-parent swap eqd-base ! ;
: eqd-splitter? ( addr -- flag ) eqd-unfold @ eqd-name eqd-text s" splitter" compare 0= ;
: eqd-base-of? ( addr -- flag )
  dup eqd-base @ eqd-text rot eqd-decl @ eqd-name eqd-text compare 0= ;
: eqm-fit ( value i -- outcome )
  nip eqd-match dup eqd-splitter-base dup eqd-splitter? over eqd-base-of? and
  swap eqd-thms-fit? and sd-fit ;
: eqm-index ( value i -- outcome ) nip eqd-matches eqd-match-role eqd-index-at ;
: eqm-clear ( -- ) eqd-matches eqd-thms 2 slabs-clear ;
here 0 , ' eqd-matches ,
  ' sdc-ready , ' eqm-matcher , ' eqm-list , ' eqm-splitter , ' eqm-module , ' eqm-fit ,
  ' eqm-index , 0 , constant eqm-form
eqm-form elab-keys-here
  s" eqns" counted, s" matcher" counted, s" module" counted, s" splitter" counted,
  0 0 counted,
eqm-form ' eqm-clear s" match_eqns" 2 elab-add-kind-at constant eqn-match-kind

\ ---- ext: an @[ext] lemma (data for the next batch).
: eqx-name! ( value x -- outcome )
  eqx eqx-decl swap c" name" elab-member elab-decl sd-at! ;
: eqx-prio! ( value x -- outcome ) eqx eqx-prio c" priority" ss-u32-at ;
: eqx-keys! ( value x -- outcome ) eqx eqx-value false ss-keys ;
: eqx-rank! ( value x -- outcome ) eqx eqx-value ss-rank ;
: eqx-index ( value x -- outcome ) nip dup eqx eqx-decl @ eqd-ext-role eqd-index ;
: eqx-clear ( -- ) eqd-exts slab-clear ;
here 0 , ' eqd-exts ,
  ' sdc-ready , ' eqx-name! , ' eqx-prio! , ' eqx-keys! , ' eqx-rank! , ' eqx-index ,
  0 , constant eqx-form
eqx-form elab-keys-here
  s" keys" counted, s" name" counted, s" priority" counted, s" rank" counted, 0 0 counted,
eqx-form ' eqx-clear s" ext" 2 elab-add-kind-at constant eqn-ext-kind

here 0 , ' eqd-units ,  ' sdc-ready , ' eqb-name , 0 , constant eqb-form
eqb-form elab-keys-here  s" name" counted, 0 0 counted,
eqb-form ' eqd-units-clear s" backward_defeq" 2 elab-add-kind-at
  constant eqn-backward-kind

\ ---- The questions.
: eqn-data? ( -- flag ) 2 elab-format-at? ;
: eqd-role? ( d role -- flag outcome )
  eqn-data? 0= if 2drop false outcome-unsupported exit then
  sd-index memo@ dup if nip then outcome-ok ;
: lf-recursive? ( d -- flag outcome ) eqd-rec-role eqd-role? ;
: lf-backward-defeq? ( d -- flag outcome ) eqd-back-role eqd-role? ;
\ d's record of a role: unsupported when the data is older or left d out.
: eqd-left? ( d -- flag ) eqd-left-role eqd-has? ;
: eqd-record ( d role -- r flag outcome )
  over eqd-left? eqn-data? 0= or if 2drop 0 false outcome-unsupported exit then
  sd-index memo@ if true else 0 false then outcome-ok ;
: lf-eqns-for ( d -- a n outcome )
  eqd-eqns-role eqd-record >r if eqd-eqn eqd-thms@ else drop 0 0 then r> ;
: eqd-eqn? ( d -- addr true | false )
  eqd-eqns-role eqd-record drop if eqd-eqn true else drop false then ;
: eqd-eqns-field ( d field-xt -- x ) >r eqd-eqn? if r> execute @ else r> drop false then ;
: lf-eqns-on-demand? ( d -- flag ) ['] eqd-demand eqd-eqns-field ;
: lf-unfold-on-demand? ( d -- flag ) ['] eqd-unfold-demand eqd-eqns-field ;
: lf-eqns-known? ( d -- flag ) ['] eqd-known eqd-eqns-field ;
: eqd-span@ ( span -- a n ) 2@ eqd-thms slab-at swap ;   \ 2@: the count, the first
\ d's span k (eqd-move-keys's order), none without an eqns record.
: eqd-span-of ( d k -- a n )
  swap eqd-eqn? if swap eqd-span eqd-span@ else drop 0 0 then ;
: lf-eqns-moves ( d -- a n ) 0 eqd-span-of ;
: lf-eqns-brings ( d -- a n ) 1 eqd-span-of ;
: lf-unfold-moves ( d -- a n ) 2 eqd-span-of ;
: lf-unfold-brings ( d -- a n ) 3 eqd-span-of ;
: lf-unfold-eqn-for ( d -- thm flag outcome )
  eqd-eqns-role eqd-record >r
  if eqd-eqn eqd-unfold @ dup 0< if drop 0 false else true then else false then r> ;
: lf-match-eqns-for ( m -- r flag outcome ) eqd-match-role eqd-record ;
: lf-match-eqns@ ( r -- a n ) eqd-match eqd-thms@ ;
: lf-match-splitter ( r -- d ) eqd-match eqd-unfold @ ;
: lf-ext@ ( x -- d priority ) eqx eqx-prio 2@ ;
: lf-ext-keys ( x -- k n ) eqx eqx-value elab-value-keys ;
: lf-ext-rank ( x -- rank ) eqx eqx-value elab-value-rank@ ;
: lf-eqns-count ( -- n ) eqd-eqns slab-count ;
: lf-match-count ( -- n ) eqd-matches slab-count ;
: lf-ext-count ( -- n ) eqd-exts slab-count ;

base !   \ the BASE this file was loaded with
