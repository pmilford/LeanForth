\ Proof outlines from a Lean export (plan tasks 2.4.4 and 3.4.1; ADR 0013
\ L7): the words behind `leanforth print` (cli/leanforth.fs) and make print
\ (tests/support/print-outline.fs). The export is staged and fed to the
\ checker as `check` does (cli/check-run.fs: import/stage.fs, import/
\ feed.fs; any size), with two hooks on the feed, which read what the feed
\ drops and put it into the presentation side table
\ (present/binder-table.fs), which the checker never reads: every binder's
\ name and kind (pr-binder-hook), and the line of the export each
\ declaration came from (pr-decl-hook, the stage keeps it). The declared
\ type of a constant is found in the input itself (lf-pres-type@), so the
\ side table's small table of declarations is not used. The export is read
\ once, so the names come from the very bytes checked.
\ Then each declaration is checked in turn, through the checked
\ environment's serial step (lf-env-step) with the derivation log at
\ level terms and every limit at its capacity, and its outline
\ (present/proof-outline.fs) printed right after its check, while its log
\ is still in the context.
\
\ Untrusted presentation code: nothing here decides or changes a verdict;
\ the verdict printed is the published slot's (tally.fs decl-outcome), with
\ its axioms, and the log is the checker's; the outline printer
\ itself refuses a log that does not agree with that verdict, a
\ declaration not accepted, and a log truncated or kept without formulas.
\ The printer's scratch between checks advances the stores' identity
\ serials, so a diagnostic whose numbers are identities or serials (codes
\ 8, 21, 25, 27) can differ from check's for a later declaration; no
\ verdict depends on them.
\ State: one record in the checker context, print-state (the number of
\ declarations whose line is kept), and a growable array of the context,
\ pr-lines: the line of each input declaration in the file. No fixed
\ buffer: a name is compared with the text given component by component,
\ whatever its length and depth.

require ../lib/lib.fs
require ../lib/bytes.fs
require ../lib/name-table.fs
require ../core/input.fs
require ../core/derivation-log.fs
require ../kernel/environment.fs
require ../kernel/env-publish.fs
require ../kernel/check-declaration.fs
require ../present/binder-table.fs
require ../present/print-names.fs
require ../present/proof-outline.fs
require ./tally.fs
require ./check-run.fs

begin-structure /pr
  field: pr-decls                       \ input declarations whose line is kept
end-structure
/pr context-record: print-state
1 cells context-slab: pr-lines          \ each input declaration's line, by index

\ The feed's hooks. A binder's name and kind go to the side table (a
\ refusal only leaves a name out); the line of declaration d goes to each
\ input declaration it made (a block's members one by one, its header none).
: pr-binder-hook ( term name kind -- ) lf-pres-binder! drop ;
: pr-line! ( line i -- ) pr-lines slab-at ! ;
: pr-lines-room? ( n -- flag ) pr-lines slab-hold ok? ;
: pr-decl-hook ( d before after -- )
  dup pr-lines-room? 0= if drop 2drop exit then
  dup print-state pr-decls ! rot ck-stage staged-line@ -rot swap
  ?do dup i pr-line! loop drop ;
: pr-reset ( -- ) 0 print-state pr-decls ! lf-pres-reset ;
\ Stage and feed the export c-addr u (cli/check-run.fs's ck-load, after
\ ck-start), its manifest checked when checked? is true, the hooks on:
\ the outcome of the stage or the feed.
\ The side table keeps a binder's name per node, so the term store's
\ hash-consing (core/terms.fs, compact-store plan step S3), which would
\ make two binders that differ only in their names one node, is off.
: pr-load ( c-addr u checked? -- outcome )
  false lf-term-sharing! pr-reset ['] pr-binder-hook ['] pr-decl-hook ck-hooks! ck-load ;

\ Whether the text c-addr u spells the name id: components joined by dots,
\ numeric ones in decimal (as the printer spells a name), compared from the
\ last component back, so nothing is copied and no length is limited.
: pr-part-text ( id -- c-addr u )
  dup lf-name-str? if lf-name-text else lf-name-payload u>decimal then ;
\ The text cut n characters before its end (n at most u): the head, then
\ the tail.
: pr-split ( c u n -- c u' tail n ) dup >r - 2dup + r> ;
\ The text ends with the part pa pu: the text without it, or false.
: pr-ends? ( c u pa pu -- c u' flag )
  2 pick over u< if 2drop false exit then
  2swap 2 pick pr-split 2rot compare 0= ;
: pr-dot? ( c u -- c u' flag ) dup 0= if false exit then 1- 2dup + 1 s" ." compare 0= ;
: pr-named? ( c-addr u id -- flag )
  begin dup while
    dup >r pr-part-text pr-ends? 0= if r> drop 2drop false exit then
    r> lf-name-prefix@ dup if >r pr-dot? 0= if r> drop 2drop false exit then r> then
  repeat drop nip 0= ;
\ The first declaration named c-addr u: (i true), or false; pr-newest
\ the newest, sought from the last (a text's declarations come last).
: pr-find ( c-addr u -- i true | false )
  lf-input-count 0 ?do 2dup i lf-input-name pr-named? if 2drop i true unloop exit then loop
  2drop false ;
: pr-newest ( c-addr u -- i true | false )
  lf-input-count ?dup 0= if 2drop false exit then
  0 swap 1- do 2dup i lf-input-name pr-named? if 2drop i true unloop exit then -1 +loop
  2drop false ;

\ The class, unsafe or partial, of a declaration that passed Lean's
\ relaxed check (ADR 0023), else 0.
: pr-relaxed ( i -- class ) lf-env-view ok? if lf-env-relaxed else drop 0 then ;
\ Checking declaration i (lf-env-step): whether the run must stop, as
\ check's does: a fault, or a THROW in the check (the context spent). A
\ member of a relaxed group is checked with its first.
: pr-check ( i -- fault? )
  ['] lf-check-declaration swap lf-env-step nip lf-env-spent? or ;
: pr-step ( i -- fault? ) dup lf-env-published? if drop false else pr-check then ;
\ Whether declaration i is to be printed by itself: not when the check of
\ its inductive block's first member published it (as the environment's
\ own run skips it, lf-env-next), whose log and outline cover the block;
\ but each member of a relaxed group is, as no outline covers one.
: pr-due? ( i -- flag )
  dup lf-env-published? if pr-relaxed 0<> else drop true then ;
\ Its verdict, read in a view of the environment as every report reads it
\ (tally.fs decl-outcome, decl-axioms): the outcome and, when accepted,
\ the axiom set (0 otherwise); invalid when no view can be had.
: pr-verdict ( i -- outcome axioms )
  lf-env-view ok? 0= if drop outcome-invalid 0 exit then
  dup decl-outcome swap decl-axioms ;
: pr-line ( i -- line )
  dup print-state pr-decls @ < if pr-lines slab-at @ else drop 0 then ;
\ Print the outline of declaration i of the export c-addr u (detail:
\ every step of its log), right after its check; its verdict (tally.fs).
: pr-outline ( i detail -- outcome ) >r pr-verdict over swap r> lf-outline ;
: pr-shown ( i detail -- verdict )
  over pr-relaxed ?dup if nip lf-outline-relaxed relaxed else pr-outline then ;
: pr-print ( c-addr u i detail -- verdict )
  >r dup >r pr-line lf-outline-source r> r> pr-shown ;
\ The log every later check writes: level terms, every limit at its
\ capacity, which a complete outline needs (set outside jobs).
: pr-log-on ( -- ) lf-log-terms lf-log-set lf-log-capacities lf-log-limits ;

\ The statement forms of --statement: names joined by commas, as the mask
\ lf-forms! takes (present/statement-forms.fs); false for a name that is
\ none of them or for an empty list. The names, read-only
\ (lib/name-table.fs): an entry each, its data the form's bit.
name-table: pr-form-names
: pr-form, ( bit c-addr u -- ) pr-form-names name-entry , ;
lf-form-lean s" lean" pr-form,
lf-form-text s" text" pr-form,
lf-form-mathematics s" mathematics" pr-form,
lf-form-leanforth s" leanforth" pr-form,
lf-forms-all s" all" pr-form,
\ The bit of the form named c-addr u, or 0.
: pr-form-bit ( c-addr u -- bit )
  pr-form-names name-table-find dup if name-entry-data @ then ;
\ The first name of a comma-separated list: the rest, then the name. The
\ list c u cut at its first comma, at c2 u2.
: pr-cut ( c u c2 u2 -- rest-addr rest-u c u' ) rot over - >r 1 /string rot r> ;
: pr-item ( c-addr u -- rest-addr rest-u item-addr item-u )
  2dup s" ," search if pr-cut exit then 2drop 2dup + 0 2swap ;
: pr-ends-comma? ( c-addr u -- flag ) dup 0= if 2drop false exit then
  2dup dup 1- /string s" ," compare 0= nip nip ;
: pr-forms ( c-addr u -- mask true | false )
  2dup pr-ends-comma? if 2drop false exit then
  0 >r begin dup while pr-item pr-form-bit dup 0= if drop 2drop r> drop false exit then
    r> or >r repeat 2drop r> ?dup if true else false then ;
