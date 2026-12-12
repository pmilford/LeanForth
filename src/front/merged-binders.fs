\ The merged binders of format 4.3 (simp batch 8, task B2; docs/programming/
\ ELABORATION_DATA.md, "Format 4.3: the merged binders"): a kind added to
\ front/elab-data.fs's reader with elab-add-kind43, written by scripts/
\ export_simp.lean --merged-binders and checked by scripts/export_simp.py.
\ lean4export writes one node for expressions equal up to binder kinds
\ and names (Lean's BEq Expr, Expr.eqv; docs/design/S1_INTERFACE.md
\ section 4), so a binder front/lib-decode.fs decodes from the export is
\ marked as the export's, never read as the binder's own (binder-table.fs's
\ lf-pres-library-binder!; review of simp batch 7, M1). The generator
\ replays the export, its node numbers and codes checked by the finisher
\ against the export's, walks every expression the export wrote and lists
\ each lambda or Pi node that stands for expressions of more than one
\ binder kind. A node it walked and did not list stands for expressions of
\ its written kind alone: that kind is Lean's own.
\
\ merged_binders: exprs, the export's expression count; digest, the
\   FNV-1a digest of its nodes' codes (a natural number of any size: the
\   finisher checks it, this reader only its shape); complete, whether
\   every binder the generator walked had a node; nodes, the listed export
\   expression indices, ascending across the records, at most 4096 a
\   record. Records that disagree on exprs or complete, a node not above
\   the one before it or not below exprs, or, when the stage's map is
\   used (lf-merged-own?), one that is no lambda or Pi are error 54;
\   members are checked as elab-data.fs checks them (errors 10, 19, 22).
\
\ lf-merged-own? ( e stage -- flag ): whether the binder kind of the tier
\ expression e of stage, a lambda or Pi, is Lean's own: data of format 4.3
\ read against stage, its records complete; when the list was read, the
\ stage's map of export expressions (import/stage-records.fs's
\ export>expr: kept while the stage is read and not sealed; empty for a
\ stage loaded from a snapshot) of exprs entries, from one export (not a
\ stage continuing another's tier), the tier of exprs expressions, and
\ the map giving each export expression the tier's of its number: the
\ tier the export's image alone, in its order; e one of them, and not
\ listed. Else false: the export's kind, marked as before (a snapshot
\ run, data older than 4.3, a list not complete, the tier holding more or
\ others when it was read: an export that repeats an expression, a tier
\ that held one before the read).
\
\ Example (tests/front/merged-binders.fs; tests/front/binder-merge.lean's
\ export, read but not sealed):
\   s" tests/front/binder-merge.elab.ndjson" lib digest elab-read .   \ 0
\   480 lib export>expr lib lf-merged-own? .   \ 0: BK.impl's and BK.expl's type
\
\ State: the context record mb, the context slabs mb-records (the listed
\ nodes' tier expressions, ascending) and mb-units (one unit a record,
\ unused); emptied by every reset of the data (the kind's clear). Loads in
\ decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/bits.fs
require ../import/stage.fs
require ./elab-data.fs
require ./eqn-data.fs   \ format 4.2's kinds first: elab-add-kind43 comes after them

begin-structure /mb
  field: mb-exprs    \ the records' expression count
  field: mb-whole    \ true: they say complete
  field: mb-mapped   \ true: the tier was the export's image in its order (mb-map?)
  field: mb-last     \ the last node read, or -1
end-structure
/mb context-record: mb
1 cells context-slab: mb-records   \ the listed nodes' tier expressions, ascending
1 cells context-slab: mb-units     \ the records' units (unused)
: mb-clear ( -- ) mb-records slab-clear mb-units slab-clear mb /mb erase -1 mb mb-last ! ;

\ ---- The record's steps ( value u -- outcome ), u its unit: 0 for the first.
: mb-unfit ( -- outcome ) elab-e-merged elab-refuse ;
\ A head member: the first record's kept at addr, a later one's the same.
: mb-same ( x u addr -- outcome )
  swap if @ = if outcome-ok else mb-unfit then else ! outcome-ok then ;
: mb-exprs! ( value u -- outcome )
  swap c" exprs" elab-member elab-u32
  ok-then? if swap mb mb-exprs mb-same else nip then ;
: mb-complete! ( value u -- outcome )
  swap c" complete" elab-member elab-bool
  ok-then? if swap mb mb-whole mb-same else nip then ;
: mb-digest ( value u -- outcome )
  drop c" digest" elab-member elab-natural? if outcome-ok else elab-malformed then ;
: mb-exprs? ( n -- flag ) mb mb-exprs @ = ;
\ Whether the stage's map gives export expression i the tier's i.
: mb-fixed? ( stage i -- stage flag ) 2dup swap export>expr = ;
\ The stage's map holds exprs expressions of one export, the tier exprs
\ expressions, and the map numbers each as the export does: the tier is
\ the export's image in its order, every expression the generator walked
\ (never when the export repeats an expression, which hash-consing
\ merges, or the tier held one before the read).
: mb-map? ( -- flag )
  elab-read-stage dup stage-continued @ 0= swap stage-expr-map slab-count mb-exprs? and
  elab-tier tier-exprs cons-numbers mb-exprs? and
  elab-read-stage mb mb-exprs @ ['] mb-fixed? all? nip and ;
: mb-map ( value u -- outcome )
  nip if outcome-ok exit then mb-map? mb mb-mapped ! outcome-ok ;
: mb-next? ( n -- flag ) mb mb-last @ 1+ mb mb-exprs @ within ;
: mb-binder? ( e -- flag ) elab-tier expr-tag@ binder-tag? ;
\ A mapped node is its tier expression (mb-map?), above the one before.
: mb-keep ( n -- outcome )
  mb mb-mapped @ 0= if drop outcome-ok exit then
  dup mb-binder? 0= if drop mb-unfit exit then mb-records slab-push elab-roomed ;
: mb-node ( item -- outcome )
  elab-u32 ok-then? 0= if exit then
  dup mb-next? 0= if drop mb-unfit exit then dup mb mb-last ! mb-keep ;
: mb-nodes ( value u -- outcome )
  drop c" nodes" elab-member ['] mb-node elab-array-items ;
here 0 , ' mb-units , ' mb-exprs! , ' mb-complete! , ' mb-digest , ' mb-map , ' mb-nodes ,
  0 , constant mb-form
mb-form elab-keys-here
  s" complete" counted, s" digest" counted, s" exprs" counted, s" nodes" counted,
  0 0 counted,
mb-form ' mb-clear s" merged_binders" elab-add-kind43 constant lf-merged-kind

\ ---- The question.
: mb-below? ( e k -- e flag ) mb-records slab-at @ over u< ;
: mb-listed? ( e -- flag )
  0 mb-records slab-count ['] mb-below? lower-bound
  dup mb-records slab-count < if mb-records slab-at @ = else 2drop false then ;
: mb-active? ( stage -- flag )
  elab-read-against? elab-format43? and mb mb-whole @ and mb mb-mapped @ and ;
\ A lambda or Pi of the export's image, the tier when the list was read
\ (mb-map?): one the generator walked.
: mb-walked? ( e -- flag ) dup mb mb-exprs @ u< if mb-binder? else drop false then ;
: mb-unlisted? ( e -- flag ) mb-listed? 0= ;
: mb-own? ( e -- flag ) dup mb-unlisted? swap mb-walked? and ;
: lf-merged-own? ( e stage -- flag ) mb-active? 0= if drop false exit then mb-own? ;

base !   \ the BASE this file was loaded with
